import PauliAudit
/- Finite Schatten exponent test. All matrices are 3 by 3.
   Equality of the fourth powers of the norms with these traces is used
   only for positive Hermitian outputs, in the accompanying note. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace M1Pauli
open Matrix
def smallMat : M := (1/8:ℂ) • !![3,1,-1;1,3,-1;-1,-1,2]
lemma baseSum (a : Axis) : ∑ k : K, ray (B a k) = 1 := by
  let C : M := Matrix.of fun i j => B a j i
  let R : M := Matrix.of fun i j => (ip (B a i) (B a i))⁻¹ * star (B a i j)
  have h : R*C = 1 := by
    ext i j
    change (∑ k : K, ((ip (B a i) (B a i))⁻¹ * star (B a i k)) * B a j k) = (1:M) i j
    simp only [mul_assoc,← Finset.mul_sum]
    change (ip (B a i) (B a i))⁻¹ * ip (B a i) (B a j) = _
    by_cases g : i=j
    · subst j
      rw [inv_mul_cancel₀ (fourBases.1 a i),Matrix.one_apply_eq]
    · rw [fourBases.2.1 a i j g,mul_zero,Matrix.one_apply_ne g]
  have h' : C*R = 1 := mul_eq_one_comm.mp h
  rw [← h']
  ext i j
  rw [Matrix.sum_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by
    change (ip (B a k) (B a k))⁻¹ * ((B a k i)*star (B a k j)) =
      (B a k i)*((ip (B a k) (B a k))⁻¹ * star (B a k j))
    ring
lemma prself {x : V} (hn : ip x x ≠ 0) : pr x x = 1 := by
  have h := pure x hn
  rw [← pairing,h.2.1,h.2.2]
lemma axisPinch (a b : Axis) (k : K) :
    pinch (B a) (ray (B b k)) =
      if a=b then ray (B b k) else (1/3:ℂ) • (1:M) := by
  unfold pinch
  simp only [raymul]
  by_cases h : a=b
  · subst b
    rw [if_pos rfl, Finset.sum_eq_single k]
    · rw [prself (fourBases.1 a k),one_smul]
    · intro j _ hj
      simp [pr, fourBases.2.1 a j k hj,sq]
    · simp
  · simp only [if_neg h,fourBases.2.2 a b h]
    rw [← Finset.smul_sum,baseSum]
lemma active (X : M) :
    channel B X = (-1/2:ℂ) • X +
      (3/4:ℂ) • (pinch e X + pinch (f 0) X) := by
  unfold channel
  have h : ∑ j : Axis, (p j : ℂ) • pinch (B j) X =
      (1/2:ℂ) • pinch e X + (1/2:ℂ) • pinch (f 0) X := by
    simp only [pCast]
    simp [add_smul,ite_smul,Finset.sum_add_distrib,B]
  rw [h,← smul_add,smul_smul]
  norm_num
theorem axisOutput (a : Axis) (k : K) :
    channel B (ray (B a k)) =
    if a=none ∨ a=some 0 then (1/4:ℂ) • (1 + ray (B a k)) else
                              (1/2:ℂ) • (1 - ray (B a k)) := by
  rw [active]
  change (-1/2:ℂ) • _ + (3/4:ℂ) •
    (pinch (B none) _ + pinch (B (some 0)) _) = _
  rw [axisPinch,axisPinch]
  by_cases h : a=none
  · have u : some (0:K) ≠ a := by subst a; exact fun v => nomatch v
    rw [if_pos h.symm,if_neg u,if_pos (Or.inl h)]
    module
  by_cases g : a=some 0
  · rw [if_neg (Ne.symm h),if_pos g.symm,if_pos (Or.inr g)]
    module
  rw [if_neg (Ne.symm h),if_neg (Ne.symm g),if_neg (not_or.mpr ⟨h,g⟩)]
  module
lemma eSquare {A : M} (h : A*A=A) :
    (1+A)^4 = 1+(15:ℂ) • A ∧ (1-A)^4=1-A := by
  have h2 : (1+A)^2=1+(3:ℂ) • A := by
    rw [pow_two,add_mul,mul_add,mul_add,h]
    simp only [one_mul,mul_one]
    module
  have h3 : (1-A)^2=1-A := by
    rw [pow_two,sub_mul,mul_sub,mul_sub,h]
    simp
  constructor
  · rw [show (4:ℕ)=2*2 by rfl,pow_mul,h2]
    simp only [pow_two,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,h]
    module
  · rw [show (4:ℕ)=2*2 by rfl,pow_mul,h3,h3]
def trace4 (A : M) := (A^4).trace
theorem axisFourth (a : Axis) (k : K) :
    trace4 (channel B (ray (B a k))) =
    if a=none ∨ a=some 0 then 9/128 else 1/8 := by
  have h := pure _ (fourBases.1 a k)
  have u := eSquare h.2.1
  rw [axisOutput,trace4]
  split
  · rw [smul_pow,u.1,Matrix.trace_smul,Matrix.trace_add,Matrix.trace_smul,h.2.2]
    norm_num [Matrix.trace_one,K,smul_eq_mul]
  · rw [smul_pow,u.2,Matrix.trace_smul,Matrix.trace_sub,h.2.2]
    norm_num [Matrix.trace_one,K,smul_eq_mul]

lemma shortPins : pinch (f 0) (ray shortIn) = (1/2:ℂ) • (1-ray (f 0 0)) := by
  have h (k : K) : ip (f 0 k) shortIn = 1 - star (w k) := by
    simp [ip,dotProduct,Fin.sum_univ_succ,shortIn,f,show w 0=1 by rfl,sub_eq_add_neg]
  have g (k : K) : pr (f 0 k) shortIn = if k=0 then 0 else 1/2 := by
    have r := wp k 0
    simp only [show w 0=1 by rfl,star_one,one_mul,mul_one] at r
    unfold pr
    rw [sizeF,short_data.1,h]
    rw [show sq (1-star (w k))=1-(star (w k)+w k)+w k*star (w k) by simp [sq]; ring,r,wu]
    split <;> norm_num
  have t : ray (f 0 0)+(ray (f 0 1)+ray (f 0 2))=1 := by
    simpa [B,Fin.sum_univ_succ] using baseSum (some 0)
  unfold pinch
  simp only [raymul,g]
  norm_num [Fin.sum_univ_succ]
  rw [← t]
  module
lemma coordPins : pinch e (ray shortIn) = (1/2:ℂ) • (1-ray (e 2)) := by
  have g (k : K) : pr (e k) shortIn = if k=2 then 0 else 1/2 := by
    unfold pr
    rw [sizeE,short_data.1,oneE]
    fin_cases k <;> norm_num [sq,shortIn] <;> decide
  have t : ray (e 0)+(ray (e 1)+ray (e 2))=1 := by
    simpa [B,Fin.sum_univ_succ] using baseSum none
  have sr (a : K → M) : (∑ i : K, a i)=a 0+(a 1+a 2) := by simp [Fin.sum_univ_succ]
  unfold pinch
  rw [sr]
  simp only [raymul,g]
  rw [if_neg (show (0:K)≠2 by decide),if_neg (show (1:K)≠2 by decide),if_true,← t]
  module
theorem smallReadout : channel B (ray shortIn) = smallMat := by
  rw [active,shortPins,coordPins]
  unfold smallMat
  simp only [ray,sizeF,sizeE,short_data.1]
  have h : e 2 = ![0,0,1] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dyad,Matrix.vecMulVec,Matrix.one_apply,shortIn,f,w]
theorem smallFourth : trace4 (channel B (ray shortIn)) = 65/512 := by
  rw [smallReadout,trace4,smallMat,smul_pow,Matrix.trace_smul]
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,pow_mul]
  norm_num [pow_two,Matrix.trace,Matrix.mul_apply,
    Matrix.diag,Fin.sum_univ_succ,smul_eq_mul]
theorem fourthFailure :
    MUB B ∧ ip shortIn shortIn ≠ 0 ∧
    ∀ a k, (trace4 (channel B (ray (B a k)))).re <
      (trace4 (channel B (ray shortIn))).re := by
  refine ⟨fourBases,?_,?_⟩
  · rw [short_data.1]; norm_num
  intro a k
  rw [smallFourth,axisFourth]
  split <;> norm_num
#print axioms axisOutput
#print axioms axisFourth
#print axioms smallReadout
#print axioms smallFourth
#print axioms fourthFailure
end M1Pauli
end
