import WeylProduct
/- A 9 by 9 projection and its expectation, with the tensor factors
   exhibiting the row-vectorization convention explicitly. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section
namespace M1Weyl
open Matrix M1Pauli
abbrev I9 := K × K
abbrev PM := Matrix I9 I9 ℂ
abbrev L := Fin 4
def bell : L → M := ![N 1 0 0 0, N 0 1 0 0, N 0 0 1 0, N 0 0 0 1]
def cols : Matrix I9 L ℂ := Matrix.of fun ij k => bell k ij.1 ij.2
def takeCols : Matrix L I9 ℂ := (1/3:ℂ) • colsᴴ
def projW : PM := cols*takeCols
def tensor (y x : V) : I9 → ℂ := fun ij => y ij.1*x ij.2
def prob (P : PM) (y x : V) := (star (tensor y x) ⬝ᵥ (P *ᵥ tensor y x)).re

theorem four : takeCols*cols=1 := by
  have h : star ω*star ω+ω*ω= -1 := by rw [← pow_two,← pow_two,w2,v2,ws]
  have g : star ω*ω=1 := by rw [mul_comm,wn]
  have h' : ω*ω+star ω*star ω= -1 := by rw [add_comm,h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [takeCols,cols,bell,N,pn,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ]
  all_goals try simp only [toStar]
  all_goals first
    | linear_combination (1/3:ℂ)*h
    | linear_combination (1/3:ℂ)*h'
    | linear_combination (2/3:ℂ)*g
    | ring

theorem isProjector : projW.IsHermitian ∧ projW*projW=projW ∧ projW.rank=4 := by
  have h : takeCols*projW*cols=1 := by
    rw [projW,← Matrix.mul_assoc,four,Matrix.one_mul,four]
  refine ⟨?_,?_,le_antisymm ?_ ?_⟩
  · show projWᴴ=projW
    unfold projW takeCols
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose]
    ext i j
    simp [Matrix.mul_apply,Fin.sum_univ_succ]
    ring
  · rw [projW,Matrix.mul_assoc,← Matrix.mul_assoc takeCols,four,Matrix.one_mul]
  · calc
      projW.rank ≤ cols.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card L := Matrix.rank_le_card_width cols
      _ = 4 := Fintype.card_fin _
  · calc
      4 = (1:Matrix L L ℂ).rank := by rw [Matrix.rank_one,Fintype.card_fin]
      _ = (takeCols*projW*cols).rank := by rw [h]
      _ ≤ (takeCols*projW).rank := Matrix.rank_mul_le_left _ _
      _ ≤ projW.rank := Matrix.rank_mul_le_right _ _
lemma coeff (x y : V) (j : L) :
    (star (tensor y x) ᵥ* cols) j=ip y (bell j *ᵥ star x) := by
  simp [ip,Matrix.vecMul,Matrix.mulVec,dotProduct,cols,tensor,
    Fintype.sum_prod_type,Fin.sum_univ_three]
  ring
lemma adj (u : I9 → ℂ) :
    takeCols *ᵥ u=(1/3:ℂ) • star (star u ᵥ* cols) := by
  rw [takeCols,Matrix.smul_mulVec]
  congr 1
  funext i
  simp [Matrix.mulVec,Matrix.vecMul,dotProduct,mul_comm]
lemma pform (x y : V) :
    star (tensor y x) ⬝ᵥ (projW *ᵥ tensor y x) =
      (1/3:ℂ)*((Q (rz x y)+Q (rj x y))+(Q (rx x y)+Q (rk x y))) := by
  rw [projW,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,adj,
    dotProduct_smul,smul_eq_mul]
  congr 1
  have sr (g : L → ℂ) : (∑ i, g i)=g 0+(g 1+(g 2+g 3)) := by
    simp [Fin.sum_univ_succ]
  simp only [dotProduct,sr,Pi.star_apply,coeff]
  change Q (rz x y)+(Q (rj x y)+(Q (rx x y)+Q (rk x y))) = _
  rw [add_assoc]
theorem fromTensor (x y : V) : prob projW y x=product x y := by
  rw [prob,pform]
  simp only [qnorm,← Complex.ofReal_add]
  rw [show (1/3:ℂ)=((1/3:ℝ):ℂ) by norm_num,reMul,Complex.ofReal_re]
  unfold product A
  ring

theorem maxP : projW.IsHermitian ∧ projW*projW=projW ∧ projW.rank=4 ∧
    IsGreatest {t : ℝ | ∃ y x : V, ip y y=1 ∧ ip x x=1 ∧ prob projW y x=t} (4/5) := by
  refine ⟨isProjector.1,isProjector.2.1,isProjector.2.2,?_,?_⟩
  · obtain ⟨x,n,b⟩ := attained
    exact ⟨x,x,n,n,(fromTensor x x).trans b⟩
  · rintro _ ⟨y,x,ny,nx,rfl⟩
    rw [fromTensor]
    exact productUpper x y nx ny
#print axioms four
#print axioms isProjector
#print axioms fromTensor
#print axioms maxP
end M1Weyl
end
