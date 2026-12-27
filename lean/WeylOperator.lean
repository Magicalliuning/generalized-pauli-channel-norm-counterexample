import WeylGram
import WeylUpper

/- The bound in operator form. A 3 by 3 adjugate identity avoids a
   dependence on eigenvalue selection or numerical eigensolvers. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section
namespace M1Weyl
open Matrix M1Pauli

def diff (r : ℂ) (T : M) := r • (1:M) - T
lemma trD (r : ℂ) (T : M) : (diff r T).trace = 3*r - T.trace := by
  rw [diff,trace_sub,trace_smul,trace_one]
  norm_num [K,smul_eq_mul]
  ring
lemma eD (r : ℂ) (T : M) : e2 (diff r T) = 3*r^2 - 2*r*T.trace + e2 T := by
  simp [e2,diff,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
  ring
lemma dD (r : ℂ) (T : M) :
    (diff r T).det=r^3-r^2*T.trace+r*e2 T-T.det := by
  simp [Matrix.det_fin_three,e2,diff,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
  ring

lemma cayley (H : M) :
    e2 H • H = H * diff H.trace H * H + H.det • (1:M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diff,e2,Matrix.det_fin_three,Matrix.mul_apply,Matrix.one_apply,
      Matrix.trace,Matrix.diag,Fin.sum_univ_succ] <;> ring

def D (a b c d : ℂ) := 1/2-A a b*A c d-‖a*b-c*d‖^2
def top (N : M) := diff (12/5) (gram N)
lemma invariants (a b c d : ℂ) (hn : A a b+A c d=1) :
    let H := top (N a b c d)
    H.trace=21/5 ∧
    e2 H = (↑(72/25+3*(1/2+D a b c d)) : ℂ) ∧
    H.det = (↑(rhs (D a b c d) - ‖a^3+b^3+(c^3+d^3)‖^2) : ℂ) := by
  have n : total a b c d = 1 := by
    unfold total
    simp only [qnorm]
    unfold A at hn
    exact_mod_cast hn
  dsimp only [top]
  rw [trD,eD,dD,trN,eN,detG,n]
  unfold rhs D A
  simp only [qnorm]
  push_cast
  exact ⟨by ring,by ring,by ring⟩

lemma selfIp (x : V) : 0 ≤ (ip x x).re := by
  have h : ip x x = Q (x 0) + (Q (x 1) + Q (x 2)) := by
    simp [ip,Q,dotProduct,Fin.sum_univ_succ,mul_comm]
  rw [h,qnorm,qnorm,qnorm,Complex.add_re,Complex.add_re]
  simp only [Complex.ofReal_re]
  positivity
lemma adjoint (R : M) (x y : V) :
    ip x (Rᴴ *ᵥ y) = ip (R *ᵥ x) y := by
  simp [ip,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring
lemma evalG (R : M) (x : V) : ip x (gram R *ᵥ x) = ip (R *ᵥ x) (R *ᵥ x) := by
  rw [gram,← Matrix.mulVec_mulVec,adjoint]
lemma evalAdd (R S : M) (x : V) :
    ip x ((R+S) *ᵥ x) = ip x (R *ᵥ x)+ip x (S *ᵥ x) := by
  rw [Matrix.add_mulVec,ip,ip,ip,dotProduct_add]
lemma evalScale (r : ℂ) (R : M) (x : V) :
    ip x ((r • R) *ᵥ x) = r * ip x (R *ᵥ x) := by
  rw [Matrix.smul_mulVec,ip,ip,dotProduct_smul,smul_eq_mul]
lemma evalDiff (r : ℂ) (R : M) (x : V) :
    ip x (diff r R *ᵥ x) = r * ip x x-ip x (R *ᵥ x) := by
  rw [diff,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  unfold ip
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
lemma posTop (R : M) (t : (top R).trace=21/5)
    (e d : ℝ) (he : e2 (top R)=(e:ℂ)) (hd : (top R).det=(d:ℂ))
    (ep : 0 < e) (dp : 0 ≤ d) (x : V) : 0 ≤ (ip x (top R *ᵥ x)).re := by
  let H := top R
  have sh : Hᴴ=H := by
    simp [H,top,diff,gram,Matrix.conjTranspose_smul]
  have mid : diff H.trace H = (9/5:ℂ) • (1:M)+gram R := by
    change H.trace • (1:M)-H = _
    rw [show H.trace=21/5 from t]
    unfold H top diff
    module
  have he' : e2 H=(e:ℂ) := he
  have hd' : H.det=(d:ℂ) := hd
  have h := congrArg (fun S : M => ip x (S *ᵥ x)) (cayley H)
  have sandwich (B : M) :
      ip x ((H*B*H) *ᵥ x) = ip (H *ᵥ x) (B *ᵥ (H *ᵥ x)) := by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← adjoint,sh]
  rw [evalScale,evalAdd,sandwich,mid,evalAdd,evalScale,Matrix.one_mulVec,
    evalG,evalScale,Matrix.one_mulVec,he',hd'] at h
  have g := congrArg Complex.re h
  change 0 ≤ (ip x (H *ᵥ x)).re
  simp only [reMul,Complex.add_re] at g
  have q : (9/5:ℂ) = ((9/5:ℝ):ℂ) := by norm_num
  rw [q,reMul] at g
  apply nonneg_of_mul_nonneg_right _ ep
  rw [g]
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (selfIp _)) (selfIp _))
    (mul_nonneg dp (selfIp _))

theorem action (a b c d : ℂ) (hn : A a b+A c d=1)
    (x : V) (nx : ip x x=1) :
    (ip (N a b c d *ᵥ x) (N a b c d *ᵥ x)).re ≤ 12/5 := by
  have bnd : ‖a^3+b^3+(c^3+d^3)‖^2 ≤ rhs (D a b c d) := W1 a b c d hn
  have e : 0 < 72/25+3*(1/2+D a b c d) := by
    unfold rhs at bnd
    linarith [sq_nonneg ‖a^3+b^3+(c^3+d^3)‖]
  obtain ⟨t,i,j⟩ := invariants a b c d hn
  have p := posTop _ t _ _ i j e (sub_nonneg.mpr bnd) x
  rw [top,evalDiff,evalG,nx,mul_one,Complex.sub_re] at p
  have hr : (12/5:ℂ).re=12/5 := by norm_num
  exact sub_nonneg.mp (hr ▸ p)

lemma cauchy (y x : V) (ny : ip y y=1) : ‖ip y x‖^2 ≤ (ip x x).re := by
  have ident (z : ℂ) :
      ip (x-z • y) (x-z • y) =
        ip x x - z*ip x y - star z*ip y x + Q z*ip y y := by
    simp [ip,dotProduct,Fin.sum_univ_succ,Q]
    ring
  have h := selfIp (x-(ip y x) • y)
  rw [ident,ny,mul_one,flip y x,show ∀ t, star t*t=Q t from fun t => mul_comm _ _] at h
  have v (t z : ℂ) : t-z*star z-Q z+Q z=t-Q z := by unfold Q;ring
  rw [v,qnorm,Complex.sub_re,Complex.ofReal_re] at h
  exact sub_nonneg.mp h

theorem sandwichBound (a b c d : ℂ) (hn : A a b+A c d=1)
    (x y : V) (nx : ip x x=1) (ny : ip y y=1) :
    ‖ip y (N a b c d *ᵥ x)‖^2 ≤ 12/5 :=
  (cauchy y _ ny).trans (action a b c d hn x nx)
#print axioms cayley
#print axioms invariants
#print axioms posTop
#print axioms action
#print axioms sandwichBound
end M1Weyl
end
