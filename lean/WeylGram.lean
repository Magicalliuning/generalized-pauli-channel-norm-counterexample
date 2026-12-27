import PauliAudit

/- Direct 3 by 3 identities for the four Weyl directions. Coefficients
   are unrestricted here. Each of the three principal minors is included. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace M1Weyl
open Matrix M1Pauli

def Q (x : ℂ) := x * star x
lemma qstar (x : ℂ) : Q (star x) = Q x := by simp [Q,mul_comm]
lemma qmul (x y : ℂ) : Q (x*y) = Q x * Q y := by simp only [Q,star_mul]; ring
lemma qnorm (x : ℂ) : Q x = (↑(‖x‖^2) : ℂ) := by
  rw [Q, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
lemma wn : ω*star ω = 1 := wu 1
lemma ws : ω+star ω = -1 := by
  have v := wp 0 1
  change star (1:ℂ)*ω + star ω*1 = _ at v
  simpa using v
lemma wo : star ω = -1-ω := by linear_combination ws
lemma w2 : ω^2 = star ω := by
  linear_combination ω*ws - wn - ws
lemma w3 : ω^3 = 1 := by rw [pow_succ,w2,mul_comm,wn]
lemma w4 : ω^4 = ω := by rw [pow_succ,w3,one_mul]
lemma w5 : ω^5 = star ω := by rw [pow_succ,w4,← pow_two,w2]
lemma w6 : ω^6 = 1 := by rw [show (6:ℕ) = 3*2 by rfl,pow_mul,w3,one_pow]
lemma v2 : star ω ^2 = ω := by
  simpa only [star_pow,star_star] using congrArg (star : ℂ → ℂ) w2

def pn (x a b : ℂ) := x+a*ω+b*star ω
lemma sum3 (x a b : ℂ) : (x+a+b)+pn x a b+pn x b a=3*x := by
  unfold pn
  linear_combination (a+b)*ws
lemma pair3 (x a b : ℂ) :
    (x+a+b)*pn x a b+pn x a b*pn x b a+pn x b a*(x+a+b)=3*(x^2-a*b) := by
  unfold pn
  linear_combination (2*x*(a+b)+a^2+b^2+2*a*b)*ws +
    a*b*(w2+v2+ws) + (a^2+b^2)*wn
lemma prod3 (a b : ℂ) : (a+b)*pn 0 a b*pn 0 b a = a^3+b^3 := by
  unfold pn
  linear_combination (a+b)*((a^2+b^2)*wn+a*b*(w2+v2+ws))
lemma power3 (x a b : ℂ) :
    Q (x+a+b)+Q (pn x a b)+Q (pn x b a)=3*(Q x+Q a+Q b) := by
  simp only [pn,Q,star_add,star_mul,star_star]
  linear_combination ((a+b)*star x+x*(star a+star b))*ws +
    2*(a*star a+b*star b)*wn + (a*star b+b*star a)*(w2+v2+ws)

def N (a b c d : ℂ) : M :=
  !![a+b,c,d; d,pn 0 a b,c; c,d,pn 0 b a]
def gram (A : M) := Aᴴ*A
def e2 (T : M) := T 0 0*T 1 1+T 1 1*T 2 2+T 2 2*T 0 0 -
  (T 0 1*T 1 0+T 1 2*T 2 1+T 2 0*T 0 2)
def total (a b c d : ℂ) := Q a+Q b+(Q c+Q d)
def u (a b c d : ℂ) := star b*c+star d*a*ω
def v (a b c d : ℂ) := star a*c+star d*b*star ω

lemma toStar (x : ℂ) : (starRingEnd ℂ) x = star x := rfl
lemma ds (a b c d : ℂ) :
    let T := gram (N a b c d)
    let s := total a b c d
    T 0 0 = s+star a*b+star b*a ∧
    T 1 1 = pn s (star a*b) (star b*a) ∧
    T 2 2 = pn s (star b*a) (star a*b) := by
  simp [gram,N,Matrix.mul_apply,Fin.sum_univ_succ,total,Q,pn]
  simp only [toStar]
  constructor
  · ring
  constructor
  · linear_combination (a*star a+b*star b)*wn + (star a*b)*v2 + (star b*a)*w2
  · linear_combination (a*star a+b*star b)*wn + (star a*b)*w2 + (star b*a)*v2
lemma os (a b c d : ℂ) :
    let T := gram (N a b c d)
    let x := star c*d
    T 0 1 = x+u a b c d+v a b c d ∧
    T 1 2 = pn x (u a b c d) (v a b c d) ∧
    T 2 0 = pn x (v a b c d) (u a b c d) := by
  simp [gram,N,Matrix.mul_apply,Fin.sum_univ_succ,u,v,pn]
  simp only [toStar]
  constructor
  · ring
  constructor
  · linear_combination -(star d*a)*w2 - (star d*b)*v2
  · linear_combination -(star d*(a+b))*wn
lemma os2 (a b c d : ℂ) :
    Q (u a b c d)+Q (v a b c d) =
    (Q a+Q b)*(Q c+Q d)+Q (a*b-c*d)-Q (a*b)-Q (c*d) := by
  simp only [u,v,Q,star_add,star_sub,star_mul,star_star]
  linear_combination (a*star a+b*star b)*d*star d*wn +
    (a*b*star c*star d+c*d*star a*star b)*ws

theorem detN (a b c d : ℂ) : (N a b c d).det=a^3+b^3+(c^3+d^3) := by
  have s : (a+b)+pn 0 a b+pn 0 b a=0 := by simpa using sum3 0 a b
  simp [N,Matrix.det_fin_three]
  linear_combination prod3 a b - c*d*s
theorem trN (a b c d : ℂ) : (gram (N a b c d)).trace=3*total a b c d := by
  obtain ⟨i,j,k⟩ := ds a b c d
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_three,i,j,k]
  simpa only [add_assoc] using sum3 (total a b c d) (star a*b) (star b*a)
lemma revG (A : M) (i j : K) : gram A j i = star (gram A i j) := by
  have h : (gram A)ᴴ=gram A := by simp [gram]
  exact (congrArg (fun T : M => T j i) h).symm
theorem eN (a b c d : ℂ) : e2 (gram (N a b c d))=
    3*((total a b c d)^2-(Q a+Q b)*(Q c+Q d)-Q (a*b-c*d)) := by
  obtain ⟨i,j,k⟩ := ds a b c d
  obtain ⟨l,m,n⟩ := os a b c d
  rw [e2,revG _ 0 1,revG _ 1 2,revG _ 2 0,← Q,← Q,← Q,i,j,k,l,m,n,pair3,power3]
  rw [add_assoc (Q (star c*d)),os2,qmul (star c),qstar,qmul a,qmul c]
  unfold Q
  ring

theorem detG (a b c d : ℂ) :
    (gram (N a b c d)).det=Q (a^3+b^3+(c^3+d^3)) := by
  rw [gram,Matrix.det_mul,Matrix.det_conjTranspose,detN]
  exact mul_comm _ _
#print axioms detN
#print axioms trN
#print axioms eN
#print axioms detG
end M1Weyl
end
