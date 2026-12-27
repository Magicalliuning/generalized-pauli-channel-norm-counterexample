import WeylOperator

/- The product quantity is the sum of the four squared coordinate
   functionals divided by their common squared Frobenius length. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace M1Weyl
open Matrix M1Pauli
open scoped Real

theorem dualBound (u v w t : ℂ)
    (b : ∀ a b c d : ℂ, A a b+A c d=1 →
      ‖a*u+b*v+(c*w+d*t)‖^2 ≤ 12/5) :
    A u v + A w t ≤ 12/5 := by
  let s := A u v + A w t
  have n : 0 ≤ s := by unfold s A;positivity
  by_cases z : s=0
  · change s ≤ _
    rw [z]
    norm_num
  let r := √s
  have pr : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne n (Ne.symm z))
  have root : r^2=s := Real.sq_sqrt n
  let f := fun x : ℂ => star x / (r:ℂ)
  have hf (x : ℂ) : ‖f x‖^2=‖x‖^2/s := by
    rw [show f x=star x/(r:ℂ) from rfl,norm_div,norm_star,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos pr,div_pow,root]
  have unit : A (f u) (f v) + A (f w) (f t) = 1 := by
    unfold A
    simp only [hf,← add_div]
    exact div_self z
  have prod (x : ℂ) : f x*x=(↑(‖x‖^2):ℂ)/(r:ℂ) := by
    rw [← qnorm, Q,show f x=star x/(r:ℂ) from rfl]
    ring
  have sum : f u*u+f v*v+(f w*w+f t*t)=(r:ℂ) := by
    simp only [prod,← add_div,← Complex.ofReal_add]
    change (s:ℂ)/(r:ℂ)=(r:ℂ)
    rw [← root,Complex.ofReal_pow]
    exact (div_eq_iff (Complex.ofReal_ne_zero.mpr pr.ne')).mpr (pow_two _)
  have p := b _ _ _ _ unit
  rw [sum,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pr,root] at p
  exact p

def rz (x y : V) := ip y (N 1 0 0 0 *ᵥ star x)
def rj (x y : V) := ip y (N 0 1 0 0 *ᵥ star x)
def rx (x y : V) := ip y (N 0 0 1 0 *ᵥ star x)
def rk (x y : V) := ip y (N 0 0 0 1 *ᵥ star x)
def product (x y : V) :=
  (A (rz x y) (rj x y)+A (rx x y) (rk x y))/3

lemma linear (x y : V) (a b c d : ℂ) :
    ip y (N a b c d *ᵥ star x) =
      a*rz x y+b*rj x y+(c*rx x y+d*rk x y) := by
  simp [ip,dotProduct,Fin.sum_univ_succ,N,pn,rz,rj,rx,rk,Matrix.mulVec]
  ring
lemma selfStar (x : V) : ip (star x) (star x)=ip x x := by
  simp [ip,dotProduct,Fin.sum_univ_succ,mul_comm]
theorem productUpper (x y : V) (nx : ip x x=1) (ny : ip y y=1) :
    product x y ≤ 4/5 := by
  have u := dualBound (rz x y) (rj x y) (rx x y) (rk x y) fun a b c d h => by
    rw [← linear]
    exact sandwichBound a b c d h _ _ (by rw [selfStar,nx]) ny
  unfold product
  linarith only [u]

lemma rescale (x : V) (r : ℂ) (h : star r=r) (U : M) :
    ip (r • x) (U *ᵥ star (r • x)) = r^2 * ip x (U *ᵥ star x) := by
  simp only [star_smul,h,Matrix.mulVec_smul,ip,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring
lemma raw (a b c d : ℂ) :
    ip (long z) (N a b c d *ᵥ star (long z)) =
      (a+b)*(36-(star z)^2)+(c+d)*(12*star z+(star z)^2) := by
  simp [ip,dotProduct,Fin.sum_univ_succ,N,pn,Matrix.mulVec,long,conjSix]
  simp only [toStar]
  linear_combination ((a+b)*star z^2)*ws
lemma pq : Q (36-(star z)^2)=2160 ∧ Q (12*star z+(star z)^2)=2160 := by
  constructor
  · rw [show Q (36-(star z)^2)=36^2-36*((z+star z)^2-2*(z*star z))+
        (z*star z)^2 by simp [Q];ring,sumZ,normZ]
    norm_num
  · rw [show Q (12*star z+(star z)^2)=
        z*star z*(144+12*(z+star z)+z*star z) by simp [Q];ring,sumZ,normZ]
    norm_num

theorem attained : ∃ x : V, ip x x=1 ∧ product x x=4/5 := by
  let r : ℂ := (↑(√60) : ℂ)⁻¹
  have realr : star r=r := by simp [r]
  have h : r^2 = 1/60 := by
    unfold r
    rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨r • long z,?_,?_⟩
  · simp only [ip,star_smul,realr,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    change r*(r*ip (long z) (long z))=1
    rw [←mul_assoc,← pow_two,h,(longData z sumZ normZ).1]
    norm_num
  have shrink (p : ℂ) (hp : Q p=2160) : ‖r^2*p‖^2=3/5 := by
    apply Complex.ofReal_injective
    rw [← qnorm,qmul,h,hp]
    norm_num [Q]
  have d := shrink _ pq.1
  have e := shrink _ pq.2
  simp only [product,A,rz,rj,rx,rk,rescale _ _ realr,raw,
    add_zero,zero_add,zero_mul,one_mul,d,e]
  norm_num

theorem best : IsGreatest {t : ℝ | ∃ x y : V, ip x x=1 ∧ ip y y=1 ∧ product x y=t} (4/5) := by
  obtain ⟨x,n,b⟩ := attained
  refine ⟨⟨x,x,n,n,b⟩,?_⟩
  rintro _ ⟨u,v,hu,hv,rfl⟩
  exact productUpper _ _ hu hv
#print axioms dualBound
#print axioms productUpper
#print axioms attained
#print axioms best
end M1Weyl
end
