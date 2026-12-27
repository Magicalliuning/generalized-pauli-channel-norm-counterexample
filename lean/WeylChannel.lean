import WeylProduct
/- Verify the conversion from the projective four-coordinate formula to
   the normalized rank-one tests used by the channel formulas. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
namespace M1Weyl
open Matrix M1Pauli

def uval (x y : V) := (ray y * channel B (ray x)).trace.re
def zbase (x y : V) (k : K) := star (y k)*x k
lemma ip3 (x y : V) : ip y x=zbase x y 0+zbase x y 1+zbase x y 2 := by
  simp [ip,dotProduct,Fin.sum_univ_three,zbase,add_assoc]
lemma rz3 (x y : V) :
    rz (star x) y=pn (zbase x y 0) (zbase x y 1) (zbase x y 2) ∧
    rj (star x) y=pn (zbase x y 0) (zbase x y 2) (zbase x y 1) := by
  simp [ip,rz,rj,N,dotProduct,Matrix.mulVec,Fin.sum_univ_three,pn,zbase]
  constructor <;> ring

theorem diagMix (x y : V) (nx : ip x x=1) (ny : ip y y=1) :
    Q (ip y x)+Q (rz (star x) y)+Q (rj (star x) y) = 3*mix e x y := by
  have i := rz3 x y
  rw [ip3,i.1,i.2,power3]
  have g (k : K) : Q (zbase x y k)=pr (e k) x*pr (e k) y := by
    rw [zbase,qmul,qstar]
    simp only [pr,sizeE,nx,ny]
    simp [oneE,Q,M1Pauli.sq,mul_comm]
  simp only [mix,Fin.sum_univ_three,g,add_assoc]

def amp (x y : V) (k : K) := ip (f 0 k) x * ip y (f 0 k)
lemma amps (x y : V) :
    let d := ip y x
    let p := rx (star x) y
    let q := rk (star x) y
    amp x y 0 = d+q+p ∧ amp x y 1=pn d q p ∧ amp x y 2=pn d p q := by
  simp [amp,ip,rx,rk,N,Matrix.mulVec,dotProduct,Fin.sum_univ_three,pn,f,w]
  simp only [toStar]
  constructor
  · ring
  constructor
  · linear_combination (x 1*star (y 1)+x 2*star (y 2))*wn +
      (x 2*star (y 1))*w2+(x 1*star (y 2))*v2
  · linear_combination (x 1*star (y 1)+x 2*star (y 2))*wn +
      (x 1*star (y 2))*w2+(x 2*star (y 1))*v2

theorem shiftMix (x y : V) (nx : ip x x=1) (ny : ip y y=1) :
    Q (ip y x)+Q (rx (star x) y)+Q (rk (star x) y) = 3*mix (f 0) x y := by
  have g (k : K) : pr (f 0 k) x*pr (f 0 k) y=Q (amp x y k)/9 := by
    rw [amp,qmul,flip (f 0 k) y,qstar]
    simp only [pr,nx,ny,sizeF,inv_one,Q,M1Pauli.sq]
    ring
  obtain ⟨i,j,k⟩ := amps x y
  have ell := power3 (ip y x) (rk (star x) y) (rx (star x) y)
  simp only [mix,Fin.sum_univ_three,g,i,j,k]
  linear_combination -(1/3:ℂ)*ell

theorem relation (x y : V) (nx : ip x x=1) (ny : ip y y=1) :
    4*uval x y=3*product (star x) y := by
  have v : pr x y = Q (ip y x) := by
    rw [flip x y,qstar]
    simp [pr,nx,ny,Q,M1Pauli.sq]
  have h : 4*(ray y * channel B (ray x)).trace =
      Q (rz (star x) y)+Q (rj (star x) y)+(Q (rx (star x) y)+Q (rk (star x) y)) := by
    rw [chanTrace,v]
    linear_combination -(diagMix x y nx ny) - shiftMix x y nx ny
  simp only [qnorm,← Complex.ofReal_add] at h
  have g := congrArg Complex.re h
  simp only [Complex.mul_re,Complex.ofReal_re] at g
  norm_num at g
  unfold uval product A
  linarith only [g]

theorem channelMaximum :
    IsGreatest {p : ℝ | ∃ x y : V, ip x x=1 ∧ ip y y=1 ∧ uval x y=p} (3/5) := by
  constructor
  · obtain ⟨v,n,b⟩ := attained
    have c : ip (star v) (star v)=1 := by rw [selfStar,n]
    have h := relation _ _ c n
    rw [star_star,b] at h
    exact ⟨star v,v,c,n,by linarith only [h]⟩
  · rintro _ ⟨x,y,n,m,rfl⟩
    have c : ip (star x) (star x)=1 := by rw [selfStar,n]
    linarith only [relation _ _ n m,productUpper _ _ c m]
#print axioms diagMix
#print axioms shiftMix
#print axioms relation
#print axioms channelMaximum
end M1Weyl
end
