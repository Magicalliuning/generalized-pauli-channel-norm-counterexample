import Mathlib
/- The nonlinear part of the rank-four Weyl determinant bound. The output
   is the scalar inequality W1, not the APPT/AS theorem. The complex phase
   comparison below uses unit complex numbers rather than trigonometry. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open scoped Real ComplexConjugate
namespace M1Weyl

lemma reMul (x : ℝ) (z : ℂ) : ((x:ℂ)*z).re = x*z.re := by simp [Complex.mul_re]
lemma starC (x : ℝ) : star (x:ℂ) = (x:ℂ) := by simp

def T (h : ℝ) := (1 + 3*h - 4*h^3)/2
def loss (A U : ℝ) := A^2/4-U^2
def shift (A B U V : ℝ) := A*B/2-2*U*V
def gap (A B U V H : ℝ) := 1/2-A*B-(U^2+V^2-2*H)
def rhs (g : ℝ) := 18/125 + 36/5*g

lemma pairSmall {A U X c : ℝ} (hA : 11/30 ≤ A) (hu : 0 ≤ U) (hU : U ≤ A/2)
    (hc : -1 ≤ c) (hx : X^2 ≤ A^3-3*A*U^2+2*U^3*c) :
    X^2 ≤ A^3 * (1/4+c/4+(4050/121)*loss A U) := by
  have ha : 0 < A := by linarith
  have h₁ : 0 ≤ A^2/4-U^2 := by nlinarith
  have h₂ : 0 ≤ A^3/8-U^3 := by
    have p := mul_nonneg (sub_nonneg.mpr hU)
      (show 0 ≤ (A/2)^2+A/2*U+U^2 by positivity)
    nlinarith only [p]
  have h₃ : X^2 ≤ A^3/4 + A^3*c/4 + (9/2)*A*(A^2/4-U^2) := by
    nlinarith only [hx, mul_nonneg h₂ (show 0 ≤ c+1 by linarith),
      mul_nonneg (sq_nonneg (U-A/2)) (show 0 ≤ U+A/4 by positivity)]
  have low : 0 ≤ A^2-121/900 := by nlinarith
  unfold loss
  nlinarith only [h₃, mul_nonneg (mul_nonneg low ha.le) h₁]

lemma weighted {A B X Y r s : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hx : X^2 ≤ A*r) (hy : Y^2 ≤ B*s) :
    (X+Y)^2 ≤ (A+B)*(r+s) := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  nlinarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ (A+B)*B by positivity),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ (A+B)*A by positivity),
    sq_nonneg (B*X-A*Y)]

lemma shiftNonneg {A B U V : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V)
    (ua : U ≤ A/2) (vb : V ≤ B/2) : 0 ≤ shift A B U V := by
  unfold shift
  nlinarith only [mul_le_mul ua vb hv (hu.trans ua)]
lemma shiftSmall {A B U V : ℝ} (ha : 11/30 ≤ A) (hb : 11/30 ≤ B)
    (h : A+B=1) (ea : 0 ≤ loss A U) (eb : 0 ≤ loss B V) :
    (11/19)*(loss A U + loss B V) ≤ shift A B U V := by
  have pa : 0 < A := by linarith
  have pb : 0 < B := by linarith
  have ba : 0 ≤ B-11/19*A := by linarith
  have ab : 0 ≤ A-11/19*B := by linarith
  apply le_of_mul_le_mul_left _ (mul_pos pa pb)
  unfold shift
  unfold loss at *
  nlinarith only [mul_nonneg (mul_nonneg ba pb.le) ea, mul_nonneg (mul_nonneg ab pa.le) eb,
    sq_nonneg (B*U-A*V)]

lemma lowerGap {A B U V H h : ℝ} (total : A+B=1)
    (p : H=U*V*(2*h^2-1)) :
    gap A B U V H = (A-1/2)^2+A*B*h^2+loss A U+loss B V+
      (1-2*h^2)*shift A B U V := by
  rw [p,show B=1-A by linarith]
  unfold gap shift loss
  ring

lemma far {A B E h g Y : ℝ} (sab : A+B=1) (an : 0 ≤ A) (bn : 0 ≤ B) (en : 0 ≤ E)
    (hb : Y ≤ 1/4+(A-1/2)^2+2*E)
    (hg : (A-1/2)^2+A*B*h^2+E ≤ g)
    (out : (2/15)^2 ≤ (A-1/2)^2 ∨ (4/15)^2 ≤ h^2) : Y ≤ rhs g := by
  unfold rhs
  by_cases b : (2/15)^2 ≤ (A-1/2)^2
  · nlinarith only [b,en,hb,hg,mul_nonneg (mul_nonneg an bn) (sq_nonneg h)]
  · have ab : 1/4-(2/15)^2 ≤ A*B := by
      rw [show B=1-A by linarith]
      nlinarith only [b]
    have l := mul_le_mul ab (out.resolve_left b) (by norm_num) (mul_nonneg an bn)
    nlinarith only [l,hb,hg,en,sq_nonneg (A-1/2)]

lemma close {u h E g Y : ℝ} (hu : 0 ≤ u) (bu : u ≤ (2/15)^2)
    (hh : 0 ≤ h) (bh : h ≤ 4/15) (he : 0 ≤ E)
    (hg : u + (1/4-u)*h^2 + E + (193/225)*(11/19)*E ≤ g)
    (hy : Y ≤ (1/4+3*u)*(T h + (4050/121)*E)) :
    Y ≤ rhs g := by
  have th : T h ≤ 1 := by
    unfold T
    linarith [show 0 ≤ h^3 by positivity]
  have uy : Y ≤ T h/4 + 3*u + (91/300)*(4050/121)*E := by
    nlinarith only [hy,mul_le_mul_of_nonneg_left th hu,
      mul_le_mul_of_nonneg_right bu he]
  have lg : h^2/4 + (209/225)*u + E + (193/225)*(11/19)*E ≤ g := by
    nlinarith only [hg,mul_le_mul_of_nonneg_left (show h^2 ≤ 16/225 by nlinarith) hu]
  have tail := mul_nonneg (sq_nonneg (h-1/10)) (show 0 ≤ 19/10+h/2 by positivity)
  unfold T at uy
  unfold rhs
  nlinarith only [hu,he,uy,lg,tail]

lemma scalar {A B U V t h c d X Y : ℝ}
    (norm : A+B=1) (an : 0 ≤ A) (bn : 0 ≤ B)
    (un : 0 ≤ U) (vn : 0 ≤ V) (ua : U ≤ A/2) (vb : V ≤ B/2)
    (hn : 0 ≤ h) (ht : h^2 = (1+t)/2)
    (clo : -1 ≤ c) (dlo : -1 ≤ d)
    (phase : h ≤ 4/15 → c+d ≤ 2*(3*h-4*h^3))
    (bnd : (X+Y)^2 ≤ 1/4+(A-1/2)^2+2*(loss A U+loss B V))
    (bx : X^2 ≤ A^3-3*A*U^2+2*U^3*c)
    (by' : Y^2 ≤ B^3-3*B*V^2+2*V^3*d) :
    (X+Y)^2 ≤ rhs (gap A B U V (U*V*t)) := by
  have ea : 0 ≤ loss A U := by unfold loss; nlinarith
  have eb : 0 ≤ loss B V := by unfold loss; nlinarith
  have bs : B=1-A := by linarith
  have ab : A*B=1/4-(A-1/2)^2 := by rw [bs]; ring
  by_cases ts : 0 ≤ t
  · have e : (X+Y)^2 ≤ 1 := by
      unfold loss at bnd
      rw [bs] at bnd
      nlinarith only [bnd,sq_nonneg U,sq_nonneg V,mul_nonneg an bn,ab]
    have q : 1/8 ≤ gap A B U V (U*V*t) := by
      unfold gap
      unfold loss at ea eb
      rw [bs] at eb ⊢
      nlinarith only [ea,eb,mul_nonneg (mul_nonneg un vn) ts,sq_nonneg (A-1/2)]
    unfold rhs
    linarith only [e,q]
  have l := lowerGap (U:=U) (V:=V) (h:=h) (H:=U*V*t) norm
    (by rw [show 2*h^2-1 = t by linarith])
  have hs : 0 ≤ 1-2*h^2 := by linarith
  have w : 0 ≤ (1-2*h^2)*shift A B U V :=
    mul_nonneg hs (shiftNonneg un vn ua vb)
  by_cases out : (2/15)^2 ≤ (A-1/2)^2 ∨ (4/15)^2 ≤ h^2
  · exact far norm an bn (add_nonneg ea eb) bnd (by linarith only [l,w]) out
  push Not at out
  have ha : 11/30 ≤ A := by nlinarith [out.1]
  have hb : 11/30 ≤ B := by nlinarith [out.1]
  have bh : h ≤ 4/15 := by nlinarith [out.2]
  have hi := shiftSmall ha hb norm ea eb
  have hw := mul_le_mul hi (show 193/225 ≤ 1-2*h^2 by nlinarith [out.2])
    (by norm_num) (shiftNonneg un vn ua vb)
  apply close (u:=(A-1/2)^2) (h:=h) (E:=loss A U+loss B V)
    (sq_nonneg _) out.1.le hn bh (add_nonneg ea eb)
  · rw [← ab]
    linarith only [hw,l]
  · have u := pairSmall ha un ua clo bx
    have v := pairSmall hb vn vb dlo by'
    have ha' : 0 < A^3 := by
      have : 0 < A := by linarith
      positivity
    have hb' : 0 < B^3 := by
      have : 0 < B := by linarith
      positivity
    refine (weighted ha' hb' u v).trans ?_
    rw [show A^3+B^3=1/4+3*(A-1/2)^2 by rw [bs]; ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold T
    linarith only [phase bh]

lemma ns (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring
lemma nsum (x y : ℂ) : ‖x+y‖^2=‖x‖^2+‖y‖^2+2*(x*star y).re := by
  rw [ns,ns,ns,Complex.star_def]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring
lemma nsub (x y : ℂ) : ‖x-y‖^2=‖x‖^2+‖y‖^2-2*(x*star y).re := by
  rw [ns,ns,ns,Complex.star_def]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring
lemma unitPhase (x : ℂ) : ∃ z : ℂ, ‖z‖=1 ∧ x=(‖x‖:ℂ)*z := by
  by_cases h : x=0
  · subst x
    exact ⟨1,by simp,by simp⟩
  have u : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h
  refine ⟨x/(‖x‖:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self u]
  · have hn : (‖x‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr u
    field_simp
lemma turn (x : ℂ) : ∃ r : ℂ, ‖r‖=1 ∧ r*x=(‖x‖:ℂ) := by
  obtain ⟨z,hz,hr⟩ := unitPhase x
  refine ⟨star z,by rw [norm_star,hz],?_⟩
  calc
    star z*x = (‖x‖:ℂ)*(z*star z) := by
      calc
        _ = star z*((‖x‖:ℂ)*z) := congrArg (star z * ·) hr
        _ = _ := by ring
    _ = (‖x‖:ℂ) := by rw [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,hz]; norm_num
lemma c3 (x : ℂ) (hx : ‖x‖=1) : (x^3).re=4*x.re^3-3*x.re := by
  have p := ns x
  rw [hx] at p
  rw [pow_succ,pow_two]
  simp only [Complex.mul_re,Complex.mul_im]
  nlinarith only [congrArg (x.re * ·) p]

lemma capPhase (r z w : ℂ) (h : ℝ) (nr : ‖r‖=1) (nz : ‖z‖=1) (nw : ‖w‖=1)
    (hn : 0 ≤ h) (bh : h ≤ 4/15) (p : h^2=(1+(z*star w).re)/2) :
    (r^2*z^3).re+(r^2*w^3).re ≤ 2*(3*h-4*h^3) := by
  have l : ‖z*star w‖=1 := by rw [norm_mul,norm_star,nz,nw,one_mul]
  have q : ‖z^3+w^3‖^2=(2*(3*h-4*h^3))^2 := by
    rw [nsum, norm_pow, norm_pow, nz, nw, star_pow, ← mul_pow,c3 _ l,
      show (z*star w).re = 2*h^2-1 by linarith]
    ring
  have g : 0 ≤ 2*(3*h-4*h^3) := by
    nlinarith only [mul_nonneg hn (show 0 ≤ 3-4*h^2 by nlinarith)]
  have v := Complex.re_le_norm (r^2*(z^3+w^3))
  rw [norm_mul,norm_pow,nr,one_pow,one_mul,mul_add,Complex.add_re] at v
  exact v.trans (by nlinarith only [q,g,norm_nonneg (z^3+w^3)])

def A (a b : ℂ) := ‖a‖^2 + ‖b‖^2
lemma am (a b : ℂ) : ‖a*b‖ ≤ A a b/2 := by
  rw [norm_mul,A]; nlinarith only [sq_nonneg (‖a‖-‖b‖)]
lemma phaseReal (r z : ℂ) (nr : ‖r‖=1) (nz : ‖z‖=1) : -1 ≤ (r^2*z^3).re := by
  have b := (abs_le.mp (Complex.abs_re_le_norm (r^2*z^3))).1
  rw [norm_mul,norm_pow,norm_pow,nr,nz,one_pow,one_pow,mul_one] at b
  exact b
lemma pairProj (r a b z : ℂ) (nr : ‖r‖=1) (hf : a*b=(‖a*b‖:ℂ)*z) :
    (r*(a^3+b^3)).re^2 ≤
      A a b^3-3*A a b*‖a*b‖^2 + 2*‖a*b‖^3 * (r^2*z^3).re := by
  let y := r*a^3 + star (r*b^3)
  have hy : (r*(a^3+b^3)).re=y.re := by
    simp only [y,mul_add,Complex.add_re,Complex.star_def,Complex.conj_re]
  have h : (r*(a^3+b^3)).re^2 ≤ ‖y‖^2 := by
    rw [hy,ns]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hc : r*a^3*(r*b^3) = ((‖a*b‖:ℂ)^3)*(r^2*z^3) := by
    calc
      _ = r^2*(a*b)^3 := by ring
      _ = _ := by
        conv_lhs => rw [hf]
        ring
  refine h.trans_eq ?_
  unfold y
  rw [nsum,star_star,hc,norm_star,norm_mul,norm_mul,nr,one_mul,one_mul,
      norm_pow,norm_pow,← Complex.ofReal_pow,reMul]
  rw [A,norm_mul]
  ring

lemma cubeCS (a b c d : ℂ) (norm : A a b+A c d=1) :
    ‖a^3+b^3+(c^3+d^3)‖^2 ≤
      1/4+(A a b-1/2)^2+2*(loss (A a b) ‖a*b‖+loss (A c d) ‖c*d‖) := by
  have bd := (norm_add_le (a^3+b^3) (c^3+d^3)).trans
    (add_le_add (norm_add_le (a^3) (b^3)) (norm_add_le (c^3) (d^3)))
  simp only [norm_pow] at bd
  have h := pow_le_pow_left₀ (norm_nonneg _) bd 2
  have ell : (‖a‖^3+‖b‖^3+(‖c‖^3+‖d‖^3))^2 ≤
      (A a b+A c d)*(‖a‖^4+‖b‖^4+‖c‖^4+‖d‖^4) := by
    unfold A
    nlinarith only [sq_nonneg (‖a‖*‖b‖^2-‖b‖*‖a‖^2),
      sq_nonneg (‖a‖*‖c‖^2-‖c‖*‖a‖^2),sq_nonneg (‖a‖*‖d‖^2-‖d‖*‖a‖^2),
      sq_nonneg (‖b‖*‖c‖^2-‖c‖*‖b‖^2),sq_nonneg (‖b‖*‖d‖^2-‖d‖*‖b‖^2),
      sq_nonneg (‖c‖*‖d‖^2-‖d‖*‖c‖^2)]
  rw [norm,one_mul] at ell
  have g (u v : ℂ) : ‖u‖^4+‖v‖^4=A u v^2/2 + 2*loss (A u v) ‖u*v‖ := by
    rw [norm_mul]; unfold A loss; ring
  refine (h.trans ell).trans_eq ?_
  rw [add_assoc (‖a‖^4+‖b‖^4),g,g]
  have q : A c d=1-A a b := by linarith
  rw [q]
  ring

theorem W1 (a b c d : ℂ) (norm : (‖a‖^2+‖b‖^2)+(‖c‖^2+‖d‖^2)=1) :
    ‖a^3+b^3+(c^3+d^3)‖^2 ≤
      18/125 + 36/5*(1/2-(‖a‖^2+‖b‖^2)*(‖c‖^2+‖d‖^2)-‖a*b-c*d‖^2) := by
  let F := a^3+b^3+(c^3+d^3)
  obtain ⟨r,nr,hr⟩ := turn F
  obtain ⟨z,nz,hz⟩ := unitPhase (a*b)
  obtain ⟨w,nw,hw⟩ := unitPhase (c*d)
  let t := (z*star w).re
  have tl : -1 ≤ t := by
    have g := (abs_le.mp (Complex.abs_re_le_norm (z*star w))).1
    rw [norm_mul,norm_star,nz,nw,one_mul] at g
    exact g
  let h := √((1+t)/2)
  have hn : 0 ≤ h := Real.sqrt_nonneg _
  have ht : h^2=(1+t)/2 := Real.sq_sqrt (by linarith)
  have pp : (a*b*star (c*d)).re = ‖a*b‖*‖c*d‖*t := by
    calc
      _ = (((‖a*b‖:ℂ)*z)*star ((‖c*d‖:ℂ)*w)).re := by
        conv_lhs => rw [hz,hw]
      _ = (((↑(‖a*b‖*‖c*d‖):ℂ))*(z*star w)).re := by
        rw [star_mul,starC,Complex.ofReal_mul]
        congr 1
        ring
      _ = _ := reMul _ _
  have rot : (r*(a^3+b^3)).re+(r*(c^3+d^3)).re=‖F‖ := by
    rw [← Complex.add_re,← mul_add,hr,Complex.ofReal_re]
  have bnd := cubeCS a b c d norm
  have p := scalar (A:=A a b) (B:=A c d) (U:=‖a*b‖) (V:=‖c*d‖)
    (X:=(r*(a^3+b^3)).re) (Y:=(r*(c^3+d^3)).re)
    norm (by unfold A; positivity) (by unfold A; positivity)
    (norm_nonneg _) (norm_nonneg _) (am a b) (am c d) hn ht
    (phaseReal r z nr nz) (phaseReal r w nr nw) (fun hh => capPhase r z w h nr nz nw hn hh ht)
    (by rw [rot]; exact bnd) (pairProj r a b z nr hz) (pairProj r c d w nr hw)
  rw [rot] at p
  rw [nsub,pp]
  exact p
#print axioms W1
end M1Weyl
end
