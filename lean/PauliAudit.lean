import Mathlib
/- M1 review of the comparison with arXiv:1810.05160v1 (3), (4), (8), (36).
   The four bases are given by rays. Representatives need not be normalized.
   A ray projector includes explicit division by the squared length.
   A lower bound on one output suffices. No claim of an upper bound is made. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace M1Pauli
open Matrix
open scoped Real
abbrev K := Fin 3
abbrev Axis := Option K
abbrev V := K → ℂ
abbrev M := Matrix K K ℂ
abbrev Family := Axis → K → V

def ip (x y : V) := star x ⬝ᵥ y
def sq (z : ℂ) := z * star z
def dyad (x y : V) : M := Matrix.vecMulVec x (star y)
def ray (x : V) : M := (ip x x)⁻¹ • dyad x x
def pr (x y : V) := (ip x x)⁻¹ * (ip y y)⁻¹ * sq (ip x y)

lemma flip (x y : V) : ip y x = star (ip x y) := by
  simp [ip,dotProduct,Fin.sum_univ_succ,mul_comm]

lemma dmul (u x y v : V) : dyad u x * dyad y v = ip x y • dyad u v := by
  unfold dyad ip
  rw [Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul]
lemma dtrace (x y : V) : (dyad x y).trace = ip y x := by
  unfold dyad ip
  rw [Matrix.trace_vecMulVec,dotProduct_comm]
lemma raymul (x y : V) : ray x * ray y * ray x = pr x y • ray x := by
  unfold ray pr sq
  simp only [smul_mul_assoc,mul_smul_comm,dmul,smul_smul]
  rw [flip x y]
  congr 1
  ring
lemma pairing (x y : V) : (ray y * ray x).trace = pr x y := by
  unfold ray pr sq
  rw [smul_mul_assoc,mul_smul_comm,dmul,Matrix.trace_smul,Matrix.trace_smul,
    Matrix.trace_smul,dtrace,flip x y]
  simp only [smul_eq_mul]
  ring
theorem pure (x : V) (hx : ip x x ≠ 0) :
    (ray x)ᴴ = ray x ∧ ray x * ray x = ray x ∧ (ray x).trace = 1 := by
  have h : star (ip x x) = ip x x := (flip x x).symm
  unfold ray
  refine ⟨?_,?_,?_⟩
  · rw [Matrix.conjTranspose_smul,star_inv₀,h]
    congr 1
    ext i j
    simp [dyad,Matrix.vecMulVec,mul_comm]
  · rw [smul_mul_assoc,mul_smul_comm,dmul,smul_smul (ip x x)⁻¹ (ip x x),inv_mul_cancel₀ hx,one_smul]
  · rw [Matrix.trace_smul,dtrace,smul_eq_mul,inv_mul_cancel₀ hx]

def MUB (B : Family) : Prop :=
  (∀ a k, ip (B a k) (B a k) ≠ 0) ∧
  (∀ a k l, k ≠ l → ip (B a k) (B a l) = 0) ∧
  (∀ a b, a ≠ b → ∀ k l, pr (B a k) (B b l) = 1/3)
def ω := (-1 + (↑(√3) : ℂ)*Complex.I)/2
def w : K → ℂ := ![1,ω,star ω]
def e (k : K) : V := fun j ↦ if j=k then 1 else 0
def f (a k : K) : V := ![1,w a*w k,w a*star (w k)]
def B : Family
  | none => e
  | some a => f a
private lemma wn : ω*star ω=1 := by
  apply Complex.ext <;> simp [ω] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
private lemma ws : ω+star ω = -1 := by
  apply Complex.ext <;> simp [ω]
  ring
lemma wu (j : K) : w j * star (w j)=1 := by
  fin_cases j
  · simp [w]
  · exact wn
  · simpa [w,mul_comm] using wn
lemma wp (k l : K) :
    star (w k)*w l + star (w l)*w k = if k=l then 2 else -1 := by
  have a : star ω + ω = -1 := by rw [add_comm,ws]
  have b : star ω * star ω + ω*ω = -1 := by
    rw [show star ω * star ω + ω*ω = (ω+star ω)^2-2*(ω*star ω) by ring,ws,wn]
    norm_num
  have c : ω*ω + star ω * star ω = -1 := by rw [add_comm,b]
  by_cases h : k=l
  · subst l
    rw [if_pos rfl,mul_comm (star (w k)),wu]
    norm_num
  · rw [if_neg h]
    fin_cases k <;> fin_cases l <;>
      first | exact False.elim (h rfl) | simpa [w] using ws | simpa [w] using a |
        simpa [w] using b | simpa [w] using c
lemma oneE (k : K) (x : V) : ip (e k) x = x k := by
  simp [e,ip,dotProduct]
lemma pairF (a b k l : K) :
    ip (f a k) (f b l) = 1 + star (w a)*w b*(if k=l then 2 else -1) := by
  rw [← wp]
  simp [ip,dotProduct,f,Fin.sum_univ_succ]
  ring
lemma sizeE (k : K) : ip (e k) (e k)=1 := by simp [oneE,e]
lemma sizeF (a k : K) : ip (f a k) (f a k)=3 := by
  rw [pairF,if_pos rfl,mul_comm (star (w a)),wu]
  norm_num
lemma fsq (a k i : K) : sq (f a k i)=1 := by
  have he (x y : ℂ) : sq (x*y) = sq x*sq y := by simp [sq]; ring
  have hf (j : K) : sq (w j)=1 := wu j
  have hg (j : K) : sq (starRingEnd ℂ (w j))=1 := by
    change sq (star (w j)) = 1
    unfold sq
    rw [star_star,mul_comm,wu]
  fin_cases i <;> simp [f,he,hf,hg,show sq 1 = 1 by simp [sq]]
lemma crossF (a b k l : K) (h : a ≠ b) : sq (ip (f a k) (f b l))=3 := by
  let z := star (w a)*w b
  have h1 : z+star z = -1 := by
    simpa [z,h,mul_comm] using wp a b
  have h2 : z*star z = 1 := by
    unfold z
    rw [star_mul,star_star,show star (w a) * w b * (star (w b) * w a) =
      (w a*star (w a))*(w b*star (w b)) by ring,wu,wu,mul_one]
  rw [pairF]
  change sq (1 + z * (if k=l then 2 else -1)) = 3
  split
  · rw [show sq (1+z*2) = 1+2*(z+star z)+4*(z*star z) by simp [sq]; ring,h1,h2]
    norm_num
  · rw [show sq (1+z*(-1)) = 1-(z+star z)+z*star z by simp [sq]; ring,h1,h2]
    norm_num
theorem fourBases : MUB B := by
  refine ⟨?_,?_,?_⟩
  · intro a k
    cases a <;> norm_num [B,sizeE,sizeF]
  · intro a k l h
    cases a with
    | none => simp [B,oneE,e,h]
    | some a =>
      rw [B,pairF,if_neg h,mul_comm (star (w a)),wu]
      norm_num
  · intro a b h k l
    cases a with
    | none =>
      cases b with
      | none => exact False.elim (h rfl)
      | some b =>
        change pr (e k) (f b l) = _
        unfold pr
        rw [sizeE,sizeF,oneE,fsq]
        norm_num
    | some a =>
      cases b with
      | none =>
        have es : sq (ip (f a k) (e l))=1 := by
          rw [flip (e l),oneE]
          simpa [sq,mul_comm] using fsq a k l
        norm_num [B,pr,sizeE,sizeF,es]
      | some b =>
        have hh : a ≠ b := fun t ↦ h (congrArg some t)
        norm_num [B,pr,sizeF,crossF a b k l hh]

/- Complete set of four axes. Here p0=0; the two nonzero probabilities
   correspond to none (the coordinate basis) and some 0 (the Fourier basis). -/
def p : Axis → ℝ :=
  fun j ↦ (if j=none then 1/2 else 0) + (if j=some 0 then 1/2 else 0)
lemma pCast (j : Axis) : (p j : ℂ) =
    (if j=none then 1/2 else 0) + (if j=some 0 then 1/2 else 0) := by
  unfold p
  split_ifs <;> norm_num
def ev (j : Axis) : ℝ := (3*(0+p j)-1)/2
def pinch (b : K → V) (X : M) : M := ∑ j, ray (b j) * X * ray (b j)
def channel (C : Family) (X : M) : M :=
  (((3*0-1)/2 : ℂ) • X) + ((3/2 : ℂ) • ∑ j : Axis, (p j : ℂ) • pinch (C j) X)
def mix (b : K → V) (x y : V) := ∑ k, pr (b k) x * pr (b k) y
lemma pinchTrace (b : K → V) (x y : V) :
    (ray y * pinch b (ray x)).trace = mix b x y := by
  unfold pinch mix
  simp only [raymul,Finset.mul_sum,Matrix.trace_sum,mul_smul_comm,
    Matrix.trace_smul,pairing,smul_eq_mul]
lemma chanTrace (x y : V) :
    (ray y * channel B (ray x)).trace =
      ((-1:ℂ)/2)*pr x y + 3/4*(mix e x y + mix (f 0) x y) := by
  unfold channel
  have wp0 : ∑ j : Axis, (p j : ℂ) • pinch (B j) (ray x) =
      (1/2:ℂ) • pinch e (ray x) + (1/2:ℂ) • pinch (f 0) (ray x) := by
    simp only [pCast]
    simp [add_smul,ite_smul,Finset.sum_add_distrib,B]
  rw [wp0]
  simp only [mul_add,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,
    pairing,pinchTrace,smul_eq_mul]
  ring
theorem parameters :
    (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
    IsGreatest (Set.range ev) (1/4) ∧ IsLeast (Set.range ev) (-1/2) ∧
    (1/3:ℝ)*max (1+(3-1)*(1/4)) (1-(-1/2)) = 1/2 := by
  have bd (j : Axis) : -1/2 ≤ ev j ∧ ev j ≤ 1/4 := by
    have hg : p j = 0 ∨ p j = 1/2 := by
      by_cases h : j=none
      · subst j
        right
        change 1/2 + (0:ℝ) = 1/2
        rw [add_zero]
      · unfold p
        rw [if_neg h]
        split <;> norm_num
    unfold ev
    rcases hg with eq | eq <;> rw [eq] <;> norm_num
  refine ⟨?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro j
    unfold p
    split_ifs <;> norm_num
  · norm_num [p,Finset.sum_add_distrib]
  · refine ⟨none,?_⟩
    change (3*(0+(1/2+0))-1)/2=(1/4:ℝ)
    norm_num
  · rintro _ ⟨j,rfl⟩
    exact (bd j).2
  · refine ⟨some 1,?_⟩
    change (3*(0+(0+0))-1)/2=(-1/2:ℝ)
    norm_num
  · rintro _ ⟨j,rfl⟩
    exact (bd j).1
  · norm_num

def shortIn : V := ![1,-1,0]
def shortOut : V := ![1,1,-1]
lemma short_data :
    ip shortIn shortIn = 2 ∧ ip shortOut shortOut = 3 ∧ ip shortIn shortOut = 0 := by
  norm_num [shortIn,shortOut,ip,dotProduct,Fin.sum_univ_succ]
lemma shortE : mix e shortIn shortOut = 1/3 := by
  obtain ⟨hi,ho,_⟩ := short_data
  unfold mix pr
  simp only [oneE,hi,ho]
  norm_num [sq,shortIn,shortOut,Fin.sum_univ_succ,e]
lemma shortF : mix (f 0) shortIn shortOut = 4/9 := by
  obtain ⟨hi,ho,_⟩ := short_data
  have six {z : ℂ} (ht : z+star z = -1) (hz : z*star z = 1) :
      sq (1-star z) = 3 ∧ sq (1+star z-z) = 4 := by
    constructor
    · rw [show sq (1-star z)=1-(z+star z)+z*star z by simp [sq]; ring,ht,hz]
      norm_num
    · rw [show sq (1+star z-z)=1-(z+star z)^2+4*(z*star z) by simp [sq]; ring,ht,hz]
      norm_num
  have q := six ws wn
  have u := six (z:=star ω) (by rw [star_star,add_comm,ws]) (by rw [star_star,mul_comm,wn])
  rw [star_star] at u
  have h1 (k : K) : ip (f 0 k) shortIn = 1-star (w k) := by
    simp [ip,dotProduct,Fin.sum_univ_succ,shortIn,f,show w 0=1 by rfl,sub_eq_add_neg]
  have h2 (k : K) : ip (f 0 k) shortOut = 1+star (w k)-w k := by
    simp [ip,dotProduct,Fin.sum_univ_succ,shortOut,f,show w 0=1 by rfl]
    ring
  unfold mix pr
  simp only [sizeF,hi,ho,h1,h2]
  rw [show (∑ k : K, (3:ℂ)⁻¹*2⁻¹*sq (1-star (w k))*(3⁻¹*3⁻¹*sq (1+star (w k)-w k))) =
    (3:ℂ)⁻¹*2⁻¹*sq (1-star (w 0))*(3⁻¹*3⁻¹*sq (1+star (w 0)-w 0)) +
    3⁻¹*2⁻¹*sq (1-star (w 1))*(3⁻¹*3⁻¹*sq (1+star (w 1)-w 1)) +
    3⁻¹*2⁻¹*sq (1-star (w 2))*(3⁻¹*3⁻¹*sq (1+star (w 2)-w 2)) by
      simp [Fin.sum_univ_succ,add_assoc]]
  rw [show w 0=1 by rfl,show w 1=ω by rfl,show w 2=star ω by rfl,
    q.1,q.2,star_star,u.1,u.2]
  norm_num [sq]
theorem rational_test :
    ip shortIn shortIn ≠ 0 ∧ ip shortOut shortOut ≠ 0 ∧
    (ray shortOut * channel B (ray shortIn)).trace = 7/12 ∧
    (1:ℝ)/2 < (ray shortOut * channel B (ray shortIn)).trace.re := by
  obtain ⟨hi,ho,hio⟩ := short_data
  rw [chanTrace,shortE,shortF,pr,hio,hi,ho]
  norm_num [sq]

lemma conjSix : (starRingEnd ℂ) 6 = 6 := by
  rw [show (6:ℂ)=1+1+1+1+1+1 by norm_num]
  simp only [map_add,map_one]
def z := 1 + (↑(√11):ℂ)*Complex.I
def long (t : ℂ) : V := ![6,t,t]
lemma sumZ : z+star z = 2 := by
  apply Complex.ext <;> simp [z]
  ring
lemma normZ : z*star z = 12 := by
  apply Complex.ext <;> simp [z]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)]
lemma longData (t : ℂ) (s : t+star t=2) (n : t*star t=12) :
    ip (long t) (long t) = 60 ∧
    (∀ k, pr (e k) (long t) = if k=0 then 3/5 else 1/5) ∧
    (∀ k, pr (f 0 k) (long t) = if k=0 then 3/5 else 1/5) := by
  have self : ip (long t) (long t) = 60 := by
    have tc : (starRingEnd ℂ) t * t = 12 := by
      rw [mul_comm]
      exact n
    norm_num [ip,long,dotProduct,Fin.sum_univ_succ,tc,conjSix]
  have px : sq (6+2*t) = 108 := by
    rw [show sq (6+2*t) = 36+12*(t+star t)+4*(t*star t) by simp [sq]; ring,s,n]
    norm_num
  have py : sq (6+(-1)*t) = 36 := by
    rw [show sq (6+(-1)*t) = 36-6*(t+star t)+t*star t by simp [sq]; ring,s,n]
    norm_num
  refine ⟨self,?_,?_⟩
  · intro k
    unfold pr
    rw [sizeE,oneE,self]
    have ht : sq t = 12 := n
    have h6 : sq 6 = 36 := by norm_num [sq]
    fin_cases k <;> norm_num [long,ht,h6]
  · intro k
    have u : star (w k)+w k = if k=0 then 2 else -1 := by
      simpa [show w 0=1 by rfl] using wp k 0
    have p : ip (f 0 k) (long t) = 6+(star (w k)+w k)*t := by
      simp [ip,f,long,dotProduct,Fin.sum_univ_succ,show w 0=1 by rfl]
      ring
    unfold pr
    rw [sizeF,self,p,u]
    split
    · rw [px]; norm_num
    · rw [py]; norm_num
lemma equalPop (b : K → V) (x y : V)
    (h : ∀ k, pr (b k) x = if k=0 then 3/5 else 1/5)
    (g : ∀ k, pr (b k) y = if k=0 then 3/5 else 1/5) :
    mix b x y = 11/25 := by
  unfold mix
  simp only [h,g]
  norm_num [Fin.sum_univ_succ]
lemma overlap :
    pr (long (star z)) (long z) = 3/25 := by
  have x := (longData (star z) (by rw [star_star,add_comm,sumZ])
    (by rw [star_star,mul_comm,normZ])).1
  have y := (longData z sumZ normZ).1
  have e1 : ip (long (star z)) (long z) = 36 + 2*z^2 := by
    norm_num [ip,dotProduct,long,Fin.sum_univ_succ,conjSix]
    ring
  have e2 : sq (36+2*z^2) = 432 := by
    rw [show sq (36+2*z^2) =
         36^2 + 72*((z+star z)^2-2*(z*star z)) + 4*(z*star z)^2 by simp [sq]; ring,
      sumZ,normZ]
    norm_num
  rw [pr,x,y,e1,e2]; norm_num
theorem weyl_test :
    ip (long (star z)) (long (star z)) ≠ 0 ∧ ip (long z) (long z) ≠ 0 ∧
    (ray (long z) * channel B (ray (long (star z)))).trace = 3/5 ∧
    (1:ℝ)/2 < (ray (long z) * channel B (ray (long (star z)))).trace.re := by
  obtain ⟨hx,ex,fx⟩ := longData (star z) (by rw [star_star,add_comm,sumZ])
    (by rw [star_star,mul_comm,normZ])
  obtain ⟨hy,ey,fy⟩ := longData z sumZ normZ
  rw [chanTrace,overlap,equalPop e _ _ ex ey,equalPop (f 0) _ _ fx fy,hx,hy]
  norm_num

theorem strict_failure :
    MUB B ∧ (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧
    ∃ l r : ℝ, IsLeast (Set.range ev) l ∧ IsGreatest (Set.range ev) r ∧
    ∃ x y : V, ip x x ≠ 0 ∧ ip y y ≠ 0 ∧
      (1/3:ℝ) * max (1+(3-1)*r) (1-l) < (ray y * channel B (ray x)).trace.re := by
  obtain ⟨hn,hu,hg,hl,expr⟩ := parameters
  obtain ⟨hx,hy,_,gt⟩ := weyl_test
  refine ⟨fourBases,hn,hu,-1/2,1/4,hl,hg,long (star z),long z,hx,hy,?_⟩
  rw [expr]
  exact gt
#print axioms pure
#print axioms fourBases
#print axioms chanTrace
#print axioms parameters
#print axioms rational_test
#print axioms weyl_test
#print axioms strict_failure
end M1Pauli
end
