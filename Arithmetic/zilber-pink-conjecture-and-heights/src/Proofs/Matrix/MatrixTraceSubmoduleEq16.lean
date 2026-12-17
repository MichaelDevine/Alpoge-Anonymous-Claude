import Mathlib
import Proofs.Matrix.MatrixFinrankSubmoduleDefs4
import Proofs.Matrix.MatrixTraceFinrankEq6
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199
open Matrix

section
variable {n : ℕ} (L : MatrixSumStruct n) {R : Type} [Field R] [CharZero R]

theorem aux_eq_lem_6526 (x : aux_sym_3583 n R) : ad L R (-x) = -ad L R x := by
  simp only [ad, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem aux_lem_24536 (y a b : aux_sym_3583 n R) : ad L R y *ᵥ (ad L R a *ᵥ b) =
    ad L R a *ᵥ (ad L R y *ᵥ b) + ad L R (ad L R y *ᵥ a) *ᵥ b := by
  rw [aux_eq_lem_7636, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

theorem aux_lem_30925 (y : aux_sym_3583 n R) (p q : aux_sym_3583 n R)
    (hp : ad L R y *ᵥ (ad L R y *ᵥ p) = -p) (hq : ad L R y *ᵥ (ad L R y *ᵥ q) = -q) :
    ad L R y *ᵥ (ad L R y *ᵥ (ad L R p *ᵥ q)) =
      (-2 : R) • (ad L R p *ᵥ q) + (2 : R) • (ad L R (ad L R y *ᵥ p) *ᵥ (ad L R y *ᵥ q)) := by
  have d : ∀ a b, ad L R y *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (ad L R y *ᵥ b) + ad L R (ad L R y *ᵥ a) *ᵥ b :=
    fun a b => aux_lem_24536 L y a b
  rw [d p q, Matrix.mulVec_add, d p (ad L R y *ᵥ q), d (ad L R y *ᵥ p) q, hp, hq, aux_eq_lem_6526, Matrix.neg_mulVec,
    Matrix.mulVec_neg]
  module

theorem aux_eq_lem_12666 (y : aux_sym_3583 n R) (h3 : ad L R y ^ 3 = -ad L R y) (p q : aux_sym_3583 n R)
    (hp : ad L R y *ᵥ (ad L R y *ᵥ p) = -p) (hq : ad L R y *ᵥ (ad L R y *ᵥ q) = -q) :
    ad L R (ad L R y *ᵥ p) *ᵥ (ad L R y *ᵥ q) = ad L R p *ᵥ q := by
  set A := ad L R y with hA
  set w := ad L R p *ᵥ q with hw
  have d : ∀ a b, A *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (A *ᵥ b) + ad L R (A *ᵥ a) *ᵥ b := fun a b => aux_lem_24536 L y a b
  have h1 : A *ᵥ w = ad L R p *ᵥ (A *ᵥ q) + ad L R (A *ᵥ p) *ᵥ q := d p q
  have h2 : A *ᵥ (A *ᵥ w) = (-2 : R) • w + (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) := by
    rw [h1, Matrix.mulVec_add, d p (A *ᵥ q), d (A *ᵥ p) q, hp, hq, aux_eq_lem_6526, Matrix.neg_mulVec, Matrix.mulVec_neg]
    module
  have h_step_54981 : A *ᵥ (A *ᵥ (A *ᵥ w)) = -(A *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show A * A * A = A ^ 3 by rw [pow_succ, pow_two], h3, Matrix.neg_mulVec]
  have h4 : A *ᵥ (A *ᵥ (A *ᵥ w)) = (-4 : R) • (A *ᵥ w) := by
    rw [h2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, d (A *ᵥ p) (A *ᵥ q), hp, hq, aux_eq_lem_6526,
      Matrix.neg_mulVec, Matrix.mulVec_neg, h1]
    module
  have h5 : A *ᵥ w = 0 := by
    have : (3 : R) • (A *ᵥ w) = 0 := by
      have e := h_step_54981.symm.trans h4
      calc (3 : R) • (A *ᵥ w) = -(A *ᵥ w) - (-4 : R) • (A *ᵥ w) := by module
        _ = 0 := by rw [e, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have aux_sym_10106 : A *ᵥ (A *ᵥ w) = 0 := by rw [h5, Matrix.mulVec_zero]
  rw [aux_sym_10106] at h2
  have : (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q) - w) = 0 := by
    rw [smul_sub]
    calc (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) - (2 : R) • w = (-2 : R) • w + (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) := by module
      _ = 0 := h2.symm
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left (by norm_num))

theorem aux_lem_23159 (y : aux_sym_3583 n R) (h3 : ad L R y ^ 3 = -ad L R y) (u v : aux_sym_3583 n R) :
    (1 + (2 : R) • ad L R y ^ 2) *ᵥ (ad L R u *ᵥ v) =
      ad L R ((1 + (2 : R) • ad L R y ^ 2) *ᵥ u) *ᵥ ((1 + (2 : R) • ad L R y ^ 2) *ᵥ v) := by
  set A := ad L R y with hA
  have aux_sym_5344 : ∀ x, (1 + (2 : R) • A ^ 2) *ᵥ x = x + (2 : R) • (A *ᵥ (A *ᵥ x)) := by
    intro x
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
  have a3 : ∀ x, A *ᵥ (A *ᵥ (A *ᵥ x)) = -(A *ᵥ x) := by
    intro x
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show A * A * A = A ^ 3 by rw [pow_succ, pow_two], h3, Matrix.neg_mulVec]
  have d : ∀ a b, A *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (A *ᵥ b) + ad L R (A *ᵥ a) *ᵥ b := fun a b => aux_lem_24536 L y a b
  set u0 := u + A *ᵥ (A *ᵥ u)
  set u1 := -(A *ᵥ (A *ᵥ u))
  set v0 := v + A *ᵥ (A *ᵥ v)
  set v1 := -(A *ᵥ (A *ᵥ v))
  have hu : u = u0 + u1 := by simp [u0, u1]
  have aux_sym_6589 : v = v0 + v1 := by simp [v0, v1]
  have hu0 : A *ᵥ u0 = 0 := by simp only [u0, Matrix.mulVec_add, a3, add_neg_cancel]
  have aux_sym_10642 : A *ᵥ v0 = 0 := by simp only [v0, Matrix.mulVec_add, a3, add_neg_cancel]
  have hu1 : A *ᵥ (A *ᵥ u1) = -u1 := by simp only [u1, Matrix.mulVec_neg, a3, neg_neg]
  have hv1 : A *ᵥ (A *ᵥ v1) = -v1 := by simp only [v1, Matrix.mulVec_neg, a3, neg_neg]
  have aux_sym_8463 : (1 + (2 : R) • A ^ 2) *ᵥ u = u0 - u1 := by rw [aux_sym_5344]; simp only [u0, u1]; module
  have aux_sym_5955 : (1 + (2 : R) • A ^ 2) *ᵥ v = v0 - v1 := by rw [aux_sym_5344]; simp only [v0, v1]; module
  have k := aux_eq_lem_12666 L y h3 u1 v1 hu1 hv1
  have z0 : ad L R (0 : aux_sym_3583 n R) = 0 := by simp [ad]
  have aux_sym_6981 : A *ᵥ (A *ᵥ (ad L R u0 *ᵥ v0)) = 0 := by rw [d u0 v0, hu0, aux_sym_10642, z0, Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero, Matrix.mulVec_zero]
  have h_step_39727 : A *ᵥ (A *ᵥ (ad L R u0 *ᵥ v1)) = -(ad L R u0 *ᵥ v1) := by
    rw [d u0 v1, hu0, z0, Matrix.zero_mulVec, add_zero, d u0 (A *ᵥ v1), hu0, z0, Matrix.zero_mulVec, add_zero, hv1,
      Matrix.mulVec_neg]
  have aux_sym_10327 : A *ᵥ (A *ᵥ (ad L R u1 *ᵥ v0)) = -(ad L R u1 *ᵥ v0) := by
    rw [d u1 v0, aux_sym_10642, Matrix.mulVec_zero, zero_add, d (A *ᵥ u1) v0, aux_sym_10642, Matrix.mulVec_zero, zero_add, hu1, aux_eq_lem_6526,
      Matrix.neg_mulVec]
  have h_step_19138 : A *ᵥ (A *ᵥ (ad L R u1 *ᵥ v1)) = 0 := by
    have e := aux_lem_30925 L y u1 v1 hu1 hv1
    rw [k] at e
    rw [e]
    module
  have h_step_42392 : ∀ a b c e : aux_sym_3583 n R, ad L R (a + b) *ᵥ (c + e) =
      ad L R a *ᵥ c + ad L R a *ᵥ e + ad L R b *ᵥ c + ad L R b *ᵥ e := by
    intro a b c e
    rw [aux_eq_lem_13817, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add]
    abel
  have hbs : ∀ a b c e : aux_sym_3583 n R, ad L R (a - b) *ᵥ (c - e) =
      ad L R a *ᵥ c - ad L R a *ᵥ e - ad L R b *ᵥ c + ad L R b *ᵥ e := by
    intro a b c e
    rw [sub_eq_add_neg, sub_eq_add_neg, h_step_42392, aux_eq_lem_6526, Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_neg]
    abel
  have L1 : ad L R u *ᵥ v = ad L R u0 *ᵥ v0 + ad L R u0 *ᵥ v1 + ad L R u1 *ᵥ v0 + ad L R u1 *ᵥ v1 := by
    rw [← h_step_42392, ← hu, ← aux_sym_6589]
  rw [aux_sym_8463, aux_sym_5955, hbs, aux_sym_5344, L1]
  simp only [Matrix.mulVec_add]
  rw [aux_sym_6981, h_step_39727, aux_sym_10327, h_step_19138]
  module
end

theorem trace_eq_zero_of_complex_lem_3 {n : ℕ} (X U aux_sym_2741 aux_sym_744 : aux_sym_5046 n ℂ) (h_step_36681 : X * U = U * X) (h_step_26865 : X * aux_sym_2741 = aux_sym_2741 * X) (h_step_27764 : U * aux_sym_744 = aux_sym_744 * U) :
    ((X * aux_sym_744 - aux_sym_744 * X) * (U * aux_sym_2741 - aux_sym_2741 * U)).trace = 0 := by
  have e1 : (X * aux_sym_744 * aux_sym_2741 * U).trace = (X * aux_sym_744 * U * aux_sym_2741).trace := by
    rw [Matrix.trace_mul_comm (X * aux_sym_744 * aux_sym_2741) U]
    rw [show U * (X * aux_sym_744 * aux_sym_2741) = X * aux_sym_744 * U * aux_sym_2741 by
      rw [← mul_assoc, ← mul_assoc, ← h_step_36681, mul_assoc X U aux_sym_744, h_step_27764, ← mul_assoc]]
  have e2 : (aux_sym_744 * X * aux_sym_2741 * U).trace = (aux_sym_744 * X * U * aux_sym_2741).trace := by
    rw [Matrix.trace_mul_comm (aux_sym_744 * X * aux_sym_2741) U]
    rw [show U * (aux_sym_744 * X * aux_sym_2741) = aux_sym_744 * X * U * aux_sym_2741 by
      rw [← mul_assoc, ← mul_assoc, h_step_27764, mul_assoc aux_sym_744 U X, ← h_step_36681, ← mul_assoc]]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, ← mul_assoc]
  rw [e1, e2]
  ring

section
variable (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ)

theorem complex_eq_lem_385 (x : aux_sym_3583 D.n ℝ) : ad D.L ℂ (aux_sym_135 x) = (ad D.L ℝ x).map Complex.ofRealHom := by
  ext i j
  simp [ad, aux_sym_135, Matrix.sum_apply]

theorem complex_eq_lem_525 : aux_sym_9261 D.L ℂ = (aux_sym_9261 D.L ℝ).map Complex.ofRealHom := by
  ext i j
  simp [aux_sym_9261]

theorem complex_eq_lem_89 (hy : y ∈ D.X) : ad D.L ℂ (aux_sym_135 y) ^ 3 = -ad D.L ℂ (aux_sym_135 y) := by
  obtain ⟨h3, -⟩ : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hy
  rw [complex_eq_lem_385, ← Matrix.map_pow, h3, Matrix.map_neg _ (map_neg Complex.ofRealHom)]

def complexDef_212 : aux_sym_5046 D.n ℂ := 1 + (2 : ℂ) • ad D.L ℂ (aux_sym_135 y) ^ 2

def complexDef_183 (x : aux_sym_3583 D.n ℂ) : aux_sym_3583 D.n ℂ := -(complexDef_212 D y *ᵥ star x)

theorem complex_eq_lem_544 : complexDef_212 D y = (1 + (2 : ℝ) • ad D.L ℝ y ^ 2).map Complex.ofRealHom := by
  unfold complexDef_212
  rw [complex_eq_lem_385]
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, pow_two, Matrix.mul_apply]

theorem complex_eq_lem_241 (M : aux_sym_5046 D.n ℝ) (x : aux_sym_3583 D.n ℂ) :
    star (M.map Complex.ofRealHom *ᵥ x) = M.map Complex.ofRealHom *ᵥ star x := by
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]

theorem complex_eq_lem_54 (x z : aux_sym_3583 D.n ℂ) : star (ad D.L ℂ x *ᵥ z) = ad D.L ℂ (star x) *ᵥ star z := by
  ext k
  simp [Matrix.mulVec, dotProduct, sum_eq_lem_240, Pi.star_apply, star_sum, star_mul', Complex.star_def]

theorem complex_eq_lem_318 (x : aux_sym_3583 D.n ℂ) :
    complexDef_212 D y *ᵥ x = x + (2 : ℂ) • (ad D.L ℂ (aux_sym_135 y) *ᵥ (ad D.L ℂ (aux_sym_135 y) *ᵥ x)) := by
  unfold complexDef_212
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]

theorem complex_eq_lem_735 (hy : y ∈ D.X) (x : aux_sym_3583 D.n ℂ) :
    ad D.L ℂ (aux_sym_135 y) *ᵥ (ad D.L ℂ (aux_sym_135 y) *ᵥ (ad D.L ℂ (aux_sym_135 y) *ᵥ x)) = -(ad D.L ℂ (aux_sym_135 y) *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show ad D.L ℂ (aux_sym_135 y) * ad D.L ℂ (aux_sym_135 y) * ad D.L ℂ (aux_sym_135 y) = ad D.L ℂ (aux_sym_135 y) ^ 3 by rw [pow_succ, pow_two],
    complex_eq_lem_89 D y hy, Matrix.neg_mulVec]

theorem eq_of_complex_lem_470 (hy : y ∈ D.X) (x : aux_sym_3583 D.n ℂ) : complexDef_212 D y *ᵥ (complexDef_212 D y *ᵥ x) = x := by
  rw [complex_eq_lem_318 D y x, complex_eq_lem_318, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    complex_eq_lem_735 D y hy (ad D.L ℂ (aux_sym_135 y) *ᵥ x)]
  module

theorem eq_of_complex_lem_987 (hy : y ∈ D.X) (x : aux_sym_3583 D.n ℂ) : complexDef_183 D y (complexDef_183 D y x) = x := by
  unfold complexDef_183
  rw [star_neg, complex_eq_lem_544, complex_eq_lem_241, star_star, ← complex_eq_lem_544, Matrix.mulVec_neg, neg_neg, eq_of_complex_lem_470 D y hy]

theorem complex_eq_lem_726 (hy : y ∈ D.X) (x z : aux_sym_3583 D.n ℂ) :
    complexDef_183 D y (ad D.L ℂ x *ᵥ z) = ad D.L ℂ (complexDef_183 D y z) *ᵥ complexDef_183 D y x := by
  unfold complexDef_183
  rw [complex_eq_lem_54]
  unfold complexDef_212
  rw [aux_lem_23159 D.L (aux_sym_135 y) (complex_eq_lem_89 D y hy), aux_eq_lem_6526, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
  conv_rhs => rw [aux_eq_lem_3232]

theorem complex_lem_155 (P : aux_sym_5046 D.n ℝ) (x : aux_sym_3583 D.n ℂ) : (x ⬝ᵥ P.map Complex.ofRealHom *ᵥ star x).re =
    (fun i => (x i).re) ⬝ᵥ P *ᵥ (fun i => (x i).re) + (fun i => (x i).im) ⬝ᵥ P *ᵥ (fun i => (x i).im) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, Pi.star_apply, Complex.star_def]
  try ring

theorem complex_ne_zero_lem_49 (hy : y ∈ D.X) (x : aux_sym_3583 D.n ℂ) (hx : x ≠ 0) : x ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ complexDef_183 D y x ≠ 0 := by
  obtain ⟨-, hpd⟩ : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hy
  set P := -(aux_sym_9261 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) with hP
  have e : x ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ complexDef_183 D y x = x ⬝ᵥ P.map Complex.ofRealHom *ᵥ star x := by
    unfold complexDef_183
    rw [complex_eq_lem_544, complex_eq_lem_525, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.map_mul, hP, Matrix.map_neg _ (map_neg Complex.ofRealHom),
      Matrix.neg_mulVec]
  rw [e]
  intro h0
  have aux_sym_8919 := congrArg Complex.re h0
  rw [complex_lem_155, Complex.zero_re] at aux_sym_8919
  have q : ∀ v : aux_sym_3583 D.n ℝ, 0 ≤ v ⬝ᵥ P *ᵥ v := by
    intro v
    by_cases aux_sym_6589 : v = 0
    · simp [aux_sym_6589]
    · have := hpd.dotProduct_mulVec_pos aux_sym_6589
      rw [star_trivial] at this
      exact this.le
  have hab : (fun i => (x i).re) ≠ 0 ∨ (fun i => (x i).im) ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hx
    funext i
    exact Complex.ext (by simpa using congrFun hc.1 i) (by simpa using congrFun hc.2 i)
  rcases hab with ha | hb
  · have := hpd.dotProduct_mulVec_pos ha
    rw [star_trivial] at this
    linarith [q (fun i => (x i).im)]
  · have := hpd.dotProduct_mulVec_pos hb
    rw [star_trivial] at this
    linarith [q (fun i => (x i).re)]

theorem complex_eq_lem_148 (x : aux_sym_3583 D.n ℝ) : ad D.L ℂ (aux_sym_135 y) *ᵥ aux_sym_135 x = aux_sym_135 (ad D.L ℝ y *ᵥ x) := by
  ext k
  simp [aux_sym_135, Matrix.mulVec, dotProduct, sum_eq_lem_240]

theorem aux_mem_lem_1431 (V : aux_sym_5898 D.n) : ∀ x ∈ aux_sym_4713 V, aux_sym_135 x ∈ aux_sym_13 V := by
  intro x hx
  unfold aux_sym_4713 at hx
  induction hx using Submodule.span_induction with
  | mem w hw => obtain ⟨v, aux_sym_6589, rfl⟩ := hw; exact Submodule.subset_span ⟨v, aux_sym_6589, rfl⟩
  | zero => rw [show aux_sym_135 (0 : aux_sym_3583 D.n ℝ) = 0 by ext; simp [aux_sym_135]]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [show aux_sym_135 (a + b) = aux_sym_135 a + aux_sym_135 b by ext; simp [aux_sym_135]]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [show aux_sym_135 (r • a) = (r : ℂ) • aux_sym_135 a by ext; simp [aux_sym_135]]; exact Submodule.smul_mem _ _ ha

theorem aux_mem_lem_1280 (hy : y ∈ D.X) (V : aux_sym_5898 D.n) (hV : ∀ x ∈ aux_sym_4713 V, ad D.L ℝ y *ᵥ x ∈ aux_sym_4713 V) :
    ∀ w ∈ aux_sym_13 V, complexDef_183 D y w ∈ aux_sym_13 V := by
  have hA : ∀ w ∈ aux_sym_13 V, ad D.L ℂ (aux_sym_135 y) *ᵥ w ∈ aux_sym_13 V := by
    intro w hw
    unfold aux_sym_13 at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, aux_sym_6589, rfl⟩ := hw
      rw [complex_eq_lem_148]
      exact aux_mem_lem_1431 D V _ (hV _ (Submodule.subset_span ⟨v, aux_sym_6589, rfl⟩))
    | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c ha
  have hs : ∀ w ∈ aux_sym_13 V, star w ∈ aux_sym_13 V := by
    intro w hw
    unfold aux_sym_13 at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, aux_sym_6589, rfl⟩ := hw
      rw [show star (aux_sym_135 (aux_sym_8218 v)) = aux_sym_135 (aux_sym_8218 v) by ext; simp [aux_sym_135, aux_sym_8218, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]]
      exact Submodule.subset_span ⟨v, aux_sym_6589, rfl⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [star_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [star_smul]; exact Submodule.smul_mem _ _ ha
  intro w hw
  unfold complexDef_183
  rw [complex_eq_lem_318]
  exact Submodule.neg_mem _ (Submodule.add_mem _ (hs w hw) (Submodule.smul_mem _ _ (hA _ (hA _ (hs w hw)))))

theorem submodule_complex_le_lem_6 (V : aux_sym_5898 D.n) (hp : V ≤ D.aux_sym_1508 V) :
    aux_sym_13 V ≤ Submodule.span ℂ {z | ∃ b ∈ aux_sym_13 V, ∃ b' ∈ aux_sym_13 V, z = ad D.L ℂ b *ᵥ b'} := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, aux_sym_6589, rfl⟩
  have h := hp aux_sym_6589
  clear aux_sym_6589
  unfold AuxStruct54.aux_sym_1508 at h
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, x', hx', rfl⟩ := hw
    exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨x, hx, rfl⟩, _, Submodule.subset_span ⟨x', hx', rfl⟩,
      (complex_eq_lem_121 D.L x x').symm⟩
  | zero =>
    show aux_sym_135 (aux_sym_8218 (0 : aux_sym_3583 D.n ℚ)) ∈ _
    rw [show aux_sym_135 (aux_sym_8218 (0 : aux_sym_3583 D.n ℚ)) = 0 by ext; simp [aux_sym_135, aux_sym_8218]]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    show aux_sym_135 (aux_sym_8218 (a + b)) ∈ _
    rw [show aux_sym_135 (aux_sym_8218 (a + b)) = aux_sym_135 (aux_sym_8218 a) + aux_sym_135 (aux_sym_8218 b) by ext; simp [aux_sym_135, aux_sym_8218]]; exact Submodule.add_mem _ ha hb
  | smul q a _ ha =>
    show aux_sym_135 (aux_sym_8218 (q • a)) ∈ _
    rw [show aux_sym_135 (aux_sym_8218 (q • a)) = (q : ℂ) • aux_sym_135 (aux_sym_8218 a) by ext; simp [aux_sym_135, aux_sym_8218]]; exact Submodule.smul_mem _ _ ha
end

theorem aux_lem_15511 : complexDef_464 := by
  intro D y hy V hsub hst h_step_31583 _ I hI aux_sym_8526 hab
  have z0 : ad D.L ℂ (0 : aux_sym_3583 D.n ℂ) = 0 := by simp [ad]
  have aux_sym_4456 := aux_mem_lem_1280 D y hy V hst
  have h_step_55076 : ∀ c ∈ aux_sym_13 V, ∀ b ∈ I, ad D.L ℂ c *ᵥ b ∈ I := fun c hc b hb => aux_sym_8526 c hc b hb
  have aux_sym_1303 : ∀ a ∈ I, ∀ b ∈ I, ad D.L ℂ a *ᵥ b = 0 := fun a ha b hb => hab a ha b hb
  have pos : ∀ x, x ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ complexDef_183 D y x = 0 → x = 0 := fun x h => by
    by_contra hx
    exact complex_ne_zero_lem_49 D y hy x hx h
  have comm : ∀ a b : aux_sym_3583 D.n ℂ, ad D.L ℂ a *ᵥ b = 0 → ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a := by
    intro a b h
    have := congrArg (ad D.L ℂ) h
    rw [aux_eq_lem_7636, z0] at this
    exact sub_eq_zero.mp this
  have s1 : ∀ a ∈ I, ad D.L ℂ a *ᵥ complexDef_183 D y a = 0 := by
    intro a ha
    have hz : ad D.L ℂ a *ᵥ complexDef_183 D y a ∈ I := by
      rw [aux_eq_lem_3232]
      exact I.neg_mem (h_step_55076 _ (aux_sym_4456 a (hI ha)) a ha)
    have h_step_43680 : complexDef_183 D y (ad D.L ℂ a *ᵥ complexDef_183 D y a) = ad D.L ℂ a *ᵥ complexDef_183 D y a := by
      rw [complex_eq_lem_726 D y hy, eq_of_complex_lem_987 D y hy]
    apply pos
    rw [h_step_43680, aux_eq_lem_932, aux_sym_1303 _ hz a ha]
    simp
  have s2 : ∀ a ∈ I, ∀ b ∈ aux_sym_13 V, ad D.L ℂ b *ᵥ a = 0 := by
    intro a ha b hb
    have hu : ad D.L ℂ b *ᵥ a ∈ I := h_step_55076 b hb a ha
    generalize hu' : ad D.L ℂ b *ᵥ a = u at hu
    have hW : ad D.L ℂ a *ᵥ complexDef_183 D y u = 0 := by
      apply pos
      rw [complex_eq_lem_726 D y hy a (complexDef_183 D y u), eq_of_complex_lem_987 D y hy u, trace_eq_lem_67, aux_eq_lem_7636, aux_eq_lem_7636]
      exact trace_eq_zero_of_complex_lem_3 _ _ _ _ (comm _ _ (aux_sym_1303 a ha _ hu)) (comm _ _ (s1 a ha)) (comm _ _ (s1 _ hu))
    apply pos
    rw [← hu', ← aux_eq_lem_932, hu', hW]
    simp
  have aux_sym_7098 : ∀ a ∈ I, a = 0 := by
    intro a ha
    have hc : ∀ b' ∈ aux_sym_13 V, ad D.L ℂ b' *ᵥ complexDef_183 D y a = 0 := by
      intro b' hb'
      have h1 : complexDef_183 D y (ad D.L ℂ b' *ᵥ complexDef_183 D y a) = 0 := by
        rw [complex_eq_lem_726 D y hy, eq_of_complex_lem_987 D y hy, aux_eq_lem_3232, s2 a ha _ (aux_sym_4456 b' hb'), neg_zero]
      have := congrArg (complexDef_183 D y) h1
      rwa [eq_of_complex_lem_987 D y hy, show complexDef_183 D y 0 = 0 by simp [complexDef_183]] at this
    have key : ∀ w ∈ Submodule.span ℂ {z | ∃ b ∈ aux_sym_13 V, ∃ b' ∈ aux_sym_13 V, z = ad D.L ℂ b *ᵥ b'},
        w ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ complexDef_183 D y a = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨b, hb, b', hb', rfl⟩ := hw
        rw [← aux_eq_lem_932, hc b' hb']
        simp
      | zero => simp
      | add u v _ _ hu aux_sym_6589 => rw [add_dotProduct, hu, aux_sym_6589, add_zero]
      | smul c u _ hu => rw [smul_dotProduct, hu, smul_zero]
    exact pos a (key a (submodule_complex_le_lem_6 D V h_step_31583 (hI ha)))
  rw [eq_bot_iff]
  intro a ha
  exact (Submodule.mem_bot ℂ).mpr (aux_sym_7098 a ha)

theorem aux_lem_9857 (hz : submoduleComplexDef_13) (he : auxDef_7719) : complexDef_162 := aux_lem_3170 hz he aux_lem_15511

end aux_sym_6671.aux_sym_3199
