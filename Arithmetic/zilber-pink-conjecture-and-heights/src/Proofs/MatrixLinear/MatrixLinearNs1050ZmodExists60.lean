import Proofs.MatrixLinear.ASchemesCurvesNs156

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs1050
open PureShimura.N.A Module

theorem zmod_exists_lem_60 {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] {E H F : A} (r1 : E * F = F * E + H)
    (r2 : H * E = E * H + 2 * E) (matrix_linear_le_lem_238 : H * F = F * H - 2 * F) (c : E * E * E = 0) :
    E * E * H = -(2 * (E * E)) ∧ E * H * H * H + 3 * (E * H * H) + 2 * (E * H) = 0 ∧ H * H * H * H * H = 5 * (H * H * H) - 4 * H := by
  have d : ∀ (n : ℕ) (x : A), n ≠ 0 → n • x = 0 → x = 0 := fun n x h e => by
    rw [← Nat.cast_smul_eq_nsmul K] at e
    exact (smul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 h)
  have a : E * E * F = F * E * E + 2 * (E * H) + 2 * E := by
    linear_combination (norm := noncomm_ring) E * r1 + r1 * E + r2
  have a1 : E * E * H + 2 * (E * E) = 0 := d 3 _ (by norm_num) (by
    linear_combination (norm := noncomm_ring) c * F - F * c - E * a - r1 * E * E - r2 * E - E * r2)
  have a2 : E * H * H + E * H - F * E * E = 0 := d 2 _ (by norm_num) (by
    linear_combination (norm := noncomm_ring) a1 * F - E * E * matrix_linear_le_lem_238 - a * H - F * a1)
  have a3 : H * H * H - 3 * (H * H) + 2 * H + F * E * H * H - 5 * (F * E * H) - F * F * E * E = 0 := by
    linear_combination (norm := noncomm_ring) a2 * F + F * a - E * H * matrix_linear_le_lem_238 - E * matrix_linear_le_lem_238 * H + E * matrix_linear_le_lem_238 - r1 * (H * H - 3 * H + 2)
  have polynomial_rings_le_lem_1128 : E * H * H * H + 3 * (E * H * H) + 2 * (E * H) = 0 := by
    linear_combination (norm := noncomm_ring) a2 * (H + 2) + F * a1
  exact ⟨eq_neg_of_add_eq_zero_left a1, polynomial_rings_le_lem_1128, by
    linear_combination (norm := noncomm_ring) a3 * (H * H + 3 * H + 2) - F * polynomial_rings_le_lem_1128 * (H - 5) + F * F * a1 * (H + 1)⟩

variable {G : Type} [LieRing G] [LieAlgebra ℝ G] {e h f y u v w : G} {l : ℝ}
structure PolynomialRingsNs1402 (e h f : G) : Prop where
  c : ∀ u : G, ⁅e, ⁅e, ⁅e, u⁆⁆⁆ = 0
  coreArithmeticDef_570 : ⁅e, f⁆ = h
  he : ⁅h, e⁆ = (2 : ℝ) • e
  hf : ⁅h, f⁆ = (-2 : ℝ) • f

namespace PolynomialRingsNs1402
variable (T : PolynomialRingsNs1402 e h f)
include T
theorem core_arithmetic_eq_lem_6 (u : G) : ⁅e, ⁅e, ⁅h, u⁆⁆⁆ = (-2 : ℝ) • ⁅e, ⁅e, u⁆⁆ ∧
    ⁅h, ⁅h, ⁅h, ⁅h, ⁅h, u⁆⁆⁆⁆⁆ = (5 : ℝ) • ⁅h, ⁅h, ⁅h, u⁆⁆⁆ - (4 : ℝ) • ⁅h, u⁆ := by
  obtain ⟨a, -, b⟩ := zmod_exists_lem_60 (K := ℝ) (E := ad e) (H := ad h) (F := ad f)
    (LinearMap.ext fun x => by simp [← T.coreArithmeticDef_570]) (LinearMap.ext fun x => by
      have := leibniz_lie h e x
      simp [this, T.he, two_smul, two_mul, add_comm]) (LinearMap.ext fun x => by
      have := leibniz_lie h f x
      simp [this, T.hf, two_smul, two_mul, sub_eq_neg_add]) (LinearMap.ext T.c)
  have a := LinearMap.congr_fun a u
  have b := LinearMap.congr_fun b u
  simp only [End.mul_apply, LieAlgebra.ad_apply, LinearMap.neg_apply, LinearMap.sub_apply, End.ofNat_apply] at a b
  exact ⟨by rw [a]; module, by rw [b]; module⟩
theorem up (a : ⁅h, u⁆ = l • u) : ⁅h, ⁅e, u⁆⁆ = (2 + l) • ⁅e, u⁆ := matrix_linear_eq_zero_lem_378 T.he a
theorem deriv_norm_integral_le_lem_2 (a : ⁅h, u⁆ = l • u) : ⁅h, ⁅f, u⁆⁆ = (-2 + l) • ⁅f, u⁆ := matrix_linear_eq_zero_lem_378 T.hf a
theorem polynomial_rings_lt_lem_158 (a : ⁅h, u⁆ = l • u) (n : 2 < |l|) : u = 0 := by
  have b := (T.core_arithmetic_eq_lem_6 u).2
  simp only [a, lie_smul, smul_smul, ← sub_smul] at b
  have k : 4 < l * l := by rw [← abs_mul_abs_self]; nlinarith
  refine (smul_eq_zero.1 (show (l * ((l * l - 1) * (l * l - 4))) • u = 0 by rw [← sub_eq_zero.2 b]; module)).resolve_left
    (mul_ne_zero (fun z => by rw [z] at k; linarith) (mul_pos (by linarith) (by linarith)).ne')
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 {k : ℝ} (a : ⁅h, u⁆ = l • u) (b : ⁅h, v⁆ = k • v) (n : 2 < l + k) : ⁅u, v⁆ = 0 :=
  T.polynomial_rings_lt_lem_158 (matrix_linear_eq_zero_lem_378 a b) (n.trans_le (le_abs_self _))
theorem matrix_linear_exists_lem_858 (a : ⁅h, u⁆ = l • u) (n : 0 < l) : ⁅e, ⁅f, u⁆⁆ = l • u := by
  rw [leibniz_lie, T.coreArithmeticDef_570, a, T.matrix_linear_mem_of_mvpoly_poly_lem_134 T.he a (by linarith), lie_zero, add_zero]
theorem matrix_linear_exists_lem_22 (u : G) : ∃ a b c d g : G, u = a + b + c + d + g ∧ ⁅h, a⁆ = (-2 : ℝ) • a ∧ ⁅h, b⁆ = (-1 : ℝ) • b ∧
    ⁅h, c⁆ = (0 : ℝ) • c ∧ ⁅h, d⁆ = (1 : ℝ) • d ∧ ⁅h, g⁆ = (2 : ℝ) • g := by
  let s := fun a b c d g : ℝ => a • u + b • ⁅h, u⁆ + c • ⁅h, ⁅h, u⁆⁆ + d • ⁅h, ⁅h, ⁅h, u⁆⁆⁆ + g • ⁅h, ⁅h, ⁅h, ⁅h, u⁆⁆⁆⁆
  refine ⟨s 0 (1 / 12) (-1 / 24) (-1 / 12) (1 / 24), s 0 (-2 / 3) (2 / 3) (1 / 6) (-1 / 6), s 1 0 (-5 / 4) 0 (1 / 4),
    s 0 (2 / 3) (2 / 3) (-1 / 6) (-1 / 6), s 0 (-1 / 12) (-1 / 24) (1 / 12) (1 / 24), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [s, lie_add, lie_smul, (T.core_arithmetic_eq_lem_6 u).2] <;> module
end PolynomialRingsNs1402

variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G}
theorem matrix_linear_eq_zero_lem_1544 (C : SchemesCurvesNs156 κ θ) {k : ℝ} (a : ⁅h, u⁆ = l • u) (b : ⁅h, v⁆ = k • v) (n : l + k ≠ 0) : κ u v = 0 := by
  have := C.core_arithmetic_eq_lem_90 h u v
  simp only [a, b, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linarith)).resolve_left n
theorem PolynomialRingsNs1402.mvpoly_poly_eq_lem_20 (T : PolynomialRingsNs1402 e h f) (C : SchemesCurvesNs156 κ θ) (a : ⁅h, u⁆ = l • u) (n : ∀ w, ⁅h, w⁆ = -l • w → κ w u = 0) : u = 0 := by
  have z : ∀ (k : ℝ) w, ⁅h, w⁆ = k • w → κ u w = 0 := fun k w b =>
    (eq_or_ne (l + k) 0).elim (fun c => (C.symm _ _).trans (n w (by rwa [neg_eq_of_add_eq_zero_right c]))) (matrix_linear_eq_zero_lem_1544 C a b)
  obtain ⟨a, b, c, d, g, s, a1, mvpoly_poly_eq_lem_1986, c1, d1, g1⟩ := T.matrix_linear_exists_lem_22 (θ u)
  exact C.core_arithmetic_eq_zero_lem_608 (by simp only [SchemesCurvesNs156.ideal_eq_lem_78, s, map_add, z _ _ a1, z _ _ mvpoly_poly_eq_lem_1986, z _ _ c1, z _ _ d1, z _ _ g1, add_zero, neg_zero])
theorem PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1628 (T : PolynomialRingsNs1402 e h f) (C : SchemesCurvesNs156 κ θ) (n : ∀ w, ⁅h, w⁆ = (2 : ℝ) • w → κ w u = 0) : ∃ b c d g : G, u = b + c + d + g ∧
    ⁅h, b⁆ = (-1 : ℝ) • b ∧ ⁅h, c⁆ = (0 : ℝ) • c ∧ ⁅h, d⁆ = (1 : ℝ) • d ∧ ⁅h, g⁆ = (2 : ℝ) • g ∧
      ((∀ w, ⁅h, w⁆ = (1 : ℝ) • w → κ w u = 0) → b = 0) := by
  obtain ⟨a, b, c, d, g, rfl, a1, mvpoly_poly_eq_lem_1986, c1, d1, g1⟩ := T.matrix_linear_exists_lem_22 u
  obtain rfl : a = 0 := T.mvpoly_poly_eq_lem_20 C a1 fun w m => by
    rw [neg_neg] at m
    simpa [matrix_linear_eq_zero_lem_1544 C m mvpoly_poly_eq_lem_1986 (by norm_num), matrix_linear_eq_zero_lem_1544 C m c1 (by norm_num), matrix_linear_eq_zero_lem_1544 C m d1 (by norm_num), matrix_linear_eq_zero_lem_1544 C m g1 (by norm_num)] using n w m
  exact ⟨b, c, d, g, by rw [zero_add], mvpoly_poly_eq_lem_1986, c1, d1, g1, fun n => T.mvpoly_poly_eq_lem_20 C mvpoly_poly_eq_lem_1986 fun w m => by
    rw [neg_neg] at m
    simpa [matrix_linear_eq_zero_lem_1544 C m c1 (by norm_num), matrix_linear_eq_zero_lem_1544 C m d1 (by norm_num), matrix_linear_eq_zero_lem_1544 C m g1 (by norm_num)] using n w m⟩
theorem PolynomialRingsNs1402.lift (T : PolynomialRingsNs1402 e h f) (C : SchemesCurvesNs156 κ θ) (a : ⁅h, u⁆ = (1 : ℝ) • u) (b : ⁅h, v⁆ = (2 : ℝ) • v)
    (n : ∀ w, ⁅h, w⁆ = (1 : ℝ) • w ∨ ⁅h, w⁆ = (2 : ℝ) • w → κ w (θ (h + u + v)) = 0) : θ (h + u + v) = -(h + u + v) := by
  obtain ⟨b', c, d, g, s, -, c1, d1, g1, z⟩ := T.matrix_linear_eq_zero_lem_1628 C fun w m => n w (.inr m)
  obtain rfl := z fun w m => n w (.inl m)
  have h0 : ⁅h, h⁆ = (0 : ℝ) • h := by simp
  have t : ∀ w : G, ⁅h, w⁆ = (2 : ℝ) • w → ⁅h + u + v, w⁆ = (2 : ℝ) • w ∧ ⁅θ (h + u + v), w⁆ = ⁅c, w⁆ := fun w m => by
    simp [s, m, T.matrix_linear_mem_of_mvpoly_poly_lem_134 a m (by norm_num), T.matrix_linear_mem_of_mvpoly_poly_lem_134 b m (by norm_num), T.matrix_linear_mem_of_mvpoly_poly_lem_134 d1 m (by norm_num), T.matrix_linear_mem_of_mvpoly_poly_lem_134 g1 m (by norm_num), -map_add]
  have k : ⁅c, e⁆ + (2 : ℝ) • e = 0 := C.core_arithmetic_eq_zero_lem_608 (by
    have m : ⁅h, ⁅c, e⁆ + (2 : ℝ) • e⁆ = (2 : ℝ) • (⁅c, e⁆ + (2 : ℝ) • e) := by rw [lie_add, matrix_linear_eq_zero_lem_378 c1 T.he, lie_smul, T.he]; module
    have := C.ideal_eq_zero_lem_16 (θ (h + u + v)) e (⁅c, e⁆ + (2 : ℝ) • e)
    rw [C.sq, (t _ m).1, (t _ T.he).2, map_smul] at this
    rw [map_add (CoreArithmeticNs2378 κ θ), LinearMap.add_apply, this, map_smul (CoreArithmeticNs2378 κ θ), LinearMap.smul_apply, neg_add_cancel])
  have linear_recurrence_eq_lem_500 : κ h (h + c) = 0 := by
    have := C.core_arithmetic_eq_lem_90 e f (h + c)
    rw [T.coreArithmeticDef_570, ← lie_skew, add_lie, T.he, add_comm _ ⁅c, e⁆, k] at this
    simpa using this
  have linear_recurrence_eq_lem_320 : κ (h + u + v) (h + u + v + θ (h + u + v)) = 0 := by
    rw [s]
    rw [map_add] at linear_recurrence_eq_lem_500
    simp [matrix_linear_eq_zero_lem_1544 C h0 a, matrix_linear_eq_zero_lem_1544 C h0 b, matrix_linear_eq_zero_lem_1544 C h0 d1, matrix_linear_eq_zero_lem_1544 C h0 g1, matrix_linear_eq_zero_lem_1544 C a h0, matrix_linear_eq_zero_lem_1544 C b h0, matrix_linear_eq_zero_lem_1544 C a c1, matrix_linear_eq_zero_lem_1544 C b c1, linear_recurrence_eq_lem_500,
      matrix_linear_eq_zero_lem_1544 C a a, matrix_linear_eq_zero_lem_1544 C b b, matrix_linear_eq_zero_lem_1544 C a d1, matrix_linear_eq_zero_lem_1544 C b g1, matrix_linear_eq_zero_lem_1544 C a b (by norm_num), matrix_linear_eq_zero_lem_1544 C b a (by norm_num),
      matrix_linear_eq_zero_lem_1544 C a g1 (by norm_num), matrix_linear_eq_zero_lem_1544 C b d1 (by norm_num)]
  generalize h + u + v = H at *
  refine eq_neg_of_add_eq_zero_right (C.core_arithmetic_eq_zero_lem_608 ?_)
  have : θ (H + θ H) = H + θ H := by rw [map_add, C.sq, add_comm]
  rw [SchemesCurvesNs156.ideal_eq_lem_78, this, map_add κ, LinearMap.add_apply, C.iso, this, linear_recurrence_eq_lem_320, add_zero, neg_zero]

structure ArtinGaloisNs1088 (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y : G) : Prop extends SchemesCurvesNs156 κ θ where
  mvpolyPolyDef_720 : ∀ u, θ u = u + (2 : ℝ) • ⁅y, ⁅y, u⁆⁆
  IsCoreArithmeticLtPred24 : ∀ u : G, ⁅y, ⁅y, ⁅y, u⁆⁆⁆ = -⁅y, u⁆
namespace ArtinGaloisNs1088
variable (P : ArtinGaloisNs1088 κ θ y)
include P
theorem submoduleDef_184 (u : G) : θ ⁅y, u⁆ = -⁅y, u⁆ := by rw [P.mvpolyPolyDef_720, P.IsCoreArithmeticLtPred24]; module
theorem matrix_linear_prop_lem_28 (u v : G) : CoreArithmeticNs2378 κ θ u ⁅y, v⁆ = κ u ⁅y, v⁆ := by rw [SchemesCurvesNs156.ideal_eq_lem_78, P.submoduleDef_184, map_neg, neg_neg]
theorem primeDef (u : G) : CoreArithmeticNs2378 κ θ u u = 2 * CoreArithmeticNs2378 κ θ ⁅y, u⁆ ⁅y, u⁆ - κ u u := by
  rw [P.matrix_linear_prop_lem_28, P.core_arithmetic_eq_lem_90, SchemesCurvesNs156.ideal_eq_lem_78, P.mvpolyPolyDef_720, map_add, map_smul, smul_eq_mul]; ring
theorem core_arithmetic_exists_lem_182 (u : G) : CoreArithmeticNs2378 κ θ ⁅y, ⁅y, u⁆⁆ ⁅y, ⁅y, u⁆⁆ = CoreArithmeticNs2378 κ θ ⁅y, u⁆ ⁅y, u⁆ := by rw [P.matrix_linear_prop_lem_28, P.matrix_linear_prop_lem_28, P.core_arithmetic_eq_lem_90, P.IsCoreArithmeticLtPred24, map_neg, neg_neg]
theorem mvpoly_poly_eq_lem_14 (T : PolynomialRingsNs1402 e h f) {c : G} (a : ⁅h, u⁆ = (1 : ℝ) • u) (b : ⁅h, v⁆ = (2 : ℝ) • v) (d : ⁅h, c⁆ = (2 : ℝ) • c)
    (m : ⁅y, h + u + v - ⁅y, c⁆⁆ = 0) : θ (h + u + v) = -(h + u + v) := T.lift P.toSchemesCurvesNs156 a b fun w n => by
  obtain ⟨l, convexMeasureDef_642, n⟩ : ∃ l : ℝ, 0 < l ∧ ⁅h, w⁆ = l • w := n.elim (⟨1, one_pos, ·⟩) (⟨2, two_pos, ·⟩)
  have := P.core_arithmetic_eq_lem_90 c w y
  rw [T.matrix_linear_mem_of_mvpoly_poly_lem_134 d n (by linarith), ← lie_skew c] at this
  rw [lie_sub, sub_eq_zero] at m
  rw [P.mvpolyPolyDef_720, m, P.IsCoreArithmeticLtPred24]
  simpa [matrix_linear_eq_zero_lem_1544 P.toSchemesCurvesNs156 n (k := 0) (v := h) (by simp) (by linarith), matrix_linear_eq_zero_lem_1544 P.toSchemesCurvesNs156 n a (by linarith),
    matrix_linear_eq_zero_lem_1544 P.toSchemesCurvesNs156 n b (by linarith)] using this.symm
variable [FiniteDimensional ℝ G]
theorem star (T : PolynomialRingsNs1402 e h f) (hy : ∀ a m w : G, ⁅y, m⁆ = a → ⁅y, a⁆ = -m → ⁅h, w⁆ = (1 : ℝ) • w → ∀ ε > 0, ∃ (t : ℝ) (θ' : G →ₗ[ℝ] G),
    SchemesCurvesNs156 κ θ' ∧ CoreArithmeticNs2378 κ θ' w w ≤ ε ∧ θ' (m + t • ⁅e, a⁆ - (t ^ 2 / 2) • ⁅e, ⁅e, m⁆⁆) = -(m + t • ⁅e, a⁆ - (t ^ 2 / 2) • ⁅e, ⁅e, m⁆⁆)) :
    ∃ u v c : G, ⁅h, u⁆ = (1 : ℝ) • u ∧ ⁅h, v⁆ = (2 : ℝ) • v ∧ ⁅h, c⁆ = (2 : ℝ) • c ∧ ⁅y, h + u + v - ⁅y, c⁆⁆ = 0 := by
  have C := P.toSchemesCurvesNs156
  obtain ⟨_, ⟨_, r1, rfl⟩, o⟩ := P.proj ((ev h 1 ⊔ ev h 2 ⊔ (ev h 2).map (ad y)).map (ad y)) ⁅y, h⁆
  obtain ⟨_, r2, _, ⟨c, c1, rfl⟩, rfl⟩ := Submodule.mem_sup.1 r1
  obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 r2
  refine ⟨-u, -v, c, submodule_matrix_mem_lem_30.1 (neg_mem u1), submodule_matrix_mem_lem_30.1 (neg_mem v1), submodule_matrix_mem_lem_30.1 c1, ?_⟩
  have e1 : ⁅y, h⁆ - ad y (u + v + ad y c) = ⁅y, h + -u + -v - ⁅y, c⁆⁆ := by
    simp only [LieAlgebra.ad_apply, ← lie_sub]; congr 1; abel
  have polynomial_rings_le_lem_1078 : CoreArithmeticNs2378 κ θ ⁅y, h⁆ ⁅y, h + -u + -v - ⁅y, c⁆⁆ = CoreArithmeticNs2378 κ θ ⁅y, h + -u + -v - ⁅y, c⁆⁆ ⁅y, h + -u + -v - ⁅y, c⁆⁆ := by
    rw [← e1, map_sub (CoreArithmeticNs2378 κ θ), LinearMap.sub_apply, o _ ⟨_, r1, rfl⟩, sub_zero]
  rw [e1] at o
  generalize h + -u + -v - ⁅y, c⁆ = z at *
  have matrixLinearDef_1582 : ∀ w ∈ ev h 1 ⊔ ev h 2, κ w ⁅y, ⁅y, z⁆⁆ = 0 := fun w n => by
    simpa [P.matrix_linear_prop_lem_28, P.core_arithmetic_eq_lem_90] using o _ ⟨w, Submodule.mem_sup_left n, rfl⟩
  have om : ∀ w, ⁅h, w⁆ = (2 : ℝ) • w → κ w ⁅y, z⁆ = 0 := fun w n => by
    simpa [P.matrix_linear_prop_lem_28, P.core_arithmetic_eq_lem_90, P.IsCoreArithmeticLtPred24, -lie_skew] using o _ ⟨_, Submodule.mem_sup_right ⟨w, submodule_matrix_mem_lem_30.2 n, rfl⟩, rfl⟩
  obtain ⟨b, a0, a1, a2, polynomialRingsDef_692, -, h_eq_hyp_9234, h_eq_hyp_9562, h_le_hyp_738, k⟩ := T.matrix_linear_eq_zero_lem_1628 C fun w n => matrixLinearDef_1582 w (Submodule.mem_sup_right (submodule_matrix_mem_lem_30.2 n))
  obtain rfl := k fun w n => matrixLinearDef_1582 w (Submodule.mem_sup_left (submodule_matrix_mem_lem_30.2 n))
  obtain ⟨b, m0, m1, log_sum_prod_exists_lem, matrix_linear_le_lem_2338, mvpoly_poly_eq_lem_1986, h_step_hyp_40066, val_fld_146, h_step_hyp_63260, k⟩ := T.matrix_linear_eq_zero_lem_1628 C om
  have matrix_linear_eq_lem_13958 : ⁅h, ⁅e, ⁅y, ⁅y, z⁆⁆⁆⁆ = (2 : ℝ) • ⁅e, ⁅y, ⁅y, z⁆⁆⁆ := by
    simpa [polynomialRingsDef_692, T.matrix_linear_mem_of_mvpoly_poly_lem_134 T.he h_eq_hyp_9562 (by norm_num), T.matrix_linear_mem_of_mvpoly_poly_lem_134 T.he h_le_hyp_738 (by norm_num)] using T.up h_eq_hyp_9234
  have em : ⁅e, ⁅e, ⁅y, z⁆⁆⁆ = 0 := by
    simp [matrix_linear_le_lem_2338, T.matrix_linear_mem_of_mvpoly_poly_lem_134 T.he (T.up mvpoly_poly_eq_lem_1986) (by norm_num), T.matrix_linear_mem_of_mvpoly_poly_lem_134 T.he (T.up h_step_hyp_40066) (by norm_num), T.matrix_linear_mem_of_mvpoly_poly_lem_134 T.he val_fld_146 (by norm_num),
      T.matrix_linear_mem_of_mvpoly_poly_lem_134 T.he h_step_hyp_63260 (by norm_num)]
  obtain rfl := k fun w n => pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (le_of_forall_pos_le_add fun ε ε0 => by
    have nn := (C.complex_analytic_le_lem_20 ⁅y, z⁆).trans_eq (P.matrix_linear_prop_lem_28 _ _)
    obtain ⟨t, θ', C', q, p⟩ := hy _ _ w rfl (P.IsCoreArithmeticLtPred24 z) n (ε / (κ ⁅y, z⁆ ⁅y, z⁆ + 1)) (by positivity)
    rw [em, smul_zero, sub_zero] at p
    have := C'.core_arithmetic_le_lem w (⁅y, z⁆ + t • ⁅e, ⁅y, ⁅y, z⁆⁆⁆)
    rw [SchemesCurvesNs156.ideal_eq_lem_78 _ (_ + _), SchemesCurvesNs156.ideal_eq_lem_78 _ (_ + _), p] at this
    simp only [map_neg, neg_neg, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, matrix_linear_eq_zero_lem_1544 C n matrix_linear_eq_lem_13958 (by norm_num),
      matrix_linear_eq_zero_lem_1544 C matrix_linear_eq_lem_13958 matrix_linear_eq_lem_13958 (by norm_num), om _ matrix_linear_eq_lem_13958, C.symm ⁅y, z⁆ ⁅e, _⁆, smul_zero, add_zero] at this
    rw [le_div_iff₀ (by positivity)] at q
    nlinarith [C'.complex_analytic_le_lem_20 w]) (sq_nonneg _))
  obtain ⟨_, r, o⟩ := P.proj (ev h 1 ⊔ ev h 2) h
  obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 r
  have core_arithmetic_eq_lem_20322 := submodule_matrix_mem_lem_30.1 (neg_mem u1)
  have v2 := submodule_matrix_mem_lem_30.1 (neg_mem v1)
  have H := T.lift C core_arithmetic_eq_lem_20322 v2 fun w n => by
    have := o w (n.elim (fun n => Submodule.mem_sup_left (submodule_matrix_mem_lem_30.2 n)) fun n => Submodule.mem_sup_right (submodule_matrix_mem_lem_30.2 n))
    rwa [SchemesCurvesNs156.ideal_eq_lem_78, neg_eq_zero, show h - (u + v) = h + -u + -v by abel] at this
  have matrix_linear_mem_lem_1776 : ⁅h + -u + -v, ⁅y, z⁆⁆ = 0 := C.core_arithmetic_eq_zero_lem_608 (by
    have s : ⁅h + -u + -v, ⁅y, z⁆⁆ = (m1 + ⁅-u, m0⁆) + ((2 : ℝ) • log_sum_prod_exists_lem + ⁅-u, m1⁆ + ⁅-v, m0⁆) := by
      simp only [matrix_linear_le_lem_2338, add_lie, lie_add, zero_add, h_step_hyp_40066, val_fld_146, h_step_hyp_63260, T.matrix_linear_mem_of_mvpoly_poly_lem_134 core_arithmetic_eq_lem_20322 h_step_hyp_63260 (by norm_num), T.matrix_linear_mem_of_mvpoly_poly_lem_134 v2 val_fld_146 (by norm_num),
        T.matrix_linear_mem_of_mvpoly_poly_lem_134 v2 h_step_hyp_63260 (by norm_num)]
      module
    have s1 : ⁅h, m1 + ⁅-u, m0⁆⁆ = (1 : ℝ) • (m1 + ⁅-u, m0⁆) := by rw [lie_add, val_fld_146, matrix_linear_eq_zero_lem_378 core_arithmetic_eq_lem_20322 h_step_hyp_40066]; module
    have s2 : ⁅h, (2 : ℝ) • log_sum_prod_exists_lem + ⁅-u, m1⁆ + ⁅-v, m0⁆⁆ = (2 : ℝ) • ((2 : ℝ) • log_sum_prod_exists_lem + ⁅-u, m1⁆ + ⁅-v, m0⁆) := by
      rw [lie_add, lie_add, lie_smul, h_step_hyp_63260, matrix_linear_eq_zero_lem_378 core_arithmetic_eq_lem_20322 val_fld_146, matrix_linear_eq_zero_lem_378 v2 h_step_hyp_40066]; module
    rw [SchemesCurvesNs156.ideal_eq_lem_78, C.lie, H, P.submoduleDef_184, neg_lie, lie_neg, neg_neg, s, map_add, map_add κ, LinearMap.add_apply, LinearMap.add_apply,
      matrix_linear_eq_zero_lem_1544 C s1 s1 (by norm_num), matrix_linear_eq_zero_lem_1544 C s1 s2 (by norm_num), matrix_linear_eq_zero_lem_1544 C s2 s1 (by norm_num), matrix_linear_eq_zero_lem_1544 C s2 s2 (by norm_num)]
    simp)
  have matrix_linear_ne_zero_lem_38 := C.core_arithmetic_eq_lem_90 ⁅y, z⁆ (h + -u + -v) y
  rw [← lie_skew ⁅y, z⁆ (_ + _), matrix_linear_mem_lem_1776, ← lie_skew ⁅y, z⁆ y] at matrix_linear_ne_zero_lem_38
  refine C.core_arithmetic_eq_zero_lem_608 ?_
  rw [← polynomial_rings_le_lem_1078, P.matrix_linear_prop_lem_28, P.core_arithmetic_eq_lem_90]
  simpa [matrixLinearDef_1582 u (Submodule.mem_sup_left u1), matrixLinearDef_1582 v (Submodule.mem_sup_right v1), -lie_skew] using matrix_linear_ne_zero_lem_38.symm
end ArtinGaloisNs1088

theorem finrank_le_lem_260 [FiniteDimensional ℝ G] (C : SchemesCurvesNs156 κ θ) {B : ℝ} (b : ∀ v, CoreArithmeticNs2378 κ θ ⁅u, v⁆ ⁅u, v⁆ ≤ B * CoreArithmeticNs2378 κ θ v v) :
    CoreArithmeticNs2378 κ θ u u ≤ finrank ℝ G * B := by
  let _ := C.matrix_linear_prop_of_matrix_lem.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.matrix_linear_prop_of_matrix_lem.toCore
  let o := stdOrthonormalBasis ℝ G
  have e : CoreArithmeticNs2378 κ θ (θ u) (θ u) = ∑ i, CoreArithmeticNs2378 κ θ ⁅θ (θ u), o i⁆ ⁅θ (θ u), o i⁆ := by
    rw [SchemesCurvesNs156.ideal_eq_lem_78, C.tr, LinearMap.trace_eq_sum_inner _ o, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => neg_eq_iff_eq_neg.2 ((C.matrix_linear_eq_lem_10102 _ _).trans (C.ideal_eq_zero_lem_16 _ _ _))
  rw [← C.matrix_linear_eq_lem_3416, e, C.sq]
  refine (Finset.sum_le_card_nsmul _ _ B fun i _ => (b _).trans_eq ?_).trans_eq (by simp)
  rw [show CoreArithmeticNs2378 κ θ (o i) (o i) = 1 from (real_inner_self_eq_norm_sq (o i)).trans (by rw [o.norm_eq_one, one_pow]), mul_one]
theorem mvpoly_poly_eq_lem_416 (C : SchemesCurvesNs156 κ θ) : ∃ q : Seminorm ℝ G, ∀ u, q u ^ 2 = CoreArithmeticNs2378 κ θ u u := by
  let _ := C.matrix_linear_prop_of_matrix_lem.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.matrix_linear_prop_of_matrix_lem.toCore
  exact ⟨normSeminorm ℝ G, fun u => (real_inner_self_eq_norm_sq u).symm⟩

omit [LieRing G] [LieAlgebra ℝ G] in
theorem matrix_linear_le_lem_228 {S : G → Prop} {φ ν : G → ℝ} {B c : ℝ} (n : ∀ u, 0 ≤ ν u) (constantZero : 0 ≤ B) (c0 : 0 ≤ c) (a : ∀ u, S u → φ u ≤ B * ν u)
    (s : ∀ b, 0 ≤ b → (∀ u, S u → φ u ≤ b * ν u) → ∀ u, S u → φ u ≤ (b / 2 + c) * ν u) (m : S u) : φ u ≤ (1 + 2 * c) * ν u := by
  have k : ∀ j : ℕ, ∀ u, S u → φ u ≤ (B / 2 ^ j + 2 * c) * ν u := fun j => by
    induction j with
    | zero => exact fun u m => (a u m).trans (mul_le_mul_of_nonneg_right (by simpa) (n u))
    | succ j i => exact fun u m => (s _ (by positivity) i u m).trans_eq (by ring)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt B one_lt_two
  exact (k j u m).trans (mul_le_mul_of_nonneg_right (add_le_add_left ((div_le_one (by positivity)).2 hj.le) _) (n u))

theorem matrix_linear_le_lem_2464 (P : ArtinGaloisNs1088 κ θ y) (T : PolynomialRingsNs1402 e h f) (ν : Seminorm ℝ G) {c t : ℝ} (c1 : 1 ≤ c) (t0 : 0 ≤ t)
    (matrix_linear_le_of_matrix_lem_2 : ∀ a b, ν ⁅a, b⁆ ≤ c * (ν a * ν b)) (abs_ne_zero_lem_140 : ∀ a, -κ a a ≤ (c * ν a) ^ 2) (h_step_hyp_7324 : CoreArithmeticNs2378 κ θ y y ≤ c ^ 2)
    (ne : ∀ u, ν ⁅e, u⁆ ≤ c * ν u) (sum_exists_of_lin_indep_lem : ∀ u, ν ⁅f, u⁆ ≤ c * ν u)
    (hy : ∀ u m, m = ⁅y, u - (t ^ 2 / 2) • ⁅e, ⁅e, u⁆⁆ - ⁅y, t • ⁅e, u⁆⁆⁆ → CoreArithmeticNs2378 κ θ m m ≤ (c * ν u) ^ 2) (l : ℤ)
    (a : ⁅h, w⁆ = (l : ℝ) • w) : CoreArithmeticNs2378 κ θ w w * (1 + t) ^ l ≤ 200 * c ^ 10 * ν w ^ 2 := by
  have C := P.toSchemesCurvesNs156
  obtain ⟨q, hq⟩ := mvpoly_poly_eq_lem_416 C
  obtain ⟨p, hp⟩ : ∃ p : Seminorm ℝ G, ∀ u, p u = q ⁅y, u⁆ := ⟨q.comp (ad y), fun _ => rfl⟩
  have c0 : 0 ≤ c := by linarith
  have n0 := apply_nonneg ν
  have p0 := apply_nonneg p
  have q0 := apply_nonneg q
  have mvpolyPolyDef_182 : ∀ {i j : ℕ} {z : ℝ}, i ≤ j → 0 ≤ z → c ^ i * z ≤ c ^ j * z := fun l z => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c1 l) z
  have cs : ∀ u v, |CoreArithmeticNs2378 κ θ u v| ≤ q u * q v := fun u v => abs_le_of_sq_le_sq' (by rw [mul_pow, hq, hq]; exact C.core_arithmetic_le_lem u v) (by positivity) |> abs_le.2
  have qq : ∀ u, q u ^ 2 = 2 * p u ^ 2 - κ u u := fun u => by rw [hp, hq, hq, P.primeDef]
  have matrixLinearDef_906 : ∀ {k : ℝ} {u}, ⁅h, u⁆ = k • u → k ≠ 0 → CoreArithmeticNs2378 κ θ u u = 2 * p u ^ 2 := fun a k => by
    rw [← hq, qq, matrix_linear_eq_zero_lem_1544 C a a (add_self_eq_zero.not.2 k), sub_zero]
  have pj : ∀ u, p ⁅y, u⁆ = p u := fun u => (sq_eq_sq₀ (p0 _) (p0 _)).1 (by rw [hp, hp, hq, hq, P.core_arithmetic_exists_lem_182])
  have st : ∀ (r : Seminorm ℝ G) u, r (t • u) = t * r u := fun r u => by rw [map_smul_eq_mul, Real.norm_of_nonneg t0]
  have hy : ∀ u, p (u - (t ^ 2 / 2) • ⁅e, ⁅e, u⁆⁆ - ⁅y, t • ⁅e, u⁆⁆) ≤ c * ν u := fun u =>
    (sq_le_sq₀ (p0 _) (by positivity)).1 (by rw [hp, hq]; exact hy u _ rfl)
  have det_eq_lem_342 : ∀ u, p u ≤ t ^ 2 / 2 * p ⁅e, ⁅e, u⁆⁆ + t * p ⁅e, u⁆ + c * ν u := fun u => by
    have a := le_map_add_map_sub p u ((t ^ 2 / 2) • ⁅e, ⁅e, u⁆⁆)
    have b := le_map_add_map_sub p (u - (t ^ 2 / 2) • ⁅e, ⁅e, u⁆⁆) ⁅y, t • ⁅e, u⁆⁆
    rw [pj, st] at b
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity)] at a
    linarith [hy u]
  have prop_fld_1884 : ∀ v, ⁅e, ⁅e, v⁆⁆ = 0 → (t * p ⁅e, v⁆) ^ 2 ≤ c * (t * q ⁅v, ⁅e, v⁆⁆) + c * ν v * (t * p ⁅e, v⁆) := fun v z => by
    have k := hy v
    rw [z, smul_zero, sub_zero] at k
    rw [← st p, ← st q, ← lie_smul t v]
    generalize t • ⁅e, v⁆ = w at *
    obtain ⟨d, rfl⟩ : ∃ d, v = d + ⁅y, w⁆ := ⟨_, (sub_add_cancel _ _).symm⟩
    rw [add_sub_cancel_right] at k
    have a := (abs_le.1 (cs ⁅d + ⁅y, w⁆, w⁆ y)).2
    have b := (abs_le.1 (cs ⁅y, ⁅y, d⁆⁆ ⁅y, w⁆)).2
    have core_arithmetic_le_lem_1694 : q y ≤ c := (sq_le_sq₀ (q0 _) c0).1 ((hq y).trans_le h_step_hyp_7324)
    rw [SchemesCurvesNs156.ideal_eq_lem_78, P.mvpolyPolyDef_720, lie_self, lie_zero, smul_zero, add_zero, C.core_arithmetic_eq_lem_90, neg_neg, ← lie_skew, lie_add, map_neg, map_add] at a
    rw [← hp, ← hp, pj, P.matrix_linear_prop_lem_28, C.symm, C.core_arithmetic_eq_lem_90, P.IsCoreArithmeticLtPred24, map_neg, neg_neg] at b
    have g : p w ^ 2 = -κ w ⁅y, ⁅y, w⁆⁆ := by rw [hp, hq, P.matrix_linear_prop_lem_28, C.core_arithmetic_eq_lem_90]
    nlinarith [mul_le_mul_of_nonneg_left core_arithmetic_le_lem_1694 (q0 ⁅d + ⁅y, w⁆, w⁆), mul_le_mul_of_nonneg_right k (p0 w)]
  have hi : ∀ {k : ℝ} {u}, ⁅h, u⁆ = k • u → 0 < k → p u ≤ c * ν u := fun {_ u} a k => by
    simpa [T.matrix_linear_mem_of_mvpoly_poly_lem_134 T.he a (by linarith)] using det_eq_lem_342 u
  have complexAnalyticDef_38 : ∀ {u}, ⁅h, u⁆ = (2 : ℝ) • u → t * p u ≤ 5 * c ^ 3 * ν u := fun {u} m =>
    (matrix_linear_le_lem_228 (S := fun u => ⁅h, u⁆ = (2 : ℝ) • u) (φ := fun u => t * p u) (B := t * c) (c := 2 * c ^ 3) n0 (by positivity) (by positivity)
      (fun u m => (mul_le_mul_of_nonneg_left (hi m two_pos) t0).trans_eq (by ring)) (fun b matrix_linear_eq_lem_4104 i u m => by
        obtain ⟨v, v0, ev, matrixDef_726⟩ : ∃ v : G, ⁅h, v⁆ = (0 : ℝ) • v ∧ ⁅e, v⁆ = u ∧ ν v ≤ c * ν u := ⟨(2⁻¹ : ℝ) • ⁅f, u⁆, by simp [T.deriv_norm_integral_le_lem_2 m],
          by simp [T.matrix_linear_exists_lem_858 m two_pos], by rw [map_smul_eq_mul]; norm_num; linarith [sum_exists_of_lin_indep_lem u, n0 ⁅f, u⁆]⟩
        have k := prop_fld_1884 v (by rw [ev, T.matrix_linear_mem_of_mvpoly_poly_lem_134 T.he m (by norm_num)])
        have m' := matrix_linear_eq_zero_lem_378 v0 m
        rw [ev] at k
        rw [zero_add] at m'
        have a1 : q ⁅v, u⁆ ≤ 2 * p ⁅v, u⁆ := (sq_le_sq₀ (q0 _) (by positivity)).1 (by rw [hq, matrixLinearDef_906 m' two_ne_zero]; nlinarith)
        have a2 : t * q ⁅v, u⁆ ≤ 2 * (b * (c * (c * ν u * ν u))) := (mul_le_mul_of_nonneg_left a1 t0).trans (by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left ((i _ m').trans (by gcongr; exact (matrix_linear_le_of_matrix_lem_2 _ _).trans (by gcongr))) two_pos.le)
        have a3 : c * ν v ≤ c ^ 3 * ν u := (mul_le_mul_of_nonneg_left matrixDef_726 c0).trans (by linarith [mvpolyPolyDef_182 (i := 2) (j := 3) (by norm_num) (n0 u)])
        have schemesCurvesDef_408 : 0 ≤ t * p u := by positivity
        have z0 : 0 ≤ c ^ 3 * ν u := by positivity
        have mvpoly_poly_eq_lem_1986 : 0 ≤ b * ν u := by positivity
        have linear_recurrence_eq_lem_500 : (t * p u) ^ 2 ≤ 2 * (b * ν u) * (c ^ 3 * ν u) + c ^ 3 * ν u * (t * p u) := by
          linarith [mul_le_mul_of_nonneg_left a2 c0, mul_le_mul_of_nonneg_right a3 schemesCurvesDef_408]
        rw [show (b / 2 + 2 * c ^ 3) * ν u = b * ν u / 2 + 2 * (c ^ 3 * ν u) by ring]
        generalize t * p u = φ at *
        generalize c ^ 3 * ν u = z at *
        generalize b * ν u = b at *
        by_contra! g
        nlinarith [sq_nonneg (b / 2 - z), mul_self_lt_mul_self (by positivity : 0 ≤ b / 2 + z) (by linarith : b / 2 + z < φ - z)]) m).trans
      (by linarith [mvpolyPolyDef_182 (i := 0) (j := 3) (by norm_num) (n0 u)])
  have polynomial_rings_lt_lem_158 : ∀ {u}, ⁅h, u⁆ = (0 : ℝ) • u → p u ≤ 6 * c ^ 4 * ν u ∧ q u ≤ 13 * c ^ 4 * ν u := fun {u} m => by
    have m' := T.up m
    rw [add_zero] at m'
    have a := det_eq_lem_342 u
    rw [T.matrix_linear_mem_of_mvpoly_poly_lem_134 T.he m' (by norm_num), map_zero] at a
    have b := mvpolyPolyDef_182 (i := 1) (j := 4) (by norm_num) (n0 u)
    have d : q u ≤ 2 * p u + c * ν u := (sq_le_sq₀ (q0 _) (by positivity)).1 (by
      nlinarith [qq u, abs_ne_zero_lem_140 u, mul_nonneg (p0 u) (mul_nonneg c0 (n0 u))])
    constructor <;> linarith [complexAnalyticDef_38 m', mul_le_mul_of_nonneg_left (ne u) (pow_nonneg c0 3)]
  have abelianHeightsDef_260 : ∀ {v}, ⁅h, v⁆ = (-1 : ℝ) • v → t * p ⁅e, v⁆ ^ 2 ≤ 14 * c ^ 7 * ν v ^ 2 := fun {v} m => by
    have m' := T.up m
    have k := prop_fld_1884 v (T.matrix_linear_mem_of_mvpoly_poly_lem_134 T.he m' (by norm_num))
    have a : q ⁅v, ⁅e, v⁆⁆ ≤ 13 * c ^ 4 * (c * (ν v * (c * ν v))) :=
      (polynomial_rings_lt_lem_158 (by simpa [show (-1 : ℝ) + (2 + -1) = 0 by norm_num] using matrix_linear_eq_zero_lem_378 m m')).2.trans (by gcongr; exact (matrix_linear_le_of_matrix_lem_2 _ _).trans (by gcongr; exact ne v))
    have b : p ⁅e, v⁆ ≤ c * (c * ν v) := (hi m' (by norm_num)).trans (by gcongr; exact ne v)
    rcases t0.eq_or_lt with rfl | t1
    · rw [zero_mul]; positivity
    refine le_of_mul_le_mul_left ?_ t1
    linarith [mul_le_mul_of_nonneg_left a (mul_nonneg c0 t0), mul_le_mul_of_nonneg_left b (mul_nonneg (mul_nonneg c0 (n0 v)) t0),
      mvpolyPolyDef_182 (i := 3) (j := 7) (by norm_num) (mul_nonneg t0 (sq_nonneg (ν v)))]
  have s0 := sq_nonneg (ν w)
  have t1 : 0 < 1 + t := by linarith
  by_cases g : 2 < |l|
  · rw [T.polynomial_rings_lt_lem_158 a (by exact_mod_cast g)]; simp
  obtain ⟨g1, g2⟩ := abs_le.1 (not_lt.1 g)
  interval_cases l <;> push_cast at a
  · have m := T.up a
    rw [add_neg_cancel] at m
    have m' := T.up m
    rw [add_zero] at m'
    have b : p w ≤ 9 * (c ^ 5 * ν w) * (1 + t) := by
      have x := (complexAnalyticDef_38 m').trans (show _ ≤ 5 * c ^ 3 * (c * (c * ν w)) by gcongr; exact (ne _).trans (by gcongr; exact ne w))
      have x' := (polynomial_rings_lt_lem_158 m).1.trans (show _ ≤ 6 * c ^ 4 * (c * ν w) by gcongr; exact ne w)
      linarith [det_eq_lem_342 w, mul_le_mul_of_nonneg_left x t0, mul_le_mul_of_nonneg_left x' t0, mvpolyPolyDef_182 (i := 1) (j := 5) (by norm_num) (n0 w),
        mul_nonneg (pow_nonneg c0 5) (n0 w), mul_nonneg (mul_nonneg (pow_nonneg c0 5) (n0 w)) t0]
    rw [matrixLinearDef_906 a (by norm_num), zpow_neg, zpow_ofNat, mul_inv_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (p0 w) b 2, sq_nonneg (c ^ 5 * ν w * (1 + t))]
  · have b := det_eq_lem_342 w
    rw [T.matrix_linear_mem_of_mvpoly_poly_lem_134 T.he (T.up a) (by norm_num), map_zero, mul_zero, zero_add] at b
    rw [matrixLinearDef_906 a (by norm_num), zpow_neg_one, mul_inv_le_iff₀ t1]
    linarith [pow_le_pow_left₀ (p0 w) b 2, sq_nonneg (t * p ⁅e, w⁆ - c * ν w), mul_le_mul_of_nonneg_left (abelianHeightsDef_260 a) t0,
      mvpolyPolyDef_182 (i := 2) (j := 10) (by norm_num) s0, mvpolyPolyDef_182 (i := 7) (j := 10) (by norm_num) (mul_nonneg t0 s0),
      mul_nonneg (pow_nonneg c0 10) s0, mul_nonneg (pow_nonneg c0 10) (mul_nonneg t0 s0)]
  · rw [zpow_zero, mul_one, ← hq]
    linarith [pow_le_pow_left₀ (q0 w) (polynomial_rings_lt_lem_158 a).2 2, mvpolyPolyDef_182 (i := 8) (j := 10) (by norm_num) s0, mul_nonneg (pow_nonneg c0 10) s0]
  · have b := abelianHeightsDef_260 (v := ⁅f, w⁆) (by rw [T.deriv_norm_integral_le_lem_2 a]; norm_num)
    rw [T.matrix_linear_exists_lem_858 a one_pos, one_smul] at b
    rw [matrixLinearDef_906 a one_ne_zero, zpow_one]
    linarith [pow_le_pow_left₀ (p0 w) (hi a one_pos) 2, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (n0 _) (sum_exists_of_lin_indep_lem w) 2) (pow_nonneg c0 7),
      mvpolyPolyDef_182 (i := 2) (j := 10) (by norm_num) s0, mvpolyPolyDef_182 (i := 9) (j := 10) (by norm_num) s0, mul_nonneg (pow_nonneg c0 10) s0]
  · have b : p w * (1 + t) ≤ 6 * c ^ 3 * ν w := by linarith [complexAnalyticDef_38 a, hi a two_pos, mvpolyPolyDef_182 (i := 1) (j := 3) (by norm_num) (n0 w)]
    rw [matrixLinearDef_906 a two_ne_zero, zpow_ofNat]
    linarith [pow_le_pow_left₀ (by positivity) b 2, mvpolyPolyDef_182 (i := 6) (j := 10) (by norm_num) s0, mul_nonneg (pow_nonneg c0 10) s0]

end PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs1050
