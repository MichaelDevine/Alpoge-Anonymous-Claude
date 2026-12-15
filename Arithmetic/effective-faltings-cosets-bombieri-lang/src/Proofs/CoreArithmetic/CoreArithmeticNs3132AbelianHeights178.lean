module
public import Proofs.AbelianHeights.CompleteVarietiesWittSubspaceNs188

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs3132
open AbcStatement NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

theorem abelian_heights_prop_lem_178 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F} (ht : Exceptional e t) :
    Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, core_arithmetic_eq_lem_15176⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, core_arithmetic_eq_lem_15176⟩

theorem artin_galois_prop_lem_3028 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  abelian_heights_prop_lem_178 h hx

theorem core_arithmetic_prop_lem_2374 {e e' : ℕ} (h : e ≤ e') {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : CoreArithmeticNs62 K F}
    (hz : IsWittSubspaceMemPred14 e' y z) : IsWittSubspaceMemPred14 e y z :=
  fun f hf => hz f (artin_galois_prop_lem_3028 h hf)

theorem polynomial_rings_le_lem_1326 {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ} {𝒜 : V.MatrixLinearNs52 q s} {g g' : ℕ}
    (h : g ≤ g') (h𝒜 : 𝒜.PolynomialRingsNs10 g) : 𝒜.PolynomialRingsNs10 g' :=
  ⟨h𝒜.1.trans h, fun i j => artin_galois_prop_lem_3028 h (h𝒜.2 i j)⟩

theorem core_arithmetic_prop_lem_2228 {K ι : Type} [Field K] [CharZero K] {n : ℕ} {g g' : ℕ} (h : g ≤ g') {τ : Fin n → K}
    {deriv_sum_eq_of_coeff_lem : Fin n → Derivation ℚ K K} {t : ι → K} {b : K} (hb : AbelianHeightsConstantsNs g τ deriv_sum_eq_of_coeff_lem t b) : AbelianHeightsConstantsNs g' τ deriv_sum_eq_of_coeff_lem t b := by
  intro O hO
  obtain ⟨u, hu, core_arithmetic_eq_lem_15176⟩ := hb O hO
  exact ⟨u, fun i => artin_galois_prop_lem_3028 h (hu i), core_arithmetic_eq_lem_15176⟩

theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 1 ≤ G b :=
  ((by omega : b + 1 ≤ b + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem matrix_linear_eq_lem_226 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {c : K} (h : c ∈ z.A) :
    z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

theorem artin_galois_mem_lem_24 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [matrix_linear_eq_lem_226 z ha, matrix_linear_eq_lem_226 z hb, matrix_linear_eq_lem_226 z (mul_mem ha hb), ← map_mul]
  rfl

theorem polynomial_rings_ne_zero_lem_4 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) {n : ℕ} {K F : Type} [Field K] [CharZero K]
    [Field F] {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {z : CoreArithmeticNs62 K F} {g : ℕ} (hz : IsWittSubspaceMemPred14 (G g) y z)
    {c : K} (hc : AlgOfSize g y c) (h0 : c ≠ 0) :
    c ∈ z.A ∧ c⁻¹ ∈ z.A ∧ z.val c⁻¹ = (z.val c)⁻¹ ∧ z.val c ≠ 0 := by
  have hci : AlgOfSize (G g) y c⁻¹ :=
    ((hS.1 ⟨K, Fin n, y, hy⟩ g c c hc hc).2.2.2.1 :)
  have abs_eq_lem_1044 : c ∈ z.A := hz c (artin_galois_prop_lem_3028 ((Nat.le_succ g).trans (combinatorics_graph_le_lem_1332 hG g)) hc)
  have h_step_hyp_14640 : c⁻¹ ∈ z.A := hz _ hci
  have h1 : z.val c * z.val c⁻¹ = 1 := by
    rw [← artin_galois_mem_lem_24 z abs_eq_lem_1044 h_step_hyp_14640, mul_inv_cancel₀ h0]
    rw [matrix_linear_eq_lem_226 z (one_mem _)]
    exact map_one z.φ
  exact ⟨abs_eq_lem_1044, h_step_hyp_14640, (inv_eq_of_mul_eq_one_right h1).symm, left_ne_zero_of_mul_eq_one h1⟩

theorem core_arithmetic_prop_lem_2888 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) {n : ℕ} {K : Type} [Field K] [CharZero K]
    {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {κ φ h : K} (hκ : AlgOfSize g y κ)
    (hφ : AlgOfSize g y φ) (hh : AlgOfSize g y h) :
    AlgOfSize (G (G g)) y (κ / φ) ∧ AlgOfSize (G (G (G g))) y (κ / φ * h) := by
  let E : ArtinGaloisNs758 := ⟨K, Fin n, y, hy⟩
  have hg : g ≤ G g := (Nat.le_succ g).trans (combinatorics_graph_le_lem_1332 hG g)
  have h_le_hyp_724 : G g ≤ G (G g) := (Nat.le_succ _).trans (combinatorics_graph_le_lem_1332 hG _)
  have h_eq_hyp_890 : AlgOfSize (G g) y φ⁻¹ := ((hS.1 E g φ φ hφ hφ).2.2.2.1 :)
  have log_height_le_lem_26 : AlgOfSize (G (G g)) y (κ / φ) := by
    rw [div_eq_mul_inv]
    exact ((hS.1 E (G g) κ φ⁻¹ (artin_galois_prop_lem_3028 hg hκ) h_eq_hyp_890).2.1 :)
  exact ⟨log_height_le_lem_26, ((hS.1 E (G (G g)) (κ / φ) h log_height_le_lem_26 (artin_galois_prop_lem_3028 (hg.trans h_le_hyp_724) hh)).2.1 :)⟩

end Arithmetic2.CompleteVarieties.CoreArithmeticNs3132
