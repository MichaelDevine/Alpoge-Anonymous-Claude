import Proofs.SchemesCurves.CoreArithmeticNs1558ArtinGalois40
import Proofs.PolynomialRings.PolynomialRingsNs1842LogLe14
import Proofs.CoreArithmetic.PolynomialRingsNs1842CoreArithmeticLe
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe
import Proofs.ArtinGalois.CoreArithmeticNs3132MvpolyPolyLe
import Proofs.CoreArithmetic.CoreArithmeticNs3132PolynomialRingsNe

noncomputable section
namespace Arithmetic2.CoreArithmeticNs1558
open AbcStatement MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.V.SharpForm Arithmetic2.CompleteVarieties
open Arithmetic2.CompleteVarieties.CoreArithmeticNs3132 Arithmetic2.PolynomialRingsNs1842

namespace PolynomialRingsNs1722

theorem mvpoly_poly_prop_lem_306 {σ : Type} {g a b : ℕ} (i j : σ) (h : a + b ≤ g) :
    Bounded2 g (MvPolynomial.X i ^ a * MvPolynomial.X j ^ b : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]; exact h), ?_⟩
  classical
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton, coeff_monomial, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

theorem artin_galois_le_lem_2720 {m : ℕ} (a : ℕ) (h : m ≤ 4) : m ≤ (a + 2) ^ 2 :=
  h.trans (by simpa using Nat.pow_le_pow_left (show 2 ≤ a + 2 by omega) 2)

variable {a : ℕ} {G : ℕ → ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K}

theorem polynomial_rings_prop_lem_1912 (hF : IsMatrixDetSumNePred a G z) {g d m : ℕ} (hdm : d + m ≤ g) {κ φ h j : K}
    (hκ : AlgOfSize g z κ) (hφ : AlgOfSize g z φ) (hh : AlgOfSize g z h) (hj : AlgOfSize g z j) (h_ne_zero_hyp_34 : φ ≠ 0)
    (hj0 : j ≠ 0) : AlgOfSize (G (2 * g + 1)) z ((κ / (φ * j)) ^ d * h ^ m) := by
  have h2 : g ≤ 2 * g + 1 := by omega
  refine hF.quot (2 * g + 1) (Fin 4) ![κ, φ, h, j] _ (artin_galois_le_lem_2720 a (by simp)) (fun l => ?_) ?_
  · fin_cases l
    exacts [PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 h2 hκ, PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 h2 hφ,
      PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 h2 hh, PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 h2 hj]
  · refine ⟨MvPolynomial.X 0 ^ d * MvPolynomial.X 2 ^ m, MvPolynomial.X 1 ^ d * MvPolynomial.X 3 ^ d,
      mvpoly_poly_prop_lem_306 _ _ (by omega),
      mvpoly_poly_prop_lem_306 _ _ (by omega), ?_, ?_⟩
    · simp [h_ne_zero_hyp_34, hj0]
    · simp only [map_mul, map_pow, aeval_X]
      simp only [Matrix.cons_val, div_pow, mul_pow]
      field_simp

theorem polynomial_rings_prop_lem_1584 (hF : IsMatrixDetSumNePred a G z) {g d : ℕ} (hd : 1 + d ≤ g) {x y : K} (hx : AlgOfSize g z x)
    (hy : AlgOfSize g z y) : AlgOfSize (G g) z (x * y ^ d) := by
  refine hF.quot g (Fin 2) ![x, y] _ (artin_galois_le_lem_2720 a (by simp)) (fun l => ?_)
    ⟨MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ d, 1, mvpoly_poly_prop_lem_306 _ _ hd, mvpoly_poly_eq_lem_34 g, by simp, by simp⟩
  fin_cases l
  exacts [hx, hy]

theorem polynomial_rings_le_lem_1374 (g : ℕ) :
    (abelian_heights_le_lem_190 (g + 1))^[99 ^ 2 * (2 * (g + 1) + 1) + 9] (2 * g + 1) ≤ size (artinGaloisDef_40 g) := by
  have h := CoreArithmeticNs1228.core_arithmetic_le_lem_2330 (f := abelian_heights_le_lem_190 (g + 1)) (s := 10 ^ 5 * (g + 1 + 1) + 1)
    (fun b L hb => CoreArithmeticNs1228.core_arithmetic_le_lem_3960 hb) (99 ^ 2 * (2 * (g + 1) + 1) + 9) (CoreArithmeticNs1228.core_arithmetic_le_lem_2364 (2 * g + 1))
  refine le_trans (by omega) (h.trans (polynomial_rings_le_lem_1326 ?_))
  unfold artinGaloisDef_40
  nlinarith [Nat.zero_le g]

theorem matrix_linear_eq_lem_8170 {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s)
    (deriv_sum_eq_of_coeff_lem : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (u : Fin V.dim → V.K) :
    abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem u = (artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem).matrixDetDef_90 u := by
  unfold abelianHeightsDef_608
  rw [← Matrix.det_transpose]
  rfl

end PolynomialRingsNs1722

open PolynomialRingsNs1722 in
theorem polynomial_rings_eq_lem_7076 : PolynomialRingsNs1722 := by
  intro h_step_hyp_33864 h_step_hyp_45532 h_step_hyp_14776 h_step_hyp_57816 g k _ _ V q s 𝒜 deriv_sum_eq_of_coeff_lem K φ κ i Y W c h j h𝒜 hU diff_deriv_eq_lem_12 hK hφ hκ hYW hc hY hW h_step_hyp_12132
  classical
  have hbound := polynomial_rings_le_lem_1374 g
  have t1 : ArtinGaloisNs2378 (g + 1) (abelian_heights_le_lem_190 (g + 1)) := by
    have := h_step_hyp_14776 (g + 1) 1 one_pos
    rwa [Function.iterate_one] at this
  have h_eq_hyp_8820 := h_step_hyp_57816 g
  generalize 99 ^ 2 * (2 * (g + 1) + 1) = N at hbound h_eq_hyp_8820
  have hqs := h𝒜.1
  have hinj : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
  have hds : V.dim ≤ s := by simpa using Fintype.card_le_of_injective _ hinj
  have val_prod_le_lem_4 : IsTranscendenceBasis ℚ 𝒜.τ :=
    (h_step_hyp_45532 V.K V.dim 𝒜.τ).1 g ⟨𝒜.independent, by omega, s, by omega, 𝒜.t 0, fun l => h𝒜.2 0 l, 𝒜.schemes_curves_ne_zero_lem_170⟩
  have h_step_hyp_39190 : IsPolynomialRingsLePred166 (g + 1) (artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem) (artinGaloisDef_470 𝒜) :=
    ⟨val_prod_le_lem_4, show V.dim ≤ g + 1 by omega, show s + 1 ≤ g + 1 by omega⟩
  have val_fld_1424 : IsMatrixDetSumNePred (g + 1) (abelian_heights_le_lem_190 (g + 1)) 𝒜.τ := t1.field V.K V.dim 𝒜.τ val_prod_le_lem_4 (by omega)
  have h_ne_zero_hyp_34 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_le_hyp_5262 : κ ≠ 0 := polynomial_rings_ne_zero_lem_36 hU hκ.1
  obtain ⟨⟨i₀, hi₀⟩, ⟨l₀, hl₀⟩, hO⟩ := h_step_hyp_33864 k V (𝒜.U i) s g (𝒜.t i) 𝒜.τ deriv_sum_eq_of_coeff_lem K φ κ Y W c h j hU
    (𝒜.mvpolyPolyDef_1202 i) diff_deriv_eq_lem_12 hK hκ.1 hYW hY hW
  refine ⟨⟨l₀, hl₀⟩, fun l hjl O h_step_hyp_50426 => ?_⟩
  set x₀ := 2 * g + 1 with hx₀
  have val_fld_2938 := t1.log_le_lem_14 x₀
  let b : Fin g → V.K := fun i' => (κ / (φ * j l)) ^ c.den * h i' ^ c.num
  have hbs : ∀ i', AlgOfSize (abelian_heights_le_lem_190 (g + 1) x₀) 𝒜.τ (b i') := fun i' =>
    polynomial_rings_prop_lem_1912 val_fld_1424 (by omega) hκ.2 hφ (h_step_hyp_12132 i').1 (h_step_hyp_12132 l).2 h_ne_zero_hyp_34 hjl
  have polynomial_rings_eq_lem_496 : b i₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (div_ne_zero h_le_hyp_5262 (mul_ne_zero h_ne_zero_hyp_34 hjl))) (pow_ne_zero _ hi₀)
  have hLog : IsPolynomialRingsPropPred58 (abelian_heights_le_lem_190 (g + 1) x₀) (artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem) (artinGaloisDef_470 𝒜) c.den (𝒜.t i) b :=
    ⟨artin_galois_prop_lem_1386 h𝒜 (by omega) deriv_sum_eq_of_coeff_lem, artin_galois_prop_lem_1360 𝒜 deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12, by omega,
      fun l' => PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 (by omega) (h𝒜.2 i l'), hbs, ⟨i₀, polynomial_rings_eq_lem_496⟩,
      fun O' h_eq_hyp_4800 h_step_hyp_55272 => hO l hjl O' h_eq_hyp_4800 h_step_hyp_55272⟩
  obtain ⟨u, i', ⟨hu, -⟩, core_arithmetic_eq_lem_15176⟩ := h_eq_hyp_8820 _ _ _ _ _ _ _ _ h_step_hyp_39190 hLog O h_step_hyp_50426
  refine ⟨u, i', ?_⟩
  have hu' : ∀ a, AlgOfSize ((abelian_heights_le_lem_190 (g + 1))^[N + 1] x₀) 𝒜.τ (u a) := fun a => by
    have := hu a
    rwa [← Function.iterate_succ_apply] at this
  have matrix_eq_zero_lem_168 : AlgOfSize ((abelian_heights_le_lem_190 (g + 1))^[N + 5] x₀) 𝒜.τ ((artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem).matrixDetDef_90 u) := by
    have := t1.artin_galois_prop_of_card_lem_76 h_step_hyp_39190 (artin_galois_prop_lem_1360 𝒜 deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12) hu'
    rw [← Function.iterate_add_apply] at this
    exact PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 (t1.combinatorics_graph_le_lem_1586 (by omega) le_rfl) this
  have hstart := t1.artin_galois_le_lem_3310 (N + 5) x₀
  have matrix_linear_eq_lem_7622 : AlgOfSize ((abelian_heights_le_lem_190 (g + 1))^[N + 5] x₀) 𝒜.τ (b i') :=
    PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028
      (by simpa using t1.combinatorics_graph_le_lem_1586 (i := 1) (j := N + 5) (by omega) (le_refl x₀)) (hbs i')
  have mvpoly_poly_tot_deg_le_lem_206 := polynomial_rings_prop_lem_1584 val_fld_1424 (d := c.den) (by omega) matrix_linear_eq_lem_7622 matrix_eq_zero_lem_168
  have hΦ : ∀ {m : ℕ} {f : V.K}, m ≤ N + 9 → AlgOfSize ((abelian_heights_le_lem_190 (g + 1))^[m] x₀) 𝒜.τ f →
      AlgOfSize (size (artinGaloisDef_40 g)) 𝒜.τ f := fun hm hf =>
    PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 ((t1.combinatorics_graph_le_lem_1586 hm le_rfl).trans hbound) hf
  rw [← matrix_linear_eq_lem_8170 𝒜 deriv_sum_eq_of_coeff_lem u] at matrix_eq_zero_lem_168 mvpoly_poly_tot_deg_le_lem_206 core_arithmetic_eq_lem_15176
  have core_arithmetic_eq_lem_23628 : AlgOfSize ((abelian_heights_le_lem_190 (g + 1))^[N + 6] x₀) 𝒜.τ (b i' * abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem u ^ c.den) :=
    PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 (t1.abelian_heights_le_lem_2 le_rfl) mvpoly_poly_tot_deg_le_lem_206
  exact ⟨fun a => hΦ (m := N + 1) (by omega) (hu' a), hΦ (m := N + 5) (by omega) matrix_eq_zero_lem_168,
    hΦ (m := N + 6) (by omega) core_arithmetic_eq_lem_23628, core_arithmetic_eq_lem_15176⟩

end Arithmetic2.CoreArithmeticNs1558
