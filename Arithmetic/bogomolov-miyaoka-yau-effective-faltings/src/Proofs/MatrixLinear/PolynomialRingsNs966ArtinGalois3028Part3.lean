import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.PolynomialRings.PolynomialRingsNs966ConvexMeasureNs2086

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace MatrixLinearNs2154

theorem artin_galois_prop_lem_3028 {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨P, hP, hb, h0⟩ := hx
  exact ⟨P, hP, (combinatorics_graph_eq_lem_6106 _ Empty g g' P P).1 h hb, h0⟩

theorem tot_deg_val_le_of_mvpoly_poly_lem {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (τ : Fin n → K)
    (l : Fin n) (hτ : ∀ k, k ≠ l → τ k ∈ O) (hl : 1 ≤ O.valuation (τ l))
    (P : MvPolynomial (Fin n) ℤ) :
    O.valuation (aeval τ P) ≤ O.valuation (τ l) ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff]
    simp
  have h2 : ∏ i ∈ d.support, O.valuation (τ i ^ d i) ≤
      O.valuation (τ l) ^ P.totalDegree := by
    calc ∏ i ∈ d.support, O.valuation (τ i ^ d i)
        ≤ ∏ i ∈ d.support, O.valuation (τ l) ^ d i := by
          apply Finset.prod_le_prod
          intro i _
          rw [map_pow]
          apply pow_le_pow_left'
          by_cases hi : i = l
          · rw [hi]
          · exact ((O.valuation_le_one_iff _).2 (hτ i hi)).trans hl
      _ = O.valuation (τ l) ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ hl (le_totalDegree hd)
  calc _ ≤ 1 * O.valuation (τ l) ^ P.totalDegree := mul_le_mul' h1 h2
    _ = _ := one_mul _

end MatrixLinearNs2154

theorem MatrixLinearNs2154 : IsPolynomialRingsEqPred864 := by
  intro hPL G G' h_step_hyp_58680 h_eq_hyp_746 h_eq_hyp_1110 h_sum_hyp_356 g d m X hy hm
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_mem_hyp_1500⟩ := h_eq_hyp_1110 g d X hy
  have hG : CoreArithmeticNs3170 G := h_step_hyp_58680.1
  have hg₁ : g ≤ g * G g := Nat.le_mul_of_pos_right g (by have := hG.core_arithmetic_le_lem_36 g; omega)
  have hy₁ : X.ConvexMeasureNs1988 (g * G g) X.y :=
    ⟨hy.1.trans hg₁, fun i => MatrixLinearNs2154.artin_galois_prop_lem_3028 hg₁ (hy.2 i)⟩
  obtain ⟨N, e, he, h_mem_hyp_2074⟩ := h_sum_hyp_356 (g * G g) d X hy₁
  have h_le_hyp_8702 : ∀ i, X.τ i ≠ 0 := fun i => X.basis.1.ne_zero i
  have hc : aeval X.τ H ≠ 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap ℚ]
    intro h0
    apply h_ne_zero_hyp_280
    have := (injective_iff_map_eq_zero _).1 X.basis.1 _ h0
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using this)
  have key : ∀ f, X.IsForm m f → ∀ l O, IsSubmoduleEqPred28 X.τ l O →
      aeval X.τ H ^ m * f / X.τ l ^ (g * G g) ∈ O := by
    intro f hf l O hO
    obtain ⟨log_height_le_lem_26, diff_on_diff_exists_lem_8⟩ := (hPL d X O).2 l hO
    obtain ⟨u, -, hu⟩ := hf O log_height_le_lem_26
    have hf1 : O.valuation f ≤ 1 :=
      hu.trans (pow_le_one' ((O.valuation_le_one_iff _).2 (diff_on_diff_exists_lem_8 u)) m)
    obtain ⟨⟨-, hz⟩, h_log_height_finrank_le_hyp, -⟩ := hO 0
    have h_step_hyp_30222 : ∀ k, k ≠ l → X.τ k ∈ O := fun k hk => by
      simpa [Function.update_of_ne hk] using hz k
    have h_val_hyp_38 : O.valuation (X.τ l)⁻¹ < 1 := by simpa using h_log_height_finrank_le_hyp
    have hl : 1 ≤ O.valuation (X.τ l) := le_of_lt ((Valuation.one_lt_val_iff _ (h_le_hyp_8702 l)).2 h_val_hyp_38)
    have hH := MatrixLinearNs2154.tot_deg_val_le_of_mvpoly_poly_lem O X.τ l h_step_hyp_30222 hl H
    have IsPolyCoeffNatDegLePred6 : H.totalDegree * m ≤ g * G g := by
      rw [Nat.mul_comm g]; exact Nat.mul_le_mul h_step_hyp_60686.1 hm
    have hle : O.valuation (aeval X.τ H) ^ m * O.valuation f ≤
        O.valuation (X.τ l) ^ (g * G g) :=
      calc _ ≤ (O.valuation (X.τ l) ^ H.totalDegree) ^ m * 1 :=
            mul_le_mul' (pow_le_pow_left' hH m) hf1
        _ = O.valuation (X.τ l) ^ (H.totalDegree * m) := by rw [mul_one, pow_mul]
        _ ≤ _ := pow_le_pow_right₀ hl IsPolyCoeffNatDegLePred6
    rw [← O.valuation_le_one_iff, map_div₀, map_mul, map_pow, map_pow]
    have hpos : 0 < O.valuation (X.τ l) ^ (g * G g) :=
      lt_of_lt_of_le zero_lt_one (one_le_pow₀ hl)
    exact (div_le_one₀ hpos).2 hle
  set c := aeval X.τ H ^ m with h_step_hyp_53444
  have hc' : c ≠ 0 := pow_ne_zero _ hc
  let E : ArtinGaloisNs758 := ArtinGaloisNs758.mk (K := X.K) (τ := Fin X.n) X.τ X.basis.1
  have h_mem_hyp_2498 : PolynomialRingsNs10.CoreArithmeticNs1630 G := h_eq_hyp_746.1
  have h_step_hyp_56674 : PolynomialRingsNs10.WittSubspaceNs60 G := h_eq_hyp_746.2.1
  have h_mem_hyp_4058 : ∀ k, AlgOfSize (G (g * G g)) X.τ (X.τ k) := fun k =>
    (h_mem_hyp_2498 E (g * G g) (X.y 0) (X.y 0) (hy₁.2 0) (hy₁.2 0)).2.2.2.2.1 k
  have mvpoly_poly_eq_lem_1986 : G g ≤ G^[1] g := le_rfl
  have matrix_linear_eq_lem_4104 : g ≤ G^[1] g := hG.core_arithmetic_le_lem_262 1 g
  have polynomial_rings_eq_lem_4406 : g * G g ≤ G^[2] g := hG.tensor_liouville_le_lem_8 matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986
  have polynomial_rings_eq_lem_3516 : G (g * G g) ≤ G^[3] g := hG.abelian_heights_le_lem_2 polynomial_rings_eq_lem_4406
  have polynomial_rings_exists_lem_690 : G (G (g * G g)) ≤ G^[4] g := hG.abelian_heights_le_lem_2 polynomial_rings_eq_lem_3516
  have val_fld_3706 : Bounded2 (G (g * G g)) (H ^ m) := by
    have := (combinatorics_graph_eq_lem_6106 _ Empty (G g) 0 H H).2.2.2.2.2.2.2.1 h_step_hyp_60686 m
    refine (combinatorics_graph_eq_lem_6106 _ Empty _ _ (H ^ m) (H ^ m)).1 ?_ this
    calc m * G g ≤ g * G g := Nat.mul_le_mul_right _ hm
      _ ≤ G (g * G g) := (hG.core_arithmetic_le_lem_36 _).le
  refine ⟨N, fun i => e i * c⁻¹,
    ⟨he.1.trans ((hG.core_arithmetic_le_lem_262 0 _).trans ?_), fun i => ?_⟩, ?_⟩
  · exact h_step_hyp_58680.le (i := 3) polynomial_rings_eq_lem_3516 (by norm_num)
  · let w : Option (Fin X.n) → X.K := fun o => o.elim (e i) X.τ
    have hw : ∀ o, AlgOfSize (G (g * G g)) E.y (w o) := by
      intro o; cases o with
      | none => exact he.2 i
      | some k => exact h_mem_hyp_4058 k
    have hq : QuotOfSize (G (g * G g)) w (e i * c⁻¹) := by
      refine ⟨MvPolynomial.X none, rename some (H ^ m), ?_, 
        (combinatorics_graph_eq_lem_6106 (Fin X.n) (Option (Fin X.n)) (G (g * G g)) 0 (H ^ m)
          (H ^ m)).2.2.2.2.2.2.2.2.2.1
          val_fld_3706 some,
        ?_, ?_⟩
      · have h1 := (combinatorics_graph_eq_lem_6106 (Option (Fin X.n)) Empty 0 0 0 0).2.2.1 none
        exact (combinatorics_graph_eq_lem_6106 _ Empty 1 _ (MvPolynomial.X none) (MvPolynomial.X none)).1
          (by have := hG.core_arithmetic_le_lem_36 (g * G g); omega) h1
      · rw [aeval_rename]; simpa [w, Function.comp_def, h_step_hyp_53444] using hc'
      · rw [aeval_rename, MvPolynomial.aeval_X]
        have : aeval (w ∘ some) (H ^ m) = c := by simp [w, Function.comp_def, h_step_hyp_53444]
        rw [this]; simp [w]; field_simp
    have := (h_step_hyp_56674 E (G (g * G g)) (Option (Fin X.n))).1 w (e i * c⁻¹) hw hq
    exact MatrixLinearNs2154.artin_galois_prop_lem_3028 (h_step_hyp_58680.le (i := 4) polynomial_rings_exists_lem_690 (by norm_num)) this
  · intro f hf
    have hx := h_mem_hyp_2074 (c * f) (h_mem_hyp_1500 m f hf) (key f hf)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨a, ?_⟩
    have : f = (c * f) * c⁻¹ := by field_simp
    rw [this, ← ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]

end Arithmetic2.MilnorWood.PolynomialRingsNs966
