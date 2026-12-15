import Proofs.ArtinGalois.UniformBoundsPolynomialRingsNs1928
import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.MatrixLinear.MatrixLinearNs2412MatrixLinear284
import Proofs.MatrixLinear.MatrixLinearNs534MatrixLinearEqPart4
import Proofs.ArtinGalois.MatrixLinearNs996PrimeEventually2

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ArtinGaloisNs2026
open IntermediateField GT ArtinGaloisNs3042 Submodule Set Filter
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs718 MatrixLinearNs240 CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824 IsPolynomialRingsExistsPred102)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 matrix_linear_eq_lem_7804 matrix_linear_eq_lem_8648)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs2844 (matrix_linear_mem_lem_1366 matrix_linear_mem_lem_840)
open DynamicalSetting (ArtinGaloisStruct462)

theorem polynomial_rings_eq_lem_3886 {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] (h : ArtinGaloisNs ArtinGaloisStruct462 K) : PolynomialRingsNs1660 ArtinGaloisStruct462 K :=
  { submoduleDef_248 ArtinGaloisStruct462 K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }

theorem matrix_linear_exists_lem {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}
    (h : ArtinGaloisNs1316 z D) : MatrixLinearNs718 z D := ⟨h.dual, h.tb.1, h.fin, h.sum_exists_lem_6⟩

theorem artin_galois_eq_lem_1022 (fix : UniformBounds.ArtinGaloisStruct484) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) : UniformBounds.IsFinrankSubmoduleAbsExistsPred6 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_hyp_61992 ht hD _ _ W hW m hm N ρ E V K D' h' polynomial_rings_eq_lem_1896 lt MvpolyPolyStruct214 ch tac_step_34 ld
  have := polynomial_rings_eq_lem_3886 h_step_hyp_61992
  have := polynomial_rings_eq_lem_3886 h'.fg
  obtain ⟨D₀, h₀⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 Ω h_step_hyp_61992 τ t ht).1.exists
  have := Module.Finite.iff_fg.2 polynomial_rings_eq_lem_1896
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  unfold ArtinGaloisNs1516 PolynomialRingsNs1928 at ld
  unfold ArtinGaloisNs1262 PolynomialRingsNs1928 at tac_step_34
  unfold PolynomialRingsNs1928
  filter_upwards [tac_step_34, ld, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 Ω).1, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).1, MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996.prime_eventually_lem_2, (matrix_linear_eq_lem_8648 W hW Ω R).2 τ t D₀ (matrix_linear_exists_lem h₀),
    (matrix_linear_eq_lem_8648 W hW R R).2 _ _ D' (matrix_linear_exists_lem h'), (eventually_gt_atTop (m * (N + ρ) + 1)).filter_mono (inf_le_left : CombinatoricsGraphNs812 ≤ atTop),
    (matrix_linear_eq_lem_7804 W hW Ω R).2.2.1 _ (finite_range g)] with p c1 c2 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 pp linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 matrix_linear_mem_of_mvpoly_poly_lem_134 submoduleDef_184 _ C j J hC hp matrix_eq_zero_lem_168
  replace c1 := c1 C j J hC hp matrix_eq_zero_lem_168
  replace c2 := c2 C j J hC hp matrix_eq_zero_lem_168
  obtain ⟨⟨_⟩, _, _⟩ := matrix_linear_le_lem_2040
  obtain ⟨⟨_⟩, -⟩ := polynomial_rings_le_lem_1078
  obtain ⟨E₀, f₀, -⟩ := linear_recurrence_eq_lem_486
  obtain ⟨Δ, f, hΔ⟩ := linear_recurrence_eq_lem_500
  have : IsScalarTower (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996.val_iff_lem_400 _ c
    rw [← matrix_linear_mem_lem_840, ← matrix_linear_mem_lem_840, ← matrix_linear_mem_lem_840, ← IsScalarTower.algebraMap_apply]
  have complexAnalyticDef_58 : matrixLinearDef_666 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y =
      Sum.elim (algebraMap (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p)) ∘ matrixLinearDef_666 (W Ω p) ∘ t) (matrixLinearDef_666 (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact matrix_linear_mem_lem_840 _
    · rfl
  rw [complexAnalyticDef_58] at f hC
  have coreArithmeticDef_2818 : IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V = span _ (range (matrixLinearDef_666 (W R p) ∘ g)) :=
    (congrArg (IsPolynomialRingsExistsPred102 (W Ω p) (W R p)) hg.symm).trans (submoduleDef_184.1.trans (congrArg (span _) (range_comp _ _).symm))
  have hj : N + ρ < j := Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
  have h1 : j ≤ (m - 1) * j := Nat.le_mul_of_pos_left j (by omega)
  have coreArithmeticDef_2492 : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → matrixLinearDef_666 _ a * matrixLinearDef_666 _ b ∈ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) U :=
    fun p q h => subset_span ⟨_, h, matrix_linear_mem_lem_1366 p q⟩
  refine fix p (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p)) τ κ _ _ E₀ Δ C pp f₀ f hC (IsPolynomialRingsExistsPred102 _ _ E) (IsPolynomialRingsExistsPred102 _ _ V) (fun i => IsPolynomialRingsExistsPred102 _ _ (K i)) ρ J
    ?_ ?_ (by omega) (span_mono (image_mono MvpolyPolyStruct214)) (fun i hi v core_arithmetic_eq_lem_15176 η hη => ?_) c1 c2
  · rw [coreArithmeticDef_2818]
    exact fg_span (finite_range _)
  · rw [coreArithmeticDef_2818]
    exact ((finrank_range_le_card (matrixLinearDef_666 (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt
  · obtain ⟨v, v1, v2, rfl⟩ := ((matrix_linear_eq_lem_7804 W hW Ω R).2.1 p _ _).1 core_arithmetic_eq_lem_15176
    obtain ⟨η, e1, e2, rfl⟩ := ((matrix_linear_eq_lem_7804 W hW Ω R).2.1 p _ _).1 hη
    obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
    refine ⟨coreArithmeticDef_2492 v2 e2 a1, fun a => ?_⟩
    beta_reduce
    rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
    exact ⟨coreArithmeticDef_2492 (hΔ _ v v2).1 e2 (a2 a).1, coreArithmeticDef_2492 v2 (hΔ _ η e2).1 (a2 a).2⟩

end UniformBounds.ArtinGaloisNs2026
