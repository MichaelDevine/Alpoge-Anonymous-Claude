import Proofs.ArtinGalois.MatrixLinearNs1896NormMatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs1896SubadditiveTensorNorm

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem artin_galois_eq_zero_of_submodule_lem {K W : Type} [Field K] [AddCommGroup W] [Module K W] {A : Submodule K W}
    {w : W} (hw : w ∉ A) : ∃ la : W →ₗ[K] K, (∀ z ∈ A, la z = 0) ∧ la w = 1 := by
  have h0 : A.mkQ w ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact hw
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K (W ⧸ A), φ (A.mkQ w) ≠ 0 := by
    by_contra h
    exact h0 ((Module.forall_dual_apply_eq_zero_iff K _).mp fun φ =>
      not_not.mp fun coeff_ne_zero_of_val_lem => h ⟨φ, coeff_ne_zero_of_val_lem⟩)
  refine ⟨(φ (A.mkQ w))⁻¹ • (φ ∘ₗ A.mkQ), fun z hz => ?_, ?_⟩
  · simp [(Submodule.Quotient.mk_eq_zero A).mpr hz]
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, inv_mul_cancel₀ hφ]

theorem val_eq_lem_196 {K : Type} [Field K] {V : ValuationSubring K} {x y : V.ValueGroup} {c : K}
    (hc : c ≠ 0) (hx : ∃ u : K, V.valuation u = x) (hy : ∃ u : K, V.valuation u = y)
    (h : ∀ a : K, V.valuation a ≤ x ↔ V.valuation a * V.valuation c ≤ y) :
    y = V.valuation c * x := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨u', rfl⟩ := hy
  have core_arithmetic_eq_lem_15176 : V.valuation c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
  have e : V.valuation (u' / c) * V.valuation c = V.valuation u' := by
    rw [map_div₀, div_mul_cancel₀ _ core_arithmetic_eq_lem_15176]
  refine le_antisymm ?_ ?_
  · have := (h (u' / c)).mpr e.le
    calc V.valuation u' = V.valuation (u' / c) * V.valuation c := e.symm
      _ ≤ V.valuation u * V.valuation c := mul_le_mul' this le_rfl
      _ = V.valuation c * V.valuation u := mul_comm _ _
  · rw [mul_comm]
    exact (h u).mp le_rfl

theorem artin_galois_mem_of_submodule_lem_2 {K W : Type} [Field K] [AddCommGroup W] [Module K W] {G : Set W} {u : W}
    (hu : u ∈ Submodule.span K G) : u ∈ convex_measure_mem_lem_12 (⊤ : ValuationSubring K) 1 G := by
  induction hu using Submodule.span_induction with
  | mem g hg => exact artin_galois_mem_lem_82 hg
  | zero => exact zero_mem _
  | add _ _ _ _ h h' => exact add_mem h h'
  | smul a _ _ h =>
    have ha : (⊤ : ValuationSubring K).valuation a ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff _ a).mpr (ValuationSubring.mem_top a)
    exact witt_subspace_iff_lem_2 a (by rw [mul_one]; exact ha) h

theorem artin_galois_eq_lem_2330 : IsArtinGaloisEqPred1626 := by
  intro hSub L Ω K _ _ _ _ _ t x hL hx W _ _ _ G A w
  have := hx.closed
  refine ⟨fun hG hw => ?_, fun M w' M' h h' e => ?_⟩
  · obtain ⟨la, h_step_hyp_58436, h_step_hyp_28838⟩ := artin_galois_eq_zero_of_submodule_lem hw
    obtain ⟨G', S, hS, hG'⟩ := hSub L Ω K t x hL hx W G (A ⊔ K ∙ w)
    have h_step_hyp_3576 : w ∈ A ⊔ K ∙ w := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    have key : ∀ (V : ValuationSubring K) u, u ∈ convex_measure_mem_lem_12 V (matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V)⁻¹ (G' : Set W) ↔
        u ∈ A ⊔ K ∙ w ∧ u ∈ convex_measure_mem_lem_12 V 1 (G : Set W) := fun V u => by
      rw [hG', inv_mul_cancel₀ (artin_galois_ne_zero_lem_692 _ _)]
    have hT : ArtinGaloisMemNs (G'.image la) := by
      have h1 := (key ⊤ w).mpr ⟨h_step_hyp_3576, artin_galois_mem_of_submodule_lem_2 (hG ▸ Submodule.mem_top)⟩
      by_contra hn
      have hz : ∀ g ∈ G', la g = 0 := fun g hg => by
        by_contra h0
        exact hn ⟨la g, Finset.mem_image_of_mem _ hg, h0⟩
      have : la w = 0 :=
        (Submodule.span_le (p := LinearMap.ker la)).mpr (fun g hg => hz g hg) (submodule_mem_lem_4 h1)
      rw [h_step_hyp_28838] at this
      exact one_ne_zero this
    refine ⟨core_arithmetic_eq_lem_154 K (G'.image la) - core_arithmetic_eq_lem_154 K S, hw, fun V hV a => ?_⟩
    rw [artin_galois_eq_lem_2674]
    constructor
    · rintro ⟨z, hz, hm⟩
      have hu : a • w + z ∈ A ⊔ K ∙ w :=
        add_mem (Submodule.smul_mem _ a h_step_hyp_3576) (Submodule.mem_sup_left hz)
      have h1 := polynomial_rings_iff_lem_6 la ((key V _).mpr ⟨hu, hm⟩)
      have h2 := val_le_lem (γ' := matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (G'.image la)) V) (fun y hy => by
        obtain ⟨g, hg, rfl⟩ := hy
        simpa using val_le_lem_96 (K := K) hT V (Finset.mem_image_of_mem la hg)) h1
      rw [map_add, map_smul, h_step_hyp_28838, h_step_hyp_58436 z hz, smul_eq_mul, mul_one, add_zero] at h2
      rw [div_eq_mul_inv, mul_comm]
      exact h2
    · intro ha
      obtain ⟨matrixLinearDef_936, hg0, e0⟩ := val_exists_lem_178 (K := K) hT V
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg0
      change V.valuation (la g) = _ at e0
      have hX : matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (G'.image la)) V ≠ 0 := artin_galois_ne_zero_lem_692 _ _
      have hl : la g ≠ 0 := by
        intro h0
        rw [h0, map_zero] at e0
        exact hX e0.symm
      have core_arithmetic_eq_lem_15176 : V.valuation (a / la g) ≤ (matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V)⁻¹ := by
        rw [map_div₀, e0, div_eq_mul_inv]
        calc V.valuation a * (matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (G'.image la)) V)⁻¹
            ≤ matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (G'.image la)) V / matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V * (matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (G'.image la)) V)⁻¹ :=
              mul_le_mul' ha le_rfl
          _ = (matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V)⁻¹ := by
              rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hX, one_mul]
      obtain ⟨hu, hm⟩ := (key V _).mp (artin_galois_mem_of_val_lem_26 (Finset.mem_coe.mpr hg) core_arithmetic_eq_lem_15176)
      obtain ⟨y, hy, z, hz, e1⟩ := Submodule.mem_sup.mp hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hc : c = a := by
        have := congrArg la e1
        rw [map_add, map_smul, map_smul, h_step_hyp_58436 y hy, h_step_hyp_28838, smul_eq_mul, smul_eq_mul, mul_one,
          zero_add, div_mul_cancel₀ _ hl] at this
        exact this
      subst hc
      refine ⟨y, hy, ?_⟩
      rw [add_comm, e1]
      exact hm
  · have hw' : w' ∈ A ⊔ K ∙ w := e ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self w')
    obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.mp hw'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hc : c ≠ 0 := by
      rintro rfl
      exact h'.1 (by simpa using hz)
    refine ⟨c, hc, fun V hV => ?_⟩
    refine val_eq_lem_196 hc ?_ ?_ fun a => ?_
    · obtain ⟨u, -, hu⟩ := val_ne_zero_lem_98 M' V
      exact ⟨u, hu⟩
    · obtain ⟨u, -, hu⟩ := val_ne_zero_lem_98 M V
      exact ⟨u, hu⟩
    rw [← h'.2 V hV a, ← map_mul, ← h.2 V hV (a * c)]
    constructor
    · rintro ⟨z', hz', hm⟩
      refine ⟨a • z + z', add_mem (Submodule.smul_mem _ a hz) hz', ?_⟩
      convert hm using 1
      rw [smul_add, smul_smul]
      abel
    · rintro ⟨z', hz', hm⟩
      refine ⟨z' - a • z, sub_mem hz' (Submodule.smul_mem _ a hz), ?_⟩
      convert hm using 1
      rw [smul_add, smul_smul]
      abel

end Arithmetic2.Parshin.MatrixLinearNs1896
