import Proofs.CoreArithmetic.MatrixLinearNs1114CoreArithmeticExists
noncomputable section
namespace Arithmetic2.EffectiveForm.MatrixLinearNs1114
open CoreArithmeticNs3662 Module
set_option linter.unusedSectionVars false

section
variable {K : Type} [Field K] [Algebra ℂ K] [MatrixLinearNs232 ℂ K]

theorem matrix_linear_ne_zero_lem_602 (L : LinearRecurrenceNs64) (X : Frame ℂ K) (P : Place ℂ K) {u : K} (hu : P.nat_deg_exists_lem u = 1) :
    X.D u ≠ 0 := by
  intro h0
  obtain ⟨D, hD⟩ := L.val_fld_2444 ℂ K u (matrix_linear_ne_lem_12 L P hu)
  have e := L.val_fld_2134 ℂ K D X.D u hD
  have h1 := X.hD
  rw [e, h0, zero_smul] at h1
  simp at h1

theorem matrix_linear_iff_lem_158 (L : LinearRecurrenceNs64) (X : Frame ℂ K) (P : Place ℂ K) {u t : K} (hu : P.nat_deg_exists_lem u = 1)
    (ht : P.nat_deg_exists_lem t = 1) (w : ℕ) (φ : K) : P.suppSumProdDef 0 (φ / X.D u ^ w) ↔ P.suppSumProdDef 0 (φ / X.D t ^ w) := by
  by_cases schemesCurvesDef_408 : φ = 0
  · simp [schemesCurvesDef_408, Place.suppSumProdDef]
  · have du := pow_ne_zero w (matrix_linear_ne_zero_lem_602 L X P hu)
    have dt := pow_ne_zero w (matrix_linear_ne_zero_lem_602 L X P ht)
    have e : P.nat_deg_exists_lem (X.D u) = P.nat_deg_exists_lem (X.D t) := by
      have := L.val_fld_2682 ℂ K X P u hu
      have := L.val_fld_2682 ℂ K X P t ht
      omega
    rw [artin_galois_iff_lem_16 P (div_ne_zero schemesCurvesDef_408 du), artin_galois_iff_lem_16 P (div_ne_zero schemesCurvesDef_408 dt), sum_prod_ne_zero_lem_10 L P schemesCurvesDef_408 du,
      sum_prod_ne_zero_lem_10 L P schemesCurvesDef_408 dt, artin_galois_eq_lem_18 L P (matrix_linear_ne_zero_lem_602 L X P hu), artin_galois_eq_lem_18 L P (matrix_linear_ne_zero_lem_602 L X P ht), e]

theorem submodule_eq_lem_74 (L : LinearRecurrenceNs64) (fd : IsMatrixLinearEqPred118) : ∃ X : Frame ℂ K, mvpolyPolyDef_1002 ℂ X.x ≤ 2 * genus ℂ K + 1 := by
  have := L.val_fld_5518 ℂ K
  obtain ⟨P⟩ : Nonempty (Place ℂ K) := inferInstance
  obtain ⟨t, htd, ht⟩ := (fd ℂ K).param P
  obtain ⟨D, hD⟩ := L.val_fld_2444 ℂ K t (matrix_linear_ne_lem_12 L P ht)
  exact ⟨⟨t, D, hD⟩, htd⟩

theorem lin_indep_submodule_eq_lem_8 (L : LinearRecurrenceNs64) (fd : IsMatrixLinearEqPred118) (X : Frame ℂ K) {g : ℕ} (hg : genus ℂ K = g) :
    ∃ φ : Fin g → K, LinearIndependent ℂ φ ∧
      Submodule.span ℂ (Set.range φ) = X.R ((1 : ℕ) : ℤ) 0 := by
  rw [Nat.cast_one]
  have : FiniteDimensional ℂ (X.R 1 0) := L.val_fld_3990 ℂ K _
  have hr : finrank ℂ (X.R 1 0) = g := ((fd ℂ K).rank X).trans hg
  refine ⟨fun i => (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr i : K),
    (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr).linearIndependent.map' (X.R 1 0).subtype
      (Submodule.ker_subtype _), ?_⟩
  have e : Set.range (fun i => (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr i : K)) =
      (X.R 1 0).subtype '' Set.range (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr) := by
    rw [← Set.range_comp]
    rfl
  rw [e, Submodule.span_image, (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem lin_indep_submodule_eq_lem_4 (L : LinearRecurrenceNs64) (fd : IsMatrixLinearEqPred118) (g : ℕ) : genus ℂ K = g ↔ ∃ X : Frame ℂ K,
    ∃ φ : Fin g → K, LinearIndependent ℂ φ ∧ Submodule.span ℂ (Set.range φ) = X.R ((1 : ℕ) : ℤ) 0 := by
  constructor
  · intro hg
    obtain ⟨X, -⟩ := submodule_eq_lem_74 L fd (K := K)
    exact ⟨X, lin_indep_submodule_eq_lem_8 L fd X hg⟩
  · rintro ⟨X, φ, hi, hs⟩
    rw [Nat.cast_one] at hs
    rw [← (fd ℂ K).rank X, ← hs, finrank_span_eq_card hi, Fintype.card_fin]

end

theorem submodule_iff_lem_138 {K : Type} [Field K] [Algebra ℂ K] {J : Type} (v : J → K) (M : Submodule ℂ K) :
    Submodule.span ℂ (Set.range v) = M ↔
      (∀ j, v j ∈ M) ∧ ∀ f, f ∈ M → f ∈ Submodule.span ℂ (Set.range v) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun f hf => ?_⟩
    · rw [← h]
      exact Submodule.subset_span ⟨j, rfl⟩
    · rw [h]
      exact hf
  · rintro ⟨h1, h2⟩
    exact le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 h1)) fun f hf => h2 f hf

variable {Γ : ComplexAnalyticNs64} {C : ∀ π, Γ.X π → ArtinGaloisNs1732} {φ : ∀ π x, (C π x).K}

theorem matrix_linear_mem_lem_142 (L : LinearRecurrenceNs64) (dl : ArtinGaloisStruct68) (fd : IsMatrixLinearEqPred118) (kl : MatrixLinearStruct66) (pb : MatrixLinearStruct74)
    {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} (hc : ConvexMeasureNs1422 Γ C)
    (hX : ArtinGaloisNs1644 Γ C fun π x => (X π x).x) (absDef_436 : ArtinGaloisNs2378 w) (hφ : ArtinGaloisNs1644 Γ C φ) :
    PolynomialRingsNs30 Γ fun π x => φ π x ∈ (X π x).R (w π) 0 := by
  obtain ⟨g, tg, hg⟩ := kl.val_fld_1770 hc
  refine PolynomialRingsNs30.congr ?_ fun π x => (fd ℂ _).mem (X π x) (w π) (φ π x)
  refine core_arithmetic_eq_lem_920 dl pb hc fun Γ' ρ P hP => ?_
  have hc' := hc.pull ρ
  refine kl.prop_fld_454 (fun π => 2 * g (ρ.par π) + 1) hc' ((core_arithmetic_exists_lem_1376 tg).comp ρ.core_arithmetic_prop_of_prime_lem_8) ?_ fun Γ'' ρ' u hu =>
    dl.and (core_arithmetic_eq_lem_20950 L dl fd kl pb (hc'.pull ρ') (hP.pull ρ') hu)
      (core_arithmetic_eq_lem_13548 L dl kl pb (hc'.pull ρ') (hP.pull ρ') (kl.div (hc'.pull ρ') ((hφ.pull ρ).pull ρ')
        (kl.pow (hc'.pull ρ') (kl.deriv_sum_eq_of_coeff_lem (hc'.pull ρ') ((hX.pull ρ).pull ρ') hu)
          ((absDef_436.comp ρ.core_arithmetic_prop_of_prime_lem_8).comp ρ'.core_arithmetic_prop_of_prime_lem_8))))
  rintro π x u ⟨hu, h⟩
  obtain ⟨t, htd, ht⟩ := (fd ℂ _).param (P π x)
  have hg' : genus ℂ (ρ.sumDef_12 C π x).K ≤ g (ρ.par π) := hg (ρ.par π) (ρ.pt x)
  exact ⟨t, htd.trans (by omega), ht, (matrix_linear_iff_lem_158 L _ _ hu ht _ _).1 h⟩

theorem submodule_eq_lem_118 (L : LinearRecurrenceNs64) (dl : ArtinGaloisStruct68) (fd : IsMatrixLinearEqPred118) (kl : MatrixLinearStruct66) (pb : MatrixLinearStruct74)
    {J : Γ.P → Type} {φ' : ∀ π x, J π → (C π x).K} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ}
    (hc : ConvexMeasureNs1422 Γ C) (hX : ArtinGaloisNs1644 Γ C fun π x => (X π x).x) (absDef_436 : ArtinGaloisNs2378 w) (matrix_eq_zero_lem_168 : FewOptimal J)
    (hφ : ArtinGaloisNs2468 Γ C J φ') :
    PolynomialRingsNs30 Γ fun π x => Submodule.span ℂ (Set.range (φ' π x)) = (X π x).R (w π) 0 := by
  obtain ⟨ex, core_arithmetic_exists_lem_410, hex⟩ := hX.1
  obtain ⟨g, tg, hg⟩ := kl.val_fld_1770 hc
  refine PolynomialRingsNs30.congr ?_ fun π x => submodule_iff_lem_138 (φ' π x) ((X π x).R (w π) 0)
  refine dl.and (dl.prop_fld_812 matrix_eq_zero_lem_168 fun Γ' ρ j =>
    matrix_linear_mem_lem_142 L dl fd kl pb (hc.pull ρ) (hX.pull ρ) (absDef_436.comp ρ.core_arithmetic_prop_of_prime_lem_8) (hφ.core_arithmetic_exists_lem_24 ρ j)) ?_
  refine kl.prop_fld_2034 (fun π => w π * (2 * g π + 2 * ex π)) hc
    (absDef_436.mul (((ArtinGaloisNs2378.const 2).mul tg).add ((ArtinGaloisNs2378.const 2).mul core_arithmetic_exists_lem_410))) ?_ fun Γ' ρ f hf =>
      dl.imp (matrix_linear_mem_lem_142 L dl fd kl pb (hc.pull ρ) (hX.pull ρ) (absDef_436.comp ρ.core_arithmetic_prop_of_prime_lem_8) hf)
        (kl.span (hc.pull ρ) (matrix_eq_zero_lem_168.comp ρ.core_arithmetic_prop_of_prime_lem_8) (hφ.pull ρ) hf)
  intro π x h f hf
  exact h f (((fd ℂ _).form (X π x) (w π) f hf).trans
    (Nat.mul_le_mul_left _ (by have := hg π x; have : mvpolyPolyDef_1002 ℂ (X π x).x ≤ ex π := hex π x; omega))) hf

theorem matrix_linear_eq_lem_6752 (L : LinearRecurrenceNs64) (dl : ArtinGaloisStruct68) (fd : IsMatrixLinearEqPred118) (kl : MatrixLinearStruct66) (pb : MatrixLinearStruct74)
    {g : Γ.P → ℕ} (hc : ConvexMeasureNs1422 Γ C) (h_step_hyp_48542 : ArtinGaloisNs2378 g) : PolynomialRingsNs30 Γ fun π x => genus ℂ (C π x).K = g π := by
  obtain ⟨gb, h_step_hyp_5046, hgb⟩ := kl.val_fld_1770 hc
  refine PolynomialRingsNs30.congr ?_ fun π x => lin_indep_submodule_eq_lem_4 L fd (g π)
  refine kl.prop_fld_1716 (fun π => 2 * gb π + 1) hc (core_arithmetic_exists_lem_1376 h_step_hyp_5046) ?_ fun Γ' ρ X hX => ?_
  · rintro π x X ⟨φ, hi, hs⟩
    have hgen := (lin_indep_submodule_eq_lem_4 L fd (g π)).2 ⟨X, φ, hi, hs⟩
    obtain ⟨X', hX'⟩ := submodule_eq_lem_74 L fd (K := (C π x).K)
    exact ⟨X', hX'.trans (by have := hgb π x; omega), lin_indep_submodule_eq_lem_8 L fd X' hgen⟩
  · obtain ⟨ex, core_arithmetic_exists_lem_410, hex⟩ := hX.1
    have hc' := hc.pull ρ
    refine kl.ex (W := fun π => Fin (g (ρ.par π))) (fun π => 2 * gb (ρ.par π) + 2 * ex π) hc'
      ((((ArtinGaloisNs2378.const 2).mul h_step_hyp_5046).comp ρ.core_arithmetic_prop_of_prime_lem_8).add ((ArtinGaloisNs2378.const 2).mul core_arithmetic_exists_lem_410)) ?_ fun Γ'' ρ' φ hφ =>
        dl.and (kl.indep (hc'.pull ρ') (FewOptimal.fin ((h_step_hyp_48542.comp ρ.core_arithmetic_prop_of_prime_lem_8).comp ρ'.core_arithmetic_prop_of_prime_lem_8)) hφ)
          (submodule_eq_lem_118 L dl fd kl pb (w := fun _ => 1) (hc'.pull ρ') (hX.pull ρ') (.const 1)
            (FewOptimal.fin ((h_step_hyp_48542.comp ρ.core_arithmetic_prop_of_prime_lem_8).comp ρ'.core_arithmetic_prop_of_prime_lem_8)) hφ)
    rintro π x φ ⟨hi, hs⟩
    refine ⟨φ, fun j => ?_, hi, hs⟩
    have hj : φ j ∈ (X π x).R ((1 : ℕ) : ℤ) 0 := by
      rw [← hs]
      exact Submodule.subset_span ⟨j, rfl⟩
    have := (fd ℂ _).form (X π x) 1 (φ j) hj
    have : genus ℂ (ρ.sumDef_12 C π x).K ≤ gb (ρ.par π) := hgb (ρ.par π) (ρ.pt x)
    have : mvpolyPolyDef_1002 ℂ (X π x).x ≤ ex π := hex π x
    omega

end Arithmetic2.EffectiveForm.MatrixLinearNs1114
