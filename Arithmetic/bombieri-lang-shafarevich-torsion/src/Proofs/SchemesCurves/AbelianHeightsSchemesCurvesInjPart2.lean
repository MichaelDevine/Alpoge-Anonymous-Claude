module
public import Proofs.SchemesCurves.AbelianHeightsMatrixExistsPred242
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

private theorem schemes_curves_prop_of_inj_lem_18 (witt_subspace_prop_of_mvpoly_poly_lem_138 : InjStruct44) {A B : Type} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Algebra A B] {ι : Type} (w : ι → B)
    (u : ι → A) (k : ℕ) (hinj : Function.Injective (algebraMap A B)) (hk : IsUnit (k : A))
    (hu : ∀ i, algebraMap A B (u i) = w i ^ k)
    (h_eq_hyp_4880 : ∀ i j, ∃ (a : A) (n : ℕ), algebraMap A B (u i ^ n) * w j = algebraMap A B a * w i)
    (hgen : Algebra.adjoin A (Set.range w) = ⊤) (i : ι) (hi : u i ≠ 0)
    (h_step_hyp_31900 h_step_hyp_54022 : Type) [CommRing h_step_hyp_31900] [CommRing h_step_hyp_54022] [Algebra A h_step_hyp_31900] [Algebra B h_step_hyp_54022]
    [IsLocalization.Away (u i) h_step_hyp_31900] [IsLocalization.Away (algebraMap A B (u i)) h_step_hyp_54022]
    [Algebra h_step_hyp_31900 h_step_hyp_54022]
    (hcomp : ∀ a, algebraMap h_step_hyp_31900 h_step_hyp_54022 (algebraMap A h_step_hyp_31900 a) = algebraMap B h_step_hyp_54022 (algebraMap A B a)) :
    Algebra.Etale h_step_hyp_31900 h_step_hyp_54022 := by
  have hi' : algebraMap A B (u i) ≠ 0 := fun h ↦ hi (hinj (by rw [h, map_zero]))
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hi
  have hle' := powers_le_nonZeroDivisors_of_noZeroDivisors hi'
  have : IsDomain h_step_hyp_31900 :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (u i)) h_step_hyp_31900 hle
  have : IsDomain h_step_hyp_54022 :=
    IsLocalization.isDomain_of_le_nonZeroDivisors
      (M := Submonoid.powers (algebraMap A B (u i))) h_step_hyp_54022 hle'
  have : IsIntegrallyClosed h_step_hyp_31900 := isIntegrallyClosed_of_isLocalization h_step_hyp_31900 _ hle
  have hinv : ∀ m : ℕ, ∃ c : h_step_hyp_31900,
      algebraMap h_step_hyp_31900 h_step_hyp_54022 c * algebraMap B h_step_hyp_54022 (algebraMap A B (u i)) ^ m = 1 := by
    intro m
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := IsLocalization.Away.algebraMap_pow_isUnit (S := h_step_hyp_31900) (u i) m
    refine ⟨↑v⁻¹, ?_⟩
    rw [← hcomp, ← map_pow, ← core_arithmetic_eq_lem_15176, ← map_mul, Units.inv_mul, map_one]
  refine witt_subspace_prop_of_mvpoly_poly_lem_138 h_step_hyp_31900 h_step_hyp_54022 (algebraMap B h_step_hyp_54022 (w i)) (algebraMap A h_step_hyp_31900 (u i)) k ?_ ?_
    (IsLocalization.Away.algebraMap_isUnit (u i)) (by rw [hcomp, hu, map_pow]) ?_
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (u i) x
    have h1 : algebraMap B h_step_hyp_54022 (algebraMap A B a) = 0 := by
      rw [← hcomp, ← ha, map_mul, hx, zero_mul]
    have h2 : a = 0 := (map_eq_zero_iff _ hinj).mp
      ((map_eq_zero_iff _ (IsLocalization.injective (M := Submonoid.powers _) h_step_hyp_54022 hle')).mp h1)
    rw [h2, map_zero] at ha
    exact (mul_eq_zero.mp ha).resolve_right
      (pow_ne_zero _ (IsLocalization.Away.algebraMap_isUnit (S := h_step_hyp_31900) (u i)).ne_zero)
  · simpa using hk.map (algebraMap A h_step_hyp_31900)
  · have hB : ∀ b : B, algebraMap B h_step_hyp_54022 b ∈ Algebra.adjoin h_step_hyp_31900 {algebraMap B h_step_hyp_54022 (w i)} := by
      intro b
      have hb : b ∈ Algebra.adjoin A (Set.range w) := hgen ▸ Algebra.mem_top
      induction hb using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        obtain ⟨a, n, han⟩ := h_eq_hyp_4880 i j
        obtain ⟨c, hc⟩ := hinv n
        have han' := congrArg (algebraMap B h_step_hyp_54022) han
        simp only [map_mul, map_pow] at han'
        have : algebraMap B h_step_hyp_54022 (w j) =
            algebraMap h_step_hyp_31900 h_step_hyp_54022 (c * algebraMap A h_step_hyp_31900 a) * algebraMap B h_step_hyp_54022 (w i) := by
          rw [map_mul, hcomp]
          linear_combination algebraMap h_step_hyp_31900 h_step_hyp_54022 c * han' - algebraMap B h_step_hyp_54022 (w j) * hc
        rw [this]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (Algebra.subset_adjoin (Set.mem_singleton _))
      | algebraMap a =>
        rw [← hcomp]
        exact Subalgebra.algebraMap_mem _ _
      | add x y _ _ hx hy =>
        rw [map_add]
        exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact Subalgebra.mul_mem _ hx hy
    rw [eq_top_iff]
    rintro x -
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (algebraMap A B (u i)) x
    obtain ⟨c, hc⟩ := hinv n
    have : x = algebraMap h_step_hyp_31900 h_step_hyp_54022 c * algebraMap B h_step_hyp_54022 b := by
      linear_combination algebraMap h_step_hyp_31900 h_step_hyp_54022 c * hb - x * hc
    rw [this]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hB b)

theorem ideal_eq_lem_446 : IsSchemesCurvesEqPred124 := by
  intro witt_subspace_prop_of_mvpoly_poly_lem_138 A B _ _ _ _ _ _ ι _ w u k hinj hk hu h_mem_hyp_2074 h_eq_hyp_4880 hgen
  rw [← RingHom.etale_algebraMap]
  have hs : Ideal.span (Set.range u \ {0}) = ⊤ := by
    rw [eq_top_iff, ← h_mem_hyp_2074, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : u j = 0
    · rw [hj]
      exact Submodule.zero_mem _
    · exact Ideal.subset_span ⟨⟨j, rfl⟩, hj⟩
  refine RingHom.Etale.ofLocalizationSpan.ofIsLocalization' RingHom.Etale.respectsIso _ _ hs ?_
  rintro ⟨r, ⟨j, rfl⟩, hj⟩
  refine ⟨Localization.Away (u j), Localization.Away (algebraMap A B (u j)), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  show RingHom.Etale (IsLocalization.Away.map _ _ (algebraMap A B) (u j))
  let := (IsLocalization.Away.map (Localization.Away (u j))
    (Localization.Away (algebraMap A B (u j))) (algebraMap A B) (u j)).toAlgebra
  exact schemes_curves_prop_of_inj_lem_18 witt_subspace_prop_of_mvpoly_poly_lem_138 w u k hinj hk hu h_eq_hyp_4880 hgen j hj _ _
    (fun a ↦ by simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map, IsLocalization.map_eq])

end Arithmetic2.AbelianHeights
