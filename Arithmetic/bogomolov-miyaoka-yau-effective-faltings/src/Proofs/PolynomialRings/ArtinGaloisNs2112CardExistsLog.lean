import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace PolynomialRingsNs2162

open MvPolynomial

theorem card_exists_of_log_height_lem {F K : Type} [Field F] [Field K] [Algebra F K] {σ : Type}
    (s : σ → K) {ι : Type} (t : Finset ι) (g : ι → IntermediateField.adjoin F (Set.range s)) :
    ∃ d : K, d ≠ 0 ∧ d ∈ Algebra.adjoin F (Set.range s) ∧
      ∀ i ∈ t, d * (g i : K) ∈ Algebra.adjoin F (Set.range s) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, Subalgebra.one_mem _, by simp⟩
  | insert j t hj ih =>
    obtain ⟨d, core_arithmetic_exists_lem_828, hdR, hd⟩ := ih
    obtain ⟨r, hr, q, hq, hrq⟩ := IntermediateField.mem_adjoin_iff_div.mp (g j).2
    by_cases polynomial_rings_eq_lem_1442 : q = 0
    · refine ⟨d, core_arithmetic_exists_lem_828, hdR, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [hrq, polynomial_rings_eq_lem_1442, div_zero, mul_zero]; exact Subalgebra.zero_mem _
      · exact hd i hi
    · refine ⟨d * q, mul_ne_zero core_arithmetic_exists_lem_828 polynomial_rings_eq_lem_1442, Subalgebra.mul_mem _ hdR hq, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · have : d * q * (g i : K) = d * r := by rw [hrq]; field_simp
        rw [this]; exact Subalgebra.mul_mem _ hdR hr
      · have : d * q * (g i : K) = q * (d * (g i : K)) := by ring
        rw [this]; exact Subalgebra.mul_mem _ hq (hd i hi)

theorem lin_indep_prop_lem_4 {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E]
    [Algebra E K] [Algebra F K] [IsScalarTower F E K] {σ : Type} {s : σ → K}
    (hs : AlgebraicIndependent E s) {ι : Type} {e : ι → E} (he : LinearIndependent F e) :
    LinearIndependent (IntermediateField.adjoin F (Set.range s))
      (fun i => algebraMap E K (e i)) := by
  classical
  rw [linearIndependent_iff'] at he ⊢
  intro t g hg
  obtain ⟨d, core_arithmetic_exists_lem_828, -, hd⟩ := card_exists_of_log_height_lem s t g
  have hp : ∀ i, ∃ p : MvPolynomial σ F, i ∈ t → aeval s p = d * (g i : K) := by
    intro i
    by_cases hi : i ∈ t
    · have := hd i hi
      rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at this
      obtain ⟨p, hp⟩ := this
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose p hp using hp
  set P : MvPolynomial σ E := ∑ i ∈ t, C (e i) * map (algebraMap F E) (p i) with h_step_hyp_50862
  have hP : aeval s P = 0 := by
    have hg' : ∑ i ∈ t, (g i : K) * algebraMap E K (e i) = 0 := by
      rw [← hg]; rfl
    simp only [h_step_hyp_50862, map_sum, map_mul, aeval_C, aeval_map_algebraMap]
    calc ∑ i ∈ t, algebraMap E K (e i) * aeval s (p i)
        = ∑ i ∈ t, d * ((g i : K) * algebraMap E K (e i)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hp i hi]; ring
      _ = 0 := by rw [← Finset.mul_sum, hg', mul_zero]
  have hP0 : P = 0 := hs.eq_zero_of_aeval_eq_zero P hP
  have hcoeff : ∀ m, ∀ i ∈ t, (p i).coeff m = 0 := by
    intro m
    apply he t (fun i => (p i).coeff m)
    have := congrArg (fun q : MvPolynomial σ E => q.coeff m) hP0
    simp only [h_step_hyp_50862, coeff_sum, coeff_C_mul, coeff_map] at this
    calc ∑ i ∈ t, (p i).coeff m • e i = ∑ i ∈ t, e i * algebraMap F E ((p i).coeff m) :=
          Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]
      _ = 0 := by rw [this]; simp
  intro i hi
  have hpi : p i = 0 := by
    ext m
    rw [hcoeff m i hi]; simp
  have h0 : d * (g i : K) = 0 := by rw [← hp i hi, hpi, map_zero]
  have : (g i : K) = 0 := (mul_eq_zero.mp h0).resolve_left core_arithmetic_exists_lem_828
  exact Subtype.ext this

theorem matrix_linear_eq_lem_48 {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E]
    [Algebra E K] [Algebra F K] [IsScalarTower F E K] [Algebra.IsAlgebraic F E]
    [Algebra.EssFiniteType F K] : FiniteDimensional F E := by
  obtain ⟨S, hS⟩ := exists_isTranscendenceBasis E K
  have h_step_hyp_20500 : AlgebraicIndependent F (Subtype.val : S → K) :=
    hS.1.restrictScalars (algebraMap F E).injective
  have : Finite S := finite_of_algebraicIndependent h_step_hyp_20500
  have matrix_linear_mem_lem_1702 : IsTranscendenceBasis F (Subtype.val : S → K) := by
    apply h_step_hyp_20500.isTranscendenceBasis_of_trdeg_le_of_finite
    rw [← trdeg_add_eq F E, trdeg_eq_zero, zero_add, hS.cardinalMk_eq_trdeg]
  set M := IntermediateField.adjoin F (Set.range (Subtype.val : S → K))
  have : Algebra.IsAlgebraic M K := matrix_linear_mem_lem_1702.isAlgebraic_field
  have : Algebra.EssFiniteType M K := Algebra.EssFiniteType.of_comp F M K
  have : Module.Finite M K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have hb : Module.rank F E ≤ (Module.finrank M K : ℕ) := by
    apply rank_le
    intro u hu
    have := (lin_indep_prop_lem_4 hS.1 hu).fintype_card_le_finrank
    simpa using this
  exact Module.rank_lt_aleph0_iff.mp (hb.trans_lt (Cardinal.natCast_lt_aleph0))

end PolynomialRingsNs2162

theorem PolynomialRingsNs2162 : PolynomialRingsStruct246 := by
  intro L K _ _ _ E ⟨X⟩
  classical
  have : Algebra.EssFiniteType L K := by
    rw [← IntermediateField.fg_top_iff, ← X.adjoin_x]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis L E
  have hTK : AlgebraicIndependent L (E.val ∘ (Subtype.val : T → E)) :=
    hT.1.map' (f := E.val) E.val.toRingHom.injective
  have : Finite T := finite_of_algebraicIndependent hTK
  set F := IntermediateField.adjoin L (Set.range (Subtype.val : T → E))
  have : Algebra.IsAlgebraic F E := hT.isAlgebraic_field
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp L F K
  have : FiniteDimensional F E := PolynomialRingsNs2162.matrix_linear_eq_lem_48 (F := F) (E := E) (K := K)
  have : Algebra.EssFiniteType L F := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range _))
  have : Algebra.EssFiniteType F E := inferInstance
  have : Algebra.EssFiniteType L E := Algebra.EssFiniteType.comp L F E
  obtain ⟨u, hu⟩ := IntermediateField.fg_top L E
  set v : List E := (u.filter (· ≠ 0)).toList with core_arithmetic_eq_lem_15176
  let x : Fin (v.length + 1) → E := Fin.cons (α := fun _ => E) 1 (fun i => v.get i)
  refine ⟨⟨v.length, x, Fin.cons_zero _ _, ?_, ?_⟩⟩
  · intro b
    refine Fin.cases ?_ (fun i => ?_) b
    · simp [x]
    · simp only [x, Fin.cons_succ]
      have hmem : ∀ w ∈ v, w ≠ 0 := fun w hw => by
        rw [core_arithmetic_eq_lem_15176, Finset.mem_toList, Finset.mem_filter] at hw
        exact hw.2
      exact hmem _ (List.get_mem v i)
  · rw [eq_top_iff, ← hu, IntermediateField.adjoin_le_iff]
    intro y hy
    by_cases hy0 : y = 0
    · rw [hy0]; exact zero_mem _
    · apply IntermediateField.subset_adjoin
      have hyv : y ∈ v := by
        rw [core_arithmetic_eq_lem_15176, Finset.mem_toList, Finset.mem_filter]
        exact ⟨Finset.mem_coe.mp hy, hy0⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hyv
      exact ⟨i.succ, by simp only [x, Fin.cons_succ]; exact hi⟩

end Arithmetic2.ArtinGaloisNs2112
