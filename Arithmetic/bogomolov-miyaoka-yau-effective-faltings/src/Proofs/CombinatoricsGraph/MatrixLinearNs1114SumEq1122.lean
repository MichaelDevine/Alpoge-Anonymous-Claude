import Proofs.MatrixLinear.MatrixLinearNs1114MatrixLinearNe
noncomputable section
namespace Arithmetic2.EffectiveForm.MatrixLinearNs1114
open CoreArithmeticNs3662
set_option linter.unusedSectionVars false

theorem sum_eq_lem_1122 {K : Type} [Field K] [Algebra ℂ K] {f : K} {m : ℕ} (Qs : Fin m → Place ℂ K)
    (hinj : ∀ i j, Qs i = Qs j → i = j) (hz : ∀ P, P.suppSumProdDef 1 f ↔ ∃ i, Qs i = P) (ψ : Place ℂ K → ℂ) :
    ∑ᶠ (y) (_ : y.suppSumProdDef 1 f), ψ y = ∑ i, ψ (Qs i) := by
  have hS : {y : Place ℂ K | y.suppSumProdDef 1 f} = Set.range Qs := Set.ext hz
  have hi : Function.Injective Qs := by
    intro i j h
    exact hinj i j h
  calc ∑ᶠ (y) (_ : y.suppSumProdDef 1 f), ψ y = ∑ᶠ y ∈ {y : Place ℂ K | y.suppSumProdDef 1 f}, ψ y := rfl
    _ = ∑ᶠ y ∈ Set.range Qs, ψ y := by rw [hS]
    _ = ∑ᶠ i, ψ (Qs i) := finsum_mem_range hi
    _ = ∑ i, ψ (Qs i) := finsum_eq_sum_of_fintype _

theorem sum_iff_lem_8 (pl : IsMatrixLinearEqPred566) {K : Type} [Field K] [Algebra ℂ K] [MatrixLinearNs232 ℂ K] {f : K} {e : ℕ}
    (hf : f ≠ 0) (he : mvpolyPolyDef_1002 ℂ f ≤ e) (ψ : Place ℂ K → ℂ) (a : ℂ) :
    a = ∑ᶠ (y) (_ : y.suppSumProdDef 1 f), ψ y ↔ ∃ m ≤ e, ∃ Qs : Fin m → Place ℂ K,
      (∀ i j, Qs i = Qs j → i = j) ∧ (∀ P, P.suppSumProdDef 1 f ↔ ∃ i, Qs i = P) ∧ a = ∑ i, ψ (Qs i) := by
  constructor
  · rintro rfl
    obtain ⟨hfin, hcard, -⟩ := (pl ℂ K).zeros f hf
    have hz : ∀ P, P.suppSumProdDef 1 f ↔ ∃ i, (hfin.toFinset.equivFin.symm i : Place ℂ K) = P := by
      intro P
      constructor
      · intro hP
        exact ⟨hfin.toFinset.equivFin ⟨P, hfin.mem_toFinset.2 hP⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        exact hfin.mem_toFinset.1 (hfin.toFinset.equivFin.symm i).2
    have hinj : ∀ i j, (hfin.toFinset.equivFin.symm i : Place ℂ K) = hfin.toFinset.equivFin.symm j →
        i = j := fun i j h => hfin.toFinset.equivFin.symm.injective (Subtype.ext h)
    have hm : hfin.toFinset.card ≤ e := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard.trans he
    exact ⟨_, hm, _, hinj, hz, sum_eq_lem_1122 _ hinj hz ψ⟩
  · rintro ⟨m, -, Qs, hinj, hz, rfl⟩
    exact (sum_eq_lem_1122 Qs hinj hz ψ).symm

variable {Γ : ComplexAnalyticNs64} {C : ∀ π, Γ.X π → ArtinGaloisNs1732} {φ : ∀ π x, (C π x).K}

theorem combinatorics_graph_le_lem_2762 (L : LinearRecurrenceNs64) (dl : ArtinGaloisStruct68) (pl : IsMatrixLinearEqPred566) (fd : IsMatrixLinearEqPred118) (kl : MatrixLinearStruct66)
    (pb : MatrixLinearStruct74) {e : Γ.P → ℕ} (hc : ConvexMeasureNs1422 Γ C) (core_arithmetic_eq_lem_17194 : ArtinGaloisNs2378 e) (hφ : ArtinGaloisNs1644 Γ C φ) :
    PolynomialRingsNs30 Γ fun π x => mvpolyPolyDef_1002 ℂ (φ π x) ≤ e π := by
  refine PolynomialRingsNs30.congr ?_ fun π x => (pl ℂ (C π x).K).list (φ π x) (e π)
  refine pb.ex (W := fun π => Fin (e π)) hc (FewOptimal.fin core_arithmetic_eq_lem_17194) fun Γ' ρ Qs hQs => ?_
  refine core_arithmetic_eq_lem_920 dl pb (hc.pull ρ) fun Γ'' ρ' P hP => ?_
  refine dl.prop_fld_1356 (FewOptimal.fin (core_arithmetic_eq_lem_17194.comp (ρ'.trans ρ).core_arithmetic_prop_of_prime_lem_8)).matrix_linear_eq_of_submodule_lem_4 fun h_step_hyp_53862 h_eq_hyp_936 A => ?_
  refine dl.and (dl.prop_fld_812 (FewOptimal.fin (core_arithmetic_eq_lem_17194.comp ((h_eq_hyp_936.trans ρ').trans ρ).core_arithmetic_prop_of_prime_lem_8)) fun h_step_hyp_3344 h_le_hyp_5524 i =>
    dl.imp (dl.pure _) (core_arithmetic_eq_lem_4430 fd dl kl pb ((hc.pull ρ).pull ((h_le_hyp_5524.trans h_eq_hyp_936).trans ρ'))
      (hQs.core_arithmetic_exists_lem_24 ((h_le_hyp_5524.trans h_eq_hyp_936).trans ρ') i) (hP.pull (h_le_hyp_5524.trans h_eq_hyp_936)))) ?_
  exact core_arithmetic_eq_lem_17490 L dl fd kl pb ((hc.pull ρ).pull (h_eq_hyp_936.trans ρ'))
    (ArtinGaloisNs2378.polynomial_rings_eq_lem_3140 (ArtinGaloisNs2378.polynomial_rings_eq_lem_1256 (ArtinGaloisNs2378.core_arithmetic_le_lem_78 (core_arithmetic_eq_lem_17194.comp ((h_eq_hyp_936.trans ρ').trans ρ).core_arithmetic_prop_of_prime_lem_8)
      fun π => (Finset.card_le_univ _).trans_eq (Fintype.card_fin _))))
    (hP.pull h_eq_hyp_936) ((hφ.pull ρ).pull (h_eq_hyp_936.trans ρ'))

theorem sum_eq_lem_2218 (L : LinearRecurrenceNs64) (dl : ArtinGaloisStruct68) (IsMatrixLinearExistsPred212 : ArtinGaloisStruct208) (pl : IsMatrixLinearEqPred566) (fd : IsMatrixLinearEqPred118)
    (kl : MatrixLinearStruct66) (pb : MatrixLinearStruct74) {ψ : ∀ π x, Place ℂ (C π x).K → ℂ} (hc : ConvexMeasureNs1422 Γ C) (hφ : ArtinGaloisNs1644 Γ C φ)
    (h0 : ∀ π x, φ π x ≠ 0)
    (hψ : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) Q, ArtinGaloisNs1704 Γ' (ρ.sumDef_12 C) Q →
      PolynomialRingsNs1346 Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) :
    PolynomialRingsNs1346 Γ fun π x => ∑ᶠ (y : Place ℂ (C π x).K) (_ : y.suppSumProdDef 1 (φ π x)), ψ π x y := by
  obtain ⟨e, core_arithmetic_eq_lem_17194, he⟩ := hφ.1
  refine IsMatrixLinearExistsPred212.graph fun Γ' ρ a ha => ?_
  refine PolynomialRingsNs30.congr ?_ fun π x => sum_iff_lem_8 pl (h0 _ _) (he _ _) _ (a π x)
  refine dl.prop_fld_1444 (core_arithmetic_eq_lem_17194.comp ρ.core_arithmetic_prop_of_prime_lem_8) fun h_step_hyp_22958 matrix_linear_eq_zero_lem_828 m tm => ?_
  have norm_le_lem_26 := hc.pull (matrix_linear_eq_zero_lem_828.trans ρ)
  refine pb.ex (W := fun π => Fin (m π)) norm_le_lem_26 (FewOptimal.fin tm) fun h_step_hyp_53862 h_eq_hyp_936 Qs hQs => ?_
  have hc3 := norm_le_lem_26.pull h_eq_hyp_936
  refine dl.and ?_ (dl.and ?_ ?_)
  · refine dl.prop_fld_812 (FewOptimal.fin (tm.comp h_eq_hyp_936.core_arithmetic_prop_of_prime_lem_8)) fun h_step_hyp_3344 h_le_hyp_5524 i => ?_
    refine dl.prop_fld_812 (FewOptimal.fin (tm.comp (h_le_hyp_5524.trans h_eq_hyp_936).core_arithmetic_prop_of_prime_lem_8)) fun h_step_hyp_15092 h_le_hyp_140 j => ?_
    exact dl.imp (core_arithmetic_eq_lem_4430 fd dl kl pb (hc3.pull (h_le_hyp_140.trans h_le_hyp_5524)) (hQs.core_arithmetic_exists_lem_24 (h_le_hyp_140.trans h_le_hyp_5524) fun π => i (h_le_hyp_140.par π))
      (hQs.core_arithmetic_exists_lem_24 (h_le_hyp_140.trans h_le_hyp_5524) j)) (dl.pure _)
  · refine core_arithmetic_eq_lem_920 dl pb hc3 fun h_step_hyp_3344 h_le_hyp_5524 P hP => ?_
    exact dl.iff (pb.zero (hc3.pull h_le_hyp_5524) hP ((hφ.pull (matrix_linear_eq_zero_lem_828.trans ρ)).pull (h_le_hyp_5524.trans h_eq_hyp_936)))
      (dl.prop_fld_1356 (FewOptimal.fin (tm.comp (h_le_hyp_5524.trans h_eq_hyp_936).core_arithmetic_prop_of_prime_lem_8)) fun h_step_hyp_15092 h_le_hyp_140 i =>
        core_arithmetic_eq_lem_4430 fd dl kl pb (hc3.pull (h_le_hyp_140.trans h_le_hyp_5524)) (hQs.core_arithmetic_exists_lem_24 (h_le_hyp_140.trans h_le_hyp_5524) i) (hP.pull h_le_hyp_140))
  · exact IsMatrixLinearExistsPred212.eq (ha.pull (h_eq_hyp_936.trans matrix_linear_eq_zero_lem_828))
      (IsMatrixLinearExistsPred212.sum (ArtinGaloisNs2378.core_arithmetic_le_lem_78 (tm.comp h_eq_hyp_936.core_arithmetic_prop_of_prime_lem_8) fun π => (Finset.card_univ.trans (Fintype.card_fin _)).le)
        fun h_step_hyp_3344 h_le_hyp_5524 i _ => hψ h_step_hyp_3344 (((h_le_hyp_5524.trans h_eq_hyp_936).trans matrix_linear_eq_zero_lem_828).trans ρ) _ (hQs.core_arithmetic_exists_lem_24 h_le_hyp_5524 i))

end Arithmetic2.EffectiveForm.MatrixLinearNs1114
