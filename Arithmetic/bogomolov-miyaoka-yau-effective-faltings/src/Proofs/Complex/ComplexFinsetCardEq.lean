import Proofs.Submodule.FinrankSubmoduleLinIndepNeZero
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs2870
open AuxNs6291
set_option linter.unusedSectionVars false

theorem sum_eq_of_complex_lem_43 {K : Type} [Field K] [Algebra ℂ K] {f : K} {m : ℕ} (Qs : Fin m → aux_sym_9762 ℂ K)
    (hinj : ∀ i j, Qs i = Qs j → i = j) (hz : ∀ P, P.aux_decl_218 1 f ↔ ∃ i, Qs i = P) (ψ : aux_sym_9762 ℂ K → ℂ) :
    ∑ᶠ (y) (_ : y.aux_decl_218 1 f), ψ y = ∑ i, ψ (Qs i) := by
  have hS : {y : aux_sym_9762 ℂ K | y.aux_decl_218 1 f} = Set.range Qs := Set.ext hz
  have hi : Function.Injective Qs := by
    intro i j h
    exact hinj i j h
  calc ∑ᶠ (y) (_ : y.aux_decl_218 1 f), ψ y = ∑ᶠ y ∈ {y : aux_sym_9762 ℂ K | y.aux_decl_218 1 f}, ψ y := rfl
    _ = ∑ᶠ y ∈ Set.range Qs, ψ y := by rw [hS]
    _ = ∑ᶠ i, ψ (Qs i) := finsum_mem_range hi
    _ = ∑ i, ψ (Qs i) := finsum_eq_sum_of_fintype _

theorem complex_sum_iff_lem (pl : auxDef_4562) {K : Type} [Field K] [Algebra ℂ K] [AuxNs699 ℂ K] {f : K} {e : ℕ}
    (hf : f ≠ 0) (he : aux_sym_7568 ℂ f ≤ e) (ψ : aux_sym_9762 ℂ K → ℂ) (a : ℂ) :
    a = ∑ᶠ (y) (_ : y.aux_decl_218 1 f), ψ y ↔ ∃ m ≤ e, ∃ Qs : Fin m → aux_sym_9762 ℂ K,
      (∀ i j, Qs i = Qs j → i = j) ∧ (∀ P, P.aux_decl_218 1 f ↔ ∃ i, Qs i = P) ∧ a = ∑ i, ψ (Qs i) := by
  constructor
  · rintro rfl
    obtain ⟨hfin, hcard, -⟩ := (pl ℂ K).zeros f hf
    have hz : ∀ P, P.aux_decl_218 1 f ↔ ∃ i, (hfin.toFinset.equivFin.symm i : aux_sym_9762 ℂ K) = P := by
      intro P
      constructor
      · intro hP
        exact ⟨hfin.toFinset.equivFin ⟨P, hfin.mem_toFinset.2 hP⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        exact hfin.mem_toFinset.1 (hfin.toFinset.equivFin.symm i).2
    have hinj : ∀ i j, (hfin.toFinset.equivFin.symm i : aux_sym_9762 ℂ K) = hfin.toFinset.equivFin.symm j →
        i = j := fun i j h => hfin.toFinset.equivFin.symm.injective (Subtype.ext h)
    have hm : hfin.toFinset.card ≤ e := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard.trans he
    exact ⟨_, hm, _, hinj, hz, sum_eq_of_complex_lem_43 _ hinj hz ψ⟩
  · rintro ⟨m, -, Qs, hinj, hz, rfl⟩
    exact (sum_eq_of_complex_lem_43 Qs hinj hz ψ).symm

variable {Γ : AuxStruct121} {C : ∀ π, Γ.X π → AuxNs3853} {φ : ∀ π x, (C π x).K}

theorem complex_le_lem_53 (L : AuxNs2638) (dl : MvpolyComplexAevalStruct) (pl : auxDef_4562) (fd : auxDef_1008) (kl : SubmoduleLinIndepComplexStruct)
    (pb : ComplexStruct3) {e : Γ.P → ℕ} (hc : AuxNs4528 Γ C) (aux_sym_7413 : AuxNs5212 e) (hφ : AuxNs3672 Γ C φ) :
    AuxNs111 Γ fun π x => aux_sym_7568 ℂ (φ π x) ≤ e π := by
  refine AuxNs111.congr ?_ fun π x => (pl ℂ (C π x).K).list (φ π x) (e π)
  refine pb.ex (W := fun π => Fin (e π)) hc (AuxNs1384.fin aux_sym_7413) fun Γ' ρ Qs hQs => ?_
  refine of_complex_lem_26 dl pb (hc.pull ρ) fun Γ'' ρ' P hP => ?_
  refine dl.fld_1718 (AuxNs1384.fin (aux_sym_7413.comp (ρ'.trans ρ).aux_sym_939)).aux_lem_457 fun h_step_47682 h_step_5528 A => ?_
  refine dl.and (dl.fld_1068 (AuxNs1384.fin (aux_sym_7413.comp ((h_step_5528.trans ρ').trans ρ).aux_sym_939)) fun h_step_2901 h_step_19877 i =>
    dl.imp (dl.pure _) (aux_sym_2078 fd dl kl pb ((hc.pull ρ).pull ((h_step_19877.trans h_step_5528).trans ρ'))
      (hQs.aux_lem_373 ((h_step_19877.trans h_step_5528).trans ρ') i) (hP.pull (h_step_19877.trans h_step_5528)))) ?_
  exact aux_lem_22649 L dl fd kl pb ((hc.pull ρ).pull (h_step_5528.trans ρ'))
    (AuxNs5212.aux_lem_14143 (AuxNs5212.aux_lem_5904 (AuxNs5212.aux_sym_224 (aux_sym_7413.comp ((h_step_5528.trans ρ').trans ρ).aux_sym_939)
      fun π => (Finset.card_le_univ _).trans_eq (Fintype.card_fin _))))
    (hP.pull h_step_5528) ((hφ.pull ρ).pull (h_step_5528.trans ρ'))

theorem complex_sum_lem_37 (L : AuxNs2638) (dl : MvpolyComplexAevalStruct) (aux_sym_4070 : MvpolyMatrixDetStruct2) (pl : auxDef_4562) (fd : auxDef_1008)
    (kl : SubmoduleLinIndepComplexStruct) (pb : ComplexStruct3) {ψ : ∀ π x, aux_sym_9762 ℂ (C π x).K → ℂ} (hc : AuxNs4528 Γ C) (hφ : AuxNs3672 Γ C φ)
    (h0 : ∀ π x, φ π x ≠ 0)
    (hψ : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) Q, AuxNs3765 Γ' (ρ.aux_decl_235 C) Q →
      AuxNs3931 Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) :
    AuxNs3931 Γ fun π x => ∑ᶠ (y : aux_sym_9762 ℂ (C π x).K) (_ : y.aux_decl_218 1 (φ π x)), ψ π x y := by
  obtain ⟨e, aux_sym_7413, he⟩ := hφ.1
  refine aux_sym_4070.graph fun Γ' ρ a ha => ?_
  refine AuxNs111.congr ?_ fun π x => complex_sum_iff_lem pl (h0 _ _) (he _ _) _ (a π x)
  refine dl.fld_1824 (aux_sym_7413.comp ρ.aux_sym_939) fun h_step_20331 aux_sym_5470 m tm => ?_
  have aux_sym_514 := hc.pull (aux_sym_5470.trans ρ)
  refine pb.ex (W := fun π => Fin (m π)) aux_sym_514 (AuxNs1384.fin tm) fun h_step_47682 h_step_5528 Qs hQs => ?_
  have hc3 := aux_sym_514.pull h_step_5528
  refine dl.and ?_ (dl.and ?_ ?_)
  · refine dl.fld_1068 (AuxNs1384.fin (tm.comp h_step_5528.aux_sym_939)) fun h_step_2901 h_step_19877 i => ?_
    refine dl.fld_1068 (AuxNs1384.fin (tm.comp (h_step_19877.trans h_step_5528).aux_sym_939)) fun h_step_13325 h_step_537 j => ?_
    exact dl.imp (aux_sym_2078 fd dl kl pb (hc3.pull (h_step_537.trans h_step_19877)) (hQs.aux_lem_373 (h_step_537.trans h_step_19877) fun π => i (h_step_537.par π))
      (hQs.aux_lem_373 (h_step_537.trans h_step_19877) j)) (dl.pure _)
  · refine of_complex_lem_26 dl pb hc3 fun h_step_2901 h_step_19877 P hP => ?_
    exact dl.iff (pb.zero (hc3.pull h_step_19877) hP ((hφ.pull (aux_sym_5470.trans ρ)).pull (h_step_19877.trans h_step_5528)))
      (dl.fld_1718 (AuxNs1384.fin (tm.comp (h_step_19877.trans h_step_5528).aux_sym_939)) fun h_step_13325 h_step_537 i =>
        aux_sym_2078 fd dl kl pb (hc3.pull (h_step_537.trans h_step_19877)) (hQs.aux_lem_373 (h_step_537.trans h_step_19877) i) (hP.pull h_step_537))
  · exact aux_sym_4070.eq (ha.pull (h_step_5528.trans aux_sym_5470))
      (aux_sym_4070.sum (AuxNs5212.aux_sym_224 (tm.comp h_step_5528.aux_sym_939) fun π => (Finset.card_univ.trans (Fintype.card_fin _)).le)
        fun h_step_2901 h_step_19877 i _ => hψ h_step_2901 (((h_step_19877.trans h_step_5528).trans aux_sym_5470).trans ρ) _ (hQs.aux_lem_373 h_step_19877 i))

end aux_sym_5167.aux_sym_7037.AuxNs2870
