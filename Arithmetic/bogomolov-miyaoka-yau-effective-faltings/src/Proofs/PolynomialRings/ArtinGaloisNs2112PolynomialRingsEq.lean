import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGalois2706

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting NumberField Module Height
open Arithmetic2.WittSubspaceNs904.ArtinGaloisNs878 Arithmetic2.WittSubspaceNs904.PolynomialRingsNs1794

namespace Arithmetic2.ArtinGaloisNs2112

theorem polynomial_rings_eq_lem_4270 {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (E : IntermediateField L K)
    (τ : Fin p → E) (hE : HasTrdeg L E p) (hτ : AlgebraicIndependent L fun a => (τ a : K)) (a : E) :
    IsAlgebraic (IntermediateField.adjoin L (Set.range fun a => (τ a : K))) (a : K) := by
  obtain ⟨s, hs⟩ := hE
  have h_le_hyp_5570 : AlgebraicIndependent L τ := AlgebraicIndependent.of_comp E.val hτ
  have hb : IsTranscendenceBasis L τ :=
    h_le_hyp_5570.isTranscendenceBasis_of_trdeg_le_of_finite hs.cardinalMk_eq_trdeg.ge
  have halg := hb.isAlgebraic_field.isAlgebraic a
  set B := IntermediateField.adjoin L (Set.range fun a => (τ a : K))
  have hmem : ∀ x : IntermediateField.adjoin L (Set.range τ), ((x : E) : K) ∈ B := fun x => by
    have h1 := (IntermediateField.map_mem_map (S := IntermediateField.adjoin L (Set.range τ)) (f := E.val)).2 x.2
    rwa [IntermediateField.adjoin_map, ← Set.range_comp] at h1
  let φ : IntermediateField.adjoin L (Set.range τ) →+* B :=
    (E.val.toRingHom.comp (algebraMap _ E)).codRestrict B hmem
  exact halg.ringHom_of_comp_eq φ E.val.toRingHom φ.injective (by ext; rfl)

theorem polynomial_rings_eq_lem_3652 : WittSubspaceNs54 → IsFinPlaceFinrankMvpolyExistsPred := by
  classical
  intro h_step_hyp_42394 L K _ _ _ _ X Δ p m E τ f T₀ hE h_step_hyp_26934
  set h_step_hyp_50132 : Fin p → K := fun a => (τ a : K) with h_mem_hyp_3770
  set artinGaloisDef_710 : Fin (p + 1) → K := fun i => (f i : K) with hfK
  have h_step_hyp_57926 : Δ.IsCoreArithmeticIffPred6.IsFinPlaceEqZeroPred m h_step_hyp_50132 artinGaloisDef_710 := h_step_hyp_26934
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have abelianHeightsDef_144 := WittSubspaceNs904.artin_galois_eq_lem_3532 WittSubspaceNs904.core_arithmetic_eq_lem_200 WittSubspaceNs904.matrix_linear_eq_lem_13112
  have h_eq_hyp_3038 := WittSubspaceNs904.witt_subspace_eq_lem_2928 WittSubspaceNs904.core_arithmetic_eq_lem_7538 WittSubspaceNs904.ArtinGaloisNs2454 abelianHeightsDef_144
  obtain ⟨hτ, -, -⟩ := abelianHeightsDef_144 L K X Δ.IsCoreArithmeticIffPred6 p m h_step_hyp_50132 artinGaloisDef_710 h_step_hyp_57926
  obtain ⟨D, r', u, G, MatrixLinearNs1222, S, C₁, hD, hu, h_ne_zero_hyp_1506, h_step_hyp_53930⟩ := h_eq_hyp_3038 L K X Δ.IsCoreArithmeticIffPred6 p m h_step_hyp_50132 artinGaloisDef_710 h_step_hyp_57926
  obtain ⟨core_arithmetic_eq_zero_lem_46, hg⟩ := polynomial_rings_eq_lem_4130 Δ.IsCoreArithmeticIffPred6 h_step_hyp_57926
  have hsub : IntermediateField.adjoin L (Set.range h_step_hyp_50132 ∪ Set.range artinGaloisDef_710) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (τ i).2
    · exact (f i).2
  let T₁ : Finset K := Finset.univ.image artinGaloisDef_710 ∪ T₀.image (fun a : E => (a : K)) ∪ MatrixLinearNs1222
  obtain ⟨A₁, hA₁⟩ := h_step_hyp_42394 L K (Set.range h_step_hyp_50132) T₁
  obtain ⟨A₂, hA₂⟩ := h_step_hyp_42394 L K (Set.range h_step_hyp_50132 ∪ Set.range artinGaloisDef_710) MatrixLinearNs1222
  set kf : IntermediateField ℚ L := IntermediateField.adjoin ℚ ((A₁ ∪ A₂ ∪ S : Finset L) : Set L) with hkf
  haveI : CharZero kf := charZero_of_injective_algebraMap (algebraMap ℚ kf).injective
  have hk : (⊤ : IntermediateField ℚ kf).FG :=
    IntermediateField.fg_top_iff.2 (IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_finset _))
  have h_mem_hyp_3194 : ∀ a ∈ A₁ ∪ A₂ ∪ S, a ∈ kf := fun a ha => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.2 ha)
  have hrange : ∀ a ∈ A₁ ∪ A₂ ∪ S, a ∈ Set.range (algebraMap kf L) := fun a ha => ⟨⟨a, h_mem_hyp_3194 a ha⟩, rfl⟩
  have h_eq_hyp_8756 := hA₁ kf fun a ha => hrange a (by simp [ha])
  have h_eq_hyp_7188 := hA₂ kf fun a ha => hrange a (by simp [ha])
  obtain ⟨r, t, ht⟩ := WittSubspaceNs904.AbelianHeightsNs186.artin_galois_exists_lem_998 hk
  have hinj : Function.Injective (algebraMap kf L) := (algebraMap kf L).injective
  have h_step_hyp_9890 : ∀ a : E, IsAlgebraic (IntermediateField.adjoin L (Set.range h_step_hyp_50132)) (a : K) :=
    polynomial_rings_eq_lem_4270 E τ hE hτ
  have h_mem_hyp_1022 : ∀ a ∈ T₁, a ∈ E := by
    intro a ha
    simp only [T₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with (⟨i, rfl⟩ | ⟨b, -, rfl⟩) | ha
    · exact (f i).2
    · exact b.2
    · exact hsub (h_ne_zero_hyp_1506 a ha)
  have h_mem_hyp_1200 : ∀ a ∈ T₁, IsAlgebraic (IntermediateField.adjoin kf (Set.range h_step_hyp_50132)) a := fun a ha =>
    (h_eq_hyp_8756 a ha).2 (h_step_hyp_9890 ⟨a, h_mem_hyp_1022 a ha⟩)
  let D' : Fin p → Derivation kf K K := fun a => (D a).restrictScalars kf
  let S' : Finset kf := S.subtype (· ∈ kf)
  let h_step_hyp_18052 : Finset K := T₀.image (fun a : E => (a : K)) ∪ MatrixLinearNs1222
  have h_subset_hyp_116 : h_step_hyp_18052 ⊆ T₁ := by
    intro a ha
    simp only [h_step_hyp_18052, T₁, Finset.mem_union] at ha ⊢
    tauto
  obtain ⟨G₀', h_step_hyp_40466, h_step_hyp_45674, hFH⟩ := abs_eq_lem_864 kf K p m r r' h_step_hyp_50132 artinGaloisDef_710 t D' u S' h_step_hyp_18052 hk ht
    (hτ.restrictScalars hinj) core_arithmetic_eq_zero_lem_46 (hg.restrictScalars hinj)
    (fun i => h_mem_hyp_1200 _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
    (fun a i => hD a i)
    (fun b => ⟨(hu b).1, fun i => (h_eq_hyp_7188 _ ((hu b).2 i)).1 (h_ne_zero_hyp_1506 _ ((hu b).2 i))⟩)
    (fun a ha => h_mem_hyp_1200 a (h_subset_hyp_116 ha))
  have h_step_hyp_62434 : IntermediateField.adjoin kf (Set.range h_step_hyp_50132 ∪ Set.range artinGaloisDef_710) ≤ E.restrictScalars kf := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (τ i).2
    · exact (f i).2
  have h_mem_hyp_1300 : ∀ a ∈ G₀', a ∈ E := fun a ha =>
    (h_step_hyp_45674 a ha).elim (fun h => h_mem_hyp_1022 a (h_subset_hyp_116 h)) fun h => h_step_hyp_62434 h
  refine ⟨r, fun i => (t i : L), G, G₀'.subtype (· ∈ E), ht.1.map' (f := kf.val) Subtype.val_injective,
    fun a ha => Finset.mem_subtype.2 (h_step_hyp_40466 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))),
    fun d => ?_⟩
  obtain ⟨C, hC⟩ := hFH C₁ d
  refine ⟨C, fun F _ _ z T hd h_exists_hyp_268 h_mem_hyp_2738 hq h_step_hyp_58940 a ha => ?_⟩
  have hz : ∀ a ∈ G₀', a ∈ z.A := fun a ha => h_mem_hyp_2738 ⟨a, h_mem_hyp_1300 a ha⟩ (Finset.mem_subtype.2 ha)
  have hB : 0 ≤ ∑ c ∈ T, logHeight₁ c := Finset.sum_nonneg fun c _ => zero_le_logHeight₁ c
  have h_log_sum_mem_hyp_26 : ∑ c ∈ S', logHeight₁ (z.val (algebraMap kf K c)) =
      ∑ c ∈ S, logHeight₁ (z.val (algebraMap L K c)) :=
    Finset.sum_subtype_of_mem (fun c => logHeight₁ (z.val (algebraMap L K c))) fun c hc => h_mem_hyp_3194 c (by simp [hc])
  obtain ⟨a', b', hab⟩ := h_step_hyp_53930 F z T h_exists_hyp_268 (fun a ha => hz a (h_step_hyp_40466 (Finset.mem_union_right _ ha))) h_step_hyp_58940
  exact hC F z _ hd hB hz hq ⟨a', b', by rw [h_log_sum_mem_hyp_26]; exact hab⟩ a (Finset.mem_subtype.1 ha)

end Arithmetic2.ArtinGaloisNs2112
