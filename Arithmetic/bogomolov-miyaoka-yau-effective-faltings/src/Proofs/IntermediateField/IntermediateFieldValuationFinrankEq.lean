import Proofs.IntermediateField.IntermediateFieldValuationMatrix11

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

section h_step_6956

variable {L Ω F F' ι : Type} [Field L] [Field Ω] [Field F] [Field F'] [Algebra L Ω] [Algebra Ω F] [Algebra Ω F']
  [Algebra F F'] [IsScalarTower Ω F F'] [FiniteDimensional F F'] [AuxNs699 Ω F] [AuxNs699 Ω F'] [Fintype ι] {t : Ω}

theorem aux_sym_5291 (k : AuxStruct41) (Q : aux_sym_9762 Ω F') {f : F} (hf : f ≠ 0) :
    Q.aux_sym_61 (algebraMap F F' f) = Q.aux_sym_5212 F * (Q.aux_sym_277 F).aux_sym_61 f := k.aux_sym_5632.fld_1711 Ω F F' Q f hf

theorem aux_lt_lem_1308 (k : AuxStruct41) (Q : aux_sym_9762 Ω F') : 0 < Q.aux_sym_5212 F := by
  have hC := k.aux_sym_5632
  have hp := (Q.aux_sym_277 F).aux_ne_zero_lem_266 hC.fld_1474
  have h1 := aux_sym_5291 k Q hp
  rw [(Q.aux_sym_277 F).aux_eq_lem_12895 hC.fld_1474, mul_one] at h1
  by_contra h0
  have he : Q.aux_sym_5212 F = 0 := by omega
  rw [he, Nat.cast_zero] at h1
  have hφ : algebraMap F F' (Q.aux_sym_277 F).aux_sym_350 ≠ 0 := (map_ne_zero _).2 hp
  have h2 : Q.aux_sym_61 (algebraMap F F' (Q.aux_sym_277 F).aux_sym_350⁻¹) = 0 := by
    rw [map_inv₀, Q.aux_eq_lem_15486 hC.aux_sym_7194 hφ, h1, neg_zero]
  have h3 : algebraMap F F' (Q.aux_sym_277 F).aux_sym_350⁻¹ ∈ Q.R := (hC.aux_sym_1768 Ω F' Q _).2 (Or.inr h2.ge)
  have h4 : (Q.aux_sym_277 F).aux_sym_350⁻¹ ∈ (Q.aux_sym_277 F).R := ValuationSubring.mem_comap.2 h3
  rcases (hC.aux_sym_1768 Ω F (Q.aux_sym_277 F) _).1 h4 with h5 | h5
  · exact inv_ne_zero hp h5
  · rw [(Q.aux_sym_277 F).aux_eq_lem_15486 hC.aux_sym_7194 hp, (Q.aux_sym_277 F).aux_eq_lem_12895 hC.fld_1474] at h5
    omega

theorem alg_hom_lem_213 (k : AuxStruct41) (Q : aux_sym_9762 Ω F') {n : ℤ} {f : F} (hf : (Q.aux_sym_277 F).aux_decl_218 n f) :
    Q.aux_decl_218 (Q.aux_sym_5212 F * n) (algebraMap F F' f) := by
  rcases hf with h | h
  · left; rw [h, map_zero]
  · by_cases h0 : f = 0
    · left; rw [h0, map_zero]
    · right; rw [aux_sym_5291 k Q h0]; exact mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _)

theorem alg_hom_aux_2 (k : AuxStruct41) (Q : aux_sym_9762 Ω F') {f : F} (hf : (Q.aux_sym_277 F).aux_decl_218 0 f) :
    Q.val (algebraMap F F' f) = (Q.aux_sym_277 F).val f := by
  have hC := k.aux_sym_5632
  apply Q.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
  have h1 := (Q.aux_sym_277 F).aux_sym_1310 hC.aux_sym_7926 hf
  rw [IsScalarTower.algebraMap_apply Ω F F', ← map_sub]
  have h2 := alg_hom_lem_213 k Q h1
  have h3 : (1 : ℤ) ≤ (Q.aux_sym_5212 F : ℤ) := by exact_mod_cast aux_lt_lem_1308 k Q
  exact Q.aux_lem_27824 (by linarith) h2

theorem alg_hom_eq_lem_214 (k : AuxStruct41) (aux_sym_425 : AuxStruct302) (ht : AuxNs311 L t) {s : ι → F} (hs : s ≠ 0) (Q : aux_sym_9762 Ω F') :
    low (algebraMap F F' ∘ s) Q = Q.aux_sym_5212 F * low s (Q.aux_sym_277 F) := by
  obtain ⟨-, aux_sym_1561, ⟨i, hi, e⟩, -⟩ := (aux_sym_425 L Ω F t ht ι s hs).1 (Q.aux_sym_277 F)
  obtain ⟨-, h_step_40500, ⟨i', hi', e'⟩, -⟩ := (aux_sym_425 L Ω F' t ht ι _ (ne_zero_of_ring_hom_lem_4 (algebraMap F F') hs)).1 Q
  have hr : (0 : ℤ) ≤ Q.aux_sym_5212 F := Int.natCast_nonneg _
  have hi'0 : s i' ≠ 0 := fun h => hi' (by simp [h])
  apply le_antisymm
  · have := (h_step_40500 i).resolve_left (by simpa using hi)
    rw [Function.comp_apply, aux_sym_5291 k Q hi, e] at this
    exact this
  · rw [← e', Function.comp_apply, aux_sym_5291 k Q hi'0]
    exact mul_le_mul_of_nonneg_left ((aux_sym_1561 i').resolve_left hi'0) hr

theorem alg_hom_eq_lem_62 (k : AuxStruct41) (aux_sym_425 : AuxStruct302) (ht : AuxNs311 L t) {s : ι → F} (hs : s ≠ 0) (Q : aux_sym_9762 Ω F') :
    aux_sym_6598 Ω (algebraMap F F' ∘ s) Q = Q.aux_sym_5212 F * aux_sym_6598 Ω s (Q.aux_sym_277 F) := by
  rw [((aux_sym_425 L Ω F' t ht ι _ (ne_zero_of_ring_hom_lem_4 (algebraMap F F') hs)).1 Q).1, ((aux_sym_425 L Ω F t ht ι s hs).1 (Q.aux_sym_277 F)).1,
    alg_hom_eq_lem_214 k aux_sym_425 ht hs Q]
  ring

theorem alg_hom_eq_lem_82 (k : AuxStruct41) (aux_sym_425 : AuxStruct302) (ht : AuxNs311 L t) {s : ι → F} (hs : s ≠ 0) {σ : F} (hσ : σ ≠ 0)
    (Q : aux_sym_9762 Ω F') :
    aux_sym_1389 Ω (algebraMap F F' ∘ s) (algebraMap F F' σ) Q = Q.aux_sym_5212 F * aux_sym_1389 Ω s σ (Q.aux_sym_277 F) := by
  have hh := ((aux_sym_425 L Ω F t ht ι s hs).1 (Q.aux_sym_277 F)).1
  have hh' := ((aux_sym_425 L Ω F' t ht ι _ (ne_zero_of_ring_hom_lem_4 (algebraMap F F') hs)).1 Q).1
  simp only [aux_sym_1389, Finsupp.coe_add, Pi.add_apply, hh, hh', AuxNs6291.aux_sym_171 k.aux_sym_5632.fld_2726 hσ,
    AuxNs6291.aux_sym_171 k.aux_sym_5632.fld_2726 ((map_ne_zero (algebraMap F F')).2 hσ), aux_sym_5291 k Q hσ,
    alg_hom_eq_lem_214 k aux_sym_425 ht hs Q]
  ring

theorem valuation_alg_hom_ne_zero_lem (k : AuxStruct41) (aux_sym_425 : AuxStruct302) (ht : AuxNs311 L t) {s : ι → F} (hs : s ≠ 0) (Q : aux_sym_9762 Ω F') :
    ∃ c : Ω, c ≠ 0 ∧ ∀ b : Valuation Ω ℝ≥0, aux_decl_367 (algebraMap F F' ∘ s) Q b = b c * aux_decl_367 s (Q.aux_sym_277 F) b := by
  have hC := k.aux_sym_5632
  obtain ⟨-, aux_sym_1561, -⟩ := (aux_sym_425 L Ω F t ht ι s hs).1 (Q.aux_sym_277 F)
  have hp := (Q.aux_sym_277 F).aux_ne_zero_lem_266 hC.fld_1474
  have hq := Q.aux_ne_zero_lem_266 hC.fld_1474
  have h_step_7634 : algebraMap F F' (Q.aux_sym_277 F).aux_sym_350 ≠ 0 := (map_ne_zero _).2 hp
  obtain ⟨u, h_step_24134⟩ : ∃ u, u = algebraMap F F' (Q.aux_sym_277 F).aux_sym_350 / Q.aux_sym_350 ^ (Q.aux_sym_5212 F : ℤ) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [h_step_24134]; exact div_ne_zero h_step_7634 (zpow_ne_zero _ hq)
  have hu : Q.aux_sym_61 u = 0 := by
    rw [h_step_24134, Q.aux_eq_lem_10546 hC.aux_sym_7194 h_step_7634 (zpow_ne_zero _ hq), aux_sym_5291 k Q hp, (Q.aux_sym_277 F).aux_eq_lem_12895 hC.fld_1474,
      Q.aux_eq_lem_11419 hC.aux_sym_7194 hq, Q.aux_eq_lem_12895 hC.fld_1474]
    ring
  have hum : Q.aux_sym_61 (u ^ low s (Q.aux_sym_277 F)) = 0 := by rw [Q.aux_eq_lem_11419 hC.aux_sym_7194 hu0, hu, mul_zero]
  refine ⟨Q.val (u ^ low s (Q.aux_sym_277 F)),
    (Q.aux_iff_lem_31 hC (zpow_ne_zero _ hu0) (Or.inr hum.ge)).2 hum, fun b => ?_⟩
  unfold aux_decl_367
  rw [alg_hom_eq_lem_214 k aux_sym_425 ht hs Q, Finset.mul_sup₀]
  refine Finset.sup_congr rfl fun i _ => ?_
  have hsi : (Q.aux_sym_277 F).aux_decl_218 0 (s i / (Q.aux_sym_277 F).aux_sym_350 ^ low s (Q.aux_sym_277 F)) := by
    rcases aux_sym_1561 i with h | h
    · left; rw [h, zero_div]
    · by_cases h0 : s i = 0
      · left; rw [h0, zero_div]
      · right
        rw [(Q.aux_sym_277 F).aux_eq_lem_10546 hC.aux_sym_7194 h0 (zpow_ne_zero _ hp), (Q.aux_sym_277 F).aux_eq_lem_11419 hC.aux_sym_7194 hp,
          (Q.aux_sym_277 F).aux_eq_lem_12895 hC.fld_1474]
        linarith
  have key : (algebraMap F F' ∘ s) i / Q.aux_sym_350 ^ ((Q.aux_sym_5212 F : ℤ) * low s (Q.aux_sym_277 F)) =
      algebraMap F F' (s i / (Q.aux_sym_277 F).aux_sym_350 ^ low s (Q.aux_sym_277 F)) * u ^ low s (Q.aux_sym_277 F) := by
    rw [h_step_24134, Function.comp_apply, map_div₀, map_zpow₀, div_zpow, ← zpow_mul]
    field_simp
  have hg : Q.aux_decl_218 0 (algebraMap F F' (s i / (Q.aux_sym_277 F).aux_sym_350 ^ low s (Q.aux_sym_277 F))) := by
    simpa using alg_hom_lem_213 k Q hsi
  rw [key, Q.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 hg (Or.inr hum.ge), alg_hom_aux_2 k Q hsi, map_mul]
  exact mul_comm _ _

theorem alg_hom_eq_lem_386 (k : AuxStruct41) (aux_sym_425 : AuxStruct302) (ht : AuxNs311 L t) {s : ι → F} (hs : s ≠ 0) (Q : aux_sym_9762 Ω F') :
    aux_decl_372 L (algebraMap F F' ∘ s) t Q = aux_decl_372 L s t (Q.aux_sym_277 F) := by
  obtain ⟨c, hc, hl⟩ := valuation_alg_hom_ne_zero_lem k aux_sym_425 ht hs Q
  obtain ⟨-, -, -, aux_sym_8036, h_step_46083, -⟩ := (aux_sym_425 L Ω F t ht ι s hs).1 (Q.aux_sym_277 F)
  have hm := k.aux_sym_5298 ht
  have hp := hm.product c hc
  unfold aux_decl_372
  have e : (fun b : aux_sym_3292 L t => aux_sym_6360 (aux_decl_367 (algebraMap F F' ∘ s) Q b.1)) =
      (fun b : aux_sym_3292 L t => aux_sym_6360 (b.1 c)) + fun b : aux_sym_3292 L t => aux_sym_6360 (aux_decl_367 s (Q.aux_sym_277 F) b.1) := by
    funext b
    rw [Pi.add_apply, hl b.1, aux_lem_10854 ((map_ne_zero b.1).2 hc) (aux_sym_8036 b)]
  rw [e, hm.fld_1035.add _ _ hp.1 h_step_46083, hp.2, zero_add]

theorem alg_hom_eq_of_valuation_nnreal_lem_5 (ly : ringHomDef_119) {s : ι → F} (n : ℕ) (b : Valuation Ω ℝ≥0) {σ : F} (hσ : σ ≠ 0) :
    aux_sym_2135 (algebraMap F F' ∘ s) n b (algebraMap F F' σ) = aux_sym_2135 s n b σ := by
  unfold aux_sym_2135
  congr 1
  ext r
  refine exists_congr fun c => and_congr_right fun hc => and_congr_right fun _ => ?_
  constructor
  · intro h V hV
    obtain ⟨V', hV'⟩ := ly F F' (algebraMap F F') V
    have h_step_51514 : ∀ a, b a ≤ 1 → algebraMap Ω F' a ∈ V' := fun a ha => by
      rw [IsScalarTower.algebraMap_apply Ω F F', hV']; exact hV a ha
    obtain ⟨i, a', ha', e⟩ := h V' h_step_51514
    have hsi : s i ^ n ≠ 0 := by
      intro h0
      apply hσ
      apply (algebraMap F F').injective
      rw [map_zero, e, Function.comp_apply, ← map_pow, h0, map_zero, mul_zero, smul_zero]
    have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
    have aux_sym_1661 : algebraMap Ω F' c ≠ 0 := (map_ne_zero _).2 hc
    have h_step_37917 : algebraMap F F' (s i) ^ n ≠ 0 := by rw [← map_pow]; exact (map_ne_zero _).2 hsi
    refine ⟨i, σ / (algebraMap Ω F c * s i ^ n), ?_, ?_⟩
    · rw [← hV']
      have aux_sym_10896 : algebraMap F F' (σ / (algebraMap Ω F c * s i ^ n)) = a' := by
        rw [map_div₀, e, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, Algebra.smul_def,
          Function.comp_apply]
        field_simp
      rw [aux_sym_10896]; exact ha'
    · rw [Algebra.smul_def]
      field_simp
  · intro h V' hV'
    have hW : ∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V'.comap (algebraMap F F') := fun a ha => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hV' a ha
    obtain ⟨i, a, ha, e⟩ := h _ hW
    refine ⟨i, algebraMap F F' a, ha, ?_⟩
    rw [e, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
    rfl

theorem finrank_sum_eq_lem_5 (k : AuxStruct41) {R : Type} [CommRing R] (D : AuxNs84 Ω F) (D' : AuxNs84 Ω F')
    (hD : ∀ Q, D' Q = Q.aux_sym_5212 F * D (Q.aux_sym_277 F)) (g : aux_sym_9762 Ω F → R) :
    D'.sum (fun Q n => (n : R) * g (Q.aux_sym_277 F)) = (finrank F F' : R) * D.sum (fun P n => (n : R) * g P) := by
  choose S hS hsum using fun P : aux_sym_9762 Ω F => k.aux_sym_5632.fld_2777 Ω F F' P
  have hsub : D'.support ⊆ D.support.biUnion S := by
    intro Q hQ
    rw [Finsupp.mem_support_iff, hD] at hQ
    rw [Finset.mem_biUnion]
    exact ⟨Q.aux_sym_277 F, Finsupp.mem_support_iff.2 fun h => hQ (by rw [h, mul_zero]), (hS _ Q).1 rfl⟩
  rw [Finsupp.sum_of_support_subset D' hsub _ (fun _ _ => by simp), Finset.sum_biUnion]
  · rw [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have e : ∀ Q ∈ S P, (D' Q : R) * g (Q.aux_sym_277 F) = (Q.aux_sym_5212 F : R) * ((D P : R) * g P) := by
      intro Q hQ
      have hb := (hS P Q).2 hQ
      rw [hD, hb]
      push_cast
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← Nat.cast_sum, hsum P]
  · intro P _ P' _ aux_sym_8036
    exact Finset.disjoint_left.2 fun Q h1 h2 => aux_sym_8036 (((hS P Q).2 h1).symm.trans ((hS P' Q).2 h2))

theorem finrank_alg_hom_eq_lem_11 (k : AuxStruct41) (aux_sym_425 : AuxStruct302) (ly : ringHomDef_119) (ht : AuxNs311 L t) {κ : Type} [Fintype κ] {s : ι → F}
    {s' : κ → F} (hs : s ≠ 0) (hs' : s' ≠ 0) {σ : F} (hσ : σ ≠ 0) :
    aux_sym_373 L t (algebraMap F F' ∘ s') (algebraMap F F' ∘ s) (algebraMap F F' σ) = finrank F F' * aux_sym_373 L t s' s σ := by
  have h1 : (aux_sym_1389 Ω (algebraMap F F' ∘ s) (algebraMap F F' σ)).sum
      (fun Q n => (n : ℝ) * aux_decl_372 L (algebraMap F F' ∘ s') t Q) =
      (finrank F F' : ℝ) * (aux_sym_1389 Ω s σ).sum (fun P n => (n : ℝ) * aux_decl_372 L s' t P) := by
    rw [← finrank_sum_eq_lem_5 k (aux_sym_1389 Ω s σ) (aux_sym_1389 Ω (algebraMap F F' ∘ s) (algebraMap F F' σ)) (alg_hom_eq_lem_82 k aux_sym_425 ht hs hσ)
      (aux_decl_372 L s' t)]
    exact Finsupp.sum_congr fun Q _ => by simp only [alg_hom_eq_lem_386 k aux_sym_425 ht hs' Q]
  have h2 : (aux_sym_6598 Ω (algebraMap F F' ∘ s')).aux_sym_377 = finrank F F' * (aux_sym_6598 Ω s').aux_sym_377 := by
    have := finrank_sum_eq_lem_5 k (R := ℤ) (aux_sym_6598 Ω s') (aux_sym_6598 Ω (algebraMap F F' ∘ s')) (alg_hom_eq_lem_62 k aux_sym_425 ht hs') fun _ => 1
    simpa [AuxNs84.aux_sym_377] using this
  have h3 : aux_sym_6081 (fun b : aux_sym_3292 L t => aux_sym_2135 (algebraMap F F' ∘ s) 1 b.1) (algebraMap F F' σ) =
      aux_sym_6081 (fun b : aux_sym_3292 L t => aux_sym_2135 s 1 b.1) σ := by
    unfold aux_sym_6081
    congr 1
    funext b
    exact congrArg aux_sym_6360 (alg_hom_eq_of_valuation_nnreal_lem_5 ly 1 b.1 hσ)
  unfold aux_sym_373
  rw [h1, h2, h3]
  push_cast
  ring

end h_step_6956

theorem aux_sym_9109 : auxDef_9046 := by
  intro k aux_sym_425 ly L Ω F _ _ _ _ _ _ t ht F' _ _ _ j y hy
  have hC := k.aux_sym_5632
  letI : Algebra F F' := j.toRingHom.toAlgebra
  haveI : IsScalarTower Ω F F' := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  have hnc : ∀ c : Ω, y ≠ algebraMap Ω F c := fun c h => hy (by rw [h]; exact isAlgebraic_algebraMap c)
  have h_step_13192 : ∀ c : Ω, j y ≠ algebraMap Ω F' c := fun c h =>
    hnc c (j.toRingHom.injective (h.trans (j.commutes c).symm))
  haveI hfy : FiniteDimensional Ω⟮y⟯ F := (hC.aux_sym_5160 Ω F y hnc).1
  haveI hfy' : FiniteDimensional Ω⟮j y⟯ F' := (hC.aux_sym_5160 Ω F' (j y) h_step_13192).1
  haveI : FiniteDimensional F F' := by
    have hle : Ω⟮j y⟯ ≤ j.fieldRange := IntermediateField.adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
    let B := Module.finBasis Ω⟮j y⟯ F'
    refine ⟨⟨Finset.univ.image B, eq_top_iff.2 fun v _ => ?_⟩⟩
    rw [← B.sum_repr v]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨f, hf⟩ := AlgHom.mem_fieldRange.1 (hle (B.repr v i).2)
    have e : (B.repr v i) • B i = f • B i := by
      rw [Algebra.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply, ← hf]
      rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  refine ⟨finrank F F', Module.finrank_pos, ?_, fun ι _ s hs => ⟨fun Q => ⟨Q.aux_sym_277 F, alg_hom_eq_lem_386 k aux_sym_425 ht hs Q⟩,
    fun κ _ s' σ hs' hσ => finrank_alg_hom_eq_lem_11 k aux_sym_425 ly ht hs hs' hσ⟩⟩
  letI : Algebra Ω⟮y⟯ F' := ((algebraMap F F').comp (algebraMap Ω⟮y⟯ F)).toAlgebra
  haveI : IsScalarTower Ω⟮y⟯ F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have aux_sym_5060 : Ω⟮y⟯.map j = Ω⟮j y⟯ := by rw [IntermediateField.adjoin_map, Set.image_singleton]
  let i : Ω⟮y⟯ ≃+* Ω⟮j y⟯ :=
    ((IntermediateField.equivMap Ω⟮y⟯ j).trans (IntermediateField.equivOfEq aux_sym_5060)).toRingEquiv
  have e1 : finrank Ω⟮y⟯ F' = finrank Ω⟮j y⟯ F' :=
    Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl F') (by ext x; rfl)
  rw [← e1, ← Module.finrank_mul_finrank (F := Ω⟮y⟯) (K := F) (A := F'), mul_comm]

end aux_sym_5167.AuxNs6225.Inter
