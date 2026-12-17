module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation13
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationMem3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs2417

open IsDedekindDomain NumberField Polynomial aux_sym_5167.aux_sym_6953.AuxNs1803

private theorem mvpoly_eval_exists_of_local_ring_lem {M : Type} [Field M] (V : ValuationSubring M)
    [Infinite (IsLocalRing.ResidueField V)] {σ : Type} (p : MvPolynomial σ V) {d : σ →₀ ℕ}
    (hd : IsUnit (p.coeff d)) : ∃ x : σ → V, IsUnit (MvPolynomial.eval x p) := by
  classical
  set pb := MvPolynomial.map (IsLocalRing.residue V) p with hpb
  have h_step_55703 : pb ≠ 0 := by
    intro h0
    have := congrArg (fun q : MvPolynomial σ (IsLocalRing.ResidueField V) => q.coeff d) h0
    simp only [hpb, MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hd this
  obtain ⟨b, hb⟩ : ∃ b, MvPolynomial.eval b pb ≠ 0 := by
    by_contra! aux_sym_3246
    exact h_step_55703 (MvPolynomial.funext fun y => by simpa using aux_sym_3246 y)
  choose x hx using fun i => IsLocalRing.residue_surjective (R := V) (b i)
  refine ⟨x, ?_⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  have hres : IsLocalRing.residue V (MvPolynomial.eval x p) = MvPolynomial.eval b pb := by
    change IsLocalRing.residue V (MvPolynomial.eval₂ (RingHom.id _) x p) = _
    rw [MvPolynomial.eval₂_comp_left, hpb, MvPolynomial.eval_map, RingHom.comp_id]
    congr 1
    funext i
    exact hx i
  rw [hres]
  exact hb

private theorem mvpoly_alg_hom_ne_zero_of_number_field_lem_2 {L M : Type} [Field L] [NumberField L] [Field M] [Algebra L M]
    (w : HeightOneSpectrum (𝓞 L)) (V : ValuationSubring M)
    [Infinite (IsLocalRing.ResidueField V)]
    (hV : ∀ c : L, algebraMap L M c ∈ V ↔ w.valuation L c ≤ 1) {σ : Type}
    (h : MvPolynomial σ L) (hle : ∀ d, w.valuation L (h.coeff d) ≤ 1)
    (aux_sym_3753 : ∃ d, w.valuation L (h.coeff d) = 1) :
    ∃ x : σ → M, (∀ i, x i ∈ V) ∧ MvPolynomial.eval x (h.map (algebraMap L M)) ∈ V ∧
      MvPolynomial.eval x (h.map (algebraMap L M)) ≠ 0 ∧
      (MvPolynomial.eval x (h.map (algebraMap L M)))⁻¹ ∈ V := by
  classical
  have hrange :
      h.map (algebraMap L M) ∈ Set.range (MvPolynomial.map (σ := σ) (algebraMap V M)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨e, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hy
    rw [MvPolynomial.coeff_map]
    exact ⟨⟨_, (hV _).2 (hle e)⟩, rfl⟩
  obtain ⟨hV', h_step_12512⟩ := hrange
  obtain ⟨d, hd⟩ := aux_sym_3753
  have hunit : IsUnit (hV'.coeff d) := by
    have hc : ((hV'.coeff d : V) : M) = algebraMap L M (h.coeff d) := by
      rw [← MvPolynomial.coeff_map, ← h_step_12512, MvPolynomial.coeff_map]
      rfl
    have h0 : h.coeff d ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hd
      exact zero_ne_one hd
    have hinv : algebraMap L M (h.coeff d)⁻¹ ∈ V := (hV _).2 (by rw [map_inv₀, hd, inv_one])
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
    change ((hV'.coeff d : V) : M) * algebraMap L M (h.coeff d)⁻¹ = 1
    rw [hc, ← map_mul, mul_inv_cancel₀ h0, map_one]
  obtain ⟨x, u, hu⟩ := mvpoly_eval_exists_of_local_ring_lem V hV' hunit
  have heval : MvPolynomial.eval (fun i => (x i : M)) (h.map (algebraMap L M)) =
      ((MvPolynomial.eval x hV' : V) : M) := by
    rw [← h_step_12512, MvPolynomial.eval_map]
    change _ = algebraMap V M (MvPolynomial.eval₂ (RingHom.id _) x hV')
    rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]
    rfl
  have hmul : ((u : V) : M) * (((u⁻¹ : Vˣ) : V) : M) = 1 := by
    change (((u : V) * ((u⁻¹ : Vˣ) : V) : V) : M) = ((1 : V) : M)
    rw [Units.mul_inv]
  refine ⟨fun i => x i, fun i => (x i).2, ?_, ?_, ?_⟩
  · rw [heval]
    exact (MvPolynomial.eval x hV').2
  · rw [heval, ← hu]
    exact left_ne_zero_of_mul_eq_one hmul
  · rw [heval, ← hu, ← eq_inv_of_mul_eq_one_right hmul]
    exact ((u⁻¹ : Vˣ) : V).2

public theorem aux_lem_24212 : intermediateFieldNumberFieldMvpolyDef_21 := by
  intro L _ _ g m w h P Ω _ _ _ hle aux_sym_3753 _
  classical
  let M : IntermediateField L Ω := algebraicClosure L Ω
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed L
  obtain ⟨V, hV⟩ := alg_hom_iff_of_number_field_lem_4 (M := M) w
  have := local_ring_lem_20 V
  obtain ⟨x, hxV, h_step_12512, aux_sym_8602, h_step_45237⟩ := mvpoly_alg_hom_ne_zero_of_number_field_lem_2 w V hV h hle aux_sym_3753
  let h_step_43046 : Fin m → M[X] := fun k =>
    ((P k).map (MvPolynomial.map (algebraMap L M))).map (MvPolynomial.eval x)
  let T : Finset M := Finset.univ.image x ∪ Finset.univ.biUnion fun k => (h_step_43046 k).roots.toFinset
  let S : Finset Ω := T.image (algebraMap M Ω)
  let E : IntermediateField L Ω := IntermediateField.adjoin L (S : Set Ω)
  have h_step_45233 : E ≤ M := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hs
    exact e.2
  have : FiniteDimensional L E := by
    refine IntermediateField.finiteDimensional_adjoin fun s hs => ?_
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hs
    exact (mem_algebraicClosure_iff.1 e.2).isIntegral
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have : FiniteDimensional ℚ E := Module.Finite.trans L E
  have : NumberField E := {}
  let f : E →+* M := (IntermediateField.inclusion h_step_45233).toRingHom
  have hf : ∀ c : L, f (algebraMap L E c) = algebraMap L M c := fun c =>
    (IntermediateField.inclusion h_step_45233).commutes c
  have h_step_51829 : ∀ e ∈ T, algebraMap M Ω e ∈ E := fun e he =>
    IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ he))
  let u₀ : Fin g → E := fun i =>
    ⟨algebraMap M Ω (x i), h_step_51829 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))⟩
  have hfu : ∀ i, f (u₀ i) = x i := fun i => Subtype.ext rfl
  have h_step_2030 : f.comp ((MvPolynomial.eval u₀).comp (MvPolynomial.map (algebraMap L E))) =
      (MvPolynomial.eval x).comp (MvPolynomial.map (algebraMap L M)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [hf]
    · simp [hfu]
  have h_step_15589 : ∀ p : MvPolynomial (Fin g) L,
      f (MvPolynomial.eval u₀ (p.map (algebraMap L E))) =
        MvPolynomial.eval x (p.map (algebraMap L M)) :=
    fun p => RingHom.congr_fun h_step_2030 p
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  set q : L := algebraMap (𝓞 L) L p with hq
  have aux_sym_2439 : q ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hp0
  have aux_sym_1386 : w.valuation L q < 1 := (w.valuation_lt_one_iff_mem p).2 hp
  have hqV : algebraMap L M q⁻¹ ∉ V := by
    rw [hV]
    exact (iff_of_valuation_lem_20 _ aux_sym_2439).1 aux_sym_1386
  obtain ⟨h_step_15634, h_step_5862⟩ := iff_of_number_field_ring_hom_lem_4 f V ⟨algebraMap L E q⁻¹, by
    rw [hf]
    exact hqV⟩
  refine ⟨E, inferInstance, h_step_15634, u₀, ?_, ?_, ?_, ?_⟩
  · intro c
    by_cases hc : c = 0
    · simp [hc]
    have hc' : algebraMap L E c ≠ 0 := (map_ne_zero_iff _ (algebraMap L E).injective).2 hc
    rw [iff_of_valuation_lem_20 _ hc', iff_of_valuation_lem_20 _ hc, ← map_inv₀, h_step_5862,
      hf, hV]
  · intro i
    rw [h_step_5862, hfu]
    exact hxV i
  · have hfe := h_step_15589 h
    have he0 : MvPolynomial.eval u₀ (h.map (algebraMap L E)) ≠ 0 := fun h0 =>
      aux_sym_8602 (by rw [← hfe, h0, map_zero])
    refine le_antisymm ((h_step_5862 _).2 (hfe ▸ h_step_12512)) (not_lt.1 fun hlt => ?_)
    rw [iff_of_valuation_lem_20 _ he0, h_step_5862, map_inv₀, hfe] at hlt
    exact hlt h_step_45237
  · intro k
    have hQ : (((P k).map (MvPolynomial.map (algebraMap L E))).map (MvPolynomial.eval u₀)).map f =
        h_step_43046 k := by
      simp only [h_step_43046, Polynomial.map_map, ← RingHom.comp_assoc, h_step_2030]
    refine Splits.of_splits_map f ?_ ?_
    · rw [hQ]
      exact IsAlgClosed.splits _
    · intro a ha
      rw [hQ] at ha
      have h_step_22780 : a ∈ T := Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Multiset.mem_toFinset.2 ha⟩)
      exact ⟨⟨algebraMap M Ω a, h_step_51829 a h_step_22780⟩, Subtype.ext rfl⟩

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs2417
