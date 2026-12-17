import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs1217

open aux_sym_5167.aux_sym_7962.Field (laurentAlgHomDef_5)

theorem alg_hom_eq_lem_71 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (c : F) (hc : c ≠ 0) :
    W.valuation (algebraMap F K c) = 1 := by
  have hu : IsUnit (⟨algebraMap F K c, hW c⟩ : W) := by
    refine ⟨⟨⟨_, hW c⟩, ⟨_, hW c⁻¹⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change algebraMap F K c * algebraMap F K c⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    · apply Subtype.ext
      change algebraMap F K c⁻¹ * algebraMap F K c = 1
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  exact (W.valuation_eq_one_iff _).mp hu

theorem aux_lem_23087 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c : F) (hc : c ≠ 0)
    (h : W.valuation (s - algebraMap F K c) < 1) : W.valuation s = 1 := by
  have h1 := alg_hom_eq_lem_71 W hW c hc
  have h2 := Valuation.map_add_eq_of_lt_right (v := W.valuation) (x := s - algebraMap F K c)
    (y := algebraMap F K c) (by rwa [h1])
  rwa [sub_add_cancel, h1] at h2

theorem aux_mem_lem_52 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c : F)
    (h : W.valuation (s - algebraMap F K c) < 1) : s ∈ W := by
  have := add_mem ((W.valuation_le_one_iff _).1 h.le) (hW c)
  rwa [sub_add_cancel] at this

theorem aux_eq_lem_10160 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c d : F)
    (hc : W.valuation (s - algebraMap F K c) < 1)
    (hd : W.valuation (s - algebraMap F K d) < 1) : c = d := by
  by_contra aux_sym_8036
  have h := Valuation.map_sub_lt W.valuation hd hc
  have e : s - algebraMap F K d - (s - algebraMap F K c) = algebraMap F K (c - d) := by
    rw [map_sub]; ring
  rw [e, alg_hom_eq_lem_71 W hW _ (sub_ne_zero.mpr aux_sym_8036)] at h
  exact lt_irrefl _ h

theorem alg_hom_lt_lem_10 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s g : K) (a b : F) (ha : a ≠ 0)
    (hs : W.valuation s = 1) (hsa : W.valuation (s - algebraMap F K a) < 1)
    (aux_sym_8090 : W.valuation (s * g - algebraMap F K b) < 1) :
    W.valuation (g - algebraMap F K (b / a)) < 1 := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have ha' : algebraMap F K a ≠ 0 := (map_ne_zero _).mpr ha
  have key : g - algebraMap F K (b / a) = s⁻¹ * ((s * g - algebraMap F K b) -
      algebraMap F K (b / a) * (s - algebraMap F K a)) := by
    rw [map_div₀]; field_simp; ring
  rw [key, map_mul, map_inv₀, hs, inv_one, one_mul]
  refine Valuation.map_sub_lt _ aux_sym_8090 ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le ((W.valuation_le_one_iff _).2 (hW _))).trans_lt hsa

end AuxNs1217

theorem AuxNs1217 : auxDef_7535 := by
  intro hB h_step_49945 hV F _ _ C x j hx
  classical
  obtain ⟨h_step_36822, -, hG, e0, he0⟩ := hB.words' F C
  have h_step_28077 : auxDef_145 F C.field := h_step_36822.1
  have ht : ∃ t, (j t).order = 1 := hx.1
  have hPL := (hB.aux_sym_2113 F C.field C.aux_sym_2928 j hG ht).1
  obtain ⟨aux_sym_3129, hy0, h_step_19493⟩ := hB.aux_sym_4383 F C.field C.aux_sym_2928 j hG ht
  obtain ⟨n, hn, aux_sym_1930⟩ : ∃ n : ℕ, (j aux_sym_3129).order = -(n : ℤ) ∧ 0 < n :=
    ⟨(-(j aux_sym_3129).order).toNat, by omega, by omega⟩
  obtain ⟨aux_sym_6778, -, hA⟩ := h_step_49945 F C.field C.aux_sym_2928 j hG ht aux_sym_3129 n hy0 hn aux_sym_1930
  have h_step_43811 := (hB.aux_sym_2939 F C.field h_step_28077 aux_sym_3129 aux_sym_6778).1.1
  have h_step_54029 := hB.aux_sym_4512 C.field (aux_sym_354 F aux_sym_3129).toSubring h_step_43811.fld_1644 h_step_43811.fraction
  have aux_sym_3131 : Function.Injective j := j.toRingHom.injective
  have mem : ∀ f, Field.laurentAlgHomDef_5 j f → j f ∈ regularOff_2 j :=
    fun f hf => Algebra.subset_adjoin ⟨f, hf, rfl⟩
  have off : ∀ f (a : regularOff_2 j), j f = a.1 → Field.laurentAlgHomDef_5 j f := by
    intro f a h
    obtain ⟨f', hf', h'⟩ := (hPL a.1).1 a.2
    rwa [aux_sym_3131 (h'.trans h.symm)] at hf'
  have hPx : ∀ f, f ∈ (e0 x).1 ↔ 0 ≤ (j f).order := by
    intro f
    rw [hx.2 f, ← he0 x]
    rfl
  have h_step_7886 : aux_sym_3129 ∉ (e0 x).1 := by rw [hPx]; exact not_le.mpr h_step_19493
  have h_step_1793 : ∀ W ∈ aux_sym_7738 F C.field, W ≠ ⊤ := by
    rintro W ⟨-, aux_sym_4620⟩ rfl
    obtain ⟨c, hc⟩ := aux_sym_4620 aux_sym_3129 (ValuationSubring.mem_top _)
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hc
    rcases hc with hc | hc
    · rw [sub_eq_zero] at hc
      rw [hc] at h_step_7886
      exact h_step_7886 ((e0 x).2.1 c)
    · exact hc (ValuationSubring.mem_top _)
  have key : ∀ W : ValuationSubring C.field, (∀ f, Field.laurentAlgHomDef_5 j f → f ∈ W) →
      ∀ g ∈ W, ∃ s, Field.laurentAlgHomDef_5 j s ∧ W.valuation s = 1 ∧ Field.laurentAlgHomDef_5 j (s * g) := by
    intro W hW g hg
    obtain ⟨s, hs, hs1, hsg⟩ :=
      (h_step_54029.2.2 W (fun f hf => hW f ((hA f).1 hf))).1 g hg
    exact ⟨s, (hA s).1 hs, hs1, (hA _).1 hsg⟩
  have aux_sym_1515 : ∀ (y : C.AuxStruct13) (χ : regularOff_2 j →ₐ[F] F), AuxNs1041 j y χ ↔
      ∀ f (hf : Field.laurentAlgHomDef_5 j f),
        (e0 y).1.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1 := by
    intro y χ
    have aux_sym_6589 := (hV F C y.aux_decl_415 (e0 y).1 (he0 y)).1
    constructor
    · intro h f hf
      exact (aux_sym_6589 _).1 (h f ⟨j f, mem f hf⟩ rfl)
    · intro h f a aux_sym_8343
      have hf := off f a aux_sym_8343
      obtain rfl : a = ⟨j f, mem f hf⟩ := Subtype.ext aux_sym_8343.symm
      exact (aux_sym_6589 _).2 (h f hf)
  have aux_sym_4540 : ∀ (y : C.AuxStruct13) (χ χ' : regularOff_2 j →ₐ[F] F),
      AuxNs1041 j y χ → AuxNs1041 j y χ' → χ = χ' := by
    intro y χ χ' h h'
    rw [aux_sym_1515] at h h'
    refine AlgHom.ext fun a => ?_
    obtain ⟨f, hf, aux_sym_8343⟩ := (hPL a.1).1 a.2
    obtain rfl : a = ⟨j f, mem f hf⟩ := Subtype.ext aux_sym_8343.symm
    exact AuxNs1217.aux_eq_lem_10160 _ (e0 y).2.1 f _ _ (h f hf) (h' f hf)
  have aux_sym_8340 : ∀ (W W' : ValuationSubring C.field) (χ : regularOff_2 j →ₐ[F] F),
      (∀ c : F, algebraMap F _ c ∈ W) → (∀ c : F, algebraMap F _ c ∈ W') →
      (∀ f (hf : Field.laurentAlgHomDef_5 j f), W.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1) →
      (∀ f (hf : Field.laurentAlgHomDef_5 j f), W'.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1) →
      W ≤ W' := by
    intro W W' χ hW hW' h h' g hg
    obtain ⟨s, hs, hs1, hsg⟩ :=
      key W (fun f hf => AuxNs1217.aux_mem_lem_52 W hW f _ (h f hf)) g hg
    have ha : χ ⟨j s, mem s hs⟩ ≠ 0 := by
      intro h0
      have := h s hs
      rw [h0, map_zero, sub_zero, hs1] at this
      exact lt_irrefl _ this
    have h_step_28023 := AuxNs1217.aux_lem_23087 W' hW' s _ ha (h' s hs)
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs1
    have h_step_20119 : s * g ∈ W' := AuxNs1217.aux_mem_lem_52 W' hW' _ _ (h' _ hsg)
    rw [← W'.valuation_le_one_iff] at h_step_20119 ⊢
    have e : g = s * g * s⁻¹ := by
      rw [mul_comm s g, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [e, map_mul, map_inv₀, h_step_28023, inv_one, mul_one]
    exact h_step_20119
  let ψ : aux_sym_354 F aux_sym_3129 →ₐ[F] regularOff_2 j :=
    (j.comp (aux_sym_354 F aux_sym_3129).val).codRestrict (regularOff_2 j)
      (fun a => mem a.1 ((hA a.1).1 a.2))
  have h_step_1255 : Function.Bijective ψ := by
    refine ⟨fun a b h => Subtype.ext (aux_sym_3131 (a₁ := a.1) (a₂ := b.1) (congrArg Subtype.val h)),
      fun a => ?_⟩
    obtain ⟨f, hf, aux_sym_8343⟩ := (hPL a.1).1 a.2
    exact ⟨⟨f, (hA f).2 hf⟩, Subtype.ext aux_sym_8343⟩
  let h_step_16487 := AlgEquiv.ofBijective ψ h_step_1255
  have aux_sym_10280 : ∀ y : C.AuxStruct13, y ≠ x → ∃ χ, AuxNs1041 j y χ := by
    intro y hyx
    have h_step_51250 : ∀ c : F, algebraMap F _ c ∈ (e0 y).1 := (e0 y).2.1
    have h_step_34655 := (e0 y).2.2
    have aux_sym_8036 : (e0 y).1 ≠ (e0 x).1 := fun h => hyx (e0.injective (Subtype.ext h))
    have aux_sym_8282 := ((hB.aux_sym_9854 F C.field h_step_28077).2.2.2 (e0 y).1 h_step_51250).1 (h_step_1793 _ (e0 y).2)
    have hnle : ¬ (e0 y).1 ≤ (e0 x).1 :=
      fun h => h_step_1793 _ (e0 x).2 (aux_sym_8282.2.2 _ (lt_of_le_of_ne h aux_sym_8036))
    obtain ⟨z, h_step_52143, hzx⟩ := SetLike.not_le_iff_exists.mp hnle
    have hz : (j z).order < 0 := by rw [hPx] at hzx; exact not_le.mp hzx
    have hsub : ∀ f, Field.laurentAlgHomDef_5 j f → f ∈ (e0 y).1 := fun f hf => hf _ h_step_51250 ⟨z, h_step_52143, hz⟩
    let W := (e0 y).1
    let ι : F →+* W := (algebraMap F C.field).codRestrict W h_step_51250
    let r := IsLocalRing.residue W
    have hbij : Function.Bijective (r.comp ι) := by
      refine ⟨(r.comp ι).injective, fun q => ?_⟩
      obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective q
      obtain ⟨c, hc⟩ := h_step_34655 w.1 w.2
      refine ⟨c, Ideal.Quotient.eq.2 ?_⟩
      rw [W.valuation_lt_one_iff]
      change W.valuation (algebraMap F _ c - w.1) < 1
      rw [Valuation.map_sub_swap]
      exact hc
    let σ := RingEquiv.ofBijective (r.comp ι) hbij
    let ρ : W →+* F := σ.symm.toRingHom.comp r
    have hρ : ∀ w : W, W.valuation (w.1 - algebraMap F _ (ρ w)) < 1 := by
      intro w
      have h1 : r (ι (ρ w)) = r w := σ.apply_symm_apply (r w)
      have h2 := (W.valuation_lt_one_iff _).1 (Ideal.Quotient.eq.1 h1)
      rw [Valuation.map_sub_swap]
      exact h2
    let inc : aux_sym_354 F aux_sym_3129 →+* W :=
      ((aux_sym_354 F aux_sym_3129).val : aux_sym_354 F aux_sym_3129 →+* C.field).codRestrict W
        (fun a => hsub a.1 ((hA a.1).1 a.2))
    let h_step_21777 : regularOff_2 j →+* F := ρ.comp (inc.comp h_step_16487.symm.toAlgHom.toRingHom)
    let χ : regularOff_2 j →ₐ[F] F :=
      { h_step_21777 with
        commutes' := fun c => by
          change ρ (inc (h_step_16487.symm (algebraMap F _ c))) = c
          rw [AlgEquiv.commutes]
          exact σ.symm_apply_apply c }
    refine ⟨χ, (aux_sym_1515 y χ).2 fun f hf => ?_⟩
    have e : h_step_16487.symm ⟨j f, mem f hf⟩ = ⟨f, (hA f).2 hf⟩ := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change W.valuation (f - algebraMap F _ (ρ (inc (h_step_16487.symm ⟨j f, mem f hf⟩)))) < 1
    rw [e]
    exact hρ ⟨f, hsub f hf⟩
  have E2 : ∀ χ : regularOff_2 j →ₐ[F] F, ∃ y : C.AuxStruct13, y ≠ x ∧ AuxNs1041 j y χ := by
    intro χ
    let aux_sym_1569 : aux_sym_354 F aux_sym_3129 →ₐ[F] F := χ.comp ψ
    obtain ⟨B, hAB, h_step_5657⟩ := Ideal.image_subset_nonunits_valuationSubring
      (A := (aux_sym_354 F aux_sym_3129).toSubring) (RingHom.ker (aux_sym_1569 : aux_sym_354 F aux_sym_3129 →+* F))
      (RingHom.ker_ne_top _)
    have h_step_1106 : ∀ c : F, algebraMap F _ c ∈ B :=
      fun c => hAB ((aux_sym_354 F aux_sym_3129).algebraMap_mem c)
    have h_step_42453 : ∀ f (hf : Field.laurentAlgHomDef_5 j f),
        B.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1 := by
      intro f hf
      rw [← ValuationSubring.mem_nonunits_iff]
      refine h_step_5657 ⟨(⟨f, (hA f).2 hf⟩ - algebraMap F (aux_sym_354 F aux_sym_3129) (χ ⟨j f, mem f hf⟩) :
        aux_sym_354 F aux_sym_3129), ?_, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub]
      change aux_sym_1569 ⟨f, _⟩ - aux_sym_1569 (algebraMap F _ _) = 0
      rw [AlgHom.commutes, sub_eq_zero]
      rfl
    have h_step_37131 : ∀ g ∈ B, ∃ c : F, B.valuation (g - algebraMap F _ c) < 1 := by
      intro g hg
      obtain ⟨s, hs, hs1, hsg⟩ :=
        key B (fun f hf => AuxNs1217.aux_mem_lem_52 B h_step_1106 f _ (h_step_42453 f hf)) g hg
      have ha : χ ⟨j s, mem s hs⟩ ≠ 0 := by
        intro h0
        have := h_step_42453 s hs
        rw [h0, map_zero, sub_zero, hs1] at this
        exact lt_irrefl _ this
      exact ⟨_, AuxNs1217.alg_hom_lt_lem_10 B h_step_1106 s g _ _ ha hs1 (h_step_42453 s hs) (h_step_42453 _ hsg)⟩
    let y := e0.symm ⟨B, h_step_1106, h_step_37131⟩
    have hy : (e0 y).1 = B := by simp [y]
    refine ⟨y, fun h => ?_, (aux_sym_1515 y χ).2 (by rw [hy]; exact h_step_42453)⟩
    have : aux_sym_3129 ∈ (e0 x).1 := by
      rw [← h, hy]; exact hAB ((hA aux_sym_3129).2 hy0)
    exact h_step_7886 this
  have aux_sym_9513 : ∀ (y y' : C.AuxStruct13) (χ : regularOff_2 j →ₐ[F] F),
      AuxNs1041 j y χ → AuxNs1041 j y' χ → y = y' := by
    intro y y' χ h h'
    rw [aux_sym_1515] at h h'
    exact e0.injective (Subtype.ext (le_antisymm (aux_sym_8340 _ _ χ (e0 y).2.1 (e0 y').2.1 h h')
      (aux_sym_8340 _ _ χ (e0 y').2.1 (e0 y).2.1 h' h)))
  choose fwd h_step_17912 using fun y : {y : C.AuxStruct13 // y ≠ x} => aux_sym_10280 y.1 y.2
  refine ⟨Equiv.ofBijective fwd ⟨fun a b hab => Subtype.ext
    (aux_sym_9513 _ _ _ (h_step_17912 a) (by rw [hab]; exact h_step_17912 b)), fun χ => ?_⟩,
    fun y χ => ⟨fun h => aux_sym_4540 _ _ _ h (h_step_17912 y), fun h => by rw [h]; exact h_step_17912 y⟩⟩
  obtain ⟨y, hyx, hy⟩ := E2 χ
  exact ⟨⟨y, hyx⟩, aux_sym_4540 _ _ _ (h_step_17912 _) hy⟩

end aux_sym_5167.AuxNs2369
