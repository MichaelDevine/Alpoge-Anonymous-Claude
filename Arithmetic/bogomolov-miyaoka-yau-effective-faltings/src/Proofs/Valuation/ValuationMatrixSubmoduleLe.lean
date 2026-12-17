import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291
open scoped NNReal Classical Matrix

namespace AuxNs407

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem le_of_submodule_linear_map_lem_3 (V : ValuationSubring F) (φ : aux_sym_5458 F ρ →ₗ[F] F) {S : Set (aux_sym_5458 F ρ)} {M : V.ValueGroup}
    (h : ∀ s ∈ S, V.valuation (φ s) ≤ M) {w : aux_sym_5458 F ρ} (hw : w ∈ Submodule.span V S) : V.valuation (φ w) ≤ M := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (V.valuation.map_add _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    have e : c • x = (c : F) • x := rfl
    rw [e, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hx

theorem mem_of_submodule_lem_16 (V : ValuationSubring F) (κ : Fin ρ → Ω) {S : Set (aux_sym_5458 F ρ)} {T : Submodule V (F × F)}
    (h : ∀ s ∈ S, aux_sym_7793 κ s ∈ T) {w : aux_sym_5458 F ρ} (hw : w ∈ Submodule.span V S) : aux_sym_7793 κ w ∈ T := by
  rw [← aux_eq_lem_9958]
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact T.add_mem hx hy
  | smul c x _ hx =>
    have e : c • x = (c : F) • x := rfl
    rw [e, map_smul]
    exact T.smul_mem c hx

def auxDef_10658 (c : F) (j : Fin ρ) : aux_sym_5458 F ρ →ₗ[F] F where
  toFun g := g.1 j - g.2 * c
  map_add' g g' := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' a g := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem eq_of_finset_lem_207 {d : Finset (AuxNs5020 Ω F ρ)} {s : aux_sym_5458 F ρ} (h : s ∈ (aux_sym_7356 d : Set (aux_sym_5458 F ρ))) : ∃ i ∈ d, i.g = s := by
  simpa [aux_sym_7356] using h

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem aux_lem_22901 {d d' : Finset (AuxNs5020 Ω F ρ)} (hs : d ⊆ d') : (aux_sym_7356 d : Set (aux_sym_5458 F ρ)) ⊆ aux_sym_7356 d' :=
  Finset.coe_subset.2 (Finset.image_subset_image hs)

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem subset_of_finset_lem_9 {d d' : Finset (AuxNs5020 Ω F ρ)} (hs : d ⊆ d') : (aux_sym_4847 d : Set (Fin ρ → Ω)) ⊆ aux_sym_4847 d' :=
  Finset.coe_subset.2 (Finset.image_subset_image hs)

variable {b : Valuation Ω ℝ≥0} {d d' : Finset (AuxNs5020 Ω F ρ)} (hs : d ⊆ d') (hd : ∀ i ∈ d', i ∈ d ∨ AuxNs188 b d i)
include hs hd

theorem aux_eq_lem_8609 {V : ValuationSubring F} (hH : AuxNs1608 b V) : aux_sym_6786 d' V = aux_sym_6786 d V := by
  unfold aux_sym_6786
  exact le_antisymm (Finset.sup_le fun i hi => (hd i hi).elim
    (fun h => Finset.le_sup (f := fun i : AuxNs5020 Ω F ρ => V.valuation i.s) h) fun h => (h.1 V hH).2)
    (Finset.sup_mono hs)

theorem aux_eq_lem_13125 {V : ValuationSubring F} (hH : AuxNs1608 b V) : aux_sym_178 d' V = aux_sym_178 d V := by
  unfold aux_sym_178
  refine le_antisymm (Finset.sup_le fun i hi => (hd i hi).elim
    (fun h => Finset.le_sup (f := fun i : AuxNs5020 Ω F ρ => V.valuation i.g.2) h) fun h => ?_) (Finset.sup_mono hs)
  have := le_of_submodule_linear_map_lem_3 V (LinearMap.snd F (Fin ρ → F) F) (M := d.sup fun i => V.valuation i.g.2)
    (S := aux_sym_7356 d) (fun s hs' => by
      obtain ⟨i', hi', rfl⟩ := eq_of_finset_lem_207 hs'
      exact Finset.le_sup (f := fun i : AuxNs5020 Ω F ρ => V.valuation i.g.2) hi') (h.1 V hH).1
  simpa using this

theorem submodule_eq_lem_41 {V : ValuationSubring F} (hH : AuxNs1608 b V) :
    Submodule.span V (aux_sym_7356 d' : Set (aux_sym_5458 F ρ)) = Submodule.span V (aux_sym_7356 d : Set (aux_sym_5458 F ρ)) := by
  refine le_antisymm (Submodule.span_le.2 fun s hs' => ?_) (Submodule.span_mono (aux_lem_22901 hs))
  obtain ⟨i, hi, rfl⟩ := eq_of_finset_lem_207 hs'
  rcases hd i hi with h | h
  · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h))
  · exact (h.1 V hH).1

theorem submodule_eq_lem_22 : Submodule.span b.integer (aux_sym_4847 d' : Set (Fin ρ → Ω)) = Submodule.span b.integer (aux_sym_4847 d) := by
  refine le_antisymm (Submodule.span_le.2 fun e he => ?_) (Submodule.span_mono (subset_of_finset_lem_9 hs))
  obtain ⟨i, hi, rfl⟩ : ∃ i ∈ d', i.e = e := by simpa [aux_sym_4847] using he
  rcases hd i hi with h | h
  · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h))
  · exact h.2.1

omit hs hd [Field F] [Algebra Ω F] in
theorem mem_of_submodule_lem_119 {U : Submodule b.integer (Fin ρ → Ω)} {v : Fin ρ → Ω} (h : ∀ i ∈ d, i.c • v ∈ U) {c : Ω}
    (hc : b c ≤ d.sup fun i => b i.c) : c • v ∈ U := by
  rcases d.eq_empty_or_nonempty with rfl | aux_sym_8036
  · have : c = 0 := by simpa using hc
    simp [this]
  obtain ⟨i, hi, e⟩ := d.exists_mem_eq_sup aux_sym_8036 fun i => b i.c
  rw [e] at hc
  by_cases h0 : i.c = 0
  · have : c = 0 := by simpa [h0] using hc
    simp [this]
  have hmem : c / i.c ∈ b.integer := by
    rw [Valuation.mem_integer_iff, map_div₀]
    exact div_le_one_of_le₀ hc (by simp)
  have key := U.smul_mem (⟨c / i.c, hmem⟩ : b.integer) (h i hi)
  have e2 : (⟨c / i.c, hmem⟩ : b.integer) • (i.c • v) = c • v := by
    change (c / i.c) • (i.c • v) = c • v
    rw [smul_smul, div_mul_cancel₀ _ h0]
  rwa [e2] at key

theorem aux_eq_lem_76 : aux_decl_65 b d' = aux_decl_65 b d := by
  ext v
  simp only [aux_decl_65, Set.mem_ofPred_eq, submodule_eq_lem_22 hs hd]
  refine ⟨fun h i hi => h i (hs hi), fun h i hi => ?_⟩
  rcases hd i hi with hi' | hD
  · exact h i hi'
  · exact mem_of_submodule_lem_119 h hD.2.2

variable (E : Ext Ω F ρ r) (n : ℕ)

theorem aux_lem_2103 (h : aux_sym_7570 E n d) : aux_sym_7570 E n d' := by
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, hc⟩ := h.base.1
    exact ⟨i, hs hi, hc⟩
  · exact top_unique (h.base.2 ▸ Submodule.span_mono (subset_of_finset_lem_9 hs))
  · have hH : AuxNs1608 b V := fun a _ => hV a
    obtain ⟨h1, h2, h3⟩ := h.sec V hV
    rw [aux_eq_lem_8609 hs hd hH, aux_eq_lem_13125 hs hd hH]
    refine ⟨h1, h2, fun i hi j => ?_⟩
    rcases hd i hi with hi' | hD
    · exact h3 i hi' j
    · have := le_of_submodule_linear_map_lem_3 V (auxDef_10658 (E.aux_sym_260 V j) j) (S := aux_sym_7356 d) (fun s hs' => by
        obtain ⟨i', hi', rfl⟩ := eq_of_finset_lem_207 hs'
        exact h3 i' hi' j) (hD.1 V hH).1
      exact this

theorem aux_lem_21687 (t : Ω) {V : ValuationSubring F} (hH : AuxNs1608 b V) (h : AuxNs3805 t E b d V) : AuxNs3805 t E b d' V := by
  obtain ⟨u, x, σ, hu, hx, hσ, aux_sym_6589, hxV, ⟨p, hp, ⟨c, p₀, hp₀, hpc⟩, w, hw⟩, he⟩ := h
  refine ⟨u, x, σ, hu, hx, hσ, by rw [aux_eq_lem_8609 hs hd hH]; exact aux_sym_6589, hxV,
    ⟨p, by rw [aux_eq_lem_76 hs hd]; exact hp, ⟨c, p₀, subset_of_finset_lem_9 hs hp₀, hpc⟩, w, ?_⟩, he⟩
  rw [submodule_eq_lem_41 hs hd hH, aux_eq_lem_76 hs hd]
  exact hw

theorem aux_lem_5020 {V : ValuationSubring F} (hH : AuxNs1608 b V) (h : submoduleDef_63 E d V) : submoduleDef_63 E d' V := by
  intro i hi
  have hsub : Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • aux_decl_102 E.a E.X.D i''.φ} ≤
      Submodule.span V {ω | ∃ i' ∈ d', ∃ i'' ∈ d', ω = i'.s • aux_decl_102 E.a E.X.D i''.φ} :=
    Submodule.span_mono fun ω hω => by
      obtain ⟨i', hi', i'', hi'', e⟩ := hω
      exact ⟨i', hs hi', i'', hs hi'', e⟩
  rcases hd i hi with hi' | hD
  · exact hsub (h i hi')
  · refine hsub (mem_of_submodule_lem_16 V E.κ (S := aux_sym_7356 d) (fun s hs' => ?_) (hD.1 V hH).1)
    obtain ⟨i', hi', rfl⟩ := eq_of_finset_lem_207 hs'
    exact h i' hi'

theorem aux_lem_24547 (t : Ω) (h : AuxNs781 L t E n b d) : AuxNs781 L t E n b d' where
  adm := aux_lem_2103 hs hd E n h.adm
  aux_sym_3124 V hV := aux_lem_21687 hs hd E t hV (h.aux_sym_3124 V hV)
  log V hV := aux_lem_5020 hs hd E hV (h.log V hV)
  fld_1326 := by rw [aux_eq_lem_76 hs hd]; exact h.fld_1326

theorem aux_lem_20613 {z y : ℝ} (h : matrixDetSubmoduleDef_4 E b d z y) : matrixDetSubmoduleDef_4 E b d' z y := by
  unfold matrixDetSubmoduleDef_4 at h ⊢
  rw [aux_eq_lem_76 hs hd]
  exact h

omit hs hd in
theorem aux_lem_32878 [AuxNs699 Ω F] (hC : AuxNs2638) (y : aux_sym_9762 Ω F) {V : ValuationSubring F}
    (hV : ∀ f, f ∈ V ↔ y.aux_decl_218 0 f ∧ b (y.val f) ≤ 1) : AuxNs1608 b V := by
  intro a ha
  rw [hV, y.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]
  exact ⟨y.aux_sym_1816 hC.fld_124 a, ha⟩

theorem aux_lem_28436 [AuxNs699 Ω F] (hC : AuxNs2638) (t : Ω) {μ : aux_sym_9762 Ω F → ℝ} (h : algHomDef_2 t E b d μ) :
    algHomDef_2 t E b d' μ := fun y V hV => by
  have hH := aux_lem_32878 hC y hV
  rw [aux_eq_lem_8609 hs hd hH, aux_eq_lem_13125 hs hd hH]
  exact h y V hV

theorem aux_lem_254 [AuxNs699 Ω F] (hC : AuxNs2638) (t : Ω) {μ : aux_sym_9762 Ω F → ℝ} {𝒱 : Finset (ValuationSubring F)}
    {z : ℝ} (h : AuxNs20 t E n b d μ 𝒱 z) : AuxNs20 t E n b d' μ 𝒱 z where
  aux_sym_8590 := h.aux_sym_8590
  depth := aux_lem_28436 hs hd E hC t h.depth
  top q hq h0 hV := h.top q hq h0 fun V hV' => (hV V hV').trans (aux_eq_lem_13125 hs hd (h.aux_sym_8590 V hV'))
  twist q hq h0 hV := h.twist q hq h0 fun V hV' => (hV V hV').trans (aux_eq_lem_8609 hs hd (h.aux_sym_8590 V hV'))
  can := h.can

end AuxNs407

theorem aux_sym_9708 : auxDef_2817 := by
  intro k L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE b n d d' y hG hs hd
  obtain ⟨hF, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨AuxNs407.aux_lem_24547 hs hd E n t hF, z, μ, 𝒱, AuxNs407.aux_lem_20613 hs hd E hP,
    AuxNs407.aux_lem_254 hs hd E n k.aux_sym_5632 t hC⟩

end aux_sym_5167.AuxNs6225.AuxNs18
