module
public import Proofs.General.AuxDefs20

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Filter Dual

variable {F E Ω Ω' : Type} [Field F] [Field E] [Field Ω] [Field Ω'] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 E]
  [Algebra aux_sym_7787 Ω] [Algebra aux_sym_7787 Ω']

private theorem lin_indep_sum_iff_of_alg_hom_lem_2 {a : F →ₐ[aux_sym_7787] Ω} {b : E →ₐ[aux_sym_7787] Ω} : AuxNs412 a b ↔ ∀ (n : ℕ) (x : Fin n → F),
    LinearIndependent aux_sym_7787 x → ∀ y : Fin n → E, ∑ i, b (y i) * a (x i) = 0 → ∀ i, y i = 0 :=
  forall₃_congr fun _ _ _ => letI := (b : E →+* Ω).toAlgebra; Fintype.linearIndependent_iff

private theorem of_alg_hom_lem_84 {F' E' : Type} [Field F'] [Field E'] [Algebra aux_sym_7787 F'] [Algebra aux_sym_7787 E']
    {a : F →ₐ[aux_sym_7787] Ω} {b : E →ₐ[aux_sym_7787] Ω} (h : AuxNs412 a b) (k : F' →ₐ[aux_sym_7787] F) (k' : E' →ₐ[aux_sym_7787] E) :
    AuxNs412 (a.comp k) (b.comp k') := by
  refine lin_indep_sum_iff_of_alg_hom_lem_2.2 fun n x hx y e i => ?_
  have := lin_indep_sum_iff_of_alg_hom_lem_2.1 h n (k ∘ x) (hx.map' k.toLinearMap (LinearMap.ker_eq_bot.2 k.injective)) (k' ∘ y)
    (by simpa using e) i
  simpa using this

private theorem of_alg_hom_lem_4 {a : F →ₐ[aux_sym_7787] Ω} {b : E →ₐ[aux_sym_7787] Ω} (l : Ω →ₐ[aux_sym_7787] Ω')
    (h : AuxNs412 (l.comp a) (l.comp b)) : AuxNs412 a b :=
  lin_indep_sum_iff_of_alg_hom_lem_2.2 fun n x hx y e => lin_indep_sum_iff_of_alg_hom_lem_2.1 h n x hx y (by simpa using congrArg l e)

private theorem of_complex_lem_62 [Algebra aux_sym_7787 ℂ] {ev : Bool → E →ₐ[aux_sym_7787] ℂ}
    (h : AuxNs348 (E := fun _ => E) ev) : AuxNs412 (ev false) (ev true) := by
  refine lin_indep_sum_iff_of_alg_hom_lem_2.2 fun n x hx y e i => ?_
  have mem : ∀ c, ev true c ∈ IntermediateField.adjoin aux_sym_7787 (⋃ (j' : Bool) (_ : j' ≠ false), Set.range (ev j')) :=
    fun c => IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨true, by decide, c, rfl⟩)
  have h0 := Fintype.linearIndependent_iff.1 (h false n x hx) (fun i => ⟨ev true (y i), mem _⟩)
    (by simpa [Algebra.smul_def] using e) i
  have h1 : ev true (y i) = 0 := congrArg Subtype.val h0
  simpa using h1

private theorem eq_of_ring_hom_alg_hom_lem_49 {K L : Type} [Field K] [Field L] [Algebra K L] {a : K →+* aux_sym_7787} {ψ : L →+* F}
    (h : AuxNs3603 a ψ) {b c : F →ₐ[aux_sym_7787] Ω} (e : (b : F →+* Ω).comp ψ = (c : F →+* Ω).comp ψ) : b = c := by
  refine AlgHom.coe_ringHom_injective (RingHom.eq_of_eqOn_of_field_closure_eq_top h.2.2 ?_)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact (b.commutes x).trans (c.commutes x).symm
  · exact RingHom.congr_fun e x

private theorem intermediate_field_complex_eq_lem_2 [Algebra aux_sym_7787 ℂ] (S : Set ℂ) :
    IntermediateField.adjoin aux_sym_7787 (((↑) : IntermediateField.adjoin aux_sym_7787 S → ℂ) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective (IntermediateField.adjoin aux_sym_7787 S)
  have h_step_5657 : ((↑) : IntermediateField.adjoin aux_sym_7787 S → ℂ) '' (((↑) : IntermediateField.adjoin aux_sym_7787 S → ℂ) ⁻¹' S) =
      S := by
    ext c
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact hφ
    · intro hc
      exact ⟨⟨c, IntermediateField.subset_adjoin _ _ hc⟩, hc, rfl⟩
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, h_step_5657]

private def aux_sym_4519 (g : ℕ) : (Bool → Fin g → ℂ) ≃ₜ (Bool → Fin g → ℂ) where
  toFun v b := bif b then v true else v false + v true
  invFun v b := bif b then v true else v false - v true
  left_inv v := funext fun b => by cases b <;> simp
  right_inv v := funext fun b => by cases b <;> simp
  continuous_toFun := continuous_pi fun b => by
    cases b
    · exact (continuous_apply false).add (continuous_apply true)
    · exact continuous_apply true
  continuous_invFun := continuous_pi fun b => by
    cases b
    · exact (continuous_apply false).sub (continuous_apply true)
    · exact continuous_apply true

attribute [local irreducible] auxDef_6025 AuxNs6036.schemeRingHomDef_20 in
public theorem aux_lem_22361 : auxDef_2426 := by
  intro hF h_step_50477 hPL h_step_36126 _ g M hM τ hEven hAlg E _ _ x hx K F _ _ _ _ A a u ψ j hg hB
  have h_step_50758 := hF.aux_sym_9954
  obtain ⟨h_step_7328, h_step_23409⟩ := hF.aux_sym_7162 g M hM τ hEven hAlg E x hx
  haveI : Countable E := h_step_7328
  haveI : Countable F := Function.Injective.countable (j : F →+* E).injective
  have aux_sym_446 := hB.closure
  have up : ∀ {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (b : F →ₐ[aux_sym_7787] Ω),
      ((b : F →+* Ω).comp ψ).comp (algebraMap K _) = (algebraMap aux_sym_7787 Ω).comp a := fun b => by
    rw [RingHom.comp_assoc, aux_sym_446.1, ← RingHom.comp_assoc, b.comp_algebraMap]
  have base : ∀ {Ω Ω' : Type} [Field Ω] [Algebra aux_sym_7787 Ω] [Field Ω'] [Algebra aux_sym_7787 Ω'] (l : Ω →ₐ[aux_sym_7787] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap aux_sym_7787 Ω).comp a) = (algebraMap aux_sym_7787 Ω').comp a := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  choose pt aux_sym_2202 uniq using fun (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (b : F →ₐ[aux_sym_7787] Ω) => (hPL K Ω A _).1 _ (up b)
  have map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra aux_sym_7787 Ω] [Field Ω'] [Algebra aux_sym_7787 Ω'] (l : Ω →ₐ[aux_sym_7787] Ω')
      (b : F →ₐ[aux_sym_7787] Ω), A.schemeRingHomDef_20 (l : Ω →+* Ω') (base l) (pt Ω b) = pt Ω' (l.comp b) := fun l b =>
    uniq _ _ _ (((hPL K _ A _).2.2.2 _ _ _ (base l)).2 _ _ (aux_sym_2202 _ b))
  have inj : ∀ {Ω Ω' : Type} [Field Ω] [Algebra aux_sym_7787 Ω] [Field Ω'] [Algebra aux_sym_7787 Ω'] (l : Ω →ₐ[aux_sym_7787] Ω'),
      Function.Injective (A.schemeRingHomDef_20 (l : Ω →+* Ω') (base l)) := fun l => ((hPL K _ A _).2.2.2 _ _ _ (base l)).1
  have h_step_3144 : ∀ {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (b c : F →ₐ[aux_sym_7787] Ω), pt Ω b = pt Ω c → b = c :=
    fun b c e => eq_of_ring_hom_alg_hom_lem_49 aux_sym_446 (((hPL K _ A _).2.1 _ _ (aux_sym_2202 _ c)).2 _ (by have := aux_sym_2202 _ b; rwa [e] at this))
  have val : ∀ z (ev : E →ₐ[aux_sym_7787] ℂ), AuxNs1041 τ x z ev → u z = pt ℂ (ev.comp j) := fun z ev aux_sym_6589 =>
    uniq _ _ _ (hB.point z ev aux_sym_6589)
  have h_step_50287 : ∀ (σ : ℂ ≃ₐ[aux_sym_7787] ℂ) (b : F →ₐ[aux_sym_7787] ℂ), (∀ y, σ (b y) = b y) →
      A.schemeRingHomDef_20 ((σ : ℂ →ₐ[aux_sym_7787] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[aux_sym_7787] ℂ)) (pt ℂ b) = pt ℂ b := fun σ b h => by
    rw [map, show (σ : ℂ →ₐ[aux_sym_7787] ℂ).comp b = b from AlgHom.ext h]
  have h_step_6003 : ∀ (σ : ℂ ≃ₐ[aux_sym_7787] ℂ) (b : F →ₐ[aux_sym_7787] ℂ),
      A.schemeRingHomDef_20 ((σ : ℂ →ₐ[aux_sym_7787] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[aux_sym_7787] ℂ)) (pt ℂ b) = pt ℂ b →
        ∀ y, σ (b y) = b y := fun σ b h y => by
    rw [map] at h
    exact DFunLike.congr_fun (h_step_3144 _ _ h) y
  have h_step_32359 : ∀ᶠ z in residual (Fin g → ℂ), ∃ ev : E →ₐ[aux_sym_7787] ℂ, AuxNs1041 τ x z ev := by
    rw [← (Homeomorph.funUnique Unit (Fin g → ℂ)).residual_map_eq]
    exact Filter.eventually_map.2 ((h_step_23409 Unit).mono fun z ⟨ev, aux_sym_6589, _⟩ => ⟨ev (), aux_sym_6589 ()⟩)
  refine ⟨?_, ?_⟩
  ·
    have h_step_15321 : ∀ᶠ z in residual (Bool → Fin g → ℂ), ∃ ev : Bool → E →ₐ[aux_sym_7787] ℂ,
        (∀ b, AuxNs1041 τ x (aux_sym_4519 g z b) (ev b)) ∧ AuxNs348 (E := fun _ => E) ev := by
      have h := h_step_23409 Bool
      rw [← (aux_sym_4519 g).residual_map_eq] at h
      exact Filter.eventually_map.1 h
    obtain ⟨z, ⟨ev, aux_sym_6589, hi⟩, ⟨aux_sym_6025, hv', hi'⟩⟩ := (dense_of_mem_residual ((h_step_23409 Bool).and h_step_15321)).nonempty
    have aux_sym_398 : aux_sym_6025 true = ev true :=
      (hF.aux_sym_2805 g M hM τ hEven hAlg E x hx (z true) (ev true) (aux_sym_6589 true)).1 _ (hv' true)
    set e₁ : F →ₐ[aux_sym_7787] ℂ := (ev false).comp j
    set e₂ : F →ₐ[aux_sym_7787] ℂ := (ev true).comp j
    set e₃ : F →ₐ[aux_sym_7787] ℂ := (aux_sym_6025 false).comp j
    have d₁₂ : AuxNs412 e₁ e₂ := of_alg_hom_lem_84 (of_complex_lem_62 hi) j j
    have d₃₂ : AuxNs412 e₃ e₂ := by
      have := of_alg_hom_lem_84 (of_complex_lem_62 hi') j j
      rwa [aux_sym_398] at this
    have u₁ : u (z false) = pt ℂ e₁ := val _ _ (aux_sym_6589 false)
    have aux_sym_2424 : u (z true) = pt ℂ e₂ := val _ _ (aux_sym_6589 true)
    have u₃ : u (z false + z true) = pt ℂ e₃ := val _ _ (hv' false)
    set S : Set ℂ := Set.range e₁ ∪ Set.range e₂
    set Φ : IntermediateField aux_sym_7787 ℂ := IntermediateField.adjoin aux_sym_7787 S
    have m₁ : ∀ y, e₁ y ∈ Φ := fun y => IntermediateField.subset_adjoin _ _ (Or.inl ⟨y, rfl⟩)
    have m₂ : ∀ y, e₂ y ∈ Φ := fun y => IntermediateField.subset_adjoin _ _ (Or.inr ⟨y, rfl⟩)
    haveI : Countable Φ := by
      haveI : Countable aux_sym_7787 := Cardinal.mk_le_aleph0_iff.1
        ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ aux_sym_7787).trans (sup_le Cardinal.mk_le_aleph0 le_rfl))
      haveI : Countable S := ((Set.countable_range e₁).union (Set.countable_range e₂)).to_subtype
      exact Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le aux_sym_7787 S).trans
        (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
    have m₃ : ∀ y, e₃ y ∈ Φ := fun y => by
      obtain ⟨φ, hφ⟩ := (h_step_50758 Φ Φ.val).1 (e₃ y) fun σ hσ => by
        have f₁ := h_step_50287 σ e₁ fun y => hσ ⟨_, m₁ y⟩
        have f₂ := h_step_50287 σ e₂ fun y => hσ ⟨_, m₂ y⟩
        rw [← u₁] at f₁
        rw [← aux_sym_2424] at f₂
        have f₃ : A.schemeRingHomDef_20 ((σ : ℂ →ₐ[aux_sym_7787] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[aux_sym_7787] ℂ)) (pt ℂ e₃) = pt ℂ e₃ := by
          rw [← u₃, map_add, map_add, f₁, f₂]
        exact h_step_6003 σ e₃ f₃ y
      rw [← hφ]
      exact φ.2
    let i₁ : F →ₐ[aux_sym_7787] Φ := e₁.codRestrict Φ.toSubalgebra m₁
    let i₂ : F →ₐ[aux_sym_7787] Φ := e₂.codRestrict Φ.toSubalgebra m₂
    let μ : F →ₐ[aux_sym_7787] Φ := e₃.codRestrict Φ.toSubalgebra m₃
    have c₁ : Φ.val.comp i₁ = e₁ := AlgHom.ext fun _ => rfl
    have c₂ : Φ.val.comp i₂ = e₂ := AlgHom.ext fun _ => rfl
    have c₃ : Φ.val.comp μ = e₃ := AlgHom.ext fun _ => rfl
    have top : IntermediateField.adjoin aux_sym_7787 (Set.range i₁ ∪ Set.range i₂) = ⊤ := by
      refine eq_top_iff.2 ((intermediate_field_complex_eq_lem_2 S).symm.le.trans (IntermediateField.adjoin.mono _ _ _ ?_))
      rintro φ (⟨y, hy⟩ | ⟨y, hy⟩)
      · exact Or.inl ⟨y, Subtype.ext hy⟩
      · exact Or.inr ⟨y, Subtype.ext hy⟩
    have aux_sym_10781 : AuxNs412 i₁ i₂ := of_alg_hom_lem_4 Φ.val (by rw [c₁, c₂]; exact d₁₂)
    have aux_sym_8200 : ringHomAlgHomDef_68 i₁ i₂ := (((h_step_50477 F F).2 Φ i₁ i₂).2.1).2 ⟨aux_sym_10781, top⟩
    have h_step_1154 : AuxNs412 μ i₂ := of_alg_hom_lem_4 Φ.val (by rw [c₃, c₂]; exact d₃₂)
    have hsum : pt Φ i₁ + pt Φ i₂ = pt Φ μ := inj Φ.val (by
      rw [map_add, map, map, map, c₁, c₂, c₃, ← u₁, ← aux_sym_2424, ← u₃, map_add])
    obtain ⟨Ψ, _, _, k₁, k₂, φ', x', hk, hsr⟩ := h_step_36126 g M hM τ hEven hAlg E x hx hg
    obtain ⟨b⟩ := hB.back
    have aux_sym_6987 : AuxNs412 k₁ k₂ := ((((h_step_50477 E E).2 Ψ k₁ k₂).2.1).1 hk).1
    obtain ⟨l, -, -⟩ := ((h_step_50477 E E).2 Φ (i₁.comp b) (i₂.comp b)).2.2 Ψ k₁ k₂ hk (of_alg_hom_lem_84 aux_sym_10781 b b)
    obtain ⟨l', -, -⟩ := ((h_step_50477 F F).2 Ψ (k₁.comp j) (k₂.comp j)).2.2 Φ i₁ i₂ aux_sym_8200 (of_alg_hom_lem_84 aux_sym_6987 j j)
    refine ⟨Φ, inferInstance, inferInstance, i₁, i₂, μ, pt Φ i₁, pt Φ i₂, l φ', l ∘ x', aux_sym_8200, h_step_1154, aux_sym_2202 Φ i₁,
      aux_sym_2202 Φ i₂, ?_, hF.aux_sym_3355 Ψ Φ l l' (g + g) φ' x' hsr⟩
    rw [hsum]
    exact aux_sym_2202 Φ μ
  ·
    have h_step_9291 : ∀ᶠ z in residual (Fin g → ℂ), ∃ ev : E →ₐ[aux_sym_7787] ℂ, AuxNs1041 τ x (-z) ev := by
      have h := h_step_32359
      rw [← (Homeomorph.neg (Fin g → ℂ)).residual_map_eq] at h
      exact (Filter.eventually_map.1 h).mono fun z hz => hz
    obtain ⟨z, ⟨h_step_44703, hv₁⟩, ⟨h_step_48971, hv₂⟩⟩ := (dense_of_mem_residual (h_step_32359.and h_step_9291)).nonempty
    set e : F →ₐ[aux_sym_7787] ℂ := h_step_44703.comp j
    set e' : F →ₐ[aux_sym_7787] ℂ := h_step_48971.comp j
    have hu₁ : u z = pt ℂ e := val _ _ hv₁
    have hu₂ : u (-z) = pt ℂ e' := val _ _ hv₂
    have hinj : Function.Injective e := (e : F →+* ℂ).injective
    have hrange : ∀ y, e' y ∈ e.range := fun y => (AlgHom.mem_range e).2 ((h_step_50758 F e).1 (e' y) fun σ hσ => by
      have h1 := h_step_50287 σ e hσ
      rw [← hu₁] at h1
      have h2 : A.schemeRingHomDef_20 ((σ : ℂ →ₐ[aux_sym_7787] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[aux_sym_7787] ℂ)) (pt ℂ e') = pt ℂ e' := by
        rw [← hu₂, map_neg, map_neg, h1]
      exact h_step_6003 σ e' h2 y)
    let ι : F →ₐ[aux_sym_7787] F := (AlgEquiv.ofInjective e hinj).symm.toAlgHom.comp (e'.codRestrict e.range hrange)
    have hι : e.comp ι = e' := AlgHom.ext fun y => by
      rw [AlgHom.comp_apply, ← AlgEquiv.ofInjective_apply e hinj (ι y)]
      show ((AlgEquiv.ofInjective e hinj) ((AlgEquiv.ofInjective e hinj).symm ⟨e' y, hrange y⟩) : ℂ) = e' y
      rw [AlgEquiv.apply_symm_apply]
    have hneg : pt F ι = -pt F (AlgHom.id aux_sym_7787 F) := inj e (by
      rw [map, map_neg, map, hι, AlgHom.comp_id, ← hu₁, ← hu₂, map_neg])
    refine ⟨ι, pt F (AlgHom.id aux_sym_7787 F), aux_sym_2202 F (AlgHom.id aux_sym_7787 F), ?_⟩
    rw [← hneg]
    exact aux_sym_2202 F ι

end aux_sym_5167.aux_sym_6953.AuxNs4104
