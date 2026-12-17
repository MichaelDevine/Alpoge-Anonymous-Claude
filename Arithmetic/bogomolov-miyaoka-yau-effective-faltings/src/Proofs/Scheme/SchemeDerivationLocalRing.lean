import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



open CategoryTheory AlgebraicGeometry AuxStruct314

def derivationRingHomAlgHomDef_14 {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B]
    [Algebra A k] [Algebra B k] [IsScalarTower A B k] (d : Derivation A B k) :
    B →+* DualNumber k where
  toFun b := TrivSqZeroExt.inl (algebraMap B k b) + TrivSqZeroExt.inr (d b)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' x y := by
    refine TrivSqZeroExt.ext (by simp) ?_
    rw [DualNumber.snd_mul]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, add_zero, zero_add]
    rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def]
    ring
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)

def derivationAlgHomDef_26 {E R k : Type} [Field E] [CommRing R] [Field k] [Algebra E R]
    [Algebra R k] [Algebra E k] [IsScalarTower E R k] (μ : R →ₐ[E] DualNumber k)
    (h : ∀ r, (μ r).fst = algebraMap R k r) : Derivation E R k where
  toFun r := (μ r).snd
  map_add' x y := by simp
  map_smul' c x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change (μ (x * y)).snd = x • (μ y).snd + y • (μ x).snd
    rw [map_mul, DualNumber.snd_mul, h, h, Algebra.smul_def, Algebra.smul_def]
    ring

theorem aux_lem_23761 (G : AuxStruct43) (rank : AuxNs257) (tangent : AuxNs332)
    (aux_sym_6782 : schemeDef_69) (aux_sym_2805 : AuxNs1781) (restrict : AuxNs206)
    (aux_sym_2667 : subalgebraDef_8)
    (aux_sym_2012 : auxDef_7615) (h_step_16247 : auxDef_473) (Φ : AuxStruct314) (E : Type) [Field E]
    [CharZero E] (φ : Φ.aux_sym_2892 E) (z : φ.C.X) : Φ.auxDef_118 (φ.i z) := by
  obtain ⟨χ, hy⟩ := Φ.aux_lem_7012 (φ.i z)
  rw [(aux_sym_2012 Φ).2.2 χ _ hy]
  by_contra hns
  push Not at hns
  have hgen : aux_sym_234 φ.q = φ.i (genericPoint φ.C.X) := (restrict φ.C.X Φ.X φ.i).1
  have h_step_25586 : z ∈ φ.i ⁻¹ᵁ χ.U := hy
  have hgU : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ χ.U :=
    ((genericPoint_spec φ.C.X).mem_open_set_iff (φ.i ⁻¹ᵁ χ.U).isOpen).2 ⟨z, trivial, h_step_25586⟩
  have hq : aux_sym_234 φ.q ∈ χ.U := hgen ▸ hgU
  obtain ⟨h_step_41984, h_step_33295⟩ := h_step_16247 Φ E φ χ.toAuxStruct203
  obtain ⟨t, ρ, hR⟩ := h_step_41984 hq
  obtain ⟨hG, h_step_40528, h_step_6366, hlift⟩ := h_step_33295 t ρ hR
  set aux_sym_7579 := Algebra.adjoin E (Set.range ρ) with h_step_12408
  let k : Type := φ.C.X.residueField z
  have aux_sym_398 : ∃ aux_sym_8264 : aux_sym_5398 z →+* k, ∀ f, aux_sym_8264 f ≠ 0 ↔ AuxNs5534 z f.1 := by
    have aux_sym_10764 : aux_sym_234 (φ.C.X.fromSpecResidueField z) = z := Scheme.fromSpecResidueField_apply _ _
    obtain ⟨ψ, -, hψ⟩ := (aux_sym_2805 φ.C.X k (φ.C.X.fromSpecResidueField z)).1
    have h : aux_sym_5398 z ≤ aux_sym_5398 (aux_sym_234 (φ.C.X.fromSpecResidueField z)) := by rw [aux_sym_10764]
    have hu : ∀ g, AuxNs5534 (aux_sym_234 (φ.C.X.fromSpecResidueField z)) g ↔ AuxNs5534 z g := by
      rw [aux_sym_10764]; simp
    exact ⟨ψ.comp (Subring.inclusion h), fun f => (hψ ⟨f.1, h f.2⟩).trans (hu _)⟩
  obtain ⟨aux_sym_8264, h_step_12049⟩ := aux_sym_398
  have hle : ∀ r ∈ aux_sym_7579, r ∈ aux_sym_5398 z := by
    intro r hr
    have hr' : r ∈ aux_decl_58 (φ.i ⁻¹ᵁ χ.U) := by rw [← h_step_6366]; exact hr
    obtain ⟨h, a, rfl⟩ := hr'
    exact ((aux_sym_6782 φ.C.X).2.2 _ h a z h_step_25586).1
  let ev : aux_sym_7579 →+* k :=
    { toFun := fun r => aux_sym_8264 ⟨r.1, hle r.1 r.2⟩
      map_one' := aux_sym_8264.map_one
      map_mul' := fun x y => aux_sym_8264.map_mul ⟨x.1, hle _ x.2⟩ ⟨y.1, hle _ y.2⟩
      map_zero' := aux_sym_8264.map_zero
      map_add' := fun x y => aux_sym_8264.map_add ⟨x.1, hle _ x.2⟩ ⟨y.1, hle _ y.2⟩ }
  let ρ' : χ.toAuxStruct203.B →+* aux_sym_7579 := ρ.codRestrict aux_sym_7579 (fun a => Algebra.subset_adjoin ⟨a, rfl⟩)
  let iR : Algebra aux_sym_7579 k := ev.toAlgebra
  let h_step_38355 : Algebra E k := (ev.comp (algebraMap E aux_sym_7579)).toAlgebra
  let aux_sym_6562 : Algebra χ.toAuxStruct203.B k := (ev.comp ρ').toAlgebra
  let iA : Algebra χ.toAuxStruct203.A k :=
    ((ev.comp ρ').comp (algebraMap χ.toAuxStruct203.A χ.toAuxStruct203.B)).toAlgebra
  have : IsScalarTower E aux_sym_7579 k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower χ.toAuxStruct203.A χ.toAuxStruct203.B k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h_step_17180 : ∀ b, algebraMap χ.toAuxStruct203.B k (χ.δ b) = 0 := by
    intro b
    have hloc := (aux_sym_6782 Φ.X).2.2 χ.U χ.mem (χ.δ b) _ hy
    obtain ⟨f', aux_sym_6589, -, hu, -⟩ := (restrict φ.C.X Φ.X φ.i).2 z _ hloc.1
    obtain ⟨ψ, hψ, -⟩ := (aux_sym_2805 Φ.X φ.C.field φ.q).1
    obtain ⟨_, h1⟩ := (hψ _ _).1 aux_sym_6589
    obtain ⟨_, h2⟩ := (hψ _ _).1 (hR.2.2 (χ.δ b))
    have hf' : f' = ρ (χ.δ b) := h1.symm.trans h2
    by_contra aux_sym_8036
    apply hns b
    rw [← hloc.2, ← hu, hf']
    exact (h_step_12049 _).1 aux_sym_8036
  have hfst : ∀ x, ρ (algebraMap χ.toAuxStruct203.A χ.toAuxStruct203.B x) = algebraMap E φ.C.field (t x) :=
    fun x => RingHom.congr_fun hG.1 x
  have lift : ∀ d : Derivation χ.toAuxStruct203.A χ.toAuxStruct203.B k, ∃ D : Derivation E aux_sym_7579 k,
      ∀ a, D (ρ' a) = d a := by
    intro d
    obtain ⟨μ, hμ⟩ := hlift (DualNumber k) (derivationRingHomAlgHomDef_14 d) (by
      refine RingHom.ext fun x => TrivSqZeroExt.ext ?_ ?_
      · simp only [RingHom.comp_apply, derivationRingHomAlgHomDef_14, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          add_zero,           TrivSqZeroExt.algebraMap_eq_inl']
        exact congrArg aux_sym_8264 (Subtype.ext (hfst x))
      · simp only [RingHom.comp_apply, derivationRingHomAlgHomDef_14, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          zero_add,           TrivSqZeroExt.algebraMap_eq_inl', Derivation.map_algebraMap])
    have hμf : ∀ r, (μ r).fst = algebraMap aux_sym_7579 k r := by
      rintro ⟨r, hr⟩
      induction hr using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        rw [hμ a]
        simp [derivationRingHomAlgHomDef_14]
        rfl
      | algebraMap r =>
        change (μ (algebraMap E aux_sym_7579 r)).fst = _
        rw [μ.commutes]
        rfl
      | add x y hx hy ihx ihy =>
        change (μ (⟨x, hx⟩ + ⟨y, hy⟩)).fst = algebraMap aux_sym_7579 k (⟨x, hx⟩ + ⟨y, hy⟩)
        rw [map_add, map_add, TrivSqZeroExt.fst_add, ihx, ihy]
      | mul x y hx hy ihx ihy =>
        change (μ (⟨x, hx⟩ * ⟨y, hy⟩)).fst = algebraMap aux_sym_7579 k (⟨x, hx⟩ * ⟨y, hy⟩)
        rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, ihx, ihy]
    refine ⟨derivationAlgHomDef_26 μ hμf, fun a => ?_⟩
    change (μ ⟨ρ a, _⟩).snd = d a
    rw [hμ a]
    simp [derivationRingHomAlgHomDef_14]
  obtain ⟨d, d', u, f, aux_sym_8036⟩ := rank _ _ χ.δ χ.fld_2489 k h_step_17180
  obtain ⟨D, hD⟩ := lift d
  obtain ⟨D', hD'⟩ := lift d'
  have aux_sym_4595 := (G.aux_sym_10598 E φ.C.field (G.aux_sym_9771 E φ.C).1 aux_sym_7579
    (aux_sym_2667 E φ.C _ aux_sym_7579 h_step_40528 h_step_6366)).2
  have := tangent E aux_sym_7579 k aux_sym_4595 D D' (ρ' u) (ρ' f)
  rw [hD, hD', hD, hD'] at this
  exact aux_sym_8036 this

theorem aux_lem_9303 : auxDef_6615 := by
  intro G rank tangent aux_sym_6782 aux_sym_2805 restrict aux_sym_2667 aux_sym_2012 h_step_16247 Φ E _ _ φ
  have key := aux_lem_23761 G rank tangent aux_sym_6782 aux_sym_2805 restrict aux_sym_2667
    aux_sym_2012 h_step_16247 Φ E φ
  refine ⟨key, fun y hy => ?_⟩
  obtain ⟨w, hw, -⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := Φ.π) (g := φ.t) y
      (IsLocalRing.closedPoint E) hy
  have : φ.i (φ.isPullback.isoPullback.inv w) = y := by
    rw [← Scheme.Hom.comp_apply, φ.isPullback.isoPullback_inv_fst, hw]
  exact this ▸ key _

end aux_sym_5167.AuxNs2369.AuxNs409
