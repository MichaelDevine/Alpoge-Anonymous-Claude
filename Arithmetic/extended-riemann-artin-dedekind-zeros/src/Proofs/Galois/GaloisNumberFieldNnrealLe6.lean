module

public import Proofs.Galois.GaloisNumberFieldLog6
public import Proofs.Galois.GaloisNumberFieldNnrealLe2
public import Proofs.Measure.MeasureGaloisNumberFieldLe244
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs4135

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_918 : ∀ aux_sym_6518 : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (aux_sym_7739 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q'),
      E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894 →
    ∀ r : ℕ, E.AuxNs421 m r q' → ∀ k : κ, ∃ Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r),
      AuxNs2909 (fun o => (Ê o, (fun k' => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k' o), fun b : {b : ι // b ≠ aux_sym_7739 k} => aux_sym_7894 b.1 o)) ∧
      aux_sym_297 (fun o => Ê o ≠ E.aux_sym_81 r (X k) o) ≤ E.sc.τ / 8 := by
  intro aux_sym_6518
  obtain ⟨c, hc⟩ := AuxNs3964.aux_le_lem_647 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ι κ _ _ _ _ aux_sym_7739 m q q' _ _ X aux_sym_7894 hF r hS k
  obtain ⟨hU, hV⟩ := aux_decl_459 E aux_sym_7739 m q q' X aux_sym_7894 aux_sym_6518 hF
  have hU' : AuxNs2909 (fun o => (aux_sym_7894 (aux_sym_7739 k) o, ((fun k' => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k' o),
      fun b : {b : ι // b ≠ aux_sym_7739 k} => aux_sym_7894 b.1 o))) := by
    have h1 := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hU
      ((Equiv.prodCongr (Equiv.piSplitAt (aux_sym_7739 k) fun _ : ι => aux_sym_8728 E.w.D q') (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))))
    exact h1
  obtain ⟨W, hWU, hW⟩ := hc E hE r q' (aux_sym_7894 (aux_sym_7739 k))
    (fun o => ((fun k' => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k' o), fun b : {b : ι // b ≠ aux_sym_7739 k} => aux_sym_7894 b.1 o)) hU' hS.2.1
  let G : ((κ → aux_sym_8728 E.w.D q) × ({b : ι // b ≠ aux_sym_7739 k} → aux_sym_8728 E.w.D q')) → aux_sym_8728 E.w.D (E.P ^ r) :=
    fun v => zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ r) (aux_sym_1850 (E.w.aux_decl_33 1) (v.1 k))
  let e : aux_sym_8728 E.w.D (E.P ^ r) × ((κ → aux_sym_8728 E.w.D q) × ({b : ι // b ≠ aux_sym_7739 k} → aux_sym_8728 E.w.D q')) ≃
      aux_sym_8728 E.w.D (E.P ^ r) × ((κ → aux_sym_8728 E.w.D q) × ({b : ι // b ≠ aux_sym_7739 k} → aux_sym_8728 E.w.D q')) :=
    { toFun := fun p => (p.1 + G p.2, p.2)
      invFun := fun p => (p.1 - G p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨fun o => W o + E.aux_sym_81 r (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k) o, ?_, ?_⟩
  · exact aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hWU e
  · have hk := (hV k).2.2 r
    have h0 := aux_sym_4249.aux_sym_1256.AuxNs325.aux_sym_9130 fun o => W o ≠ E.aux_sym_81 r (aux_sym_7894 (aux_sym_7739 k)) o
    have hle := aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_2945 (A := fun o => W o + E.aux_sym_81 r (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k) o ≠ E.aux_sym_81 r (X k) o)
      (B := fun o => W o ≠ E.aux_sym_81 r (aux_sym_7894 (aux_sym_7739 k)) o)
      (C := fun o => E.aux_sym_81 r (X k) o ≠ E.aux_sym_81 r (aux_sym_7894 (aux_sym_7739 k)) o + E.aux_sym_81 r (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k) o)
      (fun o hB hC hA => by
        push_neg at hB hC
        exact hA (by rw [hB, hC]))
    linarith

end aux_sym_10207.AuxNs4135

end
