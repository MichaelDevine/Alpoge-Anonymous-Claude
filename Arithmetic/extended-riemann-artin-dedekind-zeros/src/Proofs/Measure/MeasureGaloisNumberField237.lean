module
public import Proofs.Measure.MeasureGaloisNumberField89
public import Proofs.Galois.GaloisNumberFieldNnreal15
public import Proofs.ZMod.ZmodFinsetCard15
public import Proofs.Measure.MeasurableMeasureGalois7
public import Proofs.Measure.MeasureEventuallyFilterEq6
public import Proofs.Measure.MeasureFilterDistEqZero3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs1851
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.aux_sym_141.AuxNs5544 aux_sym_1069

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : AuxNs3964 L}

section h_step_39255

variable {S : AuxNs6424} {D : Type} [Fintype D] [DecidableEq D]

theorem aux_lem_12565 (X : AuxNs4832 S D) : auxDef_10189 (X.X 0) (aux_sym_352 X.aux_sym_1535 X.V) := by
  intro ω ω' h
  simp only [aux_sym_352, Prod.mk.injEq] at h
  funext c
  simp [AuxNs4832.X, AuxNs4832.aux_sym_7132, AuxNs4832.T, h.1, h.2]

theorem aux_eq_lem_5391 (X : AuxNs4832 S D) {ω ω' : aux_sym_1797} (h_step_51372 : X.aux_sym_1535 ω = X.aux_sym_1535 ω') (hV : X.V ω = X.V ω')
    (hA : X.A ω = X.A ω') : ∀ j, X.T j ω = X.T j ω' ∧ X.aux_sym_7132 j ω = X.aux_sym_7132 j ω' := by
  have h_step_20675 : ∀ j, X.aux_sym_7132 j ω = X.aux_sym_7132 j ω' := by
    intro j
    funext c
    simp only [AuxNs4832.aux_sym_7132, hV, hA]
  intro j
  refine ⟨?_, h_step_20675 j⟩
  induction j with
  | zero =>
    funext c
    simp only [AuxNs4832.T, h_step_51372]
  | succ j ih =>
    funext c
    simp only [AuxNs4832.T, ih, h_step_20675 j]

theorem aux_eq_lem_12861 (X : AuxNs4832 S D) {ω ω' : aux_sym_1797} (h_step_51372 : X.aux_sym_1535 ω = X.aux_sym_1535 ω') (hV : X.V ω = X.V ω')
    (hA : X.A ω = X.A ω') (j : ℕ) : X.X' j ω = X.X' j ω' := by
  obtain ⟨aux_sym_4786, ha0⟩ := aux_eq_lem_5391 X h_step_51372 hV hA j
  obtain ⟨aux_sym_9572, aux_sym_4153⟩ := aux_eq_lem_5391 X h_step_51372 hV hA (j + 1)
  funext c
  simp only [AuxNs4832.X', AuxNs4832.X, aux_sym_4786, ha0, aux_sym_9572, aux_sym_4153]

end h_step_39255

theorem aux_sym_6434 (hH : AuxNs305.expNnrealDef_4 L) : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs1635,
    ∀ j < F.S.r, AuxNs2807 E.w.toExt {auxDef_8770 F j} {F.B, wt F j} := by
  refine ⟨0, fun E _ F j hj => ?_⟩
  let aux_sym_3336 : Fin F.S.r := ⟨j, hj⟩
  let T : aux_sym_1797 → aux_sym_8728 E.w.D F.S.aux_sym_3030 := fun ω => F.X.U ω aux_sym_3336
  let T' : aux_sym_1797 → aux_sym_8728 E.w.D F.S.Ω × aux_sym_8728 E.w.D F.S.aux_sym_2654 × ((i : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N ((i : ℕ) + 1))) ×
      ({i : Fin F.S.r // i ≠ aux_sym_3336} → aux_sym_8728 E.w.D F.S.aux_sym_3030) :=
    fun ω => (F.X.aux_sym_1535 ω, F.X.V ω, F.X.A ω, fun i => F.X.U ω i)
  let e0 := Equiv.piSplitAt aux_sym_3336 (fun _ : Fin F.S.r => aux_sym_8728 E.w.D F.S.aux_sym_3030)
  let e : (aux_sym_8728 E.w.D F.S.Ω × aux_sym_8728 E.w.D F.S.aux_sym_2654 × ((i : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N ((i : ℕ) + 1))) ×
      (Fin F.S.r → aux_sym_8728 E.w.D F.S.aux_sym_3030)) ≃ (aux_sym_8728 E.w.D F.S.aux_sym_3030 × (aux_sym_8728 E.w.D F.S.Ω × aux_sym_8728 E.w.D F.S.aux_sym_2654 ×
      ((i : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N ((i : ℕ) + 1))) × ({i : Fin F.S.r // i ≠ aux_sym_3336} → aux_sym_8728 E.w.D F.S.aux_sym_3030))) :=
    { toFun := fun p => ((e0 p.2.2.2).1, (p.1, p.2.1, p.2.2.1, (e0 p.2.2.2).2))
      invFun := fun p => (p.2.1, p.2.2.1, p.2.2.2.1, e0.symm (p.1, p.2.2.2.2))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hP : AuxNs2909 (aux_sym_352 T T') := aux_sym_1069.aux_lem_17925 F.X.aux_sym_4795 e
  obtain ⟨-, hT', -⟩ := aux_sym_3104.1 hP
  have hU : AuxNs2909 F.X.U := by
    obtain ⟨-, h_step_6601, -⟩ := aux_sym_3104.1 (F.X.aux_sym_4795 : AuxNs2909 (aux_sym_352 F.X.aux_sym_1535 (aux_sym_352 F.X.V (aux_sym_352 F.X.A F.X.U))))
    obtain ⟨-, hAU, -⟩ := aux_sym_3104.1 h_step_6601
    exact (aux_sym_3104.1 hAU).2.1
  have h_step_22528 : ∀ k (hk : k < F.S.r), AuxNs2909 fun ω => F.X.U ω ⟨k, hk⟩ := fun k hk => (aux_iff_lem_1763.1 hU).1 ⟨k, hk⟩
  have h_step_6903 : ∀ k, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m' (F.e k) := fun k =>
    ⟨F.fld_1701.trans F.aux_sym_2600, F.fld_2649, E.g, E.aux_sym_7415, E.fld_2971, AuxNs2764.AuxNs1879.aux_lem_20776 F k⟩
  have hcone := (aux_lem_5172 (X := E.w.W.M.F) T').1
  have hoff : ∀ k, k ≠ j → aux_sym_34 T' (auxDef_8770 F k) := by
    intro k hkj
    by_cases hk : k < F.S.r
    · have h_step_55675 : auxDef_10189 (fun ω => F.X.U ω ⟨k, hk⟩) T' := by
        intro ω ω' h
        have aux_sym_8036 : (⟨k, hk⟩ : Fin F.S.r) ≠ aux_sym_3336 := fun h' => hkj (congrArg Fin.val h')
        exact congrArg (fun p => p.2.2.2 ⟨⟨k, hk⟩, aux_sym_8036⟩) h
      rw [auxDef_8770, dif_pos hk]
      exact aux_sym_34.mono (E.ℛ.fix _ (h_step_6903 k) F.fld_755 (h_step_22528 k hk)) h_step_55675
    · rw [auxDef_8770, dif_neg hk]
      exact hcone.zero
  have hX' : ∀ i : ℕ, auxDef_10189 (F.X.X' i) T' := by
    intro i ω ω' h
    simp only [T', Prod.mk.injEq] at h
    exact aux_eq_lem_12861 F.X h.1 h.2.1 h.2.2.1 i
  have h_step_13495 : aux_sym_34 T' F.finsetDef_305 := by
    refine hcone.aux_sym_4518 fun i _ => hcone.smul _ _ ?_
    exact aux_sym_34.mono (aux_sym_9660 (hT'.1.aux_decl_1006 (hX' i))) (hX' i)
  have aux_sym_3877 : aux_sym_34 T' (aux_sym_4070 F (j + 1)) := hcone.aux_sym_4518 fun i _ => hoff _ (by omega)
  have h_step_54353 : AuxNs2909 (F.X.X 0) := by
    have h0 := F.X.aux_lem_18355 0 (Nat.zero_le _)
    have h1 := (aux_sym_3104.1 (aux_sym_3104.1 h0).2.1).1
    exact (aux_iff_lem_1763.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have h_step_9007 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m (E.aux_sym_8338 F.v) :=
    ⟨F.aux_sym_10919.1, F.aux_sym_10919.2.1, E.g, E.aux_sym_7415, E.fld_2971, F.aux_sym_10919.2.2.2.1⟩
  have hfB : auxDef_10189 (F.X.X 0) T' := by
    intro ω ω' h
    simp only [T', Prod.mk.injEq] at h
    exact aux_lem_12565 F.X ω ω' (by simp only [aux_sym_352, Prod.mk.injEq]; exact ⟨h.1, h.2.1⟩)
  have hB : aux_sym_34 T' F.B := aux_sym_34.mono (E.ℛ.fix (F.X.X 0) h_step_9007 F.aux_sym_10919.2.2.2.2 h_step_54353) hfB
  have hR : aux_sym_34 T (auxDef_8770 F j) := by
    rw [auxDef_8770, dif_pos hj]
    exact E.ℛ.fix _ (h_step_6903 j) F.fld_755 (h_step_22528 j hj)
  refine aux_sym_10207.AuxNs2966.aux_lem_21799 hP ?_ ?_
  · intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact hR
  · intro z hz
    rcases hz with rfl | hz
    · exact hB
    · rw [Set.mem_singleton_iff.1 hz]
      exact hcone.box _ aux_sym_3877 _ (hcone.smul _ _ h_step_13495)

end aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs1851

end
