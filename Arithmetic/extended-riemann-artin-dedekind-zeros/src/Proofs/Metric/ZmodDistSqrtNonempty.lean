module
public import Proofs.General.ExpLogSqrt5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Topology.ZmodFilterDist4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

open Classical

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_nonempty_lem_82 {sc : AuxStruct286} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] (e : σ' ≃ σ) {g : σ → ℤ → ℕ} {q : ℕ} [NeZero q] {D R o ε lo U δ : ℝ}
    (S : AuxStruct309 w sc h η σ g q D R o ε lo U δ) :
    Nonempty (AuxStruct309 w sc h η σ' (fun α => g (e α)) q D R o ε lo U δ) := by
  have hcard : Real.sqrt (Fintype.card σ') = Real.sqrt (Fintype.card σ) := by
    rw [Fintype.card_congr e]
  have hb : AuxNs234 (ZmodFilterNs4.zmodDef_119 e q) := AuxNs207.aux_lem_18682 _
  refine ⟨⟨⟨fun α => S.st.ζ (e α), fun α => S.st.good (e α), aux_sym_254 (ZmodFilterNs4.zmodDef_119 e q) hb S.st.y,
    aux_lem_9576 hb S.st.rat, ?_⟩, ?_⟩⟩
  · intro X hX
    have h2 : (AuxStruct302.aux_decl_151 fun k : σ => (S.st.ζ (e (e.symm k))).toAuxStruct302).Y (fun o => ZmodFilterNs4.zmodDef_119 e q (X o)) =
        (AuxStruct302.aux_decl_151 fun i : σ' => (S.st.ζ (e i)).toAuxStruct302).Y X :=
      NnrealFinsetNs2.aux_eq_lem_1052 e (fun i => (S.st.ζ (e i)).toAuxStruct302) X hX
    have h_step_55675 : (fun k : σ => (S.st.ζ (e (e.symm k))).toAuxStruct302) = fun k => (S.st.ζ k).toAuxStruct302 := by
      funext k
      rw [e.apply_symm_apply]
    rw [h_step_55675] at h2
    have h1 := S.st.aux_sym_3679 (fun o => ZmodFilterNs4.zmodDef_119 e q (X o)) (aux_lem_24513 hb _ hX)
    rw [hcard]
    calc _ = dist (S.st.y.Y fun o => ZmodFilterNs4.zmodDef_119 e q (X o))
          ((AuxStruct302.aux_decl_151 fun k : σ => (S.st.ζ k).toAuxStruct302).Y fun o => ZmodFilterNs4.zmodDef_119 e q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1
  · intro Q' _ hQ aux_sym_5417 J'
    let J : ∀ k : σ, w.AuxNs3805 sc (Q' (e.symm k)) ((aux_sym_2427.aux_decl_583 (g k)).aux_sym_3831 h η) := fun k =>
      cast (congrArg (fun u => w.AuxNs3805 sc (Q' (e.symm k)) ((aux_sym_2427.aux_decl_583 (g u)).aux_sym_3831 h η)) (e.apply_symm_apply k))
        (J' (e.symm k))
    have hL := S.abv (fun k => Q' (e.symm k)) (fun k => hQ (e.symm k)) (fun k => aux_sym_5417 (e.symm k)) J
    have hL2 := ZmodFilterNs4.aux_lem_5657 (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) e) (ZmodFilterNs4.zmodDef_119 e q)
      (act' := zmodDef_292) (fun _ _ => rfl) hL
    rw [← hcard] at hL2
    refine ZmodFilterNs4.aux_lem_15319 (fun A hA => ?_) hL2
    have h_step_55675 : (fun k : σ => (J k).toAuxStruct96.toAuxStruct302) = fun k => (J' (e.symm k)).toAuxStruct96.toAuxStruct302 := by
      funext k
      exact ZmodFilterNs4.aux_eq_lem_842 (a := fun u => aux_sym_2427.aux_decl_583 (g u)) (e.apply_symm_apply k) (J' (e.symm k))
    show (AuxStruct302.aux_decl_151 fun k : σ => (J k).toAuxStruct96.toAuxStruct302).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) e (A o)) = _
    rw [h_step_55675]
    exact NnrealFinsetNs2.aux_eq_lem_1052 e (fun i => (J' i).toAuxStruct96.toAuxStruct302) A hA

def auxDef_6248 {Φ Φ' : Type} (e : Φ' ≃ Φ) (r : ℕ) : Φ' × Fin (r + 1) ≃ Φ × Fin (r + 1) where
  toFun α := (e α.1, α.2)
  invFun α := (e.symm α.1, α.2)
  left_inv α := by simp
  right_inv α := by simp

theorem aux_exists_lem_328 {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ Φ' : Type} [Fintype Φ] [DecidableEq Φ] [Fintype Φ']
    [DecidableEq Φ'] (e : Φ' ≃ Φ) {q q₁ : ℕ} [NeZero q] [NeZero q₁] {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ em : ℝ} (I : AuxNs5245 w sc h η β r Φ q q₁ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ em) :
    ∃ I' : AuxNs5245 w sc h η β r Φ' q q₁ (fun α => h_step_51540 (e α.1, α.2)) k₀ D R o ν lo U δ δ₁ S Λ em,
      ∀ (ζ : ∀ α : Φ × Fin (r + 1), ZmodDistLogStruct2 w sc q ((h_step_51540 α).aux_sym_3831 h η)) (e' : ℝ),
        aux_sym_7087 I.y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) e' →
          aux_sym_7087 I'.y (AuxStruct302.aux_decl_151 fun α : Φ' × Fin (r + 1) => (ζ (e α.1, α.2)).toAuxStruct302) e' := by
  have hcard : Real.sqrt (Fintype.card (Φ' × Fin (r + 1))) = Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := by
    rw [Fintype.card_congr (auxDef_6248 e r)]
  have hb : AuxNs234 (ZmodFilterNs4.zmodDef_119 (auxDef_6248 e r) q) := AuxNs207.aux_lem_18682 _
  refine ⟨⟨fun α j k => I.fld_1735 (e α.1, α.2) j k, fun α j k => I.fld_497 (e α.1, α.2) j k,
    fun α j k hk => I.fld_2099 (e α.1, α.2) j k hk, fun α j k hk => I.fld_1798 (e α.1, α.2) j k hk,
    aux_sym_254 (ZmodFilterNs4.zmodDef_119 (auxDef_6248 e r) q) hb I.y, aux_lem_9576 hb I.rat, ?_, ?_, ?_, aux_lem_29905 hb I.mod,
    I.fld_1934⟩, ?_⟩
  · have h0 : 0 ≤ aux_sym_1607 I.y := by
      unfold aux_sym_1607
      split_ifs
      · exact dist_nonneg
      · exact le_rfl
    unfold aux_sym_1607
    split_ifs with hx
    · exact (aux_eq_lem_14495 I.y _ (aux_lem_24513 hb _ hx.choose_spec)).symm.le.trans I.aux_sym_9458
    · exact h0.trans I.aux_sym_9458
  · intro Q' _ hQ aux_sym_5417 J'
    let J : ∀ k : Φ × Fin (r + 1), w.AuxNs3805 sc (Q' ((auxDef_6248 e r).symm k)) ((h_step_51540 k).aux_sym_3831 h η) := fun k =>
      cast (congrArg (fun u => w.AuxNs3805 sc (Q' ((auxDef_6248 e r).symm k)) ((h_step_51540 u).aux_sym_3831 h η))
        ((auxDef_6248 e r).apply_symm_apply k)) (J' ((auxDef_6248 e r).symm k))
    have hL := I.abv (fun k => Q' ((auxDef_6248 e r).symm k)) (fun k => hQ ((auxDef_6248 e r).symm k))
      (fun k => aux_sym_5417 ((auxDef_6248 e r).symm k)) J
    have hL2 := ZmodFilterNs4.aux_lem_5657 (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) (auxDef_6248 e r))
      (ZmodFilterNs4.zmodDef_119 (auxDef_6248 e r) q) (act' := zmodDef_292) (fun _ _ => rfl) hL
    rw [← hcard] at hL2
    refine ZmodFilterNs4.aux_lem_15319 (fun A hA => ?_) hL2
    have h_step_55675 : (fun k : Φ × Fin (r + 1) => (J k).toAuxStruct96.toAuxStruct302) =
        fun k => (J' ((auxDef_6248 e r).symm k)).toAuxStruct96.toAuxStruct302 := by
      funext k
      exact ZmodFilterNs4.aux_eq_lem_842 (a := h_step_51540) ((auxDef_6248 e r).apply_symm_apply k) (J' ((auxDef_6248 e r).symm k))
    show (AuxStruct302.aux_decl_151 fun k : Φ × Fin (r + 1) => (J k).toAuxStruct96.toAuxStruct302).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) (auxDef_6248 e r) (A o)) = _
    rw [h_step_55675]
    exact NnrealFinsetNs2.aux_eq_lem_1052 (auxDef_6248 e r) (fun i => (J' i).toAuxStruct96.toAuxStruct302) A hA
  · intro h_step_44507 hG'
    have hU := I.upper (fun k => h_step_44507 ((auxDef_6248 e r).symm k)) (fun k => hG' ((auxDef_6248 e r).symm k))
    have aux_sym_3777 := ZmodFilterNs4.aux_lem_5657 (ZmodFilterNs4.zmodDef_119 (auxDef_6248 e r) q) (ZmodFilterNs4.zmodDef_119 (auxDef_6248 e r) q₁)
      (act' := zmodDef_292) (fun _ _ => rfl) hU
    rw [← hcard] at aux_sym_3777
    refine ZmodFilterNs4.aux_lem_3014 (fun X hX => ?_) aux_sym_3777
    exact NnrealFinsetNs2.aux_eq_lem_1052 (auxDef_6248 e r) (fun i => (h_step_44507 i).toAuxStruct302) X hX
  · intro ζ e' hN X hX
    have h2 : (AuxStruct302.aux_decl_151 fun k => (ζ ((auxDef_6248 e r) ((auxDef_6248 e r).symm k))).toAuxStruct302).Y
        (fun o => ZmodFilterNs4.zmodDef_119 (auxDef_6248 e r) q (X o)) =
        (AuxStruct302.aux_decl_151 fun i => (ζ (auxDef_6248 e r i)).toAuxStruct302).Y X :=
      NnrealFinsetNs2.aux_eq_lem_1052 (auxDef_6248 e r) (fun i => (ζ (auxDef_6248 e r i)).toAuxStruct302) X hX
    have h_step_55675 : (fun k => (ζ ((auxDef_6248 e r) ((auxDef_6248 e r).symm k))).toAuxStruct302) =
        fun k => (ζ k).toAuxStruct302 := by
      funext k
      rw [(auxDef_6248 e r).apply_symm_apply]
    rw [h_step_55675] at h2
    have h1 := hN (fun o => ZmodFilterNs4.zmodDef_119 (auxDef_6248 e r) q (X o)) (aux_lem_24513 hb _ hX)
    calc _ = dist (I.y.Y fun o => ZmodFilterNs4.zmodDef_119 (auxDef_6248 e r) q (X o))
          ((AuxStruct302.aux_decl_151 fun k => (ζ k).toAuxStruct302).Y fun o => ZmodFilterNs4.zmodDef_119 (auxDef_6248 e r) q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1

end aux_sym_10207.AuxNs259.AuxNs1498

