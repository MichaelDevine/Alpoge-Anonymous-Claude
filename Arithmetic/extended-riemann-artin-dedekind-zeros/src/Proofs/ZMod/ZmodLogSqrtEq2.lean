module

public import Proofs.Metric.ZmodDistLog6
public import Proofs.Metric.ZmodDistLogMem
public import Proofs.General.Nnreal31
public import Proofs.ZMod.ZmodLogSqrt2
public import Proofs.Finset.NnrealFinsetProdEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs1851

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs200.AuxNs1625.ZmodDistNs

variable {w : aux_sym_9833.AuxNs1686}

theorem eq_of_nnreal_lem_326 {sc : AuxStruct286} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → aux_sym_2427}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (aux_sym_4919 : LogSqrtNnrealStruct w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) :
    ∃ s : AuxStruct23 w sc h η (Sum.elim P (nnrealDef_87 θ K)) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) D R o ε,
      s.y = AuxNs5735.auxDef_6608 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) aux_sym_4919.st.y := by
  refine ⟨{ ζ := fun
              | .inl i => aux_sym_4919.st.ζ (.inr i)
              | .inr i => aux_sym_4919.st.ζ (.inl i)
            good := fun
              | .inl i => aux_sym_4919.st.good (.inr i)
              | .inr i => aux_sym_4919.st.good (.inl i)
            y := AuxNs5735.auxDef_6608 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) aux_sym_4919.st.y
            rat := aux_lem_9576 (AuxNs207.aux_lem_18682 _) aux_sym_4919.st.rat
            aux_sym_3679 := ?_ }, rfl⟩
  intro X hX
  have hX' := aux_lem_24513
    (AuxNs207.aux_lem_18682 (AuxNs5735.auxDef_14168 (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e))) X hX
  have hn := aux_sym_4919.st.aux_sym_3679 _ hX'
  have key := aux_sym_10207.AuxNs259.NnrealFinsetNs2.aux_eq_lem_1052 (Equiv.sumComm σ σ) (fun α => (aux_sym_4919.st.ζ α).toAuxStruct302) _ hX'
  rw [← key] at hn
  refine le_of_eq_of_le ?_ hn
  congr 1
  show AuxStruct302.auxDef_6884 _ X = AuxStruct302.auxDef_6884 _ _
  unfold AuxStruct302.auxDef_6884
  congr 1
  funext k
  rcases k with i | i <;> rfl

theorem zmod_log_le_of_nnreal_lem_2 {sc : AuxStruct286} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → aux_sym_2427}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (aux_sym_4919 : LogSqrtNnrealStruct w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) (N : ℕ) :
    ∃ s : AuxStruct23 w sc h η (Sum.elim P (nnrealDef_87 θ K)) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) D R o ε,
      AuxNs462 s.y S Λ em ∧
      (∀ (Q : σ × Fin N → ℕ) [∀ k, NeZero (Q k)], (∀ k, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ Q k) →
        (∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) → ∀ J : ∀ k, w.AuxNs3805 sc (Q k) (aux_sym_9581 h η P k.1),
          Le AuxNs319.zmodDef_147 (AuxStruct302.aux_decl_151 fun k => (J k).toAuxStruct96.toAuxStruct302) (zmodDef_175 N s.y)
            (δ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ))) ∧
      ∀ ζ : ∀ k : σ × Fin N, ZmodDistLogStruct2 w sc (2 ^ e₃) (aux_sym_9581 h η P k.1), (∀ k, aux_sym_7357.ZmodNnrealStruct (ζ k)) →
        Le (auxDef_8762 (AuxNs319.auxDef_4307 (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
          (zmodDef_175 N s.y) (AuxStruct302.aux_decl_151 fun k => (ζ k).toAuxStruct302) (δ₁ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) := by
  obtain ⟨hk, hu⟩ := AuxNs5735.zmod_log_le_of_nnreal_lem aux_sym_4919 N
  obtain ⟨s, hs⟩ := eq_of_nnreal_lem_326 aux_sym_4919
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [hs]
    exact aux_lem_29905 (AuxNs207.aux_lem_18682 _) aux_sym_4919.mod
  · rw [hs]
    exact hk
  · rw [hs]
    exact hu

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs1851
