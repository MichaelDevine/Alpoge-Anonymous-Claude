module
public import Proofs.Measure.MeasureZmodLog4
public import Proofs.ZMod.ZmodNnrealFinset5
public import Proofs.Measure.MeasureZmodExpMem
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs819

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

open Classical

variable {w : aux_sym_9833.AuxNs1686}

private theorem zmod_bijective_lem_12 {τ : Type} {Q q : τ → ℕ} (d : ∀ i, ZMod (q i)) :
    Function.Bijective fun a : (∀ i, ZMod (Q i)) => zmodDef_292 a d := by
  refine ⟨fun a b hab => funext fun i => ?_, fun b => ⟨fun i => b i - ((d i).val : ZMod (Q i)), ?_⟩⟩
  · have := congrFun hab i
    simpa [zmodDef_292] using this
  · funext i
    simp [zmodDef_292]

theorem sqrt_card_of_zmod_lem_2 {sc : AuxStruct286} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] {N : ℕ}
    {q : σ₁ ⊕ σ₀ → ℕ} [∀ α, NeZero (q α)] {p : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}
    (y : AuxStruct302 w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)))
    (h : aux_sym_7357.AuxNs6750 sc (fun k : (σ₁ ⊕ σ₀) × Fin N => p k.1) y lo U δ)
    {Q₀ : σ₀ → ℕ} [∀ j, NeZero (Q₀ j)] (h_step_38679 : ∀ j, (q (Sum.inr j) : ℝ) * sc.T ^ 10 ≤ Q₀ j)
    (h_step_36513 : ∀ j, lo ≤ Real.log (Q₀ j) ∧ Real.log (Q₀ j) ≤ U) (J₀ : ∀ j, w.AuxNs3805 sc (Q₀ j) (p (Sum.inr j)))
    {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (hQ : ∀ k, (q (Sum.inl k.1) : ℝ) * sc.T ^ 10 ≤ Q k)
    (hQl : ∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) (J : ∀ k, w.AuxNs3805 sc (Q k) (p (Sum.inl k.1))) :
    Le AuxNs200.AuxNs319.zmodDef_147 (AuxStruct302.aux_decl_151 fun k => (J k).toAuxStruct96.toAuxStruct302) y
      (δ * Real.sqrt (Fintype.card ((σ₁ ⊕ σ₀) × Fin N))) := by
  let aux_sym_6353 : (σ₁ ⊕ σ₀) × Fin N → ℕ := fun k => Sum.elim (fun s => Q (s, k.2)) Q₀ k.1
  have hQf : ∀ k, NeZero (aux_sym_6353 k) := fun k => by
    rcases k with ⟨s | j, i⟩
    · exact (inferInstance : NeZero (Q (s, i)))
    · exact (inferInstance : NeZero (Q₀ j))
  let aux_sym_4195 : ∀ k, w.AuxNs3805 sc (aux_sym_6353 k) (p k.1) := fun k =>
    Prod.rec (motive := fun k => w.AuxNs3805 sc (aux_sym_6353 k) (p k.1))
      (fun s i => Sum.rec (motive := fun s => w.AuxNs3805 sc (aux_sym_6353 (s, i)) (p s)) (fun s => J (s, i)) (fun j => J₀ j) s) k
  have h_step_40103 : ∀ k, (q k.1 : ℝ) * sc.T ^ 10 ≤ aux_sym_6353 k := by
    rintro ⟨s | j, i⟩
    · exact hQ (s, i)
    · exact h_step_38679 j
  have h_step_5613 : ∀ k, lo ≤ Real.log (aux_sym_6353 k) ∧ Real.log (aux_sym_6353 k) ≤ U := by
    rintro ⟨s | j, i⟩
    · exact hQl (s, i)
    · exact h_step_36513 j
  have h_step_36575 := h aux_sym_6353 h_step_40103 h_step_5613 aux_sym_4195
  let d : (σ₁ × Fin N) ⊕ (σ₀ × Fin N) ≃ (σ₁ ⊕ σ₀) × Fin N := (Equiv.sumProdDistrib σ₁ σ₀ (Fin N)).symm
  let e := (aux_sym_7357.zmodDef_107 d.symm aux_sym_6353).symm
  have h3 := aux_lem_17874 h_step_36575 e
  have hfst : ∀ (pr : (∀ a, ZMod (aux_sym_6353 (d (Sum.inl a)))) × (∀ b, ZMod (aux_sym_6353 (d (Sum.inr b)))))
      (aux_sym_4684 : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)),
      (e.symm (zmodDef_292 (e pr) aux_sym_4684)).1 = AuxNs200.AuxNs319.zmodDef_147 (Q := Q) pr.1 aux_sym_4684 := by
    intro pr aux_sym_4684
    funext a
    have h1 : e pr (d (Sum.inl a)) = pr.1 a :=
      congrArg (fun z => z.1 a) ((aux_sym_7357.zmodDef_107 d.symm aux_sym_6353).apply_symm_apply pr)
    show e pr (d (Sum.inl a)) + ((aux_sym_4684 (d (Sum.inl a))).val : ZMod (aux_sym_6353 (d (Sum.inl a)))) = _
    rw [h1]
    rfl
  have h4 := aux_lem_14883 (h_step_36240 := fun (B : ∀ a, ZMod (Q a)) (aux_sym_4684 : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)) =>
      AuxNs200.AuxNs319.zmodDef_147 (Q := Q) B aux_sym_4684)
    (fun aux_sym_4684 => zmod_bijective_lem_12 (fun a : σ₁ × Fin N => aux_sym_4684 (Sum.inl a.1, a.2))) hfst h3
  have hn : AuxNs207.aux_sym_7087 (push (aux_sym_254 e (AuxNs207.aux_lem_18682 e) (AuxStruct302.aux_decl_151 fun k => (aux_sym_4195 k).toAuxStruct96.toAuxStruct302)))
      (AuxStruct302.aux_decl_151 fun k => (J k).toAuxStruct96.toAuxStruct302) 0 := by
    intro X hX
    have h_step_27571 : push (aux_sym_254 e (AuxNs207.aux_lem_18682 e) (AuxStruct302.aux_decl_151 fun k => (aux_sym_4195 k).toAuxStruct96.toAuxStruct302)) =
        aux_sym_5838.auxDef_7435 d (AuxStruct302.aux_decl_151 fun k => (aux_sym_4195 k).toAuxStruct96.toAuxStruct302) := by
      unfold aux_sym_5838.auxDef_7435
      congr 1
      exact aux_sym_5838.aux_eq_lem_11970 (aux_sym_5838.aux_eq_lem_3539 d).symm _ _ _
    rw [h_step_27571, aux_sym_5838.eq_of_zmod_lem_100 d (fun k => (aux_sym_4195 k).toAuxStruct96.toAuxStruct302) X hX]
    exact le_of_eq (dist_self _)
  have aux_sym_10106 := aux_lem_9056 h4 hn
  exact aux_lem_29511 aux_sym_10106 (le_of_eq (by ring))

end aux_sym_10207.AuxNs259.AuxNs819
