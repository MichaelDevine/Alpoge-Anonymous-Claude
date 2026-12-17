import Proofs.Finset.FinsetISupProd
noncomputable section
namespace aux_sym_5167.aux_sym_7037
open scoped Classical

namespace AuxNs1565
variable {P : Type} [AuxNs32 P] {V : P → Type}

theorem i_sup_lem (ha : aux_decl_1014) {I : P → Type} {F : ∀ π, AuxNs147 (V π) → I π → ℝ} (hI : AuxNs1384 I)
    (hF : aux_sym_87 (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : aux_sym_87 V fun π τ => ⨆ i, F π τ i := by
  have : ∀ π, Fintype (I π) := fun π => @Fintype.ofFinite _ (hI.1 π)
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := aux_lem_21166 hF
  have hc : aux_sym_25 (fun q : (Σ p : (Σ π, I π), I p.1) => V q.1.1)
      fun q τ => if q.1.2 = q.2 then a q.1 τ else b ⟨q.1.1, q.2⟩ τ := by
    refine aux_sym_25.cases ha (fun q => q.1.2 = q.2) ?_ ?_
    · exact (aux_sym_25.pull ha h₁ (ρ := fun q : {q : (Σ p : (Σ π, I π), I p.1) // q.1.2 = q.2} => q.1.1)
        (aux_lem_14297 fun _ => le_rfl)).congr fun q τ => if_pos q.2
    · exact (aux_sym_25.pull ha h₂ (ρ := fun q : {q : (Σ p : (Σ π, I π), I p.1) // ¬q.1.2 = q.2} =>
        (⟨q.1.1.1, q.1.2⟩ : Σ π, I π)) (aux_lem_14297 fun _ => le_rfl)).congr fun q τ => if_neg q.2
  have hN := aux_sym_25.aux_decl_100 ha (P := Σ π, I π) (I := fun p => I p.1)
    (F := fun p τ j => if p.2 = j then a p τ else b ⟨p.1, j⟩ τ) (hI.comp (AuxNs5212.aux_decl_341 .id')) hc
    fun _ => Finset.univ
  have hN' := aux_sym_25.aux_decl_213 ha (F := fun π τ i => ∏ j ∈ Finset.univ, if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) hI hN
  have hD := aux_sym_25.aux_decl_100 ha (F := fun π τ j => b ⟨π, j⟩ τ) hI h₂ fun _ => Finset.univ
  refine aux_lem_24488 hN' hD (fun π τ => (Finset.prod_pos fun j _ => hb ⟨π, j⟩ τ).ne') fun π τ => ?_
  have hB : 0 < ∏ j, b ⟨π, j⟩ τ := Finset.prod_pos fun j _ => hb ⟨π, j⟩ τ
  have key : ∀ i, (∏ j, if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) = F π τ i * ∏ j, b ⟨π, j⟩ τ := fun i => by
    have aux_sym_1143 : F π τ i = a ⟨π, i⟩ τ / b ⟨π, i⟩ τ := e ⟨π, i⟩ τ
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ)
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => b ⟨π, j⟩ τ) (Finset.mem_univ i), aux_sym_1143, if_pos rfl,
      Finset.prod_congr (f := fun j => if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) (g := fun j => b ⟨π, j⟩ τ) rfl
        fun j hj => if_neg (Finset.ne_of_mem_erase hj).symm,
      ← mul_assoc, div_mul_cancel₀ _ (hb ⟨π, i⟩ τ).ne']
  simp only [key]
  rw [← Real.iSup_mul_of_nonneg hB.le, mul_div_cancel_right₀ _ hB.ne']

theorem i_inf_lem_2 (ha : aux_decl_1014) {I : P → Type} {F : ∀ π, AuxNs147 (V π) → I π → ℝ} (hI : AuxNs1384 I)
    (hF : aux_sym_87 (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : aux_sym_87 V fun π τ => ⨅ i, F π τ i := by
  have : ∀ π, Fintype (I π) := fun π => @Fintype.ofFinite _ (hI.1 π)
  have hP := prod_lem_5 ha hI hF fun _ => Finset.univ
  have hG : aux_sym_87 (fun p : Σ π, I π => V p.1) fun p τ => ∏ j ∈ Finset.univ.erase p.2, F p.1 τ j :=
    prod_lem_5 ha (P := Σ π, I π) (I := fun p => I p.1) (F := fun p τ j => F p.1 τ j) (hI.comp (AuxNs5212.aux_decl_341 .id'))
      (aux_lem_23942 ha hF (ρ := fun q : (Σ p : (Σ π, I π), I p.1) => (⟨q.1.1, q.2⟩ : Σ π, I π))
        (aux_lem_14297 fun _ => le_rfl)) fun p => Finset.univ.erase p.2
  have hS := i_sup_lem ha (F := fun π τ i => ∏ j ∈ Finset.univ.erase i, F π τ j) hI hG
  exact aux_lem_16172 (aux_lem_15800 ha hP (aux_lem_26928 ha hS)) fun π τ =>
    aux_lem_444 (F π τ) fun i => aux_le_lem_7938 hF ⟨π, i⟩ τ

theorem aux_lem_2142 (ha : aux_decl_1014) {f : ∀ π, AuxNs147 (V π) → ℝ} (p : P → Prop)
    (h₁ : aux_sym_87 (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : aux_sym_87 (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : aux_sym_87 V f := by
  obtain ⟨a₁, b₁, n₁, d₁, hb₁, e₁⟩ := aux_lem_21166 h₁
  obtain ⟨a₂, b₂, n₂, d₂, hb₂, e₂⟩ := aux_lem_21166 h₂
  refine aux_lem_24488 (a := fun π τ => if h : p π then a₁ ⟨π, h⟩ τ else a₂ ⟨π, h⟩ τ)
    (b := fun π τ => if h : p π then b₁ ⟨π, h⟩ τ else b₂ ⟨π, h⟩ τ)
    (aux_sym_25.cases ha p (n₁.congr fun π τ => dif_pos π.2) (n₂.congr fun π τ => dif_neg π.2))
    (aux_sym_25.cases ha p (d₁.congr fun π τ => dif_pos π.2) (d₂.congr fun π τ => dif_neg π.2)) (fun π τ => ?_)
    fun π τ => ?_
  · by_cases h : p π
    · rw [dif_pos h]
      exact (hb₁ ⟨π, h⟩ τ).ne'
    · rw [dif_neg h]
      exact (hb₂ ⟨π, h⟩ τ).ne'
  · by_cases h : p π
    · rw [dif_pos h, dif_pos h]
      exact e₁ ⟨π, h⟩ τ
    · rw [dif_neg h, dif_neg h]
      exact e₂ ⟨π, h⟩ τ

end AuxNs1565

open AuxNs1565 in
theorem aux_sym_8580 : auxDef_5689 := by
  intro ha
  refine
    { pull := fun h t => aux_lem_23942 ha h t
      atom := fun hf => aux_lem_24488 (aux_sym_25.aux_sym_299 ha hf) (aux_sym_25.aux_sym_299 ha ha.one) (fun π τ => by simp) fun π τ => by simp
      zero := aux_lem_24488 (aux_sym_25.aux_sym_299 ha ha.zero) (aux_sym_25.aux_sym_299 ha ha.one) (fun π τ => by simp) fun π τ => by simp
      one := aux_lem_24488 (aux_sym_25.aux_sym_299 ha ha.one) (aux_sym_25.aux_sym_299 ha ha.one) (fun π τ => by simp) fun π τ => by simp
      mul := fun hf hg => aux_lem_15800 ha hf hg
      inv := fun hf => aux_lem_26928 ha hf
      pow := ?_
      max := fun hf hg => aux_lem_9720 ha hf hg
      elim := ?_
      many := ?_ }
  · intro P _ V f n hf hn
    refine aux_lem_16172 (prod_lem_5 ha (I := fun π => Fin (n π)) (F := fun π τ _ => f π τ) (AuxNs1384.fin hn)
      (aux_lem_23942 ha hf (AuxNs5212.aux_decl_341 .id')) fun _ => Finset.univ) fun π τ => ?_
    show _ = ∏ _i : Fin (n π), f π τ
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro P _ V I J f j hI aux_sym_5952
    refine aux_lem_2142 ha (fun π => ∃ a, j π = .inl a) ?_ ?_
    · refine aux_lem_16172 (hI _ Subtype.val (AuxNs5212.val .id') fun π => Classical.choose π.2) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec π.2)
    · refine aux_lem_16172 (aux_sym_5952 _ Subtype.val (AuxNs5212.val .id') fun π => Classical.choose (aux_lem_332 _ π.2))
        fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec (aux_lem_332 _ π.2))
  · intro P _ V I f hI hf
    have hF := hf (Σ π, I π) Sigma.fst (AuxNs5212.aux_decl_341 .id') Sigma.snd
    exact ⟨i_sup_lem ha hI hF, i_inf_lem_2 ha hI hF, fun s => prod_lem_5 ha hI hF s⟩

end aux_sym_5167.aux_sym_7037
