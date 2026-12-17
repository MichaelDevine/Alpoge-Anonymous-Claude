module
public import Proofs.NumberField.NumberFieldComputableCard2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxStruct12
open aux_sym_5167 aux_sym_4249.AuxNs4096.aux_sym_9450

theorem aux_sym_6652 (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {a b : ℝ} (h : a ≤ b) :
    submoduleDef_45 p dep K ω a ≤ submoduleDef_45 p dep K ω b := by
  intro f hf
  rw [submoduleDef_45, MvPolynomial.mem_restrictSupport_iff] at hf ⊢
  exact fun m hm => (show aux_sym_377 p ω m ≤ a from hf hm).trans h

theorem of_prime_lem_147 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k k' : ℕ} (hk : k ≤ k')
    (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → AuxStruct4 K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ U j := by
  have hk' : (k : ℝ) ≤ k' := Nat.cast_le.2 hk
  have h0 : aux_sym_8787 p K n k r ≤ aux_sym_8787 p K n k' r :=
    Submodule.map_mono (inf_le_inf_left _ (aux_sym_6652 p _ K 1 hk'))
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf_right _ (aux_sym_6652 p _ K 1 hk'))
      (iInf_mono fun f => Submodule.mul_le.2 fun a ha b hb =>
        Submodule.mul_mem_mul (sup_le_sup (sup_le_sup le_rfl h0) ih ha) (aux_sym_6652 p _ K 1 hk' hb)))

theorem aux_lem_16720 {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k k' J₀ Q : ℕ} (hk : 0 < k)
    (h_step_3248 : k ≤ k') (h : wittNumberFieldMvpolyDef_16 d ι κ n s k' J₀ Q) : wittNumberFieldMvpolyDef_16 d ι κ n s k J₀ Q := by
  intro F _ _ hF J z ρ u g τ γ M aux_sym_5952 hD hz hρ hu hM hMk
  have hk' : (k : ℝ) ≤ k' := Nat.cast_le.2 h_step_3248
  have h_step_35628 : 0 ≤ J := le_trans (Nat.cast_nonneg _) aux_sym_5952
  have hinv : 1 / (k' : ℝ) ≤ 1 / k := one_div_le_one_div_of_le (Nat.cast_pos.2 hk) hk'
  obtain ⟨p, hp, σ, h1, h2, h3, h4⟩ := h F hF J z ρ u g τ γ M aux_sym_5952 hD hz
    (fun i => ⟨(hρ i).1.trans h_step_3248, (hρ i).2⟩)
    (fun j hj => ⟨(hu j hj).1.trans h_step_3248, (hu j hj).2.1, (hu j hj).2.2.1,
      le_trans (by linarith) (hu j hj).2.2.2⟩)
    hM (hMk.trans (mul_le_mul_of_nonneg_right hk' h_step_35628))
  exact ⟨p, hp, σ, h1, lt_of_le_of_lt h_step_3248 h2, h3, fun G hG => h4 G (of_prime_lem_147 h_step_3248 _ _ _ _ s hG)⟩

theorem aux_lem_24625 {aux_sym_5464 aux_sym_10515 : ℕ → ℕ} (hM : auxDef_195) (hC : cardListDef aux_sym_5464) (hO : cardDef_132 aux_sym_10515) :
    auxDef_13219 := by
  intro d ι κ _ _ n s k hn hk
  obtain ⟨m, hm⟩ : ∃ m, m = max k (max (Fintype.card ι) (max (Fintype.card κ) (max d (max n s)))) := ⟨_, rfl⟩
  have aux_sym_9143 : k ≤ m := by omega
  have h_step_41127 : Fintype.card ι ≤ m := by omega
  have h_step_24126 : Fintype.card κ ≤ m := by omega
  have hdm : d ≤ m := by omega
  have hnm : n ≤ m := by omega
  have aux_sym_4595 : s ≤ m := by omega
  have hsq : m * m ≤ aux_sym_10515 m := by rw [← sq]; exact hO.1 m
  have h_step_12186 : m ≤ aux_sym_10515 m := le_trans (Nat.le_mul_of_pos_left m (by omega)) hsq
  obtain ⟨𝒯, hT, h⟩ := hC (ι × Fin d) (κ × Fin d) Unit n s (aux_sym_10515 m)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h_step_41127 hdm).trans hsq)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h_step_24126 hdm).trans hsq)
    (by rw [Fintype.card_unit]; omega) hn (hnm.trans h_step_12186) (aux_sym_4595.trans h_step_12186)
  obtain ⟨J₀, Q, hH⟩ := mem_of_list_lem_4 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, aux_lem_16720 hk aux_sym_9143 (hO.2 d ι κ n s m _ _ h_step_41127 h_step_24126 hdm hn hnm aux_sym_4595 (h J₀ Q hH))⟩

end aux_sym_5167.V.AuxStruct12
