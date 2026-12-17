module
public import Proofs.WittVector.WittNumberFieldPlace2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_309
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

private theorem aux_le_lem_1894 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ} (h : k ≤ k') :
    submoduleDef_45 p (fun _ : ν => n) K 1 (k : ℝ) ≤ submoduleDef_45 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  aux_sym_6919.2 fun b hb => (aux_sym_6919.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem aux_le_lem_3350 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) (h : k ≤ k') : aux_sym_8787 p K n k r ≤ aux_sym_8787 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (aux_le_lem_1894 h))

private theorem AuxNs2862.mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : AuxNs2862 p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    AuxNs2862 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_step_8519, h_step_34179, hH⟩ := h
  refine ⟨𝒳, h1.trans (aux_le_lem_1894 hk), h2, fun Q hQ => ?_, H, h_step_8519, h_step_34179,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (aux_le_lem_3350 _ hk) _) (aux_le_lem_1894 hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, aux_le_lem_1894 hk hB, SetLike.le_def.1 (mul_le_mul' (aux_le_lem_3350 _ hk) (aux_le_lem_1894 hk)) hB'⟩

private theorem AuxNs6790.mono {γ α β F : Type} [Field F] [NumberField F] {den : MvPolynomial (γ ⊕ α) ℤ}
    {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ}
    {M : ℤ} (h : AuxNs6790 den num k ρ J c z τ M) (hk : k ≤ k') (aux_sym_5952 : 0 ≤ J) :
    AuxNs6790 den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  aux_sym_3930 := h.aux_sym_3930
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) aux_sym_5952)⟩

theorem aux_lem_21822 : auxDef_3820 := by
  intro aux_sym_8186 aux_sym_4487 bound aux_sym_7389 γ α β σ _ _ _ _ den num e u n k d κ hn hk r hr
  classical
  obtain ⟨aux_sym_10849, h_step_3918, -⟩ := bound γ α den
  choose aux_sym_7762 h_step_13391 _ using fun l => bound γ α (num l)
  obtain ⟨t, ht⟩ := aux_sym_4487 n (aux_sym_10849 + ∑ l, aux_sym_7762 l) hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', hk'⟩ := ht k κ a
  obtain ⟨ρ, hρ, h_step_7688⟩ := aux_sym_7389 γ α β σ den num e u n (max k k') d a a κ E hn r hr
  refine ⟨ρ, hρ, fun F _ _ hd J γ' c z τ M hP hγ hnorm aux_sym_9871 => ?_⟩
  have aux_sym_5952 : 0 < J := pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((aux_sym_8186 F).1.trans hP.discr)) hρ.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := ((aux_sym_8186 F).2 (z l) (z l)).2.2.2.1.trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have aux_sym_6142 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine h_step_7688 F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M (hP.mono (le_max_left _ _) aux_sym_5952.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp h_step_41104 s hden
    have hsum : ∀ l, aux_sym_7762 l ≤ aux_sym_10849 + ∑ l, aux_sym_7762 l := fun l =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_add_left _ _)
    exact (hk' p (aux_sym_1256.aux_sym_7932 p) α β σ (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ'
      (k : ℝ) ((h_step_3918 _ _).trans (Nat.le_add_right _ _)) (fun l => (h_step_13391 l _ _).trans (hsum l)) hden hτ
      (aux_sym_9871 p (lt_of_le_of_lt (le_max_left _ _) hp) h_step_41104 s)).mono (le_max_right _ _)

end aux_sym_5167.V.aux_sym_309
