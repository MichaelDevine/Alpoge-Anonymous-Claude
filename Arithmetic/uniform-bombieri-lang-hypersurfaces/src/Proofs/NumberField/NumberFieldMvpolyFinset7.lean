module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly33
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs47
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.AuxNs1934
open Fintype (card)

private theorem aux_sym_6714 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : aux_sym_388 e P) :
    aux_sym_388 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨P, hP, hb, hz⟩ := ht
  exact ⟨P, hP, aux_sym_6714 h hb, hz⟩

private theorem aux_sym_5700 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_sym_7553 {X : AuxStruct121} {g g' : ℕ} (h : g ≤ g') (hX : X.AuxNs32 g) : X.AuxNs32 g' := by
  have hX' : AuxNs302 g X.toAuxStruct16 X.y X.c X.w := hX
  exact ⟨hX'.indep, hX'.base, hX'.top, hX'.card_le.trans h, fun j => aux_lem_7501 h (hX'.size.1 j),
    fun l => aux_lem_7501 h (hX'.size.2.1 l), fun i => aux_lem_7501 h (hX'.size.2.2 i)⟩

private theorem aux_sym_6680 {X : AuxStruct121} {g g' : ℕ} {J : ℝ} (h : g ≤ g') (aux_sym_5952 : 0 ≤ J) (hX : X.aux_sym_7257 g J) :
    X.aux_sym_7257 g' J := by
  have h_step_31856 : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) aux_sym_5952
  exact ⟨fun l => (hX.1 l).trans h_step_31856, fun i => (hX.2 i).trans h_step_31856⟩

private theorem aux_sym_1680 {X : AuxStruct121} {N N' : ℕ} {J : ℝ} (h : N ≤ N') (hX : X.AuxNs296 N' J) : X.AuxNs296 N J :=
  ⟨le_trans (by exact_mod_cast h) hX.1, fun k =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (aux_sym_5700 _)) (hX.2 k)⟩

private theorem aux_lem_14454 {X : AuxStruct121} {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (h : X.AuxNs995 e r) :
    X.AuxNs995 e' r' := by
  rcases h with h | ⟨P, hP, aux_sym_8921, hc, hz⟩
  · exact Or.inl (aux_lem_7501 he h)
  · exact Or.inr ⟨P, hP, aux_sym_8921.trans he, fun α => (hc α).trans hr, hz⟩

private theorem aux_lem_2639 {G : ℕ → ℕ} {X : AuxStruct121} {τ : Type} {ω : τ → ℚ} {g g₀ e e₀ : ℕ} {J : ℝ}
    (hg : g ≤ g₀) (he : e₀ ≤ e) (h : X.auxDef_9139 G ω g₀ e₀ J) : X.auxDef_9139 G ω g e J := by
  obtain ⟨X', ε, g₁, hA, h₁, h₂, hD⟩ := h
  exact ⟨X', ε, g₁, hA, hg.trans h₁, h₂.trans he, hD⟩

private theorem aux_le_lem_9384 {H : ℕ → ℕ} (hH : aux_sym_8606 H) (b : ℕ) : 4 * b + 4 ≤ H^[99] b := by
  have h₁ : (b + 2) ^ 2 ≤ H b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hH.2 b)
  have h₂ : H b ≤ H^[99] b := by simpa using hH.aux_sym_3857 (i := 1) (j := 99) (by norm_num) (le_refl b)
  nlinarith

private def finsetDef_182 (X : AuxStruct121) (τ : Type) [Fintype τ] : AuxNs343 (Fin X.s ⊕ τ) where
  γ := Fin X.m
  U := Finset.univ
  H := fun _ => 0
  T := Finset.univ
  R := fun _ => 0

private theorem aux_lem_24496 (X : AuxStruct121) (τ : Type) [Fintype τ] {g : ℕ} (h : X.m ≤ g) :
    (finsetDef_182 X τ).AuxNs32 g :=
  ⟨by rw [Fintype.card_eq_nat_card]; simpa [finsetDef_182] using h, fun _ => ⟨by simp [finsetDef_182], by simp [finsetDef_182]⟩,
    fun _ => ⟨by simp [finsetDef_182], by simp [finsetDef_182]⟩⟩

private theorem aux_lem_16967 (X : AuxStruct121) {τ : Type} [Fintype τ] (ω : τ → ℚ) :
    AuxNs4698 X ω (finsetDef_182 X τ) fun k => X.z.val (X.c (X.j k)) :=
  ⟨⟨⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ aux_sym_6589 _ => funext fun l => aux_sym_6589 l (Finset.mem_univ l)⟩,
      ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ aux_sym_6589 _ => funext fun l => aux_sym_6589 l (Finset.mem_univ l)⟩⟩,
    fun _ => Finset.mem_univ _, ⟨Function.Embedding.refl _, fun _ => ⟨Finset.mem_univ _, rfl⟩⟩⟩

theorem aux_sym_8802 : auxDef_2532 := by
  intro G H G' aux_sym_5952 level X g J τ _ ω hτ hω hD
  have hH := aux_sym_5952.1
  have h_step_39301 : ∀ b, aux_sym_1727 H b ≤ G' b := fun b => by simpa using aux_sym_5952.2 b
  obtain ⟨hX, hT, g', hg', hS, hE⟩ := hD
  have h_step_35628 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hS.1
  have hcard : X.m + X.s ≤ g := by
    have hc := (show AuxNs302 g X.toAuxStruct16 X.y X.c X.w from hX).card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  obtain ⟨E, h_step_41183⟩ : ∃ E, E = g' + H^[2 * g + 1] g := ⟨_, rfl⟩
  have h_step_5022 : ∀ d ≤ 2 * g, ∀ k, H^[d] g ≤ H^[k] E := fun d hd k =>
    ((hH.aux_sym_3857 (by omega) le_rfl : H^[d] g ≤ H^[2 * g + 1] g).trans (by omega)).trans (hH.aux_sym_582 k E)
  have h_step_39560 : ∀ k, g' ≤ H^[k] E := fun k => (show g' ≤ E by omega).trans (hH.aux_sym_582 k E)
  have hsize : ∀ d ≤ 2 * g, H (H^[d] g) ≤ G' g := fun d hd => by
    rw [← Function.iterate_succ_apply' H d g]
    exact (hH.aux_le_lem_5661 (by have := aux_le_lem_9384 hH g; omega)).trans (h_step_39301 g)
  have h_step_28292 : ∀ k ≤ 2 * g, H (H^[k] E) ≤ G' g' := fun k hk => by
    have h₁ : E ≤ H^[2 * g + 1 + 1] g' :=
      h_step_41183 ▸ hH.aux_sym_266 (hH.aux_sym_582 _ _) (hH.aux_sym_3857 le_rfl hg')
    rw [← Function.iterate_succ_apply' H k E]
    refine (hH.aux_le_lem_9759 (k + 1) h₁).trans ((hH.aux_le_lem_5661 ?_).trans (h_step_39301 g'))
    have := aux_le_lem_9384 hH g'
    omega
  have key : ∀ (k d : ℕ) (S : AuxNs343 (Fin X.s ⊕ τ)) (c : S.γ → ℚ), S.T.card ≤ k → d + k ≤ 2 * g →
      S.AuxNs32 (H^[d] g) → AuxNs4698 X ω S c → (∀ j, (H (H^[k] E) : ℝ) * ht (c j) ≤ J) →
      X.auxDef_9139 G ω g (G' g) J := by
    intro k
    induction k with
    | zero =>
      intro d S c hk hd hSd hA hc
      have hgd := hH.aux_sym_582 d g
      rcases level X (H^[d] g) (H^[0] E) J τ ω S c (aux_sym_7553 hgd hX) (aux_sym_6680 hgd h_step_35628 hT)
          (hτ.trans hgd) (fun t => (hω t).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hgd) h_step_35628)) hSd hA
          (h_step_5022 d (by omega) 0) (aux_sym_1680 (h_step_28292 0 (by omega)) hS) hc with
        hX' | hA' | ⟨S', c', -, -, -, hlt⟩
      · refine absurd (aux_lem_14454 (hsize d (by omega)) ?_ hX') hE
        exact div_le_div_of_nonneg_left h_step_35628 (by positivity) (by exact_mod_cast Nat.add_le_add_right (h_step_39560 0) 1)
      · exact aux_lem_2639 hgd (hsize d (by omega)) hA'
      · omega
    | succ k ih =>
      intro d S c hk hd hSd hA hc
      have hgd := hH.aux_sym_582 d g
      rcases level X (H^[d] g) (H^[k + 1] E) J τ ω S c (aux_sym_7553 hgd hX) (aux_sym_6680 hgd h_step_35628 hT)
          (hτ.trans hgd) (fun t => (hω t).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hgd) h_step_35628)) hSd hA
          (h_step_5022 d (by omega) (k + 1)) (aux_sym_1680 (h_step_28292 (k + 1) (by omega)) hS) hc with
        hX' | hA' | ⟨S', c', hS', hA', hc', hlt⟩
      · refine absurd (aux_lem_14454 (hsize d (by omega)) ?_ hX') hE
        exact div_le_div_of_nonneg_left h_step_35628 (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (h_step_39560 (k + 1)) 1)
      · exact aux_lem_2639 hgd (hsize d (by omega)) hA'
      · refine ih (d + 1) S' c' (by omega) (by omega) (by rw [Function.iterate_succ_apply']; exact hS') hA' ?_
        intro j
        rw [← Function.iterate_succ_apply' H k E]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (aux_sym_5700 _)) (hc' j)
        linarith
  refine key (X.s + card τ) 0 (finsetDef_182 X τ) (fun k => X.z.val (X.c (X.j k)))
    (by simp [finsetDef_182]) (by omega) (aux_lem_24496 X τ (by simpa using (show X.m ≤ g by omega)))
    (aux_lem_16967 X ω) fun j => ?_
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (aux_sym_5700 _)) (hS.2 (X.j j))
  exact_mod_cast h_step_28292 _ (by omega)

end aux_sym_5167.V.AuxNs1934.AuxNs47
