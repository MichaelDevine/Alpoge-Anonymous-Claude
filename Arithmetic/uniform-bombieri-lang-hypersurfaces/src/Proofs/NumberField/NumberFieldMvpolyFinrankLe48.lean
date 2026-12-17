module
public import Proofs.NumberField.NumberFieldMvpolyFinrank48

public section

namespace aux_sym_5167.V.aux_sym_7037.AuxNs279
open aux_sym_4157 NumberField Height MvPolynomial Module

variable {G : ℕ → ℕ}

private theorem aux_le_lem_7517 (hG : aux_sym_8606 G) (b : ℕ) : 2 * b + 2 ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem aux_sym_582 (hG : aux_sym_8606 G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := aux_le_lem_7517 hG b; omega).trans (ih _)

private theorem aux_le_lem_5421 (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (aux_sym_582 hG m b'))

private theorem aux_le_lem_10398 {G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') {n b : ℕ} (hn : n ≤ 2 * b + 2) :
    G^[n] b ≤ G' b := by
  have h_step_46925 : G^[1] b ≤ G^[99] b := aux_le_lem_5421 aux_sym_5952.1 (by norm_num) le_rfl
  have h1 : 2 * b + 2 ≤ G^[1] b := aux_le_lem_7517 aux_sym_5952.1 b
  exact (aux_le_lem_5421 aux_sym_5952.1 (hn.trans (h1.trans h_step_46925)) le_rfl).trans (aux_sym_5952.2 b)

private theorem aux_sym_6714 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_sym_7553 {σ : Type} {S : AuxNs343 σ} {g g' : ℕ} (h : g ≤ g') (hS : S.AuxNs32 g) :
    S.AuxNs32 g' :=
  ⟨hS.1.trans h, fun j => aux_sym_6714 h (hS.2.1 j), fun i => aux_sym_6714 h (hS.2.2 i)⟩

private theorem aux_lem_7501 {σ F : Type} [CommRing F] {t : σ → F} {e e' : ℕ} (h : e ≤ e')
    (hE : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := hE
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

private theorem of_number_field_lem_19 {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} {g g' : ℕ} (h : g ≤ g') (hV : numberFieldDef_210 g x v) :
    numberFieldDef_210 g' x v := by
  obtain ⟨a, b, ha, hb, hlt⟩ := hV
  refine ⟨a, b, ha, hb, lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ ?_) hlt⟩
  · exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · exact Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _

private theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_le_lem_2177 {R r h s : ℝ} (hR : 1 ≤ R * r) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hs : R * h ≤ s) : h ≤ r * s :=
  calc h ≤ R * r * h := le_mul_of_one_le_left hh hR
    _ = r * (R * h) := by ring
    _ ≤ r * s := mul_le_mul_of_nonneg_left hs hr

theorem aux_decl_928 : auxDef_9135 := by
  intro G G' aux_sym_5952 next step g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c h_step_37986 h_step_31185 hV hdisc hc
  have hG := aux_sym_5952.1
  have h_step_12348 : Fintype.card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
  have hgg' : g ≤ g' := by omega
  have aux_sym_6653 : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have hr0 : 0 < r := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have h_step_33797 : 1 ≤ (G' g' : ℝ) * r := hr.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (aux_sym_582 hG 1 g').trans (aux_le_lem_10398 aux_sym_5952 (by omega))) hr0.le)
  have aux_sym_6193 : ∀ y : F, (G' g' : ℝ) * ht y ≤ ∑ l, ht (x l) → ht y ≤ r * ∑ l, ht (x l) :=
    fun y hy => aux_le_lem_2177 h_step_33797 hr0.le (aux_sym_6339 y) hy
  have aux_sym_5024 : G (G^[2 * g + 1] g') ≤ G' g' := by
    rw [← Function.iterate_succ_apply' G]
    exact aux_le_lem_10398 aux_sym_5952 (by omega)
  have h_step_8220 : ((G (G^[2 * g + 1] g') : ℕ) : ℝ) ≤ G' g' := by exact_mod_cast aux_sym_5024
  have hfin : ∀ k ≤ g, G^[2 * k] g + finrank ℚ F ≤ G^[2 * g + 1] g' := by
    intro k hk
    have h1 : G^[2 * k] g ≤ G^[2 * g] g' := aux_le_lem_5421 hG (by omega) hgg'
    have h2 : g' ≤ G^[2 * g] g' := aux_sym_582 hG _ _
    have h3 := aux_le_lem_7517 hG (G^[2 * g] g')
    rw [Function.iterate_succ_apply']
    omega
  have hr₁ : 1 ≤ ((G^[2 * g + 1] g' : ℕ) : ℝ) * r :=
    hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_582 hG _ g') hr0.le)
  have round : ∀ k (S : AuxNs343 σ) (c : S.γ → F), k ≤ g → S.AuxNs32 (G^[2 * k] g) →
      S.aux_sym_6738 c (x ∘ .inl) → (∀ j, (G' g' : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      (aux_sym_6190 (G' g) (x ∘ .inl) ∨ ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G' g) ∧
          S'.aux_sym_6738 c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card) ∨
        ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G^[2 * (k + 1)] g) ∧ S'.aux_sym_6738 c' (x ∘ .inl) ∧
          (∀ j, (G' g' : ℝ) * ht (c' j) ≤ ∑ l, ht (x l)) ∧ S'.T = S.T ∧ S'.U.card < S.U.card := by
    intro k S c hk hS h_step_31185 hc
    have hgk : g ≤ G^[2 * k] g := aux_sym_582 hG _ _
    have h_step_36882 : G^[2 * k] g ≤ G (G^[2 * k] g) := aux_sym_582 hG 1 _
    have h_step_25411 : G (G^[2 * k] g) ≤ G' g := by
      rw [← Function.iterate_succ_apply' G]
      exact aux_le_lem_10398 aux_sym_5952 (by omega)
    have h_step_33115 : G (G (G^[2 * k] g)) = G^[2 * (k + 1)] g := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
    have h_step_43787 : G^[2 * (k + 1)] g ≤ G' g := aux_le_lem_10398 aux_sym_5952 (by omega)
    have hnext := next (G (G^[2 * k] g)) σ F S c (x ∘ .inl) (h_step_12348.trans (hgk.trans h_step_36882))
      (aux_sym_7553 h_step_36882 hS) h_step_31185
    rcases step (G^[2 * k] g) σ ν ρ S (hcard.trans hgk) (fun i => aux_sym_6714 hgk (hρ i)) hS F
        (G^[2 * g + 1] g') r (hfin k hk) hr₁ x v c h_step_37986 h_step_31185 (of_number_field_lem_19 hgk hV)
        ((mul_le_mul_of_nonneg_right h_step_8220 aux_sym_6653).trans hdisc)
        (fun j => (mul_le_mul_of_nonneg_right h_step_8220 (aux_sym_6339 _)).trans (hc j)) with
      hx | hx | hx
    · exact Or.inl (Or.inl (aux_lem_7501 h_step_25411 hx))
    · obtain ⟨S', c', hS', h_step_18863, hc', hT | ⟨hT, hU⟩⟩ := hnext.1 hx
      · refine Or.inl (Or.inr ⟨S', c', aux_sym_7553 (h_step_33115 ▸ h_step_43787) hS', h_step_18863, fun j' => ?_, hT⟩)
        obtain ⟨j, hj⟩ := hc' j'
        rw [hj]
        exact aux_sym_6193 _ (hc j)
      · refine Or.inr ⟨S', c', h_step_33115 ▸ hS', h_step_18863, fun j' => ?_, hT, hU⟩
        obtain ⟨j, hj⟩ := hc' j'
        rw [hj]
        exact hc j
    · obtain ⟨S', c', hS', h_step_18863, hc', hT⟩ := hnext.2 _ hx
      refine Or.inl (Or.inr ⟨S', c', aux_sym_7553 (h_step_33115 ▸ h_step_43787) hS', h_step_18863, fun j' => ?_, hT⟩)
      rcases hc' j' with ⟨j, hj⟩ | hj
      · rw [hj]
        exact aux_sym_6193 _ (hc j)
      · exact hj
  have key : ∀ m k (S : AuxNs343 σ) (c : S.γ → F), S.U.card ≤ m → k + m ≤ g →
      S.AuxNs32 (G^[2 * k] g) → S.aux_sym_6738 c (x ∘ .inl) → (∀ j, (G' g' : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      aux_sym_6190 (G' g) (x ∘ .inl) ∨ ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G' g) ∧
        S'.aux_sym_6738 c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card := by
    intro m
    induction m with
    | zero =>
      intro k S c hU hk hS h_step_31185 hc
      rcases round k S c (by omega) hS h_step_31185 hc with h | ⟨_, _, _, _, _, _, hU'⟩
      · exact h
      · omega
    | succ m ih =>
      intro k S c hU hk hS h_step_31185 hc
      rcases round k S c (by omega) hS h_step_31185 hc with h | ⟨S', c', hS', h_step_18863, hc', hT, hU'⟩
      · exact h
      · rw [← hT]
        exact ih (k + 1) S' c' (by omega) (by omega) hS' h_step_18863 hc'
  have hU : S.U.card ≤ g := (Finset.card_le_univ _).trans hS.1
  exact key _ 0 S c le_rfl (by omega) (by simpa using hS) h_step_31185 hc

end aux_sym_5167.V.aux_sym_7037.AuxNs279
