module
public import Proofs.NumberField.NumberFieldMvpolyFinrank48

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs279
open aux_sym_4157 NumberField Height MvPolynomial Module

variable {G : ℕ → ℕ}

private lemma aux_le_lem_586 (hG : aux_sym_8606 G) (b : ℕ) : 3 * b + 3 ≤ G b :=
  calc 3 * b + 3 ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private lemma aux_le_lem_5421 (hG : aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le
    (fun b ↦ show b ≤ G b by have := aux_le_lem_586 hG b; omega) h b

private lemma aux_le_lem_6908 (hG : aux_sym_8606 G) {x y n b : ℕ} (hx : x ≤ G^[n] b)
    (hy : y ≤ G^[n] b) : x + y ≤ G^[n + 1] b := by
  rw [Function.iterate_succ_apply']
  have := aux_le_lem_586 hG (G^[n] b)
  omega

private def aux_sym_7189 (G : ℕ → ℕ) (E d : ℕ) : ℕ → ℕ
  | 0 => 1
  | s + 1 => G (E + d + aux_sym_7189 G E d s)

private lemma aux_lt_lem_1125 (hG : aux_sym_8606 G) (E d s : ℕ) : 0 < aux_sym_7189 G E d s := by
  cases s with
  | zero => exact Nat.one_pos
  | succ s =>
    change 0 < G (E + d + aux_sym_7189 G E d s)
    have := aux_le_lem_586 hG (E + d + aux_sym_7189 G E d s)
    omega

private lemma aux_mono_lem_136 (hG : aux_sym_8606 G) (E d : ℕ) : Monotone (aux_sym_7189 G E d) :=
  monotone_nat_of_le_succ fun s ↦ show aux_sym_7189 G E d s ≤ G (E + d + aux_sym_7189 G E d s) by
    have := aux_le_lem_586 hG (E + d + aux_sym_7189 G E d s)
    omega

private lemma aux_le_lem_556 (hG : aux_sym_8606 G) {E d B N : ℕ} (hE : E + d + 1 ≤ G^[N] B) (s : ℕ) :
    E + d + aux_sym_7189 G E d s ≤ G^[N + 2 * s] B := by
  induction s with
  | zero => simpa [aux_sym_7189] using hE
  | succ s ih =>
    have h₁ : G (E + d + aux_sym_7189 G E d s) ≤ G^[N + 2 * s + 1] B := by
      rw [Function.iterate_succ_apply']
      exact hG.1 ih
    have h₂ : E + d ≤ G^[N + 2 * s + 1] B :=
      (Nat.le_add_right _ _).trans (ih.trans (aux_le_lem_5421 hG (by omega) B))
    rw [show N + 2 * (s + 1) = N + 2 * s + 1 + 1 by ring]
    exact aux_le_lem_6908 hG h₂ h₁

private lemma aux_le_lem_7367 {G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') {K g d : ℕ} (hK : K ≤ g) :
    aux_sym_7189 G (G^[K + 1] g) d (K + 1) ≤ G' (g + d) := by
  have hG := aux_sym_5952.1
  have h₀ := aux_le_lem_586 hG (g + d)
  have h₁ : G^[K + 1] g ≤ G^[K + 1] (g + d) := hG.1.iterate _ (Nat.le_add_right g d)
  have h₂ : G (g + d) ≤ G^[K + 1] (g + d) := aux_le_lem_5421 hG (by omega : 1 ≤ K + 1) _
  have hE : G^[K + 1] g + d + 1 ≤ G^[K + 1 + 1] (g + d) := by
    rw [add_assoc]
    exact aux_le_lem_6908 hG h₁ (by omega)
  have h₃ : G (g + d) ≤ G^[99] (g + d) := aux_le_lem_5421 hG (by norm_num : 1 ≤ 99) _
  calc aux_sym_7189 G (G^[K + 1] g) d (K + 1)
      = G (G^[K + 1] g + d + aux_sym_7189 G (G^[K + 1] g) d K) := rfl
    _ ≤ G (G^[K + 1 + 1 + 2 * K] (g + d)) := hG.1 (aux_le_lem_556 hG hE K)
    _ = G^[K + 1 + 1 + 2 * K + 1] (g + d) := (Function.iterate_succ_apply' G _ _).symm
    _ ≤ G^[G^[99] (g + d)] (g + d) := aux_le_lem_5421 hG (by omega) _
    _ ≤ G' (g + d) := aux_sym_5952.2 _

private lemma aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P)
    (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F}
    (h : aux_sym_6190 e t) (he : e ≤ e') : aux_sym_6190 e' t := by
  obtain ⟨H, h₀, hb, hz⟩ := h
  exact ⟨H, h₀, aux_sym_6714 hb he, hz⟩

private lemma of_number_field_lem_19 {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} {g a : ℕ} (h : numberFieldDef_210 g x v) (hga : g ≤ a) :
    numberFieldDef_210 a x v := by
  obtain ⟨α, β, hα, hβ, hlt⟩ := h
  refine ⟨α, β, hα, hβ, lt_of_le_of_lt ?_ hlt⟩
  have hsum : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ ↦ zero_le_logHeight₁ (x l)
  gcongr

private def aux_sym_8887 (σ : Type) [Fintype σ] : AuxNs343 σ where
  γ := Empty
  U := ∅
  H := Empty.elim
  T := Finset.univ
  R := fun _ ↦ 0

private lemma aux_lem_28722 (σ : Type) [Fintype σ] (g : ℕ) : (aux_sym_8887 σ).AuxNs32 g :=
  ⟨(Fintype.card_eq_zero_iff.mpr ⟨nofun⟩).trans_le (Nat.zero_le g), nofun,
    fun _ ↦ by simp [aux_sym_8887, aux_sym_388]⟩

private lemma aux_lem_28670 {σ F : Type} [Fintype σ] [Field F] (t : σ → F) :
    (aux_sym_8887 σ).aux_sym_6738 Empty.elim t :=
  ⟨⟨nofun, fun _ _ _ ↦ funext nofun⟩,
    ⟨fun i hi ↦ absurd (Finset.mem_univ i) hi,
      fun _ aux_sym_6589 _ ↦ funext fun l ↦ aux_sym_6589 l (Finset.mem_univ l)⟩⟩

theorem aux_lem_24406 : auxDef_3368 := by
  intro G G' aux_sym_5952 level g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hx h_step_38176 h_step_34892
  have hG := aux_sym_5952.1
  obtain ⟨K, hK⟩ : ∃ K, Fintype.card σ = K := ⟨_, rfl⟩
  have h_step_16155 : K ≤ g := by
    have : Fintype.card (σ ⊕ ν) = Fintype.card σ + Fintype.card ν := Fintype.card_sum
    omega
  obtain ⟨E, hE⟩ : ∃ E, G^[K + 1] g = E := ⟨_, rfl⟩
  have h_step_52749 : E ≤ G' g := by
    have h₁ := aux_le_lem_586 hG g
    have h₂ : G g ≤ G^[99] g := aux_le_lem_5421 hG (by norm_num : 1 ≤ 99) g
    rw [← hE]
    exact (aux_le_lem_5421 hG (by omega : K + 1 ≤ G^[99] g) g).trans (aux_sym_5952.2 g)
  have aux_sym_5417 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hsucc : ∀ s, aux_sym_7189 G E (finrank ℚ F) (s + 1) =
      G (E + finrank ℚ F + aux_sym_7189 G E (finrank ℚ F) s) := fun _ ↦ rfl
  have hpos := aux_lt_lem_1125 hG E (finrank ℚ F)
  have hmono := aux_mono_lem_136 hG E (finrank ℚ F)
  have htop : aux_sym_7189 G E (finrank ℚ F) (K + 1) ≤ G' (g + finrank ℚ F) := by
    rw [← hE]
    exact aux_le_lem_7367 aux_sym_5952 h_step_16155
  generalize aux_sym_7189 G E (finrank ℚ F) = m at hsucc hpos hmono htop
  have step : ∀ s a (S : AuxNs343 σ) (c : S.γ → F), s ≤ K → g ≤ a → G^[s + 1] a ≤ E → S.AuxNs32 a →
      S.aux_sym_6738 c (x ∘ .inl) → (∀ j, (m (s + 1) : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      aux_sym_6190 (G' g) (x ∘ .inl) ∨ ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G a) ∧
        S'.aux_sym_6738 c' (x ∘ .inl) ∧ (∀ j, (m s : ℝ) * ht (c' j) ≤ ∑ l, ht (x l)) ∧
        S'.T.card < S.T.card := by
    intro s a S c hs hga h_step_52434 hS hc h_step_36023
    rw [hsucc] at h_step_36023
    have hm : (0 : ℝ) < m s := by exact_mod_cast hpos s
    have h_step_17948 : a ≤ E := (aux_le_lem_5421 hG (Nat.zero_le _) a).trans h_step_52434
    have hr : (1 : ℝ) ≤ ((E + finrank ℚ F + m s : ℕ) : ℝ) * (1 / m s) := by
      rw [mul_one_div, one_le_div hm]
      exact_mod_cast Nat.le_add_left _ _
    have hdisc : (G (E + finrank ℚ F + m s) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
        ∑ l, ht (x l) := by
      refine (mul_le_mul_of_nonneg_right ?_ aux_sym_5417).trans h_step_34892
      rw [← hsucc]
      exact_mod_cast (hmono (by omega : s + 1 ≤ K + 1)).trans htop
    rcases level a σ ν ρ S (by omega) (fun i ↦ aux_sym_6714 (hρ i) hga) hS F
        (E + finrank ℚ F + m s) (1 / m s) (by omega) hr x v c hx hc (of_number_field_lem_19 h_step_38176 hga)
        hdisc h_step_36023 with h | ⟨S', c', hS', hc', h_step_43670, hT⟩
    · exact .inl (aux_lem_7501 h
        ((aux_le_lem_5421 hG (by omega : 1 ≤ s + 1) a).trans (h_step_52434.trans h_step_52749)))
    · refine .inr ⟨S', c', hS', hc', fun j ↦ ?_, hT⟩
      calc (m s : ℝ) * ht (c' j) ≤ m s * (1 / m s * ∑ l, ht (x l)) := by gcongr; exact h_step_43670 j
        _ = ∑ l, ht (x l) := by field_simp
  have key : ∀ s a (S : AuxNs343 σ) (c : S.γ → F), S.T.card ≤ s → s ≤ K → g ≤ a →
      G^[s + 1] a ≤ E → S.AuxNs32 a → S.aux_sym_6738 c (x ∘ .inl) →
      (∀ j, (m (s + 1) : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) → aux_sym_6190 (G' g) (x ∘ .inl) := by
    intro s
    induction s with
    | zero =>
      intro a S c hT hs hga h_step_52434 hS hc h_step_36023
      obtain h | ⟨S', c', -, -, -, hT'⟩ := step 0 a S c hs hga h_step_52434 hS hc h_step_36023
      · exact h
      · omega
    | succ s ih =>
      intro a S c hT hs hga h_step_52434 hS hc h_step_36023
      obtain h | ⟨S', c', hS', hc', h_step_43670, hT'⟩ := step (s + 1) a S c hs hga h_step_52434 hS hc h_step_36023
      · exact h
      rw [Function.iterate_succ_apply] at h_step_52434
      have := aux_le_lem_586 hG a
      exact ih (G a) S' c' (by omega) (by omega) (by omega) h_step_52434 hS' hc' h_step_43670
  exact key K g (aux_sym_8887 σ) Empty.elim (by rw [← hK]; exact Finset.card_le_univ _) le_rfl
    le_rfl hE.le (aux_lem_28722 σ g) (aux_lem_28670 _) nofun

end aux_sym_5167.V.aux_sym_7037.AuxNs279
