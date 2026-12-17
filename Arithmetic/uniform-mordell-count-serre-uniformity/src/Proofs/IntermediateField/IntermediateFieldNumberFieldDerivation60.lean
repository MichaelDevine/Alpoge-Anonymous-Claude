module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation62

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem aux_lem_21971 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : aux_sym_96 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : aux_sym_96 F t y g' H' f := by
  obtain ⟨A, B, hB, ⟨hA₁, hA₂⟩, h_step_14542, h_step_30459, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA₁.trans hg, fun i => (hA₂ i).trans hg⟩, h_step_14542.trans hg,
    fun i j => (h_step_30459 i j).trans hH, fun j => (hBc j).trans hH, he⟩

private theorem aux_eq_zero_lem_431 : ht (0 : F) = 0 := by
  unfold ht
  simp

private theorem aux_eq_zero_lem_36 : ht (1 : F) = 0 := by
  unfold ht
  simp

private theorem poly_coeff_le_lem_63 {H : ℝ} (hH : 0 ≤ H) (j : ℕ) : ht ((1 : F[X]).coeff j) ≤ H := by
  rw [coeff_one]
  split_ifs <;> simp [aux_eq_zero_lem_431, aux_eq_zero_lem_36, hH]

private theorem aux_lem_22072 (t y : K) (g : ℕ) {H : ℝ} (hH : 0 ≤ H) : aux_sym_96 F t y g H 0 :=
  ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp,
    fun i j => by simp [aux_eq_zero_lem_431, hH], poly_coeff_le_lem_63 hH, by simp⟩

private theorem aeval_lem_41 (t y : K) (r : F[X]) {g : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hr : r.natDegree ≤ g) (hrc : ∀ j, ht (r.coeff j) ≤ H) : aux_sym_96 F t y g H (aeval t r) := by
  refine ⟨C r, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
    poly_coeff_le_lem_63 hH, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp [hr]
  · rw [coeff_C]
    split_ifs
    · exact hrc j
    · simp [aux_eq_zero_lem_431, hH]

private theorem aeval_of_poly_coeff_lem (t y : K) (Δ : F[X]) (hΔ : Δ ≠ 0) (i j : ℕ) {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hi : i ≤ g) (hj : j ≤ g) (h_step_42885 : Δ.natDegree ≤ g)
    (h_step_4067 : ∀ k, ht (Δ.coeff k) ≤ H) : aux_sym_96 F t y g H (t ^ i * y ^ j / aeval t Δ) := by
  by_cases h0 : aeval t Δ = 0
  · rw [h0, div_zero]
    exact ⟨0, Δ, hΔ, ⟨by simp, fun k => by simp⟩, h_step_42885, fun k l => by simp [aux_eq_zero_lem_431, hH], h_step_4067,
      by simp⟩
  · refine ⟨monomial j (monomial i 1), Δ, hΔ, ⟨(natDegree_monomial_le _).trans hj, fun k => ?_⟩,
      h_step_42885, fun k l => ?_, h_step_4067, ?_⟩
    · rw [coeff_monomial]
      split_ifs
      · exact (natDegree_monomial_le _).trans hi
      · simp
    · rw [coeff_monomial]
      split_ifs
      · rw [coeff_monomial]
        split_ifs <;> simp [aux_eq_zero_lem_431, aux_eq_zero_lem_36, hH]
      · simp [aux_eq_zero_lem_431, hH]
    · rw [eval₂_monomial]
      field_simp
      simp [mul_comm]

private theorem aux_le_lem_2295 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + 1 ≤ G b :=
  ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem aux_le_lem_1456 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (c : ℕ) : G c * (1 + c) ≤ G (G c) := by
  have h1 := aux_le_lem_2295 hG c
  have h2 := hG.2 (G c)
  have h3 : (G c + 2) ^ 2 ≤ (G c + 2) ^ (G c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) {s s' : ℕ} (h : s ≤ s') :
    G^[s] g ≤ G^[s'] g :=
  Function.monotone_iterate_of_id_le (fun b => (Nat.le_succ b).trans (aux_le_lem_2295 hG b)) h g

private theorem aux_le_lem_1922 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    1 ≤ G^[s] g := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_left 1 _).trans (aux_le_lem_2295 hG _)

variable {G : ℕ → ℕ} {P : F[X][X]} {t y : K} {D : Derivation F K K} {g : ℕ} {H : ℝ}

private theorem aux_lem_1581 (hG : aux_sym_8606 G) (hH : 0 ≤ H) {s s' : ℕ} (h : s ≤ s') {f : K}
    (hf : aux_sym_96 F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    aux_sym_96 F t y (G^[s'] g) (G^[s'] g * (1 + H)) f := by
  have hle := aux_le_lem_5421 hG g h
  exact aux_lem_21971 hf hle (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by linarith))

private theorem aux_lem_16882 (hG : aux_sym_8606 G) (hL : auxDef_8623 G) (hP : AuxNs6188 P t y) (hD : D t = 1)
    (aux_sym_8921 : auxDef_682 P g) (hH : aux_decl_136 P ≤ H) (h_step_8519 : 0 ≤ H) {s : ℕ} (hs : 1 ≤ s) {a b : K}
    (ha : aux_sym_96 F t y (G^[s] g) (G^[s] g * (1 + H)) a)
    (hb : aux_sym_96 F t y (G^[s] g) (G^[s] g * (1 + H)) b) (f : K)
    (hf : f = a + b ∨ f = a * b ∨ f = D a) :
    aux_sym_96 F t y (G^[s + 2] g) (G^[s + 2] g * (1 + H)) f := by
  have e2 : G^[s + 2] g = G (G (G^[s] g)) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  rw [e2]
  have aux_sym_8786 : g ≤ G^[s] g := aux_le_lem_5421 hG g (Nat.zero_le s)
  have hc1 : (1 : ℝ) ≤ G^[s] g := by exact_mod_cast aux_le_lem_1922 hG g hs
  have h_step_13311 : auxDef_682 P (G^[s] g) := ⟨aux_sym_8921.1.trans aux_sym_8786, fun i => (aux_sym_8921.2 i).trans aux_sym_8786⟩
  have h_step_47210 : aux_decl_136 P ≤ G^[s] g * (1 + H) := by nlinarith
  have key := ((hL F K P t y D (G^[s] g) (G^[s] g * (1 + H)) hP hD h_step_13311 h_step_47210).2 a b ha hb).1 f
    (by rcases hf with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h)))
  refine aux_lem_21971 key ((Nat.le_succ _).trans (aux_le_lem_2295 hG _)) ?_
  have hm : ((G (G^[s] g) : ℕ) : ℝ) * (1 + (G^[s] g : ℝ)) ≤ (G (G (G^[s] g)) : ℝ) := by
    exact_mod_cast aux_le_lem_1456 hG (G^[s] g)
  have h_step_32086 : (0 : ℝ) ≤ G (G^[s] g) := Nat.cast_nonneg _
  calc (G (G^[s] g) : ℝ) * (1 + G^[s] g * (1 + H))
      ≤ (G (G^[s] g) : ℝ) * ((1 + G^[s] g) * (1 + H)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) h_step_32086
    _ = ((G (G^[s] g) : ℝ) * (1 + G^[s] g)) * (1 + H) := by ring
    _ ≤ (G (G (G^[s] g)) : ℝ) * (1 + H) := mul_le_mul_of_nonneg_right hm (by linarith)

private theorem aux_lem_9016 (hG : aux_sym_8606 G) (hL : auxDef_8623 G) (hP : AuxNs6188 P t y)
    (hD : D t = 1) (aux_sym_8921 : auxDef_682 P g) (hH : aux_decl_136 P ≤ H) (h_step_8519 : 0 ≤ H) {s : ℕ} (hs : 1 ≤ s)
    {x : K} (hx : aux_sym_96 F t y (G^[s] g) (G^[s] g * (1 + H)) x) (k : ℕ) :
    aux_sym_96 F t y (G^[s + 2 * k] g) (G^[s + 2 * k] g * (1 + H)) ((k : K) * x) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact aux_lem_22072 t y _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  | succ k ih =>
    have hx' := aux_lem_1581 hG h_step_8519 (show s ≤ s + 2 * k by omega) hx
    have h := aux_lem_16882 (D := D) hG hL hP hD aux_sym_8921 hH h_step_8519 (s := s + 2 * k) (by omega) ih hx' _
      (Or.inl rfl)
    rw [show s + 2 * (k + 1) = s + 2 * k + 2 by ring]
    convert h using 1
    push_cast
    ring

private theorem of_poly_aeval_lem_22 (hG : aux_sym_8606 G) (hL : auxDef_8623 G) (hP : AuxNs6188 P t y)
    (hD : D t = 1) (aux_sym_8921 : auxDef_682 P g) (hH : aux_decl_136 P ≤ H) (h_step_8519 : 0 ≤ H) {r : F[X]}
    (hr : aux_sym_96 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : aux_sym_96 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {e i : ℕ}
    (he : e ≤ g) (hi : i ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : aux_sym_96 F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    aux_sym_96 F t y (G^[s + (2 * g + 6)] g) (G^[s + (2 * g + 6)] g * (1 + H))
      (derivationPolyAevalDef D t r e i f) := by
  have hrs := aux_lem_1581 hG h_step_8519 (show 4 ≤ s + 2 by omega) hr
  have h_step_4462 := aux_lem_1581 hG h_step_8519 (show 4 ≤ s by omega) hr'
  have h1 := aux_lem_16882 hG hL hP hD aux_sym_8921 hH h_step_8519 (by omega) hf hf (D f) (Or.inr (Or.inr rfl))
  have h2 := aux_lem_16882 hG hL hP hD aux_sym_8921 hH h_step_8519 (s := s + 2) (by omega) hrs h1 _
    (Or.inr (Or.inl rfl))
  have h3 := aux_lem_9016 hG hL hP hD aux_sym_8921 hH h_step_8519 (s := s + 2 + 2) (by omega) h2 e
  have h4 := aux_lem_16882 hG hL hP hD aux_sym_8921 hH h_step_8519 (by omega) h_step_4462 hf _ (Or.inr (Or.inl rfl))
  have h5 := aux_lem_9016 hG hL hP hD aux_sym_8921 hH h_step_8519 (s := s + 2) (by omega) h4 i
  have h_step_54981 := aux_lem_1581 hG h_step_8519 (show s + 2 + 2 + 2 * e ≤ s + 2 * g + 4 by omega) h3
  have h_step_5302 := aux_lem_1581 hG h_step_8519 (show s + 2 + 2 * i ≤ s + 2 * g + 4 by omega) h5
  have aux_sym_10106 := aux_lem_16882 hG hL hP hD aux_sym_8921 hH h_step_8519 (by omega) h_step_54981 h_step_5302 _ (Or.inl rfl)
  rw [show s + (2 * g + 6) = s + 2 * g + 4 + 2 by ring]
  exact aux_sym_10106

private theorem of_poly_aeval_lem_23 (hG : aux_sym_8606 G) (hL : auxDef_8623 G) (hP : AuxNs6188 P t y)
    (hD : D t = 1) (aux_sym_8921 : auxDef_682 P g) (hH : aux_decl_136 P ≤ H) (h_step_8519 : 0 ≤ H) {r : F[X]}
    (hr : aux_sym_96 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : aux_sym_96 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {i : ℕ}
    (hi : i ≤ g) (n : ℕ) (hn : n ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : aux_sym_96 F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    aux_sym_96 F t y (G^[s + n * (2 * g + 6)] g) (G^[s + n * (2 * g + 6)] g * (1 + H))
      (derivationPolyDef_3 D t r i n f) := by
  induction n with
  | zero => simpa [derivationPolyDef_3] using hf
  | succ n ih =>
    have h := of_poly_aeval_lem_22 hG hL hP hD aux_sym_8921 hH h_step_8519 hr hr' (e := n + 1) hn hi
      (show 4 ≤ s + n * (2 * g + 6) by omega) (ih (by omega))
    rw [show s + (n + 1) * (2 * g + 6) = s + n * (2 * g + 6) + (2 * g + 6) by ring]
    exact h

private theorem of_poly_aeval_lem_15 (hG : aux_sym_8606 G) (hL : auxDef_8623 G) (hP : AuxNs6188 P t y)
    (hD : D t = 1) (aux_sym_8921 : auxDef_682 P g) (hH : aux_decl_136 P ≤ H) (h_step_8519 : 0 ≤ H) {r : F[X]}
    (hr : aux_sym_96 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : aux_sym_96 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {n : ℕ}
    (hn : n ≤ g) (M : ℕ) (hM : M ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : aux_sym_96 F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    aux_sym_96 F t y (G^[s + M * (n * (2 * g + 6))] g) (G^[s + M * (n * (2 * g + 6))] g * (1 + H))
      (derivationPolyDef_4 D t r n M f) := by
  induction M generalizing s f with
  | zero => simpa [derivationPolyDef_4] using hf
  | succ M ih =>
    have h1 := of_poly_aeval_lem_23 hG hL hP hD aux_sym_8921 hH h_step_8519 hr hr' (i := M + 1) hM n hn hs hf
    have h2 := ih (by omega) (show 4 ≤ s + n * (2 * g + 6) by omega) h1
    rw [show s + (M + 1) * (n * (2 * g + 6)) = s + n * (2 * g + 6) + M * (n * (2 * g + 6)) by
      ring]
    exact h2

theorem aux_lem_20639 : numberFieldDerivationPolyDef_5 := by
  intro G hG hL F K _ _ _ _ P t y r D g M H hP hD aux_sym_8921 hH h_step_8519 hΔ h_step_42885 hrd hM h_step_4067 hrc i j hi hj
  have h_step_28395 : g ≤ G^[4] g := aux_le_lem_5421 hG g (Nat.zero_le 4)
  have h4 : 2 * g ≤ G^[4] g := by
    have h1 : G^[1] g ≤ G^[4] g := aux_le_lem_5421 hG g (by omega)
    have h2 := hG.2 g
    have h3 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [Function.iterate_one] at h1
    nlinarith
  have hc1 : (1 : ℝ) ≤ G^[4] g := by exact_mod_cast aux_le_lem_1922 hG g (by omega)
  have h_step_789 : H ≤ G^[4] g * (1 + H) := by nlinarith
  have h_step_28446 : 0 ≤ G^[4] g * (1 + H) := by nlinarith
  have hbase := aeval_of_poly_coeff_lem (F := F) t y P.discr hΔ i j h_step_28446 (by omega)
    (by have := aux_sym_8921.1; omega) (h_step_42885.trans h_step_28395) (fun k => (h_step_4067 k).trans h_step_789)
  have aux_sym_4352 : aux_sym_96 F t y (G^[2] g) (G^[2] g * (1 + H)) (aeval t r) := by
    have hg2 : g ≤ G^[2] g := aux_le_lem_5421 hG g (Nat.zero_le 2)
    have aux_sym_514 : (1 : ℝ) ≤ G^[2] g := by exact_mod_cast aux_le_lem_1922 hG g (by omega)
    exact aeval_lem_41 t y r (by nlinarith) (hrd.trans hg2) (fun k => (hrc k).trans (by nlinarith))
  have hr := aux_lem_1581 hG h_step_8519 (show 2 ≤ 4 by omega) aux_sym_4352
  have aux_sym_2511 : D (aeval t r) = aeval t (derivative r) := by
    rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
  have hr' := aux_lem_16882 hG hL hP hD aux_sym_8921 hH h_step_8519 (s := 2) (by omega) aux_sym_4352 aux_sym_4352 _
    (Or.inr (Or.inr aux_sym_2511.symm))
  have h := of_poly_aeval_lem_15 hG hL hP hD aux_sym_8921 hH h_step_8519 hr hr' aux_sym_8921.1 M hM (le_refl 4) hbase
  refine aux_lem_1581 hG h_step_8519 ?_ h
  have h_step_28705 : M * (P.natDegree * (2 * g + 6)) ≤ g * (g * (2 * g + 6)) :=
    Nat.mul_le_mul hM (Nat.mul_le_mul_right _ aux_sym_8921.1)
  have h_step_16492 : (g + 2) ^ 4 ≤ (g + 2) ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
  have aux_sym_8159 : 4 + g * (g * (2 * g + 6)) ≤ (g + 2) ^ 4 := by
    ring_nf
    nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  omega

end AuxNs3019.AuxNs6255
