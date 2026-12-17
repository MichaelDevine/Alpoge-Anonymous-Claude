import Proofs.General.AuxLemmas744

open NumberField Module aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
open Cone AuxNs3968

private theorem aux_lem_11808 (aux_sym_10018 : aux_sym_279.numberFieldPlaceAlgHomDef_4) {g n r r' : ℕ} {ε ε' B B' : ℝ}
    (h : MarkedHeightAt2 g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : MarkedHeightAt2 g n r' ε' B' := by
  intro F _ _ hF A χ S hA hχ hS
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A χ S hA hχ hS
  refine ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans ?_⟩
  have p := (aux_sym_10018.1 F S S).1
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

private theorem aux_sym_7553 {Q : System} {s s' : ℕ} (h : Q.AuxNs32 s) (hs : s ≤ s') : Q.AuxNs32 s' :=
  have b : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, aux_sym_388 s P → aux_sym_388 s' P := fun hP =>
    ⟨hP.1.trans hs, hP.2.trans (Nat.pow_le_pow_right two_pos hs)⟩
  ⟨h.1.trans hs, fun i => ⟨b (h.2 i).1, fun S => ⟨b ((h.2 i).2 S).1, b ((h.2 i).2 S).2⟩⟩⟩

private theorem aux_sym_3933 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega : b < b + 2) ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem aux_le_lem_8272 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b k : ℕ} (hk : k ≤ b + 2) : (b + 2) ^ k ≤ G b :=
  (Nat.pow_le_pow_right (by omega) hk).trans (hG.2 b)

private theorem aux_le_lem_9459 {f : ℕ → ℕ} (hf : ∀ b, b < f b) (b k : ℕ) : b + k ≤ f^[k] b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := hf (f^[k] b)
    omega

private theorem aux_le_lem_5421 {f : ℕ → ℕ} (hf : ∀ b, b < f b) {k k' : ℕ} (h : k ≤ k') (b : ℕ) :
    f^[k] b ≤ f^[k'] b :=
  Function.monotone_iterate_of_id_le (fun x => (hf x).le) h b

private theorem aux_le_lem_8447 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + 99 ≤ aux_sym_1727 G b := by
  have h₁ := aux_le_lem_9459 (aux_sym_3933 hG) b (G^[99] b)
  have h₂ := aux_le_lem_9459 (aux_sym_3933 hG) b 99
  show b + 99 ≤ G^[G^[99] b] b
  omega

private theorem aux_mono_lem_78 {G : ℕ → ℕ} (hG : aux_sym_8606 G) : Monotone (aux_sym_1727 G) := by
  intro b b' h
  show G^[G^[99] b] b ≤ G^[G^[99] b'] b'
  exact ((hG.1.iterate _) h).trans (aux_le_lem_5421 (aux_sym_3933 hG) ((hG.1.iterate 99) h) b')

private theorem aux_le_lem_2545 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g s : ℕ} (hg : g ≤ s) :
    G (aux_sym_1727 G s) + aux_sym_1727 G s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ aux_sym_1727 (aux_sym_1727 G) s := by
  have inc := aux_sym_3933 hG
  have hJs := aux_le_lem_8447 hG s
  set J := aux_sym_1727 G s with aux_sym_5952
  set G₂ := G (G J) with hG₂
  have e₁ : 4 * g + 4 ≤ (J + 2) ^ 2 := by nlinarith
  have e₂ : (4 * g + 4) ^ 2 ≤ G J := (Nat.pow_le_pow_left e₁ 2).trans (by
    rw [← pow_mul]
    exact aux_le_lem_8272 hG (by omega))
  have e₃ : (4 * g + 2) ^ 4 ≤ G J := by
    have : (4 * g + 2) ^ 4 ≤ ((J + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    refine this.trans ?_
    rw [← pow_mul]
    exact aux_le_lem_8272 hG (by omega)
  have two : 2 ^ (4 * g + 4) ^ 2 ≤ G₂ := by
    set x := (4 * g + 4) ^ 2
    calc 2 ^ x ≤ (x + 2) ^ x := Nat.pow_le_pow_left (by omega) x
      _ ≤ G x := aux_le_lem_8272 hG (by omega)
      _ ≤ G₂ := hG.1 e₂
  have fac : small g ≤ G₂ := by
    set y := (4 * g + 2) ^ 4
    calc small g = y.factorial := rfl
      _ ≤ y ^ y := Nat.factorial_le_pow y
      _ ≤ (y + 2) ^ y := Nat.pow_le_pow_left (by omega) y
      _ ≤ G y := aux_le_lem_8272 hG (by omega)
      _ ≤ G₂ := hG.1 e₃
  have aux_sym_7269 : 3 * J + 1 ≤ G₂ := by
    have : (J + 2) ^ 2 ≤ G J := aux_le_lem_8272 hG (by omega)
    have := inc (G J)
    nlinarith
  have one : G J ≤ G₂ := (inc _).le
  have three : G (aux_sym_1727 G s) + J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ G^[3] J := by
    have aux_sym_2160 : G₂ * G₂ ≤ G G₂ := by
      rw [← pow_two]
      exact (Nat.pow_le_pow_left (by omega) 2).trans (aux_le_lem_8272 hG (by omega))
    have : J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ J * (3 * G₂) := Nat.mul_le_mul_left _ (by omega)
    calc G J + J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ (3 * J + 1) * G₂ := by nlinarith
      _ ≤ G₂ * G₂ := Nat.mul_le_mul_right _ aux_sym_7269
      _ ≤ G G₂ := aux_sym_2160
      _ = G^[3] J := rfl
  have four : G^[3] J ≤ aux_sym_1727 G J := by
    show G^[3] J ≤ G^[G^[99] J] J
    have := aux_le_lem_9459 inc J 99
    exact aux_le_lem_5421 inc (by omega) J
  have aux_sym_9019 : aux_sym_1727 G J ≤ aux_sym_1727 (aux_sym_1727 G) s := by
    show (aux_sym_1727 G)^[2] s ≤ (aux_sym_1727 G)^[(aux_sym_1727 G)^[99] s] s
    have h_step_3314 : ∀ b, b < aux_sym_1727 G b := fun b => by have := aux_le_lem_8447 hG b; omega
    have := aux_le_lem_9459 h_step_3314 s 99
    exact aux_le_lem_5421 h_step_3314 (by omega) s
  exact three.trans (four.trans aux_sym_9019)

theorem aux_lem_9414 : auxDef_10114 := by
  intro aux_sym_5141 aux_sym_10631 aux_sym_8186 aux_sym_4531 h_step_22333 G hG height s g n pos hgn
  have hg : g ≤ s := le_of_add_le_left hgn
  have le : s ≤ aux_sym_1727 G s := by have := aux_le_lem_8447 hG s; omega
  have h := h_step_22333 g n (aux_sym_1727 G s) (1 / ((aux_sym_1727 G s : ℕ) + 1)) (G (aux_sym_1727 G s)) pos fun S hS => by
    obtain ⟨Q, co, cell, hQ, size⟩ := aux_sym_10631 G (aux_sym_1727 G) ⟨hG, fun _ => le_rfl⟩ g n S pos hS
    exact ⟨Q, co, cell, hQ, height _ Q (aux_sym_7553 size (aux_mono_lem_78 hG hgn)) (aux_sym_8186 g n S Q co cell pos hQ)
      (aux_sym_4531 g n S Q co cell pos hQ)⟩
  refine aux_lem_11808 aux_sym_5141.aux_sym_10018 h le (by gcongr) ?_
  exact_mod_cast aux_le_lem_2545 hG hg

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
