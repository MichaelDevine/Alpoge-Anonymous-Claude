module

public import Proofs.Finset.FinsetOptionDefs

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs439
open Flat (aux_sym_9435)

theorem aux_lem_4546 {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V] [∀ v, Fintype (X v)]
    {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → AuxNs119} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → AuxNs119),
      G.val (aux_sym_2072 T y) + c * aux_sym_9435 k - C * aux_sym_9435 k ^ 2 ≤ G.val (aux_sym_2072 (auxDef_8697 T A) fun p => y p.1 + k p.2)) :
    AuxNs3422 G T y c := by
  intro A _ _ _ k
  have start : G.val (aux_sym_2072 (auxDef_8697 T A) fun p => y p.1) ≤ G.val (aux_sym_2072 T y) := by
    rw [aux_eq_lem_15065, aux_eq_lem_13658]
    exact aux_le_lem_8887 G _ fun p => .inr ⟨p.1, rfl, le_rfl⟩
  have key : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → G.val (aux_sym_2072 T y) + c * aux_sym_9435 k ≤
      G.val (aux_sym_2072 (auxDef_8697 T A) fun p => y p.1 + k p.2) + τ * (C * aux_sym_9435 k ^ 2) := fun τ h0 h1 => by
    have conv := (G.convex_lem (auxDef_8697 T A)).2 (Set.mem_univ fun p => y p.1) (Set.mem_univ fun p => y p.1 + k p.2)
      (sub_nonneg.2 h1) h0.le (sub_add_cancel 1 τ)
    have e : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
        fun p => y p.1 + τ • k p.2 := by
      funext p
      simp only [Pi.add_apply, Pi.smul_apply]
      module
    have small := h A fun a => τ • k a
    rw [aux_eq_lem_3665 k h0.le] at small
    simp only [e, smul_eq_mul] at conv
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [mul_le_mul_of_nonneg_left start (sub_nonneg.2 h1)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < C * aux_sym_9435 k ^ 2 + 1 := by positivity
  refine (key (min 1 (ε / (C * aux_sym_9435 k ^ 2 + 1))) (lt_min one_pos (div_pos hε hpos)) (min_le_left ..)).trans ?_
  have h1 := (le_div_iff₀ hpos).1 (min_le_right 1 (ε / (C * aux_sym_9435 k ^ 2 + 1)))
  linarith [lt_min one_pos (div_pos hε hpos)]

variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem aux_le_lem_4440 (h : AuxNs3525 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (aux_sym_2072 T (aux_sym_9918 ξ L)) ≤ (L - 1) * logDef_80 T (.inl true) + logDef_80 T (.inl false) + integralISupDef T ξ +
      logDef_80 T (.inl false) * Y ^ 2 / 4 := by
  classical
  have move := G.move T (aux_sym_9918 ξ 1) (.inl true) !₂[0, L] {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  have e : Function.update (aux_sym_9918 ξ 1) (.inl true) !₂[0, L] = aux_sym_9918 ξ L := by
    funext v
    rcases v with (_ | _) | e <;> simp [aux_sym_9918]
  have hd : dist (aux_sym_9918 ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    simp [aux_sym_9918, EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 hL)]
  rw [e, G.aux_sym_8423, hd] at move
  have aux_sym_7472 := aux_le_lem_4691 h G one_pos
  unfold logDef_80 at aux_sym_7472 ⊢
  linarith

private theorem aux_le_lem_4110 (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (aux_sym_2072 T (aux_sym_9918 ξ L)) ≤
      η * G.val (aux_sym_2072 T (aux_sym_9918 ξ (L / 2))) + L / 2 * G.val (aux_sym_2072 T (aux_sym_9918 ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by positivity
  have conv := (G.convex_lem T).2 (Set.mem_univ (aux_sym_9918 ξ (L / 2))) (Set.mem_univ (aux_sym_9918 ξ (L + η)))
    (div_nonneg hη hs.le) (div_nonneg (half_pos hL).le hs.le) (by field_simp; ring)
  have e : (η / (L / 2 + η)) • aux_sym_9918 ξ (L / 2) + (L / 2 / (L / 2 + η)) • aux_sym_9918 ξ (L + η) =
      aux_sym_9918 ξ L := by
    ext ((_ | _) | e) i <;> fin_cases i <;> simp [aux_sym_9918] <;> field_simp <;> ring
  simp only [e, smul_eq_mul] at conv
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at conv
  linarith

section sum
variable (h : AuxNs3525 T ξ Y Γ ρ) (G : Flat) {L D δ Q : ℝ} (hL : 2 ≤ L)
  (h_step_8510 : logDef_80 T (.inl false) ≤ logDef_80 T (.inl true) + δ) (hQ : ∀ s, logDef_80 T (.inl s) * Y ^ 2 ≤ Q)
  (hf : L * logDef_80 T (.inl true) + integralISupDef T ξ - D ≤ G.val (aux_sym_2072 T (aux_sym_9918 ξ L)))
include h hL hQ hf

include h_step_8510 in
private theorem aux_le_lem_9814 {η : ℝ} (hη : 0 ≤ η) :
    G.val (aux_sym_2072 T (aux_sym_9918 ξ L)) + (logDef_80 T (.inl true) - 2 * ((D + δ + Q / 4) / L)) * η ≤
      G.val (aux_sym_2072 T (aux_sym_9918 ξ (L + η))) := by
  have h_step_14704 : 0 < L := by linarith
  have aux_sym_8482 : G.val (aux_sym_2072 T (aux_sym_9918 ξ (L / 2))) ≤
      G.val (aux_sym_2072 T (aux_sym_9918 ξ L)) - L / 2 * logDef_80 T (.inl true) + L * ((D + δ + Q / 4) / L) := by
    rw [mul_div_cancel₀ _ h_step_14704.ne']
    linarith [aux_le_lem_4440 h G (L := L / 2) (by linarith), hQ false]
  refine le_of_mul_le_mul_left ?_ (half_pos h_step_14704)
  linarith [aux_le_lem_4110 (T := T) (ξ := ξ) G h_step_14704 hη, mul_le_mul_of_nonneg_left aux_sym_8482 hη]

private theorem aux_le_lem_8306 (h_step_17208 : 0 ≤ Q) : logDef_80 T (.inl true) - (D + Q / 8) / L ≤ logDef_80 T (.inl false) := by
  have h_step_14704 : 0 < L := by linarith
  have h1 : logDef_80 T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 :=
    div_le_div₀ h_step_17208 (hQ false) (by norm_num) (by linarith)
  rw [sub_le_comm, le_div_iff₀ h_step_14704]
  linarith [aux_le_lem_4691 h G h_step_14704]

include h_step_8510 in
private theorem aux_le_lem_6693 (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A] {k : A → AuxNs119} {q : A}
    {ϖ : ℝ} (hk : AuxNs1990 k q ϖ) (aux_sym_8976 : ∃ a, k a 1 = 0) :
    G.val (aux_sym_2072 T (aux_sym_9918 ξ L)) + (logDef_80 T (.inl true) - 4 * (D + δ + Q) / L) * aux_sym_9435 k -
        logDef_80 T (.inl true) / L * aux_sym_9435 k ^ 2 ≤ G.val (aux_sym_2072 (auxDef_8697 T A) fun p => aux_sym_9918 ξ L p.1 + k p.2) := by
  have h_step_14704 : 0 < L := by linarith
  have hout := aux_le_lem_8496 T (.inl true)
  have h_step_17208 : 0 ≤ Q := (mul_nonneg hout (sq_nonneg Y)).trans (hQ true)
  have hη := (hk.box q).2.2
  have hsplit := aux_eq_lem_12809 k
  have aux_sym_10764 := aux_le_lem_4855 k q
  have aux_sym_8976 : 0 ≤ integralDef_3 k := by simpa [aux_sym_8976.choose_spec] using aux_le_lem_10223 k aux_sym_8976.choose
  have hV := aux_sym_7701 k
  have hϖ : ϖ ≤ aux_sym_9435 k := by
    obtain ⟨a, ha⟩ := hk.left
    have h1 := PiLp.dist_apply_le (k q) (k a) 0
    rw [hk.right, ha, Real.dist_eq, zero_sub, neg_neg, abs_of_nonneg hk.aux_sym_189] at h1
    exact h1.trans (aux_eq_lem_11216 k ▸ dist_le_lem_373 (Set.finite_range k).isBounded ⟨q, rfl⟩ ⟨a, rfl⟩)
  have e1 : (D + δ + Q / 4) / L * k q 1 ≤ (D + δ + Q / 4) / L * aux_sym_9435 k := by gcongr; linarith
  have e2 : (D + Q / 8) / L * integralDef_3 k ≤ (D + Q / 8) / L * aux_sym_9435 k := by gcongr; linarith
  have aux_sym_7858 : aux_sym_9435 k * (Y / L) ^ 2 * logDef_80 T (.inl true) ≤ Q / 2 / L * aux_sym_9435 k := by
    have : logDef_80 T (.inl true) * Y ^ 2 / L / L ≤ Q / 2 / L := by gcongr; exact hQ true
    calc _ = logDef_80 T (.inl true) * Y ^ 2 / L / L * aux_sym_9435 k := by ring
      _ ≤ _ := by gcongr
  have aux_sym_755 : aux_sym_9435 k * (ϖ / L) * logDef_80 T (.inl true) ≤ logDef_80 T (.inl true) / L * aux_sym_9435 k ^ 2 :=
    calc _ ≤ aux_sym_9435 k * (aux_sym_9435 k / L) * logDef_80 T (.inl true) := by gcongr
      _ = _ := by ring
  have total : (2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L) * aux_sym_9435 k ≤ 4 * (D + δ + Q) / L * aux_sym_9435 k := by
    have : 2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L = (3 * D + 2 * δ + 9 * Q / 8) / L := by ring
    rw [this]
    gcongr
    linarith
  have h_step_33057 : aux_sym_9435 k * logDef_80 T (.inl true) = (integralDef_5 k + integralDef_3 k) * logDef_80 T (.inl true) := by rw [hsplit]
  linarith [aux_le_lem_1094 h G hk h_step_14704, aux_le_lem_9814 h G hL h_step_8510 hQ hf hη,
    mul_le_mul_of_nonneg_left (aux_le_lem_8306 h G hL hQ hf h_step_17208) aux_sym_8976]

include h_step_8510 in
theorem aux_lem_22993 (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    AuxNs3422 G T (aux_sym_9918 ξ L) (logDef_80 T (.inl true) - 4 * (D + δ + Q) / L) := by
  refine aux_lem_4546 (C := logDef_80 T (.inl true) / L) (div_nonneg (aux_le_lem_8496 ..) (by linarith))
    fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨l, hl⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 1
  let c : AuxNs119 := !₂[-k q 0, -k b 1]
  have hk : AuxNs1990 (fun a => k a + c) q (k q 0 - k l 0) :=
    ⟨fun a => by simp [c, hq a, hl a, hb a], ⟨l, by simp [c]; ring⟩, by simp [c]⟩
  have h1 := aux_le_lem_6693 h G hL h_step_8510 hQ hf hD hδ hk ⟨b, by simp [c]⟩
  have h2 := G.aux_decl_183 (aux_sym_2072 (auxDef_8697 T A) fun p => aux_sym_9918 ξ L p.1 + k p.2) c
  simp only [aux_eq_lem_15364, ← add_assoc] at h1
  exact h1.trans h2.le

end sum

end aux_sym_4249.AuxNs65.AuxNs439
