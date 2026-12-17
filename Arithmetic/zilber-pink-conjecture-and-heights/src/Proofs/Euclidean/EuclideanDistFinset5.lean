module

public import Proofs.Finset.FinsetOptionDefs2

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs439
open Flat (aux_sym_9435)

theorem aux_lem_4546 {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (X v)] {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → AuxNs119} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → AuxNs119),
      G.val (aux_sym_2072 T y) + c * aux_sym_9435 k - C * aux_sym_9435 k ^ 2 ≤
        G.val (aux_sym_2072 (auxDef_8697 T A) fun p => y p.1 + k p.2)) :
    AuxNs3422 G T y c := by
  intro A _ _ _ k
  have h0 : G.val (aux_sym_2072 (auxDef_8697 T A) fun p => y p.1) ≤ G.val (aux_sym_2072 T y) := by
    rw [aux_eq_lem_15065, aux_eq_lem_13658]
    exact aux_le_lem_8887 G _ fun p => Or.inr ⟨p.1, rfl, le_rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD : 0 < C * aux_sym_9435 k ^ 2 + 1 := by positivity
  obtain ⟨τ, h_step_31128, hτ1, h_step_20134⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ * (C * aux_sym_9435 k ^ 2 + 1) ≤ ε :=
    ⟨_, lt_min one_pos (div_pos hε hD), min_le_left _ _, (le_div_iff₀ hD).1 (min_le_right _ _)⟩
  have h_step_8070 := (G.convex_lem (auxDef_8697 T A)).2 (Set.mem_univ fun p : V × A => y p.1)
    (Set.mem_univ fun p : V × A => y p.1 + k p.2) (sub_nonneg.2 hτ1) h_step_31128.le (sub_add_cancel 1 τ)
  have hy : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
      fun p => y p.1 + τ • k p.2 := by
    funext p; simp only [Pi.add_apply, Pi.smul_apply]; module
  simp only [hy, smul_eq_mul] at h_step_8070
  have hk := h A fun a => τ • k a
  rw [aux_eq_lem_3665 k h_step_31128.le] at hk
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hτ1)]

variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem aux_le_lem_4440 (h : AuxNs3525 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (aux_sym_2072 T (aux_sym_9918 ξ L)) ≤ (L - 1) * logDef_80 T (.inl true) + logDef_80 T (.inl false) +
      integralISupDef T ξ + logDef_80 T (.inl false) * Y ^ 2 / 4 := by
  have hy : Function.update (aux_sym_9918 ξ 1) (.inl true) !₂[0, L] = aux_sym_9918 ξ L := by
    funext v; rcases v with (_ | _) | e <;> simp [aux_sym_9918]
  classical
  have hm := G.move T (aux_sym_9918 ξ 1) (.inl true) !₂[0, L]
    {a : X (.inl true) | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩
  have hd : dist (aux_sym_9918 ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    rw [EuclideanSpace.dist_eq]
    simp [aux_sym_9918, Fin.sum_univ_two]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [hy, G.aux_sym_8423, hd] at hm
  change _ ≤ _ + logDef_80 T (.inl true) * (L - 1) at hm
  have aux_sym_7472 := aux_le_lem_4691 h G one_pos
  norm_num at aux_sym_7472
  linarith

private theorem aux_le_lem_4110 (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (aux_sym_2072 T (aux_sym_9918 ξ L)) ≤
      η * G.val (aux_sym_2072 T (aux_sym_9918 ξ (L / 2))) + L / 2 * G.val (aux_sym_2072 T (aux_sym_9918 ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by linarith
  have h_step_8070 := (G.convex_lem T).2 (Set.mem_univ (aux_sym_9918 ξ (L / 2)))
    (Set.mem_univ (aux_sym_9918 ξ (L + η))) (div_nonneg hη hs.le)
    (div_nonneg (by linarith : (0 : ℝ) ≤ L / 2) hs.le) (by field_simp <;> ring)
  have hy : (η / (L / 2 + η)) • aux_sym_9918 ξ (L / 2) +
      (L / 2 / (L / 2 + η)) • aux_sym_9918 ξ (L + η) = aux_sym_9918 ξ L := by
    funext v; ext i
    rcases v with (_ | _) | e <;> fin_cases i <;> simp [aux_sym_9918] <;> field_simp <;> ring
  simp only [hy, smul_eq_mul, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at h_step_8070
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
  have hc := aux_le_lem_4110 (T := T) (ξ := ξ) (L := L) G (by linarith) hη
  have ho := aux_le_lem_4440 h G (L := L / 2) (by linarith)
  have e : L / 2 * (2 * ((D + δ + Q / 4) / L)) * η = (D + δ + Q / 4) * η := by
    field_simp <;> ring
  refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < L / 2)
  nlinarith [hQ false]

private theorem aux_le_lem_8306 (h_step_17208 : 0 ≤ Q) :
    logDef_80 T (.inl true) - (D + Q / 8) / L ≤ logDef_80 T (.inl false) := by
  have h_step_14704 : 0 < L := by linarith
  have hi := aux_le_lem_4691 h G h_step_14704
  have h1 : logDef_80 T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [hQ false, mul_nonneg (sub_nonneg.2 hL) h_step_17208]
  by_contra hc
  have := mul_lt_mul_of_pos_left (not_le.1 hc) h_step_14704
  linarith [div_mul_cancel₀ (D + Q / 8) h_step_14704.ne']

include h_step_8510 in
private theorem aux_le_lem_6693 (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A]
    {k : A → AuxNs119} {q : A} {ϖ : ℝ} (hk : AuxNs1990 k q ϖ) (aux_sym_8976 : ∃ a, k a 1 = 0) :
    G.val (aux_sym_2072 T (aux_sym_9918 ξ L)) + (logDef_80 T (.inl true) - 4 * (D + δ + Q) / L) * aux_sym_9435 k -
        logDef_80 T (.inl true) / L * aux_sym_9435 k ^ 2 ≤
      G.val (aux_sym_2072 (auxDef_8697 T A) fun p => aux_sym_9918 ξ L p.1 + k p.2) := by
  obtain ⟨a, ha⟩ := aux_sym_8976
  obtain ⟨b, hb⟩ := hk.left
  have h_step_14704 : 0 < L := by linarith
  have ho := aux_le_lem_8496 T (.inl true)
  have h_step_17208 := (mul_nonneg ho (sq_nonneg Y)).trans (hQ true)
  have hV := aux_sym_7701 k
  have hd : ∀ i j n, k i n - k j n ≤ aux_sym_9435 k := fun i j n => by
    rw [aux_eq_lem_11216]
    exact (le_abs_self _).trans ((PiLp.dist_apply_le _ _ n).trans
      (dist_le_lem_373 (Set.finite_range k).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩))
  have h_step_52315 : k q 1 ≤ aux_sym_9435 k := by linarith [hd q a 1]
  have h_step_13073 : ϖ ≤ aux_sym_9435 k := by linarith [hd q b 0, hk.right]
  have hwV : integralDef_3 k ≤ aux_sym_9435 k := by linarith [aux_eq_lem_12809 k, aux_le_lem_4855 k q, (hk.box q).2.2]
  have aux_sym_10335 : (integralDef_5 k + integralDef_3 k) * logDef_80 T (.inl true) = aux_sym_9435 k * logDef_80 T (.inl true) := by
    rw [aux_eq_lem_12809]
  have hY : (Y / L) ^ 2 * logDef_80 T (.inl true) ≤ Q / L / 2 := by
    rw [div_div, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos h_step_14704 2) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right (hQ true) (by linarith : (0 : ℝ) ≤ L * 2),
      mul_nonneg (mul_nonneg h_step_14704.le (sub_nonneg.2 hL)) h_step_17208]
  linarith [aux_le_lem_1094 h G hk h_step_14704, aux_le_lem_9814 h G hL h_step_8510 hQ hf (hk.box q).2.2,
    mul_le_mul_of_nonneg_left (aux_le_lem_8306 h G hL hQ hf h_step_17208) (by linarith [aux_le_lem_10223 k a] : 0 ≤ integralDef_3 k),
    mul_le_mul_of_nonneg_left hwV (div_nonneg (by linarith : 0 ≤ D + Q / 8) h_step_14704.le),
    mul_le_mul_of_nonneg_left h_step_52315 (div_nonneg (by linarith : 0 ≤ D + δ + Q / 4) h_step_14704.le),
    mul_le_mul_of_nonneg_left hY hV,
    mul_le_mul_of_nonneg_left h_step_13073 (mul_nonneg (div_nonneg ho h_step_14704.le) hV),
    mul_nonneg (div_nonneg (by linarith : 0 ≤ D + 2 * δ + 23 * Q / 8) h_step_14704.le) hV,
    show aux_sym_9435 k * (ϖ / L) * logDef_80 T (.inl true) = logDef_80 T (.inl true) / L * aux_sym_9435 k * ϖ by ring,
    show 4 * (D + δ + Q) / L * aux_sym_9435 k = 2 * ((D + δ + Q / 4) / L) * aux_sym_9435 k + (D + Q / 8) / L * aux_sym_9435 k +
      aux_sym_9435 k * (Q / L / 2) + (D + 2 * δ + 23 * Q / 8) / L * aux_sym_9435 k by ring]

include h_step_8510 in
theorem aux_lem_22993 (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    AuxNs3422 G T (aux_sym_9918 ξ L) (logDef_80 T (.inl true) - 4 * (D + δ + Q) / L) := by
  refine aux_lem_4546 (C := logDef_80 T (.inl true) / L)
    (div_nonneg (aux_le_lem_8496 _ _) (by linarith)) fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨m, hm⟩ := Finite.exists_min fun a => k a 1
  have hs := aux_le_lem_6693 h G hL h_step_8510 hQ hf hD hδ (k := fun a => k a + !₂[-k q 0, -k m 1]) (q := q)
    (ϖ := k q 0 - k b 0) ⟨fun a => ⟨by simp; linarith [hb a], by simp; linarith [hq a],
      by simp; linarith [hm a]⟩, ⟨b, by simp; ring⟩, by simp⟩ ⟨m, by simp⟩
  have ht := G.aux_decl_183 (aux_sym_2072 (auxDef_8697 T A) fun p => aux_sym_9918 ξ L p.1 + k p.2) !₂[-k q 0, -k m 1]
  change G.val (aux_sym_2072 (auxDef_8697 T A) fun p => aux_sym_9918 ξ L p.1 + k p.2 + _) = _ at ht
  simp only [add_assoc] at ht
  rwa [aux_eq_lem_15364, ht] at hs

end sum

end aux_sym_4249.AuxNs65.AuxNs439
