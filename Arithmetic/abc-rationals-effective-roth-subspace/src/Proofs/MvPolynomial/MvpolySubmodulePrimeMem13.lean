import Proofs.General.AuxModule143

open MvPolynomial
noncomputable section
namespace aux_sym_4781.AuxNs2032.AuxNs5978
open aux_sym_5167
open aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

private theorem aux_mem_lem_853 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {v : Fin 3}
    {e : ℕ} {g g' : ℝ}
    {P : AuxStruct4 K (auxDef_2553 2 (m + 1))} (h : P ∈ submoduleComapIInfDef_2 p K m v e g) (hg : g' ≤ g) :
        P ∈ submoduleComapIInfDef_2 p K m v e g' := by
  refine aux_iff_lem_488.2 fun I => ?_
  have hI := aux_iff_lem_488.1 h I
  rw [submoduleDef_121, mem_restrictSupport_iff] at hI ⊢
  intro a ha
  exact (sub_le_sub_right hg _).trans (hI ha)

private theorem mem_of_prime_lem_28 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m d i N : ℕ}
    {P : AuxStruct4 K (auxDef_2553 2 (m + 1))} (hr : r < p) (hi : 1 ≤ i) (hPN : P ∈ submoduleDef_85 p _ K 1 N)
    (h_step_48230 : ∀ j : Fin 2, P ∈ submoduleDef_45 p _ K (aux_sym_5845 {j}) (N - d - i))
    (h_step_22719 : ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ submoduleComapIInfDef_2 p K m v e ((e - 1) * d))
    {I : aux_sym_87 (auxDef_2553 2 (m + 1))} (hI : aux_sym_377 p 1 I ≤ 4 * m + 3) :
        D p K I P ∈ submoduleIInfDef p K r m d N := by
  have h1 : 0 ≤ aux_sym_377 p 1 I := aux_le_lem_931 (fun _ => zero_le_one) I
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  simp only [submoduleIInfDef, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨⟨?_, fun j => ?_⟩, fun v e he aux_sym_3326 => ?_⟩
  · have hD := aux_mem_lem_2196 I (aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 hPN a ha).le)
    exact aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hD a ha).trans (by linarith)
  · have hj : 0 ≤ aux_sym_377 p (aux_sym_5845 {j}) I := aux_le_lem_931
      (fun l => by unfold aux_sym_5845; split_ifs <;> norm_num) I
    have hD := aux_mem_lem_2196 I (h_step_48230 j)
    exact aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hD a ha).trans (by linarith)
  · have hpe : ¬ p ∣ e := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    refine aux_mem_lem_853 (aux_mem_lem_1656 (h_step_22719 v e hpe) I) ?_
    have : (0 : ℝ) ≤ e + m + 1 := by positivity
    nlinarith

theorem aux_lem_16254 : AuxNs2236 := by
  intro aux elim r m d i N T hT hm hi hN h_step_4520 p _ hr hκ
  obtain ⟨P, hP0, hPN, h_step_48230, h_step_22719⟩ := aux p (aux_sym_7932 p) m d i N T hT hm hi h_step_4520
  obtain ⟨h, δ, aux_sym_8602, hh, hδ, hI⟩ := elim p (aux_sym_7932 p) 2 m N P N hN hκ hP0 hPN le_rfl
  refine ⟨h, δ, aux_sym_8602, hh, hδ, ?_⟩
  refine Submodule.span_le.2 ?_ (submodule_le_lem_8 hPN (mem_of_mvpoly_lem_114 (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine Submodule.mul_mem_mul (mem_of_prime_lem_28 hr hi hPN h_step_48230 h_step_22719 ?_) hA
  push_cast at hIc
  linarith

end aux_sym_4781.AuxNs2032.AuxNs5978
