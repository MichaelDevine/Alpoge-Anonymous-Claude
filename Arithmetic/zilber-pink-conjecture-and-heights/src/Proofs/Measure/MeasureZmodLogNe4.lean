module
public import Proofs.Measure.MeasureZmodDist68
public import Proofs.Measure.MeasureZmodNnreal35
public import Proofs.Measure.MeasureZmodNnreal37
public import Proofs.Measure.MeasureDistLog11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def auxDef_350 (A : ℕ) (a : Fin A) : Fin A ⊕ {x : Fin A × Fin A // x.2 ≠ a} ≃ Fin A × Fin A where
  toFun := Sum.elim (fun α => (α, a)) Subtype.val
  invFun x := if h : x.2 = a then Sum.inl x.1 else Sum.inr ⟨x, h⟩
  left_inv y := by
    rcases y with α | ⟨x, hx⟩
    · simp
    · simp [hx]
  right_inv x := by
    by_cases h : x.2 = a
    · obtain ⟨α, b⟩ := x
      simp only at h
      subst h
      simp
    · simp [h]

theorem of_zmod_lem_174 {A : ℕ} {Q : Fin A × Fin A → ℕ} [∀ x, NeZero (Q x)]
    {X : (x : Fin A × Fin A) → aux_sym_1797 → ZMod (Q x)} (hX : AuxNs2909 fun o x => X x o) (a : Fin A) :
    AuxNs2909 fun o (α : Fin A) => X (α, a) o := by
  let f : ((x : Fin A × Fin A) → ZMod (Q x)) →+ ((α : Fin A) → ZMod (Q (α, a))) :=
    { toFun := fun g α => g (α, a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro c
    refine ⟨fun x => if h : x.2 = a then cast (congrArg (fun b => ZMod (Q (x.1, b))) h.symm) (c x.1) else 0, ?_⟩
    funext α
    simp [f]
  exact AuxNs2909.comp hX (aux_lem_30302 f hf)

theorem AuxNs1686.AuxNs346.aux_decl_100 {w : AuxNs1686} {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {n A : ℕ}
    (hA : (A : ℝ) ^ 2 ≤ S) {s : Fin A → Nat.Primes → Fin A → ℕ → ℝ → ℝ≥0} {q : Fin A → Fin A → ℕ}
    [∀ a α, NeZero (q a α)] {B e : Fin A → ℝ} (hB : ∀ a, B a ≤ G) (hBs : ∑ a, B a ≤ G)
    (he : ∀ a, e a ≤ 1) (hst : ∀ a, ∀ P ∈ ω.S, ∀ α, AuxNs5949 n (s a P α))
    (hle : ∀ a P α m μ, (s a P α m μ : ℝ) ≤ 1) (h_step_34073 : AuxNs2627 ω S n fun x : Fin A × Fin A => q x.2 x.1)
    (h : ∀ a, w.AuxNs346 ω S n (s a) (q a) (B a) (e a)) :
    w.AuxNs346 ω S n (fun P (x : Fin A × Fin A) => s x.2 P x.1) (fun x : Fin A × Fin A => q x.2 x.1) (∑ a, B a + S ^ 31) (∑ a, e a + 1 / S) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have aux_sym_5406 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ hS1 (by norm_num)
  have aux_sym_6647 : AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rcases Nat.eq_zero_or_pos A with rfl | h_step_51935
  · intro X _
    have h0 : (fun P (x : Fin 0 × Fin 0) => s x.2 P x.1) = 0 := by
      funext P x
      exact x.1.elim0
    rw [h0]
    refine (w.aux_lem_6942 ω hS0 n _).mono ?_ ?_
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
  have h_step_38524 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro P hP
    obtain ⟨aux_sym_5417, hq⟩ := h_step_34073 (⟨0, h_step_51935⟩, ⟨0, h_step_51935⟩)
    have h4 := hq P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.2.one_lt.le
    have hpos : (0 : ℝ) < (P : ℝ) ^ n := by positivity
    have h_step_41701 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hle' : (P : ℝ) ^ n ≤ (q ⟨0, h_step_51935⟩ ⟨0, h_step_51935⟩ : ℝ) := by nlinarith
    calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log (q ⟨0, h_step_51935⟩ ⟨0, h_step_51935⟩ : ℝ) := Real.log_le_log hpos hle'
      _ ≤ S := aux_sym_5417
  have h_step_109 : (A : ℝ) ≤ S := by
    have h1 : (1 : ℝ) ≤ A := by exact_mod_cast h_step_51935
    nlinarith
  have hcard : ((Fintype.card (Fin A × Fin A) : ℕ) : ℝ) ≤ S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  set t : Fin A → Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0 :=
    fun a P x => if x.2 = a then s a P x.1 else 0 with ht
  have h_step_40147 : ∀ a, AuxNs2219 ω S n (t a) := by
    intro a
    refine ⟨fun P hP => ⟨fun x => ?_, fun x m μ => ?_⟩, hcard, h_step_38524⟩
    · by_cases hx : x.2 = a
      · simp only [ht, hx, if_true]
        exact hst a P hP x.1
      · simp only [ht, hx, if_false]
        exact aux_sym_6647
    · by_cases hx : x.2 = a
      · simp only [ht, hx, if_true]
        exact (hle a P x.1 m μ).trans hS1
      · simp only [ht, hx, if_false, Pi.zero_apply, NNReal.coe_zero]
        exact hS0
  have hsum : ∑ a, t a = fun P (x : Fin A × Fin A) => s x.2 P x.1 := by
    funext P x
    simp [ht, Finset.sum_apply]
  have h_step_2092 : AuxNs2219 ω S n (fun P (x : Fin A × Fin A) => s x.2 P x.1) :=
    ⟨fun P hP => ⟨fun x => hst x.2 P hP x.1, fun x m μ => (hle x.2 P x.1 m μ).trans hS1⟩, hcard, h_step_38524⟩
  have h_step_21305 : ∀ a, w.AuxNs346 ω S n (t a) (fun x : Fin A × Fin A => q x.2 x.1) (B a) (e a) := by
    intro a X hX
    have h1 := h a (fun α => X (α, a)) (of_zmod_lem_174 hX a)
    have hsa : AuxNs2219 ω S n (s a) :=
      ⟨fun P hP => ⟨hst a P hP, fun α m μ => (hle a P α m μ).trans hS1⟩, by simpa using h_step_109, h_step_38524⟩
    have h2 := h1.of_nnreal_lem_2 hsa (fun y : {x : Fin A × Fin A // x.2 ≠ a} => aux_sym_1850 (X y.1))
    have aux_sym_7598 : AuxNs2219 ω S n (fun P => Sum.elim (s a P) (0 : {x : Fin A × Fin A // x.2 ≠ a} → ℕ → ℝ → ℝ≥0)) := by
      refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h_step_38524⟩
      · rintro (α | y)
        · exact hst a P hP α
        · exact aux_sym_6647
      · rintro (α | y) m μ
        · exact (hle a P α m μ).trans hS1
        · simpa using hS0
      · rw [Fintype.card_congr (auxDef_350 A a)]
        exact hcard
    have h3 := h2.aux_sym_89 aux_sym_7598 (auxDef_350 A a)
    have e1 : t a = fun P => Sum.elim (s a P) (0 : {x : Fin A × Fin A // x.2 ≠ a} → ℕ → ℝ → ℝ≥0) ∘
        (auxDef_350 A a).symm := by
      funext P x
      by_cases hx : x.2 = a
      · obtain ⟨α, b⟩ := x
        simp only at hx
        subst hx
        simp [ht, auxDef_350]
      · simp [ht, auxDef_350, hx]
    have e2 : (fun x : Fin A × Fin A => aux_sym_1850 (X x)) = Sum.elim (fun α => aux_sym_1850 (X (α, a)))
        (fun y : {x : Fin A × Fin A // x.2 ≠ a} => aux_sym_1850 (X y.1)) ∘ (auxDef_350 A a).symm := by
      funext x
      by_cases hx : x.2 = a
      · obtain ⟨α, b⟩ := x
        simp only at hx
        subst hx
        simp [auxDef_350]
      · simp [auxDef_350, hx]
    rw [e1, e2]
    exact h3
  have hS := AuxNs1686.AuxNs346.aux_sym_39 hreg Finset.univ (by simpa using h_step_109) (fun a _ => h_step_40147 a) (by rw [hsum]; exact h_step_2092)
    h_step_34073 (fun a _ => hB a) hBs (fun a _ => he a) (fun a _ => h_step_21305 a)
  rw [hsum] at hS
  intro X hX
  exact (hS X hX).mono (by linarith) le_rfl

end aux_sym_9833
