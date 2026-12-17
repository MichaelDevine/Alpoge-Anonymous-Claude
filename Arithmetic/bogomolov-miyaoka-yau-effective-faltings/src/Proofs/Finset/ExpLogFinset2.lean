import Proofs.General.AuxLemmas118
import Proofs.General.CardLe7
import Proofs.General.AuxLemmas511

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125 AuxNs451 expSumDef_2 auxDef_9197 expDef_17 auxDef_9678)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs6484

variable {𝒜 : Type}

def finsetDef_45 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → auxDef_263) (t : Finset 𝒜) : 𝒜 → auxDef_263 :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0

theorem aux_eq_lem_4172 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → auxDef_263) : finsetDef_45 f Z ∅ = Z := by
  funext α ω
  simp [finsetDef_45]

theorem finset_eq_lem_147 [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → auxDef_263) :
    finsetDef_45 f Z Finset.univ = aux_sym_387 (fun v => v + f v) Z := by
  funext α ω
  simp [finsetDef_45, aux_sym_387]

theorem eq_of_finset_lem_369 [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (aux_sym_706 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → auxDef_263) (t : Finset 𝒜) (ω : aux_sym_1797) {β : 𝒜} (hβ : β ∉ s) : finsetDef_45 f Z t β ω = Z β ω := by
  simp [finsetDef_45, aux_sym_706 _ β hβ]

theorem eq_of_finset_lem_354 [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (aux_sym_6822 : ∀ α, DependsOn (fun v => f v α) sᶜ) (aux_sym_706 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → auxDef_263) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) :
    finsetDef_45 f Z (insert a t) = Function.update (finsetDef_45 f Z t) a
      (fun ω => finsetDef_45 f Z t a ω + f (fun β => finsetDef_45 f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => finsetDef_45 f Z t β ω) a = f (fun β => Z β ω) a :=
    aux_sym_6822 a fun β hβ => eq_of_finset_lem_369 aux_sym_706 Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [finsetDef_45, ha]
  · simp [finsetDef_45, h]

theorem aux_lem_27507 {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (aux_sym_6822 : ∀ α, DependsOn (fun v => f v α) sᶜ) (aux_sym_706 : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) :
    DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (aux_sym_6822 a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [aux_sym_706 v a ha, aux_sym_706 w a ha]

theorem exp_card_of_finset_lem [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : expDef_17) {Z : 𝒜 → auxDef_263} {z : 𝒜 → ℝ} {x : ℝ}
    (aux_sym_5944 : AuxNs6477 Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (aux_sym_6822 : ∀ α, DependsOn (fun v => f v α) sᶜ) (aux_sym_706 : ∀ v, ∀ α ∉ s, f v α = 0)
    (aux_sym_903 : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) →
      ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : AuxNs6477 (finsetDef_45 f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [aux_eq_lem_4172] using aux_sym_5944
  | insert a t ha ih =>
    have h := hAdd (finsetDef_45 f Z t) z _ ih a (fun v => f v a)
      (aux_lem_27507 aux_sym_6822 aux_sym_706 a) (Real.exp (z a - x)) fun v aux_sym_6589 => aux_sym_903 v aux_sym_6589 a
    rw [← eq_of_finset_lem_354 aux_sym_6822 aux_sym_706 Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem exp_le_lem_70 {p : ℕ} (hp : 0 < p) {aux_sym_8911 : ℝ} (h : Real.log p ≤ aux_sym_8911) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * aux_sym_8911) := by
  have h1 : (p : ℝ) ≤ Real.exp aux_sym_8911 := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n

theorem exp_card_le_lem_6 [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) :
    ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end AuxNs6484

open AuxNs6484 in
theorem aux_lem_10323 : auxDef_8987 := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, h_step_11635, h_step_33646, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h_step_10581⟩ := aux_sym_5167.E.aux_lem_24737
  intro 𝒜 _ _ Z z x aux_sym_5944
  refine ⟨fun {A} {n} S hx => ?_, fun s f aux_sym_6822 aux_sym_706 aux_sym_903 => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := h_step_11635 Z z 0 aux_sym_5944 (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : AuxNs451 Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.aux_sym_8911 - x)) := by
      unfold AuxNs451 at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact exp_card_le_lem_6 hx (exp_le_lem_70 hp (S.hP P hP).2 n)
    exact h_step_33646 _ Z _ aux_sym_5944.1 hR'
  · obtain ⟨g, hg⟩ := h_step_10581 Z _ z 0 _ aux_sym_5944 (exp_card_of_finset_lem hAdd aux_sym_5944 aux_sym_6822 aux_sym_706 aux_sym_903 Finset.univ)
    refine ⟨g, ?_⟩
    rw [finset_eq_lem_147] at hg
    unfold aux_sym_10349 at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring

end aux_sym_5167.aux_sym_10058.AuxNs4887
