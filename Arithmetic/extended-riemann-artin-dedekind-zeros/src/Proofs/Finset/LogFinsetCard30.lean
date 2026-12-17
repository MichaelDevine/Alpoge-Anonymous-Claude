module

public import Proofs.Finset.FinsetSumProd14
public import Proofs.Finset.LogFinsetSum7
import Proofs.Finset.FinsetSumProdEq6

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs3701
set_option linter.unusedSectionVars false
variable {V A : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (X v)]
  {m ν : ℕ} {Y E : (∀ v, X v) → ℚ} (r : (V → Fin m) → A → ∀ v, Fin ν → X v)
  {θ : (V → Fin m) → A → ℚ}

variable (Y E θ) in
def pattern (c : (V → Fin (m + 1)) → Fin (ν + 1)) : (∀ s : aux_sym_311 V m, Fin ν → X s.1.2) → ℚ :=
  aux_sym_10858 (Ξ := fun v => Fin ν → X v) r θ fun t => aux_sym_4681 Y E ν (c t)

variable (Y E θ) in
def aux_sym_9164 (k : ℝ) : (∀ s : aux_sym_311 V m, Fin ν → X s.1.2) → ℚ :=
  ∑ c : (V → Fin (m + 1)) → Fin (ν + 1), if k ≤ ∑ t, ((c t : ℕ) : ℝ) then pattern Y E r θ c else 0

private theorem sum_lem_29 {ι : Type} [Fintype ι] {f : ι → ℚ} {D : ℚ} (h : ∀ i, ∃ n : ℤ, f i = D * n) :
    ∃ n : ℤ, ∑ i, f i = D * n := by
  choose n hn using h
  exact ⟨∑ i, n i, by simp [hn, mul_sum]⟩

section integers
variable (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1)
include hθ

private theorem sum_eq_lem_229 (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n)
    (c : (V → Fin (m + 1)) → Fin (ν + 1)) (x : ∀ s : aux_sym_311 V m, Fin ν → X s.1.2) :
    ∃ n : ℤ, pattern Y E r θ c x = N ^ (∑ t, (ν - (c t : ℕ))) * n :=
  sum_eq_lem_444 r hθ (fun t => aux_eq_lem_13037 hY hE ν (c t)) x

theorem aux_lem_18193 (hY : Integral Y) (hE : Integral E) (k : ℝ) : Integral (aux_sym_9164 Y E r θ k) := by
  intro x
  rw [aux_sym_9164, Finset.sum_apply]
  refine (sum_lem_29 (D := 1) fun c => ?_).imp fun n h => h.trans (one_mul _)
  split_ifs
  · obtain ⟨n, hn⟩ := sum_eq_lem_229 r hθ hY (E := E) (N := 1) (fun x => by simpa using hE x) c x
    exact ⟨n, by simp [hn]⟩
  · exact ⟨0, by simp⟩

theorem of_card_lem_106 (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n) {k : ℝ} {e : ℕ}
    (he : e + k ≤ ν * (m + 1) ^ Fintype.card V) (x : ∀ s : aux_sym_311 V m, Fin ν → X s.1.2) :
    ∃ n : ℤ, aux_sym_10858 (Ξ := fun v => Fin ν → X v) r θ (fun _ => aux_sym_9569 ν (Y + E)) x - aux_sym_9164 Y E r θ k x =
      N ^ e * n := by
  rw [sum_eq_lem_655, sum_eq_lem_251, aux_sym_9164, Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
  refine sum_lem_29 fun c => ?_
  split_ifs with hc
  · exact ⟨0, by simp [pattern]⟩
  · obtain ⟨n, hn⟩ := sum_eq_lem_229 r hθ hY hE c x
    have : (e : ℝ) ≤ ∑ t, ((ν - (c t : ℕ) : ℕ) : ℝ) := by
      simp [Nat.cast_sub, Fin.is_le, sum_sub_distrib]
      linarith [not_le.mp hc]
    refine ⟨N ^ (∑ t, (ν - (c t : ℕ)) - e) * n, ?_⟩
    rw [Pi.zero_apply, sub_zero]
    refine hn.trans ?_
    push_cast
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by exact_mod_cast this)]

theorem card_le_lem_317 {M : ℝ} (hM : ∀ x, |(Y x : ℝ)| + |(E x : ℝ)| ≤ M) (aux_sym_7333 : 0 ≤ M) (k : ℝ)
    (x : ∀ s : aux_sym_311 V m, Fin ν → X s.1.2) : |(aux_sym_9164 Y E r θ k x : ℝ)| ≤
      (Fintype.card A : ℝ) ^ m ^ Fintype.card V * ((2 * M) ^ (m + 1) ^ Fintype.card V) ^ ν := by
  rw [aux_sym_9164, Finset.sum_apply, Rat.cast_sum, pow_right_comm (2 * M), mul_pow]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _c : (V → Fin (m + 1)) → Fin (ν + 1), ∑ _z : (V → Fin m) → A,
        (M ^ ν) ^ (m + 1) ^ Fintype.card V := by
        refine sum_le_sum fun c _ => ?_
        split_ifs
        · refine (sum_prod_le_lem_6 r hθ _ x).trans (sum_le_sum fun z _ => ?_)
          refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t _ =>
            aux_le_lem_7366 hM ν _ _).trans_eq ?_
          rw [prod_const, card_univ, Fintype.card_fun, Fintype.card_fin]
        · simp only [Pi.zero_apply, Rat.cast_zero, abs_zero]
          positivity
    _ ≤ _ := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [mul_left_comm, ← mul_pow (ν + 1 : ℝ)]
        gcongr
        exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self

end integers

theorem log_card_le_lem_79 (F : Flat) (y : V → AuxNs119) {β η : ℝ} (hη : 0 ≤ η)
    (hY : Y ≠ 0 → F.val (aux_sym_2072 Y y) ≤ β - η) (hE : E ≠ 0 → F.val (aux_sym_2072 E y) ≤ β) {k : ℝ}
    (h : aux_sym_9164 Y E r θ k ≠ 0) :
    F.val (aux_sym_2072 (aux_sym_9164 Y E r θ k) fun s => sumDef_135 y s.1) ≤
      ν * (m + 1) ^ Fintype.card V * (β + F.g y * Real.log 2) - k * η +
        (F.g fun s : aux_sym_311 V m => sumDef_135 y s.1) *
          ((m + 1) ^ Fintype.card V * Real.log (ν + 1)) := by
  refine (F.aux_lem_504 _ _ (s := ν * (m + 1) ^ Fintype.card V * (β + F.g y * Real.log 2) - k * η)
    (fun c hc => ?_) h).trans_eq ?_
  · split_ifs at hc ⊢ with hk
    · refine (sum_le_lem_27 r θ y F hc).trans ((sum_le_sum fun t _ =>
        log_le_lem_633 F.toAuxStruct18 y hY hE (aux_ne_zero_lem_174 r θ hc t)).trans ?_)
      rw [sum_sub_distrib, sum_const, card_univ, ← sum_mul, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_fin]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hk hη]
    · exact absurd rfl hc
  · simp [Real.log_pow]

end aux_sym_4249.AuxNs65.AuxNs3701
