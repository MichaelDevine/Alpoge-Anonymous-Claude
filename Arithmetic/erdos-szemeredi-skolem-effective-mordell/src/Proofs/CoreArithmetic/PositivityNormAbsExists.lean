import Proofs.CoreArithmetic.PositivityInjNeZero
import Proofs.CoreArithmetic.PositivityNormExistsPred10

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

def IsNormAbsExistsPred10 (a b c g κ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a' : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a' u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      dominantCount β Q = 6 → ¬IsCriticalClass 7 β Q → ¬IsStableClass β Q → ¬IsOscillatingClass β Q →
        ∃ (l z : ℂ) (A B C g₀ : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 1 / ((a k H : ℝ) + 1) ≤ A ∧
          A ≤ b k H ∧ |B| ≤ b k H ∧ |C| ≤ c k H ∧
          (∀ q : ℕ, 0 < q → 1 / ((κ k H : ℝ) + 1) ^ q ≤ ‖l ^ q - 1‖) ∧
          (∀ m : ℕ, l ^ m ≠ z → 1 / ((κ k H : ℝ) + 1) ^ (m + 1) ≤ ‖l ^ m - z‖) ∧
          (1 / ((g k H : ℝ) + 1) ≤ -g₀ ∨ (g₀ = 0 ∧ 7 * A ≤ |B|)) ∧
          ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m = dominantModulus β ^ m *
            ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im + g₀)

def IsComputableExistsPred132 : Prop :=
  ∃ a b c g κ : ℕ → ℕ → ℕ, Computable₂ a ∧ Computable₂ b ∧ Computable₂ c ∧ Computable₂ g ∧
    Computable₂ κ ∧ IsNormAbsExistsPred10 a b c g κ

private theorem linear_recurrence_eq_lem_46 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem computable_eq_lem_340 {α : Type} [Primcodable α] {M a b c g κ : α → ℕ}
    (hM : Computable M) (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (hg : Computable g) (hκ : Computable κ) :
    Computable fun x => IsNormExistsPred10 (M x) (a x) (b x) (c x) (g x) (κ x) := by
  have add := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (Primrec.nat_add.to_comp.comp hf hf' : Computable fun x => f x + f' x)
  have mul := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (Primrec.nat_mul.to_comp.comp hf hf' : Computable fun x => f x * f' x)
  have pow := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (linear_recurrence_eq_lem_46.to_comp.comp hf hf' : Computable fun x => f x ^ f' x)
  have IsAbelianHeightsLePred24 := fun n : ℕ => (Computable.const n : Computable fun _ : α => n)
  unfold IsNormExistsPred10
  exact mul (IsAbelianHeightsLePred24 16) (pow hκ (add (add (add (add hM (mul hg (add (mul (IsAbelianHeightsLePred24 72) hb)
    (mul (IsAbelianHeightsLePred24 32) hc)))) (mul (IsAbelianHeightsLePred24 16) (pow hκ hM))) (mul (mul (IsAbelianHeightsLePred24 18) ha) hc)) (IsAbelianHeightsLePred24 24)))

theorem core_arithmetic_lt_lem_118 {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hβ : ∀ i, β i ≠ 0) (hD : dominantCount β Q = 6) : 0 < s ∧ 0 < dominantModulus β := by
  obtain ⟨i, hi⟩ : (dominantIndices β).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    simp [dominantCount, h] at hD
  refine ⟨Fin.pos i, ?_⟩
  have : ‖β i‖ = dominantModulus β := (Finset.mem_filter.mp hi).2
  rw [← this]
  exact norm_pos_iff.mpr (hβ i)

theorem core_arithmetic_prop_lem_3144 (h_step_hyp_61222 : SignThresholdEffective) (h_step_hyp_28768 : IsComputableExistsPred28)
    (core_arithmetic_le_lem_4802 : IsComputableExistsPred132) : IsComputableExistsPred208 := by
  obtain ⟨CombinatoricsGraphNs734, h_le_hyp_12420, hS⟩ := h_step_hyp_61222
  obtain ⟨val_fld_682, W, h_ne_zero_hyp_354, hW, hL⟩ := h_step_hyp_28768
  obtain ⟨a, b, c, g, κ, ha, hb, hc, hg, hκ, hP⟩ := core_arithmetic_le_lem_4802
  refine ⟨fun p => max (max p.1 (val_fld_682 p.2.1 p.2.2) + W p.2.1 p.2.2)
    (IsNormExistsPred10 (max p.1 (CombinatoricsGraphNs734 p.2.1 p.2.2)) (a p.2.1 p.2.2 + 1) (b p.2.1 p.2.2)
      (c p.2.1 p.2.2) (g p.2.1 p.2.2 + 1) (κ p.2.1 p.2.2 + 1)), ?_, ?_⟩
  · have hN : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
    have hk : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have hH : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    have two := fun {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) =>
      (hf.comp hk hH : Computable fun p : ℕ × ℕ × ℕ => f p.2.1 p.2.2)
    have succ := fun {f : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) =>
      (Primrec.nat_add.to_comp.comp hf (Computable.const 1) :
        Computable fun p : ℕ × ℕ × ℕ => f p + 1)
    have IsMatrixLinearLePred76 := fun {f f' : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hf' : Computable f') =>
      (Primrec.nat_max.to_comp.comp hf hf' : Computable fun p => max (f p) (f' p))
    exact IsMatrixLinearLePred76 (Primrec.nat_add.to_comp.comp (IsMatrixLinearLePred76 hN (two h_ne_zero_hyp_354)) (two hW))
      (computable_eq_lem_340 (IsMatrixLinearLePred76 hN (two h_le_hyp_12420)) (succ (two ha)) (two hb) (two hc)
        (succ (two hg)) (succ (two hκ)))
  · intro N k H a' u hu r hr s β Q hf hD polynomialRingsDef_1086 hstab
    by_cases h_not_hyp_198 : IsOscillatingClass β Q
    · obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508, hneg⟩ := hL k H a' u hu r hr s β Q hf h_not_hyp_198
        (max N (val_fld_682 k H)) (le_max_right _ _)
      exact ⟨m, le_trans (le_max_left _ _) hm1, le_trans matrix_linear_eq_zero_lem_508.le (le_max_left _ _), hneg⟩
    obtain ⟨hs, hρ⟩ := core_arithmetic_lt_lem_118 hf.2.1 hD
    obtain ⟨l, z, A, B, C, g₀, hl, hz, hA, h_log_hyp_526, h_step_hyp_18248, hC, val_fld_1682, h_log_norm_hyp_2, h_mem_hyp_3830, hV⟩ :=
      hP k H a' u hu r hr s β Q hf hD polynomialRingsDef_1086 hstab h_not_hyp_198
    have h_step_hyp_35550 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := fun n => by push_cast; ring
    obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508, hneg⟩ := core_arithmetic_exists_of_norm_abs_lem (a := a k H + 1) (g := g k H + 1)
      (κ := κ k H + 1) hl hz (Nat.succ_pos _) (by rw [h_step_hyp_35550]; exact hA) h_log_hyp_526 h_step_hyp_18248 hC (by omega)
      (by rw [h_step_hyp_35550]; exact val_fld_1682) (by rw [h_step_hyp_35550]; exact h_log_norm_hyp_2)
      (h_mem_hyp_3830.imp (fun h => ⟨Nat.succ_pos _, by rw [h_step_hyp_35550]; exact h⟩) id) (max N (CombinatoricsGraphNs734 k H))
    refine ⟨m, le_trans (le_max_left _ _) hm1, le_trans matrix_linear_eq_zero_lem_508 (le_max_right _ _), ?_⟩
    have h_lt_hyp_1200 : dominantPart β Q m m < 0 := by
      rw [hV]
      exact mul_neg_of_pos_of_neg (pow_pos hρ m) hneg
    have hpos := hS k H a' u hu r hr s β Q hf hs m (le_trans (le_max_right _ _) hm1)
    have : (u (skolemPeriod k * m + r) : ℝ) < 0 := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt h) h_lt_hyp_1200.le
      linarith
    exact_mod_cast this

end Arithmetic2.Roth.Positivity
