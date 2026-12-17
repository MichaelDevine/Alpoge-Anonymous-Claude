import Proofs.General.AuxLemmas1591

open UniqueFactorizationMonoid

theorem coprime_le_lem_6 :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε) :=
  aux_sym_4249.aux_lem_29483
