import Proofs.MvPolynomial.MvpolyNnrealFinsetLe2
import Proofs.MvPolynomial.MvpolyPrimeExpLe
import Proofs.MvPolynomial.MvpolyPrimeLogEqZero2
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapMem10
import Proofs.WittVector.WittMvpolyPrimeEq8

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs1107
open aux_sym_4249 aux_sym_5167 aux_sym_5167.E aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

private theorem of_prime_lem_147 {ι κ φ : Type} {n p : ℕ} [Fact p.Prime] {K : Type} [Field K] {k : ℕ}
    {r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → AuxStruct4 K fun _ : ι => n} :
    Monotone (null p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem aux_lem_21106 {α : Type} {q p n : ℕ} (hp : p.Prime) (hpq : ¬ (p : ℤ) ∣ q)
    (y : α → ℤ) (e : α → ℕ) : ∃ w : α → ℤ, auxDef_1642 q ((p : ℤ) ^ n) y e w := by
  have hc : IsCoprime (q : ℤ) p := (Nat.isCoprime_iff_coprime.2
    ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hpq (by exact_mod_cast h))).symm
  choose a b hab using fun l => (hc.pow : IsCoprime ((q : ℤ) ^ e l) ((p : ℤ) ^ n))
  refine ⟨fun l => a l * y l, fun l => Int.modEq_iff_dvd.2 ⟨y l * b l, ?_⟩⟩
  linear_combination (-(y l)) * hab l

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem of_mvpoly_prime_lem_12 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {aux_sym_10966 : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (aux_sym_5952 : 0 < J) (hC : aux_sym_10514.mvpolyEvalSumDef_2 s k aux_sym_10966 J z ρ u g τ γ)
    (p : ℕ) [Fact p.Prime] (hpq : ¬ (p : ℤ) ∣ q)
    (h_step_12634 : ∀ z', auxDef_1642 q ((p : ℤ) ^ n) (mvpolyEvalDef_49 n k q J z u)
        (mvpolyDef_246 n k q J τ z u) z' →
      aux_sym_10514.mvpolyPrimeAevalDef_2 n s (auxDef_12524 k) p z' (mvpolyDef_103 n k τ ρ u)
        (fun j f => X (auxDef_7279 s j f)) g (mvpolyDef_167 n k τ u) (auxDef_2740 k γ)) :
    aux_sym_10514.mvpolyPrimeAevalDef_2 n s k p z ρ u g τ γ := by
  obtain ⟨z', hz'⟩ := aux_lem_21106 (n := n) Fact.out hpq (mvpolyEvalDef_49 n k q J z u)
    (mvpolyDef_246 n k q J τ z u)
  suffices ∀ j ≤ s, ∀ P ∈ null p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyAevalDef_69 p n ρ) τ γ
      (mvpolyDef_299 p n u g) j, ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) P = 0
    from this s le_rfl
  intro j
  induction j with
  | zero => rintro - P hP; rw [(Submodule.mem_bot _).1 hP, map_zero]
  | succ j ih =>
    intro hj P hP
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hP
    rw [map_add, ih (by omega) a ha, zero_add]
    obtain ⟨hle, h_step_30039⟩ := mem_of_mvpoly_prime_lem_2 hn hι hκ hφ hnk hs aux_sym_5952 hC p
      (by omega) hb
    exact eq_zero_of_mvpoly_prime_lem k hn J z u τ hpq _ hle hz'
      (h_step_12634 z' hz' _ (of_prime_lem_147 (by omega : j + 1 ≤ s) h_step_30039))

end aux_sym_4781.AuxNs1107
