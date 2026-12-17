module

public import Proofs.Topology.ZmodEventuallyFilterDefs
public import Proofs.Measure.MeasurableMeasureZmod7

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs2799
variable {R : AuxNs6363} (S : AuxStruct10 R) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_6683}
  (E : ∀ p : ℕ × Nat.Primes, σ → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)) (α γ : σ) (w : σ × Fin R.n → ℝ≥0)

abbrev zmodDef_165 (u : ℤ) : S.aux_sym_122 := fun p =>
  S.ζ p (Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω) w
abbrev aux_sym_814 (s₁ s₂ : auxDef_283) : S.aux_sym_122 := fun p =>
  S.ζ p (Function.update (E p) α fun ω => (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w

variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : auxDef_283}

theorem zmod_lem_58 (hE : R.aux_sym_7357 Z E) (aux_sym_8036 : α ≠ γ) (u : ℤ) :
    R.aux_sym_7357 (Function.update Z α (Z α + (fun _ => u : auxDef_283) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa only [one_smul, Pi.one_apply, Int.cast_one, one_mul] using
    hE.aux_sym_4519 aux_sym_8036 (β := 1) (χ := fun _ => u) (AuxNs6363.aux_lem_2524 1) (.of_forall fun _ => one_ne_zero)

theorem eventually_dist_le_lem_11 (hN : Function.Injective N) (u u' : Fin k → S.aux_sym_122) (s₁ s₂ : auxDef_283) : ∀ᶠ p in R.filterComapDef,
    dist (aux_sym_9212 N u s₁ s₂ p) (aux_sym_9212 N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧
      aux_sym_10020.aux_sym_2804 (aux_sym_9212 N u s₁ s₂ p) ≤ ∑ v, aux_sym_10020.aux_sym_2804 (u v p) :=
  (aux_injective_lem_356 R hN).mono fun p hp =>
    dist_sum_le_lem_23 (S.A.res p.2).mass p.2 (aux_injective_lem_13.comp hp) (fun v => u v p) (fun v => u' v p) (algHomZmodDef_7 (AuxNs336 s₁ s₂ p))

theorem aux_le_lem_7685 (hE : R.aux_sym_7357 Z E) (aux_sym_8036 : α ≠ γ) (hN : Function.Injective N) (h₂ : R.AuxNs408 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.filterComapDef,
    aux_sym_10020.aux_sym_2804 (aux_sym_9212 N (fun v => zmodDef_165 S E α γ w (N v)) s₁ s₂ p) ≤ k * aux_sym_10020.aux_sym_2804 (aux_sym_814 S E α γ w s₁ s₂ p) := by
  filter_upwards [eventually_dist_le_lem_11 S hN (fun v => zmodDef_165 S E α γ w (N v)) 0 s₁ s₂, S.aux_sym_9699,
    eventually_all.2 fun v => (zmod_lem_58 hE aux_sym_8036 (N v)).1, (hE.aux_sym_4519 aux_sym_8036 (χ := s₁) h₂ unit).1] with p aux_sym_10973 zeta node point
  refine aux_sym_10973.2.trans_eq ?_
  rw [Finset.sum_congr rfl fun v _ => eq_of_zmod_nnreal_lem_26 zeta (node v) point w, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

theorem eventually_le_of_filter_lem (hn : 0 < R.n) (hE : R.aux_sym_7357 Z E) (aux_sym_8036 : α ≠ γ) (hN : Function.Injective N)
    (hw : aux_sym_437 (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.AuxNs408 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.filterComapDef,
    k * aux_sym_10020.aux_sym_2804 (aux_sym_814 S E α γ w s₁ s₂ p) ^ 2 -
        (aux_sym_127 R.n (S.aux_sym_4428 p.1) (fun j => w (α, j)) - aux_sym_127 R.n (S.aux_sym_4428 p.1) fun j => w (γ, j)) - ε * (S.lam p.1 : ℝ) ^ 2 ≤
      aux_sym_10020.aux_sym_6129 (aux_sym_9212 N (fun v => zmodDef_165 S E α γ w (N v)) s₁ s₂ p) (aux_sym_814 S E α γ w s₁ s₂ p) := by
  filter_upwards [S.aux_sym_3671 α γ w k ε aux_sym_8036 hw hε, S.aux_sym_9699, hE.1, (hE.aux_sym_4519 aux_sym_8036 (χ := s₁) h₂ unit).1,
    aux_injective_lem_356 R hN, aux_ne_zero_lem_7 h₂ unit, R.eventually_of_filter_lem s₂ h₂ unit] with p c2 zeta aux_sym_4795 point inj ne aux_sym_7175
  have isUnit : IsUnit (s₂ p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 aux_sym_7175).pow_left
  have bound := c2 (E p) (fun v => N v) (s₂ p.1) (s₁ p.1) (AuxNs336 s₁ s₂ p) aux_sym_4795
    (by simpa only [zmod_eq_lem_161 hn] using inj) isUnit
    (by rw [zmod_eq_lem_161 hn, zmod_eq_lem_161 hn, div_mul_cancel₀ _ ne])
  simp only [zmod_eq_lem_161 hn] at bound
  rwa [eq_of_zmod_nnreal_lem_26 zeta point aux_sym_4795 w]

end aux_sym_4249.AuxNs1028.AuxNs2799
