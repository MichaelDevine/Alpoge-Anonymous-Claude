module

public import Proofs.Measure.MeasureTendstoEventually10
public import Proofs.Measure.MeasureZmodPrime40
public import Proofs.Measure.MeasureEventuallyFilter8

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020

theorem aux_le_lem_5389 (x : ℝ) : ∃ q : ℕ, Odd q ∧ (0 < x → 3 ≤ q ∧ x ≤ q ∧ (q : ℝ) ≤ x + 3) := by
  refine ⟨2 * ⌈x / 2⌉₊ + 1, odd_two_mul_add_one _, fun hx => ?_⟩
  have h₀ : 1 ≤ ⌈x / 2⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have h₁ := Nat.le_ceil (x / 2)
  have h₂ := Nat.ceil_lt_add_one (by linarith : 0 ≤ x / 2)
  refine ⟨by omega, ?_, ?_⟩ <;> push_cast <;> linarith

theorem aux_lem_24768 (q : ℕ) (I : Finset aux_sym_247) : ∃ l₁ l₂, l₁ ≠ l₂ ∧ Disjoint I (aux_sym_8321 q l₁ l₂) := by
  refine ⟨I.sup Prod.snd + 1, I.sup Prod.snd + 2, by omega, Finset.disjoint_left.2 fun m hm h => ?_⟩
  have le : m.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hm
  rcases Finset.mem_insert.1 h with e | e
  · have : m.2 = I.sup Prod.snd + 1 := congrArg Prod.snd e
    omega
  · have : m.2 = I.sup Prod.snd + 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
    omega

namespace AuxNs6363
variable {R : AuxNs6363}
theorem aux_sym_1894 {q : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) :
    ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ (11 * R.n + 2) * Real.log (R.J i) := by
  filter_upwards [h, tendsto_filter_lem_9.eventually_ge_atTop 4] with i h aux_sym_5891
  have aux_sym_6704 : 1 ≤ R.J i := by linarith
  have P : (2 * R.P₀ i : ℝ) ≤ R.J i ^ 11 := by
    have h₁ : (R.P₀ i : ℝ) < R.J i ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [aux_le_lem_5976 aux_sym_5891 aux_sym_6704 (by norm_num : 10 < 11), one_le_pow₀ (n := 10) aux_sym_6704]
  have le : (q i : ℝ) ≤ R.J i ^ (11 * R.n + 2) := by
    have h₁ : R.J i * (2 * R.P₀ i) ^ R.n ≤ R.J i ^ (11 * R.n + 1) := by
      rw [pow_succ', pow_mul]; gcongr
    linarith [aux_le_lem_5976 aux_sym_5891 aux_sym_6704 (by norm_num : 11 * R.n + 1 < 11 * R.n + 2), one_le_pow₀ (n := 11 * R.n + 1) aux_sym_6704]
  rcases Nat.eq_zero_or_pos (q i) with e | pos
  · rw [e, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg aux_sym_6704)
  · simpa using Real.log_le_log (by exact_mod_cast pos) le

theorem aux_sym_7357.aux_lem_24768 {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_6683} {E} (h : R.aux_sym_7357 Z E) :
    ∃ I : ℕ → Finset aux_sym_247, ∀ᶠ p in R.filterComapDef, DependsOn (fun ω α => E p α ω) (I p.1 : Set aux_sym_247) := by
  obtain ⟨I, hI⟩ := (h.1.mono fun p hp => hp.1).choice
  refine ⟨fun i => ((R.aux_sym_3054 i).subtype Nat.Prime : Finset Nat.Primes).biUnion fun P => I (i, P), ?_⟩
  filter_upwards [hI, tendsto_comap.eventually R.eventually_mem_lem_5] with p hp hw
  refine hp.mono fun m hm => ?_
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p.2, Finset.mem_subtype.2 hw, hm⟩)

variable {Z : Fin 2 → auxDef_6683} {z : Fin 2 → ℕ → ℝ}
theorem AuxNs212.aux_sym_7953 (aux_sym_5944 : R.AuxNs212 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : R.AuxNs131 (Z 0 + Z 1) (z 0) := by
  have below : R.AuxNs1162 (Z 1) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) (aux_sym_5944.aux_sym_10048 1).aux_sym_277
    filter_upwards [hz, tendsto_filter_lem_9.eventually_ge_atTop 1] with i hz aux_sym_6704
    have le : Real.exp (z 1 i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
      rw [one_mul, ← Real.exp_log (by linarith : 0 < R.J i), ← Real.exp_sub]
      exact Real.exp_le_exp.2 (by linarith [Real.log_nonneg aux_sym_6704])
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg, one_mul (aux_sym_7730.real _)]
    exact measureReal_mono (fun ω hω => le.trans_lt hω) (measure_ne_top aux_sym_7730 _)
  exact (of_exp_lem_6 aux_sym_5944 0 (fun _ w => w 1) (fun _ _ _ h => h 1 (by simp)) ⟨1, below⟩).1.aux_sym_10048 0

def aux_sym_4531 (Z : Fin 2 → auxDef_6683) : Fin 3 → auxDef_6683 := ![Z 0, Z 0 + Z 1, Z 1]
theorem AuxNs212.exists_of_eventually_filter_lem_2 (aux_sym_5944 : R.AuxNs212 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) (v : Fin 3) :
    ∃ y, R.AuxNs131 (aux_sym_4531 Z v) y := by
  fin_cases v
  exacts [⟨_, aux_sym_5944.aux_sym_10048 0⟩, ⟨_, aux_sym_5944.aux_sym_7953 hz⟩, ⟨_, aux_sym_5944.aux_sym_10048 1⟩]
theorem aux_sym_7357.aux_sym_4531 {E} (h : R.aux_sym_7357 Z E) (v : Fin 3) :
    R.aux_sym_7357 (fun _ : Unit => aux_sym_4531 Z v) fun p _ => ![E p 0, E p 0 + E p 1, E p 1] v := by
  let e (α : Fin 2) : Unit ↪ Fin 2 := ⟨fun _ => α, fun _ _ _ => rfl⟩
  fin_cases v
  · exact h.comp (e 0)
  · have := (h.aux_sym_4519 (α := 0) (γ := 1) (by decide) (β := fun _ => 1) (χ := fun _ => 1) (aux_lem_2524 1)
      (.of_forall fun _ => one_ne_zero)).comp (e 0)
    have he : ∀ u, e 0 u = 0 := fun _ => rfl
    convert this using 2 <;> ext <;> simp [he, AuxNs6363.aux_sym_4531]
  · exact h.comp (e 1)
end AuxNs6363

namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R) {Z : Fin 2 → auxDef_6683} {z : Fin 2 → ℕ → ℝ}
def aux_sym_364 (Z : Fin 2 → auxDef_6683) (v : Fin 3) : S.X := S.K (fun _ : Unit => AuxNs6363.aux_sym_4531 Z v) fun p => top R.n 1 p.2
theorem of_eventually_filter_lem_44 (aux_sym_5944 : R.AuxNs212 Z z) (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E}
    (hE : R.aux_sym_7357 Z E) (v : Fin 3) :
    S.aux_sym_7087 (fun p => S.A.auxDef_6224 p.2 (S.rep (S.aux_sym_364 Z v) p.1)) fun p => aux_sym_10578 (S.ζ p) (E p) v :=
  (aux_lem_22726 (S.aux_lem_28598 _)).aux_sym_3679 (S.aux_lem_29677 (fun _ => aux_sym_5944.exists_of_eventually_filter_lem_2 hz v) (hE.aux_sym_4531 v) _)
end AuxStruct10

end aux_sym_4249.AuxNs1028
