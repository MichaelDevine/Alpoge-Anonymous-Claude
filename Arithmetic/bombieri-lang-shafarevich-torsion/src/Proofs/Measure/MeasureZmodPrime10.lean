module

public import Proofs.General.AuxLemmas405
public import Proofs.Submodule.FinrankSubmoduleZmod2
public import Proofs.Measure.MeasureFinrankSubmoduleEq
public import Proofs.WittVector.MeasurableMeasureWittEq
public import Proofs.Measure.MeasurableMeasureZmod8

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open AuxNs5507

private theorem aux_lem_22471 {α β : Type} {q : β → Prop} {f : α → β} {x : aux_sym_7815 α} (h : x.AuxNs366 fun a => q (f a)) :
    (x.map f).AuxNs366 q := aux_sym_7815.AuxNs366.aux_decl_5 (q := fun a => q (f a)) (q' := q) (g := fun a => .atom (f a)) (fun _ ha => ha) h

private theorem aux_lem_17604 {V V' : Type} (f : V → V') {a : AuxNs4792 V} (h : a.AuxNs149) : (a.map f).AuxNs149 := by
  cases a <;> exact h

private theorem aux_sym_9646 {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n} {σ : ℝ}
  {E : AuxStruct196 n → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)} (d : AuxStruct249 ζ (σ ^ 2) (aux_sym_10603 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) (zmodDef_21 E)) {P : aux_sym_5591}

private theorem aux_lem_22550 (ok : P.AuxNs149 (aux_sym_10603 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) (σ ^ 2)) (h_step_26491 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : AuxNs462 d.aux_sym_3431 P D), Nonempty (aux_decl_146 p (dep := AuxNs4096.aux_sym_9450.auxDef_13604 n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.eventually_filter_exists_lem_4 hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (eventually_filter_nonempty_lem_2 d.aux_sym_3431 ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.aux_sym_7269)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.aux_sym_4008 ▸ hΔ)
  exact ⟨D, m, nonempty_of_prime_lem (dep := AuxNs4096.aux_sym_9450.auxDef_13604 n) m.a.rep (fun I β => m.aux_sym_23 h_step_26491 I β) (by linarith [ok.fld_1518])⟩

variable (ok : P.AuxNs149 (aux_sym_10603 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) (σ ^ 2)) (h_step_26491 : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : AuxNs462 d.aux_sym_3431 P D}
  (h : aux_decl_146 p (dep := AuxNs4096.aux_sym_9450.auxDef_13604 n) m.a.T D P.N)
abbrev AuxNs5507.auxDef_10168 : AuxNs2746 (AuxNs4096.aux_sym_9450.auxDef_13604 n) := ⟨p, W.M, σ ^ 2, d.aux_sym_3431, P, ok, D, m, h_step_26491, h⟩

private theorem aux_sym_352 (hn : 0 < n) {s : AuxStruct286} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
    (a : AuxNs4792 (aux_sym_3628 (ZMod (p ^ n)))) (ha : a.AuxNs149) :
    (auxDef_10168 d ok h_step_26491 h).Pair ((s.S n a).eval (aux_sym_7011 ζ E σ)) (auxDef_2058 p (aux_sym_1256.aux_sym_7932 p) n P.N a) := by
  cases a with
  | t z T θ => exact .inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, nonempty_of_finset_lem_3 hn ha.1, aux_sym_7982 d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    obtain ⟨β, rfl⟩ := aux_lem_31066 hn l
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨β, hl⟩, aux_sym_2845 d hA hN hΔ ω γ, rfl⟩
end Prime

theorem aux_sym_3798 : zmodPrimeListDef_2 auxDef_1670 finrankEvalDef_2 := by
  intro n V 𝒲 η hn h_step_6258 hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := finrank_eval_le_lem (aux_sym_9450.auxDef_13604 n)
  set k : ℝ := (𝒲.map fun q => ((aux_decl_877 q.1 : ℝ) + aux_decl_877 q.2)).sum with hk
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((aux_decl_877 q.1 : ℝ) + aux_decl_877 q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have h_step_36560 : ∀ q ∈ 𝒲, ((aux_decl_877 q.1 : ℝ) + aux_decl_877 q.2) ≤ k := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ k := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (aux_sym_9450.aux_sym_384 (aux_sym_9450.auxDef_13604 n)) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * k + 1))) with hε
  have εpos : 0 < ε := by positivity
  have h_step_18298 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have h_step_25604 : C * k * ε ≤ η := by
    have : ε ≤ η / (C * k + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, aux_sym_6589, par⟩ := aux_lem_31541 (aux_sym_10603 (aux_sym_9450.auxDef_13604 n)) εpos h_step_18298
  obtain ⟨σ₁, h_step_13932⟩ := aux_sym_9646 (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex aux_sym_4795 hσ hp val h_step_2559
  obtain ⟨P, aux_sym_3450, aux_sym_476, aux_sym_2937, h_step_47036, ok, aux_sym_10069⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := h_step_13932 σ ((le_max_right _ _).trans hσ)
  have h_step_21200 : P.Δ = ε * P.N := h_step_47036 ▸ ok.aux_sym_4008
  have h_step_26491 : P.R + P.Δ + 3 ≤ p := by
    rw [aux_sym_2937, h_step_21200, aux_sym_476, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  obtain ⟨aux_sym_3452⟩ := AuxNs124.blocks ex (aux_sym_10603 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) (zmodDef_21 E) (aux_lt_lem_81 hn) (of_zmod_lem_225 aux_sym_4795)
  let d : AuxStruct249 ζ (σ ^ 2) (aux_sym_10603 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) (zmodDef_21 E) := ⟨ex, aux_lt_lem_81 hn, of_zmod_lem_225 aux_sym_4795, aux_sym_3452⟩
  obtain ⟨D, m, ⟨h⟩⟩ := aux_lem_22550 d ok h_step_26491 hp2
  let S := auxDef_10168 d ok h_step_26491 h
  have aux_sym_7933 : h_step_2559 = S.X.aux_sym_7933 S.P := congrArg₂ AuxStruct315.rel (aux_sym_2783 d aux_sym_3450) (aux_sym_2056 d aux_sym_3450 aux_sym_476 h_step_21200)
  have pair := aux_sym_352 d ok h_step_26491 h hn (s := ⟨A, ε, hA, εpos⟩) aux_sym_3450 aux_sym_476 h_step_21200
  refine ⟨?_, fun q hq => ?_⟩
  · have aux_sym_3679 := (abs_le.1 S.measure_card_le_lem_3).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [h_step_47036]; nlinarith
    have pos : 0 ≤ P.r * volume.real (auxDef_11378 (AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) P.N) := aux_sym_6589.le.trans aux_sym_10069
    rw [aux_sym_7933]
    change -(10 * b * P.ε * (P.r * volume.real (auxDef_11378 _ P.N))) ≤ S.X.aux_sym_7933 S.P - P.r * volume.real (auxDef_11378 _ P.N) at aux_sym_3679
    nlinarith
  · have key := H S (h_step_47036.le.trans (min_le_left _ _)) _ (fun a => (AuxStruct286.S ⟨A, ε, hA, εpos⟩ n a).eval (aux_sym_7011 ζ E σ))
      (auxDef_2058 p (aux_sym_1256.aux_sym_7932 p) n P.N) (q.1.map (AuxNs4792.map y)) (q.2.map (AuxNs4792.map y))
      (aux_lem_22471 ((h_step_6258 q hq).1.mono fun a ha => pair _ (aux_lem_17604 y ha)))
      (aux_lem_22471 ((h_step_6258 q hq).2.mono fun a ha => pair _ (aux_lem_17604 y ha)))
    have h_step_3846 : AuxStruct286.N ⟨A, ε, hA, εpos⟩ * σ = P.N := aux_sym_476.symm
    simp only [val, aux_sym_7815.eval_eq_lem_132]
    rw [h_step_3846, aux_sym_7933]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.aux_lt_lem_442.le)
    rw [aux_eq_lem_15621, aux_eq_lem_15621]
    change C * _ * P.ε ≤ η
    rw [h_step_47036]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_step_36560 q hq) hC) εpos.le).trans h_step_25604

end aux_sym_4249.AuxNs4096
