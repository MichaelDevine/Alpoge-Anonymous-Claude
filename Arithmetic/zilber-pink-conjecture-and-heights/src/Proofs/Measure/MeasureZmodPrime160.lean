module

public import Proofs.General.AuxLemmas405
public import Proofs.Submodule.FinrankSubmoduleZmod2
public import Proofs.Measure.MeasureFinrankSubmoduleEq2
public import Proofs.WittVector.MeasurableMeasureWittEq2
public import Proofs.Measure.MeasurableMeasureZmod69

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open AuxNs5507

private theorem aux_lem_22471 {α β : Type} {q : β → Prop} {f : α → β} {x : aux_sym_7815 α}
    (h : x.AuxNs366 fun a => q (f a)) :
    (x.map f).AuxNs366 q :=
  aux_sym_7815.AuxNs366.aux_decl_5 (q := fun a => q (f a)) (g := fun a => .atom (f a)) (fun _ ha => ha) h
private theorem aux_lem_17604 {V V' : Type} (f : V → V') {a : AuxNs4792 V} (h : a.AuxNs149) : (a.map f).AuxNs149 := by
  cases a <;> exact h
private theorem aux_sym_9646 {ρ a : ℝ} :
    ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨|ρ| + |a| + 3, fun σ hσ => ?_⟩
  have h3 : 3 ≤ σ := by linarith [abs_nonneg ρ, abs_nonneg a]
  have sq := mul_le_mul_of_nonneg_right hσ (by linarith : (0 : ℝ) ≤ σ)
  have aux_sym_8728 : σ * σ ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith [le_abs_self ρ, le_abs_self a]
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ}
  {ζ : AuxNs1028.AuxNs5297 W n} {σ : ℝ}
  {E : AuxStruct196 n → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)}
  (d : AuxStruct249 ζ (σ ^ 2) (aux_sym_10603 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) (zmodDef_21 E)) {P : aux_sym_5591}

private theorem aux_lem_22550 (ok : P.AuxNs149 (aux_sym_10603 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) (σ ^ 2))
    (h_step_26491 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : AuxNs462 d.aux_sym_3431 P D),
      Nonempty (aux_decl_146 p (dep := AuxNs4096.aux_sym_9450.auxDef_13604 n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.eventually_filter_exists_lem_4 hp
  obtain ⟨D, hD, hw⟩ := ((eventually_filter_nonempty_lem_2 d.aux_sym_3431 ok c).and hc).exists
  obtain ⟨m⟩ := hD hw
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.aux_sym_7269]) ok.ε_pos.le
  have hN : 0 < P.N := pos_of_mul_pos_right (by rw [← ok.aux_sym_4008]; exact hΔ) ok.ε_pos.le
  exact ⟨D, m, nonempty_of_prime_lem m.a.rep (fun I β hI => m.aux_sym_23 h_step_26491 I β hI) (by linarith [ok.fld_1518])⟩
variable (ok : P.AuxNs149 (aux_sym_10603 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) (σ ^ 2)) (h_step_26491 : P.R + P.Δ + 3 ≤ p)
  {D : ℕ} {m : AuxNs462 d.aux_sym_3431 P D}
  (h : aux_decl_146 p (dep := AuxNs4096.aux_sym_9450.auxDef_13604 n) m.a.T D P.N)
abbrev AuxNs5507.auxDef_10168 : AuxNs2746 (AuxNs4096.aux_sym_9450.auxDef_13604 n) :=
  ⟨p, W.M, σ ^ 2, d.aux_sym_3431, P, ok, D, m, h_step_26491, h⟩

private theorem aux_sym_352 (hn : 0 < n) {s : AuxStruct286} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
    (hΔ : P.Δ = s.ε * P.N)
    (a : AuxNs4792 (aux_sym_3628 (ZMod (p ^ n)))) (ha : a.AuxNs149) :
    (auxDef_10168 d ok h_step_26491 h).Pair ((s.S n a).eval (aux_sym_7011 ζ E σ)) (auxDef_2058 p (aux_sym_1256.aux_sym_7932 p) n P.N a) := by
  cases a with
  | t z T θ =>
    obtain ⟨hT, -⟩ := ha
    exact Or.inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, nonempty_of_finset_lem_3 hn hT,
      aux_sym_7982 d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨h1, ⟨l, hl⟩, -⟩ := ha
    obtain ⟨β, rfl⟩ := aux_lem_31066 hn l
    exact Or.inr ⟨ω, γ * P.N, h1, ⟨β, hl⟩, aux_sym_2845 d hA hN hΔ ω γ, rfl⟩
end Prime

theorem aux_sym_3798 : zmodPrimeListDef_2 auxDef_1670 finrankEvalDef_2 := by
  intro n V 𝒲 η hn h_step_6258 hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := finrank_eval_le_lem (aux_sym_9450.auxDef_13604 n)
  obtain ⟨K, hK, h_step_47033⟩ : ∃ K : ℝ, 0 ≤ C * K ∧ ∀ q ∈ 𝒲, (aux_decl_877 q.1 : ℝ) + aux_decl_877 q.2 ≤ K :=
    ⟨Nat.cast (𝒲.map fun q => aux_decl_877 q.1 + aux_decl_877 q.2).sum, mul_nonneg hC (Nat.cast_nonneg _),
      fun q hq => by
        rw [← Nat.cast_add, Nat.cast_le]
        exact List.le_sum_of_mem (List.mem_map_of_mem hq)⟩
  set b : ℝ := Nat.cast (Fintype.card (aux_sym_9450.aux_sym_384 (aux_sym_9450.auxDef_13604 n)))
  have hb : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * K + 1)))
  have hε : 0 < ε := lt_min hε₀ (lt_min (div_pos one_pos (by linarith)) (div_pos hη (by linarith)))
  have hε₁ : 100 * (b + 1) * ε ≤ 1 :=
    (le_div_iff₀' (by linarith)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hε₂ : ε * (C * K + 1) ≤ η :=
    (le_div_iff₀ (by linarith)).1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨A, ρ, v₀, σ₀, hA, hv₀, aux_sym_5649⟩ := aux_lem_31541 (aux_sym_10603 (aux_sym_9450.auxDef_13604 n)) hε hε₁
  obtain ⟨σ₁, h_step_13932⟩ := aux_sym_9646 (ρ := ρ) (a := ε * (ε / A))
  let s : AuxStruct286 := ⟨A, ε, hA, hε⟩
  refine ⟨s, v₀ / 2, max σ₀ σ₁, half_pos hv₀, ?_⟩
  intro p _ _ W ζ σ E y hX hU hσ hp3
  obtain ⟨P, h_step_13420, hPN, hPR, hPε, ok, aux_sym_6589⟩ := aux_sym_5649 σ ((le_max_left _ _).trans hσ)
  have hl := h_step_13932 σ ((le_max_right _ _).trans hσ)
  have hN : P.N = s.N * σ := hPN
  have hΔ : P.Δ = s.ε * P.N := by rw [ok.aux_sym_4008, hPε]
  have h_step_26491 : P.R + P.Δ + 3 ≤ p := by
    have e : ε * (ε / A * σ) = ε * (ε / A) * σ := by ring
    rw [ok.aux_sym_4008, hPR, hPε, hPN, e]
    linarith [hl.1]
  have hp2 : p ≠ 2 := by
    have : (2 : ℝ) < p := hl.2.trans_le hp3
    rintro rfl
    norm_num at this
  have hX' : AuxNs124 ζ (σ ^ 2) := hX
  have d : AuxStruct249 ζ (σ ^ 2) (aux_sym_10603 (aux_sym_9450.auxDef_13604 n)) (zmodDef_21 E) :=
    ⟨hX', aux_lt_lem_81 hn, of_zmod_lem_225 hU, (hX'.blocks _ _ (aux_lt_lem_81 hn) (of_zmod_lem_225 hU)).some⟩
  obtain ⟨D, m, ⟨hd⟩⟩ := aux_lem_22550 d ok h_step_26491 hp2
  let S := auxDef_10168 d ok h_step_26491 hd
  have h_step_17229 : AuxStruct315.rel ((s.M n).eval (aux_sym_7011 ζ E σ)) ((s.AuxStruct4 n).eval (aux_sym_7011 ζ E σ)) = S.X.aux_sym_7933 S.P := by
    rw [aux_sym_2783 (s := s) d h_step_13420, aux_sym_2056 d h_step_13420 hN hΔ] <;> rfl
  have aux_sym_10642 : v₀ / 2 ≤ S.X.aux_sym_7933 S.P := by
    have h := (abs_le.1 S.measure_card_le_lem_3).1
    have hv' : v₀ ≤ S.P.r * volume.real (auxDef_11378 _ S.P.N) := aux_sym_6589
    rw [show S.P.ε = ε from hPε] at h
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 10 * b * ε ≤ 1 / 2) (hv₀.le.trans hv')]
  have hW : ∀ x : aux_sym_7815 (AuxNs4792 V), x.AuxNs366 AuxNs4792.AuxNs149 → (x.map (AuxNs4792.map y)).AuxNs366 fun a =>
      S.Pair ((s.S n a).eval (aux_sym_7011 ζ E σ)) (auxDef_2058 p (aux_sym_1256.aux_sym_7932 p) n P.N a) :=
    fun x hx => aux_lem_22471 (hx.mono fun a ha =>
      aux_sym_352 (s := s) d ok h_step_26491 hd hn h_step_13420 hN hΔ _ (aux_lem_17604 y ha))
  dsimp only
  rw [h_step_17229, ← hN]
  refine ⟨aux_sym_10642, fun q hq => ?_⟩
  have hw := h_step_47033 q hq
  rw [← aux_eq_lem_15621 (AuxNs4792.map y) q.1, ← aux_eq_lem_15621 (AuxNs4792.map y) q.2] at hw
  rw [aux_sym_7815.eval_eq_lem_132, aux_sym_7815.eval_eq_lem_132]
  refine (H S (hPε.trans_le (min_le_left _ _)) _ _ _ _ _ (hW _ (h_step_6258 q hq).1)
    (hW _ (h_step_6258 q hq).2)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  rw [show S.P.ε = ε from hPε]
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC) hε.le]
end aux_sym_4249.AuxNs4096
