import Proofs.Measure.MeasureZmodPrime4

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_5792
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.G
open aux_sym_4249.AuxNs4096 (aux_sym_7815 aux_sym_2678 AuxStruct286 finrankSubmoduleDef_10)
open aux_sym_4249.AuxNs4096.AuxNs5507 (AuxStruct249 AuxNs2746 aux_sym_5591 AuxNs462 aux_decl_146 aux_sym_10603 aux_sym_325 aux_sym_4076 eventually_filter_nonempty_lem_2 nonempty_of_prime_lem aux_decl_877)

theorem aux_le_lem_4224 {ρ a : ℝ} (σ : ℝ) (h : max 2 (|ρ + a| + 2) ≤ σ) : ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n} {κ : ℝ}
  {E : AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)} (d : AuxStruct249 ζ κ (aux_sym_10603 dep) E) {P : aux_sym_5591}

theorem aux_exists_lem_581 (ok : P.AuxNs149 (aux_sym_10603 dep) κ) (h_step_26491 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : AuxNs462 d.aux_sym_3431 P D), Nonempty (aux_decl_146 p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.eventually_filter_exists_lem_4 hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (eventually_filter_nonempty_lem_2 d.aux_sym_3431 ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.aux_sym_7269)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.aux_sym_4008 ▸ hΔ)
  exact ⟨D, m, nonempty_of_prime_lem (dep := dep) m.a.rep (fun I β => m.aux_sym_23 h_step_26491 I β) (by linarith [ok.fld_1518])⟩

variable (ok : P.AuxNs149 (aux_sym_10603 dep) κ) (h_step_26491 : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : AuxNs462 d.aux_sym_3431 P D}
  (h : aux_decl_146 p (dep := dep) m.a.T D P.N)

theorem zmod_eval_lem_4 (hB : ZmodPrimeNnrealStruct) (h_step_32633 : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : AuxStruct286} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : AuxNs4792 ι V) (ha : a.AuxNs149 k) :
    (aux_sym_5167.G.auxDef_7393 d ok h_step_26491 h).Pair ((AuxStruct286.S dep s (auxDef_14061 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (aux_sym_7011 ζ E σ))
      (aux_sym_5167.auxDef_2058 p dep P.N y a) := by
  cases a with
  | t z T θ =>
    obtain ⟨l, hl⟩ := ha.1
    refine .inl ⟨fun l => (((y z l : ℤ) : ZMod (p ^ n)).val : ℤ), T, θ * P.N,
      ⟨⟨(l, 0), (h_step_32633 l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, hB.aux_sym_7982 d ⟨⟨(l, 0), (h_step_32633 l).1⟩⟩ hA hN hΔ _ T θ, ?_⟩
    change AuxNs4096.aux_sym_9450.aux_decl_558 p dep _ P.N _ = AuxNs4096.aux_sym_9450.aux_decl_558 p dep _ P.N _
    rw [hB.aux_sym_968 (n := n) (fun l => (h_step_32633 l).2)]
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨⟨(l, 0), (h_step_32633 l).1⟩, hl⟩, hB.aux_sym_2845 d ⟨⟨(l, 0), (h_step_32633 l).1⟩⟩ hA hN hΔ ω γ, rfl⟩
end Prime

theorem aux_lem_25578 : measureDef_12 := by
  intro hB ι _ _ dep n k aux_sym_8036 h_step_32633 h_step_36732 C ε hε hC h_step_23341 aux_sym_3785 h_step_18298 h_step_47369 A ρ v₀ σ₀ hA aux_sym_6589 par
  have hne' : Nonempty (aux_sym_788 dep) := ⟨⟨(aux_sym_8036.some, 0), (h_step_32633 aux_sym_8036.some).1⟩⟩
  set b : ℝ := (Fintype.card (AuxNs4096.aux_sym_9450.aux_sym_384 dep) : ℝ) with hb
  have h_step_38100 : 100 * (b + 1) * ε ≤ 1 := h_step_18298
  intro p _ _ W ζ σ E V y ex aux_sym_4795 hσ hp
  obtain ⟨P, aux_sym_3450, aux_sym_476, aux_sym_2937, h_step_47036, ok, aux_sym_10069⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := aux_le_lem_4224 (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have h_step_21200 : P.Δ = ε * P.N := h_step_47036 ▸ ok.aux_sym_4008
  have h_step_26491 : P.R + P.Δ + 3 ≤ p := by
    rw [aux_sym_2937, h_step_21200, aux_sym_476, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have ex' : AuxNs4096.AuxNs124 ζ (σ ^ 2) := ex
  have lt : ∀ β : AuxNs4096.aux_sym_9450.aux_sym_384 dep, aux_sym_10603 dep β < n := fun β => lt_of_lt_of_le β.2 (h_step_32633 β.1.1).2
  obtain ⟨aux_sym_3452⟩ := ex'.blocks (aux_sym_10603 dep) E lt aux_sym_4795
  let d : AuxStruct249 ζ (σ ^ 2) (aux_sym_10603 dep) E := ⟨ex', lt, aux_sym_4795, aux_sym_3452⟩
  obtain ⟨D, m, ⟨h⟩⟩ := aux_exists_lem_581 d ok h_step_26491 hp2
  let S := aux_sym_5167.G.auxDef_7393 d ok h_step_26491 h
  have aux_sym_7933 : zmodEvalDef ⟨A, ε, hA, hε⟩ ζ E σ = S.X.aux_sym_7933 S.P :=
    congrArg₂ AuxStruct315.rel (hB.aux_sym_2783 d hne' aux_sym_3450) (hB.aux_sym_2056 d hne' aux_sym_3450 aux_sym_476 h_step_21200)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · have aux_sym_3679 := (abs_le.1 S.measure_card_le_lem_3).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [h_step_47036]; nlinarith
    have pos : 0 ≤ P.r * volume.real (AuxNs4096.AuxNs5507.auxDef_11378 (AuxNs4096.aux_sym_9450.aux_sym_384 dep) P.N) := aux_sym_6589.le.trans aux_sym_10069
    rw [aux_sym_7933]
    change -(10 * b * P.ε * (P.r * volume.real (AuxNs4096.AuxNs5507.auxDef_11378 _ P.N))) ≤
      S.X.aux_sym_7933 S.P - P.r * volume.real (AuxNs4096.AuxNs5507.auxDef_11378 _ P.N) at aux_sym_3679
    nlinarith
  · have pr := zmod_eval_lem_4 d ok h_step_26491 h hB h_step_32633 (s := ⟨A, ε, hA, hε⟩) aux_sym_3450 aux_sym_476 h_step_21200 (k := k) y
    have key := h_step_23341 S ((le_of_eq h_step_47036).trans aux_sym_3785) (AuxNs4792 ι V)
      (fun a => (AuxStruct286.S dep ⟨A, ε, hA, hε⟩ (auxDef_14061 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (aux_sym_7011 ζ E σ))
      (aux_sym_5167.auxDef_2058 p dep P.N y) x x'
      (hx.mono fun a ha => pr a ha) (hx'.mono fun a ha => pr a ha)
    have h_step_3846 : AuxStruct286.N ⟨A, ε, hA, hε⟩ * σ = P.N := aux_sym_476.symm
    simp only [aux_sym_7206, AuxNs4096.aux_sym_7815.eval_eq_lem_132]
    rw [h_step_3846, aux_sym_7933]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.aux_lt_lem_442.le)
    change C * _ * P.ε ≤ 1 / (k : ℝ)
    rw [h_step_47036]
    have hw' : ((aux_decl_877 x : ℝ) + aux_decl_877 x') ≤ k := by exact_mod_cast hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC) hε.le).trans h_step_47369

end aux_sym_5167.E.aux_sym_5792
