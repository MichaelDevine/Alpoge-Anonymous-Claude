module

public import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmetic364
public import Proofs.MatrixLinear.MatrixLinearNs1650SubmodulePrimeAbs
public import Proofs.MatrixLinear.ConvexMeasureNs1770Pair
public import Proofs.ConvexMeasure.ConvexMeasureNs1770CombinatoricsGraphEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1770FiniteAbs440

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open ConvexMeasureNs1770

private theorem convex_measure_prop_lem_1186 {α β : Type} {q : β → Prop} {f : α → β} {x : ArtinGaloisJoinNs α} (h : x.CoreArithmeticNs186 fun a => q (f a)) :
    (x.map f).CoreArithmeticNs186 q := ArtinGaloisJoinNs.CoreArithmeticNs186.polynomial_rings_eq_lem_4 (q := fun a => q (f a)) (q' := q) (g := fun a => .atom (f a)) (fun _ ha => ha) h

private theorem convex_measure_exists_lem_294 {V V' : Type} (f : V → V') {a : CoreArithmeticNs2806 V} (h : a.ConvexMeasureSitesNs2) : (a.map f).ConvexMeasureSitesNs2 := by
  cases a <;> exact h

private theorem abs_le_lem_2164 {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : Heights.SchemesCurvesNs758 W n} {σ : ℝ}
  {E : MatrixLinearNs1586 n → MatrixLinearNs370.towerBound → ZMod (p ^ n)} (d : ArtinGaloisNs2300 ζ (σ ^ 2) (artinGaloisDef_1574 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) (zmodZmodDef_30 E)) {P : ConvexMeasureNs1122}

private theorem card_eq_of_inj_zmod_lem (ok : P.ConvexMeasureSitesNs2 (artinGaloisDef_1574 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) (σ ^ 2)) (h_eq_hyp_4572 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : TensorLiouvilleNs16 d.polynomial_rings_eq_lem_2166 P D), Nonempty (PrimeStruct p (dep := MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.convex_measure_eventually_lem_110 hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (convex_measure_eventually_lem_60 d.polynomial_rings_eq_lem_2166 ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.matrix_linear_mem_of_mvpoly_poly_lem_134)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.abelian_heights_eq_lem_1160 ▸ hΔ)
  exact ⟨D, m, convex_measure_nonempty_of_prime_lem (dep := MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) m.a.rep (fun I β => m.core_arithmetic_prop_lem_2 h_eq_hyp_4572 I β) (by linarith [ok.prop_fld_1190])⟩

variable (ok : P.ConvexMeasureSitesNs2 (artinGaloisDef_1574 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) (σ ^ 2)) (h_eq_hyp_4572 : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : TensorLiouvilleNs16 d.polynomial_rings_eq_lem_2166 P D}
  (h : PrimeStruct p (dep := MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) m.a.T D P.N)
abbrev ConvexMeasureNs1770.IsZmodLtPred8 : ConvexMeasureNs860 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) := ⟨p, W.M, σ ^ 2, d.polynomial_rings_eq_lem_2166, P, ok, D, m, h_eq_hyp_4572, h⟩

private theorem mvpoly_poly_eq_lem_28 (hn : 0 < n) {s : CoreArithmeticNs3364} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
    (a : CoreArithmeticNs2806 (ArtinGaloisNs1088 (ZMod (p ^ n)))) (ha : a.ConvexMeasureSitesNs2) :
    (IsZmodLtPred8 d ok h_eq_hyp_4572 h).Pair ((s.S n a).eval (primeZmodDef_38 ζ E σ)) (submoduleAbsDef_8 p (MatrixLinearNs370.AlgClosureLoc6 p) n P.N a) := by
  cases a with
  | t z T θ => exact .inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, convex_measure_eq_lem_1958 hn ha.1, card_eq_of_zmod_lem_24 d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    obtain ⟨β, rfl⟩ := core_arithmetic_le_lem_6356 hn l
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨β, hl⟩, convex_measure_prop_lem_432 d hA hN hΔ ω γ, rfl⟩
end Prime

theorem convex_measure_eq_lem_2560 : IsPrimeZmodExistsPred18 coreArithmeticDef_364 finrankDef_10 := by
  intro n V 𝒲 η hn h_step_hyp_7150 hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := finrank_abs_le_lem_20 (WittSubspaceNs1048.wittSubspaceDef_1006 n)
  set k : ℝ := (𝒲.map fun q => ((absDef_456 q.1 : ℝ) + absDef_456 q.2)).sum with hk
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((absDef_456 q.1 : ℝ) + absDef_456 q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have h_le_hyp_10258 : ∀ q ∈ 𝒲, ((absDef_456 q.1 : ℝ) + absDef_456 q.2) ≤ k := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ k := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 (WittSubspaceNs1048.wittSubspaceDef_1006 n)) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * k + 1))) with hε
  have εpos : 0 < ε := by positivity
  have h_step_hyp_20680 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have h_le_hyp_7144 : C * k * ε ≤ η := by
    have : ε ≤ η / (C * k + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, core_arithmetic_eq_lem_15176, par⟩ := witt_subspace_eq_lem_3394 (artinGaloisDef_1574 (WittSubspaceNs1048.wittSubspaceDef_1006 n)) εpos h_step_hyp_20680
  obtain ⟨σ₁, h_step_hyp_15786⟩ := abs_le_lem_2164 (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex deriv_norm_eventually_lem hσ hp val h_prime_hyp
  obtain ⟨P, MatrixLinearNs922, CoreArithmeticStruct18, MatrixLinearNs816, h_step_hyp_53124, ok, convex_measure_eq_lem_7024⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := h_step_hyp_15786 σ ((le_max_right _ _).trans hσ)
  have h_step_hyp_23924 : P.Δ = ε * P.N := h_step_hyp_53124 ▸ ok.abelian_heights_eq_lem_1160
  have h_eq_hyp_4572 : P.R + P.Δ + 3 ≤ p := by
    rw [MatrixLinearNs816, h_step_hyp_23924, CoreArithmeticStruct18, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  obtain ⟨matrixLinearDef_486⟩ := PolynomialRingsNs34.blocks ex (artinGaloisDef_1574 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) (zmodZmodDef_30 E) (convex_measure_exists_lem_32 hn) (convex_measure_lt_of_zmod_lem_24 deriv_norm_eventually_lem)
  let d : ArtinGaloisNs2300 ζ (σ ^ 2) (artinGaloisDef_1574 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) (zmodZmodDef_30 E) := ⟨ex, convex_measure_exists_lem_32 hn, convex_measure_lt_of_zmod_lem_24 deriv_norm_eventually_lem, matrixLinearDef_486⟩
  obtain ⟨D, m, ⟨h⟩⟩ := card_eq_of_inj_zmod_lem d ok h_eq_hyp_4572 hp2
  let S := IsZmodLtPred8 d ok h_eq_hyp_4572 h
  have convexMeasureDef_642 : h_prime_hyp = S.X.convexMeasureDef_642 S.P := congrArg₂ ConvexMeasureNs2062.rel (zmod_eq_lem_286 d MatrixLinearNs922) (measurable_abs_zmod_exists_lem d MatrixLinearNs922 CoreArithmeticStruct18 h_step_hyp_23924)
  have pair := mvpoly_poly_eq_lem_28 d ok h_eq_hyp_4572 h hn (s := ⟨A, ε, hA, εpos⟩) MatrixLinearNs922 CoreArithmeticStruct18 h_step_hyp_23924
  refine ⟨?_, fun q hq => ?_⟩
  · have sum_ne_zero_of_abs_lem := (abs_le.1 S.card_abs_le_lem_52).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [h_step_hyp_53124]; nlinarith
    have pos : 0 ≤ P.r * volume.real (primeDef_218 (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) P.N) := core_arithmetic_eq_lem_15176.le.trans convex_measure_eq_lem_7024
    rw [convexMeasureDef_642]
    change -(10 * b * P.ε * (P.r * volume.real (primeDef_218 _ P.N))) ≤ S.X.convexMeasureDef_642 S.P - P.r * volume.real (primeDef_218 _ P.N) at sum_ne_zero_of_abs_lem
    nlinarith
  · have key := H S (h_step_hyp_53124.le.trans (min_le_left _ _)) _ (fun a => (CoreArithmeticNs3364.S ⟨A, ε, hA, εpos⟩ n a).eval (primeZmodDef_38 ζ E σ))
      (submoduleAbsDef_8 p (MatrixLinearNs370.AlgClosureLoc6 p) n P.N) (q.1.map (CoreArithmeticNs2806.map y)) (q.2.map (CoreArithmeticNs2806.map y))
      (convex_measure_prop_lem_1186 ((h_step_hyp_7150 q hq).1.mono fun a ha => pair _ (convex_measure_exists_lem_294 y ha)))
      (convex_measure_prop_lem_1186 ((h_step_hyp_7150 q hq).2.mono fun a ha => pair _ (convex_measure_exists_lem_294 y ha)))
    have h_step_hyp_4388 : CoreArithmeticNs3364.N ⟨A, ε, hA, εpos⟩ * σ = P.N := CoreArithmeticStruct18.symm
    simp only [val, ArtinGaloisJoinNs.matrix_linear_eq_lem_13820]
    rw [h_step_hyp_4388, convexMeasureDef_642]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.convex_measure_lt_lem_122.le)
    rw [abs_le_lem_2314, abs_le_lem_2314]
    change C * _ * P.ε ≤ η
    rw [h_step_hyp_53124]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_le_hyp_10258 q hq) hC) εpos.le).trans h_le_hyp_7144

end PlacedTensorLiouville.MatrixLinearNs1650
