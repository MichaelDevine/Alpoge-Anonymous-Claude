module

public import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmetic364
public import Proofs.MatrixLinear.MatrixLinearNs1650SubmodulePrimeAbs
public import Proofs.MatrixLinear.ConvexMeasureNs1770PairPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1770CombinatoricsGraphEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1770FiniteAbs440Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open ConvexMeasureNs1770

private theorem convex_measure_prop_lem_1186 {α β : Type} {q : β → Prop} {f : α → β} {x : ArtinGaloisJoinNs α}
    (h : x.CoreArithmeticNs186 fun a => q (f a)) :
    (x.map f).CoreArithmeticNs186 q :=
  ArtinGaloisJoinNs.CoreArithmeticNs186.polynomial_rings_eq_lem_4 (q := fun a => q (f a)) (g := fun a => .atom (f a)) (fun _ ha => ha) h
private theorem convex_measure_exists_lem_294 {V V' : Type} (f : V → V') {a : CoreArithmeticNs2806 V} (h : a.ConvexMeasureSitesNs2) : (a.map f).ConvexMeasureSitesNs2 := by
  cases a <;> exact h
private theorem abs_le_lem_2164 {ρ a : ℝ} :
    ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨|ρ| + |a| + 3, fun σ hσ => ?_⟩
  have h3 : 3 ≤ σ := by linarith [abs_nonneg ρ, abs_nonneg a]
  have sq := mul_le_mul_of_nonneg_right hσ (by linarith : (0 : ℝ) ≤ σ)
  have convexMeasureDef_696 : σ * σ ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith [le_abs_self ρ, le_abs_self a]
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ}
  {ζ : Heights.SchemesCurvesNs758 W n} {σ : ℝ}
  {E : MatrixLinearNs1586 n → MatrixLinearNs370.towerBound → ZMod (p ^ n)}
  (d : ArtinGaloisNs2300 ζ (σ ^ 2) (artinGaloisDef_1574 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) (zmodZmodDef_30 E)) {P : ConvexMeasureNs1122}

private theorem card_eq_of_inj_zmod_lem (ok : P.ConvexMeasureSitesNs2 (artinGaloisDef_1574 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) (σ ^ 2))
    (h_eq_hyp_4572 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : TensorLiouvilleNs16 d.polynomial_rings_eq_lem_2166 P D),
      Nonempty (PrimeStruct p (dep := MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.convex_measure_eventually_lem_110 hp
  obtain ⟨D, hD, hw⟩ := ((convex_measure_eventually_lem_60 d.polynomial_rings_eq_lem_2166 ok c).and hc).exists
  obtain ⟨m⟩ := hD hw
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.matrix_linear_mem_of_mvpoly_poly_lem_134]) ok.ε_pos.le
  have hN : 0 < P.N := pos_of_mul_pos_right (by rw [← ok.abelian_heights_eq_lem_1160]; exact hΔ) ok.ε_pos.le
  exact ⟨D, m, convex_measure_nonempty_of_prime_lem m.a.rep (fun I β hI => m.core_arithmetic_prop_lem_2 h_eq_hyp_4572 I β hI) (by linarith [ok.prop_fld_1190])⟩
variable (ok : P.ConvexMeasureSitesNs2 (artinGaloisDef_1574 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) (σ ^ 2)) (h_eq_hyp_4572 : P.R + P.Δ + 3 ≤ p)
  {D : ℕ} {m : TensorLiouvilleNs16 d.polynomial_rings_eq_lem_2166 P D}
  (h : PrimeStruct p (dep := MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) m.a.T D P.N)
abbrev ConvexMeasureNs1770.IsZmodLtPred8 : ConvexMeasureNs860 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) :=
  ⟨p, W.M, σ ^ 2, d.polynomial_rings_eq_lem_2166, P, ok, D, m, h_eq_hyp_4572, h⟩

private theorem mvpoly_poly_eq_lem_28 (hn : 0 < n) {s : CoreArithmeticNs3364} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
    (hΔ : P.Δ = s.ε * P.N)
    (a : CoreArithmeticNs2806 (ArtinGaloisNs1088 (ZMod (p ^ n)))) (ha : a.ConvexMeasureSitesNs2) :
    (IsZmodLtPred8 d ok h_eq_hyp_4572 h).Pair ((s.S n a).eval (primeZmodDef_38 ζ E σ)) (submoduleAbsDef_8 p (MatrixLinearNs370.AlgClosureLoc6 p) n P.N a) := by
  cases a with
  | t z T θ =>
    obtain ⟨hT, -⟩ := ha
    exact Or.inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, convex_measure_eq_lem_1958 hn hT,
      card_eq_of_zmod_lem_24 d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨h1, ⟨l, hl⟩, -⟩ := ha
    obtain ⟨β, rfl⟩ := core_arithmetic_le_lem_6356 hn l
    exact Or.inr ⟨ω, γ * P.N, h1, ⟨β, hl⟩, convex_measure_prop_lem_432 d hA hN hΔ ω γ, rfl⟩
end Prime

theorem convex_measure_eq_lem_2560 : IsPrimeZmodExistsPred18 coreArithmeticDef_364 finrankDef_10 := by
  intro n V 𝒲 η hn h_step_hyp_7150 hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := finrank_abs_le_lem_20 (WittSubspaceNs1048.wittSubspaceDef_1006 n)
  obtain ⟨K, hK, h_le_hyp_13050⟩ : ∃ K : ℝ, 0 ≤ C * K ∧ ∀ q ∈ 𝒲, (absDef_456 q.1 : ℝ) + absDef_456 q.2 ≤ K :=
    ⟨Nat.cast (𝒲.map fun q => absDef_456 q.1 + absDef_456 q.2).sum, mul_nonneg hC (Nat.cast_nonneg _),
      fun q hq => by
        rw [← Nat.cast_add, Nat.cast_le]
        exact List.le_sum_of_mem (List.mem_map_of_mem hq)⟩
  set b : ℝ := Nat.cast (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 (WittSubspaceNs1048.wittSubspaceDef_1006 n)))
  have hb : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * K + 1)))
  have hε : 0 < ε := lt_min hε₀ (lt_min (div_pos one_pos (by linarith)) (div_pos hη (by linarith)))
  have hε₁ : 100 * (b + 1) * ε ≤ 1 :=
    (le_div_iff₀' (by linarith)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hε₂ : ε * (C * K + 1) ≤ η :=
    (le_div_iff₀ (by linarith)).1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨A, ρ, v₀, σ₀, hA, hv₀, coreArithmeticDef_1500⟩ := witt_subspace_eq_lem_3394 (artinGaloisDef_1574 (WittSubspaceNs1048.wittSubspaceDef_1006 n)) hε hε₁
  obtain ⟨σ₁, h_step_hyp_15786⟩ := abs_le_lem_2164 (ρ := ρ) (a := ε * (ε / A))
  let s : CoreArithmeticNs3364 := ⟨A, ε, hA, hε⟩
  refine ⟨s, v₀ / 2, max σ₀ σ₁, half_pos hv₀, ?_⟩
  intro p _ _ W ζ σ E y hX hU hσ hp3
  obtain ⟨P, h_step_hyp_15192, hPN, hPR, hPε, ok, core_arithmetic_eq_lem_15176⟩ := coreArithmeticDef_1500 σ ((le_max_left _ _).trans hσ)
  have hl := h_step_hyp_15786 σ ((le_max_right _ _).trans hσ)
  have hN : P.N = s.N * σ := hPN
  have hΔ : P.Δ = s.ε * P.N := by rw [ok.abelian_heights_eq_lem_1160, hPε]
  have h_eq_hyp_4572 : P.R + P.Δ + 3 ≤ p := by
    have e : ε * (ε / A * σ) = ε * (ε / A) * σ := by ring
    rw [ok.abelian_heights_eq_lem_1160, hPR, hPε, hPN, e]
    linarith [hl.1]
  have hp2 : p ≠ 2 := by
    have : (2 : ℝ) < p := hl.2.trans_le hp3
    rintro rfl
    norm_num at this
  have hX' : PolynomialRingsNs34 ζ (σ ^ 2) := hX
  have d : ArtinGaloisNs2300 ζ (σ ^ 2) (artinGaloisDef_1574 (WittSubspaceNs1048.wittSubspaceDef_1006 n)) (zmodZmodDef_30 E) :=
    ⟨hX', convex_measure_exists_lem_32 hn, convex_measure_lt_of_zmod_lem_24 hU, (hX'.blocks _ _ (convex_measure_exists_lem_32 hn) (convex_measure_lt_of_zmod_lem_24 hU)).some⟩
  obtain ⟨D, m, ⟨hd⟩⟩ := card_eq_of_inj_zmod_lem d ok h_eq_hyp_4572 hp2
  let S := IsZmodLtPred8 d ok h_eq_hyp_4572 hd
  have h_ne_zero_hyp_608 : ConvexMeasureNs2062.rel ((s.M n).eval (primeZmodDef_38 ζ E σ)) ((s.CoreArithmeticNs16 n).eval (primeZmodDef_38 ζ E σ)) = S.X.convexMeasureDef_642 S.P := by
    rw [zmod_eq_lem_286 (s := s) d h_step_hyp_15192, measurable_abs_zmod_exists_lem d h_step_hyp_15192 hN hΔ] <;> rfl
  have abs_sum_le_lem_246 : v₀ / 2 ≤ S.X.convexMeasureDef_642 S.P := by
    have h := (abs_le.1 S.card_abs_le_lem_52).1
    have hv' : v₀ ≤ S.P.r * volume.real (primeDef_218 _ S.P.N) := core_arithmetic_eq_lem_15176
    rw [show S.P.ε = ε from hPε] at h
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 10 * b * ε ≤ 1 / 2) (hv₀.le.trans hv')]
  have hW : ∀ x : ArtinGaloisJoinNs (CoreArithmeticNs2806 V), x.CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2 → (x.map (CoreArithmeticNs2806.map y)).CoreArithmeticNs186 fun a =>
      S.Pair ((s.S n a).eval (primeZmodDef_38 ζ E σ)) (submoduleAbsDef_8 p (MatrixLinearNs370.AlgClosureLoc6 p) n P.N a) :=
    fun x hx => convex_measure_prop_lem_1186 (hx.mono fun a ha =>
      mvpoly_poly_eq_lem_28 (s := s) d ok h_eq_hyp_4572 hd hn h_step_hyp_15192 hN hΔ _ (convex_measure_exists_lem_294 y ha))
  dsimp only
  rw [h_ne_zero_hyp_608, ← hN]
  refine ⟨abs_sum_le_lem_246, fun q hq => ?_⟩
  have hw := h_le_hyp_13050 q hq
  rw [← abs_le_lem_2314 (CoreArithmeticNs2806.map y) q.1, ← abs_le_lem_2314 (CoreArithmeticNs2806.map y) q.2] at hw
  rw [ArtinGaloisJoinNs.matrix_linear_eq_lem_13820, ArtinGaloisJoinNs.matrix_linear_eq_lem_13820]
  refine (H S (hPε.trans_le (min_le_left _ _)) _ _ _ _ _ (hW _ (h_step_hyp_7150 q hq).1)
    (hW _ (h_step_hyp_7150 q hq).2)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  rw [show S.P.ε = ε from hPε]
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC) hε.le]
end PlacedTensorLiouville.MatrixLinearNs1650
