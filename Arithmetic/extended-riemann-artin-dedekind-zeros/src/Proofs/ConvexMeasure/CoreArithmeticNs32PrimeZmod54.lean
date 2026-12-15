module

public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.ConvexMeasureNs1508PrimeZmod4
public import Proofs.ConvexMeasure.ConvexMeasureNs1508CoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasureLog
public import Proofs.CombinatoricsGraph.ConvexMeasureNs1508CombinatoricsGraphEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 Classical

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

def primeZmodDef_54 (P : ℕ) (pt : ℤ × ℤ) : OnePoint (ZMod P) :=
  if ((pt.2 : ℤ) : ZMod P) = 0 then OnePoint.infty
  else OnePoint.some (((pt.1 : ℤ) : ZMod P) * (((pt.2 : ℤ) : ZMod P))⁻¹)

def zmodPrimeZmodDef_4 {k : ℕ} (P : Nat.Primes) (n : ℕ) (ν : Fin k → ℤ) (nd : Fin k → Node2) (t : ℝ≥0) (c ρ₀ : Fin k → ℝ≥0)
    (g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun u =>
  if h : ∃ i, Node2.IsSubmoduleIffPred (P : ℕ) (some (ν i)) = u then
    (t * c h.choose) • primeZmodDef_48 P n (IsZmodEqPred6 (ρ₀ h.choose) (g h.choose)) E (nd h.choose)
  else 0

theorem convex_measure_prop_of_inj_abs_lem_6 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (hk : 3 ≤ k) (h_mem_hyp_2636 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt)
    (log_height_finrank_log_le_lem_8 : (∀ i, (|ν i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (h_le_hyp_7066 : (t : ℝ) ≤ sc.G) (R : ℕ) (h_eq_hyp_8782 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (nd : Fin k → Node2)
    (hnd : ∀ i (u : ℤ), nd i = some u → |u| ≤ 2) (c ρ₀ : Fin k → ℝ≥0)
    (hc : ∀ i, (c i : ℝ) + r + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ i α, ConvexMeasureNs1910 sc.n (g i α)) (hg : ∀ i α m μ, g i α m μ ≤ 1)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : Fin k → Φ × Fin (r + 1) → ℕ} [∀ i α, NeZero (Q i α)]
    (diff_on_diff_exists_lem_8 : ∀ i α, Real.log (Q i α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q' α)] (J : ∀ i α, w.ConvexMeasureNs1206 sc (Q i α) (g i α))
    (hQ : ∀ i α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q i α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α) {o : ℝ}
    (ho : ∀ i, WittSubspaceNs982 (ConvexMeasureNs1988.smul (c i) (wittSubspaceDef_20 Q' (nd i) (ρ₀ i) (IsZmodPropPred18 (ρ₀ i) (J i)))) (R / t) o) :
    Full.IsLinearRecurrenceExistsPred2 sc (sc.τ / sc.T)
      (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R fun i => ConvexMeasureNs1988.smul (c i) (wittSubspaceDef_20 Q' (nd i) (ρ₀ i) (IsZmodPropPred18 (ρ₀ i) (J i))))
      (fun P E => ((k : ℝ≥0) * t)⁻¹ •
        zmodDef_6 (P : ℕ) (Finset.univ.image fun i => Node2.IsSubmoduleIffPred (P : ℕ) (some (ν i))) (zmodPrimeZmodDef_4 P sc.n ν nd t c ρ₀ g E)
          (primeZmodDef_54 (P : ℕ) pt))
      (ConvexMeasureNs1482.tendstoDef sc 6 + 10 * o) := by
  intro X hX
  obtain ⟨h_le_hyp_14844, h_step_hyp_6868, -, -, -, -⟩ := ConvexMeasureNs1508.convex_measure_le_lem_798 mvpoly_poly_supp_mem_lem_114
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_le_hyp_1724 : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := ho ⟨0, by omega⟩ X hX
    exact dist_nonneg.trans hu
  have core_arithmetic_eq_lem_23628 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := Real.rpow_nonneg val_fld_2864.le _
  have h_mem_hyp_2100 : ∀ i, PolynomialRingsNs52.WittSubspaceNs42 (ConvexMeasureNs1988.smul (c i) (wittSubspaceDef_20 Q' (nd i) (ρ₀ i) (IsZmodPropPred18 (ρ₀ i) (J i))))
      (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) := fun i =>
    ConvexMeasureNs1508.convex_measure_prop_of_log_card_lem_50 mvpoly_poly_supp_mem_lem_114 (nd i) (hnd i) (c i) (ρ₀ i) (hc i) (J i) (hQ i) hQ' (diff_on_diff_exists_lem_8 i) hnm
  have h_step_hyp_26672 := ConvexMeasureNs1508.convex_measure_prop_of_inj_abs_lem_4 mvpoly_poly_supp_mem_lem_114 hν hk h_mem_hyp_2636 matrix_linear_exists_lem_288 log_height_finrank_log_le_lem_8 t htT h_le_hyp_7066 R h_eq_hyp_8782 hΛ _ ho h_mem_hyp_2100 X hX
  have hρ : ∀ i, (r : ℝ) + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro i
    have h1 := hc i
    have h2 := (c i).2
    linarith
  have h_coeff_eq_hyp_48 := fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
    convex_measure_prop_of_log_card_lem_58 mvpoly_poly_supp_mem_lem_114 (nd i) (hnd i) (ρ₀ i) (hρ i) (J i) (hst i) (hg i) (hQ i) hQ' (diff_on_diff_exists_lem_8 i) hnm X hX
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 sc.ω Finset.univ (fun _ => ConvexMeasureNs1482.tendstoDef sc 5) _ h_coeff_eq_hyp_48
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω core_arithmetic_eq_lem_7230 h_step_hyp_26672) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (k : ℝ) * ConvexMeasureNs1482.tendstoDef sc 5 ≤ sc.T ^ (1 / 1000 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 5 :=
      mul_le_mul_of_nonneg_right h_mem_hyp_2636 (Real.rpow_nonneg val_fld_2864.le _)
    linarith
  · rintro P - ⟨h4, hinj, h_mem_hyp_2336⟩ E hE h_eq_hyp_4374
    have h_norm_le_hyp_32 : ∀ i, dist (w.A.primeDef_126 P ((wittSubspaceDef_20 Q' (nd i) (ρ₀ i) (IsZmodPropPred18 (ρ₀ i) (J i))).Y X))
        ((w.core P).convexMeasureDef_4 (primeZmodDef_48 P sc.n (IsZmodEqPred6 (ρ₀ i) (g i)) E (nd i))) ≤ ConvexMeasureNs1482.tendstoDef sc 5 :=
      fun i => h4 i (Finset.mem_univ i) E hE h_eq_hyp_4374
    set y : Fin k → (w.core P).W'.M.F := fun i => c i • primeZmodDef_48 P sc.n (IsZmodEqPred6 (ρ₀ i) (g i)) E (nd i) with hy
    have IsConvexMeasureExistsPred82 : ∀ v, zmodPrimeZmodDef_4 P sc.n ν nd t c ρ₀ g E (Node2.IsSubmoduleIffPred (P : ℕ) (some (ν v))) = t • y v := by
      intro v
      have hex : ∃ i, Node2.IsSubmoduleIffPred (P : ℕ) (some (ν i)) = Node2.IsSubmoduleIffPred (P : ℕ) (some (ν v)) := ⟨v, rfl⟩
      have hch : hex.choose = v := hinj hex.choose_spec
      rw [zmodPrimeZmodDef_4, dif_pos hex, hch, hy, mul_smul]
    have hd : ∀ v, dist (w.A.primeDef_126 P ((ConvexMeasureNs1988.smul (c v) (wittSubspaceDef_20 Q' (nd v) (ρ₀ v) (IsZmodPropPred18 (ρ₀ v) (J v)))).Y X))
        ((w.core P).convexMeasureDef_4 (y v)) ≤ sc.T ^ (1 / 1000 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 5 := by
      intro v
      have h_exp_le_hyp_16 : (c v : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
        have h1 := hc v
        have h2 := (ρ₀ v).2
        have h3 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith
      show dist (w.A.primeDef_126 P (c v • (wittSubspaceDef_20 Q' (nd v) (ρ₀ v) (IsZmodPropPred18 (ρ₀ v) (J v))).Y X))
        ((w.core P).convexMeasureDef_4 (c v • primeZmodDef_48 P sc.n (IsZmodEqPred6 (ρ₀ v) (g v)) E (nd v))) ≤ _
      rw [PlacedTensorLiouville.MatrixLinearNs110.convex_measure_eq_lem_6320, (w.core P).convex_measure_eq_zero_lem_566, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      exact mul_le_mul h_exp_le_hyp_16 (h_norm_le_hyp_32 v) dist_nonneg (Real.rpow_nonneg val_fld_2864.le _)
    have hsum : ∑ v, dist (w.A.primeDef_126 P ((ConvexMeasureNs1988.smul (c v) (wittSubspaceDef_20 Q' (nd v) (ρ₀ v) (IsZmodPropPred18 (ρ₀ v) (J v)))).Y X))
        ((w.core P).convexMeasureDef_4 (y v)) ≤ k * (sc.T ^ (1 / 1000 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 5) := by
      calc _ ≤ ∑ _v : Fin k, sc.T ^ (1 / 1000 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 5 := Finset.sum_le_sum fun v _ => hd v
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have log_height_le_lem_26 : 2 * (∑ v, dist (w.A.primeDef_126 P ((ConvexMeasureNs1988.smul (c v) (wittSubspaceDef_20 Q' (nd v) (ρ₀ v) (IsZmodPropPred18 (ρ₀ v) (J v)))).Y X))
        ((w.core P).convexMeasureDef_4 (y v))) / k ≤ 2 * (sc.T ^ (1 / 1000 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 5) := by
      rw [div_le_iff₀ core_arithmetic_exists_lem_758]
      linarith
    have h_le_hyp_9176 : 20 / (t : ℝ) ≤ 20 / sc.T := div_le_div_of_nonneg_left (by norm_num) val_fld_2864 htT
    have h_le_hyp_11598 : 20 / sc.T = 20 * (1 / sc.T) := by ring
    have h_step_hyp_48100 : 10 / sc.T = 10 * (1 / sc.T) := by ring
    refine le_trans (h_mem_hyp_2336 y _ IsConvexMeasureExistsPred82) ?_
    beta_reduce
    linarith

theorem convex_measure_prop_of_inj_abs_lem_2 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (hk : 3 ≤ k) (h_mem_hyp_2636 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt)
    (log_height_finrank_log_le_lem_8 : (∀ i, (|ν i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (h_le_hyp_7066 : (t : ℝ) ≤ sc.G) (R : ℕ) (h_eq_hyp_8782 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (nd : Fin k → Node2)
    (hnd : ∀ i (u : ℤ), nd i = some u → |u| ≤ 2) (c ρ₀ : Fin k → ℝ≥0)
    (hc : ∀ i, (c i : ℝ) + r + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ i α, ConvexMeasureNs1910 sc.n (g i α)) (hg : ∀ i α m μ, g i α m μ ≤ 1)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : Fin k → Φ × Fin (r + 1) → ℕ} [∀ i α, NeZero (Q i α)]
    (diff_on_diff_exists_lem_8 : ∀ i α, Real.log (Q i α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ i α, w.ConvexMeasureNs1206 sc (Q i α) (g i α)) (q₀ : ℕ) [NeZero q₀]
    (hQ : ∀ i α, 3 ^ r * (r + 1) * (q₀ : ℝ) * sc.T ^ 10 ≤ Q i α) (hq₀ : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀)
    {o : ℝ} (h_le_hyp_1830 : o ≤ 1 / 100) (ho : ∀ i, WittSubspaceNs982 (ConvexMeasureNs1988.smul (c i) (wittSubspaceDef_20 (fun _ => q₀) (nd i) (ρ₀ i) (IsZmodPropPred18 (ρ₀ i) (J i)))) (R / t) o)
    (c' : ℝ≥0) (hc' : (c' : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst' : ∀ α, ConvexMeasureNs1910 sc.n (a' α)) (ha' : ∀ α m μ, a' α m μ ≤ 1) (J' : ∀ α, w.ConvexMeasureNs1206 sc q₀ (a' α)) (δ₀ : ℝ)
    (h_step_hyp_26934 : sc.ω.ConvexMeasureNs2124 (1 / 8) fun P => ∀ E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E →
      dist (((((k : ℝ≥0) * t)⁻¹ •
        zmodDef_6 (P : ℕ) (Finset.univ.image fun i => Node2.IsSubmoduleIffPred (P : ℕ) (some (ν i))) (zmodPrimeZmodDef_4 P sc.n ν nd t c ρ₀ g E)
          (primeZmodDef_54 (P : ℕ) pt)) : (w.core P).W'.M.F)) (c' • primeZmodDef_48 P sc.n (fun φ l => a' (φ, l)) E (some 0)) ≤ δ₀) :
    MatrixLinearExpansionNs (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R fun i => ConvexMeasureNs1988.smul (c i) (wittSubspaceDef_20 (fun _ => q₀) (nd i) (ρ₀ i) (IsZmodPropPred18 (ρ₀ i) (J i))))
      (ConvexMeasureNs1988.smul c' (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988)) (δ₀ + ConvexMeasureNs1482.tendstoDef sc 7 + 50 * o) := by
  intro X hX
  obtain ⟨-, -, h_le_hyp_11184, h_le_hyp_4630, h_abs_le_hyp_42, h_le_hyp_7412⟩ := ConvexMeasureNs1508.convex_measure_le_lem_798 mvpoly_poly_supp_mem_lem_114
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  have h_le_hyp_1724 : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := ho ⟨0, core_arithmetic_exists_lem_758⟩ X hX
    exact dist_nonneg.trans hu
  have h7 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 7 := Real.rpow_nonneg val_fld_2864.le _
  have core_arithmetic_eq_lem_23628 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := Real.rpow_nonneg val_fld_2864.le _
  have hlq : ∀ _ : Φ × Fin (r + 1), Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro α
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₀)
    have a1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith [sc.artin_galois_le_lem_1846])
    have hfac : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
    have hle : (q₀ : ℝ) ≤ Q ⟨0, core_arithmetic_exists_lem_758⟩ α := by
      have h1 := hQ ⟨0, core_arithmetic_exists_lem_758⟩ α
      nlinarith [mul_le_mul_of_nonneg_left hfac (by linarith : (0 : ℝ) ≤ q₀)]
    exact (Real.log_le_log (by linarith) hle).trans (diff_on_diff_exists_lem_8 ⟨0, core_arithmetic_exists_lem_758⟩ α)
  have hS := convex_measure_prop_of_inj_abs_lem_6 (Q' := fun _ => q₀) mvpoly_poly_supp_mem_lem_114 hν hk h_mem_hyp_2636 matrix_linear_exists_lem_288 log_height_finrank_log_le_lem_8 t htT h_le_hyp_7066 R h_eq_hyp_8782 hΛ nd hnd c ρ₀ hc hst hg
    hnm diff_on_diff_exists_lem_8 J (fun i α _ => hQ i α) (fun _ => hq₀) ho
  obtain ⟨hTS, hTR⟩ := ConvexMeasureNs1508.combinatorics_graph_prop_of_log_card_lem mvpoly_poly_supp_mem_lem_114 q₀ c' hc' hst' ha' J' hnm hq₀ hlq
  have h_mem_hyp_2100 := fun i => ConvexMeasureNs1508.convex_measure_prop_of_log_card_lem_50 (Q' := fun _ => q₀) mvpoly_poly_supp_mem_lem_114 (nd i) (hnd i) (c i) (ρ₀ i) (hc i) (J i)
    (fun α _ => hQ i α) (fun _ => hq₀) (diff_on_diff_exists_lem_8 i) hnm
  have zmodDef_324 := ConvexMeasureNs1508.convex_measure_prop_of_inj_abs_lem_8 mvpoly_poly_supp_mem_lem_114 hν hk h_mem_hyp_2636 matrix_linear_exists_lem_288 log_height_finrank_log_le_lem_8 t htT h_le_hyp_7066 R h_eq_hyp_8782 _ ho h_mem_hyp_2100
  have hτ : 0 < sc.τ / sc.T := div_pos sc.core_arithmetic_lt_lem_244 val_fld_2864
  have h_mem_hyp_4058 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.core_arithmetic_lt_lem_244.le (by linarith [sc.artin_galois_le_lem_1846])
  have hq : ∀ _ : Φ × Fin (r + 1), 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * q₀ := by
    intro _
    rw [div_mul_eq_mul_div, le_div_iff₀ val_fld_2864]
    linarith
  have hε : ConvexMeasureNs1482.tendstoDef sc 6 + 10 * o + ConvexMeasureNs1482.tendstoDef sc 6 ≤ 1 / 2 := by linarith
  have hN := ConvexMeasureNs1508.convex_measure_prop_of_log_prime_lem_14 mvpoly_poly_supp_mem_lem_114 hΛ hτ h_mem_hyp_4058 hnm hq hlq zmodDef_324 hTR hε hS hTS h_step_hyp_26934
  refine (hN X hX).trans ?_
  have h_le_hyp_11598 : 20 / sc.T = 20 * (1 / sc.T) := by ring
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs32
