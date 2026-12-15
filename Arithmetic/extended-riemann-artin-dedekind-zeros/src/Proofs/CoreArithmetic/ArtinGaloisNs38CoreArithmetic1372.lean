module

public import Proofs.CoreArithmetic.ArtinGaloisNs38CoreArithmeticZmodPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs3708DetEq342

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

def coreArithmeticDef_1372 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {r : ℕ} (B : Fin (r + 1) → WittSubspaceNs122) (ϱ : ℝ≥0)
    (y : W.M.F) : W.M.F :=
  (List.finRange (r + 1)).reverse.foldl (fun x l => ideal_exists_lem W (B l) ϱ x) y

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

theorem CoreArithmeticNs2846.artin_galois_le_lem_1330 {X : Type*} [PseudoMetricSpace X] : ∀ (m : ℕ) (f : Fin m → X → X)
    (_ : ∀ l a b, dist (f l a) (f l b) ≤ dist a b) (Z : ℕ → X) (e : Fin m → ℝ)
    (_ : ∀ l : Fin m, dist (f l (Z ((l : ℕ) + 1))) (Z l) ≤ e l) (a : X),
    dist ((List.finRange m).reverse.foldl (fun x l => f l x) a) (Z 0) ≤ dist a (Z m) + ∑ l, e l
  | 0, f, hf, Z, e, core_arithmetic_exists_lem_630, a => by simp
  | m + 1, f, hf, Z, e, core_arithmetic_exists_lem_630, a => by
    rw [List.finRange_succ_last, List.reverse_append, ← List.map_reverse]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.foldl_cons, List.foldl_map]
    have ih := CoreArithmeticNs2846.artin_galois_le_lem_1330 m (fun l => f (Fin.castSucc l))
      (fun l a b => hf _ a b) Z (fun l => e (Fin.castSucc l))
      (fun l => by simpa only [Fin.coe_castSucc] using core_arithmetic_exists_lem_630 (Fin.castSucc l)) (f (Fin.last m) a)
    have h1 := hf (Fin.last m) a (Z (m + 1))
    have h2 := core_arithmetic_exists_lem_630 (Fin.last m)
    simp only [Fin.val_last] at h2
    have h3 := dist_triangle (f (Fin.last m) a) (f (Fin.last m) (Z (m + 1))) (Z m)
    rw [Fin.sum_univ_castSucc]
    linarith

theorem core_arithmetic_prop_lem_274 (S : WittSubspaceNs1120 D) {n r : ℕ} {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ]
    {A : Fin (r + 1) × ν → ℕ → ℝ → ℝ≥0} (hA : ∀ x, AnalyticZeroFree.ConvexMeasureNs1910 n (A x)) {ϱ : ℝ≥0}
    (h_lt_hyp_82 : ∀ x, ∀ μ ∈ matrix_linear_eq_lem_80 p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → WittSubspaceNs122) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, towerBound → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, towerBound → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (IsMvpolyPolyIdealEqZeroPred12 W (G l)) (IsMvpolyPolyIdealEqZeroPred12 W (G' l)) ≤ η₁ l)
    {T : towerBound → Θ} {E : towerBound → Fin (r + 1) × ν → ZMod (p ^ n)} (hT : ∀ l, IsConvexMeasureEqPred184 T (G' l))
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ l, IsConvexMeasureEqPred184 (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => E ω x) (G' l))
    (hU : ∀ l, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => E ω x) (G' l)))
    (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : Fin (r + 1) × ν → ZMod (p ^ n)), (∀ x', x'.1 < x.1 → X x' = X' x') → φ x t X = φ x t X')
    (h_mem_hyp_1420 : ∀ l, ∃ y₀ : W.M.F, (B l).ArtinGaloisNs2186 y₀ ∧
      dist (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)) y₀ ≤ η₂ l)
    (h_eq_hyp_3718 : ∀ l, ∃ z₀ : W.M.F, (B l).MatrixLinearNs2764 W z₀ ∧
      dist (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun x : {x : Fin (r + 1) × ν // l ≤ x.1} => A x) fun ω x => E ω x) z₀ ≤ η₂ l) :
    dist (coreArithmeticDef_1372 W B ϱ (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)))
      (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A E) ≤ ∑ l, (2 * ϱ * η₁ l + 4 * η₂ l) := by
  have h_step_hyp_15028 : ∀ (l : Fin (r + 1)) (a b : W.M.F),
      dist (ideal_exists_lem W (B l) ϱ a) (ideal_exists_lem W (B l) ϱ b) ≤ dist a b := by
    intro l a b
    unfold ideal_exists_lem
    have h1 := convex_measure_eq_lem_7224 (a ⊞₂ ϱ • (B l).top W) (ϱ • (B l).mvpoly_poly_eq_lem_14 W) (b ⊞₂ ϱ • (B l).top W) (ϱ • (B l).mvpoly_poly_eq_lem_14 W)
    have h2 := convex_measure_eq_lem_7224 a (ϱ • (B l).top W) b (ϱ • (B l).top W)
    simp only [dist_self, add_zero] at h1 h2
    exact h1.trans h2
  set Z : ℕ → W.M.F := fun k => AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A fun ω x =>
    if (x.1 : ℕ) < k then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x with IsConvexMeasureExistsPred82
  have key := CoreArithmeticNs2846.artin_galois_le_lem_1330 (r + 1) (fun l => ideal_exists_lem W (B l) ϱ) h_step_hyp_15028 Z
    (fun l => 2 * ϱ * η₁ l + 4 * η₂ l)
    (fun l => CoreArithmeticNs3708.convex_measure_prop_of_exp_card_lem_4 S hA h_lt_hyp_82 B G hG G' η₁ η₂ h₁ hT polynomial_rings_le_of_mvpoly_poly_lem_152 hU u φ hφ h_mem_hyp_1420 h_eq_hyp_3718 l)
    (Z (r + 1))
  have h_step_hyp_32580 : Z (r + 1) = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    simp only [IsConvexMeasureExistsPred82]
    congr 1
    funext ω x
    rw [if_pos x.1.isLt]
  have h_diff_hyp : Z 0 = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A E := by
    simp only [IsConvexMeasureExistsPred82, Nat.not_lt_zero, if_false]
  rw [dist_self, zero_add, h_step_hyp_32580, h_diff_hyp] at key
  exact key

end ArtinDedekindLSeries.ArtinGaloisNs38
