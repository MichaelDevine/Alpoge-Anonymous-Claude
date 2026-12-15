module

public import Proofs.CoreArithmetic.ArtinGaloisNs38CoreArithmetic1372
public import Proofs.CoreArithmetic.CoreArithmeticNs2970ArtinGaloisLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs2970

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ArtinGaloisNs38

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

theorem core_arithmetic_prop_lem_2018 (S : WittSubspaceNs1120 D) {n r : ℕ} {ι Θ : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ]
    (rk : ι → Fin (r + 1)) {A : ι → ℕ → ℝ → ℝ≥0} (hA : ∀ x, AnalyticZeroFree.ConvexMeasureNs1910 n (A x)) {ϱ : ℝ≥0}
    (h_lt_hyp_82 : ∀ x, ∀ μ ∈ matrix_linear_eq_lem_80 p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → WittSubspaceNs122) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, towerBound → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, towerBound → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (IsMvpolyPolyIdealEqZeroPred12 W (G l)) (IsMvpolyPolyIdealEqZeroPred12 W (G' l)) ≤ η₁ l)
    {V : towerBound → Θ} {E : towerBound → ι → ZMod (p ^ n)} (h_le_hyp_11556 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E V))
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ l, IsConvexMeasureEqPred184 (fun ω (x : {x : ι // rk x < l}) => E ω x) (G' l))
    (hU : ∀ l, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (x : {x : ι // l ≤ rk x}) => E ω x) (G' l)))
    (u : ι → (ZMod (p ^ n))ˣ) (φ : ι → Θ → (ι → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : ι → ZMod (p ^ n)), (∀ x', rk x' < rk x → X x' = X' x') → φ x t X = φ x t X')
    (hV : ∀ l x, rk x ≤ l → IsConvexMeasureEqPred184 (fun ω => φ x (V ω) (E ω)) (G' l))
    (h_mem_hyp_1420 : ∀ l, ∃ y₀ : W.M.F, (B l).ArtinGaloisNs2186 y₀ ∧
      dist (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun x : {x : ι // rk x < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) y₀ ≤ η₂ l)
    (h_eq_hyp_3718 : ∀ l, ∃ z₀ : W.M.F, (B l).MatrixLinearNs2764 W z₀ ∧
      dist (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun x : {x : ι // l ≤ rk x} => A x) fun ω x => E ω x) z₀ ≤ η₂ l) :
    dist (coreArithmeticDef_1372 W B ϱ (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)))
      (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A E) ≤ ∑ l, (2 * ϱ * η₁ l + 4 * η₂ l) := by
  classical
  have h_step_hyp_15028 : ∀ (l : Fin (r + 1)) (a b : W.M.F),
      dist (ideal_exists_lem W (B l) ϱ a) (ideal_exists_lem W (B l) ϱ b) ≤ dist a b := by
    intro l a b
    unfold ideal_exists_lem
    have h1 := convex_measure_eq_lem_7224 (a ⊞₂ ϱ • (B l).top W) (ϱ • (B l).mvpoly_poly_eq_lem_14 W) (b ⊞₂ ϱ • (B l).top W) (ϱ • (B l).mvpoly_poly_eq_lem_14 W)
    have h2 := convex_measure_eq_lem_7224 a (ϱ • (B l).top W) b (ϱ • (B l).top W)
    simp only [dist_self, add_zero] at h1 h2
    exact h1.trans h2
  set M : ℕ → towerBound → ι → ZMod (p ^ n) := fun k ω x =>
    if (rk x : ℕ) < k then (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) else E ω x with hM
  have h_det_hyp_42 : ∀ k, MatrixLinearNs1134 (M k) := by
    intro k
    have h := ArtinGaloisNs492.convex_measure_eq_lem_4406 rk h_le_hyp_11556 (fun x => if (rk x : ℕ) < k then u x else 1)
      (fun x t X => if (rk x : ℕ) < k then φ x t X else 0) (fun x t X X' h => by
        split_ifs
        · exact hφ x t X X' h
        · rfl)
    convert h using 1
    funext ω x
    simp only [hM]
    split_ifs <;> simp
  have h_step_hyp_36800 : MatrixLinearNs1134 fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) :=
    ArtinGaloisNs492.convex_measure_eq_lem_4406 rk h_le_hyp_11556 u φ hφ
  set Z : ℕ → W.M.F := fun k => AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A (M k) with IsConvexMeasureExistsPred82
  have core_arithmetic_exists_lem_630 : ∀ l : Fin (r + 1), dist (ideal_exists_lem W (B l) ϱ (Z ((l : ℕ) + 1))) (Z l) ≤ 2 * ϱ * η₁ l + 4 * η₂ l := by
    intro l
    have hPQ : ∀ x, l ≤ rk x ↔ ¬ rk x < l := fun x => not_lt.symm
    have sp := fun k => ArtinGaloisNs492.core_arithmetic_eq_of_zmod_lem_252 S (fun x => rk x < l) (fun x => l ≤ rk x) hPQ hA (h_det_hyp_42 k)
    have h_step_hyp_43088 : ∀ k, (l : ℕ) ≤ k → (fun ω (x : {x // rk x < l}) => M k ω x) =
        fun ω (x : {x // rk x < l}) => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) := by
      intro k hk
      funext ω x
      have : ((rk x : Fin (r + 1)) : ℕ) < k := lt_of_lt_of_le (Fin.lt_def.1 x.2) hk
      simp only [hM, if_pos this]
    have h_le_hyp_10 : (fun ω (x : {x // l ≤ rk x}) => M l ω x) = fun ω (x : {x // l ≤ rk x}) => E ω x := by
      funext ω x
      have : ¬ ((rk x : Fin (r + 1)) : ℕ) < l := not_lt.2 (Fin.le_def.1 x.2)
      simp only [hM, if_neg this]
    let f : ι → Γ' l → ZMod (p ^ n) := fun x g =>
      if h : ∃ ω, G' l ω = g then φ x (V h.choose) (E h.choose) else 0
    have hf : ∀ x, rk x ≤ l → ∀ ω, f x (G' l ω) = φ x (V ω) (E ω) := by
      intro x hx ω
      have h : ∃ ω', G' l ω' = G' l ω := ⟨ω, rfl⟩
      simp only [f, dif_pos h]
      exact hV l x hx _ _ h.choose_spec
    have h_le_hyp_10294 : (fun ω (x : {x // l ≤ rk x}) => M ((l : ℕ) + 1) ω x) =
        fun ω (x : {x // l ≤ rk x}) => ((if rk x = l then u x else 1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * E ω x +
          (if rk x = l then f x (G' l ω) else 0) := by
      funext ω x
      by_cases hx : rk x = l
      · have : ((rk x : Fin (r + 1)) : ℕ) < l + 1 := by rw [hx]; exact Nat.lt_succ_self _
        simp only [hM, if_pos this, if_pos hx, hf x hx.le ω]
      · have : ¬ ((rk x : Fin (r + 1)) : ℕ) < l + 1 := by
          intro h
          exact hx (Fin.ext (le_antisymm (Nat.lt_succ_iff.1 h) (Fin.le_def.1 x.2)))
        simp only [hM, if_neg this, if_neg hx, Units.val_one, one_mul, add_zero]
    have h_step_hyp_2858 : ConvexMeasureConeNs2 (G' l) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun x : {x // rk x < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) := by
      refine ConvexMeasureConeNs2.mono (AnalyticZeroFree.Cone.convex_measure_eq_lem_2588 S (fun x => hA x)
        (ArtinGaloisNs492.artin_galois_eq_of_inj_lem_6 (fun x => rk x < l) h_step_hyp_36800)) ?_
      intro ω ω' h
      funext x
      have h1 := congrFun (polynomial_rings_le_of_mvpoly_poly_lem_152 l ω ω' h) x
      have h2 := hV l x (le_of_lt x.2) ω ω' h
      simp only at h1 h2 ⊢
      rw [h1, h2]
    have key := core_arithmetic_prop_of_zmod_lem_80 S (σ := {x // l ≤ rk x}) (fun x => hA x) (fun x => h_lt_hyp_82 x) (hG l) (h₁ l)
      (F := fun ω x => E ω x) (hU l) (η₃ := 0) ⟨_, h_step_hyp_2858, by rw [dist_self]⟩ (h_mem_hyp_1420 l) (h_eq_hyp_3718 l)
      (fun x => if rk x = l then u x else 1) (fun x g => if rk x = l then f x g else 0)
    have e1 : Z ((l : ℕ) + 1) = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun x : {x // rk x < l} => A x)
        (fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) ⊞₂
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun x : {x // l ≤ rk x} => A x) (fun ω x =>
          ((if rk x = l then u x else 1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * E ω x +
            (if rk x = l then f x (G' l ω) else 0)) := by
      simp only [IsConvexMeasureExistsPred82]
      rw [sp, h_step_hyp_43088 _ (Nat.le_succ _), h_le_hyp_10294]
    have e0 : Z l = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun x : {x // rk x < l} => A x)
        (fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) ⊞₂
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun x : {x // l ≤ rk x} => A x) (fun ω x => E ω x) := by
      simp only [IsConvexMeasureExistsPred82]
      rw [sp, h_step_hyp_43088 _ le_rfl, h_le_hyp_10]
    rw [e1, e0]
    refine key.trans (le_of_eq ?_)
    ring
  have key := ArtinGaloisNs492.artin_galois_le_lem_1330 (r + 1) (fun l => ideal_exists_lem W (B l) ϱ) h_step_hyp_15028 Z
    (fun l => 2 * ϱ * η₁ l + 4 * η₂ l) core_arithmetic_exists_lem_630 (Z (r + 1))
  have h_step_hyp_32580 : Z (r + 1) = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A fun ω x =>
      (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) := by
    simp only [IsConvexMeasureExistsPred82, hM]
    congr 1
    funext ω x
    rw [if_pos (rk x).isLt]
  have h_diff_hyp : Z 0 = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A E := by
    simp only [IsConvexMeasureExistsPred82, hM, Nat.not_lt_zero, if_false]
  rw [dist_self, zero_add, h_step_hyp_32580, h_diff_hyp] at key
  exact key

end ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs2970
