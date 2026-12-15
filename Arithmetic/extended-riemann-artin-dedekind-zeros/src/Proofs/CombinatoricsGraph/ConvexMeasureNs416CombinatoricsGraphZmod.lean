module

public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNs2144
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureIff
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs620ConvexMeasure402
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.CoreArithmetic.CoreArithmeticNs292CoreArithmeticLe
public import Proofs.ConvexMeasure.CoreArithmeticNs292ZmodMem50
public import Proofs.MatrixLinear.CoreArithmeticNs292PolyMatrixDet
public import Proofs.CoreArithmetic.CoreArithmeticNs292ConvexMeasureZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs402ConvexMeasure1502

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs416

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

open Classical in
theorem combinatorics_graph_prop_of_zmod_lem_20 (S : WittSubspaceNs1120 D) (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : towerBound → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, AnalyticZeroFree.ConvexMeasureNs1910 n (b β)) (hc : ∀ β, AnalyticZeroFree.ConvexMeasureNs1910 n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ matrix_linear_eq_lem_80 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K MatrixLinearNs1982 : 𝔅 → AbsAbsStruct r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (h_step_hyp_8816 : ∀ β i j μ, MatrixLinearNs1982 β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho r i).toNNReal * b β j μ)
    (ν : OnePoint (ZMod p) → ℤ) (h_le_hyp_8874 : ν (OnePoint.some 1) = 1) (h_le_hyp_10708 : ν (OnePoint.some 2) = 2)
    (h_step_hyp_14490 : ν (OnePoint.some 3) = 3) (s : ℤ) (β : 𝔅) :
    norm_integral_eq_of_measurable_lem (zmodZmodDef_46 S n ((3 * a) • MatrixLinearNs1982 β) (fun ω => Z ω β) s) ^ 2 ≤ tensorLiouvilleDef_126 (zmodDef_6 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
            (fun v => core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n (a • K β) (fun ω => Z ω β) (ν v)) (OnePoint.some (s : ZMod p))) (zmodZmodDef_46 S n ((3 * a) • MatrixLinearNs1982 β) (fun ω => Z ω β) s) := by
  classical
  have witt_subspace_eq_lem_1574 : K = fun β => coreArithmeticDef_1914 r (b β) (c β) :=
    funext fun β => funext fun i => funext fun j => funext fun μ => hK β i j μ
  have h_step_hyp_10200 : MatrixLinearNs1982 = fun β => zmodDef_240 r a (b β) (c β) :=
    funext fun β => funext fun i => funext fun j => funext fun μ => h_step_hyp_8816 β i j μ
  subst witt_subspace_eq_lem_1574 h_step_hyp_10200
  obtain ⟨N, hN⟩ : ∃ N : Finset (OnePoint (ZMod p)), N = {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} :=
    ⟨_, rfl⟩
  rw [← hN]
  have h_abs_le_hyp_20 : ∀ β', IsConvexMeasureEqPred56 n (a • coreArithmeticDef_1914 r (b β') (c β')) := fun β' =>
    ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs402.convex_measure_prop_lem_1502 a (hb β') (hc β')
  have hσ : IsConvexMeasureEqPred56 n ((3 * a) • zmodDef_240 r a (b β) (c β)) :=
    ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs402.convex_measure_prop_lem_1370 ha (hb β) (hc β) (hb01 β) fun j μ h => (hbs β j μ h).2
  have h_step_hyp_6148 : IsConvexMeasureLePred148 p ((3 * a) • zmodDef_240 r a (b β) (c β)) :=
    CoreArithmeticNs292.core_arithmetic_prop_lem_102 r ha (hb β) (hb01 β) (fun j μ h => (hbs β j μ h).2) (hcb β)
  have h_step_hyp_6848 : MatrixLinearNs1134 fun ω => Z ω β := CoreArithmeticNs292.convex_measure_prop_of_zmod_lem_218 IsConvexMeasureExistsPred82 β
  have hlift : ∀ v : OnePoint (ZMod p), ∃ w : Node2, w.IsSubmoduleIffPred p = v := by
    intro v
    induction v using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe k => exact ⟨some ((k.val : ℕ) : ℤ), by simp only [Node2.IsSubmoduleIffPred, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  choose lift hlift using hlift
  obtain ⟨ℓ, h_step_hyp_52982⟩ : ∃ ℓ : OnePoint (ZMod p) → Node2, ℓ = fun v => if v ∈ N then some (ν v) else lift v :=
    ⟨_, rfl⟩
  obtain ⟨y, h_step_hyp_12596⟩ : ∃ y : OnePoint (ZMod p) → AbsAbsStruct r,
      y = fun v => if v ∈ N then a • coreArithmeticDef_1914 r (b β) (c β) else 0 := ⟨_, rfl⟩
  obtain ⟨u, h_step_hyp_42056⟩ : ∃ u : OnePoint (ZMod p) → W.M.F, u = fun v => if v ∈ N then
      core_arithmetic_prop_lem_1546 (Finset.univ.erase β) (fun β' => zmodZmodDef_46 S n (a • coreArithmeticDef_1914 r (b β') (c β')) (fun ω => Z ω β') (ν v))
      else core_arithmetic_prop_lem_1546 Finset.univ (fun β' => zmodZmodDef_46 S n (a • coreArithmeticDef_1914 r (b β') (c β')) (fun ω => Z ω β') (ν v)) :=
    ⟨_, rfl⟩
  have hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v := by
    intro v
    rw [h_step_hyp_52982]
    dsimp only
    split_ifs with core_arithmetic_eq_lem_15176
    · rw [hN] at core_arithmetic_eq_lem_15176
      simp only [Finset.mem_insert, Finset.mem_singleton] at core_arithmetic_eq_lem_15176
      rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl
      · rw [h_le_hyp_8874]; simp [Node2.IsSubmoduleIffPred]
      · rw [h_le_hyp_10708]; simp [Node2.IsSubmoduleIffPred]
      · rw [h_step_hyp_14490]; simp [Node2.IsSubmoduleIffPred]
    · exact hlift v
  have hy : ∀ v, IsConvexMeasureEqPred56 n (y v) := by
    intro v
    rw [h_step_hyp_12596]
    dsimp only
    split_ifs
    · exact h_abs_le_hyp_20 β
    · exact CoreArithmeticNs292.core_arithmetic_eq_lem_22696 n r
  have polynomial_rings_eq_lem_5492 : ∀ v, ConvexMeasureNs1216 p (y v) := by
    intro v
    rw [h_step_hyp_12596]
    dsimp only
    split_ifs
    · exact CoreArithmeticNs292.core_arithmetic_le_lem_3626 r a (b β) (c β)
    · exact CoreArithmeticNs292.prime_eq_zero_lem_48 r
  have val_fld_2332 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ matrix_linear_eq_lem_80 p, (∃ i' l', ((3 * a) • zmodDef_240 r a (b β) (c β)) i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal := by
    intro v i l μ _ _
    rw [h_step_hyp_12596]
    dsimp only
    split_ifs
    · exact CoreArithmeticNs292.core_arithmetic_le_lem_2306 r a (hb01 β) (fun j μ h => (hbs β j μ h).2.1) i l μ
    · simp
  have hu : ∀ v, ConvexMeasureNs956 (u v) := by
    intro v
    rw [h_step_hyp_42056]
    dsimp only
    split_ifs
    · exact CoreArithmeticNs292.matrix_linear_eq_of_zmod_lem_170 S IsConvexMeasureExistsPred82 _ h_abs_le_hyp_20 _ _
    · exact CoreArithmeticNs292.matrix_linear_eq_of_zmod_lem_170 S IsConvexMeasureExistsPred82 _ h_abs_le_hyp_20 _ _
  have key := ArtinDedekindLSeries.ConvexMeasureNs188.convex_measure_prop_of_zmod_lem_280 S hW hn h_step_hyp_6848 hσ h_step_hyp_6148 N y (fun _ => (0 : AbsAbsStruct r)) hy
    (fun _ => CoreArithmeticNs292.core_arithmetic_eq_lem_22696 n r) (fun _ => CoreArithmeticNs292.prime_eq_zero_lem_48 r) val_fld_2332 ℓ lift hℓ hlift
    (fun v _ => polynomial_rings_eq_lem_5492 v) u hu (some s)
  have h_eq_hyp_9734 : (fun v => IsAbsZmodPropPred8 S n (y v) (fun ω => Z ω β) (ℓ v) ⊞₂
      IsAbsZmodPropPred8 S n ((fun _ => (0 : AbsAbsStruct r)) v) (fun ω => Z ω β) (lift v) ⊞₂ u v) =
      fun v => core_arithmetic_prop_lem_1546 Finset.univ fun β' => zmodZmodDef_46 S n (a • coreArithmeticDef_1914 r (b β') (c β')) (fun ω => Z ω β') (ν v) := by
    funext v
    rw [h_step_hyp_12596, h_step_hyp_52982, h_step_hyp_42056]
    dsimp only
    rw [CoreArithmeticNs292.matrix_linear_eq_zero_of_zmod_lem_6 S _ h_step_hyp_6848, convex_measure_eq_lem_2852]
    split_ifs with core_arithmetic_eq_lem_15176
    · exact (CoreArithmeticNs292.matrix_linear_eq_of_zmod_lem_172 S IsConvexMeasureExistsPred82 _ h_abs_le_hyp_20 β (ν v)).symm
    · rw [CoreArithmeticNs292.matrix_linear_eq_zero_of_zmod_lem_6 S _ h_step_hyp_6848, convex_measure_eq_lem_2438]
  have coeff_ne_zero_of_val_lem : ∀ x z : ℕ, x < p → z < p → x ≠ z → ((x : ℕ) : ZMod p) ≠ (z : ZMod p) := by
    intro x z hx hz hxz h
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hz] at h
    exact hxz h
  have h3 : N.card = 3 := by
    rw [hN]
    refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro h
      have := coeff_ne_zero_of_val_lem 1 2 (by omega) (by omega) (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
    · intro h
      have := coeff_ne_zero_of_val_lem 1 3 (by omega) (by omega) (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
    · intro h
      have := coeff_ne_zero_of_val_lem 2 3 (by omega) (by omega) (by omega)
      simp only [Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
  have hsum : ∑ v ∈ N, (primeSumPrimeDef p n (y v) ((3 * a) • zmodDef_240 r a (b β) (c β)) +
      primePrimeDef_12 p n (0 : AbsAbsStruct r) ((3 * a) • zmodDef_240 r a (b β) (c β))) =
      3 * primeSumPrimeDef p n (a • coreArithmeticDef_1914 r (b β) (c β)) ((3 * a) • zmodDef_240 r a (b β) (c β)) := by
    have hcg : ∀ v ∈ N, primeSumPrimeDef p n (y v) ((3 * a) • zmodDef_240 r a (b β) (c β)) +
        primePrimeDef_12 p n (0 : AbsAbsStruct r) ((3 * a) • zmodDef_240 r a (b β) (c β)) =
        primeSumPrimeDef p n (a • coreArithmeticDef_1914 r (b β) (c β)) ((3 * a) • zmodDef_240 r a (b β) (c β)) := by
      intro v core_arithmetic_eq_lem_15176
      rw [h_step_hyp_12596]
      dsimp only
      rw [if_pos core_arithmetic_eq_lem_15176, CoreArithmeticNs292.core_arithmetic_eq_zero_of_prime_lem_8, add_zero]
    rw [Finset.sum_congr rfl hcg, Finset.sum_const, h3, nsmul_eq_mul]
    norm_num
  have hL : norm_integral_eq_of_measurable_lem (zmodZmodDef_46 S n ((3 * a) • zmodDef_240 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 =
      ∑ v ∈ N, (primeSumPrimeDef p n (y v) ((3 * a) • zmodDef_240 r a (b β) (c β)) +
        primePrimeDef_12 p n (0 : AbsAbsStruct r) ((3 * a) • zmodDef_240 r a (b β) (c β))) -
        sumPrimeDef_10 p n ((3 * a) • zmodDef_240 r a (b β) (c β)) := by
    rw [hsum, CoreArithmeticNs292.convex_measure_eq_lem_7266 ha (hb β) (hc β) (hb01 β) (hbs β)]
    rw [← ArtinDedekindLSeries.ConvexMeasureNs188.convex_measure_eq_lem_1360 S hσ hσ h_step_hyp_6848 (some s)]
    show _ = tensorLiouvilleDef_126 (zmodZmodDef_46 S n _ (fun ω => Z ω β) s) (zmodZmodDef_46 S n _ (fun ω => Z ω β) s)
    unfold tensorLiouvilleDef_126
    rw [dist_self]
    ring
  calc _ = _ := hL
    _ ≤ _ := key
    _ = _ := by rw [h_eq_hyp_9734]; rfl

end ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs416

