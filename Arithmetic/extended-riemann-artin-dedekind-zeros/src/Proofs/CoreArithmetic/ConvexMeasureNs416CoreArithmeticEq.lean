module

public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs982CardZmodEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ModelMvpolyPolyEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs416

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

omit [W.IsDense] in
theorem core_arithmetic_eq_lem_4502 {Γ : Type} (Z : towerBound → Γ) : ConvexMeasureConeNs2 Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]

omit [Fact p.Prime] [W.IsDense] in
theorem core_arithmetic_prop_lem_1912 {n : ℕ} {f : ℕ → ℝ → ℝ≥0} (hf : AnalyticZeroFree.ConvexMeasureNs1910 n f) (t : ℝ≥0) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (t • f) := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hf
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hmono m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

omit [Fact p.Prime] [W.IsDense] in
theorem core_arithmetic_prop_lem_816 {n r : ℕ} {ω c : ℕ → ℝ → ℝ≥0} (hω : AnalyticZeroFree.ConvexMeasureNs1910 n ω) (hc : AnalyticZeroFree.ConvexMeasureNs1910 n c) :
    IsConvexMeasureEqPred56 n (primeZmodDef_50 r ω c) := by
  intro i
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hω
  obtain ⟨hm', ⟨B', hB'⟩, h_finrank_submodule_eq_hyp_2, hz'⟩ := hc
  refine ⟨fun m => ((hm m).const_smul _).add (hm' m), ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * B + B', fun m μ => ?_⟩,
    fun m μ => ?_, fun m h_lt_hyp_580 => ?_⟩
  · simp only [primeZmodDef_50, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB m μ) (by positivity)) (hB' m μ)
  · simp only [primeZmodDef_50, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (hmono m μ) (by positivity)) (h_finrank_submodule_eq_hyp_2 m μ)
  · funext μ
    simp [primeZmodDef_50, hz m h_lt_hyp_580, hz' m h_lt_hyp_580]

open Classical in
theorem core_arithmetic_prop_of_zmod_lem_22 (S : WittSubspaceNs1120 D) (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : towerBound → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, AnalyticZeroFree.ConvexMeasureNs1910 n (b β)) (hc : ∀ β, AnalyticZeroFree.ConvexMeasureNs1910 n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ matrix_linear_eq_lem_80 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K MatrixLinearNs1982 : 𝔅 → AbsAbsStruct r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (h_step_hyp_8816 : ∀ β i j μ, MatrixLinearNs1982 β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho r i).toNNReal * b β j μ)
    (ν : OnePoint (ZMod p) → ℤ) (h_le_hyp_8874 : ν (OnePoint.some 1) = 1) (h_le_hyp_10708 : ν (OnePoint.some 2) = 2)
    (h_step_hyp_14490 : ν (OnePoint.some 3) = 3) (s : ℤ) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
            (fun v => core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n (a • K β) (fun ω => Z ω β) (ν v)) (OnePoint.some (s : ZMod p))) ^ 2 ≤ ∑ β, norm_integral_eq_of_measurable_lem (zmodZmodDef_46 S n ((3 * a) • MatrixLinearNs1982 β) (fun ω => Z ω β) s) ^ 2 := by
  set N : Finset (OnePoint (ZMod p)) := {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} with hN
  have hcan : ∀ v : OnePoint (ZMod p), ∃ k : Node2, k.IsSubmoduleIffPred p = v := by
    intro v
    cases v with
    | infty => exact ⟨none, rfl⟩
    | coe x => exact ⟨some (x.val : ℤ), by simp [Node2.IsSubmoduleIffPred]⟩
  choose h_step_hyp_47374 h_step_hyp_7750 using hcan
  let ℓ : OnePoint (ZMod p) → Node2 := fun v => if v ∈ N then some (ν v) else h_step_hyp_47374 v
  have hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v ∈ N
    · simp only [ℓ, if_pos core_arithmetic_eq_lem_15176]
      rw [hN] at core_arithmetic_eq_lem_15176
      simp only [Finset.mem_insert, Finset.mem_singleton] at core_arithmetic_eq_lem_15176
      rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl
      · simp [Node2.IsSubmoduleIffPred, h_le_hyp_8874]
      · simp [Node2.IsSubmoduleIffPred, h_le_hyp_10708]
      · simp [Node2.IsSubmoduleIffPred, h_step_hyp_14490]
    · simp only [ℓ, if_neg core_arithmetic_eq_lem_15176]
      exact h_step_hyp_7750 v
  have h_step_hyp_6848 : ∀ β, MatrixLinearNs1134 (fun ω => Z ω β) := ((convex_measure_iff_lem_316 (E := fun β ω => Z ω β)).mp IsConvexMeasureExistsPred82).1
  have h_step_hyp_37624 : ∀ β, a • K β = primeZmodDef_50 r (a • b β) (a • c β) := by
    intro β
    funext i j μ
    simp only [Pi.smul_apply, primeZmodDef_50, Pi.add_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, hK]
    ring
  have h_step_hyp_13734 : ∀ β, IsConvexMeasureEqPred56 n (a • K β) := fun β => by
    rw [h_step_hyp_37624 β]
    exact core_arithmetic_prop_lem_816 (core_arithmetic_prop_lem_1912 (hb β) a) (core_arithmetic_prop_lem_1912 (hc β) a)
  let convexMeasureDef_462 : List 𝔅 → OnePoint (ZMod p) → W.M.F := fun l v =>
    (l.map fun β => zmodZmodDef_46 S n (a • K β) (fun ω => Z ω β) (ν v)).foldr (· ⊞₂ ·) 0
  have hfix : ∀ (l : List 𝔅) {Y : Type} (Z' : towerBound → Y), (∀ β ∈ l, IsConvexMeasureEqPred184 (fun ω => Z ω β) Z') →
      ∀ v, ConvexMeasureConeNs2 Z' (convexMeasureDef_462 l v) := by
    intro l
    induction l with
    | nil => intro Y Z' _ v; exact core_arithmetic_eq_lem_4502 Z'
    | cons β l ih =>
      intro Y Z' hf v
      show ConvexMeasureConeNs2 Z' (zmodZmodDef_46 S n (a • K β) (fun ω => Z ω β) (ν v) ⊞₂ convexMeasureDef_462 l v)
      exact ConvexMeasureNs1908.convex_measure_eq_lem_178 ((abs_eq_lem_228 S (h_step_hyp_13734 β) (h_step_hyp_6848 β) (some (ν v))).mono (hf β (by simp)))
        (ih Z' (fun β' hβ' => hf β' (by simp [hβ'])) v)
  have key : ∀ l : List 𝔅, l.Nodup → norm_integral_eq_of_measurable_lem (zmodDef_6 p N (convexMeasureDef_462 l) (OnePoint.some (s : ZMod p))) ^ 2 ≤
      (l.map fun β => norm_integral_eq_of_measurable_lem (zmodZmodDef_46 S n ((3 * a) • MatrixLinearNs1982 β) (fun ω => Z ω β) s) ^ 2).sum := by
    intro l hl
    induction l with
    | nil =>
      show norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun _ => (0 : W.M.F)) (OnePoint.some (s : ZMod p))) ^ 2 ≤ 0
      rw [ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662]
      simp
    | cons β l ih =>
      rw [List.nodup_cons] at hl
      have h_integrable_hyp_10 : ∀ t : {x // x ∈ l}, t.1 ≠ β := fun t ht => hl.1 (ht ▸ t.2)
      have hind := MatrixLinearNs1134.convex_measure_eq_lem_4506 (E := fun β ω => Z ω β) IsConvexMeasureExistsPred82 h_integrable_hyp_10
      have hy : ∀ v ∈ N, ConvexMeasureConeNs2 (fun ω (t : {x // x ∈ l}) => Z ω t.1) (convexMeasureDef_462 l v) :=
        fun v _ => hfix l _ (fun β' hβ' ω ω' h => congrFun h ⟨β', hβ'⟩) v
      have h_integral_hyp_50 : zmodDef_6 p N (convexMeasureDef_462 (β :: l)) (OnePoint.some (s : ZMod p)) =
          zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S n (primeZmodDef_50 r (a • b β) (a • c β)) (fun ω => Z ω β) (ℓ v) ⊞₂ convexMeasureDef_462 l v)
            (OnePoint.some (s : ZMod p)) := by
        apply ConvexMeasureFrameNs.convex_measure_eq_lem_7684
        intro v core_arithmetic_eq_lem_15176
        simp only [ℓ, if_pos core_arithmetic_eq_lem_15176]
        show zmodZmodDef_46 S n (a • K β) (fun ω => Z ω β) (ν v) ⊞₂ convexMeasureDef_462 l v =
          zmodZmodDef_46 S n (primeZmodDef_50 r (a • b β) (a • c β)) (fun ω => Z ω β) (ν v) ⊞₂ convexMeasureDef_462 l v
        rw [h_step_hyp_37624 β]
      have h3 := convex_measure_eq_of_zmod_lem_270 S hW hn (h_step_hyp_6848 β) hind N (fun _ => a • b β) (fun _ => a • c β)
        (fun _ => core_arithmetic_prop_lem_1912 (hb β) a) (fun _ => core_arithmetic_prop_lem_1912 (hc β) a) ℓ hℓ hy
        (OnePoint.some (s : ZMod p))
      have h4 := ConvexMeasureNs982.sum_mem_of_zmod_lem_34 S hp (h_step_hyp_6848 β) ha (hb β) (hc β) (hb01 β) (hbs β) (MatrixLinearNs1982 β)
        (h_step_hyp_8816 β) s
      rw [← hN] at h4
      rw [h_integral_hyp_50]
      simp only [List.map_cons, List.sum_cons]
      linarith [ih hl.2]
  have h_eq_hyp_1326 := key Finset.univ.toList (Finset.nodup_toList _)
  rw [Finset.sum_map_toList] at h_eq_hyp_1326
  exact h_eq_hyp_1326

end ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs416
