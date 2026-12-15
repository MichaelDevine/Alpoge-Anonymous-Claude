module
public import Proofs.ConvexMeasure.ConvexMeasureNs316ArtinGaloisPred116
public import Proofs.ConvexMeasure.ConvexMeasureNs1576ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs292ConvexMeasureZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs620ConvexMeasure402
public import Proofs.ConvexMeasure.ConeConvexMeasureMemPart2

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs316.ConvexMeasureNs2048

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.MatrixLinearNs760 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Filter.ConvexMeasureNs198

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}

theorem convex_measure_eq_lem_4698 {a b : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (hb : IsConvexMeasureEqPred56 n b) : IsConvexMeasureEqPred56 n (a + b) := by
  intro i
  obtain ⟨matrix_eq_lem_2602, ⟨A, hA⟩, artin_galois_eq_lem_276, norm_abs_le_lem_50⟩ := ha i
  obtain ⟨coreArithmeticDef_2492, ⟨B, hB⟩, cont_sum_eq_lem_2, surjDef_24⟩ := hb i
  refine ⟨fun m => (matrix_eq_lem_2602 m).add (coreArithmeticDef_2492 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (artin_galois_eq_lem_276 m μ) (cont_sum_eq_lem_2 m μ), fun m hm => ?_⟩
  funext μ
  simp [Pi.add_apply, norm_abs_le_lem_50 m hm, surjDef_24 m hm]

theorem convex_measure_prop_of_zmod_lem_286 {κ : ℕ} {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (k : Fin κ) {y : W.M.F}
    (h : ConvexMeasureConeNs2 (fun ω => Z ω k) y) : ConvexMeasureConeNs2 Z y :=
  h.mono fun _ _ hω => congrFun hω k

theorem convex_measure_eq_of_zmod_lem_546 {κ : ℕ} {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (s : Finset (Fin κ)) (w : Node2) :
    ConvexMeasureNs956 (core_arithmetic_prop_lem_1546 s fun k => IsAbsZmodPropPred8 S n a (fun ω => Z ω k) w) := by
  refine ConvexMeasureConeNs2.convex_measure_eq_lem_7594 ?_ IsConvexMeasureExistsPred82.1
  have key : ∀ l : List (Fin κ),
      ConvexMeasureConeNs2 Z ((l.map fun k => IsAbsZmodPropPred8 S n a (fun ω => Z ω k) w).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun g _ => convex_measure_eq_zero_lem_972 g
    | cons k l ih =>
      exact AnalyticZeroFree.Cone.convex_measure_mem_lem_420 (convex_measure_prop_of_zmod_lem_286 k (abs_eq_lem_228 S ha (ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs292.convex_measure_prop_of_zmod_lem_218 IsConvexMeasureExistsPred82 k) w)) ih
  exact key s.toList

theorem convex_measure_eq_of_zmod_lem_356 {κ : ℕ} {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {a : AbsAbsStruct r}
    (ha : IsConvexMeasureEqPred56 n a) (k : Fin κ) (w : Node2) :
    zmodDef_124 S n a Z w = IsAbsZmodPropPred8 S n a (fun ω => Z ω k) w ⊞₂
      core_arithmetic_prop_lem_1546 (Finset.univ.erase k) fun k' => IsAbsZmodPropPred8 S n a (fun ω => Z ω k') w := by
  classical
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -⟩ := ConvexMeasureNs1576.convex_measure_eq_zero_of_zmod_lem_8 S IsConvexMeasureExistsPred82 w
  unfold zmodDef_124
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k)]
  exact AnalyticZeroFree.Cone.ConvexMeasureNs620.convex_measure_eq_lem_1934 h_step_hyp_57356 (Finset.notMem_erase k _) fun i _ => hmem a ha i

end ArtinDedekindLSeries.Filter.ConvexMeasureNs316.ConvexMeasureNs2048

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs316

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.MatrixLinearNs760 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Filter.ConvexMeasureNs198

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}

theorem convex_measure_prop_of_zmod_lem_304 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) (hn : 1 ≤ n)
    {κ : ℕ} {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    {f g : (ZMod p)[X]} {e : Fin 3 → ℕ} {t : Node2} (h_step_hyp_7972 : IsArtinGaloisPropPred116 p f g e t)
    {σ : AbsAbsStruct r} (hσ : IsConvexMeasureEqPred56 n σ) (h_step_hyp_6148 : IsConvexMeasureLePred148 p σ)
    (y y₀ : Fin 3 → AbsAbsStruct r) (hy : ∀ v, IsConvexMeasureEqPred56 n (y v)) (polynomial_rings_eq_lem_5492 : ∀ v, ConvexMeasureNs1216 p (y v))
    (hy₀ : ∀ v, IsConvexMeasureEqPred56 n (y₀ v)) (h_step_hyp_33060 : ∀ v, ConvexMeasureNs1216 p (y₀ v))
    (val_fld_2332 : ∀ v, IsPrimeLePred16 p (fun μ => ((e v : ℝ) * μ).toNNReal) (y v)) (hy0 : ∀ v, e v = 0 → y v = 0) :
    (κ : ℝ) * (∑ v, (primeSumPrimeDef p n (y v) σ + primePrimeDef_12 p n (y₀ v) σ) - (natDegDef_16 f g : ℝ) * sumPrimeDef_10 p n σ) ≤
      tensorLiouvilleDef_126 (zmodDef_6 p (zmodDef_308 p) (fun x => zmodDef_124 S n (y (zmodDef_330 p x) + y₀ (zmodDef_330 p x)) Z (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x))) (Node2.IsSubmoduleIffPred p (some 0)))
        (zmodDef_124 S n σ Z t) := by
  classical
  obtain ⟨hfg, hδ, hfix, ht⟩ := h_step_hyp_7972
  obtain ⟨z, hz⟩ : ∃ z, z = zmodDef_6 p (zmodDef_308 p)
      (fun x => zmodDef_124 S n (y (zmodDef_330 p x) + y₀ (zmodDef_330 p x)) Z (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x))) (Node2.IsSubmoduleIffPred p (some 0)) := ⟨_, rfl⟩
  rw [← hz]
  have h_step_hyp_19990 : ∀ v, IsConvexMeasureEqPred56 n (y v + y₀ v) := fun v => ConvexMeasureNs2048.convex_measure_eq_lem_4698 (hy v) (hy₀ v)
  have h_step_hyp_9594 : ∀ k : Fin κ, ∑ v, (primeSumPrimeDef p n (y v) σ + primePrimeDef_12 p n (y₀ v) σ) - (natDegDef_16 f g : ℝ) * sumPrimeDef_10 p n σ ≤
      tensorLiouvilleDef_126 z (IsAbsZmodPropPred8 S n σ (fun ω => Z ω k) t) := by
    intro k
    have h_lt_hyp_1880 : MatrixLinearNs1134 fun ω => Z ω k := ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs292.convex_measure_prop_of_zmod_lem_218 IsConvexMeasureExistsPred82 k
    have key := convex_measure_prop_of_coprime_zmod_lem S hW hn h_lt_hyp_1880 hσ h_step_hyp_6148 f g hfg hδ (zmodDef_308 p) (fun x => e (zmodDef_330 p x))
      (fun x hx hex => by
        have h := hfix (zmodDef_330 p x) hex
        rwa [ConvexMeasureNs1576.convex_measure_eq_of_zmod_lem_8 hx] at h)
      (fun x => y (zmodDef_330 p x)) (fun x => y₀ (zmodDef_330 p x)) (fun _ => hy _) (fun _ hx => hy0 _ hx)
      (fun _ => hy₀ _) (fun _ => h_step_hyp_33060 _) (fun x i l μ hμ _ => val_fld_2332 (zmodDef_330 p x) i l μ hμ)
      (ConvexMeasureNs1576.zmodZmodDef_216 p) (ConvexMeasureNs1576.zmodZmodDef_216 p) ConvexMeasureNs1576.measurable_abs_zmod_eq_lem ConvexMeasureNs1576.measurable_abs_zmod_eq_lem
      (fun _ _ => polynomial_rings_eq_lem_5492 _)
      (fun x => core_arithmetic_prop_lem_1546 (Finset.univ.erase k) fun k' =>
        IsAbsZmodPropPred8 S n (y (zmodDef_330 p x) + y₀ (zmodDef_330 p x)) (fun ω => Z ω k') (ConvexMeasureNs1576.zmodZmodDef_216 p x))
      (fun _ => ConvexMeasureNs2048.convex_measure_eq_of_zmod_lem_546 S IsConvexMeasureExistsPred82 (h_step_hyp_19990 _) _ _) (some 0) t ht
    rw [ConvexMeasureNs1576.sum_mem_lem_2020 (fun v => primeSumPrimeDef p n (y v) σ + primePrimeDef_12 p n (y₀ v) σ)] at key
    refine key.trans (le_of_eq ?_)
    congr 1
    rw [hz]
    apply convex_measure_eq_lem_7684
    intro x hx
    have hnx : ConvexMeasureNs1576.zmodZmodDef_216 p x = polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x) := by
      unfold ConvexMeasureNs1576.zmodZmodDef_216
      rw [if_pos hx]
    rw [hnx, ConvexMeasureNs2048.convex_measure_eq_of_zmod_lem_356 S IsConvexMeasureExistsPred82 (h_step_hyp_19990 _) k, convex_measure_eq_lem_5826 S (hy _) (hy₀ _) h_lt_hyp_1880]
  calc (κ : ℝ) * (∑ v, (primeSumPrimeDef p n (y v) σ + primePrimeDef_12 p n (y₀ v) σ) - (natDegDef_16 f g : ℝ) * sumPrimeDef_10 p n σ)
      = ∑ _k : Fin κ, (∑ v, (primeSumPrimeDef p n (y v) σ + primePrimeDef_12 p n (y₀ v) σ) - (natDegDef_16 f g : ℝ) * sumPrimeDef_10 p n σ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ k : Fin κ, tensorLiouvilleDef_126 z (IsAbsZmodPropPred8 S n σ (fun ω => Z ω k) t) := Finset.sum_le_sum fun k _ => h_step_hyp_9594 k
    _ ≤ tensorLiouvilleDef_126 z (zmodDef_124 S n σ Z t) := abs_sum_le_lem_160 z Finset.univ fun k => IsAbsZmodPropPred8 S n σ (fun ω => Z ω k) t

end ArtinDedekindLSeries.Filter.ConvexMeasureNs316
