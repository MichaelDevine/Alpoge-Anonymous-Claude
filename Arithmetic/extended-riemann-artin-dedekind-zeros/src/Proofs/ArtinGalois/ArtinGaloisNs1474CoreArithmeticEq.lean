module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.CombinatoricsGraph.ArtinGaloisNs38MatrixZmodZmod
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs972MatrixSum2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1474

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2544

open ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1474.CombinatoricsGraphNs972

def core_arithmetic_eq_lem_224 (q₁ m : ℕ) (a : ZMod q₁) (t : ZMod m) : ZMod (q₁ * m) := ((a.val + q₁ * t.val : ℕ) : ZMod (q₁ * m))

theorem convex_measure_eq_of_zmod_lem_168 (q₁ m : ℕ) [NeZero q₁] [NeZero m] (a : ZMod q₁) (t : ZMod m) :
    (core_arithmetic_eq_lem_224 q₁ m a t).val = a.val + q₁ * t.val := by
  unfold core_arithmetic_eq_lem_224
  rw [ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  have ha := ZMod.val_lt a
  have ht := ZMod.val_lt t
  calc a.val + q₁ * t.val < q₁ + q₁ * t.val := by omega
    _ = q₁ * (t.val + 1) := by ring
    _ ≤ q₁ * m := Nat.mul_le_mul_left _ ht

def zmodDef_314 (q₁ m : ℕ) [NeZero q₁] [NeZero m] : ZMod q₁ × ZMod m ≃ ZMod (q₁ * m) where
  toFun p := core_arithmetic_eq_lem_224 q₁ m p.1 p.2
  invFun z := ((z.val : ZMod q₁), ((z.val / q₁ : ℕ) : ZMod m))
  left_inv p := by
    obtain ⟨a, t⟩ := p
    have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
    simp only [convex_measure_eq_of_zmod_lem_168]
    refine Prod.ext ?_ ?_
    · simp
    · simp only
      rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt a), zero_add, ZMod.natCast_zmod_val]
  right_inv z := by
    apply ZMod.val_injective
    have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
    simp only [convex_measure_eq_of_zmod_lem_168, ZMod.val_natCast]
    have hz := ZMod.val_lt z
    have hd : z.val / q₁ < m := (Nat.div_lt_iff_lt_mul hq).2 (lt_of_lt_of_eq hz (Nat.mul_comm q₁ m))
    rw [Nat.mod_eq_of_lt hd, Nat.mod_add_div]

def zmodDef_238 (J : Type) (q₁ m : ℕ) [NeZero q₁] [NeZero m] :
    (J → ZMod q₁) × (J → ZMod m) ≃ (J → ZMod (q₁ * m)) where
  toFun p := fun j => core_arithmetic_eq_lem_224 q₁ m (p.1 j) (p.2 j)
  invFun z := (fun j => ((zmodDef_314 q₁ m).symm (z j)).1, fun j => ((zmodDef_314 q₁ m).symm (z j)).2)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · exact congrArg Prod.fst ((zmodDef_314 q₁ m).symm_apply_apply (p.1 j, p.2 j))
    · exact congrArg Prod.snd ((zmodDef_314 q₁ m).symm_apply_apply (p.1 j, p.2 j))
  right_inv z := funext fun j => (zmodDef_314 q₁ m).apply_symm_apply (z j)

theorem artin_galois_eq_of_zmod_lem_18 {J : Type} (q₁ m : ℕ) [NeZero q₁] [NeZero m] (a : J → ZMod q₁) (t : J → ZMod m) :
    ArtinDedekindLSeries.ArtinGaloisNs38.IsZmodZmodLePred12 q₁ m (fun j => core_arithmetic_eq_lem_224 q₁ m (a j) (t j)) = t := by
  funext j
  have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  simp only [ArtinDedekindLSeries.ArtinGaloisNs38.IsZmodZmodLePred12, convex_measure_eq_of_zmod_lem_168]
  rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt (a j)), zero_add, ZMod.natCast_zmod_val]

def zmodMatrixDef_2 {J : Type} [Fintype J] [DecidableEq J] (q : ℕ) (g g' : Matrix J J ℤ) (h : g * g' = 1)
    (h' : g' * g = 1) : (J → ZMod q) ≃ (J → ZMod q) where
  toFun v := (g'.map (Int.cast : ℤ → ZMod q)).mulVec v
  invFun v := (g.map (Int.cast : ℤ → ZMod q)).mulVec v
  left_inv v := by
    have e := congrArg (Int.castRingHom (ZMod q)).mapMatrix h
    rw [map_mul, map_one] at e
    change (g.map (Int.cast : ℤ → ZMod q) * g'.map (Int.cast : ℤ → ZMod q)) = 1 at e
    dsimp only
    rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
  right_inv v := by
    have e := congrArg (Int.castRingHom (ZMod q)).mapMatrix h'
    rw [map_mul, map_one] at e
    change (g'.map (Int.cast : ℤ → ZMod q) * g.map (Int.cast : ℤ → ZMod q)) = 1 at e
    dsimp only
    rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]

theorem tensor_liouville_prop_of_mvpoly_poly_lem_8 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L)
    {ν : Type} [Fintype ν] [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m]
    (X : Fin (r + 1) × ν → towerBound → convexMeasureDef_696 D q₁) (T : towerBound → Fin (r + 1) × ν → convexMeasureDef_696 D m)
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o x => X x o) T)) :
    ∃ (Z : ν × Fin (r + 1) → towerBound → convexMeasureDef_696 D (q₁ * m))
      (c : (Fin (r + 1) × ν → convexMeasureDef_696 D m) → Fin (r + 1) × ν → 𝓞 L),
      MatrixLinearNs1134 (fun o (y : ν × Fin (r + 1)) => Z y o) ∧
      card_abs_prod_le_lem (fun o => ∃ x : Fin (r + 1) × ν,
        ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * core_arithmetic_iff_lem_206 b (Z (x.2, l) o) ≠
          core_arithmetic_iff_lem_206 b (X x o) + (q₁ : 𝓞 L) * core_arithmetic_iff_lem_206 b (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x)
        ≤ 4 * ((Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card D) * matrixAbsSumDef b ϖ ^ r / m := by
  classical
  let g := matrixDef_152 b ϖ r ν
  let g' := matrixDef_152 b (-ϖ) r ν
  have hgg : g * g' = 1 := combinatorics_graph_eq_lem_2320 b ϖ r ν
  have hgg' : g' * g = 1 := by
    have := combinatorics_graph_eq_lem_2320 b (-ϖ) r ν
    rwa [neg_neg] at this
  let Y : towerBound → (Fin (r + 1) × ν) × D → ZMod (q₁ * m) := fun o j => core_arithmetic_eq_lem_224 q₁ m (X j.1 o j.2) (T o j.1 j.2)
  have hY : MatrixLinearNs1134 Y := by
    have := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU
      ((Equiv.prodCongr (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm).trans (zmodDef_238 _ q₁ m))
    exact this
  let IsMvpolyPolyEqPred104 : towerBound → (Fin (r + 1) × ν) × D → ZMod (q₁ * m) := fun o => (g'.map (Int.cast : ℤ → ZMod (q₁ * m))).mulVec (Y o)
  have h_sum_hyp_2 : MatrixLinearNs1134 IsMvpolyPolyEqPred104 := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hY (zmodMatrixDef_2 (q₁ * m) g g' hgg hgg')
  let Z : ν × Fin (r + 1) → towerBound → convexMeasureDef_696 D (q₁ * m) := fun y o e => IsMvpolyPolyEqPred104 o ((y.2, y.1), e)
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun o (y : ν × Fin (r + 1)) => Z y o) := by
    have := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_sum_hyp_2
      ((Equiv.arrowCongr (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl D)) (Equiv.refl _)).trans
        (Equiv.curry _ _ _))
    exact this
  have hunit : IsUnit (g'.map (Int.cast : ℤ → ZMod (q₁ * m))) := by
    have e := congrArg (Int.castRingHom (ZMod (q₁ * m))).mapMatrix hgg
    have e' := congrArg (Int.castRingHom (ZMod (q₁ * m))).mapMatrix hgg'
    rw [map_mul, map_one] at e e'
    exact ⟨⟨_, _, e', e⟩, rfl⟩
  have hH : ∀ j, ∑ k, ((|g' j k| : ℤ) : ℝ) ≤ matrixAbsSumDef b ϖ ^ r := fun j => by
    have := abs_sum_le_lem_212 b (-ϖ) r ν j
    rwa [combinatorics_graph_eq_lem_5740] at this
  obtain ⟨matrix_linear_le_lem_368, hct⟩ := ArtinDedekindLSeries.ArtinGaloisNs38.card_zmod_ne_of_matrix_abs_lem q₁ m g' hunit (matrixAbsSumDef b ϖ ^ r) hH hY
  let c : (Fin (r + 1) × ν → convexMeasureDef_696 D m) → Fin (r + 1) × ν → 𝓞 L := fun t x =>
    ∑ d, (g.mulVec (matrix_linear_le_lem_368 fun j => t j.1 j.2)) (x, d) • b d
  refine ⟨Z, c, IsConvexMeasureExistsPred82, ?_⟩
  have hcard : (Fintype.card ((Fin (r + 1) × ν) × D) : ℝ) =
      (Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card D := by
    rw [Fintype.card_prod (Fin (r + 1) × ν) D]
    push_cast
    ring
  refine le_trans (measureReal_mono ?_) (hcard ▸ hct)
  intro o ho
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro h_step_hyp_58940
  obtain ⟨x, hx⟩ := ho
  apply hx
  have h_step_hyp_34514 : ArtinDedekindLSeries.ArtinGaloisNs38.IsZmodZmodLePred12 q₁ m (Y o) = fun j => T o j.1 j.2 := artin_galois_eq_of_zmod_lem_18 q₁ m _ _
  rw [h_step_hyp_34514] at h_step_hyp_58940
  have hlift := ArtinDedekindLSeries.ArtinGaloisNs38.zmod_eq_of_matrix_lem_26 (q₁ * m) g' (Y o)
  have abelianHeightsDef_556 : g.mulVec (ArtinDedekindLSeries.ArtinGaloisNs38.matrixZmodZmodDef_14 (IsMvpolyPolyEqPred104 o)) =
      ArtinDedekindLSeries.ArtinGaloisNs38.matrixZmodZmodDef_14 (Y o) - ((q₁ * m : ℕ) : ℤ) • g.mulVec (matrix_linear_le_lem_368 fun j => T o j.1 j.2) := by
    change g.mulVec (ArtinDedekindLSeries.ArtinGaloisNs38.matrixZmodZmodDef_14 ((g'.map (Int.cast : ℤ → ZMod (q₁ * m))).mulVec (Y o))) = _
    rw [hlift, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hgg, Matrix.one_mulVec, h_step_hyp_58940]
  have hsum := sum_prop_lem_104 b ϖ r ν (ArtinDedekindLSeries.ArtinGaloisNs38.matrixZmodZmodDef_14 (IsMvpolyPolyEqPred104 o)) x
  have hL : ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) *
      core_arithmetic_iff_lem_206 b (Z (x.2, l) o) = ∑ d, (g.mulVec (ArtinDedekindLSeries.ArtinGaloisNs38.matrixZmodZmodDef_14 (IsMvpolyPolyEqPred104 o))) (x, d) • b d := hsum.symm
  rw [hL, abelianHeightsDef_556]
  simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, ArtinDedekindLSeries.ArtinGaloisNs38.matrixZmodZmodDef_14, Y, convex_measure_eq_of_zmod_lem_168]
  congr 1
  · simp only [AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, Nat.cast_add, Nat.cast_mul, add_smul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_smul, zsmul_eq_mul, Int.cast_natCast]
  · simp only [c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_eq_mul, mul_smul, zsmul_eq_mul, Int.cast_natCast]

theorem artin_galois_le_lem_3684 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) :
    1 ≤ matrixAbsSumDef b ϖ := by
  unfold matrixAbsSumDef
  have : (0 : ℝ) ≤ ∑ d, ∑ e, ((|matrixSumDef_2 b ϖ d e| : ℤ) : ℝ) :=
    Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => by exact_mod_cast abs_nonneg _
  linarith

end ArtinGaloisNs2544

theorem zmod_eq_of_lin_indep_lem_2 (w₀ : CombinatoricsGraphNs232 L) (ϖ : 𝓞 L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : CombinatoricsGraphNs232 L, w.toConvexMeasureReductionNs = w₀.toConvexMeasureReductionNs →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m]
      (X : Fin (r + 1) × ν → towerBound → convexMeasureDef_696 w.D q₁) (T : towerBound → Fin (r + 1) × ν → convexMeasureDef_696 w.D m),
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o x => X x o) T) →
      ∃ (Z : ν × Fin (r + 1) → towerBound → convexMeasureDef_696 w.D (q₁ * m))
        (c : (Fin (r + 1) × ν → convexMeasureDef_696 w.D m) → Fin (r + 1) × ν → 𝓞 L),
        MatrixLinearNs1134 (fun o (y : ν × Fin (r + 1)) => Z y o) ∧
        card_abs_prod_le_lem (fun o => ∃ x : Fin (r + 1) × ν,
          ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * w.artinGaloisDef_1058 1 (Z (x.2, l)) o ≠
            w.artinGaloisDef_1058 1 (X x) o + (q₁ : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x)
          ≤ 4 * ((Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card w.D) * C ^ r / m := by
  refine ⟨CombinatoricsGraphNs972.matrixAbsSumDef (w₀.matrix_linear_eq_of_mvpoly_poly_lem 1) ϖ, ArtinGaloisNs2544.artin_galois_le_lem_3684 _ _, ?_⟩
  intro w hw ν _ _ r q₁ m _ _ X T hU
  have hC : CombinatoricsGraphNs972.matrixAbsSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) ϖ = CombinatoricsGraphNs972.matrixAbsSumDef (w₀.matrix_linear_eq_of_mvpoly_poly_lem 1) ϖ :=
    congrArg (fun h : AnalyticZeroFree.Field.ConvexMeasureReductionNs L => CombinatoricsGraphNs972.matrixAbsSumDef (h.matrix_linear_eq_of_mvpoly_poly_lem 1) ϖ) hw
  rw [← hC]
  exact ArtinGaloisNs2544.tensor_liouville_prop_of_mvpoly_poly_lem_8 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) ϖ X T hU

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1474
