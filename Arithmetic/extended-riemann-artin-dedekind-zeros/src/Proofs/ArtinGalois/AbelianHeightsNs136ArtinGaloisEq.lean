module

public import Proofs.CombinatoricsGraph.ArtinGaloisNs2666Zmod110
public import Proofs.CoreArithmetic.ArtinGaloisNs38Matrix646
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart16
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyAbsLe1040
public import Proofs.ConvexMeasure.AnalyticZeroFreeFieldConvexMeasureEq
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2666.AbelianHeightsNs136

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_3512 {R : Type*} [CommRing R] {r : ℕ} (s : R) (y : Fin (r + 1) → R) :
    ConvexMeasureNs188.sumDef_528 (-s) (ConvexMeasureNs188.sumDef_528 s y) = y := by
  unfold ConvexMeasureNs188.sumDef_528
  rw [Matrix.mulVec_mulVec, ConvexMeasureNs188.matrix_eq_lem_2174, neg_add_cancel, ConvexMeasureNs188.matrix_ne_lem_16, Matrix.one_mulVec]

def artinGaloisDef_360 {R : Type*} [CommRing R] {κ Λ : Type*} {r : ℕ} (s : R) :
    ((κ × Fin (r + 1)) × Λ → R) ≃ ((κ × Fin (r + 1)) × Λ → R) where
  toFun z x := ConvexMeasureNs188.sumDef_528 s (fun l => z ((x.1.1, l), x.2)) x.1.2
  invFun z x := ConvexMeasureNs188.sumDef_528 (-s) (fun l => z ((x.1.1, l), x.2)) x.1.2
  left_inv z := funext fun x => congrFun (artin_galois_eq_lem_3512 s fun l => z ((x.1.1, l), x.2)) x.1.2
  right_inv z := funext fun x => by
    have h := congrFun (artin_galois_eq_lem_3512 (-s) fun l => z ((x.1.1, l), x.2)) x.1.2
    rw [neg_neg] at h
    exact h

theorem artin_galois_eq_of_prime_zmod_lem_2 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (n : ℕ) {q : ℕ}
    (Z : towerBound → convexMeasureDef_696 w.D q) (F₀ : towerBound → w.D → ZMod ((P : ℕ) ^ n)) (Q : towerBound → w.D → Fin (q / (P : ℕ) ^ n))
    (hX : ∀ j, card_abs_prod_le_lem (fun o => (((Z o j).val : ℕ) : ℤ) ≠
      (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q)
    (τ' : L ≃ₐ[ℚ] L) :
    card_abs_prod_le_lem (fun o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (fun τ : L ≃ₐ[ℚ] L =>
             (w.prime_zmod_mem_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) (F₀ o) τ' ≠
             w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 Z o)) ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q := by
  classical
  have hrd : ∀ a, w.matrix_linear_exists_lem_470 P n a = w.prime_zmod_mem_fld P hP n a := fun a => by rw [CombinatoricsGraphNs232.matrix_linear_exists_lem_470, dif_pos hP]; rfl
  have hsub : ∀ o, euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (fun τ : L ≃ₐ[ℚ] L =>
        (w.prime_zmod_mem_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) (F₀ o) τ' ≠
        w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 Z o) →
      ∃ j : w.D, (((Z o j).val : ℕ) : ℤ) ≠ (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ) := by
    intro o ho
    by_contra hc
    push_neg at hc
    apply ho
    have h_step_hyp_23804 : F₀ o = fun j => ((((Z o j).val : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
      funext j
      have h := congrArg (fun z : ℤ => (z : ZMod ((P : ℕ) ^ n))) (hc j)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val] at h
      rw [Int.cast_natCast]
      exact h.symm
    rw [h_step_hyp_23804, hrd]
    simp only [euclidMatrixSumDef, CombinatoricsGraphNs232.artinGaloisDef_1058, AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
      Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm τ' (((Z o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
  calc _ ≤ card_abs_prod_le_lem (fun o => ∃ j : w.D, (((Z o j).val : ℕ) : ℤ) ≠
          (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) :=
        MeasureTheory.measureReal_mono (fun o ho => hsub o ho)
    _ ≤ ∑ j : w.D, card_abs_prod_le_lem (fun o => (((Z o j).val : ℕ) : ℤ) ≠
          (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) := ArtinGaloisNs1030.sum_exists_lem_184 _
    _ ≤ ∑ _j : w.D, (((P : ℕ) ^ n : ℕ) : ℝ) / q := Finset.sum_le_sum fun j _ => hX j
    _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

theorem artin_galois_prop_of_log_prime_lem {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ]
    (hcard : (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q₂ : ℕ} [NeZero q₂]
    (h_eq_hyp_6070 : ContainsSpecialLinear ω S n q₂) {P : Nat.Primes} (hP : P ∈ ω.S) (h_le_hyp_10786 : (n : ℝ) * Real.log P ≤ S)
    (Z : κ × Fin (r + 1) → towerBound → convexMeasureDef_696 w.D q₂)
    (F₀ : κ × Fin (r + 1) → towerBound → w.D → ZMod ((P : ℕ) ^ n))
    (Q : κ × Fin (r + 1) → towerBound → w.D → Fin (q₂ / (P : ℕ) ^ n))
    {m : ℕ} [NeZero m] (U : κ × Fin (r + 1) → towerBound → convexMeasureDef_696 w.D m)
    (h_eq_hyp_1298 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o))
    (hX : ∀ x j, card_abs_prod_le_lem (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂)
    (v : ℤ) (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ ν : κ × Fin (r + 1) × w.D, AnalyticZeroFree.ConvexMeasureNs1910 n (A ν.1 ν.2.1)) (ϱ : ℝ≥0)
    (h_le_hyp_520 : (ϱ : ℝ) ≤ S) (h_lt_hyp_82 : ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ)
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n))
    (hE : w.IsPrimeZmodPropPred2 P n (tau_2 S) E fun ν => w.artinGaloisDef_1058 1 (Z ν)) :
    dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          ConvexMeasureNs188.sumDef_528 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1))
      (primeZmodDef_52 w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ S ^ (-5 : ℝ) := by
  classical
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hPs : P ∈ w.IsMultiplicativeSpectrumPoint := hreg.2.1 hP
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · unfold primeZmodDef_52 AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem AnalyticZeroFree.CombinatoricsGraphNs232.cone_2
    simp only [dif_neg h7]
    rw [ConvexMeasureNs878.convex_measure_eq_zero_lem_176 (fun _ _ => rfl), ConvexMeasureNs878.convex_measure_eq_zero_lem_176 (fun _ _ => rfl), dist_self]
    exact Real.rpow_nonneg hS0.le _
  haveI := (w.core P).dense
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h_step_hyp_17890 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis (w.matrix_linear_eq_of_mvpoly_poly_lem 1), NumberField.RingOfIntegers.rank, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  let eq : (L ≃ₐ[ℚ] L) ≃ w.D := Fintype.equivOfCardEq h_step_hyp_17890
  let mvpoly_poly_fld_6 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) := fun τ' =>
    (w.prime_zmod_mem_fld P hPs n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6) := w.bij_eq_of_prime_lem hPs n
  let h_step_hyp_31594 : convexMeasureDef_696 w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) := Equiv.ofBijective _ hb
  let MatrixLinearNs352 : (κ × Fin (r + 1) → convexMeasureDef_696 w.D ((P : ℕ) ^ n)) ≃ ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    ((Equiv.piCongrRight fun _ => h_step_hyp_31594).trans (Equiv.curry _ _ _).symm).trans (artinGaloisDef_360 (v : ZMod ((P : ℕ) ^ n)))
  let T1 : (κ × Fin (r + 1) → convexMeasureDef_696 w.D ((P : ℕ) ^ n)) ≃ ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    ((Equiv.piCongrRight fun _ => eq.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _).symm).trans
      (artinGaloisDef_360 (v : ZMod ((P : ℕ) ^ n)))
  have hF0 : MatrixLinearNs1134 fun o x => F₀ x o := h_eq_hyp_1298.computable_eq_lem_10.computable_eq_lem_10
  have hG : MatrixLinearNs1134 fun o => MatrixLinearNs352 (fun y => F₀ y o) := hF0.comp (convex_measure_eq_lem_4216 MatrixLinearNs352)
  have val_fld_1424 : MatrixLinearNs1134 fun o => T1 (fun y => F₀ y o) := hF0.comp (convex_measure_eq_lem_4216 T1)
  have val_fld_2826 : MatrixLinearNs1134 fun o (y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) => E y o := by convert hE.1
  have hX2 : MatrixLinearNs1134 fun o => artinGaloisDef_360 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) :=
    val_fld_2826.comp (convex_measure_eq_lem_4216 (artinGaloisDef_360 (v : ZMod ((P : ℕ) ^ n))))
  have hA' : ∀ x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), AnalyticZeroFree.ConvexMeasureNs1910 n (A x.1.1 x.1.2) :=
    fun x => hA (x.1.1, x.1.2, eq x.2)
  have h_le_hyp_3258 : ∀ x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ), A x.1.1 x.1.2 0 μ ≤ ϱ :=
    fun x μ _ => h_lt_hyp_82 (x.1.1, x.1.2, eq x.2) μ
  let e1 : κ × Fin (r + 1) × w.D ≃ (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) :=
    (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) eq.symm)
  have core_arithmetic_eq_of_has_deriv_lem_2 := AnalyticZeroFree.CombinatoricsGraphNs232.core_arithmetic_eq_of_prime_zmod_lem_4 w.combinatoricsGraphDef_32 P n e1 hA' (E := fun x o => T1 (fun y => F₀ y o) x) val_fld_1424
  have hLHS : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1)
      (fun (ν : κ × Fin (r + 1) × w.D) o => ConvexMeasureNs188.sumDef_528 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1) =
      w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
        (fun x o => T1 (fun y => F₀ y o) x) := by
    refine Eq.trans ?_ core_arithmetic_eq_of_has_deriv_lem_2
    congr 1
    funext ν o
    obtain ⟨k, i, j⟩ := ν
    show _ = ConvexMeasureNs188.sumDef_528 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (k, l) o (eq (eq.symm j))) i
    rw [Equiv.apply_symm_apply]
  have h_step_hyp_38058 : primeZmodDef_52 w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E =
      w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
        (fun x o => artinGaloisDef_360 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) x) := rfl
  have h_ncard_lt_hyp : ∀ F : towerBound → (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n),
      w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2) (fun x o => F o x) =
        (w.combinatoricsGraphDef_32.core P).convexMeasureDef_4 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P h7) n (fun x => A x.1.1 x.1.2) F) := by
    intro F
    simp only [AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem, AnalyticZeroFree.convex_measure_eq_lem_4208]
    congr 1
    funext i
    simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos h7]
  have h_step_hyp_50370 := h_ncard_lt_hyp fun o => T1 (fun y => F₀ y o)
  have h_finrank_eq_hyp_16 := h_ncard_lt_hyp fun o => artinGaloisDef_360 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o)
  beta_reduce at h_step_hyp_50370 h_finrank_eq_hyp_16
  rw [hLHS, h_step_hyp_38058, h_step_hyp_50370, h_finrank_eq_hyp_16, (w.combinatoricsGraphDef_32.core P).convex_measure_eq_lem_1636.dist_eq]
  let g : Matrix (L ≃ₐ[ℚ] L) (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ n)) := fun τ' τ'' => mvpoly_poly_fld_6 τ' (w.matrix_linear_eq_of_mvpoly_poly_lem 1 (eq τ''))
  have h_step_hyp_15664 : ∀ y : convexMeasureDef_696 w.D ((P : ℕ) ^ n), Matrix.mulVec g (fun τ'' => y (eq τ'')) = h_step_hyp_31594 y := by
    intro y
    funext τ'
    simp only [Matrix.mulVec, dotProduct, g, h_step_hyp_31594, Equiv.ofBijective_apply, euclidMatrixSumDef]
    exact (Finset.sum_congr rfl fun x _ => mul_comm _ _).trans
      (Equiv.sum_comp eq (fun j => y j * mvpoly_poly_fld_6 τ' (w.matrix_linear_eq_of_mvpoly_poly_lem 1 j)))
  have hgu : IsUnit g := Matrix.mulVec_surjective_iff_isUnit.1 fun t =>
    ⟨fun τ'' => h_step_hyp_31594.symm t (eq τ''), by rw [h_step_hyp_15664 (h_step_hyp_31594.symm t), Equiv.apply_symm_apply]⟩
  have hgl := ArtinDedekindLSeries.ArtinGaloisNs38.matrix_sum_zmod_eq_lem (w.combinatoricsGraphDef_32.sys P h7) (b := fun k : κ × Fin (r + 1) => A k.1 k.2)
    (fun k => hA (k.1, k.2, eq 1)) hgu.unit val_fld_1424
  have h_le_hyp_13138 : ∀ o (x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)),
      ∑ d, g x.2 d * T1 (fun y => F₀ y o) (x.1, d) = MatrixLinearNs352 (fun y => F₀ y o) x := by
    rintro o ⟨⟨k, i⟩, τ'⟩
    show ∑ d, g τ' d * ConvexMeasureNs188.sumDef_528 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (k, l) o (eq d)) i =
      ConvexMeasureNs188.sumDef_528 (v : ZMod ((P : ℕ) ^ n)) (fun l => h_step_hyp_31594 (F₀ (k, l) o) τ') i
    simp only [ConvexMeasureNs188.sumDef_528, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← h_step_hyp_15664 (F₀ (k, l) o)]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have h_deriv_eq_hyp_16 : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P h7) n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
      (fun o => T1 (fun y => F₀ y o)) =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P h7) n (fun x => A x.1.1 x.1.2) (fun o => MatrixLinearNs352 (fun y => F₀ y o)) := by
    rw [← hgl, IsUnit.unit_spec]
    congr 1
    funext o x
    exact h_le_hyp_13138 o x
  rw [h_deriv_eq_hyp_16]
  refine (AnalyticZeroFree.Cone.convex_measure_le_of_zmod_lem_174 (w.combinatoricsGraphDef_32.sys P h7) hA' h_le_hyp_3258 hG hX2).trans ?_
  set u : ℝ := S⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hS0
  have hu1 : u ≤ 1 / 100 := by rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hS)
  have h_mvpoly_poly_hyp_42 : S * u = 1 := mul_inv_cancel₀ hS0.ne'
  have h_eq_hyp_2368 : tau_2 S = u ^ 20 := by simp only [AnalyticZeroFree.tau_2, hu]
  have hd : (Fintype.card w.D : ℝ) ≤ S := CombinatoricsGraphNs232.ConvexMeasureNs2052.card_le_of_matrix_lem_2 w hreg
  have norm_le_lem_540 : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
  have matrix_linear_iff_lem_194 : (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ u ^ 80 := by
    rw [div_le_iff₀ norm_le_lem_540]
    calc (((P : ℕ) ^ n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ n * (S * u) ^ 80 := by
          rw [h_mvpoly_poly_hyp_42, one_pow, mul_one, Nat.cast_pow]
      _ = u ^ 80 * (((P : ℕ) : ℝ) ^ n * S ^ 80) := by ring
      _ ≤ u ^ 80 * q₂ := mul_le_mul_of_nonneg_left (h_eq_hyp_6070 P hP) (by positivity)
  have hc0 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ + tau_2 S ≤ 2 * u ^ 20 := by
    have h1 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ S * u ^ 80 := by
      rw [mul_div_assoc]; exact mul_le_mul hd matrix_linear_iff_lem_194 (by positivity) hS0.le
    have h2 : S * u ^ 80 ≤ u ^ 20 := by
      calc S * u ^ 80 = (S * u) * u ^ 79 := by ring
        _ = u ^ 79 := by rw [h_mvpoly_poly_hyp_42, one_mul]
        _ ≤ u ^ 20 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have artin_galois_le_lem_3434 : ∀ y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L),
      card_abs_prod_le_lem (fun o => h_step_hyp_31594 (F₀ y.1 o) y.2 ≠ E y o) ≤
        (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ + tau_2 S := by
    intro y
    have h1 := artin_galois_eq_of_prime_zmod_lem_2 w hPs n (Z y.1) (F₀ y.1) (Q y.1) (hX y.1) y.2
    have h2 := hE.2 y.1 y.2
    calc card_abs_prod_le_lem (fun o => h_step_hyp_31594 (F₀ y.1 o) y.2 ≠ E y o)
        ≤ card_abs_prod_le_lem (fun o => h_step_hyp_31594 (F₀ y.1 o) y.2 ≠ w.matrix_linear_exists_lem_470 P n (y.2 • w.artinGaloisDef_1058 1 (Z y.1) o)) +
          card_abs_prod_le_lem (fun o => E (y.1, y.2) o ≠ w.matrix_linear_exists_lem_470 P n (y.2 • w.artinGaloisDef_1058 1 (Z y.1) o)) := by
          refine (MeasureTheory.measureReal_mono ?_).trans (MeasureTheory.measureReal_union_le _ _)
          intro o ho
          by_contra hc
          simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
          exact ho (hc.1.trans hc.2.symm)
      _ ≤ _ := add_le_add h1 h2
  have hp : card_abs_prod_le_lem (fun o => MatrixLinearNs352 (fun y => F₀ y o) - artinGaloisDef_360 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) ≤
      2 * u ^ 19 := by
    have hsub : card_abs_prod_le_lem (fun o => MatrixLinearNs352 (fun y => F₀ y o) - artinGaloisDef_360 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) ≤
        card_abs_prod_le_lem (fun o => ∃ y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), h_step_hyp_31594 (F₀ y.1 o) y.2 ≠ E y o) := by
      refine MeasureTheory.measureReal_mono ?_
      intro o ho
      by_contra hc
      simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
      apply ho
      rw [sub_eq_zero]
      exact congrArg (artinGaloisDef_360 (v : ZMod ((P : ℕ) ^ n))) (funext hc)
    refine (hsub.trans (ArtinGaloisNs1030.sum_exists_lem_184 _)).trans ((Finset.sum_le_sum fun y _ => artin_galois_le_lem_3434 y).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc _ ≤ S * (2 * u ^ 20) := mul_le_mul hcard hc0 (by rw [h_eq_hyp_2368]; positivity) hS0.le
      _ = 2 * u ^ 19 * (S * u) := by ring
      _ = 2 * u ^ 19 := by rw [h_mvpoly_poly_hyp_42, mul_one]
  have hD : Loc fun o => MatrixLinearNs352 (fun y => F₀ y o) - artinGaloisDef_360 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) :=
    (Loc.mvpoly_poly_eq_lem_28 hG.1 hX2.1).comp fun z => z.1 - z.2
  have diff_on_diff_exists_lem_8 : Real.log (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) : ℝ) ≤ S * S := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]
    have h0 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    exact mul_le_mul hcard h_le_hyp_10786 h0 hS0.le
  have hp0 : 0 ≤ card_abs_prod_le_lem (fun o => MatrixLinearNs352 (fun y => F₀ y o) - artinGaloisDef_360 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) := by
    unfold card_abs_prod_le_lem; exact measureReal_nonneg
  have h_step_hyp_14590 : 2 * u ^ 19 ≤ u ^ 18 := by
    have e : 2 * u ^ 19 = (2 * u) * u ^ 18 := by ring
    rw [e]; exact mul_le_of_le_one_left (by positivity) (by linarith)
  have h_step_hyp_27254 : Real.binEntropy (card_abs_prod_le_lem fun o => MatrixLinearNs352 (fun y => F₀ y o) - artinGaloisDef_360 (v : ZMod ((P : ℕ) ^ n))
      (fun y => E y o) ≠ 0) ≤ 3 * u ^ 13 := by
    refine (abs_le_lem_1040 hp0
      (hp.trans (h_step_hyp_14590.trans (pow_le_one₀ hu0.le (by linarith))))).trans ?_
    have h1 := Real.rpow_le_rpow hp0 (hp.trans h_step_hyp_14590) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have h2 : (u ^ 18) ^ ((3 : ℝ) / 4) ≤ u ^ 13 := by
      rw [← Real.rpow_natCast u 18, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast u 13]
      exact Real.rpow_le_rpow_of_exponent_ge hu0 (by linarith) (by norm_num)
    linarith
  have h_step_hyp_60686 : H (fun o => MatrixLinearNs352 (fun y => F₀ y o) - artinGaloisDef_360 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o)) ≤
      (u ^ 6 / 4) ^ 2 := by
    have hH := log_card_ne_lem_2 hD 0
    have matrix_linear_eq_lem_8968 := mul_le_mul hp diff_on_diff_exists_lem_8 (Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)) (by positivity)
    have h_le_hyp_10626 : 2 * u ^ 19 * (S * S) = 2 * u ^ 17 := by
      calc 2 * u ^ 19 * (S * S) = 2 * u ^ 17 * ((S * u) * (S * u)) := by ring
        _ = 2 * u ^ 17 := by rw [h_mvpoly_poly_hyp_42]; ring
    have h_le_hyp_4630 : u ^ 17 ≤ u ^ 13 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hfin : 5 * u ^ 13 ≤ (u ^ 6 / 4) ^ 2 := by
      have e1 : (u ^ 6 / 4) ^ 2 = u ^ 12 / 16 := by ring
      have e2 : 5 * u ^ 13 = (5 * u) * u ^ 12 := by ring
      rw [e1, e2]
      have h_step_hyp_59730 : 0 ≤ u ^ 12 := by positivity
      nlinarith
    linarith
  have hsq : √(H (fun o => MatrixLinearNs352 (fun y => F₀ y o) - artinGaloisDef_360 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o))) ≤
      u ^ 6 / 4 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ u ^ 6 / 4)]
    exact Real.sqrt_le_sqrt h_step_hyp_60686
  have matrix_linear_eq_lem_8308 : S ^ (-5 : ℝ) = u ^ 5 := by
    rw [Real.rpow_neg hS0.le, hu, inv_pow]; norm_cast
  rw [matrix_linear_eq_lem_8308]
  calc 4 * (ϱ : ℝ) * √(H fun o => MatrixLinearNs352 (fun y => F₀ y o) - artinGaloisDef_360 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o))
      ≤ 4 * S * (u ^ 6 / 4) := mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by linarith)
    _ = (S * u) * u ^ 5 := by ring
    _ = u ^ 5 := by rw [h_mvpoly_poly_hyp_42, one_mul]

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2666.AbelianHeightsNs136
