module
public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.ArtinGalois.QuantitativeLogSumLePart2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1474

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem artin_galois_eq_lem_3550 {R : Type} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    ConvexMeasureNs188.sumDef_528 s (ConvexMeasureNs188.sumDef_528 (-s) Z) = Z := by
  unfold ConvexMeasureNs188.sumDef_528
  rw [Matrix.mulVec_mulVec, ConvexMeasureNs188.matrix_eq_lem_2174, add_neg_cancel, ConvexMeasureNs188.matrix_ne_lem_16, Matrix.one_mulVec]

private theorem artin_galois_eq_lem_3512 {R : Type} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    ConvexMeasureNs188.sumDef_528 (-s) (ConvexMeasureNs188.sumDef_528 s Z) = Z := by
  unfold ConvexMeasureNs188.sumDef_528
  rw [Matrix.mulVec_mulVec, ConvexMeasureNs188.matrix_eq_lem_2174, neg_add_cancel, ConvexMeasureNs188.matrix_ne_lem_16, Matrix.one_mulVec]

private def artinGaloisDef_1556 {ν Λ R : Type} [CommRing R] {r : ℕ} (s : Λ → R) (h : (Fin (r + 1) × ν) × Λ → R) :
    ((Fin (r + 1) × ν) × Λ → R) ≃ ((ν × Fin (r + 1)) × Λ → R) where
  toFun f y := ConvexMeasureNs188.sumDef_528 (-s y.2) (fun i => f ((i, y.1.1), y.2) + h ((i, y.1.1), y.2)) y.1.2
  invFun g x := ConvexMeasureNs188.sumDef_528 (s x.2) (fun k => g ((x.1.2, k), x.2)) x.1.1 - h x
  left_inv f := by
    funext x
    obtain ⟨⟨i, j⟩, τ⟩ := x
    show ConvexMeasureNs188.sumDef_528 (s τ) (ConvexMeasureNs188.sumDef_528 (-s τ) (fun i => f ((i, j), τ) + h ((i, j), τ))) i - h ((i, j), τ) =
      f ((i, j), τ)
    rw [artin_galois_eq_lem_3550]
    ring
  right_inv g := by
    funext y
    obtain ⟨⟨j, k⟩, τ⟩ := y
    show ConvexMeasureNs188.sumDef_528 (-s τ) (fun i => (ConvexMeasureNs188.sumDef_528 (s τ) (fun k => g ((j, k), τ)) i - h ((i, j), τ)) + h ((i, j), τ)) k =
      g ((j, k), τ)
    simp only [sub_add_cancel]
    rw [artin_galois_eq_lem_3512]

private theorem convex_measure_le_lem_3416 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono fun o ho => h o ho

private theorem convex_measure_le_lem_3920 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun o => A o ∨ B o) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B :=
  measureReal_union_le _ _

private theorem sum_exists_lem_286 {ι : Type} [Fintype ι] (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun o => ∃ i, A i o) ≤ ∑ i, card_abs_prod_le_lem (A i) := by
  unfold card_abs_prod_le_lem
  have hU : {o | ∃ i, A i o} = ⋃ i, {o | A i o} := by
    ext o
    simp
  rw [hU]
  exact measureReal_iUnion_fintype_le _


open Classical in
theorem artin_galois_prop_of_prime_sum_lem (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {ν : Type} [Fintype ν]
    [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m] (ϖ : 𝓞 L) (X : Fin (r + 1) × ν → towerBound → convexMeasureDef_696 w.D q₁)
    (T : towerBound → Fin (r + 1) × ν → convexMeasureDef_696 w.D m) (Z : ν × Fin (r + 1) → towerBound → convexMeasureDef_696 w.D (q₁ * m))
    (c : (Fin (r + 1) × ν → convexMeasureDef_696 w.D m) → Fin (r + 1) × ν → 𝓞 L) {ε₁ ε₂ : ℝ}
    (IsConvexMeasureExistsPred82 : card_abs_prod_le_lem (fun o => ∃ x : Fin (r + 1) × ν,
               ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * w.artinGaloisDef_1058 1 (Z (x.2, l)) o ≠
                 w.artinGaloisDef_1058 1 (X x) o + (q₁ : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x) ≤ ε₂)
    (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n))
    (hF : w.IsPrimeZmodPropPred2 P n ε₁ F fun x => w.artinGaloisDef_1058 1 (X x)) (h_le_hyp_9538 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o i => F i o) T)) :
    w.IsPrimeZmodPropPred2 P n (ε₂ + (r + 1) * ε₁)
      (fun y o => ConvexMeasureNs188.sumDef_528 (-w.matrix_linear_exists_lem_470 P n (y.2 • ϖ)) (fun i => F ((i, y.1.1), y.2) o +
        w.matrix_linear_exists_lem_470 P n (y.2 • ((q₁ : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2)
      fun y => w.artinGaloisDef_1058 1 (Z y) := by
  let ρ : ((ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.arrowCongr (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)) (Equiv.refl _)
  refine ⟨?_, ?_⟩
  · have h_coeff_eq_hyp_48 := MatrixLinearNs1134.wittSubspaceDef_454 h_le_hyp_9538 fun t => (artinGaloisDef_1556 (fun τ => w.matrix_linear_exists_lem_470 P n (τ • ϖ))
      (fun x => w.matrix_linear_exists_lem_470 P n (x.2 • ((q₁ : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (t x.1) -
        ((q₁ * m : ℕ) : 𝓞 L) * c t x.1)))).trans ρ
    have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (MatrixLinearNs1134.computable_eq_lem_10 h_coeff_eq_hyp_48) ρ.symm
    convert h1 using 1
    · funext o
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    all_goals first | rfl | (classical exact inferInstance)
  · rintro ⟨j, k⟩ τ'
    have log_height_abs_le_lem : ∀ a : ℕ, τ' • (a : 𝓞 L) = a := fun a => by
      first
        | simp
        | (rw [← nsmul_one, smul_comm, smul_one])
        | exact map_natCast (MulSemiringAction.toRingHom _ (𝓞 L) τ') a
    have deriv_coeff_nat_deg_le_lem_6 : ∀ (a : 𝓞 L) (e : ℕ), w.matrix_linear_exists_lem_470 P n (a ^ e) = w.matrix_linear_exists_lem_470 P n a ^ e := fun a e => by
      rw [w.matrix_eq_lem_658 hP, w.matrix_eq_lem_658 hP, map_pow]
    have hε₁ : 0 ≤ ε₁ := le_trans measureReal_nonneg (hF.2 (0, j) τ')
    refine (convex_measure_le_lem_3416 (B := fun o => (∃ x : Fin (r + 1) × ν,
          ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) *
              w.artinGaloisDef_1058 1 (Z (x.2, l)) o ≠
            w.artinGaloisDef_1058 1 (X x) o + (q₁ : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x) ∨
        ∃ i : Fin (r + 1), F ((i, j), τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (X (i, j)) o)) ?_).trans ?_
    · intro o coeff_ne_zero_of_val_lem
      by_contra hc
      push_neg at hc
      obtain ⟨hfr, hFi⟩ := hc
      apply coeff_ne_zero_of_val_lem
      have key : ConvexMeasureNs188.sumDef_528 (w.matrix_linear_exists_lem_470 P n (τ' • ϖ)) (fun l => w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (Z (j, l)) o)) =
          fun i => F ((i, j), τ') o + w.matrix_linear_exists_lem_470 P n (τ' • ((q₁ : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (T o (i, j)) -
            ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, j))) := by
        funext i
        rw [ConvexMeasureNs188.sum_lt_lem_106]
        beta_reduce
        rw [hFi i, ← map_add, ← smul_add, ← add_sub_assoc, ← hfr (i, j)]
        dsimp only
        rw [Finset.smul_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_mul', smul_mul', w.matrix_eq_lem_990 hP, w.matrix_eq_lem_990 hP, smul_pow', log_height_abs_le_lem, w.zmod_le_lem_70 hP, deriv_coeff_nat_deg_le_lem_6]
      show ConvexMeasureNs188.sumDef_528 (-w.matrix_linear_exists_lem_470 P n (τ' • ϖ)) (fun i => F ((i, j), τ') o + w.matrix_linear_exists_lem_470 P n (τ' • ((q₁ : 𝓞 L) *
          core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (T o (i, j)) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, j)))) k =
        w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (Z (j, k)) o)
      rw [← key, artin_galois_eq_lem_3512]
    · refine (convex_measure_le_lem_3920 _ _).trans (add_le_add IsConvexMeasureExistsPred82 ?_)
      refine (sum_exists_lem_286 _).trans ?_
      calc ∑ i : Fin (r + 1), card_abs_prod_le_lem (fun o => F ((i, j), τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (X (i, j)) o))
          ≤ ∑ _i : Fin (r + 1), ε₁ := Finset.sum_le_sum fun i _ => hF.2 (i, j) τ'
        _ = (r + 1) * ε₁ := by simp [Finset.sum_const, nsmul_eq_mul]

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1474
