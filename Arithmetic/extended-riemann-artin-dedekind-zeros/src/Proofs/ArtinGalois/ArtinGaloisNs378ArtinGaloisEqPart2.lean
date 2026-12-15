module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
public import Proofs.CoreArithmetic.FieldArtinGaloisExists
public import Proofs.ArtinGalois.FieldGaloisArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs378
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_of_prime_card_lem (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {n q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] {κ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)]
    (log_height_le_lem_26 : (P : ℕ) ^ n ∣ q ∨ Fintype.card κ ≤ 1) (A : κ → towerBound → convexMeasureDef_696 w.D q) (hA : MatrixLinearNs1134 fun o k => A k o)
    (E : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 fun o i => E i o)
    (h_step_hyp_8266 : Indep (fun o i => E i o) fun o k => A k o) :
    MatrixLinearNs1134 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E ((), i.2) o + w.matrix_linear_exists_lem_470 P n (i.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (A i.1 o))) := by
  have hrd : ∀ (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L), w.matrix_linear_exists_lem_470 P n (τ • a) =
      ((w.prime_zmod_mem_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) a := by
    intro τ a
    rw [CombinatoricsGraphNs232.matrix_linear_exists_lem_470, dif_pos hP]
    rfl
  rcases log_height_le_lem_26 with log_height_le_lem_26 | hcard
  ·
    let mvpoly_poly_fld_6 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) := fun τ =>
      (w.prime_zmod_mem_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)
    have hb : Function.Bijective (euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6) := w.bij_eq_of_prime_lem hP n
    let c : ZMod q →+* ZMod ((P : ℕ) ^ n) := ZMod.castHom log_height_le_lem_26 _
    let φ : (κ → convexMeasureDef_696 w.D q) →+ (κ → convexMeasureDef_696 w.D ((P : ℕ) ^ n)) :=
      { toFun := fun a k j => c (a k j)
        map_zero' := by
          funext k j
          simp
        map_add' := fun a b => by
          funext k j
          simp }
    have hφ : Function.Surjective φ := by
      intro y
      refine ⟨fun k j => (((y k j).val : ℕ) : ZMod q), funext fun k => funext fun j => ?_⟩
      show c _ = _
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hY : MatrixLinearNs1134 fun o => φ (fun k => A k o) := MatrixLinearNs1134.comp hA (convex_measure_prop_of_surj_lem_8 φ hφ)
    have hR : MatrixLinearNs1134 fun o (i : κ × (L ≃ₐ[ℚ] L)) => w.matrix_linear_exists_lem_470 P n (i.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (A i.1 o)) := by
      have h := artin_galois_eq_of_bij_zmod_lem (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 hb hY
      convert h using 1
      funext o i
      rw [hrd, sum_zmod_eq_lem_6]
      simp only [euclidMatrixSumDef]
      refine Finset.sum_congr rfl fun j _ => ?_
      show _ = c (A i.1 o j) * _
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    have hRA : IsConvexMeasureEqPred184 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => w.matrix_linear_exists_lem_470 P n (i.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (A i.1 o)))
        (fun o k => A k o) := by
      intro o o' h
      funext i
      have h1 := congrFun h i.1
      simp only at h1
      simp only [h1]
    have hRE := (Indep.mono h_step_hyp_8266 (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) hRA).symm
    have key := (Indep.wittSubspaceDef_454 hR hRE fun e =>
      Equiv.addLeft (fun i : κ × (L ≃ₐ[ℚ] L) => e ((), i.2))).1
    convert key using 1
    funext o i
    simp only [Equiv.coe_addLeft, Pi.add_apply]
  · rcases isEmpty_or_nonempty κ with hκ | coeff_ne_zero_of_val_lem
    ·
      refine ⟨⟨∅, by intro o o' _; exact funext fun i => isEmptyElim i.1⟩, fun c => ?_⟩
      have hc : Fintype.card (κ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨c, fun f => funext fun i => isEmptyElim i.1⟩
      have core_arithmetic_eq_lem_7230 : ∀ o, (fun i : κ × (L ≃ₐ[ℚ] L) =>
          E ((), i.2) o + w.matrix_linear_exists_lem_470 P n (i.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (A i.1 o))) = c :=
        fun o => funext fun i => isEmptyElim i.1
      simp only [card_abs_prod_le_lem, core_arithmetic_eq_lem_7230, Set.setOf_true, probReal_univ, hc]
      norm_num
    ·
      obtain ⟨linear_recurrence_eq_lem_476⟩ := coeff_ne_zero_of_val_lem
      have hsub : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp hcard
      let g : (κ → convexMeasureDef_696 w.D q) → Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n) :=
        fun a i => w.matrix_linear_exists_lem_470 P n (i.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (a linear_recurrence_eq_lem_476))
      have key := (Indep.wittSubspaceDef_454 hE h_step_hyp_8266 fun a => Equiv.addRight (g a)).1
      let e1 : Unit ≃ κ :=
        { toFun := fun _ => linear_recurrence_eq_lem_476
          invFun := fun _ => ()
          left_inv := fun _ => rfl
          right_inv := fun k => Subsingleton.elim _ _ }
      let Φ : (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃ (κ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
        Equiv.arrowCongr (Equiv.prodCongr e1 (Equiv.refl _)) (Equiv.refl _)
      have core_arithmetic_eq_of_matrix_lem_356 := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 key Φ
      convert core_arithmetic_eq_of_matrix_lem_356 using 1
      funext o i
      obtain ⟨k, τ⟩ := i
      obtain rfl := Subsingleton.elim k linear_recurrence_eq_lem_476
      rfl

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs378
