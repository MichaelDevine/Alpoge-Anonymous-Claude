module

public import Proofs.CombinatoricsGraph.ArtinGaloisNs2666Zmod110
public import Proofs.CombinatoricsGraph.ArtinGaloisNs38MatrixZmodZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeSplitZmodZmodLt
public import Proofs.ArtinGalois.ArtinGaloisNs2808ArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs338CoreArithmeticEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2666.CombinatoricsGraphNs150

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_110 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (h_le_hyp_5302 : q₃ = q₂ * m)
    (h_eq_hyp_6070 : ContainsSpecialLinear ω S n q₂) (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m)
    (h_step_hyp_14562 : ArtinGaloisNs1154 ω S n fun _ : κ × Fin (r + 1) × w.D => q₃) (v : ℤ) (core_arithmetic_eq_lem_15176 : 1 ≤ v ∧ v ≤ 3)
    (Z : κ × Fin (r + 1) → towerBound → convexMeasureDef_696 w.D q₂) (U : κ × Fin (r + 1) → towerBound → convexMeasureDef_696 w.D m)
    (hZU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o ν => Z ν o) fun o ν => U ν o)) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ (F₀ : κ × Fin (r + 1) → towerBound → w.D → ZMod ((P : ℕ) ^ n))
      (Q : κ × Fin (r + 1) → towerBound → w.D → Fin (q₂ / (P : ℕ) ^ n))
      (ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → convexMeasureDef_696 w.D m) → ZMod ((P : ℕ) ^ n)),
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o) ∧
      (∀ x j, card_abs_prod_le_lem (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
        (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂) ∧
      AnalyticZeroFree.CombinatoricsGraphNs150 (tau_2 S) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          ConvexMeasureNs188.sumDef_528 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)
        (fun ν => PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206 (zmodDef_110 w q₂ m q₃ v Z U ν)) := by
  classical
  subst h_le_hyp_5302
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_mem_hyp_3346 : (P : ℕ) ^ n ≤ q₂ := by
    have h := h_eq_hyp_6070 P hP
    have h1 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have h0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
    have h2 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ q₂ := by push_cast; nlinarith
    exact_mod_cast h2
  let e₁ : ((κ × Fin (r + 1) → convexMeasureDef_696 w.D q₂) × (κ × Fin (r + 1) → convexMeasureDef_696 w.D m)) ≃
      ((κ × Fin (r + 1) × w.D → ZMod q₂) × (κ × Fin (r + 1) → convexMeasureDef_696 w.D m)) :=
    { toFun := fun p => (fun ν => p.1 (ν.1, ν.2.1) ν.2.2, p.2)
      invFun := fun p => (fun x j => p.1 (x.1, x.2, j), p.2)
      left_inv := fun p => rfl
      right_inv := fun p => rfl }
  have h_le_hyp_10292 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o (ν : κ × Fin (r + 1) × w.D) => Z (ν.1, ν.2.1) o ν.2.2) fun o ν => U ν o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hZU e₁
  obtain ⟨hX, h_eq_hyp_734, hI⟩ := convex_measure_iff_lem_102.1 h_le_hyp_10292
  obtain ⟨E₀, Q₀, h_le_hyp_1350, hind, hpr⟩ := zmod_exists_lem_30 (q := fun _ : κ × Fin (r + 1) × w.D => q₂)
    (X := fun ν o => Z (ν.1, ν.2.1) o ν.2.2) hX h_eq_hyp_734.1 hI (m := (P : ℕ) ^ n) (fun _ => h_mem_hyp_3346)
  have h_step_hyp_37900 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o (ν : κ × Fin (r + 1) × w.D) => (E₀ ν o, Q₀ ν o)) fun o ν => U ν o) := by
    refine convex_measure_iff_lem_102.2 ⟨h_le_hyp_1350, h_eq_hyp_734, hind.mono (fun o o' h => ?_) (fun _ _ h => h)⟩
    have h1 := congrArg (fun t => t.2.1) h
    have h2 := congrArg (fun t => t.2.2) h
    funext ν
    exact Prod.ext (congrFun h1 ν) (congrFun h2 ν)
  let g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := ConvexMeasureNs188.matrixDef_820 r v
  have hgU : IsUnit (g.map (Int.cast : ℤ → ZMod (q₂ * m))) := by
    rw [MatrixLinearNs1728.matrix_linear_eq_lem_11526]
    exact MatrixLinearNs1728.matrix_det_lt_lem_12 r _
  let G : towerBound → κ × Fin (r + 1) × w.D → ZMod q₂ × ZMod m := fun o ν =>
    (Z (ν.1, ν.2.1) o ν.2.2, U (ν.1, ν.2.1) o ν.2.2)
  let h_le_hyp_10430 : ((κ × Fin (r + 1) → convexMeasureDef_696 w.D q₂) × (κ × Fin (r + 1) → convexMeasureDef_696 w.D m)) ≃
      (κ × Fin (r + 1) × w.D → ZMod q₂ × ZMod m) :=
    { toFun := fun p ν => (p.1 (ν.1, ν.2.1) ν.2.2, p.2 (ν.1, ν.2.1) ν.2.2)
      invFun := fun f => (fun (x : κ × Fin (r + 1)) (j : w.D) => (f (x.1, x.2, j)).1,
        fun (x : κ × Fin (r + 1)) (j : w.D) => (f (x.1, x.2, j)).2)
      left_inv := fun p => rfl
      right_inv := fun f => rfl }
  have hG : MatrixLinearNs1134 G := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hZU h_le_hyp_10430
  let W : κ → w.D → towerBound → Fin (r + 1) → ZMod (q₂ * m) := fun b ι o l =>
    ConvexMeasureNs338.core_arithmetic_eq_lem_224 q₂ m (Z (b, l) o ι, U (b, l) o ι)
  have hW : ∀ b ι, MatrixLinearNs1134 (W b ι) := by
    intro b ι
    have h1 : MatrixLinearNs1134 (fun o (l : Fin (r + 1)) => G o (b, l, ι)) :=
      AnalyticZeroFree.Field.CoreArithmeticNs3528.ArtinGaloisNs2808.IsValidWittAuxiliaryPolynomial.artin_galois_eq_of_inj_lem_6 hG (f := fun l => (b, l, ι))
        (fun l l' h => by simpa using h)
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h1
      (Equiv.piCongrRight fun _ => Equiv.ofBijective _ (ConvexMeasureNs338.inj_bij_eq_lem_4 q₂ m))
  have hc : ∀ (b : κ) (ι : w.D), ∃ c : (Fin (r + 1) → ZMod m) → Fin (r + 1) → ℤ,
      card_abs_prod_le_lem (fun o => zmodMatrixZmodDef (q₂ * m) g (W b ι o) ≠ c (IsZmodZmodLePred12 q₂ m (W b ι o))) ≤
        4 * Fintype.card (Fin (r + 1)) * ((r + 1) * 4 ^ r) / m :=
    fun b ι => card_zmod_ne_of_matrix_abs_lem q₂ m g hgU _ (MatrixLinearNs1728.abs_sum_le_lem_250 r core_arithmetic_eq_lem_15176) (hW b ι)
  choose c h_step_hyp_926 using hc
  let ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → convexMeasureDef_696 w.D m) → ZMod ((P : ℕ) ^ n) := fun ν u =>
    ((∑ l, g ν.2.1 l * ((q₂ : ℤ) * ((u (ν.1, l) ν.2.2).val : ℤ)) -
      ((q₂ * m : ℕ) : ℤ) * c ν.1 ν.2.2 (fun l => u (ν.1, l) ν.2.2) ν.2.1 : ℤ) : ZMod ((P : ℕ) ^ n))
  have h_step_hyp_7756 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun o (x : κ × Fin (r + 1)) (j : w.D) => E₀ (x.1, x.2, j) o)
      fun o (x : κ × Fin (r + 1)) (j : w.D) => Q₀ (x.1, x.2, j) o) fun o ν => U ν o) := by
    let e₃ : ((κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) × Fin (q₂ / (P : ℕ) ^ n)) ×
        (κ × Fin (r + 1) → convexMeasureDef_696 w.D m)) ≃
        (((κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
          (κ × Fin (r + 1) → convexMeasureDef_696 w.D m)) :=
      { toFun := fun p => ((fun x j => (p.1 (x.1, x.2, j)).1, fun x j => (p.1 (x.1, x.2, j)).2), p.2)
        invFun := fun p => (fun ν => (p.1.1 (ν.1, ν.2.1) ν.2.2, p.1.2 (ν.1, ν.2.1) ν.2.2), p.2)
        left_inv := fun p => rfl
        right_inv := fun p => rfl }
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_37900 e₃
  refine ⟨fun x o j => E₀ (x.1, x.2, j) o, fun x o j => Q₀ (x.1, x.2, j) o, ψ, h_step_hyp_7756, fun x j => hpr (x.1, x.2, j), ?_, ?_⟩
  ·
    have h_le_hyp_642 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o (ν : κ × Fin (r + 1) × w.D) => E₀ ν o) fun o ν => U ν o) := by
      obtain ⟨h_step_hyp_60454, h_eq_hyp_2110, hI'⟩ := convex_measure_iff_lem_102.1 h_step_hyp_37900
      have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o (ν : κ × Fin (r + 1) × w.D) => E₀ ν o) fun o (ν : κ × Fin (r + 1) × w.D) => Q₀ ν o) :=
        CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_60454 (Equiv.arrowProdEquivProdArrow _ _ _)
      exact convex_measure_iff_lem_102.2 ⟨(convex_measure_iff_lem_102.1 h2).1, h_eq_hyp_2110, hI'.mono
        (fun o o' h => by funext ν; exact congrArg Prod.fst (congrFun h ν)) (fun _ _ h => h)⟩
    let T : (κ × Fin (r + 1) → convexMeasureDef_696 w.D m) → (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) →
        (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
      fun u f ν => ConvexMeasureNs188.sumDef_528 (v : ZMod ((P : ℕ) ^ n)) (fun l => f (ν.1, l, ν.2.2)) ν.2.1 + ψ ν u
    have hT : ∀ u, Function.Bijective (T u) := by
      intro u
      refine Finite.injective_iff_bijective.1 ?_
      intro f f' h
      funext ν
      have h2 : (fun l => f (ν.1, l, ν.2.2)) = fun l => f' (ν.1, l, ν.2.2) := by
        apply (MatrixLinearNs1728.bij_prop_lem_64 r (v : ZMod ((P : ℕ) ^ n))).1
        funext i
        have := congrFun h (ν.1, i, ν.2.2)
        simpa [T] using this
      exact congrFun h2 ν.2.1
    obtain ⟨h_step_hyp_49932, -, has_deriv_eq_lem_70⟩ := convex_measure_iff_lem_102.1 h_le_hyp_642
    exact (Indep.wittSubspaceDef_454 h_step_hyp_49932 has_deriv_eq_lem_70 fun u => Equiv.ofBijective (T u) (hT u)).1
  · rintro ⟨b, i, ι⟩
    have matrix_linear_exists_lem_288 : ∀ o, (∀ l, ((Z (b, l) o ι).val : ℤ) =
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) →
        zmodMatrixZmodDef (q₂ * m) g (W b ι o) = c b ι (IsZmodZmodLePred12 q₂ m (W b ι o)) →
        ConvexMeasureNs188.sumDef_528 (v : ZMod ((P : ℕ) ^ n)) (fun l => E₀ (b, l, ι) o) i + ψ (b, i, ι) (fun x => U x o) =
          matrixLinearDef_666 ((P : ℕ) ^ n) (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206 (zmodDef_110 w q₂ m (q₂ * m) v Z U (b, i, ι))) o := by
      intro o hz h_eq_hyp_1168
      have h_step_hyp_34514 : IsZmodZmodLePred12 q₂ m (W b ι o) = fun l => U (b, l) o ι := by
        funext l
        exact ConvexMeasureNs338.zmod_eq_lem_770 q₂ m _
      rw [h_step_hyp_34514] at h_eq_hyp_1168
      have hX : zmodDef_110 w q₂ m (q₂ * m) v Z U (b, i, ι) o =
          ((g.map (Int.cast : ℤ → ZMod (q₂ * m))).mulVec (W b ι o)) i := by
        rw [MatrixLinearNs1728.matrix_linear_eq_lem_11526]
        rfl
      have hlift := congrFun (zmod_eq_of_matrix_lem_26 (q₂ * m) g (W b ι o)) i
      have zmodDef_48 : PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206 (zmodDef_110 w q₂ m (q₂ * m) v Z U (b, i, ι)) o =
          (g.mulVec (matrixZmodZmodDef_14 (W b ι o)) - ((q₂ * m : ℕ) : ℤ) • zmodMatrixZmodDef (q₂ * m) g (W b ι o)) i := by
        rw [← hlift]
        simp only [PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206, matrixZmodZmodDef_14, hX]
      have h_step_hyp_8462 : ∀ l, ((W b ι o l).val : ℤ) = ((Z (b, l) o ι).val : ℤ) + (q₂ : ℤ) * ((U (b, l) o ι).val : ℤ) := by
        intro l
        simp only [W]
        rw [ConvexMeasureNs338.convex_measure_eq_of_zmod_lem_168]
        push_cast
        ring
      simp only [matrixLinearDef_666, zmodDef_48, h_eq_hyp_1168, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, matrixZmodZmodDef_14, h_step_hyp_8462]
      have key := ConvexMeasureNs338.sum_zmod_eq_lem_52 (N := (P : ℕ) ^ n) (fun l => g i l) (fun l => ((Z (b, l) o ι).val : ℤ))
        (fun l => ((E₀ (b, l, ι) o).val : ℤ)) (fun l => ((U (b, l) o ι).val : ℤ))
        (fun l => ((Q₀ (b, l, ι) o : ℕ) : ℤ)) (fun l => E₀ (b, l, ι) o) (fun l => by simp) (fun l => hz l) (q₂ : ℤ)
        (((q₂ * m : ℕ) : ℤ) * c b ι (fun l => U (b, l) o ι) i)
      beta_reduce at key
      rw [key]
      congr 1
      show ((ConvexMeasureNs188.matrixDef_820 r (v : ZMod ((P : ℕ) ^ n))).mulVec fun l => E₀ (b, l, ι) o) i = _
      rw [← MatrixLinearNs1728.matrix_linear_eq_lem_11526]
      simp [Matrix.mulVec, dotProduct, g]
    have hsub : ∀ o, ConvexMeasureNs188.sumDef_528 (v : ZMod ((P : ℕ) ^ n)) (fun l => E₀ (b, l, ι) o) i + ψ (b, i, ι) (fun x => U x o) ≠
          matrixLinearDef_666 ((P : ℕ) ^ n) (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206 (zmodDef_110 w q₂ m (q₂ * m) v Z U (b, i, ι))) o →
        (∃ l, ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) ∨
        zmodMatrixZmodDef (q₂ * m) g (W b ι o) ≠ c b ι (IsZmodZmodLePred12 q₂ m (W b ι o)) := by
      intro o h
      by_contra hc
      push Not at hc
      exact h (matrix_linear_exists_lem_288 o hc.1 hc.2)
    have h1 : (card_abs_prod_le_lem fun o => ∃ l, ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) ≤
        ∑ _l : Fin (r + 1), (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ :=
      le_trans (ConvexMeasureNs338.sum_exists_lem_286 (fun l o => ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)))
        (Finset.sum_le_sum fun l _ => hpr (b, l, ι))
    have h2 := h_step_hyp_926 b ι
    refine le_trans (ConvexMeasureNs338.convex_measure_le_lem_3416 hsub) (le_trans (ConvexMeasureNs338.convex_measure_le_lem_3920 _ _) ?_)
    refine le_trans (add_le_add h1 h2) ?_
    have hr : (r : ℝ) + 1 ≤ S := by
      have hf := (h_step_hyp_14562 (b, i, ι)).1
      have h_le_hyp_3382 : (4 : ℝ) ^ r ≤ ((q₂ * m : ℕ) : ℝ) := by
        have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q₂ := by exact_mod_cast NeZero.one_le
        have h_le_hyp_10858 : (1 : ℝ) ≤ S ^ 30 := one_le_pow₀ hS1
        have h4 : (0 : ℝ) < 4 ^ r := by positivity
        push_cast
        nlinarith
      have diff_on_diff_exists_lem_8 : (r : ℝ) * Real.log 4 ≤ S := by
        rw [← Real.log_pow]
        exact le_trans (Real.log_le_log (by positivity) h_le_hyp_3382) hf
      have h_lt_hyp_74 : (1.38 : ℝ) ≤ Real.log 4 := by
        have := Real.log_two_gt_d9
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        linarith
      have hr0 : (0 : ℝ) ≤ r := by positivity
      nlinarith
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q₂ := by exact_mod_cast NeZero.pos q₂
    have hm0 : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    have hS0 : (0 : ℝ) < S := by linarith
    have ha : (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ S⁻¹ ^ 80 := by
      rw [div_le_iff₀ polynomial_rings_eq_lem_1442, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      have := h_eq_hyp_6070 P hP
      push_cast
      linarith
    have hb : (4 : ℝ) ^ r / m ≤ S⁻¹ ^ 30 := by
      rw [div_le_iff₀ hm0, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      linarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have matrix_linear_exists_lem_1318 : 0 < S⁻¹ := inv_pos.2 hS0
    have core_arithmetic_eq_lem_1284 : S⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hS
    have hSt : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
    have e1 : ((r : ℝ) + 1) * ((((P : ℕ) : ℝ) ^ n) / q₂) ≤ S⁻¹ ^ 79 := by
      have ha' : (((P : ℕ) : ℝ) ^ n) / q₂ ≤ S⁻¹ ^ 80 := by exact_mod_cast ha
      calc ((r : ℝ) + 1) * ((((P : ℕ) : ℝ) ^ n) / q₂) ≤ S * S⁻¹ ^ 80 := by
            apply mul_le_mul hr ha' (by positivity) hS0.le
        _ = S⁻¹ ^ 79 := by rw [pow_succ, ← mul_assoc, mul_comm S, mul_assoc, hSt, mul_one]
    have e2 : 4 * ((r : ℝ) + 1) * (((r : ℝ) + 1) * 4 ^ r) / m ≤ 4 * S⁻¹ ^ 28 := by
      have h_eq_hyp_2206 : ((r : ℝ) + 1) ^ 2 ≤ S ^ 2 := by
        have : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
        nlinarith
      calc 4 * ((r : ℝ) + 1) * (((r : ℝ) + 1) * 4 ^ r) / m = 4 * ((r : ℝ) + 1) ^ 2 * (4 ^ r / m) := by ring
        _ ≤ 4 * S ^ 2 * S⁻¹ ^ 30 := by
            apply mul_le_mul (by linarith) hb (by positivity) (by positivity)
        _ = 4 * S⁻¹ ^ 28 := by
            rw [show S⁻¹ ^ 30 = S⁻¹ ^ 2 * S⁻¹ ^ 28 by ring, ← mul_assoc, mul_assoc 4, ← mul_pow, hSt, one_pow,
              mul_one]
    have matrix_linear_eq_lem_9940 : S⁻¹ ^ 79 + 4 * S⁻¹ ^ 28 ≤ S⁻¹ ^ 20 := by
      have h_lt_hyp_1430 : S⁻¹ ^ 59 ≤ 1 := pow_le_one₀ matrix_linear_exists_lem_1318.le (by linarith)
      have h_le_hyp_11598 : 0 ≤ S⁻¹ ^ 20 := by positivity
      calc S⁻¹ ^ 79 + 4 * S⁻¹ ^ 28 = S⁻¹ ^ 20 * (S⁻¹ ^ 59 + 4 * S⁻¹ ^ 8) := by ring
        _ ≤ S⁻¹ ^ 20 * 1 := by
            apply mul_le_mul_of_nonneg_left _ h_le_hyp_11598
            have h_le_hyp_4642 : S⁻¹ ^ 59 ≤ S⁻¹ := pow_le_of_le_one matrix_linear_exists_lem_1318.le (by linarith) (by norm_num)
            have h_eq_hyp_8048 : S⁻¹ ^ 8 ≤ S⁻¹ := pow_le_of_le_one matrix_linear_exists_lem_1318.le (by linarith) (by norm_num)
            linarith
        _ = S⁻¹ ^ 20 := mul_one _
    have matrix_linear_eq_lem_662 : AnalyticZeroFree.tau_2 S = S⁻¹ ^ 20 := rfl
    rw [matrix_linear_eq_lem_662]
    linarith

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2666.CombinatoricsGraphNs150
