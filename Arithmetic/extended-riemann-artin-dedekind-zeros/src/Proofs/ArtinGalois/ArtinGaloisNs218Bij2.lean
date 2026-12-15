module

public import Proofs.CombinatoricsGraph.ArtinGaloisNs2666Zmod110
public import Proofs.CombinatoricsGraph.ArtinGaloisNs38CombinatoricsGraphCard
public import Proofs.CoreArithmetic.CoreArithmeticNs968CoreArithmeticEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart16
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2666.ArtinGaloisNs218

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bij_prop_lem_2 {R : Type*} [CommRing R] [Finite R] (r : ℕ) (s : R) :
    Function.Bijective (ConvexMeasureNs188.sumDef_528 (r := r) s) := by
  have hu : IsUnit (ConvexMeasureNs188.matrixDef_820 r s) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · simp [ConvexMeasureNs188.matrixDef_820]
    · intro i l hli
      simp [ConvexMeasureNs188.matrixDef_820, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]
  have hs : Function.Surjective (ConvexMeasureNs188.matrixDef_820 r s).mulVec := Matrix.mulVec_surjective_iff_isUnit.2 hu
  exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩

theorem artin_galois_eq_lem_5550 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (B : Fin (0 + 1) → WittSubspaceNs122) (ϱ : ℝ≥0)
    (y : W.M.F) : ArtinDedekindLSeries.ArtinGaloisNs38.coreArithmeticDef_1372 W B ϱ y = ArtinDedekindLSeries.ArtinGaloisNs38.ideal_exists_lem W (B 0) ϱ y := by
  first | rfl | simp [ArtinDedekindLSeries.ArtinGaloisNs38.coreArithmeticDef_1372, List.finRange_succ] | simp [ArtinDedekindLSeries.ArtinGaloisNs38.coreArithmeticDef_1372]

def IsMvpolyPolyEqPred34 (κ : Type) (r : ℕ) (D γ : Type) : (κ × Fin (r + 1) → D → γ) ≃ (Fin 1 × κ → Fin (r + 1) × D → γ) where
  toFun f x matrix_det_prod_eq_lem_42 := f (x.2, matrix_det_prod_eq_lem_42.1) matrix_det_prod_eq_lem_42.2
  invFun g ν j := g (0, ν.1) (ν.2, j)
  left_inv f := rfl
  right_inv g := by
    funext x matrix_det_prod_eq_lem_42
    rcases x with ⟨a, k⟩
    rw [Fin.fin_one_eq_zero a]

theorem artin_galois_prop_of_card_lem_84 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (h_le_hyp_5302 : q₃ = q₂ * m)
    (hcard : (Fintype.card (κ × Fin (r + 1) × w.D) : ℝ) ≤ S) (h_eq_hyp_6070 : ContainsSpecialLinear ω S n q₂)
    (h_step_hyp_14562 : ArtinGaloisNs1154 ω S n fun _ : κ × Fin (r + 1) × w.D => q₃) (v : ℤ)
    (Z : κ × Fin (r + 1) → towerBound → convexMeasureDef_696 w.D q₂) (U : κ × Fin (r + 1) → towerBound → convexMeasureDef_696 w.D m)
    (hZU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o ν => Z ν o) fun o ν => U ν o)) (MatrixLinearNs2220 : WittSubspaceNs122) (h_sum_hyp_130 : MatrixLinearNs2220.Is fun o ν => U ν o)
    (hoff : MatrixLinearNs2220.IsConvexMeasureLePred66 fun o ν => Z ν o) {P : Nat.Primes} (hP : P ∈ ω.S)
    (F₀ : κ × Fin (r + 1) → towerBound → w.D → ZMod ((P : ℕ) ^ n))
    (Q : κ × Fin (r + 1) → towerBound → w.D → Fin (q₂ / (P : ℕ) ^ n))
    (h_eq_hyp_1298 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o))
    (hX : ∀ x j, card_abs_prod_le_lem (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂)
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ ν : κ × Fin (r + 1) × w.D, AnalyticZeroFree.ConvexMeasureNs1910 n (A ν.1 ν.2.1)) (ϱ : ℝ≥0)
    (h_le_hyp_520 : (ϱ : ℝ) ≤ S) (h_lt_hyp_82 : ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ)
    (ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → convexMeasureDef_696 w.D m) → ZMod ((P : ℕ) ^ n)) :
    dist (ideal_exists_lem (w.A.res P) MatrixLinearNs2220 ϱ (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1)
        (fun (ν : κ × Fin (r + 1) × w.D) o =>
          ConvexMeasureNs188.sumDef_528 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)))
      (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          ConvexMeasureNs188.sumDef_528 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1)) ≤
      6 * S ^ (-13 : ℝ) := by
  classical
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.pos.ne'⟩
  haveI := (w.core P).dense
  let finrank_submodule_exists_of_card_zmod_lem : (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.ofBijective _ (bij_prop_lem_2 r (v : ZMod ((P : ℕ) ^ n)))
  let ArtinGaloisNs2632 : (Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f matrix_det_prod_eq_lem_42 => finrank_submodule_exists_of_card_zmod_lem (fun l => f (l, matrix_det_prod_eq_lem_42.2)) matrix_det_prod_eq_lem_42.1
      invFun := fun f matrix_det_prod_eq_lem_42 => finrank_submodule_exists_of_card_zmod_lem.symm (fun l => f (l, matrix_det_prod_eq_lem_42.2)) matrix_det_prod_eq_lem_42.1
      left_inv := fun f => by funext matrix_det_prod_eq_lem_42; simp
      right_inv := fun f => by funext matrix_det_prod_eq_lem_42; simp }
  let coreArithmeticDef_2078 : (κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) ≃ (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f ν => finrank_submodule_exists_of_card_zmod_lem (fun l => f (ν.1, l) ν.2.2) ν.2.1
      invFun := fun g ν j => finrank_submodule_exists_of_card_zmod_lem.symm (fun i => g (ν.1, i, j)) ν.2
      left_inv := fun f => by funext ν j; simp
      right_inv := fun g => by funext ν; simp }
  let Ψ : (κ × Fin (r + 1) → convexMeasureDef_696 w.D m) → κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) := fun t ν => ψ ν t
  let e : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) ≃ κ × Fin (r + 1) × w.D :=
    { toFun := fun i => (i.1.2, i.2.1, i.2.2)
      invFun := fun ν => ((0, ν.1), (ν.2.1, ν.2.2))
      left_inv := by
        rintro ⟨⟨a, k⟩, l, j⟩
        rw [Fin.fin_one_eq_zero a]
      right_inv := fun _ => rfl }
  let X : Fin (0 + 1) × κ → towerBound → Fin (r + 1) × w.D → ZMod q₂ := fun x o matrix_det_prod_eq_lem_42 => Z (x.2, matrix_det_prod_eq_lem_42.1) o matrix_det_prod_eq_lem_42.2
  let T : towerBound → (κ × Fin (r + 1) → convexMeasureDef_696 w.D m) := fun o ν => U ν o
  let h_step_hyp_46600 : Fin (0 + 1) × κ → towerBound → Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) :=
    fun x o matrix_det_prod_eq_lem_42 => F₀ (x.2, matrix_det_prod_eq_lem_42.1) o matrix_det_prod_eq_lem_42.2
  let Q' : Fin (0 + 1) × κ → towerBound → Fin (r + 1) × w.D → Fin (q₂ / (P : ℕ) ^ n) :=
    fun x o matrix_det_prod_eq_lem_42 => Q (x.2, matrix_det_prod_eq_lem_42.1) o matrix_det_prod_eq_lem_42.2
  let A' : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ℕ → ℝ → ℝ≥0 := fun i => A i.1.2 i.2.1
  let φ' : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → (κ × Fin (r + 1) → convexMeasureDef_696 w.D m) →
      ((Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ZMod ((P : ℕ) ^ n)) →
      (Fin (0 + 1) × κ → Fin (r + 1) × w.D → Fin (q₂ / (P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n) :=
    fun i t _ _ => ψ (e i) t
  have h_ne_zero_hyp_832 : Loc T := hZU.1.comp Prod.snd
  have hU' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o x => X x o) T) := by
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hZU ((IsMvpolyPolyEqPred34 κ r w.D (ZMod q₂)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  have h_step_hyp_20852 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun o x => h_step_hyp_46600 x o) fun o x => Q' x o) T) := by
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_eq_hyp_1298
      (((IsMvpolyPolyEqPred34 κ r w.D _).prodCongr (IsMvpolyPolyEqPred34 κ r w.D _)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  have h_card_le_hyp_198 : (Fintype.card ((Fin (0 + 1) × κ) × (Fin (r + 1) × w.D)) : ℝ) ≤ S := by
    rw [Fintype.card_congr e]
    exact hcard
  have h_lt_hyp_1960 : H (mvpoly_poly_eq_lem_28 (fun o x => X x o) T) ≤ S ^ 2 := by
    refine (AnalyticZeroFree.log_card_sum_le_lem_20 hU'.1).trans ?_
    have h_le_hyp_2026 : Fintype.card ((Fin (0 + 1) × κ → Fin (r + 1) × w.D → ZMod q₂) × (κ × Fin (r + 1) → convexMeasureDef_696 w.D m)) =
        q₃ ^ Fintype.card (κ × Fin (r + 1) × w.D) := by
      rw [h_le_hyp_5302]
      simp only [convexMeasureDef_696, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      ring
    rw [h_le_hyp_2026, Nat.cast_pow, Real.log_pow]
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (q₃ : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    by_cases coeff_ne_zero_of_val_lem : Nonempty (κ × Fin (r + 1) × w.D)
    · have hl : Real.log (q₃ : ℝ) ≤ S := (h_step_hyp_14562 coeff_ne_zero_of_val_lem.some).1
      calc (Fintype.card (κ × Fin (r + 1) × w.D) : ℝ) * Real.log q₃ ≤ S * S :=
            mul_le_mul hcard hl h_ne_zero_hyp_608 (by linarith)
        _ = S ^ 2 := by ring
    · rw [Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 coeff_ne_zero_of_val_lem)]
      simp only [Nat.cast_zero, zero_mul]
      positivity
  have hB' : ∀ l : Fin (0 + 1), MatrixLinearNs2220.Is (mvpoly_poly_eq_lem_28 T fun o (x : {x : Fin (0 + 1) × κ // x.1 < l}) => X x o) := by
    intro l
    unfold WittSubspaceNs122.Is at h_sum_hyp_130 ⊢
    rw [← h_sum_hyp_130]
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      exact congrArg Prod.fst h
    · intro h
      refine Prod.ext h (funext fun x => absurd x.2 ?_)
      have h1 : x.1.1 = l := Fin.ext (by have := x.1.1.isLt; have := l.isLt; omega)
      rw [h1]
      exact lt_irrefl _
  have h_step_hyp_20590 : ∀ l : Fin (0 + 1), MatrixLinearNs2220.IsConvexMeasureLePred66 fun o (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) => X x o := by
    intro l
    refine ⟨hoff.1.comp (fun z (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) (matrix_det_prod_eq_lem_42 : Fin (r + 1) × w.D) =>
      z (x.1.2, matrix_det_prod_eq_lem_42.1) matrix_det_prod_eq_lem_42.2), fun a b hab => ?_⟩
    have h := hoff.2 hab
    rw [Setoid.ker_def] at h ⊢
    exact congrArg (fun z (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) (matrix_det_prod_eq_lem_42 : Fin (r + 1) × w.D) =>
      z (x.1.2, matrix_det_prod_eq_lem_42.1) matrix_det_prod_eq_lem_42.2) h
  have h_norm_lt_hyp_26 := combinatorics_graph_prop_of_card_zmod_lem_8 (w.combinatoricsGraphDef_32.sys P h7) hS (h_eq_hyp_6070 P hP) h_card_le_hyp_198 X hU' h_lt_hyp_1960 (fun _ => MatrixLinearNs2220) hB' h_step_hyp_20590
    h_step_hyp_46600 Q' h_step_hyp_20852 (fun x j => hX (x.2, j.1) j.2) ArtinGaloisNs2632 A' (fun i => hA (e i)) ϱ h_le_hyp_520 (fun i μ _ => h_lt_hyp_82 (e i) μ)
    (fun _ => 1) φ' (fun _ _ _ _ _ _ _ _ => rfl)
  rw [artin_galois_eq_lem_5550] at h_norm_lt_hyp_26
  simp only [Units.val_one, one_mul] at h_norm_lt_hyp_26
  have h_ncard_lt_hyp : ∀ E : towerBound → (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ZMod ((P : ℕ) ^ n),
      w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n A' (fun i o => E o i) = (w.combinatoricsGraphDef_32.core P).convexMeasureDef_4 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P h7) n A' E) := by
    intro E
    simp only [AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem, AnalyticZeroFree.convex_measure_eq_lem_4208]
    congr 1
    funext i
    simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos h7]
  have h_step_hyp_21990 : MatrixLinearNs1134 fun o (ν : κ × Fin (r + 1) × w.D) =>
      ConvexMeasureNs188.sumDef_528 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_eq_hyp_1298.computable_eq_lem_10.computable_eq_lem_10 coreArithmeticDef_2078
  have h_step_hyp_23032 : MatrixLinearNs1134 fun o (ν : κ × Fin (r + 1) × w.D) =>
      ConvexMeasureNs188.sumDef_528 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o := by
    let Φ : ((κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
        (κ × Fin (r + 1) → convexMeasureDef_696 w.D m) ≃
        ((κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
        (κ × Fin (r + 1) → convexMeasureDef_696 w.D m) :=
      { toFun := fun z => ((coreArithmeticDef_2078 z.1.1 + Ψ z.2, z.1.2), z.2)
        invFun := fun z => ((coreArithmeticDef_2078.symm (z.1.1 - Ψ z.2), z.1.2), z.2)
        left_inv := fun z => by simp
        right_inv := fun z => by simp }
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_eq_hyp_1298 Φ
    have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun o (ν : κ × Fin (r + 1) × w.D) =>
        ConvexMeasureNs188.sumDef_528 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)
        fun o x => Q x o) T) := by
      convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
    exact h2.computable_eq_lem_10.computable_eq_lem_10
  have L1 : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
        ConvexMeasureNs188.sumDef_528 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o) =
      (w.combinatoricsGraphDef_32.core P).convexMeasureDef_4 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P h7) n A' fun o i =>
        ArtinGaloisNs2632 (h_step_hyp_46600 i.1 o) i.2 + φ' i (T o) (fun j => ArtinGaloisNs2632 (h_step_hyp_46600 j.1 o) j.2) fun x => Q' x o) := by
    rw [← AnalyticZeroFree.CombinatoricsGraphNs232.core_arithmetic_eq_of_prime_zmod_lem_4 w.combinatoricsGraphDef_32 P n e hA h_step_hyp_23032]
    exact h_ncard_lt_hyp (fun o i =>
        ArtinGaloisNs2632 (h_step_hyp_46600 i.1 o) i.2 + φ' i (T o) (fun j => ArtinGaloisNs2632 (h_step_hyp_46600 j.1 o) j.2) fun x => Q' x o)
  have L2 : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
        ConvexMeasureNs188.sumDef_528 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1) =
      (w.combinatoricsGraphDef_32.core P).convexMeasureDef_4 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P h7) n A' fun o i => ArtinGaloisNs2632 (h_step_hyp_46600 i.1 o) i.2) := by
    rw [← AnalyticZeroFree.CombinatoricsGraphNs232.core_arithmetic_eq_of_prime_zmod_lem_4 w.combinatoricsGraphDef_32 P n e hA h_step_hyp_21990]
    exact h_ncard_lt_hyp (fun o i => ArtinGaloisNs2632 (h_step_hyp_46600 i.1 o) i.2)
  rw [L1, L2]
  show dist (ideal_exists_lem (w.combinatoricsGraphDef_32.A.res P) MatrixLinearNs2220 ϱ _) _ ≤ _
  rw [← CoreArithmeticNs968.core_arithmetic_eq_lem_17368 (w.combinatoricsGraphDef_32.core P) h_sum_hyp_130 h_ne_zero_hyp_832 ϱ, (w.combinatoricsGraphDef_32.core P).convex_measure_eq_lem_1636.dist_eq]
  exact h_norm_lt_hyp_26.trans_eq (by norm_num)

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2666.ArtinGaloisNs218
