module
public import Proofs.ArtinGalois.ArtinGaloisNs38PrimeZmod52
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.CoreArithmetic.ArtinGaloisNs38MatrixZmodEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs620ConvexMeasure402
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1474.ArtinGaloisNs2474

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

theorem artin_galois_eq_lem_8426 {R : Type} [CommRing R] {r : ℕ} (a b : R) (v : Fin (r + 1) → R) :
    ConvexMeasureNs188.sumDef_528 a (fun i => ConvexMeasureNs188.sumDef_528 b v i) = ConvexMeasureNs188.sumDef_528 (a + b) v := by
  show (ConvexMeasureNs188.matrixDef_820 r a).mulVec ((ConvexMeasureNs188.matrixDef_820 r b).mulVec v) = (ConvexMeasureNs188.matrixDef_820 r (a + b)).mulVec v
  rw [Matrix.mulVec_mulVec, ConvexMeasureNs188.matrix_eq_lem_2174]

theorem matrix_abs_ne_zero_lem {R : Type} [CommRing R] {r : ℕ} (v : Fin (r + 1) → R) : ConvexMeasureNs188.sumDef_528 0 v = v := by
  rw [ConvexMeasureNs188.sumDef_528, ConvexMeasureNs188.matrix_ne_lem_16, Matrix.one_mulVec]

theorem sum_lt_of_matrix_lem {R : Type} [CommRing R] {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hM : ∀ i j, i < j → M i j = 0) (F c : Fin (r + 1) → R) (i : Fin (r + 1)) :
    M.mulVec (F + c) i = M i i * F i + ((∑ j, if j < i then M i j * F j else 0) + ∑ j, M i j * c j) := by
  have key : ∀ j, M i j * F j = (if j < i then M i j * F j else 0) + if i = j then M i j * F j else 0 := by
    intro j
    rcases lt_trichotomy j i with h | rfl | h
    · simp [h, h.ne']
    · simp
    · simp [hM i j h, not_lt.mpr h.le, h.ne]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  ring

def artinGaloisDef_542 (r : ℕ) (ν Λ : Type) : (Fin (r + 1) × ν) × Λ ≃ (ν × Λ) × Fin (r + 1) where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun b := ((b.2, b.1.1), b.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def artinGaloisDef_520 (r : ℕ) (ν Λ : Type) : (ν × Fin (r + 1)) × Λ ≃ (ν × Λ) × Fin (r + 1) where
  toFun y := ((y.1.1, y.2), y.1.2)
  invFun b := ((b.1.1, b.2), b.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem artin_galois_eq_of_matrix_det_lem_20 {R : Type} [CommRing R] [Fintype R] {r : ℕ} {σ σ' B : Type} [Fintype σ] [Fintype σ']
    [DecidableEq σ] [DecidableEq σ'] (e : σ ≃ B × Fin (r + 1)) (e' : σ' ≃ B × Fin (r + 1))
    (N : B → Matrix (Fin (r + 1)) (Fin (r + 1)) R) (hN : ∀ b, IsUnit (N b).det) {G : towerBound → σ → R}
    (hG : MatrixLinearNs1134 G) :
    MatrixLinearNs1134 fun ω (y : σ') => (N (e' y).1).mulVec (fun i => G ω (e.symm ((e' y).1, i))) (e' y).2 := by
  let f : (σ → R) →+ (σ' → R) :=
    { toFun := fun g y => (N (e' y).1).mulVec (fun i => g (e.symm ((e' y).1, i))) (e' y).2
      map_zero' := by
        funext y
        change (N (e' y).1).mulVec (0 : Fin (r + 1) → R) (e' y).2 = 0
        rw [Matrix.mulVec_zero]
        rfl
      map_add' := fun g g' => by
        funext y
        change (N (e' y).1).mulVec ((fun i => g (e.symm ((e' y).1, i))) + fun i => g' (e.symm ((e' y).1, i)))
          (e' y).2 = _
        rw [Matrix.mulVec_add]
        rfl }
  have hf : Function.Surjective f := fun g => by
    refine ⟨fun x => ((N (e x).1)⁻¹.mulVec fun i => g (e'.symm ((e x).1, i))) (e x).2, ?_⟩
    funext y
    change (N (e' y).1).mulVec (fun i => ((N (e (e.symm ((e' y).1, i))).1)⁻¹.mulVec
      fun k => g (e'.symm ((e (e.symm ((e' y).1, i))).1, k))) (e (e.symm ((e' y).1, i))).2) (e' y).2 = g y
    simp only [Equiv.apply_symm_apply]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hN _), Matrix.one_mulVec]
    simp
  exact hG.comp (convex_measure_prop_of_surj_lem_8 f hf)

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

theorem matrix_zmod_eq_zero_lem_10 (S : WittSubspaceNs1120 D) {n r : ℕ} {a : ConvexMeasureNs188.AbsAbsStruct r} (ha : ConvexMeasureNs188.IsConvexMeasureEqPred56 n a) (hf : ConvexMeasureNs188.ConvexMeasureNs1216 p a)
    (t : ZMod (p ^ n)) (ht : IsUnit t) {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), (∀ i j, i < j → M i j = 0) ∧
      (∀ i, IsUnit (M i i)) ∧
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => ConvexMeasureNs188.sumDef_528 t (Z ω)) =
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (a ∘ Fin.rev) fun ω => M.mulVec (Z ω) := by
  obtain ⟨T, val_fld_2864, val_fld_5822, hT⟩ := matrix_zmod_eq_zero_lem_12 S ha hf (s := ((t.val : ℕ) : ℤ)) (s' := 0) (by simpa using ht) IsConvexMeasureExistsPred82
  refine ⟨T, val_fld_2864, val_fld_5822, ?_⟩
  simp only [ConvexMeasureNs188.zmodZmodDef_46, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_zero, matrix_abs_ne_zero_lem] at hT
  exact hT

theorem artin_galois_eq_of_zmod_lem_8 (S : WittSubspaceNs1120 D) {n r : ℕ} {σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B]
    (e : σ ≃ B × Fin (r + 1)) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ x, AnalyticZeroFree.ConvexMeasureNs1910 n (a x))
    {E : towerBound → σ → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a E = core_arithmetic_prop_lem_1546 Finset.univ fun b =>
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun i => a (e.symm (b, i))) fun ω i => E ω (e.symm (b, i)) := by
  obtain ⟨ℒ, hfl, hmem, -, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (n := n) (E := fun x ω => E ω x) hE
  unfold AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
  rw [← Finset.map_univ_equiv e.symm, CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 hfl, ← Finset.univ_product_univ,
    AnalyticZeroFree.Cone.ConvexMeasureNs620.convex_measure_eq_lem_6858 hfl]
  all_goals first
    | rfl
    | (intro q; exact hmem _ _ (AnalyticZeroFree.Cone.abs_mem_lem_258 _ (ha _)))
    | (intro q _; exact hmem _ _ (AnalyticZeroFree.Cone.abs_mem_lem_258 _ (ha _)))

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1474.ArtinGaloisNs2474

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1474

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinGaloisNs2474

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_prop_of_prime_zmod_lem_26 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} {ν Θ : Type} [Fintype ν]
    [DecidableEq ν] [Fintype Θ] (A : ν → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ κ, ConvexMeasureNs188.IsConvexMeasureEqPred56 n (A κ))
    (h_eq_hyp_7536 : ∀ κ, ConvexMeasureNs188.ConvexMeasureNs1216 (P : ℕ) (A κ)) (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (τ : L ≃ₐ[ℚ] L)
    (hs : ∀ τ', τ' ≠ τ → IsUnit (s τ - s τ'))
    (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)) (T : towerBound → Θ)
    (ψ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n))
    (h_le_hyp_9538 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o i => F i o) T)) :
    ∃ (u : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
      (φ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
        ZMod ((P : ℕ) ^ n)),
      (∀ i t (Y Y' : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
        (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') ∧
      primeZmodDef_52 w P n A (fun _ => s τ)
          (fun y o => ConvexMeasureNs188.sumDef_528 (-s y.2) (fun i => F ((i, y.1.1), y.2) o + ψ ((i, y.1.1), y.2) (T o)) y.1.2) =
        w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun x => A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1))
          (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F x o + φ x (T o) fun j => F j o) := by
  classical
  haveI := (w.combinatoricsGraphDef_32.core P).dense
  obtain ⟨G, h_step_hyp_17858⟩ : ∃ G : towerBound → (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n),
      G = fun o j => F j o + ψ j (T o) := ⟨_, rfl⟩
  have hG : MatrixLinearNs1134 G := by
    obtain ⟨hF, -, h_step_hyp_26658⟩ := convex_measure_iff_lem_102.mp h_le_hyp_9538
    have h := (Indep.wittSubspaceDef_454 hF h_step_hyp_26658 fun t => Equiv.addRight fun j => ψ j t).1
    have e : (fun ω => (Equiv.addRight fun j => ψ j (T ω)) fun i => F i ω) = G := by
      funext ω j
      simp [h_step_hyp_17858]
    exact (congrArg MatrixLinearNs1134 e).mp h
  have h_eq_hyp_4536 : ∀ b : ν × (L ≃ₐ[ℚ] L), ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod ((P : ℕ) ^ n)),
      (∀ i j, i < j → M i j = 0) ∧ (∀ i, IsUnit (M i i)) ∧
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P h7) n (A b.1) (fun ω => ConvexMeasureNs188.sumDef_528 (s τ - s b.2) fun i => G ω ((i, b.1), b.2)) =
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P h7) n (fun i => A b.1 (if b.2 = τ then i else Fin.rev i))
          fun ω => M.mulVec fun i => G ω ((i, b.1), b.2) := by
    intro b
    have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω (i : Fin (r + 1)) => G ω ((i, b.1), b.2) := by
      let f : ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →+ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
        { toFun := fun g i => g ((i, b.1), b.2), map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hf : Function.Surjective f := fun g => ⟨fun j => g j.1.1, rfl⟩
      exact hG.comp (convex_measure_prop_of_surj_lem_8 f hf)
    by_cases hb : b.2 = τ
    · refine ⟨1, fun i j hij => Matrix.one_apply_ne hij.ne, fun i => by simp, ?_⟩
      simp only [hb, sub_self, ↓reduceIte, matrix_abs_ne_zero_lem, Matrix.one_mulVec]
    · obtain ⟨M, h0, h1, hM⟩ := matrix_zmod_eq_zero_lem_10 (w.combinatoricsGraphDef_32.sys P h7) (hA b.1) (h_eq_hyp_7536 b.1) (s τ - s b.2) (hs b.2 hb) IsConvexMeasureExistsPred82
      refine ⟨M, h0, h1, ?_⟩
      simpa only [hb, ↓reduceIte, Function.comp_def] using hM
  choose M prop_fld_1538 hM1 h_step_hyp_49394 using h_eq_hyp_4536
  have h_det_prod_eq_hyp : ∀ b, IsUnit (M b).det := fun b => by
    rw [Matrix.det_of_isLowerTriangular _ fun ⦃i j⦄ hij => prop_fld_1538 b i j hij]
    exact IsUnit.prod_univ_iff.mpr (hM1 b)
  have artin_galois_le_lem_3434 : ∀ ω (x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)),
      (M (artinGaloisDef_542 r ν _ x).1).mulVec (fun i => G ω ((artinGaloisDef_542 r ν _).symm ((artinGaloisDef_542 r ν _ x).1, i)))
          (artinGaloisDef_542 r ν _ x).2 =
        ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x ω +
          ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) ω else 0) +
            ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T ω)) := by
    rintro ω ⟨⟨i, κ⟩, τ'⟩
    have h_eq_hyp_696 : (fun i' => G ω ((i', κ), τ')) = (fun i' => F ((i', κ), τ') ω) + fun i' => ψ ((i', κ), τ') (T ω) := by
      funext i'
      simp [h_step_hyp_17858]
    show (M (κ, τ')).mulVec (fun i' => G ω ((i', κ), τ')) i =
      ((hM1 (κ, τ') i).unit : ZMod ((P : ℕ) ^ n)) * F ((i, κ), τ') ω +
        ((∑ j, if j < i then M (κ, τ') i j * F ((j, κ), τ') ω else 0) + ∑ j, M (κ, τ') i j * ψ ((j, κ), τ') (T ω))
    rw [h_eq_hyp_696, sum_lt_of_matrix_lem _ (prop_fld_1538 _), IsUnit.unit_spec]
  have hV : MatrixLinearNs1134 fun o (y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      ConvexMeasureNs188.sumDef_528 (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2 :=
    artin_galois_eq_of_matrix_det_lem_20 (artinGaloisDef_542 r ν _) (artinGaloisDef_520 r ν _) (fun b => ConvexMeasureNs188.matrixDef_820 r (s τ - s b.2))
      (fun b => Matrix.isUnit_det_of_right_inverse (B := ConvexMeasureNs188.matrixDef_820 r (-(s τ - s b.2)))
        (by rw [ConvexMeasureNs188.matrix_eq_lem_2174, add_neg_cancel, ConvexMeasureNs188.matrix_ne_lem_16])) hG
  have hW : MatrixLinearNs1134 fun o (x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)) =>
      ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x o +
        ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) o else 0) +
          ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T o)) :=
    (congrArg MatrixLinearNs1134 (funext fun o => funext fun x => artin_galois_le_lem_3434 o x)).mp
      (artin_galois_eq_of_matrix_det_lem_20 (artinGaloisDef_542 r ν _) (artinGaloisDef_542 r ν _) M h_det_prod_eq_hyp hG)
  have key : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P h7) n (fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2)
        (fun o y => ConvexMeasureNs188.sumDef_528 (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2) =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P h7) n
        (fun x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) => A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1))
        (fun o x => ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x o +
          ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) o else 0) +
            ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T o))) := by
    rw [artin_galois_eq_of_zmod_lem_8 (a := fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2) _ (artinGaloisDef_520 r ν _)
        (fun y => hA y.1.1 y.1.2) hV,
      artin_galois_eq_of_zmod_lem_8 (a := fun x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) =>
        A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1)) _ (artinGaloisDef_542 r ν _) (fun x => hA _ _) hW]
    congr 1
    funext ⟨κ, τ'⟩
    refine (h_step_hyp_49394 (κ, τ')).trans
      (congrArg (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P h7) n _) (funext fun ω => funext fun i => ?_))
    exact artin_galois_le_lem_3434 ω ((i, κ), τ')
  refine ⟨fun x => (hM1 (x.1.2, x.2) x.1.1).unit, fun x t Y =>
    (∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * Y ((j, x.1.2), x.2) else 0) +
      ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) t, ?_, ?_⟩
  · intro x t Y Y' hY
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
    split_ifs with hj
    · rw [hY ((j, x.1.2), x.2) hj]
    · rfl
  · have e1 : primeZmodDef_52 w P n A (fun _ => s τ)
        (fun y o => ConvexMeasureNs188.sumDef_528 (-s y.2) (fun i => F ((i, y.1.1), y.2) o + ψ ((i, y.1.1), y.2) (T o)) y.1.2) =
        (w.combinatoricsGraphDef_32.core P).convexMeasureDef_4 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P h7) n
          (fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2)
          fun o y => ConvexMeasureNs188.sumDef_528 (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2) := by
      unfold primeZmodDef_52
      rw [AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_zmod_lem_160 w.combinatoricsGraphDef_32 P h7]
      congr 2
      funext o y
      rw [h_step_hyp_17858, sub_eq_add_neg, ← artin_galois_eq_lem_8426]
    rw [e1, AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_zmod_lem_160 w.combinatoricsGraphDef_32 P h7]
    exact congrArg _ key

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1474
