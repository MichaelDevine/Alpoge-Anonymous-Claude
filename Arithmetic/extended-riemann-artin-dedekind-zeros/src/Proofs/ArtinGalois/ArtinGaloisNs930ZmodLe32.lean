module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ArtinGalois.ArtinGaloisNs38ArtinGaloisExists
public import Proofs.CombinatoricsGraph.FieldSumExists184
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyAbsLe1040
public import Proofs.ArtinGalois.QuantitativeArtinGalois706

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs382.ArtinGaloisNs930

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem zmod_le_lem_32 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono fun o ho => h o ho

theorem abs_le_lem_1824 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun o => A o ∨ B o) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem sum_exists_lem_126 {ι : Type} [Fintype ι] (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun o => ∃ i, A i o) ≤ ∑ i, card_abs_prod_le_lem (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold card_abs_prod_le_lem
  rw [e]
  exact measureReal_biUnion_finset_le _ _

theorem artin_galois_eq_of_zmod_lem_28 {O D T : Type} [CommRing O] [Fintype D] [Fintype T] {m : ℕ} (b : Module.Basis D ℤ O)
    (ρ : T → O →+* ZMod m) (x y : D → ZMod m) :
    euclidMatrixSumDef b ρ (x + y) = euclidMatrixSumDef b ρ x + euclidMatrixSumDef b ρ y := by
  funext τ
  simp only [euclidMatrixSumDef, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem artin_galois_eq_lem_1328 {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {n : ℕ}
    (x : convexMeasureDef_696 D n) (j : D) : b.repr (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 b x) j = ((x j).val : ℤ) := by
  unfold AnalyticZeroFree.Field.core_arithmetic_iff_lem_206
  rw [map_sum, Finsupp.finset_sum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem zmod_le_lem_8 {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O)
    {n : ℕ} [NeZero n] (x : convexMeasureDef_696 D n) : coreArithmeticDef_548 b (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 b x) ≤ n := by
  unfold coreArithmeticDef_548
  refine Finset.sup_le fun j _ => ?_
  rw [artin_galois_eq_lem_1328, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def rho (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (n : ℕ) :
    (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) :=
  fun τ' => (w.prime_zmod_mem_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')

theorem artin_galois_ne_of_prime_zmod_lem (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {n : ℕ} {σ : Type} {q : σ → ℕ}
    {Θ : σ → Type} {dec : (α : σ) → convexMeasureDef_696 w.D ((P : ℕ) ^ n) × Θ α → convexMeasureDef_696 w.D (q α)}
    (h_exists_hyp_268 : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : towerBound → (α : σ) → convexMeasureDef_696 w.D (q α)} {F : towerBound → σ → convexMeasureDef_696 w.D ((P : ℕ) ^ n)} {Q : towerBound → (α : σ) → Θ α}
    (α : σ) (τ' : L ≃ₐ[ℚ] L) :
    card_abs_prod_le_lem (fun o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (rho w P hP n) (F o α) τ' ≠ w.matrix_linear_exists_lem_470 P n (τ' • AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Z o α))) ≤
      card_abs_prod_le_lem (fun o => Z o α ≠ dec α (F o α, Q o α)) := by
  refine zmod_le_lem_32 fun o ho heq => ho ?_
  rw [heq, artin_galois_eq_of_prime_zmod_lem_46 w hP n _ (F o α) (h_exists_hyp_268 α (F o α) (Q o α)) τ']
  rfl

open Classical in
theorem convex_measure_prop_of_zmod_lem_174 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {n : ℕ} {σ : Type} [Fintype σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Θ witt_fld : σ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, Fintype (witt_fld α)] {dec : (α : σ) → convexMeasureDef_696 w.D ((P : ℕ) ^ n) × Θ α → convexMeasureDef_696 w.D (q α)}
    {matrix_linear_eq_zero_lem_1628 : (α : σ) → convexMeasureDef_696 w.D ((P : ℕ) ^ n) × witt_fld α → convexMeasureDef_696 w.D (q' α)}
    (h_exists_hyp_268 : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (h_step_hyp_51786 : ∀ α e θ j, (((matrix_linear_eq_zero_lem_1628 α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : towerBound → (α : σ) → convexMeasureDef_696 w.D (q α)} {X' : towerBound → (α : σ) → convexMeasureDef_696 w.D (q' α)}
    {F F' : towerBound → σ → convexMeasureDef_696 w.D ((P : ℕ) ^ n)} {Q : towerBound → (α : σ) → Θ α} {Q' : towerBound → (α : σ) → witt_fld α}
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F Q) (mvpoly_poly_eq_lem_28 F' Q'))) {t : ℝ}
    (IsConvexMeasureExistsPred82 : ∀ α, card_abs_prod_le_lem (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ t)
    (hX : ∀ α, card_abs_prod_le_lem (fun o => X' o α ≠ matrix_linear_eq_zero_lem_1628 α (F' o α, Q' o α)) ≤ t) :
    w.CombinatoricsGraphNs150 P n t (fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (rho w P hP n)
        (Sum.elim (fun α => F o α) (fun α => F' o α) i.1) i.2)
      (zmodZmodDef_186 w fun γ o => MatrixLinearNs30.absDef_132 Z X' γ o) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  obtain ⟨h_eq_hyp_1298, h_step_hyp_20852, hI⟩ := convex_measure_iff_lem_102.1 hU
  have hP2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F F') := convex_measure_iff_lem_102.2 ⟨CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_eq_hyp_1298, CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_20852,
    hI.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 F Q) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 F' Q')⟩
  let coreArithmeticDef_1016 : convexMeasureDef_696 w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.ofBijective _ (w.bij_eq_of_prime_lem hP n)
  let e : (σ → convexMeasureDef_696 w.D ((P : ℕ) ^ n)) × (σ → convexMeasureDef_696 w.D ((P : ℕ) ^ n)) ≃
      ((σ ⊕ σ) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    (Equiv.sumArrowEquivProdArrow σ σ _).symm.trans
      ((Equiv.arrowCongr (Equiv.refl _) coreArithmeticDef_1016).trans (Equiv.curry _ _ _).symm)
  refine ⟨?_, ?_⟩
  · convert CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hP2 e using 1
    funext o i
    rcases i with ⟨γ | γ, τ'⟩ <;> rfl
  · rintro ⟨γ | γ, τ'⟩
    · exact (artin_galois_ne_of_prime_zmod_lem w hP h_exists_hyp_268 (Q := Q) γ τ').trans (IsConvexMeasureExistsPred82 γ)
    · exact (artin_galois_ne_of_prime_zmod_lem w hP h_step_hyp_51786 (Q := Q') γ τ').trans (hX γ)

open Classical in
theorem artin_galois_prop_of_prime_zmod_lem_30 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {n : ℕ} {σ : Type} [Fintype σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Θ witt_fld : σ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, Fintype (witt_fld α)] {dec : (α : σ) → convexMeasureDef_696 w.D ((P : ℕ) ^ n) × Θ α → convexMeasureDef_696 w.D (q α)}
    {matrix_linear_eq_zero_lem_1628 : (α : σ) → convexMeasureDef_696 w.D ((P : ℕ) ^ n) × witt_fld α → convexMeasureDef_696 w.D (q' α)}
    (h_exists_hyp_268 : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (h_step_hyp_51786 : ∀ α e θ j, (((matrix_linear_eq_zero_lem_1628 α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : towerBound → (α : σ) → convexMeasureDef_696 w.D (q α)} {X' : towerBound → (α : σ) → convexMeasureDef_696 w.D (q' α)} (h_eq_hyp_4346 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X'))
    {F F' : towerBound → σ → convexMeasureDef_696 w.D ((P : ℕ) ^ n)} {Q : towerBound → (α : σ) → Θ α} {Q' : towerBound → (α : σ) → witt_fld α}
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F Q) (mvpoly_poly_eq_lem_28 F' Q'))) {s s' : σ → ℝ}
    (IsConvexMeasureExistsPred82 : ∀ α, card_abs_prod_le_lem (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ s α)
    (hX : ∀ α, card_abs_prod_le_lem (fun o => X' o α ≠ matrix_linear_eq_zero_lem_1628 α (F' o α, Q' o α)) ≤ s' α) :
    (MatrixLinearNs1134 fun o (i : σ × (L ≃ₐ[ℚ] L)) => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (rho w P hP n) (F o i.1) i.2 +
        euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (rho w P hP n) (F' o i.1) i.2) ∧
      ∀ α τ', card_abs_prod_le_lem (fun o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (rho w P hP n) (F o α) τ' +
          euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (rho w P hP n) (F' o α) τ' ≠
            w.matrix_linear_exists_lem_470 P n (τ' • AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Z o α) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X' o α))))) ≤
        s α + s' α + (Fintype.card w.D : ℝ) * q' α / q α := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  obtain ⟨h_eq_hyp_1298, h_step_hyp_20852, hI⟩ := convex_measure_iff_lem_102.1 hU
  have h_finite_hyp_74 : Indep F' F :=
    (hI.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 F Q) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 F' Q')).symm
  have hsum : MatrixLinearNs1134 fun o α => F o α + F' o α := by
    convert (Indep.wittSubspaceDef_454 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_20852) h_finite_hyp_74 fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  refine ⟨?_, fun α τ' => ?_⟩
  · let coreArithmeticDef_1016 : convexMeasureDef_696 w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      Equiv.ofBijective _ (w.bij_eq_of_prime_lem hP n)
    let e : (σ → convexMeasureDef_696 w.D ((P : ℕ) ^ n)) ≃ (σ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      (Equiv.arrowCongr (Equiv.refl σ) coreArithmeticDef_1016).trans (Equiv.curry _ _ _).symm
    convert CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hsum e using 1
    funext o i
    exact (congrFun (artin_galois_eq_of_zmod_lem_28 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (rho w P hP n) (F o i.1) (F' o i.1)) i.2).symm
  obtain ⟨h_diff_hyp, -, h_step_hyp_3226⟩ := convex_measure_iff_lem_102.1 h_eq_hyp_4346
  have h_step_hyp_42240 : MatrixLinearNs1134 fun o => Z o α := ((convex_measure_iff_lem_316 (E := fun α o => Z o α)).1 h_diff_hyp).1 α
  have h_step_hyp_26658 : Indep (fun o => Z o α) (fun o => AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X' o α)) :=
    h_step_hyp_3226.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := card_ne_lem_10 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) h_step_hyp_42240 h_step_hyp_26658 (B := q' α) fun o => zmod_le_lem_8 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X' o α)
  have key : ∀ o, Z o α = dec α (F o α, Q o α) → X' o α = matrix_linear_eq_zero_lem_1628 α (F' o α, Q' o α) →
      AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Z o α) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X' o α))) =
        AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Z o α) + AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X' o α) →
      euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (rho w P hP n) (F o α) τ' + euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (rho w P hP n) (F' o α) τ' =
        w.matrix_linear_exists_lem_470 P n (τ' • AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Z o α) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X' o α)))) := by
    intro o h1 h2 h3
    rw [h3, smul_add, map_add, h1, h2, artin_galois_eq_of_prime_zmod_lem_46 w hP n _ (F o α) (h_exists_hyp_268 α _ _) τ',
      artin_galois_eq_of_prime_zmod_lem_46 w hP n _ (F' o α) (h_step_hyp_51786 α _ _) τ']
    rfl
  calc _ ≤ card_abs_prod_le_lem (fun o => (Z o α ≠ dec α (F o α, Q o α) ∨ X' o α ≠ matrix_linear_eq_zero_lem_1628 α (F' o α, Q' o α)) ∨
          AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Z o α) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X' o α))) ≠
            AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Z o α) + AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X' o α)) :=
        zmod_le_lem_32 fun o ho => by
          by_contra hc
          push_neg at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := abs_le_lem_1824 _ _
    _ ≤ _ := add_le_add (abs_le_lem_1824 _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (IsConvexMeasureExistsPred82 α) (hX α)) hw

theorem log_card_le_of_zmod_lem {K : Type} [Field K] (W : ConvexMeasureNs210 K) {O D T : Type} [CommRing O] [Fintype D]
    [DecidableEq D] [Fintype T] {m : ℕ} [NeZero m] (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m)
    (hR : Function.Injective (euclidMatrixSumDef b ρ)) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {Θ : σ → Type} [∀ α, Fintype (Θ α)] {Z : towerBound → (α : σ) → convexMeasureDef_696 D (q α)} (h_step_hyp_21332 : MatrixLinearNs1134 Z)
    {dec : (α : σ) → convexMeasureDef_696 D m × Θ α → convexMeasureDef_696 D (q α)} (hinj : ∀ α, Function.Injective (dec α))
    {F : towerBound → σ → convexMeasureDef_696 D m} {Q : towerBound → (α : σ) → Θ α} (h_eq_hyp_1298 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F Q)) {s : σ → ℝ}
    (IsConvexMeasureExistsPred82 : ∀ α, card_abs_prod_le_lem (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ s α) (h₁ : ∑ α, s α ≤ 1) :
    dist (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun o (i : σ × T) => euclidMatrixSumDef b ρ (F o i.1) i.2) Q)) ≤
      2 * artinGaloisDef_72 (∑ α, s α) (Real.log (Fintype.card ((α : σ) → convexMeasureDef_696 D (q α)))) := by
  have val_fld_5684 : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun o (i : σ × T) => euclidMatrixSumDef b ρ (F o i.1) i.2) Q) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F Q) := by
    refine convex_measure_eq_lem_5488 (fun a c e => ?_) (fun a c e => ?_)
    · have e1 : F a = F c := congrArg Prod.fst e
      have e2 : Q a = Q c := congrArg Prod.snd e
      show (fun i : σ × T => euclidMatrixSumDef b ρ (F a i.1) i.2, Q a) = (fun i : σ × T => euclidMatrixSumDef b ρ (F c i.1) i.2, Q c)
      rw [e1, e2]
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Prod.ext (funext fun α => hR (funext fun τ => ?_)) e2
      exact congrFun e1 (α, τ)
  set G : towerBound → (α : σ) → convexMeasureDef_696 D (q α) := fun o α => dec α (F o α, Q o α) with hG
  have det_exists_lem_30 : Setoid.ker (mvpoly_poly_eq_lem_28 F Q) = Setoid.ker G := by
    ext a c
    show (F a, Q a) = (F c, Q c) ↔ G a = G c
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' : ∀ α, (F a α, Q a α) = (F c α, Q c α) := fun α => hinj α (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (Prod.mk.inj (e' α)).1, funext fun α => (Prod.mk.inj (e' α)).2⟩
  have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F Q) = IsMvpolyPolyIdealEqZeroPred12 W G := by unfold IsMvpolyPolyIdealEqZeroPred12; rw [det_exists_lem_30]
  rw [val_fld_5684, h_step_hyp_45158]
  have h_eq_hyp_4060 : Loc G := h_eq_hyp_1298.1.comp fun x : (σ → convexMeasureDef_696 D m) × ((α : σ) → Θ α) => fun α => dec α (x.1 α, x.2 α)
  have hr : ∀ Y : towerBound → (α : σ) → convexMeasureDef_696 D (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → convexMeasureDef_696 D (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, s α := Finset.sum_nonneg fun α _ => (measureReal_nonneg).trans (IsConvexMeasureExistsPred82 α)
  refine log_le_of_ncard_lem W h_step_hyp_21332.1 h_eq_hyp_4060 (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (zmod_le_lem_32 (B := fun o => ∃ α, Z o α ≠ dec α (F o α, Q o α)) fun o ho => ?_)
    ((sum_exists_lem_126 _).trans (Finset.sum_le_sum fun α _ => IsConvexMeasureExistsPred82 α))
  by_contra hc
  push_neg at hc
  exact ho (funext fun α => hc α)

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs382.ArtinGaloisNs930
