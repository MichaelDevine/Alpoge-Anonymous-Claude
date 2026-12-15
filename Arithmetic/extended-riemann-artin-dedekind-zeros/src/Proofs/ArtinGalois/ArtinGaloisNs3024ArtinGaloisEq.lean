module

public import Proofs.ArtinGalois.ArtinGaloisNs2488ArtinGaloisExists
public import Proofs.ArtinGalois.QuantitativeAbsLeZmodPart2
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs3024
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_of_zmod_lem_48 {m q : ℕ} [NeZero m] {v₁ v₂ : ZMod m} {θ₁ θ₂ : Fin (q / m)}
    (h : ((v₁.val + m * (θ₁ : ℕ) : ℕ) : ZMod q) = ((v₂.val + m * (θ₂ : ℕ) : ℕ) : ZMod q)) :
    v₁ = v₂ ∧ θ₁ = θ₂ := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : ∀ (v : ZMod m) (θ : Fin (q / m)), v.val + m * (θ : ℕ) < q := fun v θ => by
    have core_arithmetic_eq_lem_15176 := ZMod.val_lt v
    have hθ : (θ : ℕ) + 1 ≤ q / m := θ.2
    calc v.val + m * (θ : ℕ) < m + m * (θ : ℕ) := by omega
      _ = m * ((θ : ℕ) + 1) := by ring
      _ ≤ m * (q / m) := Nat.mul_le_mul_left _ hθ
      _ ≤ q := Nat.mul_div_le q m
  have h2 := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt (hlt _ _), ZMod.val_cast_of_lt (hlt _ _)] at h2
  have hv1 := ZMod.val_lt v₁
  have matrix_linear_eq_lem_4296 := ZMod.val_lt v₂
  have e1 : v₁.val = v₂.val := by
    have h3 := congrArg (· % m) h2
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt matrix_linear_eq_lem_4296] at h3
    exact h3
  refine ⟨ZMod.val_injective _ e1, Fin.ext ?_⟩
  have h4 : m * (θ₁ : ℕ) = m * (θ₂ : ℕ) := by omega
  exact Nat.eq_of_mul_eq_mul_left hm0 h4

theorem sum_eq_lem_782 {D O : Type} [Fintype D] [DecidableEq D] [CommRing O] (b : Module.Basis D ℤ O)
    (c : D → ℤ) (j : D) : b.repr (∑ i, c i • b i) j = c j := by
  rw [← b.equivFun_symm_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]

open Classical in
theorem InjCardZmodStruct (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {n q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) (hm : (P : ℕ) ^ n ≤ q) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : DecidableEq Θ) (E : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n))
      (Q : towerBound → Θ) (dec : (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) × Θ → convexMeasureDef_696 w.D q),
      Function.Injective dec ∧ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o i => E i o) Q) ∧
        w.IsPrimeZmodPropPred2 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun _ => w.artinGaloisDef_1058 1 X) ∧
        card_abs_prod_le_lem (fun o => X o ≠ dec ((fun i => E i o), Q o)) ≤
          (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q := by
  set m := (P : ℕ) ^ n with h_step_hyp_22828
  let h_step_hyp_15692 : Unit → towerBound → convexMeasureDef_696 w.D q := fun _ => X
  have h_det_hyp_82 : MatrixLinearNs1134 fun o (α : Unit) => h_step_hyp_15692 α o :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.funUnique Unit (convexMeasureDef_696 w.D q)).symm
  obtain ⟨F, Q', h_eq_hyp_1298, -, h_step_hyp_23802⟩ := core_arithmetic_exists_lem_980 (m := m) (fun _ : Unit => w.matrix_linear_eq_of_mvpoly_poly_lem 1) (q := fun _ => q) h_det_hyp_82
    (Z := fun _ : towerBound => ()) (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.measurable_abs_eq_lem_2 ()) (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_eq_lem_6748 h_det_hyp_82.1)
    (fun _ => hm)
  let mvpoly_poly_fld_6 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.prime_zmod_mem_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6) := w.bij_eq_of_prime_lem hP n
  let CoreArithmeticNs1732 := Equiv.ofBijective _ hb
  have hinv : ∀ x, CoreArithmeticNs1732.symm (euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 x) = x := fun x => CoreArithmeticNs1732.symm_apply_apply x
  let G : (Unit → convexMeasureDef_696 w.D m × (w.D → Fin (q / m))) ≃
      ((Unit × (L ≃ₐ[ℚ] L) → ZMod m) × (w.D → Fin (q / m))) :=
    { toFun := fun f => (fun i => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (f ()).1 i.2, (f ()).2)
      invFun := fun g _ => (CoreArithmeticNs1732.symm fun τ => g.1 ((), τ), g.2)
      left_inv := fun f => by
        funext u
        cases u
        simp only [hinv]
      right_inv := fun g => by
        refine Prod.ext ?_ rfl
        funext i
        obtain ⟨u, τ⟩ := i
        cases u
        exact congrFun (CoreArithmeticNs1732.apply_symm_apply fun τ => g.1 ((), τ)) τ }
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o (i : Unit × (L ≃ₐ[ℚ] L)) => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F () o) i.2)
      fun o => Q' () o) :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_eq_hyp_1298 G
  have h_step_hyp_58940 : ∀ o, core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o) = core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (F () o) +
      (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.matrix_linear_eq_of_mvpoly_poly_lem 1 j →
      ∀ j, (((X o j).val : ℕ) : ℤ) = (((F () o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q' () o j : ℕ) : ℤ) := by
    intro o ho j
    have h1 := congrArg (fun x => (w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr x j) ho
    simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, artin_galois_eq_lem_6138, sum_eq_lem_782,
      smul_eq_mul] at h1
    exact h1
  have hrd : ∀ a, w.matrix_linear_exists_lem_470 P n a = w.prime_zmod_mem_fld P hP n a := fun a => by
    unfold CombinatoricsGraphNs232.matrix_linear_exists_lem_470
    split_ifs
    rfl
  refine ⟨w.D → Fin (q / m), inferInstance, inferInstance,
    fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F () o) i.2, fun o => Q' () o,
    fun p j => (((CoreArithmeticNs1732.symm fun τ => p.1 ((), τ)) j).val + m * ((p.2 j : Fin (q / m)) : ℕ) : ℕ),
    ?_, ?_, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · intro p₁ p₂ h12
    have hj : ∀ j, (CoreArithmeticNs1732.symm fun τ => p₁.1 ((), τ)) j = (CoreArithmeticNs1732.symm fun τ => p₂.1 ((), τ)) j ∧ p₁.2 j = p₂.2 j :=
      fun j => artin_galois_eq_of_zmod_lem_48 (congrFun h12 j)
    have h1 : (CoreArithmeticNs1732.symm fun τ => p₁.1 ((), τ)) = CoreArithmeticNs1732.symm fun τ => p₂.1 ((), τ) := funext fun j => (hj j).1
    have h_eq_hyp_8490 := CoreArithmeticNs1732.symm.injective h1
    refine Prod.ext (funext fun i => ?_) (funext fun j => (hj j).2)
    obtain ⟨u, τ⟩ := i
    cases u
    exact congrFun h_eq_hyp_8490 τ
  · convert h_step_hyp_18170 using 1
  · convert PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_18170 using 1
  · have hsub : ∀ o, euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F () o) τ' ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 X o) →
        core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o) ≠ core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.matrix_linear_eq_of_mvpoly_poly_lem 1 j := by
      intro o ho heq
      apply ho
      rw [hrd]
      show _ = (w.prime_zmod_mem_fld P hP n) (τ' • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o))
      rw [heq]
      change _ = mvpoly_poly_fld_6 τ' (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.matrix_linear_eq_of_mvpoly_poly_lem 1 j)
      rw [map_add, map_zsmul, zsmul_eq_mul]
      simp only [Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
      rw [sum_zmod_eq_lem_6]
      simp only [euclidMatrixSumDef, ZMod.natCast_zmod_val]
    exact (measureReal_mono fun o ho => hsub o ho).trans (h_step_hyp_23802 ())
  · have hsub : ∀ o, X o ≠ (fun j => ((((CoreArithmeticNs1732.symm fun τ => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F () o) τ) j).val +
        m * ((Q' () o j : Fin (q / m)) : ℕ) : ℕ) : ZMod q)) →
        core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o) ≠ core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.matrix_linear_eq_of_mvpoly_poly_lem 1 j := by
      intro o ho heq
      apply ho
      funext j
      have h1 := h_step_hyp_58940 o heq j
      have h2 : (X o j).val = (F () o j).val + m * (Q' () o j : ℕ) := by exact_mod_cast h1
      rw [show (CoreArithmeticNs1732.symm fun τ => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F () o) τ) = F () o from hinv _, ← h2,
        ZMod.natCast_zmod_val]
    exact (measureReal_mono fun o ho => hsub o ho).trans (h_step_hyp_23802 ())

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs3024
