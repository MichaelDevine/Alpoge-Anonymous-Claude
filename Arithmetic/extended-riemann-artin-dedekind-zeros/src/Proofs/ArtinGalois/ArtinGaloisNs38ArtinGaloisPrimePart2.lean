module

public import Proofs.CoreArithmetic.ArtinGaloisNs38CoreArithmetic1372
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72
public import Proofs.CoreArithmetic.ArtinGaloisNs38ZmodExists14
public import Proofs.CombinatoricsGraph.ArtinGaloisNs38CombinatoricsGraphCard
public import Proofs.ConvexMeasure.AnalyticZeroFreeFieldConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs968CoreArithmeticEq

@[expose] public section

open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_prop_of_prime_card_lem_2 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} [NeZero ((P : ℕ) ^ n)]
    {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ] {S : ℝ} (hS : 100 ≤ S) {q₁ : ℕ} [NeZero q₁]
    (hq₁ : ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q₁)
    (hcard : (Fintype.card ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (X : Fin (r + 1) × ν → towerBound → convexMeasureDef_696 w.D q₁) {T : towerBound → Θ} (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o x => X x o) T))
    (hH : H (mvpoly_poly_eq_lem_28 (fun o x => X x o) T) ≤ S ^ 2) (B : Fin (r + 1) → WittSubspaceNs122)
    (hB : ∀ l, (B l).Is (mvpoly_poly_eq_lem_28 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o))
    (hoff : ∀ l, (B l).IsConvexMeasureLePred66 fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o) :
    ∃ (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n))
      (Q : Fin (r + 1) × ν → towerBound → w.D → Fin (q₁ / (P : ℕ) ^ n)),
      w.IsPrimeZmodPropPred2 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁) F (fun x => w.artinGaloisDef_1058 1 (X x)) ∧
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun o i => F i o) fun o x => Q x o) T) ∧
      ∀ (A : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, ConvexMeasureNs1910 n (A i)) →
      ∀ ϱ : ℝ≥0, (ϱ : ℝ) ≤ S → (∀ i, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ), A i 0 μ ≤ ϱ) →
      ∀ (u : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
        (φ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
          (Fin (r + 1) × ν → w.D → Fin (q₁ / (P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
        (∀ i t (Y Y' : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
          (R R' : Fin (r + 1) × ν → w.D → Fin (q₁ / (P : ℕ) ^ n)),
          (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → (∀ x, x.1 < i.1.1 → R x = R' x) → φ i t Y R = φ i t Y' R') →
        dist (coreArithmeticDef_1372 (w.A.res P) B ϱ (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n A fun i o =>
            (u i : ZMod ((P : ℕ) ^ n)) * F i o + φ i (T o) (fun j => F j o) fun x => Q x o))
          (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n A F) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
  classical
  haveI := (w.core P).dense
  set m : ℕ := (P : ℕ) ^ n with hm
  have h_le_hyp_13516 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ (by linarith)
  have matrix_linear_iff_lem_194 : m ≤ q₁ := by
    have h : (m : ℝ) ≤ q₁ := by
      calc (m : ℝ) = ((P : ℕ) : ℝ) ^ n := by simp [hm]
        _ ≤ ((P : ℕ) : ℝ) ^ n * S ^ 80 := le_mul_of_one_le_right (by positivity) h_le_hyp_13516
        _ ≤ q₁ := hq₁
    exact_mod_cast h
  obtain ⟨F₀, Q, h_eq_hyp_1298, hX⟩ := zmod_exists_lem_14 (ι := Fin (r + 1) × ν) (D := w.D) (m := m) matrix_linear_iff_lem_194 hU
  let mvpoly_poly_fld_6 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.prime_zmod_mem_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6) := w.bij_eq_of_prime_lem hP n
  let h_step_hyp_31594 : convexMeasureDef_696 w.D m ≃ ((L ≃ₐ[ℚ] L) → ZMod m) := Equiv.ofBijective _ hb
  refine ⟨fun i o => h_step_hyp_31594 (F₀ i.1 o) i.2, Q, ⟨?_, ?_⟩, ?_, ?_⟩
  · convert artin_galois_eq_of_bij_zmod_lem (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 hb h_eq_hyp_1298.computable_eq_lem_10.computable_eq_lem_10 using 1 <;> first | rfl | exact Subsingleton.elim _ _ | skip
  · intro α τ'
    have hrd : ∀ a, w.matrix_linear_exists_lem_470 P n a = w.prime_zmod_mem_fld P hP n a := fun a => by rw [CombinatoricsGraphNs232.matrix_linear_exists_lem_470, dif_pos hP]; rfl
    have hsub : ∀ o, h_step_hyp_31594 (F₀ α o) τ' ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (X α) o) →
        ∃ j : w.D, (((X α o j).val : ℕ) : ℤ) ≠ (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ) := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have h_step_hyp_23804 : F₀ α o = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        have h := congrArg (fun z : ℤ => (z : ZMod m)) (hc j)
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
          ZMod.natCast_zmod_val] at h
        rw [Int.cast_natCast]
        exact h.symm
      show euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F₀ α o) τ' = _
      rw [h_step_hyp_23804, hrd]
      simp only [euclidMatrixSumDef, mvpoly_poly_fld_6, CombinatoricsGraphNs232.artinGaloisDef_1058, AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc card_abs_prod_le_lem (fun o => h_step_hyp_31594 (F₀ α o) τ' ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (X α) o))
        ≤ card_abs_prod_le_lem (fun o => ∃ j : w.D, (((X α o j).val : ℕ) : ℤ) ≠
            (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ)) :=
          MeasureTheory.measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, card_abs_prod_le_lem (fun o => (((X α o j).val : ℕ) : ℤ) ≠
            (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ)) := ArtinGaloisNs1030.sum_exists_lem_184 _
      _ ≤ ∑ _j : w.D, (m : ℝ) / q₁ := Finset.sum_le_sum fun j _ => hX α j
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  · let IsArtinGaloisLtPred82 : (Fin (r + 1) × ν → convexMeasureDef_696 w.D m) ≃ ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod m) :=
      (Equiv.piCongrRight fun _ => h_step_hyp_31594).trans (Equiv.curry _ _ _).symm
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_eq_hyp_1298 ((IsArtinGaloisLtPred82.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  · intro A hA ϱ h_le_hyp_520 h_lt_hyp_82 u φ hφ
    have h_ncard_lt_hyp : ∀ E : towerBound → (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod m,
        w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n A (fun i o => E o i) = (w.combinatoricsGraphDef_32.core P).convexMeasureDef_4 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P h7) n A E) := by
      intro E
      simp only [AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem, AnalyticZeroFree.convex_measure_eq_lem_4208]
      congr 1
      funext i
      simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos h7]
    have hL : ∀ l : Fin (r + 1), Loc (mvpoly_poly_eq_lem_28 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o) :=
      fun l => hU.1.comp (fun z : (Fin (r + 1) × ν → convexMeasureDef_696 w.D q₁) × Θ =>
        (z.2, fun x : {x : Fin (r + 1) × ν // x.1 < l} => z.1 x.1))
    have e1 := h_ncard_lt_hyp fun o i =>
      (u i : ZMod m) * h_step_hyp_31594 (F₀ i.1 o) i.2 + φ i (T o) (fun j => h_step_hyp_31594 (F₀ j.1 o) j.2) fun x => Q x o
    have e2 := h_ncard_lt_hyp fun o i => h_step_hyp_31594 (F₀ i.1 o) i.2
    simp only [] at e1 e2 ⊢
    rw [e1, e2]
    erw [← CoreArithmeticNs968.core_arithmetic_eq_lem_18288 (w.combinatoricsGraphDef_32.core P) B hB hL, (w.combinatoricsGraphDef_32.core P).convex_measure_eq_lem_1636.dist_eq]
    exact combinatorics_graph_prop_of_card_zmod_lem_8 (w.combinatoricsGraphDef_32.sys P h7) hS hq₁ hcard X hU hH B hB hoff F₀ Q h_eq_hyp_1298 hX h_step_hyp_31594 A hA ϱ h_le_hyp_520 h_lt_hyp_82 u φ hφ

end ArtinDedekindLSeries.ArtinGaloisNs38
