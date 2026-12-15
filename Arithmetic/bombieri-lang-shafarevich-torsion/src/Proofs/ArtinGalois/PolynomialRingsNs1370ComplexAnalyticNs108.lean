import Proofs.PolynomialRings.PolynomialRingsNs1370ArtinGaloisNs2300
import Proofs.PolynomialRings.PolynomialRingsNs1370NatDegExists
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs3042 (affineHeight WittSubspaceNs70 valDef_34 Over)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262)
noncomputable section
variable {ι ι' τ τ' : Type}

section
variable [Fintype ι] [Fintype ι'] {D : ℕ → ℕ} {w : ℕ → ℝ}
def ComplexAnalyticNs108 (D : ℕ → ℕ) (w : ℕ → ℝ) (x : ι → Q) : Prop := ∃ c : ℕ, ∀ᶠ n in convexMeasureDef_686, affineHeight (suppCoeffDef n x) ≤ c * (D n : ℝ) ^ c * w n
def MatrixLinearProductsNs (D : ℕ → ℕ) (w : ℕ → ℝ) : Prop := ∀ᶠ n in convexMeasureDef_686, 1 ≤ D n ∧ 1 ≤ w n
theorem artin_galois_le_lem_500 {D w : ℝ} (h : 1 ≤ D) (h' : 0 ≤ w) (a b : ℕ) :
    a * D ^ a * w + b * D ^ b * w ≤ (a + b : ℕ) * D ^ (a + b) * w := by
  rw [Nat.cast_add, add_mul, add_mul]
  gcongr <;> omega
theorem artin_galois_iff_lem_176 {a : Q} : MatrixLinearNs796 D w a ↔ ComplexAnalyticNs108 D w ![1, a] := exists_congr fun _ => eventually_congr
  ((polynomial_rings_eventually_lem_12 (K := ArtinGaloisStruct462)).mono fun n h => by rw [show suppCoeffDef n ![1, a] = ![1, IsMvpolyPolyCoeffEventuallyPred a n] by ext i; fin_cases i; exacts [h, rfl]])
theorem ComplexAnalyticNs108.artin_galois_prop_of_val_lem (p : MatrixLinearProductsNs D w) {x : ι → Q} {z : ι' → Q} (h : ComplexAnalyticNs108 D w x) {g : Q} (matrixLinearDef_936 : g ≠ 0)
    (v : ∀ O : ValuationSubring Q, Over ArtinGaloisStruct462 O → ∀ i, O.valuation (g * z i) ≤ valDef_34 O x) : ComplexAnalyticNs108 D w z := by
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, .of_forall fun n => (ArtinGaloisNs3042.log_height_abs_eq_zero_lem_2 (IsMvpolyPolyCoeffEventuallyPred 0 n)).trans_le (by simp)⟩
  obtain ⟨c, h⟩ := h
  obtain ⟨C, e⟩ := matrix_linear_eq_of_mvpoly_poly_lem_4.artin_galois_eventually_of_val_lem_2 z x z0 1 1 matrixLinearDef_936 fun O o => by
    rw [pow_one, pow_one, ← ArtinGaloisNs3042.CoreArithmeticNs3364.val_eventually_lem_6]
    exact Finset.sup_le fun i _ => v O o i
  obtain ⟨b, hb⟩ := exists_nat_ge C
  refine ⟨c + b, ?_⟩
  filter_upwards [h, e, p] with n h e p
  have d1 : (1 : ℝ) ≤ D n := Nat.one_le_cast.2 p.1
  have := artin_galois_le_lem_500 d1 (zero_le_one.trans p.2) c b
  have : (b : ℝ) * 1 * 1 ≤ b * D n ^ b * w n := by gcongr; exacts [one_le_pow₀ d1, p.2]
  rw [Nat.cast_one, one_mul, one_mul] at e
  exact le_trans e (by change affineHeight (suppCoeffDef n x) + C ≤ _; linarith)
theorem ComplexAnalyticNs108.mul (p : MatrixLinearProductsNs D w) {x : ι → Q} {y : ι' → Q} (h : ComplexAnalyticNs108 D w x) (h' : ComplexAnalyticNs108 D w y) (x0 : x ≠ 0) (sumDef_200 : y ≠ 0) :
    ComplexAnalyticNs108 D w fun i : ι × ι' => x i.1 * y i.2 := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, h'⟩ := h'
  refine ⟨a + b, ?_⟩
  filter_upwards [h, h', p, abelian_heights_ne_zero_lem_360 x0, abelian_heights_ne_zero_lem_360 sumDef_200, eventually_all.2 fun i : ι × ι' => polynomial_rings_eventually_lem_20 (x i.1) (y i.2)] with n h h' p u v e
  exact ((congrArg affineHeight (_root_.funext e)).trans (ArtinGaloisNs3042.witt_subspace_eq_lem_3026 u v)).trans_le
    ((add_le_add h h').trans (artin_galois_le_lem_500 (Nat.one_le_cast.2 p.1) (zero_le_one.trans p.2) a b))
theorem val_le_lem_44 (O : ValuationSubring Q) {x : ι → Q} {a : Q} (h : ∃ i, x i = a) : O.valuation a ≤ valDef_34 O x :=
  h.elim fun i e => e ▸ Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
theorem ComplexAnalyticNs108.core_arithmetic_eq_lem_300 (p : MatrixLinearProductsNs D w) {x : ι → Q} (h : ComplexAnalyticNs108 D w x) (i j : ι) : MatrixLinearNs796 D w (x i / x j) := by
  rcases eq_or_ne (x j) 0 with e | e
  · exact artin_galois_iff_lem_176.2 (ComplexAnalyticNs108.artin_galois_prop_of_val_lem p (x := fun _ : Unit => 1) ⟨0, .of_forall fun n => (ArtinGaloisNs3042.log_height_abs_eq_zero_lem_2 (IsMvpolyPolyCoeffEventuallyPred 1 n)).trans_le (by simp)⟩
      one_ne_zero fun O _ l => by fin_cases l <;> simp [e, valDef_34])
  · exact artin_galois_iff_lem_176.2 (h.artin_galois_prop_of_val_lem p e fun O _ l => by
      fin_cases l
      exacts [val_le_lem_44 O ⟨j, (mul_one _).symm⟩, val_le_lem_44 O ⟨i, (mul_div_cancel₀ _ e).symm⟩])
theorem ArtinGaloisStruct498 (p : MatrixLinearProductsNs D w) (s : Finset Q) (h : ∀ a ∈ s, MatrixLinearNs796 D w a) : ∃ (ι : Type) (_ : Fintype ι) (x : ι → Q),
    ComplexAnalyticNs108 D w x ∧ (∃ i, x i = 1) ∧ ∀ a ∈ s, ∃ i, x i = a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, fun _ => 1, ⟨0, .of_forall fun n => (ArtinGaloisNs3042.log_height_abs_eq_zero_lem_2 (IsMvpolyPolyCoeffEventuallyPred 1 n)).trans_le (by simp)⟩,
      ⟨(), rfl⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨ι, _, x, a1, ⟨i, a2⟩, a3⟩ := ih fun b e => h b (Finset.mem_insert_of_mem e)
    exact ⟨_, inferInstance, _, a1.mul p (artin_galois_iff_lem_176.1 (h a (Finset.mem_insert_self _ _)))
      (Function.ne_iff.2 ⟨i, a2.trans_ne one_ne_zero⟩) (Function.ne_iff.2 ⟨0, one_ne_zero⟩), ⟨(i, 0), by simp [a2]⟩,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨(i, 1), by simp [a2]⟩, fun b e => (a3 b e).elim fun l q => ⟨(l, 0), by simp [q]⟩⟩⟩
theorem artin_galois_iff_lem_428 (p : MatrixLinearProductsNs D w) {a : Q} : a ∈ coreArithmeticDef_20 D w ↔ MatrixLinearNs796 D w a := by
  refine ⟨fun h => ?_, fun h => Subfield.subset_closure h⟩
  have n0 : ∀ a : Q, ![1, a] ≠ 0 := fun a => Function.ne_iff.2 ⟨0, one_ne_zero⟩
  induction h using Subfield.closure_induction with
  | mem _ h => exact h
  | one => simpa using (ComplexAnalyticNs108.core_arithmetic_eq_lem_300 p (x := fun _ : Unit => 1) ⟨0, .of_forall fun n =>
      (ArtinGaloisNs3042.log_height_abs_eq_zero_lem_2 (IsMvpolyPolyCoeffEventuallyPred 1 n)).trans_le (by simp)⟩ () ())
  | add a b _ _ h h' => exact artin_galois_iff_lem_176.2 (((artin_galois_iff_lem_176.1 h).mul p (artin_galois_iff_lem_176.1 h') (n0 _) (n0 _)).artin_galois_prop_of_val_lem p one_ne_zero fun O _ l => by
      fin_cases l
      exacts [val_le_lem_44 O ⟨(0, 0), rfl⟩, (congrArg _ (one_mul _)).trans_le
        (O.valuation.map_add_le (val_le_lem_44 O ⟨(1, 0), mul_one _⟩) (val_le_lem_44 O ⟨(0, 1), one_mul _⟩))])
  | neg a _ h => exact artin_galois_iff_lem_176.2 ((artin_galois_iff_lem_176.1 h).artin_galois_prop_of_val_lem p one_ne_zero fun O _ l => by
      fin_cases l
      exacts [val_le_lem_44 O ⟨0, (one_mul _).symm⟩, ((congrArg _ (one_mul _)).trans (O.valuation.map_neg a)).trans_le
        (val_le_lem_44 O ⟨1, rfl⟩)])
  | inv a _ h => simpa using (artin_galois_iff_lem_176.1 h).core_arithmetic_eq_lem_300 p 0 1
  | mul a b _ _ h h' => simpa using ((artin_galois_iff_lem_176.1 h).mul p (artin_galois_iff_lem_176.1 h') (n0 _) (n0 _)).core_arithmetic_eq_lem_300 p (1, 1) (0, 0)
theorem artin_galois_eq_lem_2738 (p : MatrixLinearProductsNs D w) {z : ι → Q} (h : ∀ i, z i ∈ coreArithmeticDef_20 D w) : ComplexAnalyticNs108 D w z := by
  classical
  obtain ⟨_, _, x, a1, -, a3⟩ := ArtinGaloisStruct498 p (Finset.univ.image z) (Finset.forall_mem_image.2 fun i _ => (artin_galois_iff_lem_428 p).1 (h i))
  exact a1.artin_galois_prop_of_val_lem p one_ne_zero fun O _ i => by rw [one_mul]; exact val_le_lem_44 O (a3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
theorem artin_galois_eq_lem_8740 (p : MatrixLinearProductsNs D w) : ArtinGaloisNs1262 (coreArithmeticDef_20 D w) := fun a h => by
  classical
  obtain ⟨χ, m, e⟩ := h.isIntegral
  obtain ⟨_, _, x, a1, a2, a3⟩ := ArtinGaloisStruct498 p ((Finset.range χ.natDegree).image fun i => (χ.coeff i : Q))
    (Finset.forall_mem_image.2 fun i _ => (artin_galois_iff_lem_428 p).1 (χ.coeff i).2)
  refine (artin_galois_iff_lem_428 p).2 (artin_galois_iff_lem_176.2 (a1.artin_galois_prop_of_val_lem p one_ne_zero fun O _ l => ?_))
  rw [one_mul]
  fin_cases l
  · exact val_le_lem_44 O a2
  refine not_lt.1 fun q : _ < O.valuation a => ?_
  have witt_subspace_eq_lem_336 : 1 < O.valuation a := ((map_one _).ge.trans (val_le_lem_44 O a2)).trans_lt q
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul] at e
  refine (O.valuation.map_sum_lt (g := O.valuation a ^ χ.natDegree) (pow_ne_zero _ (zero_lt_one.trans witt_subspace_eq_lem_336).ne')
    fun i hi => ?_).ne (by rw [eq_neg_of_add_eq_zero_left e, Valuation.map_neg, map_pow])
  rw [map_mul, map_pow]
  exact (mul_lt_mul_of_pos_right ((val_le_lem_44 O (a3 _ (Finset.mem_image_of_mem _ hi))).trans_lt q)
    (pow_pos (zero_lt_one.trans witt_subspace_eq_lem_336) i)).trans_le ((pow_succ' _ _).ge.trans (pow_le_pow_right₀ witt_subspace_eq_lem_336.le (Finset.mem_range.1 hi)))
end

theorem ConvexMeasureNs1122.card_abs_prod_le_lem {K : Type} [Field K] {σ : K →+* ArtinGaloisStruct462} {m : ℕ} (C : ConvexMeasureNs1122 σ m) : CoreArithmeticInjNs2 m (fun i => map σ (C.ι i)) (map σ C.q) :=
  ⟨⟨fun i => (C.hom.1 i).map σ, C.hom.2.map σ⟩, fun t h => C.matrix_linear_eq_zero_lem_812 t fun i => (eval_map σ t _).symm.trans (h i), C.prime,
    by rw [← map_bind₁, C.on, map_zero]⟩
theorem ArtinGaloisNs2300.matrix_linear_le_lem_14 {δ n : ℕ} (d : ArtinGaloisNs2300 δ n) : 1 ≤ d.D := (ConvexMeasureNs1122.card_abs_prod_le_lem (d.C.C 0)).nat_deg_exists_lem_2.trans_le (d.C.le 0 (Nat.zero_le _))

namespace ArtinGaloisNs56
variable {δ : ℕ} (S : ArtinGaloisNs56 δ)
theorem card_abs_prod_le_lem (n : ℕ) (j : ℤ) : CoreArithmeticInjNs2 (S.m n j) (S.ι n j) (map (S.d n).σ ((S.d n).C.C (S.core_arithmetic_eq_of_matrix_lem_476 n j)).q) := ConvexMeasureNs1122.card_abs_prod_le_lem _
theorem witt_eq_of_prime_lem_20 (n : ℕ) (j : ℤ) (t : Fin 2 → ArtinGaloisStruct462) : IsConvexMeasureExistsPred2 (S.ι n j) t = ((S.d n).C.C (S.core_arithmetic_eq_of_matrix_lem_476 n j)).IsConvexMeasureExistsPred2 t :=
  _root_.funext fun _ => eval_map _ _ _
theorem artin_galois_eventually_lem_76 (j : ℤ) (i : ℕ) : ∀ᶠ n in convexMeasureDef_686, (S.core_arithmetic_eq_of_matrix_lem_476 n j : ℤ) = S.j₀ n + j ∧ S.core_arithmetic_eq_of_matrix_lem_476 n (j + i) = S.core_arithmetic_eq_of_matrix_lem_476 n j + i ∧
    S.core_arithmetic_eq_of_matrix_lem_476 n j + i ≤ 2 * (S.d n).J := (S.coreArithmeticDef_804 (j.natAbs + i)).mono fun n h => by simp only [core_arithmetic_eq_of_matrix_lem_476]; omega
theorem artin_galois_iff_lem_874 : MatrixLinearProductsNs (fun n => (S.d n).D) fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J := .of_forall fun n =>
  ⟨(S.d n).matrix_linear_le_lem_14, (S.d n).one.1.trans (le_add_of_nonneg_right (div_nonneg (zero_le_one.trans (S.d n).one.2) (by positivity)))⟩
theorem artin_galois_iff_lem_858 {a : Q} : a ∈ S.linear_recurrence_eq_lem_476 ↔ ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred a n ∈ (S.d n).σ.range :=
  ⟨fun h => (Subfield.closure_le (t := polynomialRingsDef_926 fun n => (S.d n).σ.fieldRange)).2 (fun _ h => h) h,
    fun h => Subfield.subset_closure h⟩
theorem artin_galois_mem_lem_786 {a : Q} (h : ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred a n ∈ (S.d n).σ.range) : a ∈ algebraicClosure S.linear_recurrence_eq_lem_476 Q :=
  (algebraicClosure S.linear_recurrence_eq_lem_476 Q).algebraMap_mem ⟨a, S.artin_galois_iff_lem_858.2 h⟩
theorem artin_galois_eq_lem_4494 : ArtinGaloisNs1262 S.mvpolyPolyDef_32 := fun a h => artin_galois_eq_lem_8740 S.artin_galois_iff_lem_874 _ (h.ringHom_of_comp_eq
  ((algebraMap S.PolynomialRingsStruct14 Q).restrict S.mvpolyPolyDef_32 _ fun _ h => h) (algebraMap S.PolynomialRingsStruct14 Q) (RingHom.injective _) rfl)
def Ext (b : ℕ) (E : ℕ → WittSubspaceNs70) : Prop :=
  ∀ᶠ n in convexMeasureDef_686, (∀ x, (S.d n).σ x ∈ (E n).F) ∧ finrank ℚ (E n).F ≤ b * finrank ℚ (S.d n).K
theorem fin (s : Finset S.PolynomialRingsStruct14) : ∃ b E, S.Ext b E ∧ ∀ᶠ n in convexMeasureDef_686, ∀ a ∈ s, IsMvpolyPolyCoeffEventuallyPred (a : Q) n ∈ (E n).F := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun n => ⟨(S.d n).σ.toRatAlgHom.fieldRange,
      (AlgEquiv.ofInjectiveField (S.d n).σ.toRatAlgHom).toLinearEquiv.finiteDimensional⟩, .of_forall fun n => ⟨fun x => ⟨x, rfl⟩,
        (AlgEquiv.ofInjectiveField (S.d n).σ.toRatAlgHom).toLinearEquiv.finrank_eq.ge.trans_eq (one_mul _).symm⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨b, E, h1, h2⟩ := ih
    obtain ⟨χ, c0, e⟩ := mem_algebraicClosure_iff.1 a.2
    obtain ⟨P, p1, p2⟩ := matrix_linear_eq_of_mvpoly_poly_lem_4.poly_deriv_supp_eventually_lem (χ.map (algebraMap S.linear_recurrence_eq_lem_476 Q))
    have fd : ∀ n, FiniteDimensional (E n).F (IntermediateField.adjoin (E n).F {IsMvpolyPolyCoeffEventuallyPred (a : Q) n}) := fun n =>
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    refine ⟨b * χ.natDegree, fun n => ⟨(IntermediateField.adjoin (E n).F {IsMvpolyPolyCoeffEventuallyPred (a : Q) n}).restrictScalars ℚ,
      Module.Finite.trans (R := ℚ) (E n).F (IntermediateField.adjoin (E n).F {IsMvpolyPolyCoeffEventuallyPred (a : Q) n})⟩, ?_, h2.mono fun n h =>
        Finset.forall_mem_insert _ _ _ |>.2 ⟨IntermediateField.mem_adjoin_simple_self (E n).F _, fun c q =>
          (IntermediateField.adjoin (E n).F {IsMvpolyPolyCoeffEventuallyPred (a : Q) n}).algebraMap_mem ⟨_, h c q⟩⟩⟩
    have c1 := (Polynomial.map_ne_zero_iff (algebraMap S.linear_recurrence_eq_lem_476 Q).injective).2 c0
    filter_upwards [h1, p1, p2 a, core_arithmetic_eq_zero_lem_248 (K := ArtinGaloisStruct462), polynomial_rings_eventually_lem_28 (Polynomial.leadingCoeff_ne_zero.2 c1), (eventually_all_finset
      (χ.map (algebraMap S.linear_recurrence_eq_lem_476 Q)).support).2 fun i _ => S.artin_galois_iff_lem_858.1 (χ.coeff i).2] with n h1 p1 p2 z convexMeasureDef_642 hc
    refine ⟨fun x => (IntermediateField.adjoin (E n).F {IsMvpolyPolyCoeffEventuallyPred (a : Q) n}).algebraMap_mem ⟨_, h1.1 x⟩,
      (finrank_mul_finrank ℚ (E n).F (IntermediateField.adjoin (E n).F {IsMvpolyPolyCoeffEventuallyPred (a : Q) n})).symm.trans_le
        ((Nat.mul_le_mul h1.2 ?_).trans_eq (mul_right_comm _ _ _))⟩
    obtain ⟨R, r⟩ : P n ∈ Polynomial.lifts (algebraMap (E n).F ArtinGaloisStruct462) := (Polynomial.lifts_iff_coeff_lifts _).2 fun i =>
      (p1.2 i).elim (fun q => ⟨0, q.1.symm⟩) fun q => (hc i q.1).elim fun x y =>
        ⟨⟨_, h1.1 x⟩, y.trans (by rw [q.2, Polynomial.coeff_map]; rfl)⟩
    have r : R.map (algebraMap (E n).F ArtinGaloisStruct462) = P n := r
    have MatrixLinearNs1918 : R ≠ 0 := fun q => (p1.2 _).elim (fun u => Polynomial.leadingCoeff_ne_zero.2 c1 u.2) fun u =>
      convexMeasureDef_642 (u.2.symm.trans (by rw [← r, q, Polynomial.map_zero, Polynomial.coeff_zero]))
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _), ← Polynomial.natDegree_map (algebraMap S.linear_recurrence_eq_lem_476 Q),
      ← p1.1, ← r, Polynomial.natDegree_map]
    refine Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ MatrixLinearNs1918 ?_)
    rw [← Polynomial.eval_map_algebraMap, r]
    exact p2.1.symm.trans (by rw [Polynomial.eval_map_algebraMap, e]; exact z)
theorem coreArithmeticDef_8 {b : ℕ} {E : ℕ → WittSubspaceNs70} (h : S.Ext b E) {a : Q} (ha : ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred a n ∈ (E n).F) :
    a ∈ algebraicClosure S.linear_recurrence_eq_lem_476 Q := by
  have : ∀ᶠ n in convexMeasureDef_686, ∃ c : Fin (b + 1) → ArtinGaloisStruct462, c ≠ 0 ∧ (∀ i, c i ∈ (S.d n).σ.range) ∧ ∑ i, c i * IsMvpolyPolyCoeffEventuallyPred a n ^ (i : ℕ) = 0 := by
    filter_upwards [h, ha] with n h ha
    letI := ((S.d n).σ.codRestrict (E n).F h.1).toAlgebra
    have := Module.Finite.of_restrictScalars_finite ℚ (S.d n).K (E n).F
    have q := (finrank_mul_finrank ℚ (S.d n).K (E n).F).trans_le (h.2.trans_eq (mul_comm _ _))
    obtain ⟨c, c1, i, c0⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent (S.d n).K
      fun i : Fin (b + 1) => (⟨_, ha⟩ : (E n).F) ^ (i : ℕ) => by
        have := l.fintype_card_le_finrank.trans (Nat.le_of_mul_le_mul_left q finrank_pos)
        simp at this
    refine ⟨(S.d n).σ ∘ c, Function.ne_iff.2 ⟨i, (map_ne_zero _).2 c0⟩, fun i => ⟨_, rfl⟩, ?_⟩
    have := congrArg (E n).F.val c1
    rw [map_sum, map_zero] at this
    exact this
  obtain ⟨c, hc⟩ := this.choice
  obtain ⟨y, e⟩ := polynomial_rings_eventually_lem_4 c
  have m : ∀ i, y i ∈ S.linear_recurrence_eq_lem_476 := fun i => S.artin_galois_iff_lem_858.2 ((e.and hc).mono fun n q => (show IsMvpolyPolyCoeffEventuallyPred (y i) n = c n i from congrFun q.1 i).symm ▸ q.2.2.1 i)
  obtain ⟨i, sumDef_200⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.1 fun z : y = 0 => ((e.and hc).and core_arithmetic_eq_zero_lem_248).exists.elim fun n q =>
    q.1.2.1 (q.1.1.symm.trans (z ▸ _root_.funext fun _ => q.2))
  refine mem_algebraicClosure_iff.2 ⟨∑ i : Fin (b + 1), Polynomial.monomial i ⟨y i, m i⟩, fun z => sumDef_200 ?_, ?_⟩
  · simpa [Polynomial.coeff_monomial, Fin.val_inj, Subtype.ext_iff] using congrArg (Polynomial.coeff · i) z
  · have : ∑ i, y i * a ^ (i : ℕ) = artinGaloisDef_1108 ArtinGaloisStruct462 (∑ i, IsMvpolyPolyCoeffEventuallyPred (y i) * IsMvpolyPolyCoeffEventuallyPred a ^ (i : ℕ)) := by
      simp only [map_sum, map_mul, map_pow, show ∀ a : Q, artinGaloisDef_1108 ArtinGaloisStruct462 (IsMvpolyPolyCoeffEventuallyPred a) = a from polynomial_rings_eventually_lem_26]
    simp only [map_sum, Polynomial.aeval_monomial]
    exact this.trans (Germ.coe_eq.2 ((e.and hc).mono fun n q => by simpa [← q.1, suppCoeffDef] using q.2.2.2))

variable {A B : MvPolynomial τ S.PolynomialRingsStruct14}
theorem artin_galois_iff_lem_698 {e : ℕ} (h : A.IsHomogeneous e) (n : ℕ) : (S.sum_iff_lem n A).IsHomogeneous e := mvpoly_poly_supp_eventually_lem_16 (h.map _) n
theorem artin_galois_iff_lem_728 : A = B ↔ ∀ᶠ n in convexMeasureDef_686, S.sum_iff_lem n A = S.sum_iff_lem n B :=
  (map_injective _ (algebraMap S.PolynomialRingsStruct14 Q).injective).eq_iff.symm.trans mvpoly_poly_iff_lem_28
theorem mvpoly_poly_eventually_lem_8 (h : A ≠ 0) : ∀ᶠ n in convexMeasureDef_686, S.sum_iff_lem n A ≠ 0 :=
  polynomial_rings_eventually_lem_50 ((map_ne_zero_iff _ (map_injective _ (algebraMap S.PolynomialRingsStruct14 Q).injective)).2 h)
theorem mvpoly_poly_eventually_lem_48 (A B : MvPolynomial τ S.PolynomialRingsStruct14) : ∀ᶠ n in convexMeasureDef_686, S.sum_iff_lem n (A + B) = S.sum_iff_lem n A + S.sum_iff_lem n B := by
  simpa only [sum_iff_lem, map_add] using polynomial_rings_eventually_of_mvpoly_poly_lem_14 _ _
theorem matrix_linear_eq_of_matrix_lem_680 (A B : MvPolynomial τ S.PolynomialRingsStruct14) : ∀ᶠ n in convexMeasureDef_686, S.sum_iff_lem n (A * B) = S.sum_iff_lem n A * S.sum_iff_lem n B := by
  simpa only [sum_iff_lem, map_mul] using polynomial_rings_eventually_of_mvpoly_poly_lem_10 _ _
theorem mvpoly_poly_eventually_lem_38 (c : S.PolynomialRingsStruct14) : ∀ᶠ n in convexMeasureDef_686, S.sum_iff_lem n (C c : MvPolynomial τ _) = C (IsMvpolyPolyCoeffEventuallyPred (c : Q) n) := by
  simp only [sum_iff_lem, map_C]
  exact mvpoly_poly_eventually_lem_36 _
theorem mvpoly_poly_deriv_eventually_lem_2 (i : τ) : ∀ᶠ n in convexMeasureDef_686, S.sum_iff_lem n (X i) = X i := by simpa only [sum_iff_lem, map_X] using mvpoly_poly_deriv_eventually_lem_6 i
theorem mvpoly_poly_deriv_eventually_lem_8 (i : τ) (A : MvPolynomial τ S.PolynomialRingsStruct14) : ∀ᶠ n in convexMeasureDef_686, S.sum_iff_lem n (pderiv i A) = pderiv i (S.sum_iff_lem n A) := by
  simpa only [sum_iff_lem, ← pderiv_map] using deriv_eventually_of_mvpoly_poly_lem i _
theorem artin_galois_eventually_of_mvpoly_poly_lem_14 [Finite τ] (F : τ → MvPolynomial τ' S.PolynomialRingsStruct14) (A : MvPolynomial τ S.PolynomialRingsStruct14) :
    ∀ᶠ n in convexMeasureDef_686, S.sum_iff_lem n (bind₁ F A) = bind₁ (fun i => S.sum_iff_lem n (F i)) (S.sum_iff_lem n A) := by
  simpa only [sum_iff_lem, map_bind₁] using polynomial_rings_eventually_of_mvpoly_poly_lem_12 _ _
theorem artin_galois_iff_of_mvpoly_poly_lem_68 (y : τ → Q) (A : MvPolynomial τ S.PolynomialRingsStruct14) : ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred (aeval y A) n = eval (suppCoeffDef n y) (S.sum_iff_lem n A) := by
  rw [aeval_def, ← eval_map]; exact polynomial_rings_eventually_of_mvpoly_poly_lem_18 y _
theorem mvpoly_poly_iff_lem_6 {y : τ → Q} : aeval y A = 0 ↔ ∀ᶠ n in convexMeasureDef_686, eval (suppCoeffDef n y) (S.sum_iff_lem n A) = 0 := by
  rw [aeval_def, ← eval_map]; exact artin_galois_eq_zero_of_mvpoly_poly_lem_94
theorem mvpoly_poly_eventually_lem (y : τ → S.PolynomialRingsStruct14) (A : MvPolynomial τ S.PolynomialRingsStruct14) : ((eval y A : S.PolynomialRingsStruct14) : Q) = aeval (fun i => (y i : Q)) A :=
  eval₂_comp (algebraMap S.PolynomialRingsStruct14 Q) y A
theorem ideal_prime_eq_zero_lem [Finite τ] {Z : Finset (MvPolynomial τ S.PolynomialRingsStruct14)} (h : ∀ y, (∀ G ∈ Z, eval y G = 0) → eval y A = 0) :
    ∀ᶠ n in convexMeasureDef_686, ∀ y, (∀ G ∈ Z, eval y (S.sum_iff_lem n G) = 0) → eval y (S.sum_iff_lem n A) = 0 := polynomial_rings_eventually_lem_46 fun y => by
  by_cases e : ∀ G ∈ Z, aeval y G = 0
  · exact (S.mvpoly_poly_iff_lem_6.1 (transfer (Z := Z) h y e)).mono fun _ a _ => a
  · push Not at e
    obtain ⟨G, a, b⟩ := e
    exact (polynomial_rings_eventually_lem_54 (mt S.mvpoly_poly_iff_lem_6.2 b)).mono fun _ c q => (c (q G a)).elim
theorem artin_galois_eventually_of_mvpoly_poly_lem [Finite τ] (P : ℕ → MvPolynomial τ ArtinGaloisStruct462) {b c : ℕ} {E : ℕ → WittSubspaceNs70} (h : S.Ext c E)
    (hP : ∀ᶠ n in convexMeasureDef_686, (P n).totalDegree ≤ b ∧ ∀ α, (P n).coeff α ∈ (E n).F) : ∃ A, ∀ᶠ n in convexMeasureDef_686, S.sum_iff_lem n A = P n := by
  obtain ⟨A, e⟩ := polynomial_rings_eventually_of_mvpoly_poly_lem_24 P (hP.mono fun _ a => a.1)
  obtain ⟨A, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap S.PolynomialRingsStruct14 Q) (x := A)).2 fun a q => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 q
    exact ⟨⟨_, S.coreArithmeticDef_8 h (by filter_upwards [e, hP, mvpoly_poly_coeff_eventually_lem_4 (τ := τ) (K := ArtinGaloisStruct462)] with n x y z using
                    (by have w : (val_mem_lem n A).coeff α ∈ (E n).F := x ▸ y.2 α; rw [z] at w; exact w))⟩, rfl⟩
  exact ⟨A, e⟩
theorem artin_galois_eventually_of_mvpoly_poly_lem_12 [Finite τ] (P : ∀ n, MvPolynomial τ (S.d n).K) {b : ℕ} (hP : ∀ᶠ n in convexMeasureDef_686, (P n).totalDegree ≤ b) :
    ∃ A, ∀ᶠ n in convexMeasureDef_686, S.sum_iff_lem n A = map (S.d n).σ (P n) := by
  obtain ⟨c, E, h, -⟩ := S.fin ∅
  exact S.artin_galois_eventually_of_mvpoly_poly_lem _ h ((h.and hP).mono fun n a => ⟨(Finset.sup_mono (support_map_subset _ _)).trans a.2,
    fun α => by rw [coeff_map]; exact a.1.1 _⟩)
theorem artin_galois_eventually_lem_142 {e : ℕ} (h : ∀ᶠ n in convexMeasureDef_686, (S.sum_iff_lem n A).IsHomogeneous e) : A.IsHomogeneous e :=
  (supp_iff_lem_60 h).of_map (algebraMap S.PolynomialRingsStruct14 Q).injective
theorem artin_galois_eventually_lem_50 {N e : ℕ} {e' : ℕ → ℕ} (e0 : 0 < e) (he : ∀ᶠ n in convexMeasureDef_686, e' n = e) (F : ∀ n, ArtinGaloisNs82 (S.d n).K N (e' n)) :
    ∃ f : PolynomialRingsNs.ArtinGaloisNs82 S.PolynomialRingsStruct14 N, f.d = e ∧ ∀ᶠ n in convexMeasureDef_686, ∀ i, S.sum_iff_lem n (f.F i) = map (S.d n).σ ((F n).F i) := by
  choose G h using fun i => S.artin_galois_eventually_of_mvpoly_poly_lem_12 (fun n => (F n).F i) (he.mono fun n a => ((F n).hom i).totalDegree_le.trans_eq a)
  refine ⟨⟨G, e, e0, fun i => S.artin_galois_eventually_lem_142 (((h i).and he).mono fun n a => by rw [a.1, ← a.2]; exact ((F n).hom i).map _),
    fun y z => by_contra fun sumDef_200 => ?_⟩, rfl, eventually_all.2 h⟩
  obtain ⟨n, a, b, c⟩ := ((abelian_heights_ne_zero_lem_360 (y := fun i => (y i : Q)) fun q => sumDef_200 (_root_.funext fun i => Subtype.ext (congrFun q i))).and
    ((eventually_all.2 h).and (eventually_all.2 fun i => S.mvpoly_poly_iff_lem_6.1
      ((S.mvpoly_poly_eventually_lem y (G i)).symm.trans (congrArg _ (z i)))))).exists
  exact ((F n).map (S.d n).σ).polynomial_rings_ne_zero_lem_482 a (_root_.funext fun i => (congrArg _ (b i)).symm.trans (c i))
theorem PolynomialRingsNs202.pow {S : ArtinGaloisNs56 δ} {f : PolynomialRingsNs.ArtinGaloisNs82 S.PolynomialRingsStruct14 2} (h : S.PolynomialRingsNs202 f) (l : ℕ) : ∀ᶠ n in convexMeasureDef_686, ∀ y,
    (fun i => eval y (S.sum_iff_lem n ((f.pow l).F i))) = ((S.d n).f.up (S.d n).σ)^[l] y := by
  induction l with
  | zero => exact (eventually_all.2 fun i : Fin 3 => S.mvpoly_poly_deriv_eventually_lem_2 i).mono fun n a y =>
      _root_.funext fun i => (congrArg _ (a i)).trans (eval_X i)
  | succ l ih =>
    filter_upwards [ih, h.2, eventually_all.2 fun i => S.artin_galois_eventually_of_mvpoly_poly_lem_14 (f.pow l).F (f.F i)] with n a b c y
    rw [Function.iterate_succ_apply', ← a]
    exact _root_.funext fun i => (congrArg _ (c i)).trans ((matrix_linear_eq_lem_13820 _ _ _).trans (by rw [b, eval_map]; rfl))
theorem PolynomialRingsNs202.pull {S : ArtinGaloisNs56 δ} {f : PolynomialRingsNs.ArtinGaloisNs82 S.PolynomialRingsStruct14 2} (h : S.PolynomialRingsNs202 f) (l : ℕ) (A : MatrixLinearNs2040 S.PolynomialRingsStruct14 2) : ∀ᶠ n in convexMeasureDef_686, ∀ y,
    eval y (S.sum_iff_lem n ((f.pow l).pull A)) = eval (((S.d n).f.up (S.d n).σ)^[l] y) (S.sum_iff_lem n A) := by
  filter_upwards [h.pow l, S.artin_galois_eventually_of_mvpoly_poly_lem_14 (f.pow l).F A] with n a b y
  rw [← a]
  exact (congrArg _ b).trans (matrix_linear_eq_lem_13820 _ _ _)
end ArtinGaloisNs56

end
end ArtinGaloisNs2890.PolynomialRingsNs1370
