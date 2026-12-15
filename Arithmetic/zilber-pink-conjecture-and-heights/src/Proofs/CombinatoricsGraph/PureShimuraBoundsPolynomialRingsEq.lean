import Proofs.MatrixLinear.MCoprimeMemPred8
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.CombinatoricsGraph.ArtinGaloisNs2926CoreArithmeticEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds
open PolynomialRingsNs274 Matrix
variable {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) {R : ℕ}
include g
theorem PolynomialRingsNs712.polynomial_rings_eq_lem (R : ℕ) : R ≤ F R := (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl).trans (g.le R)
theorem PolynomialRingsNs712.polynomial_rings_le_lem_1280 {j : ℕ} (h : j ≤ 9 := by decide) : A j R ≤ F R := (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 h).trans (g.le R)
theorem PolynomialRingsNs712.IsMatrixLinearLePred76 (j : ℕ) (h : j ≤ 99 := by decide) : F^[j] R ≤ IsCombinatoricsGraphLePred60 F R := Function.monotone_iterate_of_id_le g.polynomial_rings_eq_lem h R
theorem PolynomialRingsNs712.complex_analytic_eq_lem_4 (b : ContainsSpecialLinear R) : 65536 ≤ R ∧ R ≤ F R ∧ F R ≤ F (F R) ∧ F (F R) ≤ F (F (F R)) ∧ F (F (F R)) ≤ F (F (F (F R))) ∧
    F (F (F (F R))) ≤ F (F (F (F (F R)))) ∧ F (F (F (F (F R)))) ≤ F (F (F (F (F (F R))))) ∧
    F (F (F (F (F (F R))))) ≤ F (F (F (F (F (F (F R)))))) ∧ F (F (F (F (F (F (F R)))))) ≤ F (F (F (F (F (F (F (F R))))))) ∧
    F (F (F (F (F (F (F (F R))))))) ≤ IsCombinatoricsGraphLePred60 F R :=
  ⟨b, g.polynomial_rings_eq_lem _, g.polynomial_rings_eq_lem _, g.polynomial_rings_eq_lem _, g.polynomial_rings_eq_lem _, g.polynomial_rings_eq_lem _, g.polynomial_rings_eq_lem _, g.polynomial_rings_eq_lem _, g.polynomial_rings_eq_lem _, g.IsMatrixLinearLePred76 8⟩
variable (R) {a c : ℕ}
theorem PolynomialRingsNs712.mul (x : a ≤ R := by omega) (y : c ≤ R := by omega) (b : 65536 ≤ R := by omega) : a * c ≤ F R := (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 0) b x y).trans g.polynomial_rings_le_lem_1280
theorem PolynomialRingsNs712.pow (x : a ≤ R := by omega) (y : c ≤ R := by omega) (b : 65536 ≤ R := by omega) : a ^ c ≤ F R := (ArtinGaloisNs2270.tensorPower (j := 0) b x y).trans g.polynomial_rings_le_lem_1280
theorem PolynomialRingsNs712.computable_abs_exists_lem (x : a ≤ R := by omega) (b : 65536 ≤ R := by omega) : a.factorial ≤ F R := (ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (j := 0) b x).trans g.polynomial_rings_le_lem_1280
omit g
variable {R} {K : Type} [Field K] {x y : K} {n : Type} [Fintype n] [DecidableEq n]
theorem PolynomialRingsNs410.up (h : PolynomialRingsNs410 R x) {R' : ℕ} (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : PolynomialRingsNs410 R' x := polynomial_rings_le_lem_1476 h l
theorem M.polynomial_rings_eq_of_matrix_lem_20 (b : ContainsSpecialLinear R) (h : PolynomialRingsNs410 R x) (k : PolynomialRingsNs410 R y) : PolynomialRingsNs410 (A 1 R) (x * y) := polynomial_rings_le_lem_1476 (card_sum_le_lem_134 h k (PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 b)) (mvpoly_poly_le_lem_174 b)
theorem M.card_abs_eq_zero_lem_10 (b : ContainsSpecialLinear R) (h : PolynomialRingsNs410 R x) (k : PolynomialRingsNs410 R y) : PolynomialRingsNs410 (A 1 R) (x + y) := polynomial_rings_le_lem_1476 (polynomial_rings_le_lem_932 h k (PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 b)) (mvpoly_poly_le_lem_174 b)
theorem M.matrix_det_le_of_abs_lem (b : ContainsSpecialLinear R) {c : ℤ} (h : |c| ≤ 1) : PolynomialRingsNs410 R (c : K) := polynomial_rings_le_of_abs_lem_8 (h.trans (by exact_mod_cast PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 b)) (PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 b)
theorem M.matrixLinearDef_926 (b : ContainsSpecialLinear R) (c : Fintype.card n ≤ R) {E : Matrix n n K} (h : ∀ i j, PolynomialRingsNs410 R (E i j)) : PolynomialRingsNs410 (A 3 R) E.det := by
  rw [det_apply']
  have mvpoly_poly_eq_lem_1986 := ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 1) b
  refine polynomial_rings_le_lem_1476 (card_sum_prod_le_lem_10 (R := A 2 R) (by rw [Finset.card_univ, Fintype.card_perm]; exact ArtinGaloisNs2270.up (ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (j := 0) b c)) fun σ _ => ?_)
    ((mvpoly_poly_le_lem_174 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b)).trans ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le)
  exact ArtinGaloisNs2270.core_arithmetic_le_lem_2860 (j := 1) (k := 1) ▸ M.polynomial_rings_eq_of_matrix_lem_20 mvpoly_poly_eq_lem_1986 (M.matrix_det_le_of_abs_lem mvpoly_poly_eq_lem_1986 (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]))
    (polynomial_rings_le_lem_1476 (prod_le_of_card_lem_2 c fun i _ => h _ _) (mvpoly_poly_le_lem_174 b))
include g
theorem PolynomialRingsNs712.linear_recurrence_eq_lem_954 (h : PolynomialRingsNs410 R x) (k : PolynomialRingsNs410 R y) (b : 65536 ≤ R := by omega) : PolynomialRingsNs410 (F R) (x * y) := polynomial_rings_le_lem_1476 (M.polynomial_rings_eq_of_matrix_lem_20 b h k) g.polynomial_rings_le_lem_1280
theorem PolynomialRingsNs712.combinatorics_graph_le_lem_2890 (h : PolynomialRingsNs410 R x) (k : PolynomialRingsNs410 R y) (b : 65536 ≤ R := by omega) : PolynomialRingsNs410 (F R) (x / y) := div_eq_mul_inv x y ▸ g.linear_recurrence_eq_lem_954 h (poly_coeff_nat_deg_ne_zero_lem k)
theorem PolynomialRingsNs712.matrix_linear_le_lem_990 (h : PolynomialRingsNs410 R x) (k : PolynomialRingsNs410 R y) (b : 65536 ≤ R := by omega) : PolynomialRingsNs410 (F R) (x - y) := by
  have := M.card_abs_eq_zero_lem_10 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 1) b) (polynomial_rings_le_lem_1476 h (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)) (M.polynomial_rings_eq_of_matrix_lem_20 b (M.matrix_det_le_of_abs_lem (c := -1) b (by simp)) k)
  rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at this
  simpa [sub_eq_add_neg] using polynomial_rings_le_lem_1476 this g.polynomial_rings_le_lem_1280
theorem PolynomialRingsNs712.det_eq_of_matrix_lem_126 {E : Matrix n n K} (h : ∀ i j, PolynomialRingsNs410 R (E i j)) (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) : PolynomialRingsNs410 (F R) E.det :=
  polynomial_rings_le_lem_1476 (M.matrixLinearDef_926 b c h) g.polynomial_rings_le_lem_1280
theorem PolynomialRingsNs712.complex_analytic_eq_of_matrix_lem_20 {l m : Type} {E : Matrix l n K} {E' : Matrix n m K} (h : ∀ i j, PolynomialRingsNs410 R (E i j)) (k : ∀ i j, PolynomialRingsNs410 R (E' i j))
    (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) : ∀ i j, PolynomialRingsNs410 (F R) ((E * E') i j) := fun i j =>
  polynomial_rings_le_lem_1476 (card_sum_prod_le_lem_10 (R := A 1 R) (ArtinGaloisNs2270.IsIdealAbsExistsPred c) fun _ _ => M.polynomial_rings_eq_of_matrix_lem_20 b (h _ _) (k _ _)) (((mvpoly_poly_le_lem_174 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b)).trans ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le).trans g.polynomial_rings_le_lem_1280)
theorem PolynomialRingsNs712.cont_measurable_matrix_eq_lem {E E' : Matrix n n K} (h : ∀ i j, PolynomialRingsNs410 R (E i j)) (e : E' * E = 1) (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) :
    ∀ i j, PolynomialRingsNs410 (F R) (E' i j) := fun i j => by
  rw [← inv_eq_left_inv e, inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', adjugate_apply, smul_eq_mul]
  refine polynomial_rings_le_lem_1476 (M.polynomial_rings_eq_of_matrix_lem_20 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b) (poly_coeff_nat_deg_ne_zero_lem (M.matrixLinearDef_926 b c h)) (M.matrixLinearDef_926 b c fun s t => ?_)) (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le.trans g.polynomial_rings_le_lem_1280)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using M.matrix_det_le_of_abs_lem (K := K) (c := 1) b (by simp), polynomial_rings_le_lem_102 (PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 b), h s t]
end PureShimuraBounds

namespace PureShimuraBounds.M
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832 Matrix PolynomialRingsNs274
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 IsSumEqZeroPred4 IsArtinGaloisExistsPred334)
variable {F : ℕ → ℕ} {S : WittSubspaceNs1120} {a b R R' N : ℕ} {c : ℂ}
theorem poly_coeff_nat_deg_eq_lem {q : ℚ} (h : PolynomialRingsNs410 R q) : PolynomialRingsNs410 R (q : ℂ) := PureShimuraBounds.K.P.coeff_ne_zero_lem_18 (Rat.castHom ℂ) h
theorem combinatorics_graph_eq_lem_6302 {K : Type} [CommRing K] {q : ℤ} (h : PolynomialRingsNs410 R q) : PolynomialRingsNs410 R (q : K) := PureShimuraBounds.K.P.coeff_ne_zero_lem_18 (Int.castRingHom K) h
theorem bij_iff_lem (h : PolynomialRingsNs410 R c) : IsAlgebraic ℚ c :=
  let ⟨P, p⟩ := h; IsAlgebraic.extendScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩
theorem polynomial_rings_mem_lem_318 (h : PolynomialRingsNs410 R c) : c ∈ AlgebraicNumbers := mem_algebraicClosure_iff.2 (bij_iff_lem h)
theorem combinatorics_graph_le_of_abs_lem_20 (h : PolynomialRingsNs410 R c) (l : R ≤ b := by first | with_reducible exact le_rfl | omega) : c ∈ CardStruct150 b := IntermediateField.subset_adjoin _ _ (polynomial_rings_le_lem_1476 h l)
theorem combinatorics_graph_le_of_abs_lem_36 (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : CardStruct150 a ≤ CardStruct150 b := IntermediateField.adjoin.mono _ _ _ fun _ h => polynomial_rings_le_lem_1476 h l
instance h_step_hyp_45592 (b : ℕ) : FiniteDimensional ℚ (CardStruct150 b) :=
  have := (PureShimuraBounds.K.ArtinGaloisNs2210.poly_abs_le_lem_6 b).to_subtype; IntermediateField.finiteDimensional_adjoin fun _ h => (bij_iff_lem h).isIntegral
theorem combinatorics_graph_mem_lem_44 {σ : ℂ ≃+* ℂ} (h : ∀ z, PolynomialRingsNs410 b z → σ z = z) : ∀ z ∈ CardStruct150 b, σ z = z := fun _ k =>
  (IntermediateField.adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField σ.toRingHom.toRatAlgHom.commutes)).2 h k
theorem prime_val_le_of_abs_lem {V p} (h : ConvexMeasureNs1308 (CardStruct150 b) V p) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : ConvexMeasureNs1308 (CardStruct150 a) V p := fun z k => h z (combinatorics_graph_le_of_abs_lem_36 l k)
section
variable {P Q : ℕ → ValuationSubring ℂ → Prop} {ι : Sort _}
theorem matrix_linear_eq_of_prime_val_lem_2 (h : Ab a P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : Ab b Q :=
  fun p hp t V v => k p V hp v (h p hp (l.trans_lt t) V v)
theorem combinatorics_graph_eq_of_abs_lem_6 (h : Ab a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : Ab b P := matrix_linear_eq_of_prime_val_lem_2 h (fun _ _ _ _ => id) l
theorem matrix_linear_eq_lem_8618 (k : ∀ p V, P p V) : Ab b P := fun _ _ _ _ _ => k _ _
theorem matrix_linear_eq_lem_4194 (h : Ab a P) (k : Ab b Q) : Ab (max a b) fun p V => P p V ∧ Q p V :=
  fun p hp t V v => ⟨h p hp (max_lt_iff.1 t).1 V v, k p hp (max_lt_iff.1 t).2 V v⟩
theorem matrix_linear_eq_lem_12162 {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, Ab b (P i)) : Ab b fun p V => ∀ i, P i p V :=
  fun p hp t V v i => h i p hp t V v
theorem combinatorics_graph_eq_lem_4440 (h : Ab b P) : IsPrimeValExistsPred4 P := ⟨_, b.factorial_pos, fun p hp n => h p hp (not_le.1 (mt hp.dvd_factorial.2 n))⟩
theorem prime_eq_lem_202 (h : Ab b P) : IsAbsLtPred38 b fun p v => P p v.V := fun p hp t V v _ => h p hp t V v
theorem core_arithmetic_eq_lem_10130 (h : Ab b P) : ComplexAnalyticNs18 b fun p v => P p v.V := fun p hp t V v _ _ => h p hp t V v
theorem coprime_lt_lem_6 (N : ℕ) : Ab N fun p _ => N < p := fun _ _ t _ _ => t
theorem coprime_mem_lem (h : 0 < N) : Ab N fun p _ => N.Coprime p := fun _ hp t _ _ => (Nat.coprime_of_lt_prime h.ne' t hp).symm
theorem combinatorics_graph_mem_lem_294 (h : 0 < N) : Ab N fun p _ => ¬ p ∣ N := fun _ _ t _ _ => Nat.not_dvd_of_pos_of_lt h t
theorem matrix_linear_mem_lem_436 (h : PolynomialRingsNs410 b c) : Ab b fun _ V => c ∈ V := (PureShimuraBounds.K.CoreArithmeticNs186.norm_le_lem_130 b c h).2.2.2.2.2.1
theorem val_le_lem_124 (h : PolynomialRingsNs410 b c) (z : c ≠ 0) : Ab b fun _ V => V.valuation c = 1 := matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 (matrix_linear_mem_lem_436 h) (matrix_linear_mem_lem_436 (poly_coeff_nat_deg_ne_zero_lem h))) fun _ V _ _ k =>
  (TensorLiouvilleNs16.T.mvpoly_poly_tot_deg_iff_lem_10 V k.1).2 fun l => ((TensorLiouvilleNs16.T.combinatorics_graph_iff_lem_6 V).1 l).elim z fun n => n k.2
theorem card_prod_zmod_mem_lem (g : PolynomialRingsNs712 F) (R n : ℕ) (h : 0 < N) (x : n ≤ R := by omega) (y : N ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    Ab (F R) fun p _ => N ∈ IsSumEqZeroPred4 n p := fun p _ t _ _ => ⟨h, fun l hl d => by
  have := Fact.mk hl
  have lR := (Nat.le_of_dvd h d).trans y
  refine Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hl.pos Nat.card_pos) (lt_of_le_of_lt ?_ t)
  have : Nat.card (GL (Fin n) (ZMod l)) ≤ (l ^ n) ^ n := (Nat.card_le_card_of_injective _ Units.val_injective).trans_eq (by
    simp [Matrix])
  exact (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 2) B (ArtinGaloisNs2270.IsIdealAbsExistsPred lR) (this.trans (ArtinGaloisNs2270.tensorPower B (ArtinGaloisNs2270.tensorPower (j := 0) B lR x) (ArtinGaloisNs2270.IsIdealAbsExistsPred x)))).trans g.polynomial_rings_le_lem_1280⟩
end
section
variable {P Q : ∀ p, CoreArithmeticNs226 p → Prop} {ι : Sort _}
theorem matrix_linear_eq_of_prime_lem_28 (h : IsAbsLtPred38 a P) (k : ∀ p v, p.Prime → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : IsAbsLtPred38 b Q :=
  fun p hp t V v w => k p _ hp (h p hp (l.trans_lt t) V v w)
theorem polynomial_rings_eq_of_mvpoly_poly_lem_394 (h : IsAbsLtPred38 a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : IsAbsLtPred38 b P := matrix_linear_eq_of_prime_lem_28 h (fun _ _ _ => id) l
theorem matrix_linear_eq_lem_9710 (h : IsAbsLtPred38 a P) (k : IsAbsLtPred38 b Q) : IsAbsLtPred38 (max a b) fun p v => P p v ∧ Q p v :=
  fun p hp t V v w => ⟨h p hp (max_lt_iff.1 t).1 V v w, k p hp (max_lt_iff.1 t).2 V v w⟩
theorem matrix_linear_eq_lem_5476 {P : ι → ∀ p, CoreArithmeticNs226 p → Prop} (h : ∀ i, IsAbsLtPred38 b (P i)) : IsAbsLtPred38 b fun p v => ∀ i, P i p v := fun p hp t V v w i => h i p hp t V v w
theorem prime_eq_lem_160 (h : IsAbsLtPred38 b P) : ComplexAnalyticNs18 b P := fun p hp t V v w _ => h p hp t V v w
theorem prime_eq_lem_224 (h : IsAbsLtPred38 b P) : ComplexAnalyticNs18 b P := prime_eq_lem_160 h
theorem prime_le_lem_86 (h : IsAbsLtPred38 b P) {p} (hp : p.Prime) (v : CoreArithmeticNs226 p) (l : b < p := by omega) : P p v := h p hp l v.V v.lt v.lt
theorem core_arithmetic_eq_of_prime_lem_18 (h : ComplexAnalyticNs18 a P) (k : ∀ p v, p.Prime → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : ComplexAnalyticNs18 b Q :=
  matrix_linear_eq_of_prime_lem_28 h (fun p v hp x s => k p v hp (x (prime_val_le_of_abs_lem s l))) l
theorem prime_le_of_abs_lem (h : ComplexAnalyticNs18 a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : ComplexAnalyticNs18 b P := core_arithmetic_eq_of_prime_lem_18 h (fun _ _ _ => id) l
theorem combinatorics_graph_eq_of_prime_abs_lem (h : ComplexAnalyticNs18 a P) (k : ∀ p v, p.Prime → b < p → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : ComplexAnalyticNs18 b Q :=
  fun p hp t V v w s => k p _ hp t (prime_le_of_abs_lem h l p hp t V v w s)
theorem core_arithmetic_eq_lem_14050 (h : ComplexAnalyticNs18 a P) (k : ComplexAnalyticNs18 b Q) : ComplexAnalyticNs18 (max a b) fun p v => P p v ∧ Q p v :=
  fun p hp t V v w s => ⟨prime_le_of_abs_lem h (le_max_left a b) p hp t V v w s, prime_le_of_abs_lem k (le_max_right a b) p hp t V v w s⟩
theorem matrix_linear_prop_of_prime_lem_28 {P : ι → ∀ p, CoreArithmeticNs226 p → Prop} (h : ∀ i, ComplexAnalyticNs18 b (P i)) : ComplexAnalyticNs18 b fun p v => ∀ i, P i p v := fun p hp t V v w s i => h i p hp t V v w s
theorem matrix_linear_eq_lem_5428 (b : ℕ) : ComplexAnalyticNs18 b fun p v => ConvexMeasureNs1308 (CardStruct150 b) v.V p := fun _ _ _ _ _ _ s => s
theorem matrix_linear_lt_lem_378 (N : ℕ) : IsAbsLtPred38 N fun p _ => N < p := prime_eq_lem_202 (coprime_lt_lem_6 N)
theorem combinatorics_graph_lt_lem_456 (N : ℕ) : ComplexAnalyticNs18 N fun p _ => N < p := core_arithmetic_eq_lem_10130 (coprime_lt_lem_6 N)
theorem artin_galois_exists_lem_128 : IsAbsLtPred38 3 fun p _ => p ≠ 3 := fun _ _ t _ _ _ => t.ne'
theorem prime_coprime_val_eq_lem (h : 0 < N) : IsAbsLtPred38 N fun p _ => N.Coprime p := prime_eq_lem_202 (coprime_mem_lem h)
theorem core_arithmetic_mem_lem_186 (h : 0 < N) : ComplexAnalyticNs18 N fun p _ => ¬ p ∣ N := core_arithmetic_eq_lem_10130 (combinatorics_graph_mem_lem_294 h)
theorem matrix_linear_mem_lem_848 (h : PolynomialRingsNs410 b c) : IsAbsLtPred38 b fun _ v => c ∈ v.V := prime_eq_lem_202 (matrix_linear_mem_lem_436 h)
theorem val_lt_lem_224 (h : PolynomialRingsNs410 b c) (z : c ≠ 0) : ComplexAnalyticNs18 b fun _ v => v.V.valuation c = 1 := core_arithmetic_eq_lem_10130 (val_le_lem_124 h z)
theorem submodule_mem_of_matrix_lem_14 {l m : Type} {E : Matrix l m ℂ} (h : ∀ i j, PolynomialRingsNs410 b (E i j)) : IsAbsLtPred38 b fun _ v => MatrixLinearNs2616.ArtinGaloisNs2926.MatrixLinearNs36 v.V.toSubring E :=
  matrix_linear_eq_lem_5476 fun i => matrix_linear_eq_lem_5476 fun j => matrix_linear_mem_lem_848 (h i j)
theorem core_arithmetic_mem_lem_370 (g : PolynomialRingsNs712 F) (R n : ℕ) (h : 0 < N) (x : n ≤ R := by omega) (y : N ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    ComplexAnalyticNs18 (F R) fun p _ => ∀ j, N ^ j ∈ IsSumEqZeroPred4 n p :=
  core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_10130 (card_prod_zmod_mem_lem g R n h)) fun _ _ _ k j => ⟨pow_pos h j, fun l t d => k.2 l t (t.dvd_of_dvd_pow d)⟩
theorem CombinatoricsGraphNs520.ex (matrix_linear_le_lem_842 : CombinatoricsGraphNs520 F) (h : ComplexAnalyticNs18 a P) (R : ℕ) (l : a ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    ∃ (r : ℕ) (w : CoreArithmeticNs226 r), r.Prime ∧ R < r ∧ r ≤ F R ∧ P r w :=
  let ⟨r, w, hr, x, y, s⟩ := (matrix_linear_le_lem_842 R B).2; ⟨r, w, hr, x, y, prime_le_of_abs_lem h l r hr x w.V w.lt w.lt s⟩
theorem CombinatoricsGraphNs520.abs_exists_lem (matrix_linear_le_lem_842 : CombinatoricsGraphNs520 F) (R : ℕ) (B : 65536 ≤ R := by omega) :
    IsAbsLtPred38 (F R) fun p v => ∀ σ, IsCoeffExistsPred14 v.V 1 σ ∨ (ConvexMeasureNs1308 (CardStruct150 R) v.V p ∧ IsCoeffExistsPred14 v.V p σ) → ∀ a ∈ CardStruct150 R, σ a = a := matrix_linear_eq_of_prime_lem_28 (matrix_linear_le_lem_842 R B).1 fun _ _ _ k => k.2
theorem CombinatoricsGraphNs520.separable_eq_lem_16 (matrix_linear_le_lem_842 : CombinatoricsGraphNs520 F) (R : ℕ) (B : 65536 ≤ R := by omega) : ComplexAnalyticNs18 (max R (F R)) fun _ v => ∀ c ∈ CardStruct150 R, c ∈ v.V → c ∈ MatrixLinearNs2616.ArtinGaloisNs2926.ArtinGaloisNs912 v :=
  core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (matrix_linear_eq_lem_5428 R) (prime_eq_lem_160 (matrix_linear_le_lem_842 R B).1)) fun p v hp k c h i =>
    let ⟨z, e⟩ := PolynomialRingsNs526.PolynomialRingsNs1896.val_lt_of_prime_lem_4 hp v.lt i (k.1 c h i)
    ⟨z, _, k.2.1 _ (sub_mem h (intCast_mem _ z)) e, by rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp.ne_zero), add_sub_cancel]⟩
theorem CombinatoricsGraphNs520.combinatorics_graph_mem_lem_370 (matrix_linear_le_lem_842 : CombinatoricsGraphNs520 F) (h : PolynomialRingsNs410 R c) (B : 65536 ≤ R := by omega) : ComplexAnalyticNs18 (max R (F R)) fun _ v => c ∈ MatrixLinearNs2616.ArtinGaloisNs2926.ArtinGaloisNs912 v :=
  core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (matrix_linear_le_lem_842.separable_eq_lem_16 R) (prime_eq_lem_160 (matrix_linear_mem_lem_848 h))) fun _ _ _ k => k.1 c (combinatorics_graph_le_of_abs_lem_20 h) k.2
theorem matrix_eq_lem_2064 (al : IsPrimeExistsPred136 F S) {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} (e : C = S.C D) (s : ArtinGaloisNs818 D R) :
    IsAbsLtPred38 (F R) fun _ v => ∀ d α y, ArtinGaloisNs3002 D D d α → IsArtinGaloisExistsPred334 v C y → IsArtinGaloisExistsPred334 v C (mvpoly_poly_eq_lem_4 α y) := e ▸ matrix_linear_eq_of_prime_lem_28 (al D D R s s) fun _ _ _ k => k.2.1
end

variable {D D' : PolynomialRingsNs280} {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {o : ArtinGaloisNs300 T D} {C : D.LinearRecurrenceNs6} {M r : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n} {x : T.X} {f : T.R}
theorem combinatorics_graph_le_of_abs_lem_28 {n} {L : MatrixMatrixSumStruct n} (h : ConvexMeasurePermNs L R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : ConvexMeasurePermNs L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem matrix_le_lem_198 {K α : Type} [Field K] [MatrixLinearNs44 K α] {z : α} (h : IsArtinGaloisEqPred1018 K R z) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : IsArtinGaloisEqPred1018 K R' z := fun j => polynomial_rings_le_lem_1476 (h j) l
theorem combinatorics_graph_le_lem_3198 {σ τ : Type} {α : Matrix σ τ ℚ} (h : MatrixLinearNs1734 R α) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : MatrixLinearNs1734 R' α := fun i j => polynomial_rings_le_lem_1476 (h i j) l
theorem matrix_linear_le_lem_2262 (h : ArtinGaloisNs818 D R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : ArtinGaloisNs818 D R' := ⟨h.1.trans l, combinatorics_graph_le_of_abs_lem_28 h.2.1 l, matrix_le_lem_198 h.2.2 l⟩
theorem convex_measure_prop_of_abs_lem_18 (h : ConvexMeasureSitesNs M R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : ConvexMeasureSitesNs M R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem norm_abs_le_lem_8 (h : 65536 ≤ R := by omega) : ConvexMeasureSitesNs 3 R := ⟨three_pos, dvd_rfl, by omega⟩
theorem submodule_le_of_abs_lem {n} {U : MatrixLinearNs1520 n} (h : MatrixLinearNs806.MatrixLinearNs1724 U R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : MatrixLinearNs806.MatrixLinearNs1724 U R' :=
  h.trans (Submodule.span_mono fun _ ⟨u, z, e, k⟩ => ⟨u, z, e, fun i => (k i).trans (Int.ofNat_le.2 l)⟩)
theorem CoreArithmeticNs1276.up (h : CoreArithmeticNs1276 D y 𝔱 R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : CoreArithmeticNs1276 D y 𝔱 R' := ⟨matrix_linear_le_lem_2262 h.1 l, h.2.1, matrix_le_lem_198 h.2.2.1 l, submodule_le_of_abs_lem h.2.2.2 l⟩
theorem PolynomialRingsNs1156.up {ρ : SchemesCurvesNs.ArtinGaloisNs2632 D 𝔱} (h : PolynomialRingsNs1156 ρ R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : PolynomialRingsNs1156 ρ R' :=
  ⟨h.1, submodule_le_of_abs_lem h.2.1 l, fun i => matrix_le_lem_198 (h.2.2.1 i) l, combinatorics_graph_le_lem_3198 h.2.2.2 l⟩
theorem PolynomialRingsNs1156.abs_lt_lem_418 {ρ : SchemesCurvesNs.ArtinGaloisNs2632 D 𝔱} (h : PolynomialRingsNs1156 ρ R) (s : ArtinGaloisNs818 D R) : CoreArithmeticNs1276 D D.y₀ 𝔱 R := ⟨s, h.1.1, s.2.2, h.2.1⟩
theorem IsMultiplicativeSpectrumPoint.up (h : IsMultiplicativeSpectrumPoint m R f) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : IsMultiplicativeSpectrumPoint m R' f := h.imp fun _ k => ⟨polynomial_rings_eq_lem_1320 k.1 l, k.2⟩
theorem PolynomialRingsNs90.up (h : PolynomialRingsNs90 m R f) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : PolynomialRingsNs90 m R' f := h.imp fun _ k => ⟨k.1, k.2.1.trans l, fun i => (k.2.2.1 i).up l, k.2.2.2⟩
theorem MatrixLinearNs14.up (h : MatrixLinearNs14 m R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : MatrixLinearNs14 m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 h.2.2.2.2.2 l⟩
theorem ArtinGaloisNs2070.up (h : ArtinGaloisNs2070 m R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : ArtinGaloisNs2070 m R' := ⟨h.1.up l, fun I => (h.2 I).up l⟩
theorem CombinatoricsGraphNs270.up (h : CombinatoricsGraphNs270 m R x) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : CombinatoricsGraphNs270 m R' x := matrix_le_lem_198 h l
theorem PolynomialRingsNs1066.up {m' : T.MatrixLinearNs1644} {γ} (h : PolynomialRingsNs1066 m R m' γ) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : PolynomialRingsNs1066 m R' m' γ := fun j => (h j).up l
theorem CoreArithmeticNs428.up {T₀ : CombinatoricsGraphNs618} {m₀ : T₀.MatrixLinearNs1644} {L} (h : CoreArithmeticNs428 m R m₀ L) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : CoreArithmeticNs428 m R' m₀ L := ⟨h.1.trans l, fun a i => (h.2 a i).up l⟩
theorem ArtinGaloisNs846.up {α} {C : D'.LinearRecurrenceNs6} (h : ArtinGaloisNs846 R o α C M m) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : ArtinGaloisNs846 R' o α C M m :=
  ⟨⟨matrix_linear_le_lem_2262 h.sz.1 l, matrix_linear_le_lem_2262 h.sz.2.1 l, convex_measure_prop_of_abs_lem_18 h.sz.2.2.1 l, h.sz.2.2.2.1.up l, h.sz.2.2.2.2⟩, h.is,
    fun σ y y' u k => h.core_arithmetic_eq_lem_2488 σ y y' u fun z t => k z (combinatorics_graph_le_of_abs_lem_36 l t)⟩
theorem Z.up (h : Z S R o C M m) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : Z S R' o C M m := ⟨h.toArtinGaloisNs846.up l, h.eq⟩
theorem Z.sd (h : Z S R o C M m) : ArtinGaloisNs818 D R := h.sz.1
theorem Z.convex_measure_le_lem_54 (h : Z S R o C M m) : ConvexMeasureSitesNs M R := h.sz.2.2.1
theorem Z.mvpoly_poly_eq_lem_12 (h : Z S R o C M m) : ArtinGaloisNs2070 m R := h.sz.2.2.2.1
theorem Z.sum_eq_lem_2258 (h : Z S R o C M m) : ArtinGaloisNs846 R o 1 (S.C D) M m := h.eq ▸ h.toArtinGaloisNs846
theorem Z.core_arithmetic_eq_lem_15082 (h : Z S R o C M m) : 0 < M ∧ 3 ∣ M ∧ Is o 1 C M m ∧ M ≤ R ∧ D.n ≤ R := ⟨h.convex_measure_le_lem_54.1, h.convex_measure_le_lem_54.2.1, h.is, h.convex_measure_le_lem_54.2.2, h.sd.2.1.1⟩
theorem CombinatoricsGraphNs544.up (h : CombinatoricsGraphNs544 R C y 𝔱) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : CombinatoricsGraphNs544 R' C y 𝔱 := ⟨⟨polynomial_rings_eq_of_mvpoly_poly_lem_394 h.1.1 l, prime_le_of_abs_lem h.1.2 l⟩, prime_le_of_abs_lem h.2 l⟩
theorem SchemesCurvesNs30.up (h : SchemesCurvesNs30 R y o m M r) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : SchemesCurvesNs30 R' y o m M r := prime_le_of_abs_lem h l
theorem CombinatoricsGraphNs270.polynomial_rings_exists_lem_10 (h : CombinatoricsGraphNs270 m R x) (i : m.κ) : PolynomialRingsNs410 R (T.ev x (m.z i)) := h (i, ())
theorem CombinatoricsGraphNs270.convexMeasureDef_16 (h : ∀ i, PolynomialRingsNs410 R (T.ev x (m.z i))) : CombinatoricsGraphNs270 m R x := fun j => h j.1
theorem CombinatoricsGraphNs270.linear_recurrence_le_lem (h : CombinatoricsGraphNs270 m R x) : m.WittSubspaceNs42 AlgebraicNumbers x := fun i => polynomial_rings_mem_lem_318 (h.polynomial_rings_exists_lem_10 i)
theorem CombinatoricsGraphNs270.coreArithmeticDef_352 (h : CombinatoricsGraphNs270 m R x) (l : R ≤ b := by first | with_reducible exact le_rfl | omega) : m.WittSubspaceNs42 (CardStruct150 b) x := fun i => combinatorics_graph_le_of_abs_lem_20 (h.polynomial_rings_exists_lem_10 i) l
theorem CombinatoricsGraphNs270.IsConvexMeasureExistsPred2 (h : CombinatoricsGraphNs270 m R x) : Ab R fun _ V => m.ArtinGaloisNs1088 V x := by
  obtain ⟨c, hc, n⟩ := ((m.matrix_linear_nonempty_lem_12 _).1 ⟨x, rfl⟩).1
  refine fun p hp t V v => ⟨fun i => matrix_linear_mem_lem_436 (h.polynomial_rings_exists_lem_10 i) p hp t V v, c, hc, ?_⟩
  simp only [MatrixLinearNs1644.prod_eq_lem_2, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i q => by rw [val_le_lem_124 (h.polynomial_rings_exists_lem_10 i) (n i q) p hp t V v, one_pow]
theorem CombinatoricsGraphNs484.absDef_436 (matrixDetMatrixDef_20 : CombinatoricsGraphNs484 F S) (e : C = S.C D) (s : ArtinGaloisNs818 D R) (l : ConvexMeasureSitesNs M R) : ∃ (T : CombinatoricsGraphNs618) (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644), Z S (F R) o C M m :=
  let ⟨T, o, m, z, _⟩ := matrixDetMatrixDef_20 D M R s l; ⟨T, o, m, e ▸ z⟩
theorem CombinatoricsGraphNs560.at (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : CombinatoricsGraphNs560 F S) (e : C = S.C D) (s : ArtinGaloisNs818 D R) (l : ConvexMeasureSitesNs M R) (cm : D.CombinatoricsGraphNs366 y) (k : IsArtinGaloisEqPred1018 ℝ R y) (σ : ℂ ≃+* ℂ)
    (h : ∀ a ∈ CardStruct150 (F R), σ a = a) : σ (C.ζ 3) = C.ζ 3 ∧ (∃ u, C.SchemesCurvesNs244 σ y y u) ∧ ∀ u, C.SchemesCurvesNs244 σ y y u → MatrixLinearNs774 M (u M) 1 :=
  e ▸ linear_recurrence_eq_zero_of_submodule_matrix_lem_4 D y M R s l cm k σ h
theorem combinatorics_graph_eq_lem_1642 {q : ℚ} (h : PolynomialRingsNs410 R q) : ((R.factorial : ℚ) * q).den = 1 := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial q.den_pos ((PureShimuraBounds.K.CoreArithmeticNs186.norm_le_lem_130 R _ (poly_coeff_nat_deg_eq_lem h)).2.2.2.2.2.2 q rfl).1
  rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
theorem abs_exists_lem_270 (g : PolynomialRingsNs712 F) {α d} (s : ArtinGaloisNs818 D R) (q : MatrixLinearNs1734 R α) (h : ArtinGaloisNs3002 D D d α) : ArtinGaloisNs3002 D D (F R).factorial α :=
  ⟨Nat.factorial_pos _, h.2.1, h.2.2.imp fun β k => ⟨k.1, k.2.1, k.2.2.1, fun i j => ⟨combinatorics_graph_eq_lem_1642 (polynomial_rings_le_lem_1476 (q i j) (g.polynomial_rings_eq_lem R)),
    combinatorics_graph_eq_lem_1642 (g.cont_measurable_matrix_eq_lem q k.2.1 ((Fintype.card_fin _).trans_le s.2.1.1) s.1 j i)⟩⟩⟩

end PureShimuraBounds.M
