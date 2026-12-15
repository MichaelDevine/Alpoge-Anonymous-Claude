import Proofs.ArtinGalois.MatrixLinearNs618MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1796MvpolyPolyTot

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.MatrixLinearNs618
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 convex_measure_le_lem_54)
open MatrixLinearNs806 (matrix_norm_iff_of_prime_lem artin_galois_eq_lem_6518 matrix_eq_lem_450 core_arithmetic_dvd_lem_168 matrix_dvd_lem_12 core_arithmetic_eq_lem_21510 matrixLinearDef_1564 matrix_abs_lt_lem_2)
open CoreArithmeticNs1734.K (core_arithmetic_le_lem_6248)
variable {D : PolynomialRingsNs280} {n M N Q R p j : ℕ} {γ β : matrixLinearDef_768 D.n} {v : CoreArithmeticNs226 p} {V : ValuationSubring ℂ} {U U' : CoreArithmeticNs1920 D.n ℤ}

def MatrixLinearNs942 (N : ℕ) (U : CoreArithmeticNs1920 D.n ℤ) : Prop := ∀ z : CoreArithmeticNs1920 D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) → MatrixLinearNs774 N (U * z) (z * U)
theorem matrix_linear_mem_lem_2506 {z : CoreArithmeticNs1920 D.n ℂ} (a : ∀ i j, IsAlgebraic ℚ (z i j)) (c : MatrixLinearNs826.MatrixLinearNs1796.LinearRecurrenceNs142 D z) :
    IsPrimeValExistsPred4 fun _ V => ∀ N (U : CoreArithmeticNs1920 D.n ℤ), MatrixLinearNs942 N U → ∀ i j, (coeff_sum_mem_lem_80 (core_arithmetic_eq_lem_5790 U) * z - z * coeff_sum_mem_lem_80 (core_arithmetic_eq_lem_5790 U) : CoreArithmeticNs1920 D.n ℂ) i j ∈ CoreArithmeticNs1746 V N := by
  let W := Submodule.span ℚ (Set.range fun q : _ × _ => z q.1 q.2)
  have : FiniteDimensional ℚ W := .span_of_finite ℚ (Set.finite_range _)
  let b := Module.finBasis ℚ W
  choose φ hφ using fun k => LinearMap.exists_extend (b.coord k)
  choose d w _ d0 hw _ using fun k => MatrixLinearNs806.core_arithmetic_exists_lem_184 (z.map (φ k)) (z.map (φ k))
  have d1 : ∀ k, (d k : ℂ) ≠ 0 := fun k => Nat.cast_ne_zero.2 (d0 k).ne'
  have e : z = ∑ k, ((b k).1 / d k) • coeff_sum_mem_lem_80 (core_arithmetic_eq_lem_5790 (w k)) := Matrix.ext fun i j => by
    have := congrArg Subtype.val (b.sum_repr ⟨z i j, Submodule.subset_span ⟨(i, j), rfl⟩⟩)
    rw [Submodule.coe_sum] at this
    rw [Matrix.sum_apply]
    refine this.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [show core_arithmetic_eq_lem_5790 (w k) = _ from hw k, ← b.coord_apply, ← show φ k (z i j) = _ from LinearMap.congr_fun (hφ k) ⟨z i j, _⟩]
    simp [Rat.smul_def]; field_simp [d1 k]
  have mvpolyPolyDef_574 : ∀ k x, w k * ad D.L ℤ x = ad D.L ℤ x * w k := fun k x => CoreArithmeticNs1734.K.matrix_eq_lem_362 (show core_arithmetic_eq_lem_5790 _ = core_arithmetic_eq_lem_5790 _ by
    have := c (Int.cast ∘ x)
    rw [show ad D.L ℂ (Int.cast ∘ x) = (ad D.L ℤ x).map Int.cast from Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, -zsmul_eq_mul]] at this
    rw [map_mul, map_mul, show core_arithmetic_eq_lem_5790 (w k) = _ from hw k, smul_mul_assoc, mul_smul_comm]
    refine congrArg _ (Matrix.ext fun i j => ?_)
    have := congrArg (fun A => φ k (A i j)) this
    simp only [mul_apply, map_apply, mul_comm (z _ _), ← zsmul_eq_mul, map_sum, map_zsmul] at this
    simpa [mul_apply, mul_comm] using this.symm)
  refine matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_12162 fun k => matrix_linear_mem_lem_436 (c := (b k).1 / d k) (mem_algebraicClosure_iff.1 (div_mem ((Submodule.span_le
    (p := AlgebraicNumbers.toSubalgebra.toSubmodule)).2 (by rintro _ ⟨q, rfl⟩; exact mem_algebraicClosure_iff.2 (a _ _)) (b k).2)
      (natCast_mem _ _)))) fun p V _ _ h N U k i j => ?_
  rw [e, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine sum_mem fun t _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact witt_subspace_ne_zero_lem_262 (h t) (artin_galois_mem_lem_350 (k _ (mvpolyPolyDef_574 t)) i j)
def CoreArithmeticNs782 (V : ValuationSubring ℂ) (N : ℕ) (U : CoreArithmeticNs1920 D.n ℤ) : Prop := ∀ x, (∀ i, x i ∈ V) → MatrixLinearNs650 D x → ∃ x', (∀ i, x' i ∈ V) ∧ MatrixLinearNs650 D x' ∧
  ∀ i, (coeff_sum_mem_lem_80 (core_arithmetic_eq_lem_5790 U) *ᵥ x - x') i ∈ CoreArithmeticNs1746 V N
theorem sum_iff_lem (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (D : PolynomialRingsNs280) : IsPrimeValExistsPred4 fun _ V => ∀ N (U : CoreArithmeticNs1920 D.n ℤ), MatrixLinearNs942 N U → CoreArithmeticNs782 V N U := by
  obtain ⟨e, matrix_linear_eq_lem_2184, al, -⟩ := tensor_liouville_eq_lem D
  have ce := (MatrixLinearNs826.MatrixLinearNs1796.combinatoricsGraphDef_12 matrix_linear_eq_lem_2184).map Complex.ofRealHom
  replace al : ∀ i j, IsAlgebraic ℚ (e.map Complex.ofRealHom i j) := fun i j => (al i j).algebraMap
  refine matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 (matrix_linear_mem_lem_2506 al ce) (matrix_linear_eq_lem_12162 fun q : _ × _ => matrix_linear_mem_lem_436 (al q.1 q.2))) fun p V _ _ ⟨a, b⟩ N U c x wittSubspaceDef_836 IsNormNormLePred => ?_
  have z : e.map Complex.ofRealHom *ᵥ x = 0 := L.matrix_linear_eq_zero_lem_210 D.mem (by
    rw [ce.ad, ← ce]
    refine Matrix.ext fun i k => congrFun (f := ad D.L ℂ x *ᵥ mvpoly_poly_eq_lem_10 (e.col k)) (g := 0) ?_ i
    rw [L.matrix_eq_lem_1910, neg_eq_zero, ← mulVec_single_one]
    have := (matrix_linear_eq_lem_2184.2 (Pi.single k 1)).1
    generalize e *ᵥ Pi.single k 1 = t at this
    induction this using Submodule.span_induction with
    | mem y h => exact IsNormNormLePred y h
    | zero => rw [show mvpoly_poly_eq_lem_10 (0 : IsPolynomialRingsEqPred490 D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, L.sum_eq_zero_lem_176, zero_mulVec]
    | add s t _ _ h h' => rw [show mvpoly_poly_eq_lem_10 (s + t) = mvpoly_poly_eq_lem_10 s + mvpoly_poly_eq_lem_10 t from funext fun _ => Complex.ofReal_add _ _, L.matrix_linear_eq_lem_7480, add_mulVec, h, h', add_zero]
    | smul s t _ h => rw [show mvpoly_poly_eq_lem_10 (s • t) = (s : ℂ) • mvpoly_poly_eq_lem_10 t from funext fun _ => Complex.ofReal_mul _ _, L.matrix_linear_eq_zero_lem_1314, smul_mulVec, h, smul_zero])
  have artin_galois_eq_lem_1126 := artin_galois_mem_lem_1150 (artin_galois_mem_lem_632 U) wittSubspaceDef_836
  refine ⟨coeff_sum_mem_lem_80 (core_arithmetic_eq_lem_5790 U) *ᵥ x - e.map Complex.ofRealHom *ᵥ coeff_sum_mem_lem_80 (core_arithmetic_eq_lem_5790 U) *ᵥ x, fun i => sub_mem (artin_galois_eq_lem_1126 i) (artin_galois_mem_lem_1150 (fun i k => b (i, k)) artin_galois_eq_lem_1126 i),
    fun y h => ?_, fun i => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec _ _ (e.map _), PolynomialRingsNs280.artinGaloisDef_152, ce, ← ce.ad, show e.map Complex.ofRealHom *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y from
      (L.matrix_linear_eq_of_matrix_lem_1158 e y).symm.trans (congrArg mvpoly_poly_eq_lem_10 (matrix_linear_eq_lem_2184.1 y h)), sub_self]
  · have := neg_mem (artin_galois_mem_lem_394 (a N U c) wittSubspaceDef_836 i)
    rwa [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, z, mulVec_zero, zero_sub, Pi.neg_apply, neg_neg, ← sub_sub_cancel (coeff_sum_mem_lem_80 (core_arithmetic_eq_lem_5790 U) *ᵥ x)
      (_ *ᵥ _)] at this
theorem matrix_linear_eq_lem_7768 (c : CoreArithmeticNs782 v.V (p ^ j) U) (A : CoreArithmeticNs1920 D.n ℤ) (h : MatrixLinearNs2764 v D j (core_arithmetic_eq_lem_5790 γ.1) 1) : MatrixLinearNs2764 v D j (core_arithmetic_eq_lem_5790 (A * γ.1 * U)) (core_arithmetic_eq_lem_5790 (A * U)) :=
  combinatorics_graph_iff_lem_384.2 fun x wittSubspaceDef_836 IsNormNormLePred => by
    obtain ⟨x', a, b, e⟩ := c x wittSubspaceDef_836 IsNormNormLePred
    have := artin_galois_mem_lem_178 (artin_galois_mem_lem_632 A) fun i => add_mem (sub_mem (artin_galois_mem_lem_178 (artin_galois_mem_lem_632 γ.1) e i) (e i)) (artin_galois_iff_lem_202.1 h x' a b i)
    convert this using 3
    simp only [map_mul, ← mulVec_mulVec, ← mulVec_sub]
    congr 1; ext i; simp only [mulVec_sub, Pi.sub_apply]; ring
theorem zmod_eq_lem_120 {α β δ : CoreArithmeticNs1920 D.n ℚ} (a : MatrixLinearNs2764 v D j α β) (b : MatrixLinearNs2764 v D j β δ) : MatrixLinearNs2764 v D j α δ := combinatorics_graph_iff_lem_384.2 fun x m c i => by
  simpa using add_mem (combinatorics_graph_iff_lem_384.1 a x m c i) (combinatorics_graph_iff_lem_384.1 b x m c i)
abbrev card_iff_lem_18 (N : ℕ) : CoreArithmeticNs1920 n ℤ →+* CoreArithmeticNs1920 n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem matrix_linear_iff_lem_260 {A B : CoreArithmeticNs1920 n ℤ} : MatrixLinearNs774 N A B ↔ card_iff_lem_18 N A = card_iff_lem_18 N B := matrix_norm_iff_of_prime_lem
theorem matrix_linear_eq_lem_278 {A B U U' : CoreArithmeticNs1920 n ℤ} (i : MatrixLinearNs774 N (U * U') 1) (c : MatrixLinearNs774 N (U * A) (B * U)) : MatrixLinearNs774 N B (U * A * U') := by
  rw [matrix_linear_iff_lem_260] at *
  rw [map_mul, c, ← map_mul, mul_assoc, map_mul, i, map_one, mul_one]
theorem matrix_linear_eq_lem_12434 {A B U U' : CoreArithmeticNs1920 n ℤ} (i : MatrixLinearNs774 N (U * U') 1) (i' : MatrixLinearNs774 N (U' * U) 1) (c : MatrixLinearNs774 N (U * A) (B * U)) : MatrixLinearNs774 N (U' * B) (A * U') := by
  have := matrix_linear_eq_lem_278 i c
  rw [matrix_linear_iff_lem_260] at *
  rw [map_mul, this, ← map_mul, mul_assoc, ← mul_assoc U', map_mul, i', map_one, one_mul]
theorem core_arithmetic_exists_lem_1254 {A B U U' : CoreArithmeticNs1920 n ℤ} (i : MatrixLinearNs774 N (U * U') 1) (c : MatrixLinearNs774 N (U * A) (B * U)) (a : MatrixLinearNs774 N A 1) : MatrixLinearNs774 N B 1 :=
  core_arithmetic_dvd_lem_168 (matrix_linear_eq_lem_278 i c) (core_arithmetic_dvd_lem_168 (by simpa using matrix_dvd_lem_12 (matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := U)) a) (artin_galois_eq_lem_6518 (A := U'))) i)
theorem mono_exists_lem_10 (d : N * p ^ j ∣ R) (i : MatrixLinearNs774 R (U * U') 1) (c : MatrixLinearNs774 R (U * γ.1) (β.1 * U)) (k : CoreArithmeticNs782 v.V (p ^ j) U') (b : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 M)
    (a : γ ∈ convex_measure_le_lem_54 v D N j) : β ∈ convex_measure_le_lem_54 v D N j :=
  have d₁ := (Dvd.intro _ rfl).trans d; have d₂ := (Dvd.intro_left _ rfl).trans d
  ⟨core_arithmetic_exists_lem_1084 b (core_arithmetic_exists_lem_1254 (core_arithmetic_eq_lem_21510 d₁ i) (core_arithmetic_eq_lem_21510 d₁ c) (core_arithmetic_mem_lem_1012 a.1)),
    zmod_eq_lem_120 (artin_galois_eq_lem_768 (core_arithmetic_eq_lem_21510 d₂ (matrix_linear_eq_lem_278 i c))) (zmod_eq_lem_120 (matrix_linear_eq_lem_7768 k U a.2) (map_one core_arithmetic_eq_lem_5790 ▸ artin_galois_eq_lem_768 (core_arithmetic_eq_lem_21510 d₂ i)))⟩

variable {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {C : D.LinearRecurrenceNs6} {g g' : T.G} {A : Subgroup T.G} {f : T.R} {σ : ℂ ≃+* ℂ} {y y' : IsPolynomialRingsEqPred490 D.n ℝ}
  {u : ℕ → CoreArithmeticNs1920 D.n ℤ} {Ψ : T.R ≃+* T.R}
theorem matrix_linear_exists_lem_106 (k : C.SchemesCurvesNs244 σ y y' u) (MatrixLinearNs1918 : 0 < R) (LinearRecurrenceNs110 : 3 ∣ M) (d : M ∣ R) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) :
    ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, MatrixLinearNs774 R (u R * γ.1) (β.1 * u R) := by
  obtain ⟨⟨u', wf, -⟩, w, l, -⟩ := matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ y y' u k
  obtain ⟨z, v, n, c⟩ := (matrixLinearDef_1564 C).tot R σ y y' u MatrixLinearNs1918 (LinearRecurrenceNs110.trans d) k _ (C.wf _ _ _ _ (l γ (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 h)).2).1
  obtain ⟨β, b, -, e⟩ := w γ (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 h) z v n
  have := core_arithmetic_dvd_lem_168 (matrix_dvd_lem_12 (matrix_eq_lem_450 c) artin_galois_eq_lem_6518) (e R MatrixLinearNs1918)
  exact ⟨β, core_arithmetic_exists_lem_1084 b (core_arithmetic_exists_lem_1254 (core_arithmetic_eq_lem_21510 d (wf.inv R MatrixLinearNs1918).2) (core_arithmetic_eq_lem_21510 d this) (core_arithmetic_mem_lem_1012 h)), this⟩
theorem sum_eq_lem_20 (tac_step_4 : IsFinrankEqPred26) (is : Is o 1 C M m) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (k : C.SchemesCurvesNs244 σ y y' u) (a : ConvexMeasureNs1594 C o m M σ u Ψ) (q : 0 < Q)
    (hA : ∀ g, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 Q, o.mat g = matrixMatrixDef_106 γ.1 → g ∈ A) (le : A ≤ m.Γ) (hγ : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (hβ : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (e : o.mat g = submoduleZmodDef_2 γ)
    (e' : o.mat g' = submoduleZmodDef_2 β) (c : MatrixLinearNs774 (M * Q) (u (M * Q) * γ.1) (β.1 * u (M * Q))) (r : f ∈ T.polynomial_rings_exists_lem A) (r' : T.ρ g f ∈ T.polynomial_rings_exists_lem A) :
    Ψ (T.ρ g f) = T.ρ g' (Ψ f) := by
  have mv := a.2.2 Q A q hA
  have sum_eq_lem_1098 : ∀ (t : ℂˣ) x i, T.ev (t • x) (m.z i) = t * T.ev x (m.z i) := fun t x i => (m.matrix_linear_mem_lem_1776 i t x).trans (by rw [pow_one])
  have submoduleDef_176 : ∀ {x x'}, T.CombinatoricsGraphNs820 σ Ψ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => core_arithmetic_mem_lem_118 m i g (le a), a.2.1]
  have linear_recurrence_eq_lem_476 : ∀ x x' w, C.SchemesCurvesNs244 σ (o.pr x) (o.pr x') w → MatrixLinearNs774 (M * Q) (w (M * Q)) (u (M * Q)) →
      (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.CombinatoricsGraphNs820 σ Ψ A x x' := fun x x' w a b e => by
    obtain ⟨s, q⟩ := mv x x' w a b
    obtain ⟨I, n, -⟩ := m.core_arithmetic_eq_lem_19028 x'
    obtain rfl : s = 1 := Units.ext ((mul_eq_right₀ (left_ne_zero_of_mul (map_mul (T.ev x') _ _ ▸ n))).1
      ((sum_eq_lem_1098 s x' _).symm.trans ((submoduleDef_176 q _).trans (e _).symm)))
    rwa [one_smul] at q
  have eg : ∀ g ∈ m.Γ, ∀ x i, T.ev (g • x) (m.z i) = T.ev x (m.z i) := fun g a x i => by rw [← T.matrix_linear_eq_lem_3452 g (m.z i) x, core_arithmetic_mem_lem_118 m i g a]
  refine sub_eq_zero.1 ((tac_step_4 T).1 _ fun x' => ?_)
  obtain ⟨x', rfl⟩ := MulAction.surjective g' x'
  obtain ⟨_, w, n, b⟩ := MatrixLinearNs806.CoreArithmeticNs170.polynomial_rings_exists_lem_554 matrix_abs_lt_lem_2 (T := matrixLinearDef_1564 C) k (Nat.mul_pos M0 q) (LinearRecurrenceNs110.mul_right _) _ (o.im.1.le ⟨x', rfl⟩)
  obtain ⟨x, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' w n b
  have matrix_linear_mem_lem_1776 : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [sum_eq_lem_1098, ← submoduleDef_176 q i]
  rw [(o.im.2 x _).2 ⟨Units.map σ.symm.toMonoidHom s⁻¹, rfl⟩] at n
  generalize Units.map σ.symm.toMonoidHom s⁻¹ • x = x at n matrix_linear_mem_lem_1776
  rw [map_sub, T.matrix_linear_eq_lem_3452, linear_recurrence_eq_lem_476 _ _ w n b matrix_linear_mem_lem_1776 f r, linear_recurrence_eq_lem_476 (g • x) _ _ (by
    rw [artin_galois_mem_lem_242 e, artin_galois_mem_lem_242 e']; exact core_arithmetic_exists_lem_754 ((matrix_abs_lt_lem_2 _ (matrixLinearDef_1564 C) _ _ _ _ n).2.2.1 γ (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 hγ)).2 (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 hβ)) (by
      rw [matrix_linear_iff_lem_260] at b c ⊢
      rw [map_mul, map_mul, b, ← mul_assoc, ← map_mul, ← c, ← map_mul, mul_assoc, γ.mul_inv, mul_one]) (fun i => by
    rw [eg _ ((artinGaloisDef_1432 is).2 ⟨_, hγ, e⟩), eg _ ((artinGaloisDef_1432 is).2 ⟨_, hβ, e'⟩), matrix_linear_mem_lem_1776]) _ r', T.matrix_linear_eq_lem_3452, sub_self]

theorem matrix_linear_eq_lem_13798 (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (MatrixLinearSizeNs : MatrixLinearNs806.IsMatrixLinearLtPred) (tac_step_4 : IsFinrankEqPred26) (matrixLinearDef_900 : IsCoprimeExistsPred16) : IsCoprimeIffPred := fun D C M T o m M0 LinearRecurrenceNs110 is => by
  refine matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 (sum_iff_lem tensor_liouville_eq_lem D) (matrixLinearDef_900 D C M T o m M0 LinearRecurrenceNs110 is).2.1) fun p V hp _ ⟨cm, matrixLinearDef_900⟩ lt σ y y' u Ψ N j A k _ a cN l => ?_
  obtain ⟨A', l', abelianHeightsDef_64, -⟩ := matrixLinearDef_900 lt N j cN
  obtain rfl : A = A' := Subgroup.ext fun g => (l g).trans (l' g).symm
  obtain ⟨u', wf, k', -⟩ := (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ y y' u k).1
  have MatrixLinearNs996 := Nat.mul_pos (Nat.pos_of_ne_zero fun z : N = 0 => hp.ne_one (by simpa [z] using cN)) (pow_pos hp.pos j)
  have CoreArithmeticNs3418 : 0 < M * N * p ^ j := mul_assoc M N _ ▸ Nat.mul_pos M0 MatrixLinearNs996
  have MatrixLinearNs1918 := Nat.mul_pos M0 CoreArithmeticNs3418
  have matrix_linear_eq_lem_2250 : ∀ {σ y y' u} R, C.SchemesCurvesNs244 σ y y' u → 0 < R → p ^ j ∣ R → CoreArithmeticNs782 V (p ^ j) (u R) := fun R k r d =>
    cm _ _ fun z c => core_arithmetic_eq_lem_21510 d (MatrixLinearSizeNs D C _ _ _ _ k z c R r)
  have matrix_linear_eventually_of_submodule_lem_4 := fun {γ β g g' f} => sum_eq_lem_20 (γ := γ) (β := β) (g := g) (g' := g') (f := f) tac_step_4 is M0 LinearRecurrenceNs110 k a CoreArithmeticNs3418
    (fun g γ h e => (l g).2 ⟨γ, polynomial_rings_lt_lem_186 h, e⟩) abelianHeightsDef_64.2.1
  have fx : ∀ f, Ψ f ∈ T.polynomial_rings_exists_lem A ↔ f ∈ T.polynomial_rings_exists_lem A := fun f => ⟨fun r g h => ?_, fun r g' h => ?_⟩
  · refine ⟨fx, fun g hg g' hg' h => ?_⟩
    obtain ⟨γ, hγ, e⟩ := (artinGaloisDef_1432 is).1 hg
    obtain ⟨γ', hγ', e'⟩ := (artinGaloisDef_1432 is).1 hg'
    obtain ⟨β, hβ, c⟩ := matrix_linear_exists_lem_106 k MatrixLinearNs1918 LinearRecurrenceNs110 (Dvd.intro _ rfl) hγ
    obtain ⟨b, artin_galois_le_lem_2990⟩ := artin_galois_iff_lem_384 o hβ
    have abs_lt_lem_418 := mul_mem (inv_mem hg') ((artinGaloisDef_1432 is).2 ⟨β, hβ, artin_galois_le_lem_2990⟩)
    obtain ⟨s, coreArithmeticDef_2880, w⟩ := sum_exists_lem_6 (g := g'⁻¹ * b) abelianHeightsDef_64.1 abelianHeightsDef_64.2.1 (fun f r => by
      obtain ⟨f, rfl⟩ := Ψ.surjective f
      replace r := (fx f).1 r
      rw [artin_galois_exists_lem_764, ← matrix_linear_eventually_of_submodule_lem_4 hγ hβ e artin_galois_le_lem_2990 c r fun s a => by
        rw [← artin_galois_exists_lem_764, show s * g = g * (g⁻¹ * s * g) by group, artin_galois_exists_lem_764, r (g⁻¹ * s * g) (abelianHeightsDef_64.2.2.conj_mem' ⟨s, abelianHeightsDef_64.2.1 a⟩ a ⟨g, hg⟩)],
        h f r, ← artin_galois_exists_lem_764, inv_mul_cancel, map_one]; rfl) (o.sec y)
    obtain rfl := inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem (abelianHeightsDef_64.2.1 coreArithmeticDef_2880)) abs_lt_lem_418) (o.sec y) 1 (by rw [mul_smul, w, inv_smul_smul, one_smul]))
    obtain ⟨t, rfl⟩ : ∃ t, β = γ' * t := ⟨γ'⁻¹ * β, by group⟩
    replace coreArithmeticDef_2880 := (polynomial_rings_exists_lem_396 (γ := t) l (by rw [map_mul, artin_galois_le_lem_2990, core_arithmetic_eq_of_det_lem_16, e', ← core_arithmetic_eq_of_det_lem_16, ← map_mul, inv_mul_cancel_left])).1 coreArithmeticDef_2880
    have d : N * p ^ j ∣ M * (M * N * p ^ j) := ⟨M * M, by ring⟩
    have co := (wf.core_arithmetic_ne_zero_lem_468 _ _ MatrixLinearNs1918 d).1
    replace c := core_arithmetic_dvd_lem_168 (matrix_dvd_lem_12 co artin_galois_eq_lem_6518) (core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21510 d c) (matrix_dvd_lem_12 artin_galois_eq_lem_6518 (matrix_eq_lem_450 co)))
    rw [e, e', show matrixMatrixDef_106 _ * submoduleZmodDef_2 γ = core_arithmetic_eq_lem_5790 _ from (map_mul core_arithmetic_eq_lem_5790 _ _).symm, show submoduleZmodDef_2 γ' * matrixMatrixDef_106 _ = core_arithmetic_eq_lem_5790 _ from (map_mul core_arithmetic_eq_lem_5790 _ _).symm]
    refine ⟨?_, zmod_eq_lem_120 (artin_galois_eq_lem_768 (core_arithmetic_eq_lem_21510 (Dvd.intro_left _ rfl) c)) (matrix_linear_eq_lem_7768 (matrix_linear_eq_lem_2250 _ k MatrixLinearNs996 (Dvd.intro_left _ rfl)) γ'.1 coreArithmeticDef_2880.2)⟩
    choose Z IsConvexMeasureExistsPred82 using core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21510 (Dvd.intro _ rfl) c) (matrix_dvd_lem_12 (matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := γ'.1))
      (core_arithmetic_eq_lem_21510 (Dvd.intro_left _ rfl) (core_arithmetic_mem_lem_1012 coreArithmeticDef_2880.1))) artin_galois_eq_lem_6518)
    exact ⟨0, of Z, Matrix.ext fun s t => by simpa using congrArg (Int.cast : ℤ → ℚ) (IsConvexMeasureExistsPred82 s t)⟩
  · obtain ⟨γ, hγ, e⟩ := (l g).1 h
    obtain ⟨A₁, o₁, f₁⟩ := T.val_lt_lem_294 f
    obtain ⟨A₂, o₂, f₂⟩ := T.val_lt_lem_294 (T.ρ g f)
    obtain ⟨Q, q, hQ⟩ := (o.op _).1 ((T.up _ m.op.1).2.1 _ ((T.up _ o₁).2.1 _ o₂))
    have q' := Nat.mul_pos q CoreArithmeticNs3418
    have d : M * N * p ^ j ∣ M * (Q * (M * N * p ^ j)) := ⟨M * Q, by ring⟩
    have hM := core_arithmetic_le_lem_6248 (Dvd.intro _ rfl) hγ.1
    obtain ⟨β, hβ, c⟩ := matrix_linear_exists_lem_106 k (Nat.mul_pos M0 q') LinearRecurrenceNs110 (Dvd.intro _ rfl) hM
    obtain ⟨b, artin_galois_le_lem_2990⟩ := artin_galois_iff_lem_384 o hβ
    exact Ψ.injective ((sum_eq_lem_20 tac_step_4 is M0 LinearRecurrenceNs110 k a q' (fun g γ h => hQ g γ (core_arithmetic_le_lem_6248 (Dvd.intro _ rfl) h)) inf_le_left hM hβ e artin_galois_le_lem_2990 c
      (fun g a => f₁ g a.2.1) fun g a => f₂ g a.2.2).trans (r b ((l b).2 ⟨β, mono_exists_lem_10 d (wf.inv _ (Nat.mul_pos M0 q')).2 c
        (matrix_linear_eq_lem_2250 _ k' (Nat.mul_pos M0 q') ((Dvd.intro_left _ rfl).trans d)) hβ hγ, artin_galois_le_lem_2990⟩)))
  · obtain ⟨β, hβ, e⟩ := (l g').1 h
    have hM := core_arithmetic_le_lem_6248 (Dvd.intro _ rfl) hβ.1
    obtain ⟨γ, hγ, c⟩ := matrix_linear_exists_lem_106 k' MatrixLinearNs1918 LinearRecurrenceNs110 (Dvd.intro _ rfl) hM
    obtain ⟨g, eg⟩ := artin_galois_iff_lem_384 o hγ
    have := r g ((l g).2 ⟨γ, mono_exists_lem_10 (Dvd.intro_left _ rfl) (wf.inv _ MatrixLinearNs1918).1 c (matrix_linear_eq_lem_2250 _ k MatrixLinearNs1918 ⟨M * (M * N), by ring⟩) hγ hβ, eg⟩)
    rw [← matrix_linear_eventually_of_submodule_lem_4 hγ hM eg e (matrix_linear_eq_lem_12434 (wf.inv _ MatrixLinearNs1918).1 (wf.inv _ MatrixLinearNs1918).2 c) r (this.symm ▸ r), this]
end PureShimura.MatrixLinearNs832.MatrixLinearNs618
