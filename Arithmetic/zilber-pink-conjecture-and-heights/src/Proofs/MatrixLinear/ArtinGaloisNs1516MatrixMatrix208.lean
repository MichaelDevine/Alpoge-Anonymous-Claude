import Proofs.MatrixLinear.ArtinGaloisNs1516MvpolyPolyMvpoly

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.ArtinGaloisNs1516
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A PureShimura.CoreArithmeticNs3740.U PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 Submodule
open MatrixLinearNs826.MatrixLinearNs1796 (LinearRecurrenceNs142 matrix_linear_mem_lem_1022 core_arithmetic_prop_of_tendsto_lem_2 derivDef_58)
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 CoreArithmeticNs4008 ConvexMeasureGenNs)
open N.A (CoreArithmeticNs2378 SchemesCurvesNs156 matrix_linear_le_lem_2160)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 ideal_eq_lem_78)
open NormedSpace (exp)
open scoped N.CoreArithmeticNs3758
section
variable {n W : ℕ} {D H : PolynomialRingsNs280} {l : CoreArithmeticNs1920 D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : IsPolynomialRingsEqPred490 D.n ℝ} {q : ℚ}
  {y : IsPolynomialRingsEqPred490 H.n ℝ} {γ : matrixLinearDef_768 D.n} {γ' : matrixLinearDef_768 H.n}
abbrev matrixMatrixDef_208 {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) : Matrix (Fin a) (Fin b) ℚ := A.map (Int.cast : ℤ → ℚ)
theorem matrix_eq_lem_2654 {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (B : Matrix (Fin b) (Fin c) ℤ) : matrixMatrixDef_208 (A * B) = matrixMatrixDef_208 A * matrixMatrixDef_208 B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_linear_eq_of_matrix_lem_514 {a b : ℕ} : Function.Injective (matrixMatrixDef_208 : Matrix (Fin a) (Fin b) ℤ → _) := map_injective Int.cast_injective
theorem core_arithmetic_eq_of_coprime_norm_lem {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} (h : IsMatrixMatrixExistsPred24 1 A) : ∃ B, matrixMatrixDef_208 B = A := let ⟨q, _, l, k⟩ := h
  ⟨of fun i j => (A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 ((by omega : q = 1) ▸ k i j))⟩
theorem matrix_zmod_iff_lem_18 {n M : ℕ} {A : CoreArithmeticNs1920 n ℤ} : MatrixLinearNs774 M A 1 ↔ ∃ B, matrixMatrixDef_208 A = 1 + (M : ℚ) • matrixMatrixDef_208 B := ⟨fun h => by
    choose B e using h
    exact ⟨of B, Matrix.ext fun i j => by simp [sub_eq_iff_eq_add'.1 (e i j), one_apply]⟩,
  fun ⟨B, e⟩ i j => ⟨B i j, Int.cast_injective (α := ℚ) (by simpa [one_apply, sub_eq_iff_eq_add'] using congrFun₂ e i j)⟩⟩
theorem matrix_linear_exists_lem_1124 {g g' s : CoreArithmeticNs1920 D.n ℚ} {M : ℕ} (i : D.Hom D g) (e : g * g' = 1) (d' : IsMatrixMatrixExistsPred24 1 g') (d : IsMatrixMatrixExistsPred24 1 s) (k : g = 1 + (M : ℚ) • s) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, matrixMatrixDef_106 γ = g := by
  obtain ⟨⟨B, rfl⟩, S, rfl⟩ := core_arithmetic_eq_of_coprime_norm_lem d', core_arithmetic_eq_of_coprime_norm_lem d
  obtain ⟨A, rfl⟩ : ∃ A, matrixMatrixDef_208 A = g := ⟨1 + of fun i j => M * S i j, k ▸ Matrix.ext fun i j => by simp [one_apply]⟩
  have j : D.MatrixLinearNs62 D (matrixMatrixDef_208 A) := ⟨tensor_liouville_prop_lem_2.2 (.of_mul_eq_one _ e), rfl, i⟩
  replace e : A * B = 1 := matrix_linear_eq_of_matrix_lem_514 ((matrix_eq_lem_2654 _ _).trans (e.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm))
  have z : ∀ x, matrixMatrixDef_208 (ad D.L ℤ x) = ad D.L ℚ (submoduleDef_248 x) := fun x => Matrix.ext fun i j => by simp [ad, submoduleDef_248, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨⟨A, B, e, mul_eq_one_comm.1 e⟩, ((card_abs_eq_lem_4 D M).1 _).2 ⟨⟨fun x => matrix_linear_eq_of_matrix_lem_514 ?_, ?_⟩, matrix_zmod_iff_lem_18.2 ⟨S, k⟩⟩, rfl⟩
  · rw [matrix_eq_lem_2654, matrix_eq_lem_2654, z, z, i.1]; exact congrArg (ad D.L ℚ · * _) (funext fun i => by simp [submoduleDef_248, mulVec, dotProduct])
  exact (congrArg (·.mulVec '' D.X) (Top.MatrixLinearNs2288.submodule_matrix_iff_lem_26 A)).symm.trans ((Set.image_subset_iff.2 i.2).antisymm (bij_subset_lem j).2)
theorem core_arithmetic_mem_lem_410 {M : ℕ} (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : D.MatrixLinearNs62 D (matrixMatrixDef_106 γ) ∧ ∃ B, matrixMatrixDef_106 γ = 1 + (M : ℚ) • matrixMatrixDef_208 B :=
  let a := ((card_abs_eq_lem_4 D M).1 γ).1 m; ⟨(card_abs_eq_lem_4 D M).2 γ a.1, matrix_zmod_iff_lem_18.1 a.2⟩
theorem matrix_linear_mem_lem_2120 (γ : matrixLinearDef_768 n) : matrixMatrixDef_106 γ * matrixMatrixDef_106 γ⁻¹ = 1 ∧ matrixMatrixDef_106 γ⁻¹ * matrixMatrixDef_106 γ = 1 := matrix_linear_eq_lem_8980 γ
theorem matrix_eq_lem_272 {A : Matrix (Fin D.n) (Fin H.n) ℚ} (e : matrixMatrixDef_106 γ * A = A * matrixMatrixDef_106 γ') : matrixMatrixDef_106 γ⁻¹ * A = A * matrixMatrixDef_106 γ'⁻¹ := by
  rw [← Matrix.mul_one (_ * A), ← (matrix_linear_mem_lem_2120 γ').1, ← Matrix.mul_assoc, Matrix.mul_assoc _ A, ← e, ← Matrix.mul_assoc, (matrix_linear_mem_lem_2120 γ).2,
    Matrix.one_mul]
theorem matrix_linear_eq_of_matrix_lem_470 {A : Matrix (Fin D.n) (Fin H.n) ℚ} {δ δ'} (e : matrixMatrixDef_106 γ * A = A * matrixMatrixDef_106 γ') (f : matrixMatrixDef_106 δ * A = A * matrixMatrixDef_106 δ') :
    matrixMatrixDef_106 (γ * δ) * A = A * matrixMatrixDef_106 (γ' * δ') := by
  rw [show matrixMatrixDef_106 (γ * δ) = matrixMatrixDef_106 γ * matrixMatrixDef_106 δ from matrix_eq_lem_940 _ _, show matrixMatrixDef_106 (γ' * δ') = matrixMatrixDef_106 γ' * matrixMatrixDef_106 δ' from matrix_eq_lem_940 _ _, Matrix.mul_assoc, f,
    ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem matrix_linear_eq_of_matrix_lem_550 {a b : ℕ} {A : CoreArithmeticNs1920 a ℚ} {B : CoreArithmeticNs1920 b ℚ} {C : Matrix (Fin a) (Fin b) ℚ} (e : A * C = C * B) (u) :
    submoduleMatrixMatrixDef_2 A *ᵥ submoduleMatrixMatrixDef_2 C *ᵥ u = submoduleMatrixMatrixDef_2 C *ᵥ submoduleMatrixMatrixDef_2 B *ᵥ u := by rw [mulVec_mulVec, mulVec_mulVec, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, e]
theorem matrix_linear_eq_lem_6006 (γ : matrixLinearDef_768 n) (u) : arithmeticAction γ u = submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ) *ᵥ u := congrArg (· *ᵥ u) (matrix_eq_lem_926 γ).symm
variable (D l) in
def MatrixLinearNs332 : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ) where
  carrier := {z | submoduleMatrixMatrixDef_2 l *ᵥ z = z ∧ ∀ a, submoduleMatrixMatrixDef_2 l *ᵥ a = a → ⁅a, z⁆ = 0}
  add_mem' u v := ⟨by rw [mulVec_add, u.1, v.1], fun a e => by rw [lie_add, u.2 a e, v.2 a e, add_zero]⟩
  zero_mem' := ⟨mulVec_zero _, fun a _ => lie_zero a⟩
  smul_mem' _ _ u := ⟨by rw [mulVec_smul, u.1], fun a e => by rw [lie_smul, u.2 a e, smul_zero]⟩
theorem core_arithmetic_exists_lem_600 (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (e : matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ) {x} (h : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) {z} (a : z ∈ abelianHeightsDef_72 D.n) (b : z ∈ MatrixLinearNs332 D l) :
    submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ) *ᵥ z = z := by
  obtain ⟨i, B, k⟩ := core_arithmetic_mem_lem_410 m
  have r := (det_mem_lem_34 i).1
  have C := matrix_linear_le_lem_368 h.1
  have g : ∀ z ∈ MatrixLinearNs332 D l, submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ) *ᵥ z ∈ MatrixLinearNs332 D l := fun z b => ⟨by rw [← matrix_linear_eq_of_matrix_lem_550 e, b.1], fun a f => by
    rw [← one_mulVec a, ← matrix_eq_lem_870, ← (matrix_linear_mem_lem_2120 γ).1, matrix_eq_lem_2850, ← mulVec_mulVec]
    exact (matrix_linear_eq_lem_9224 r _ _).symm.trans (by rw [b.2 _ (by rw [← matrix_linear_eq_of_matrix_lem_550 (matrix_eq_lem_272 e), f]), mulVec_zero])⟩
  have q : ∀ u, ∀ z ∈ MatrixLinearNs332 D l, 𝐐[D, x] (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ) *ᵥ u) (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ) *ᵥ z) = 𝐐[D, x] u z := fun u z b => by
    rw [matrix_linear_le_lem_390 ((g z b).2 x h.2), matrix_linear_le_lem_390 (b.2 x h.2)]; exact congrArg _ (matrix_linear_eq_lem_10018 r u z)
  induction o : ⌊𝐐[D, x] z z⌋₊ using Nat.strong_induction_on generalizing z with | _ o ih =>
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ : ∃ w ∈ abelianHeightsDef_72 D.n, submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ) *ᵥ z - z = (3 : ℝ) • w := ⟨_, matrix_linear_exists_lem_392 B a, by
    rw [k, matrix_eq_lem_938, matrix_eq_lem_870, polynomial_rings_eq_of_matrix_lem_24, Top.MatrixLinearNs2288.submodule_matrix_iff_lem_26, add_mulVec, one_mulVec, add_sub_cancel_left, smul_mulVec]; simp⟩
  have complexAnalyticDef_128 : w ∈ MatrixLinearNs332 D l := (smul_mem_iff _ three_ne_zero).1 (complexAnalyticDef_38 ▸ sub_mem (g z b) b)
  by_contra d
  have p := C.combinatorics_graph_lt_lem (x := z) fun o => d (by rw [o, mulVec_zero])
  have s := C.tensor_liouville_eq_lem_36 (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ) *ᵥ z) z
  obtain ⟨j, t⟩ := matrix_linear_mem_lem_2428 a a
  rw [complexAnalyticDef_38, matrix_linear_le_lem_2160, q z z b] at s
  have := q z w complexAnalyticDef_128
  rw [ih _ (o ▸ (Nat.floor_lt (C.complex_analytic_le_lem_20 w)).2 (by
    rw [natCast_floor_eq_intCast_floor p.le, matrix_linear_le_lem_390 (b.2 x h.2), t, ← Int.cast_neg, Int.floor_intCast, Int.cast_neg, ← t,
      ← matrix_linear_le_lem_390 (b.2 x h.2)]; linarith)) abelianHeightsDef_260 complexAnalyticDef_128 rfl, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, complexAnalyticDef_38] at this
  exact d (sub_eq_zero.1 (by rw [complexAnalyticDef_38, C.core_arithmetic_eq_zero_lem_608 (x := w) (by simpa using this), smul_zero]))
def PolynomialRingsNs988 (D : PolynomialRingsNs280) (l : CoreArithmeticNs1920 D.n ℚ) (W : ℕ) : Set (IsPolynomialRingsEqPred490 D.n ℝ) := {z | z ∈ abelianHeightsDef_72 D.n ∧ z ∈ MatrixLinearNs332 D l ∧ -abs_ne_zero_lem_140 D z z ≤ W}
theorem matrix_linear_le_lem_1942 {W' : ℕ} (w : W ≤ W') : span ℝ (PolynomialRingsNs988 D l W) ≤ span ℝ (PolynomialRingsNs988 D l W') :=
  span_mono fun _ a => ⟨a.1, a.2.1, a.2.2.trans (Nat.cast_le.2 w)⟩
variable (n W D H l φ ψ c q) in
structure MatrixLinearNs1928 : Prop where
  L : MatrixLinearNs2718 D H l φ ψ c q
  o : ConvexMeasureSitesNs2 n W D
  o' : ConvexMeasureSitesNs2 n W H
  d1 : IsMatrixMatrixExistsPred24 1 φ
  sat : ∀ B : CoreArithmeticNs1920 H.n ℚ, IsMatrixMatrixExistsPred24 1 (φ * B) → IsMatrixMatrixExistsPred24 1 B
  dp : IsMatrixMatrixExistsPred24 W ψ
  dl : IsMatrixMatrixExistsPred24 W l
  abelianHeightsDef_260 : q ≤ W
  complexAnalyticDef_38 : 1 ≤ W * q
  z : c ∈ span ℝ (PolynomialRingsNs988 D l W)
namespace MatrixLinearNs1928
variable (I : MatrixLinearNs1928 n W D H l φ ψ c q)
include I
theorem mono {W' : ℕ} (w : W ≤ W') : MatrixLinearNs1928 n W' D H l φ ψ c q := ⟨I.L, I.o.mono w, I.o'.mono w, I.d1, I.sat, matrix_linear_eq_lem_4126 I.dp w, matrix_linear_eq_lem_4126 I.dl w,
  I.abelianHeightsDef_260.trans (Nat.cast_le.2 w), I.complexAnalyticDef_38.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w) I.L.q0.le), matrix_linear_le_lem_1942 w I.z⟩
theorem matrix_linear_eq_zero_lem_1428 (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (e : matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ) : submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ) *ᵥ c = c :=
  (span_le (p := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ)).mulVecLin .id)).2 (fun _ a => core_arithmetic_exists_lem_600 m e (I.L.convex_measure_mem_lem_12 matrix_linear_mem_lem_1022) a.1 a.2.1) I.z
theorem tensor_liouville_le_lem_2 (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (e : matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ) : ∃ γ' ∈ H.core_arithmetic_eq_of_matrix_lem_476 3, matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ' := by
  have Y := I.L
  have j := artinGaloisDef_56.1 Y.S.hom.2.1
  have fx : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ → ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ) *ᵥ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) := fun γ m e x a =>
    ⟨(core_arithmetic_mem_lem_410 m).1.2.2.2 x a.1, (matrix_linear_eq_of_matrix_lem_550 e x).symm.trans (congrArg _ a.2)⟩
  have k : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ → matrixMatrixDef_106 γ * φ = φ * (ψ * matrixMatrixDef_106 γ * φ) := fun γ m e => mvpolyPolyMvpolyDef_106 fun u => by
    obtain ⟨b, f⟩ := Y.all (A := matrixMatrixDef_106 γ) (fun x a x' a' => Y.complex_analytic_eq_lem_4 (fx γ m e x a) (fx γ m e x' a')) u
    simp only [← mulVec_mulVec, ← f, mulVecLin_apply]
    rw [mulVec_mulVec b ψ, Y.linear_recurrence_eq_lem_6, one_mulVec]
  have linear_recurrence_eq_lem_486 := k γ m e
  have linear_recurrence_eq_lem_500 := k _ (inv_mem m) (matrix_eq_lem_272 e)
  obtain ⟨i, B, b⟩ := core_arithmetic_mem_lem_410 m
  have s : ψ * matrixMatrixDef_106 γ * φ = 1 + ((3 : ℕ) : ℚ) • (ψ * matrixMatrixDef_208 B * φ) := by
    rw [b, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Y.linear_recurrence_eq_lem_6, Matrix.mul_smul, Matrix.smul_mul]
  refine (matrix_linear_exists_lem_1124 (g := ψ * matrixMatrixDef_106 γ * φ) ⟨fun x => matrix_linear_eq_of_ideal_lem j ?_, fun y a => ?_⟩ (matrix_linear_eq_of_ideal_lem j (by
    rw [← Matrix.mul_assoc, ← linear_recurrence_eq_lem_486, Matrix.mul_assoc, ← linear_recurrence_eq_lem_500, ← Matrix.mul_assoc, (matrix_linear_mem_lem_2120 γ).1, Matrix.one_mul, Matrix.mul_one]))
    (I.sat _ (linear_recurrence_eq_lem_500 ▸ combinatorics_graph_eq_lem_24 (mvpoly_poly_mem_lem_126 _) I.d1)) (I.sat _ ?_) s).imp fun _ => And.imp_right fun a => linear_recurrence_eq_lem_486.trans (congrArg _ a.symm)
  · rw [← Matrix.mul_assoc, ← linear_recurrence_eq_lem_486, Matrix.mul_assoc, (Y.S.hom.2.2 x).1, ← Matrix.mul_assoc, i.2.2.1, Matrix.mul_assoc, linear_recurrence_eq_lem_486,
      ← Matrix.mul_assoc φ (ad _ _ _), (Y.S.hom.2.2 _).1, mulVec_mulVec, mulVec_mulVec, ← linear_recurrence_eq_lem_486, Matrix.mul_assoc _ φ, ← linear_recurrence_eq_lem_486]
  · obtain ⟨y', p, f⟩ := Y.artin_galois_eq_of_matrix_lem (fx γ m e _ (Y.convex_measure_mem_lem_12 a)).1 (fx γ m e _ (Y.convex_measure_mem_lem_12 a)).2
    rw [mulVec_add, I.matrix_linear_eq_zero_lem_1428 m e, add_left_inj, matrix_linear_eq_of_matrix_lem_550 linear_recurrence_eq_lem_486] at f
    exact ((Y.matrixDef_4 _).symm.trans ((congrArg _ f).trans (Y.matrixDef_4 _)) ▸ p :)
  rw [s, b, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, add_right_inj, Matrix.smul_mul, Matrix.mul_smul] at linear_recurrence_eq_lem_486
  exact smul_right_injective _ (by norm_num) linear_recurrence_eq_lem_486 ▸ combinatorics_graph_eq_lem_24 (mvpoly_poly_mem_lem_126 B) I.d1
theorem matrix_linear_exists_lem_468 (m : y ∈ H.X) {k : ℕ} {S} (s : S ⊆ PolynomialRingsNs1906 H y (W ^ k)) (h : y ∈ span ℝ S) : ∃ S' ⊆ PolynomialRingsNs1906 D (submoduleMatrixMatrixDef_2 φ *ᵥ y + c) (W ^ (k + 1) : ℕ),
    submoduleMatrixMatrixDef_2 φ *ᵥ y + c ∈ span ℝ S' ∧ ((∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → ∀ a ∈ S', ∀ b ∈ S', ⁅a, b⁆ = 0) := by
  rw [Nat.cast_pow]
  refine ⟨(submoduleMatrixMatrixDef_2 φ).mulVecLin '' S ∪ PolynomialRingsNs988 D l W, Set.union_subset (Set.image_subset_iff.2 fun u a => pow_succ' (W : ℝ) k ▸ I.L.up I.d1 I.abelianHeightsDef_260 (s a) m)
    fun z a => ⟨a.1, (matrix_linear_le_lem_390 (a.2.1.2 _ (I.L.convex_measure_mem_lem_12 m).2)).trans_le (a.2.2.trans ((witt_subspace_le_of_fin_place_ideal_lem_2 I.o.IsCoreArithmeticEqPred2 k).trans_eq (pow_one _)))⟩,
    add_mem (span_mono Set.subset_union_left (apply_mem_span_image_of_mem_span _ h)) (span_mono Set.subset_union_right I.z), fun k => ?_⟩
  rintro _ (⟨a, p, rfl⟩ | p) _ (⟨b, r, rfl⟩ | r)
  exacts [(I.L.complex_analytic_eq_of_mvpoly_poly_lem_2 a b).symm.trans (by rw [k a p b r, mulVec_zero]), r.2.1.2 _ (I.L.matrix_linear_eq_lem_20 a), sum_eq_lem_62 (p.2.1.2 _ (I.L.matrix_linear_eq_lem_20 b)), r.2.1.2 _ p.2.1.1]
end MatrixLinearNs1928
theorem polynomial_rings_eq_lem_4332 (w : IsConvexMeasureExistsPred44) (z : CardStruct10) (n : ℕ) : ∃ k, ∀ W D H l φ ψ c q, MatrixLinearNs1928 n W D H l φ ψ c q → ∀ y ∈ H.X,
    (IsMultiplicativeSpectrumPoint H W y → IsMultiplicativeSpectrumPoint D (W ^ k) (submoduleMatrixMatrixDef_2 φ *ᵥ y + c)) ∧ (IsMultiplicativeSpectrumPoint D W (submoduleMatrixMatrixDef_2 φ *ᵥ y + c) → IsMultiplicativeSpectrumPoint H (W ^ k) y) := by
  obtain ⟨c1, a⟩ := matrix_linear_exists_lem_768 w z n
  obtain ⟨c2, b⟩ := matrix_linear_exists_lem_1294 w z n
  refine ⟨(c1 + 3) * c2, fun W D H l φ ψ c q I y m => ⟨fun s => ?_, fun s => ?_⟩⟩ <;> rw [pow_mul]
  · obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272⟩ := a H W y (matrixMatrixDef_106 1) I.o' s (core_arithmetic_mem_lem_410 (M := 3) (one_mem _)).1 (matrix_linear_eq_lem_4126 (mvpoly_poly_mem_lem_126 _) (one_le_two.trans I.o.2.2.2))
      ((matrix_linear_eq_lem_6006 1 y).symm.trans ((congrArg (· *ᵥ y) matrix_eq_lem_1670).trans (one_mulVec y)))
    obtain ⟨S', t1, t2, matrix_linear_le_lem_2088⟩ := I.matrix_linear_exists_lem_468 (k := c1 + 2) m (s1.trans (matrix_linear_le_lem_254 (computable_le_lem_16 I.o.IsCoreArithmeticEqPred2 (by omega)))) witt_subspace_eq_lem_2272
    exact b D _ _ S' (I.o.mono (Nat.le_self_pow (by omega) W)) (I.L.convex_measure_mem_lem_12 m).1 t1 (matrix_linear_le_lem_2088 fun a p => (s2 a p).2) t2
  obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272⟩ := a D W _ l I.o s I.L.i I.dl (I.L.convex_measure_mem_lem_12 m).2
  obtain ⟨k, linear_recurrence_eq_lem_476, e⟩ := I.L.deriv_norm_integral_le_lem_2 I.dp I.complexAnalyticDef_38 m
  refine b H _ y ((k • (submoduleMatrixMatrixDef_2 ψ).mulVecLin) '' S) (I.o'.mono (Nat.le_self_pow (by omega) W)) m (Set.image_subset_iff.2 fun v p => by
    rw [Nat.cast_pow, pow_add, mul_comm]; exact e _ v (s1 p)) ?_ ((smul_mem_iff _ linear_recurrence_eq_lem_476).1 ?_)
  · rintro _ ⟨u, p, rfl⟩ _ ⟨v, r, rfl⟩
    change ⁅k • submoduleMatrixMatrixDef_2 ψ *ᵥ u, k • submoduleMatrixMatrixDef_2 ψ *ᵥ v⁆ = 0
    rw [smul_lie, lie_smul, ← I.L.linear_recurrence_iff_lem_14 (s2 u p).1, (s2 u p).2 v r, mulVec_zero, smul_zero, smul_zero]
  simpa only [LinearMap.smul_apply, mulVecLin_apply, mulVec_add, I.L.matrixDef_4, I.L.matrix_linear_eq_zero_lem_944, add_zero] using
    apply_mem_span_image_of_mem_span (k • (submoduleMatrixMatrixDef_2 ψ).mulVecLin) witt_subspace_eq_lem_2272
end
variable {D H : PolynomialRingsNs280} {n W : ℕ} {T r : ℝ}
theorem polynomial_rings_exists_lem_226 (l : D.n ≤ n) (t : 2 ≤ T) {p a b} (m : a ∈ D.X) (m' : b ∈ D.X) (u : ConvexMeasureGenNs D r p a) (v : ConvexMeasureGenNs D r p b) (z : r ^ 2 ≤ 1) :
    𝐐[D, b] (a - b) (a - b) ≤ T ^ (n * 3 + 7) * r ^ 2 := by
  have k := norm_le_lem_1184 l t
  have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
  have f : ∀ a ∈ D.X, ConvexMeasureGenNs D r p a → ∀ v, 𝐐[D, p] v v ≤ 5 * T ^ n * 𝐐[D, a] v v := fun a m u v => (val_mem_lem (matrix_linear_le_lem_368 m) p v).trans
    (mul_le_mul_of_nonneg_right (by
      have := (matrix_linear_le_lem_368 m).core_arithmetic_eq_lem_16788 (p - a) a
      rw [sub_add_cancel, ideal_eq_lem_78 a (p - a)] at this
      linarith [u.2, matrix_linear_le_lem_1386 (matrix_linear_mem_lem_2604 m)]) ((matrix_linear_le_lem_368 m).complex_analytic_le_lem_20 v))
  have g1 := (f b m' v b).trans (mul_le_mul_of_nonneg_left ((matrix_linear_le_lem_1386 (matrix_linear_mem_lem_2604 m')).trans (matrix_linear_le_lem_1394 l t)) (by positivity))
  have g2 := (f a m u (p - a)).trans (mul_le_mul_of_nonneg_left ((ideal_eq_lem_78 _ _ _).trans_le u.2) (by positivity))
  have coreArithmeticDef_2204 := (val_mem_lem (matrix_linear_le_lem_368 u.1) b (p - a)).trans (mul_le_mul (by nlinarith : _ ≤ 11 * (T ^ n * T ^ n)) g2 ((matrix_linear_le_lem_368 u.1).complex_analytic_le_lem_20 _) (by positivity))
  have artin_galois_eq_lem_10278 := (matrix_linear_le_lem_368 m').tensor_liouville_eq_lem_36 (p - b) (p - a)
  have artin_galois_eq_lem_1364 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) (by linarith : 1 ≤ T ^ n)) (sq_nonneg r)
  have artin_galois_eq_lem_4184 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two t 7) (by positivity : 0 ≤ (T ^ n) ^ 3 * r ^ 2)
  rw [sub_sub_sub_cancel_left, ideal_eq_lem_78 b (p - b)] at artin_galois_eq_lem_10278
  rw [pow_add, pow_mul]
  linarith [v.2, sq_nonneg r]
theorem combinatorics_graph_le_lem_3168 (t : 2 ≤ W) {a b c i : ℕ} (p : a ≤ W ^ (i + 1)) (q : b ≤ W ^ (i + 1)) (u : c ≤ W ^ (i + 1)) (k : ℕ) :
    (a + b + c + 2) ^ k ≤ W ^ ((i + 3) * k) := by
  have : 2 ≤ W ^ (i + 1) := t.trans (Nat.le_self_pow i.succ_ne_zero W)
  have := Nat.mul_le_mul_left (W ^ (i + 1)) (Nat.mul_le_mul t t)
  exact pow_mul W _ k ▸ Nat.pow_le_pow_left (by rw [pow_succ, pow_succ, mul_assoc]; omega) k
theorem matrix_linear_le_lem_1514 (t : 2 ≤ W) {a b : ℕ} (p : a ≤ W) (q : b ≤ W) (k : ℕ) : (a + b + 2) ^ k ≤ W ^ (3 * k) :=
  combinatorics_graph_le_lem_3168 (i := 0) (c := 0) t (p.trans_eq (pow_one W).symm) (q.trans_eq (pow_one W).symm) (Nat.zero_le _) k
theorem matrix_linear_exists_lem_366 (h : IsMatrixLinearExistsPred208) (n : ℕ) : ∃ k, ∀ W D l y, ConvexMeasureSitesNs2 n W D → D.MatrixLinearNs62 D l → IsMatrixMatrixExistsPred24 W l → y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) →
    ∃ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), MatrixLinearReductionNs D (W ^ (k + 1)) x := let ⟨c, h⟩ := h n
  ⟨3 * c, fun W D l y o i d m => (h D W o.1 o.2.1 o.2.2.1 W l y i d m).imp fun _ a => ⟨a.1, matrix_linear_le_lem_1340 a.2.1
    ((matrix_linear_le_lem_1514 o.2.2.2 le_rfl le_rfl c).trans (Nat.pow_le_pow_right (by have := o.2.2.2; omega) (Nat.le_succ _)))⟩⟩
theorem matrix_linear_exists_lem_494 (h : IsMatrixLinearExistsPred208) (n : ℕ) : ∃ k, ∀ W D, ConvexMeasureSitesNs2 n W D → ∃ x, MatrixLinearReductionNs D (W ^ (k + 1)) x := (matrix_linear_exists_lem_366 h n).imp fun _ h W D o =>
  (h W D (matrixMatrixDef_106 1) _ o (core_arithmetic_mem_lem_410 (M := 3) (one_mem _)).1 (matrix_linear_eq_lem_4126 (mvpoly_poly_mem_lem_126 _) (one_le_two.trans o.2.2.2))
    ⟨matrix_linear_mem_lem_1022, by rw [matrix_eq_lem_926, matrix_eq_lem_1670, one_mulVec]⟩).imp fun _ a => a.2
theorem IsArtinGaloisLtPred2 (w : IsConvexMeasureExistsPred44) (h : IsMatrixLinearExistsPred208) (z : TensorLiouvilleNs22) (n : ℕ) : ∃ k, ∀ W D H l φ ψ c q Γ, MatrixLinearNs1928 n W D H l φ ψ c q → ConvexMeasureCellNs8 D Γ W →
    ∃ Γ', ConvexMeasureCellNs8 H Γ' (W ^ k) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ' ∧ matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ := by
  obtain ⟨c0, s⟩ := artin_galois_le_lem_2234 w n
  obtain ⟨c1, h⟩ := matrix_linear_exists_lem_494 h n
  obtain ⟨c2, z⟩ := z n
  obtain ⟨matrix_linear_eq_lem_12938, w⟩ := w n
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ : ∃ b, (c0 + 1 + 1) * n ≤ b + 1 ∧ 3 * matrix_linear_eq_lem_12938 + (1 + (n * 3 + 7)) ≤ b := ⟨_, (le_max_left _ _).trans (Nat.le_succ _), le_max_right _ _⟩
  refine ⟨(c1 + 1) * ((b + 3) * c2), fun W D H l φ ψ c q Γ I v => ?_⟩
  obtain ⟨y, mvpolyPolyDef_720⟩ := h W H I.o'
  have abelianHeightsDef_260 := Nat.le_self_pow c1.succ_ne_zero W
  replace I := I.mono abelianHeightsDef_260
  replace v : ConvexMeasureCellNs8 D Γ _ := ⟨v.1, v.2.1, v.2.2.trans abelianHeightsDef_260⟩
  rw [pow_mul]
  generalize W ^ (c1 + 1) = W at I v mvpolyPolyDef_720
  have t := I.o.IsCoreArithmeticEqPred2
  replace abelianHeightsDef_260 := Nat.le_self_pow b.succ_ne_zero W
  let Γ' : Subgroup (matrixLinearDef_768 H.n) :=
    { carrier := {γ' | ∃ γ ∈ Γ, matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ' ∧ matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ}
      mul_mem' := fun ⟨_, a, e, f⟩ ⟨_, a', e', f'⟩ => ⟨_, mul_mem a a', matrix_linear_eq_of_matrix_lem_470 e e', matrix_linear_eq_of_matrix_lem_470 f f'⟩
      one_mem' := ⟨1, one_mem _, by simp [matrixMatrixDef_106], by simp [matrixMatrixDef_106]⟩
      inv_mem' := fun ⟨_, a, e, f⟩ => ⟨_, inv_mem a, matrix_eq_lem_272 e, matrix_eq_lem_272 f⟩ }
  have t1 : ∀ δ : H.core_arithmetic_eq_of_matrix_lem_476 3, MatrixLinearReductionNs H W (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 δ.1⁻¹) *ᵥ y) := fun δ => by
    simpa using! matrix_linear_prop_lem_1406 (N := 1) (core_arithmetic_mem_lem_410 (inv_mem δ.2)).1 (inv_eq_right_inv (matrix_linear_mem_lem_2120 δ.1).2 ▸ mvpoly_poly_mem_lem_126 _) mvpolyPolyDef_720
  obtain ⟨S, s1, s2⟩ := z D W I.o.1 I.o.2.1 I.o.2.2.1 Γ W (W ^ (b + 1)) v
  choose γ g1 p g2 coreArithmeticDef_2204 _ artin_galois_eq_lem_10278 using fun δ : H.core_arithmetic_eq_of_matrix_lem_476 3 => s2 l _ I.L.i (matrix_linear_eq_lem_4126 I.dl abelianHeightsDef_260) (I.L.convex_measure_mem_lem_12 (t1 δ).1).2 (by
    obtain ⟨P, B⟩ := s H W _ I.o' (t1 δ)
    obtain ⟨S', u1, core_arithmetic_eq_lem_20322, -⟩ := I.matrix_linear_exists_lem_468 (t1 δ).1 subset_rfl (matrix_linear_le_lem_1572 B trivial)
    exact IsConvexMeasureLePred100 I.o.1 (I.o.mono (Nat.le_self_pow (Nat.succ_ne_zero _) W)).IsCoreArithmeticEqPred2 (I.L.convex_measure_mem_lem_12 (t1 δ).1).1 (span_mono u1 core_arithmetic_eq_lem_20322) (by
      exact_mod_cast (pow_mul _ _ _).ge.trans (computable_le_lem_16 t mvpoly_poly_eq_lem_1986)))
  have j : Function.Injective fun a : H.core_arithmetic_eq_of_matrix_lem_476 3 ⧸ Γ'.subgroupOf (H.core_arithmetic_eq_of_matrix_lem_476 3) => (⟨_, g2 a.out⟩ : S) := fun a a' e => by
    rw [← a.out_eq, ← a'.out_eq]
    replace e : p a.out = p a'.out := congrArg Subtype.val e
    generalize a.out = δ, a'.out = δ' at e
    have m := mul_mem (inv_mem (g1 δ')) (g1 δ)
    have e0 : matrixMatrixDef_106 ((γ δ')⁻¹ * γ δ) = matrixMatrixDef_106 (γ δ')⁻¹ * matrixMatrixDef_106 (γ δ) := matrix_eq_lem_940 _ _
    have e1 : matrixMatrixDef_106 ((γ δ')⁻¹ * γ δ) * l = l * matrixMatrixDef_106 ((γ δ')⁻¹ * γ δ) := by
      rw [e0, mul_assoc, ← coreArithmeticDef_2204, e, ← mul_one (p δ').1, ← (matrix_linear_mem_lem_2120 (γ δ')).1, ← mul_assoc (p δ').1, coreArithmeticDef_2204, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        (matrix_linear_mem_lem_2120 _).2, one_mul, mul_assoc]
    obtain ⟨γ', m', e2⟩ := I.tensor_liouville_le_lem_2 (v.1 m) e1
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Set.mem_of_eq_of_mem (eq_inv_of_mul_eq_one_right (a := γ') (by_contra fun d => ?_))
      (Γ'.inv_mem ⟨_, m, e2, e1⟩)))
    have k := ((w H W I.o'.1 I.o'.2.1 I.o'.2.2.1 3 W _ (t1 δ')).2 _ (mul_mem m' (δ⁻¹ * δ').2) d dvd_rfl).1
    have constantZero : (1 : ℝ) < W ^ (b + 1) := one_lt_pow₀ (by linarith) b.succ_ne_zero
    have linear_recurrence_eq_lem_500 := polynomial_rings_exists_lem_226 I.o.1 t ((matrix_linear_eq_lem_4614 (v.1 (g1 δ))).2 _ (I.L.convex_measure_mem_lem_12 (t1 δ).1).1) ((matrix_linear_eq_lem_4614 (v.1 (g1 δ'))).2 _ (I.L.convex_measure_mem_lem_12 (t1 δ').1).1)
      (e ▸ artin_galois_eq_lem_10278 δ) (artin_galois_eq_lem_10278 δ') (by rw [Nat.cast_pow]; exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 constantZero.le))
    rw [← mul_inv_cancel_left (γ δ') (γ δ), matrix_eq_lem_940, ← mulVec_mulVec, ← mulVec_sub, matrix_linear_exists_lem_320 (matrix_linear_eq_lem_4614 (v.1 (g1 δ'))).1, ← matrix_eq_lem_926,
      show artin_galois_iff_lem_86 _ *ᵥ (_ + c) = _ from (mulVec_add _ _ _).trans (congrArg₂ _ (matrix_linear_eq_of_matrix_lem_550 e2 _) (I.matrix_linear_eq_zero_lem_1428 (v.1 m) e1)), add_sub_add_right_eq_sub,
      ← mulVec_sub, I.L.primeDef, I.L.matrixDef_4, Nat.cast_pow, one_div, inv_pow, le_mul_inv_iff₀ (by positivity)] at linear_recurrence_eq_lem_500
    rw [derivDef_10, matrix_linear_eq_zero_lem_976, matrix_linear_eq_lem_6006, mulVec_mulVec, ← matrix_eq_lem_2850, show matrixMatrixDef_106 _ * matrixMatrixDef_106 δ'.1⁻¹ = matrixMatrixDef_106 γ' * matrixMatrixDef_106 δ.1⁻¹ from (matrix_eq_lem_940 _ _).symm.trans
      ((congrArg _ (by simp [mul_assoc])).trans (matrix_eq_lem_940 _ _)), matrix_eq_lem_2850, ← mulVec_mulVec] at k
    have z0 := (matrix_linear_le_lem_368 (t1 δ').1).complex_analytic_le_lem_20 (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ') *ᵥ submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 δ.1⁻¹) *ᵥ y - submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 δ'.1⁻¹) *ᵥ y)
    generalize 𝐐[H, _] _ _ = A at k linear_recurrence_eq_lem_500 z0
    have linear_recurrence_eq_lem_320 : A * (W ^ (b + 1)) ^ 2 ≤ W ^ (1 + (n * 3 + 7)) := (le_mul_of_one_le_left (by positivity) (by exact_mod_cast I.complexAnalyticDef_38 : (1 : ℝ) ≤ W * q)).trans
      ((by ring : _ = W ^ 1 * (q * A * _)).trans_le (pow_add (W : ℝ) 1 _ ▸ mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_500 (by positivity)))
    have := (artin_galois_le_lem_212 t (by exact_mod_cast matrix_linear_le_lem_1514 I.o.2.2.2 le_rfl le_rfl matrix_linear_eq_lem_12938 : (W + W + 2 : ℝ) ^ matrix_linear_eq_lem_12938 ≤ _) linear_recurrence_eq_lem_320 (by positivity)).trans
      (computable_le_lem_16 (j := b + 1) t (polynomial_rings_eq_lem_4406.trans b.le_succ))
    have linear_recurrence_eq_lem_844 := mul_le_mul_of_nonneg_right k (sq_nonneg ((W : ℝ) ^ (b + 1)))
    rw [mul_assoc] at linear_recurrence_eq_lem_844
    exact (linear_recurrence_eq_lem_844.trans this).not_gt (by nlinarith)
  have := Finite.of_injective _ j
  exact ⟨Γ', ⟨fun _ ⟨_, a, e, f⟩ => let ⟨_, m, e'⟩ := I.tensor_liouville_le_lem_2 (v.1 a) f
    Units.ext (matrix_linear_eq_of_matrix_lem_514 (matrix_linear_eq_of_ideal_lem (artinGaloisDef_56.1 I.L.S.hom.2.1) (e'.symm.trans e))) ▸ m, Nat.card_pos, (Nat.card_le_card_of_injective _ j).trans
    ((Nat.card_eq_finsetCard S).trans_le (s1.trans (combinatorics_graph_le_lem_3168 I.o.2.2.2 abelianHeightsDef_260 abelianHeightsDef_260 le_rfl c2)))⟩, fun _ => .rfl⟩

end PureShimura.MatrixLinearNs1676.ArtinGaloisNs1516
