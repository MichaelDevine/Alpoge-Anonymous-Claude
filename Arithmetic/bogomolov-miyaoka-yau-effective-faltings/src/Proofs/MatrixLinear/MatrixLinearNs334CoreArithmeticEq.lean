import Proofs.MatrixLinear.MatrixLinearNs2840SubmoduleMemFinrank

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs334
open ArtinGaloisNs1868.V Module IsLocalRing MatrixLinearNs2840 Filter
open scoped Classical

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

theorem core_arithmetic_eq_lem_24784 (φ : F) (P : CoreArithmeticNs226 k F) : (val_iff_lem_160 k φ)⁻ P = max (-P.nat_deg_exists_lem φ) 0 := by
  rw [← supp_eq_lem_4]; rfl

theorem matrix_linear_eq_zero_lem_1106 {φ : F} {P : CoreArithmeticNs226 k F} (h : P.1 φ ≤ 1) : (val_iff_lem_160 k φ)⁻ P = 0 := by
  have := (P.val_eq_zero_lem_16 φ).2 h
  rw [core_arithmetic_eq_lem_24784]; omega

theorem matrix_linear_le_lem_100 {φ : F} {P : CoreArithmeticNs226 k F} (h : ¬ P.1 φ ≤ 1) : 1 ≤ (val_iff_lem_160 k φ)⁻ P := by
  have := mt (P.val_eq_zero_lem_16 φ).1 h
  rw [core_arithmetic_eq_lem_24784]; omega

theorem cont_mem_lem {φ y : F} (h : ∀ P : CoreArithmeticNs226 k F, P.1 φ ≤ 1 → P.1 y ≤ 1) :
    ∀ᶠ n : ℤ in atTop, y ∈ matrixDef_200 (n • (val_iff_lem_160 k φ)⁻) := by
  obtain ⟨E, PolynomialRingsNs1206, hE⟩ := abs_le_lem_2122 (k := k) y
  have : ∀ᶠ n : ℤ in atTop, ∀ P ∈ E.support, E P ≤ n :=
    (eventually_all_finset _).2 fun P _ => eventually_ge_atTop _
  filter_upwards [this, eventually_ge_atTop 0] with n hn n0 P
  change P.1 y ≤ WithZero.exp (n * (val_iff_lem_160 k φ)⁻ P)
  by_cases s : P.1 φ ≤ 1
  · simpa [matrix_linear_eq_zero_lem_1106 s] using h P s
  · refine (hE P).trans (WithZero.exp_le_exp.2 (le_trans ?_ (le_mul_of_one_le_right n0 (matrix_linear_le_lem_100 s))))
    by_cases z : P ∈ E.support
    · exact hn P z
    · rwa [Finsupp.notMem_support_iff.1 z]

theorem deg_le_lem_32 {φ : F} (h : Transcendental k φ) (a : ℤ) :
    ∀ᶠ n : ℤ in atTop, a ≤ ((val_iff_lem_160 k φ)⁻ + n • (val_iff_lem_160 k φ)⁻).degree := by
  have := separable_exists_lem_6 h
  have : (1 : ℤ) ≤ (val_iff_lem_160 k φ)⁻.degree := by
    rw [finrank_deg_eq_lem_2 h]; exact_mod_cast finrank_pos
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop 0] with n hn n0
  have := le_mul_of_one_le_right n0 this
  rw [map_add, map_zsmul, smul_eq_mul]
  omega

theorem matrix_linear_exists_of_card_deg_lem [CharZero k] (matrix_eq_zero_lem_168 : ConvexMeasureNs280) (D : CoreArithmeticNs1746 k F) (A : Finset (CoreArithmeticNs226 k F)) {P : CoreArithmeticNs226 k F} (hP : P ∉ A)
    (hd : 2 * (genus k F : ℤ) + 1 + A.card ≤ D.degree) :
    ∃ y ∈ matrixDef_200 D, P.1 y = WithZero.exp (D P - 1) ∧ ∀ R ∈ A, R.1 y ≤ WithZero.exp (D R - 1) := by
  have d1 : (D - ∑ R ∈ insert P A, IsConvexMeasureExistsPred2 R).degree = D.degree - (A.card + 1) := by
    rw [map_sub, card_deg_sum_exists_lem, Finset.card_insert_of_notMem hP]; rfl
  have d2 : (D - ∑ R ∈ insert P A, IsConvexMeasureExistsPred2 R - IsConvexMeasureExistsPred2 P).degree = D.degree - (A.card + 1) - 1 := by
    rw [map_sub, d1, Finsupp.degree_single]
  have e1 := (matrix_eq_zero_lem_168 k F).1 _ (le_of_le_of_eq (by omega) d1.symm)
  have e2 := (matrix_eq_zero_lem_168 k F).1 _ (le_of_le_of_eq (by omega) d2.symm)
  obtain ⟨y, h1, h2⟩ := SetLike.not_le_iff_exists.1 fun le : matrixDef_200 (D - ∑ R ∈ insert P A, IsConvexMeasureExistsPred2 R) ≤
      matrixDef_200 (D - ∑ R ∈ insert P A, IsConvexMeasureExistsPred2 R - IsConvexMeasureExistsPred2 P) => by
    have := Submodule.finrank_mono le
    unfold tensorLiouvilleDef_12 at e1 e2
    omega
  refine ⟨y, artin_galois_le_lem_3462 (fun R => ?_) h1, ?_, fun R hR => ?_⟩
  · rw [Finsupp.sub_apply, card_deg_sum_mem_lem]; split_ifs <;> omega
  · rw [matrix_linear_eq_lem_12646 h1 h2, Finsupp.sub_apply, card_deg_sum_mem_lem, ite_eq_left (Finset.mem_insert_self _ _)]
  · have := artin_galois_iff_lem_392.1 h1 R
    rwa [Finsupp.sub_apply, card_deg_sum_mem_lem, ite_eq_left (Finset.mem_insert_of_mem hR)] at this

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {U : ValuationSubring L}

theorem matrix_linear_mem_lem_400 {φ x : L} (h : φ ∈ ({f, f⁻¹} : Set L)) (hU : φ ∈ U) (hx : x ∈ gen W.toSubring {φ}) :
    x ∈ core_arithmetic_eq_lem_236 W f U := Subring.subset_closure ⟨φ, h, hU, 1, one_mem _, map_one _, by
  rw [one_mul]; exact isIntegral_algebraMap (x := (⟨x, hx⟩ : gen W.toSubring {φ}))⟩

theorem matrix_linear_mem_lem_1210 {a : K} (h : a ∈ W) : algebraMap K L a ∈ core_arithmetic_eq_lem_236 W f U :=
  (U.mem_or_inv_mem f).elim (fun e => matrix_linear_mem_lem_400 (.inl rfl) e (core_arithmetic_iff_lem_466 h))
    fun e => matrix_linear_mem_lem_400 (.inr rfl) e (core_arithmetic_iff_lem_466 h)

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs334
