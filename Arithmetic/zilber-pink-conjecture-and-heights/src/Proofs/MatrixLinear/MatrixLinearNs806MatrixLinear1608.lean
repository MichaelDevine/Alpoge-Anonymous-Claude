import Proofs.CoreArithmetic.MatrixLinearNs806CoreArithmeticEqPart2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs806
open Matrix Module PureShimura.L
variable {n m : ℕ} {U U' V : MatrixLinearNs1520 n}

def matrixLinearDef_1608 (U : MatrixLinearNs1520 n) : Submodule MatrixLinearNs2008 (IsPolynomialRingsEqPred490 n MatrixLinearNs2008) where
  carrier := {y | ∀ φ : MatrixLinearNs2008 →ₗ[ℚ] ℚ, φ ∘ y ∈ U}
  zero_mem' φ := (congrArg (· ∈ U) (funext fun _ => φ.map_zero)).mpr U.zero_mem
  add_mem' a b φ := (congrArg (· ∈ U) (funext fun _ => φ.map_add _ _)).mpr (U.add_mem (a φ) (b φ))
  smul_mem' c _ h φ := h (φ ∘ₗ LinearMap.mulLeft ℚ c)
theorem tot_deg_le_lem_164 : ∃ φ : MatrixLinearNs2008 →ₗ[ℚ] ℚ, ∀ q, φ (algebraMap ℚ MatrixLinearNs2008 q) = q :=
  ((Algebra.linearMap ℚ MatrixLinearNs2008).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ MatrixLinearNs2008).injective)).imp
    fun _ h q => LinearMap.congr_fun h q
theorem matrix_linear_eq_lem_2176 (φ : MatrixLinearNs2008 →ₗ[ℚ] ℚ) (x : IsPolynomialRingsEqPred490 n ℚ) : φ ∘ matrix_linear_prop_lem_860 x = φ 1 • x := funext fun i => by
  show φ (algebraMap ℚ MatrixLinearNs2008 (x i)) = φ 1 * x i
  rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]
theorem sum_eq_lem_1640 (φ : MatrixLinearNs2008 →ₗ[ℚ] ℚ) (α : CombinatoricsGraphNs978 m n ℚ) (y : IsPolynomialRingsEqPred490 n MatrixLinearNs2008) : φ ∘ (injDef_100 α *ᵥ y) = α *ᵥ (φ ∘ y) := funext fun i => by
  show φ (∑ j, algebraMap ℚ MatrixLinearNs2008 (α i j) * y j) = ∑ j, α i j * φ (y j)
  simp only [map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem sum_exists_lem_6 {y z : IsPolynomialRingsEqPred490 n MatrixLinearNs2008} (h : ∀ φ : MatrixLinearNs2008 →ₗ[ℚ] ℚ, φ ∘ y = φ ∘ z) : y = z := funext fun i =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by rw [map_sub, sub_eq_zero]; exact congrFun (h φ) i)
theorem matrix_linear_iff_lem_934 {x : IsPolynomialRingsEqPred490 n ℚ} : matrix_linear_prop_lem_860 x ∈ matrixLinearDef_1608 U ↔ x ∈ U :=
  ⟨fun h => let ⟨φ, e⟩ := tot_deg_le_lem_164; (congrArg (· ∈ U) (funext fun i => e (x i))).mp (h φ), fun h φ => matrix_linear_eq_lem_2176 φ x ▸ U.smul_mem _ h⟩
theorem matrix_linear_le_lem_1728 (h : U ≤ V) : matrixLinearDef_1608 U ≤ matrixLinearDef_1608 V := fun _ a φ => h (a φ)
theorem matrix_linear_eq_zero_lem_730 (y : IsPolynomialRingsEqPred490 n MatrixLinearNs2008) : y ∈ matrixLinearDef_1608 ⊤ := fun _ => trivial
theorem matrix_linear_eq_zero_lem_1586 {y : IsPolynomialRingsEqPred490 n MatrixLinearNs2008} (h : y ∈ matrixLinearDef_1608 ⊥) : y = 0 := sum_exists_lem_6 fun φ => (h φ).trans (funext fun _ => φ.map_zero.symm)
theorem matrix_linear_mem_lem_2290 {y : IsPolynomialRingsEqPred490 n MatrixLinearNs2008} (a : y ∈ matrixLinearDef_1608 U) (b : y ∈ matrixLinearDef_1608 V) : y ∈ matrixLinearDef_1608 (U ⊓ V) := fun φ => ⟨a φ, b φ⟩
theorem matrix_linear_eq_zero_lem_158 {α : CombinatoricsGraphNs978 m n ℚ} {W : MatrixLinearNs1520 m} (h : ∀ x ∈ U, α *ᵥ x ∈ W) {y : IsPolynomialRingsEqPred490 n MatrixLinearNs2008} (a : y ∈ matrixLinearDef_1608 U) : injDef_100 α *ᵥ y ∈ matrixLinearDef_1608 W :=
  fun φ => sum_eq_lem_1640 φ α y ▸ h _ (a φ)
theorem matrix_linear_exists_lem_384 {α : CombinatoricsGraphNs978 m n ℚ} {y : IsPolynomialRingsEqPred490 n MatrixLinearNs2008} (h : injDef_100 α *ᵥ y = 0) (φ : MatrixLinearNs2008 →ₗ[ℚ] ℚ) : α *ᵥ (φ ∘ y) = 0 := by
  rw [← sum_eq_lem_1640, h]; exact funext fun _ => φ.map_zero
theorem proj (U : MatrixLinearNs1520 n) : ∃ P : CoreArithmeticNs1920 n ℚ, (∀ x, P *ᵥ x ∈ U) ∧ ∀ x ∈ U, P *ᵥ x = x := by
  obtain ⟨f, h⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨LinearMap.toMatrix' (U.subtype ∘ₗ f), fun x => ?_, fun x a => ?_⟩ <;> rw [← toLin'_apply, toLin'_toMatrix']
  exacts [(f x).2, congrArg Subtype.val (LinearMap.congr_fun h ⟨x, a⟩)]
theorem matrix_linear_le_of_submodule_lem_50 {W : Submodule MatrixLinearNs2008 (IsPolynomialRingsEqPred490 n MatrixLinearNs2008)} (h : ∀ x ∈ U, matrix_linear_prop_lem_860 x ∈ W) : matrixLinearDef_1608 U ≤ W := fun y a => by
  obtain ⟨P, p, q⟩ := proj U
  have e : injDef_100 P *ᵥ y = y := sum_exists_lem_6 fun φ => (sum_eq_lem_1640 φ P y).trans (q _ (a φ))
  rw [← e, pi_eq_sum_univ' y, mulVec_sum]
  refine sum_mem fun j _ => ?_
  rw [mulVec_smul, ← core_arithmetic_exists_lem_698, inj_eq_lem_20]
  exact W.smul_mem _ (h _ (p _))
theorem matrix_linear_iff_of_submodule_lem {M : Type} [AddCommGroup M] [Module ℚ M] {W : Submodule ℚ M} {d : ℕ} (p : 0 < d) {x : M} :
    (d : ℚ) • x ∈ W ↔ x ∈ W := W.smul_mem_iff (Nat.cast_ne_zero.2 p.ne')
theorem combinatorics_graph_le_of_fin_place_lem_2 {W : MatrixLinearNs1520 n} (h : ∀ a, submoduleDef_248 a ∈ U → submoduleDef_248 a ∈ W) : U ≤ W := fun x a => by
  obtain ⟨d, A, _, p, e, -⟩ := core_arithmetic_exists_lem_586 x x
  exact (matrix_linear_iff_of_submodule_lem p).1 (e ▸ h A (e ▸ U.smul_mem _ a))
theorem tensor_liouville_le_lem_8 {g : CombinatoricsGraphNs978 m n MatrixLinearNs2008} {W : Submodule MatrixLinearNs2008 (IsPolynomialRingsEqPred490 m MatrixLinearNs2008)} (h : ∀ x ∈ U, g *ᵥ matrix_linear_prop_lem_860 x ∈ W) : ∀ y ∈ matrixLinearDef_1608 U, g *ᵥ y ∈ W :=
  matrix_linear_le_of_submodule_lem_50 (W := W.comap g.mulVecLin) h
theorem mul_le' {g : CombinatoricsGraphNs978 m n MatrixLinearNs2008} {W : Submodule MatrixLinearNs2008 (IsPolynomialRingsEqPred490 m MatrixLinearNs2008)} (h : ∀ a, submoduleDef_248 a ∈ U → g *ᵥ matrix_linear_prop_lem_860 (submoduleDef_248 a) ∈ W) :
    ∀ y ∈ matrixLinearDef_1608 U, g *ᵥ y ∈ W := tensor_liouville_le_lem_8 (combinatorics_graph_le_of_fin_place_lem_2 (W := ((W.comap g.mulVecLin).restrictScalars ℚ).comap matrix_linear_prop_lem_860) h)
theorem matrix_linear_exists_of_matrix_inj_lem_4 (U : MatrixLinearNs1520 n) : ∃ (d : ℕ) (Q : CoreArithmeticNs1920 n ℤ), 0 < d ∧ (∀ x ∈ U, matrixMatrixDef_106 Q *ᵥ x = 0) ∧ ∀ x, (d : ℚ) • x - matrixMatrixDef_106 Q *ᵥ x ∈ U := by
  obtain ⟨P, p, q⟩ := proj U
  obtain ⟨d, Q, _, a, e, -⟩ := core_arithmetic_exists_lem_184 (1 - P) 1
  refine ⟨d, Q, a, fun x b => ?_, fun x => ?_⟩ <;> rw [e, smul_mulVec, sub_mulVec, one_mulVec]
  · rw [q x b, sub_self, smul_zero]
  · rw [← smul_sub, sub_sub_cancel]; exact U.smul_mem _ (p x)
theorem matrix_linear_mem_lem_2336 {b : ℕ → IsPolynomialRingsEqPred490 n ℤ} (h : ∀ N, submoduleDef_248 (b N) ∈ U) : core_arithmetic_eq_lem_15176 b ∈ matrixLinearDef_1608 U := fun φ => by
  obtain ⟨d, Q, p, q, r⟩ := matrix_linear_exists_of_matrix_inj_lem_4 U
  have e : (fun N => Q *ᵥ b N) = fun _ => 0 := funext fun N => matrix_inj_eq_lem_4 (by rw [matrix_linear_eq_of_matrix_lem_974, q _ (h N), mvpoly_poly_iff_lem_62])
  have := r (φ ∘ core_arithmetic_eq_lem_15176 b)
  rwa [matrix_linear_exists_lem_384 (by rw [← core_arithmetic_eq_of_matrix_lem_304, ← matrix_linear_prop_lem_876, e, core_arithmetic_lt_lem_294, mvpoly_poly_iff_lem_62, map_zero]), sub_zero, matrix_linear_iff_of_submodule_lem p] at this

variable {u u' : ℕ → CoreArithmeticNs1920 n ℤ} {v : ℕ → CoreArithmeticNs1920 m ℤ}
theorem matrix_linear_iff_lem_410 (c : CoreArithmeticNs3900 u) : CombinatoricsGraphNs26 u U U' ↔ ∀ y ∈ matrixLinearDef_1608 U, artinGaloisDef_8 u *ᵥ y ∈ matrixLinearDef_1608 U' := by
  refine ⟨fun h => mul_le' fun a b => ?_, fun h N p a b => ?_⟩
  · have : ∀ N : ℕ, ∃ z, submoduleDef_248 z ∈ U' ∧ (0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - z) i) := fun N => by
      by_cases p : 0 < N
      exacts [(h N p a b).imp fun _ e => ⟨e.1, fun _ => e.2⟩, ⟨0, by rw [mvpoly_poly_iff_lem_62]; exact U'.zero_mem, fun e => absurd e p⟩]
    choose z e e' using this
    rw [← core_arithmetic_lt_lem_294, ← matrix_linear_prop_lem_876, core_arithmetic_iff_lem_90 e']
    exact matrix_linear_mem_lem_2336 e
  · obtain ⟨d, Q, p', q, r⟩ := matrix_linear_exists_of_matrix_inj_lem_4 U'
    have t := Nat.mul_pos p' p
    have := (abs_eq_zero_lem_274 ((CoreArithmeticNs3900.const Q).mul c) (a := a)).2 (by
      rw [matrix_eq_lem_62, core_arithmetic_eq_of_matrix_lem_304, ← mulVec_mulVec]; exact matrix_linear_eq_zero_lem_1586 (matrix_linear_eq_zero_lem_158 q (h _ (matrix_linear_iff_lem_934.2 b)))) _ t
    choose z e using this
    refine ⟨u (d * N) *ᵥ a - (N : ℤ) • z, (matrix_linear_iff_of_submodule_lem p').1 ((congrArg (· ∈ U') (funext fun i => ?_)).mp (r (submoduleDef_248 (u (d * N) *ᵥ a)))),
      fun i => ?_⟩
    · rw [← matrix_linear_eq_of_matrix_lem_974, mulVec_mulVec]
      simp only [submoduleDef_248, Pi.sub_apply, Pi.smul_apply, e, smul_eq_mul]
      push_cast; ring
    · rw [← sub_add]
      exact dvd_add (core_arithmetic_dvd_lem_190 (c N _ t (Dvd.intro_left _ rfl)) a i) (Dvd.intro _ rfl)
theorem matrix_linear_prop_lem_396 (c : CoreArithmeticNs3900 u) (h : ∀ x ∈ U, artinGaloisDef_8 u *ᵥ matrix_linear_prop_lem_860 x ∈ matrixLinearDef_1608 U') : CombinatoricsGraphNs26 u U U' := (matrix_linear_iff_lem_410 c).2 (tensor_liouville_le_lem_8 h)
theorem matrix_linear_iff_lem_1148 (c : CoreArithmeticNs3900 u) {a a' : IsPolynomialRingsEqPred490 n ℚ} : PolynomialRingsNs1332 u a a' ↔ artinGaloisDef_8 u *ᵥ matrix_linear_prop_lem_860 a = matrix_linear_prop_lem_860 a' :=
  ⟨fun ⟨d, A, A', p, e, e', h⟩ => by rwa [core_arithmetic_iff_lem_640 c, e, e', map_smul, map_smul, mulVec_smul, matrix_linear_eq_of_ideal_lem p] at h, fun h => by
    obtain ⟨d, A, A', p, e, e'⟩ := core_arithmetic_exists_lem_586 a a'
    exact ⟨d, A, A', p, e, e', by rwa [core_arithmetic_iff_lem_640 c, e, e', map_smul, map_smul, mulVec_smul, matrix_linear_eq_of_ideal_lem p]⟩⟩
theorem matrix_linear_iff_lem_904 (c : CoreArithmeticNs3900 u) (c' : CoreArithmeticNs3900 v) {A B : CombinatoricsGraphNs978 m n ℤ} :
    (∀ N, 0 < N → MatrixLinearNs774 N (v N * A) (B * u N)) ↔ artinGaloisDef_8 v * injDef_100 (matrixMatrixDef_106 A) = injDef_100 (matrixMatrixDef_106 B) * artinGaloisDef_8 u :=
  (matrix_zmod_iff_lem_18 (c'.mul (.const A)) ((CoreArithmeticNs3900.const B).mul c)).trans (by rw [matrix_eq_lem_62, matrix_eq_lem_62, core_arithmetic_eq_of_matrix_lem_304, core_arithmetic_eq_of_matrix_lem_304])
theorem matrix_iff_lem_62 (c : CoreArithmeticNs3900 u) (c' : CoreArithmeticNs3900 v) {α β : CombinatoricsGraphNs978 m n ℚ} : CoreArithmeticNs2200 u v α β ↔ artinGaloisDef_8 v * injDef_100 α = injDef_100 β * artinGaloisDef_8 u :=
  ⟨fun ⟨d, A, B, p, e, e', h⟩ => by
    rwa [matrix_linear_iff_lem_904 c c', matrixMatrixDef_106, matrixMatrixDef_106, e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, matrix_linear_eq_of_ideal_lem p] at h, fun h => by
    obtain ⟨d, A, B, p, e, e'⟩ := core_arithmetic_exists_lem_184 α β
    exact ⟨d, A, B, p, e, e', by rwa [matrix_linear_iff_lem_904 c c', e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, matrix_linear_eq_of_ideal_lem p]⟩⟩
theorem matrix_linear_iff_lem_916 (c : CoreArithmeticNs3900 u) (c' : CoreArithmeticNs3900 v) {α β : CombinatoricsGraphNs978 m n ℚ} :
    IsMatrixMatrixExistsPred14 u v U α β ↔ ∀ y ∈ matrixLinearDef_1608 U, artinGaloisDef_8 v *ᵥ injDef_100 α *ᵥ y = injDef_100 β *ᵥ artinGaloisDef_8 u *ᵥ y := by
  have k : ∀ (d : ℕ) (A B : CombinatoricsGraphNs978 m n ℤ), 0 < d → matrixMatrixDef_106 A = (d : ℚ) • α → matrixMatrixDef_106 B = (d : ℚ) • β → ∀ y,
      artinGaloisDef_8 (fun N => v N * A - B * u N) *ᵥ y = 0 ↔ artinGaloisDef_8 v *ᵥ injDef_100 α *ᵥ y = injDef_100 β *ᵥ artinGaloisDef_8 u *ᵥ y := fun d A B p e e' y => by
    rw [matrix_eq_lem_784, matrix_eq_lem_62, matrix_eq_lem_62, core_arithmetic_eq_of_matrix_lem_304, core_arithmetic_eq_of_matrix_lem_304, e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, sub_mulVec,
      sub_eq_zero, smul_mulVec, smul_mulVec, matrix_linear_eq_of_ideal_lem p, mulVec_mulVec, mulVec_mulVec]
  have w := fun A B : CombinatoricsGraphNs978 m n ℤ => (c'.mul (.const A)).core_arithmetic_prop_lem_12 ((CoreArithmeticNs3900.const B).mul c)
  refine ⟨fun ⟨d, A, B, p, e, e', h⟩ y a => (k d A B p e e' y).1
    (mul_le' (W := ⊥) (fun z b => (abs_eq_zero_lem_274 (w A B)).1 fun N q => h N q z b) y a), fun h => ?_⟩
  obtain ⟨d, A, B, p, e, e'⟩ := core_arithmetic_exists_lem_184 α β
  exact ⟨d, A, B, p, e, e', fun N q z b => (abs_eq_zero_lem_274 (w A B)).2 ((k d A B p e e' _).2 (h _ (matrix_linear_iff_lem_934.2 b))) N q⟩

theorem matrix_linear_mem_of_submodule_lem_196 {w w' : CoreArithmeticNs1920 n MatrixLinearNs2008} (e : w * w' = 1) {W : Submodule MatrixLinearNs2008 (IsPolynomialRingsEqPred490 n MatrixLinearNs2008)} (h : ∀ y ∈ W, w *ᵥ y ∈ W) {y : IsPolynomialRingsEqPred490 n MatrixLinearNs2008}
    (a : w *ᵥ y ∈ W) : y ∈ W := by
  have := OrzechProperty.injective_of_surjective_endomorphism (W.mapQ W w.mulVecLin h) fun z => by
    obtain ⟨z, rfl⟩ := W.mkQ_surjective z
    exact ⟨W.mkQ (w' *ᵥ z), congrArg W.mkQ (show w *ᵥ w' *ᵥ z = z by rw [mulVec_mulVec, e, one_mulVec])⟩
  exact (Submodule.Quotient.mk_eq_zero W).1 (this (((Submodule.Quotient.mk_eq_zero W).2 a).trans (map_zero _).symm))
theorem abs_le_of_sum_lem {g g' : CoreArithmeticNs1920 n MatrixLinearNs2008} (e : g * g' = 1) (h : ∀ y ∈ matrixLinearDef_1608 U, g *ᵥ y ∈ matrixLinearDef_1608 U') (r : finrank ℚ U' ≤ finrank ℚ U) :
    (∀ y ∈ matrixLinearDef_1608 U', g' *ᵥ y ∈ matrixLinearDef_1608 U) ∧ finrank ℚ U ≤ finrank ℚ U' := by
  obtain ⟨f, i⟩ := finrank_le_iff_exists_linearMap.1 r
  obtain ⟨T, t⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofInjective (U.subtype ∘ₗ f) (U.injective_subtype.comp i))
  have a : ∀ (S : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] IsPolynomialRingsEqPred490 n ℚ) x, LinearMap.toMatrix' S *ᵥ x = S x := fun S x => by rw [← toLin'_apply, toLin'_toMatrix']
  have b : ∀ x ∈ U', LinearMap.toMatrix' T.toLinearMap *ᵥ x ∈ U := fun x c => by
    rw [a]; exact (congrArg (· ∈ U) (t ⟨x, c⟩)).mp (f ⟨x, c⟩).2
  have k : ∀ y, injDef_100 (LinearMap.toMatrix' T.toLinearMap) *ᵥ y ∈ matrixLinearDef_1608 U → g' *ᵥ y ∈ matrixLinearDef_1608 U := fun y c =>
    matrix_linear_mem_of_submodule_lem_196 (w := injDef_100 (LinearMap.toMatrix' T.toLinearMap) * g) (w' := g' * injDef_100 (LinearMap.toMatrix' T.symm.toLinearMap))
      (by rw [mul_assoc, ← mul_assoc g, e, one_mul, ← matrix_linear_eq_of_matrix_lem_1010, ← LinearMap.toMatrix'_comp, T.comp_symm, LinearMap.toMatrix'_id, matrix_eq_lem_186])
      (fun z d => by rw [← mulVec_mulVec]; exact matrix_linear_eq_zero_lem_158 b (h z d)) (by rwa [mulVec_mulVec, mul_assoc, e, mul_one])
  refine ⟨fun y c => k y (matrix_linear_eq_zero_lem_158 b c), (T.symm.finrank_map_eq U).symm.trans_le (Submodule.finrank_mono ?_)⟩
  rintro _ ⟨x, c, rfl⟩
  have := h _ (k (matrix_linear_prop_lem_860 (T.symm x)) (by rw [inj_eq_lem_20, a, matrix_linear_iff_lem_934]; simpa using c))
  rwa [mulVec_mulVec, e, one_mulVec, matrix_linear_iff_lem_934] at this
theorem mvpoly_poly_finrank_exists_lem {g g' : CoreArithmeticNs1920 n MatrixLinearNs2008} (e : g * g' = 1) (h : ∀ y ∈ matrixLinearDef_1608 U, g *ᵥ y ∈ matrixLinearDef_1608 U') : finrank ℚ U ≤ finrank ℚ U' :=
  (le_total _ _).elim id fun r => (abs_le_of_sum_lem e h r).2

theorem matrix_eq_lem_2750 {R S : Type} [CommRing R] [CommRing S] (L : MatrixMatrixSumStruct n) (φ : R →+* S) (x : IsPolynomialRingsEqPred490 n R) :
    (ad L R x).map φ = ad L S (φ ∘ x) := by ext i j; simp [ad, Matrix.sum_apply]
theorem matrix_linear_eq_lem_6104 (L : MatrixMatrixSumStruct n) (x : IsPolynomialRingsEqPred490 n ℚ) : ad L MatrixLinearNs2008 (matrix_linear_prop_lem_860 x) = injDef_100 (ad L ℚ x) := (matrix_eq_lem_2750 L (algebraMap ℚ MatrixLinearNs2008) x).symm
theorem matrix_eq_lem_2640 (L : MatrixMatrixSumStruct n) (x : ℕ → IsPolynomialRingsEqPred490 n ℤ) : artinGaloisDef_8 (fun N => ad L ℤ (x N)) = ad L MatrixLinearNs2008 (core_arithmetic_eq_lem_15176 x) := by
  rw [core_arithmetic_eq_lem_15176, ← matrix_eq_lem_2750, artinGaloisDef_8]; congr 1; ext i j N
  simp only [ad, of_apply, Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, smul_eq_mul]; rfl
theorem matrix_eq_lem_1720 (L : MatrixMatrixSumStruct n) : matrix_linear_mem_lem_2370 L MatrixLinearNs2008 = injDef_100 (matrix_linear_mem_lem_2370 L ℚ) := Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ MatrixLinearNs2008) _).symm
theorem polynomial_rings_prop_lem_102 {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct m} {g : CombinatoricsGraphNs978 m n MatrixLinearNs2008}
    (h : ∀ a, g * ad L MatrixLinearNs2008 (matrix_linear_prop_lem_860 (submoduleDef_248 a)) = ad L' MatrixLinearNs2008 (g *ᵥ matrix_linear_prop_lem_860 (submoduleDef_248 a)) * g) (x : IsPolynomialRingsEqPred490 n MatrixLinearNs2008) : g * ad L MatrixLinearNs2008 x = ad L' MatrixLinearNs2008 (g *ᵥ x) * g := by
  have e := fun i => h (Pi.single i 1)
  simp only [core_arithmetic_exists_lem_698, matrix_linear_eq_lem_13338] at e
  rw [matrix_linear_eq_lem_13338, matrix_linear_eq_lem_13338, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
namespace CoreArithmeticNs2910
variable {D : PolynomialRingsNs280} {u u' : ℕ → CoreArithmeticNs1920 D.n ℤ} (w : CoreArithmeticNs2910 D u u')
include w
theorem symm : CoreArithmeticNs2910 D u' u := ⟨fun N N' p d => (w.core_arithmetic_ne_zero_lem_468 N N' p d).symm, fun N p a => (w.matrix_linear_le_of_matrix_lem_2 N p a).symm, fun N p => (w.inv N p).symm⟩
theorem c : CoreArithmeticNs3900 u := fun N N' p d => (w.core_arithmetic_ne_zero_lem_468 N N' p d).1
theorem i : artinGaloisDef_8 u * artinGaloisDef_8 u' = 1 := by rw [← matrix_eq_lem_62, ← core_arithmetic_eq_lem_19852]; exact matrix_inj_eq_lem_12 fun N p => (w.inv N p).2
theorem core_arithmetic_iff_lem_206 (y : IsPolynomialRingsEqPred490 D.n MatrixLinearNs2008) : artinGaloisDef_8 u *ᵥ artinGaloisDef_8 u' *ᵥ y = y := by rw [mulVec_mulVec, w.i, one_mulVec]
theorem h : MatrixLinearNs2814 D.L (artinGaloisDef_8 u) := polynomial_rings_prop_lem_102 fun a => by
  rw [← core_arithmetic_lt_lem_294, ← matrix_linear_prop_lem_876, ← matrix_eq_lem_2640, ← matrix_eq_lem_2640, ← matrix_eq_lem_62, ← matrix_eq_lem_62]; exact matrix_inj_eq_lem_12 fun N p => (w.matrix_linear_le_of_matrix_lem_2 N p a).1
theorem k (y z : IsPolynomialRingsEqPred490 D.n MatrixLinearNs2008) : matrixLinearDef_2 D (artinGaloisDef_8 u *ᵥ y) (artinGaloisDef_8 u *ᵥ z) = matrixLinearDef_2 D y z := by
  rw [matrixLinearDef_2, matrixLinearDef_2, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, w.h.matrix_linear_mem_lem_2370 w.i]
end CoreArithmeticNs2910

end PureShimura.MatrixLinearNs806
