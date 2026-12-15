import Proofs.MatrixLinear.RCoreArithmeticNs1732
import Proofs.CoreArithmetic.MMatrixSumEq
import Proofs.MatrixLinear.LTMatrixLinearIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.R
open Matrix Complex PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.E PureShimura.LT PureShimura.LT.M
open NormedSpace (exp)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open Lie (Ab AbsVariant CombinatoricsGraphNs366)
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {ι : Type} [Fintype ι] [DecidableEq ι] (R : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (S : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ))

def WittSubspaceNs114 : Prop := ∀ a ∈ S, ∀ b ∈ S, R (matrix_linear_le_of_matrix_lem_2 L a b) = R a * R b - R b * R a
def CombinatoricsGraphNs618 (y : IsPolynomialRingsEqPred490 n ℝ) : Prop := ∀ σ : ℂ ≃+* ℂ, ∃ X, X * X = -1 ∧ ∀ b ∈ S, X * R b - R b * X = (2 * I) • R (matrix_linear_le_of_matrix_lem_2 L (σ ∘ (-I • mvpoly_poly_eq_lem_10 y)) b)
variable {L R S}
attribute [local instance 100] LieRing.ofAssociativeRing in
theorem prime_spectrum_ideal_norm_ideal_iff_lem_2 {r J E} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.MatrixLinearNs946 L J E A ⊤) (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (cm : CombinatoricsGraphNs366 E) (z : J ≠ 0) (h : WittSubspaceNs114 L R (core_arithmetic_le_lem ⊤))
    (d : R ≠ 0) (t : CombinatoricsGraphNs618 L R (core_arithmetic_le_lem ⊤) J) : Ab A (Set.range P.μ) := by
  have lie : ∀ x y, ⁅R x, R y⁆ = R (ad L ℂ x *ᵥ y) := fun x y => (h x (Top.U.submodule_eq_lem_112 x) y (Top.U.submodule_eq_lem_112 y)).symm
  obtain ⟨σ, i₀, n0⟩ : ∃ (σ : ℂ ≃+* ℂ) (i : _), R (σ ∘ P.e i) ≠ 0 := by
    by_contra! k
    exact d (LinearMap.ext (MatrixLinearNs1132.gen P (LinearMap.ker R) (fun x (u : R x = 0) y _ => (lie x y).symm.trans (by rw [u, zero_lie])) k))
  have matrix_linear_iff_lem_120 : MatrixLinearNs100 A (fun i => R (σ ∘ P.e i)) fun i => R (σ ∘ P.f i) :=
    have r := (MatrixLinearNs1132.matrix_linear_iff_lem_120 P cm σ).2
    ⟨fun i j => by rw [lie, lie, ← map_zsmul]; exact congrArg R (r.he i j), fun i j => by
      rw [lie, lie, ← map_zsmul]; exact congrArg R (r.hf i j), fun i j d => by rw [lie, ← R.map_zero]; exact congrArg R (r.coreArithmeticDef_570 i j d)⟩
  have ne : ∀ i, R (σ ∘ P.e i) ≠ 0 := fun i => (P.matrix_linear_le_lem_378.1.con {i | R (σ ∘ P.e i) ≠ 0} ⟨i₀, n0⟩ fun i u j v w =>
    smul_ne_zero (Int.cast_ne_zero.2 v) u ((Int.cast_smul_eq_zsmul ℂ _ _).trans ((matrix_linear_iff_lem_120.he i j).symm.trans
      (by simp only [w, zero_lie])))).ge (Set.mem_univ i)
  obtain ⟨l, convexMeasureDef_642, v, v0, q⟩ := matrix_linear_iff_lem_120.wt (V := ι → ℂ) P.matrix_linear_le_lem_378.1.two ne i₀ fun q =>
    n0 (ext_of_mulVec_single fun i => (LinearMap.congr_fun q _).trans (zero_mulVec _).symm)
  have absDef_436 : ∀ τ, Lie.CoreArithmeticNs6 A l (P.μ τ) := fun τ => by
    obtain ⟨x, sq, e⟩ := t (τ.symm.trans σ)
    have matrixDef_332 : ∀ (y : IsPolynomialRingsEqPred490 n ℂ) (m : ℤ), ad L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ τ ∘ y = (I * m) • τ ∘ y → ⁅x, R (σ ∘ y)⁆ = (m * (2 * I)) • R (σ ∘ y) :=
      fun y m u => (e _ (Top.U.submodule_eq_lem_112 _)).trans (by
        rw [show σ ∘ y = τ.symm.trans σ ∘ τ ∘ y from congrArg (σ ∘ ·) (matrix_linear_eq_zero_lem_384 τ y).symm, matrix_linear_le_of_matrix_lem_2, ← matrix_eq_lem_270, matrix_linear_eq_zero_lem_1314, smul_mulVec, u, smul_smul,
          matrix_linear_eq_lem_4240, map_smul, smul_smul, show -I * (I * m) = m by rw [← mul_assoc, neg_mul, I_mul_I]; ring, map_intCast, mul_comm])
    have a := fun i => And.intro (matrixDef_332 _ _ (P.matrix_linear_eq_lem_5466 τ i)) ((matrixDef_332 _ (-P.μ τ i) (by simpa using MatrixLinearNs1132.coreArithmeticDef_20 P cm τ i)).trans
      (congrArg (· • _) (by push_cast; ring : _ = -(P.μ τ i * (2 * I)))))
    obtain ⟨c, w⟩ := MatrixLinearNs1740.z (A := A) a v0 q
    have k : ∀ m, AbsVariant A l m → MatrixLinearNs1740 (ι → ℂ) x c A _ _ (P.μ τ) l m := fun m o => by
      induction o with
      | z => exact w
      | s m i _ ih => exact ih.s matrix_linear_iff_lem_120 P.matrix_linear_le_lem_378.1.two ne a i
    exact fun m m' o o' => (k m o).IsCoreArithmeticEqPred2 (fun w => (mulVec_mulVec _ _ _).trans (by rw [sq, neg_mulVec, one_mulVec])) (k m' o')
  obtain ⟨τ, u⟩ := Top.U.matrix_linear_exists_lem_1004 P matrix_eq_zero_lem_168 z
  exact ⟨l, ⟨convexMeasureDef_642, core_arithmetic_eq_lem_21744 P.matrix_linear_le_lem_378.1 u (absDef_436 τ)⟩, Set.forall_mem_range.2 absDef_436⟩
theorem matrix_linear_exists_of_matrix_lem_24 (finrankDef_12 : Lie.ArtinGaloisStruct8) {𝔰 : Type} [LieRing 𝔰] [LieAlgebra ℂ 𝔰] [FiniteDimensional ℂ 𝔰] [LieAlgebra.IsSimple ℂ 𝔰]
    {H : LieSubalgebra ℂ 𝔰} {r : ℕ} (b : LieAlgebra.Basis (Fin r) H) {𝓥} (a : Ab b.A 𝓥) : ∃ (s : Finset (Fin r → ℤ))
    (ρ : 𝔰 →ₗ[ℂ] Matrix s s ℂ), ρ ≠ 0 ∧ (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∀ x : H, ∀ μ ∈ 𝓥, MatrixLinearNs1620 b x μ →
      ∃ X, X * X = -1 ∧ ∀ y, X * ρ y - ρ y * X = (2 * I) • ρ ⁅x.1, y⁆ := by
  obtain ⟨ϖ, w, a⟩ := a
  obtain ⟨s, ρ, s1, s2, witt_subspace_eq_lem_2272⟩ := finrankDef_12 𝔰 H r b ϖ w
  refine ⟨s, ρ, fun z => w.1 (funext fun i => by_contra fun d => ?_), s2, fun x μ m v => ?_⟩
  · have k : ∀ m m' : s, m'.1 ≠ m.1 + Pi.single i 1 := fun m m' e => by simpa [z, e] using congrFun₂ (witt_subspace_eq_lem_2272 i).1 m m'
    have := abs_le.1 (abs_le_lem_1870 w.2 i)
    have o := (s1 _).2 (.s 0 i .z)
    rw [Pi.zero_apply] at d
    obtain e | e : ϖ i = 1 ∨ ϖ i = -1 := by omega
    exacts [k ⟨0, (s1 0).2 .z⟩ ⟨_, o⟩ (by simp [e]), k ⟨_, o⟩ ⟨0, (s1 0).2 .z⟩ (by simp [e, Pi.single_neg])]
  obtain ⟨k, hk⟩ := matrix_linear_exists_lem_838 (ν := fun m : s => m.1 ⬝ᵥ μ) fun p q => sub_dotProduct p.1 q.1 μ ▸ a μ m _ _ ((s1 _).1 p.2) ((s1 _).1 q.2)
  refine ⟨diagonal fun m => I * (2 * k + 1 - 2 * (m.1 ⬝ᵥ μ : ℤ)), ?_, fun y => ?_⟩
  · rw [diagonal_mul_diagonal, ← diagonal_one, diagonal_neg]
    exact congrArg _ (funext fun m => by rcases hk m with e | e <;> rw [e] <;> push_cast <;> linear_combination I_mul_I)
  have := (MatrixLinearNs2194.coreArithmeticDef_570 (b' := b) (f := LieHom.id) (x := x.1) (z := x) fun _ => rfl)
  simp only [LieHom.id_apply, v _] at this
  induction b.span_ef.ge (LieSubalgebra.mem_top y) using LieSubalgebra.lieSpan_induction with
  | zero => simp
  | add _ _ _ _ u v => rw [lie_add, map_add, map_add, smul_add, ← u, ← v]; noncomm_ring
  | smul _ _ _ u => rw [lie_smul, map_smul, map_smul, smul_comm, ← u, mul_smul_comm, smul_mul_assoc, smul_sub]
  | lie _ _ _ _ u v =>
    rw [leibniz_lie, map_add, s2 _ ⁅_, _⁆, s2 ⁅_, _⁆, smul_add, smul_sub, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm,
      ← smul_mul_assoc, ← u, ← v, s2]
    noncomm_ring
  | mem y u =>
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := u <;> ext m m' <;>
      simp only [this, map_smul, witt_subspace_eq_lem_2272, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, transpose_apply, of_apply,
        smul_eq_mul] <;> split_ifs with e <;> simp [e] <;> ring

variable {D : PolynomialRingsNs280} {R : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ} {U V : MatrixLinearNs1520 D.n} {x y Y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem matrix_exists_lem_306 (s : D.Sub V) (m : Y ∈ matrixLinearDef_666 V) (u : y ∈ matrixLinearDef_666 V) : exp (ad D.L ℝ Y) *ᵥ y ∈ matrixLinearDef_666 V :=
  sub_add_cancel (_ *ᵥ y) y ▸ add_mem (MatrixLinearNs2232.polynomial_rings_le_lem_380 (matrix_linear_iff_lem_510 s Y m) (matrix_linear_iff_lem_510 s Y m y u)) u
open scoped Matrix.Norms.Operator in
theorem matrix_linear_exists_lem_72 (s : D.Sub V) (m : Y ∈ matrixLinearDef_666 V) (h : WittSubspaceNs114 D.L R (core_arithmetic_le_lem V)) : ∃ G G', G' * G = 1 ∧
    ∀ b ∈ core_arithmetic_le_lem V, G' * R ((exp (ad D.L ℝ Y)).map ofReal *ᵥ b) * G = R b := by
  have k : ∀ G G' A, (∀ b ∈ V, G' * R (A *ᵥ matrixLinearDef_828 D.n b) * G = R (matrixLinearDef_828 D.n b)) → ∀ b ∈ core_arithmetic_le_lem V, G' * R (A *ᵥ b) * G = R b := fun G G' A =>
    (submodule_le_lem_38 (S := LinearMap.eqLocus ((LinearMap.mulLeftRight ℂ (G', G)).comp (R.comp A.mulVecLin)) R)).2
  refine ⟨exp (R (mvpoly_poly_eq_lem_10 Y)), exp (-R (mvpoly_poly_eq_lem_10 Y)), core_arithmetic_eq_lem_1180 ℝ _, k _ _ _ fun b u => ?_⟩
  let Φ : CoreArithmeticNs1920 D.n ℝ →ₗ[ℝ] Matrix ι ι ℂ := (R.restrictScalars ℝ).comp ((ofRealCLM.toLinearMap.compLeft _).comp
    ((mulVecBilin ℝ ℝ).flip (matrix_linear_prop_of_prime_lem_26 b)))
  have e : ∀ A, Φ A = R (mvpoly_poly_eq_lem_10 (A *ᵥ matrix_linear_prop_of_prime_lem_26 b)) := fun _ => rfl
  have := has_deriv_eq_lem_8 (R (mvpoly_poly_eq_lem_10 Y)) (φ := fun t : ℝ => Φ (exp (t • ad D.L ℝ Y))) fun t =>
    (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' _ t)).congr_deriv ((e _).trans (by
      rw [e, ← mulVec_mulVec, matrix_linear_eq_of_matrix_lem_1158, ← matrix_eq_lem_400, ← matrix_linear_eq_zero_lem_1314]
      exact h _ (matrix_linear_iff_lem_426 m) _ (matrix_linear_iff_lem_426 (matrix_exists_lem_306 s (Submodule.smul_mem _ t m) (submodule_iff_lem_144 u)))))
  rw [matrix_linear_eq_lem_13572, ← matrix_linear_eq_of_matrix_lem_1158]
  simp only [e, one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  exact this
theorem CombinatoricsGraphNs618.move (a : D.ConvexMeasureNs1540 V y) (m : x ∈ D.submoduleAbsDef V y) (h : WittSubspaceNs114 D.L R (core_arithmetic_le_lem V)) (t : CombinatoricsGraphNs618 D.L R (core_arithmetic_le_lem V) x) : CombinatoricsGraphNs618 D.L R (core_arithmetic_le_lem V) y := fun σ => by
  obtain ⟨Y, o, rfl⟩ := (MatrixLinearNs2232.matrix_mem_lem_164 D V y (abelian_heights_eq_lem_404 a) x).1 m
  obtain ⟨X, sq, e⟩ := t σ
  obtain ⟨G, G', g1, g2⟩ : ∃ G G', G' * G = 1 ∧ ∀ b ∈ core_arithmetic_le_lem V, G' * R (σ ∘ ((exp (ad D.L ℝ Y)).map ofReal *ᵥ b)) * G = R (σ ∘ b) := by
    let φ : Matrix ι ι ℂ ≃+* Matrix ι ι ℂ := σ.mapMatrix
    obtain ⟨G, G', g1, g2⟩ := matrix_linear_exists_lem_72 (R := ⟨⟨fun b => φ.symm (R (σ ∘ b)), fun b c => by
      rw [← map_add, ← map_add]; exact congrArg (fun z => φ.symm (R z)) (funext fun _ => map_add σ _ _)⟩, fun c b =>
      show φ.symm (R (σ ∘ (c • b))) = c • φ.symm (R (σ ∘ b)) by rw [matrix_linear_eq_lem_4240, map_smul]; ext; simp [φ]⟩)
      a.2.1 o fun b u c v => show φ.symm _ = φ.symm _ * φ.symm _ - φ.symm _ * φ.symm _ by
        rw [matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_270, h _ (matrix_linear_mem_lem_1146 σ u) _ (matrix_linear_mem_lem_1146 σ v), map_sub, map_mul, map_mul]
    exact ⟨φ G, φ G', by rw [← map_mul, g1, map_one], fun b u => by simpa using congrArg φ (g2 b u)⟩
  have coreArithmeticDef_2204 := mul_eq_one_comm.1 g1
  refine ⟨G' * X * G, by rw [← g1]; linear_combination (norm := noncomm_ring) G' * X * coreArithmeticDef_2204 * X * G + G' * sq * G,
    matrix_linear_eq_lem_8118 σ fun b u => ?_⟩
  replace u : b ∈ core_arithmetic_le_lem V := matrix_linear_eq_zero_lem_384 σ b ▸ matrix_linear_mem_lem_1146 σ.symm u
  have k := e _ (matrix_linear_mem_lem_1146 σ (artin_galois_iff_lem_156 (A := (exp (ad D.L ℝ Y)).map ofReal) (fun c v => by
    rw [matrix_linear_eq_lem_13572, ← matrix_linear_eq_of_matrix_lem_1158]; exact matrix_linear_iff_lem_426 (matrix_exists_lem_306 a.2.1 o (submodule_iff_lem_144 v))) b u))
  have l : Matrix.map _ ofReal * Matrix.map _ ofReal = Matrix.map _ ofReal * Matrix.map _ ofReal := (Matrix.map_mul
    (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (core_arithmetic_mem_lem_320 (L := D.L) Y y)).trans (Matrix.map_mul (f := ofRealHom)))
  rw [matrix_linear_le_of_matrix_lem_2, ← matrix_eq_lem_270, matrix_linear_eq_zero_lem_1314, smul_mulVec, matrix_eq_lem_400, mulVec_mulVec, ← l, ← mulVec_mulVec, ← mulVec_smul] at k
  rw [matrix_linear_le_of_matrix_lem_2, ← matrix_eq_lem_270, ← g2 b u, ← g2 _ (matrix_linear_mem_lem_540 a.2.1 _ (Submodule.smul_mem _ _ (matrix_linear_iff_lem_426 a.2.2)) b u), ← smul_mul_assoc, ← mul_smul_comm,
    matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_zero_lem_1314, smul_mulVec, matrix_eq_lem_400, show (2 * I) • R _ = _ from k.symm]
  generalize R _ = Z
  linear_combination (norm := noncomm_ring) G' * X * coreArithmeticDef_2204 * Z * G - G' * Z * coreArithmeticDef_2204 * X * G
theorem abs_exists_lem_208 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) : ∀ U, D.CoreArithmeticNs236 U y → U ≤ D.submoduleDef_14 y → ¬ U ≤ V → ∃ U' ≤ U, MatrixLinearNs2886 D y U' ∧ ¬ U' ≤ V :=
  fun U => by
    induction U using WellFoundedLT.induction with | _ U ih =>
    intro t l d
    obtain ⟨A, B, a1, a2, -, rfl, polynomial_rings_le_lem_1056⟩ := split core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 t l fun e => d (e.le.trans bot_le)
    by_cases c : A ≤ V
    · exact (ih B polynomial_rings_le_lem_1056 a2 (polynomial_rings_le_lem_1056.le.trans l) fun e => d (sup_le c e)).imp fun _ u => ⟨u.1.trans polynomial_rings_le_lem_1056.le, u.2⟩
    · exact ⟨A, le_sup_left, a1, c⟩
theorem witt_subspace_eq_zero_lem_90 {S : WittSubspaceNs1120} (X : Ext S) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) (e : MatrixLinearNs2246 D U y) (l : U ≤ V)
    (h : WittSubspaceNs114 D.L R (core_arithmetic_le_lem V)) (t : CombinatoricsGraphNs618 D.L R (core_arithmetic_le_lem V) y) : ∀ a ∈ core_arithmetic_le_lem U, R a = 0 := by
  refine (submodule_le_lem_38 (S := LinearMap.ker R)).2 (by_contra fun d => ?_)
  obtain ⟨U', u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := abs_exists_lem_208 core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 (V := ((LinearMap.ker R).restrictScalars ℚ).comap (matrixLinearDef_828 D.n)) U e.1 e.2.1 d
  obtain ⟨D₁, φ, s, em, f1, f2, -⟩ := X.IsCoreArithmeticExistsPred526.2.2.1 D U' y core_arithmetic_eq_lem_20322
  obtain rfl := Top.MatrixLinearNs2288.matrix_linear_eq_lem_5110 f1
  have o := MatrixLinearNs2232.matrix_linear_eq_lem_426 (D := D₁) (mem_connectedComponentIn D₁.mem)
  rw [matrix_linear_eq_lem_7996, Matrix.sub_mul, sub_eq_zero, Lie.matrixMatrixDef_34, ← Top.MatrixLinearNs2288.matrix_linear_eq_lem_1280 em.2, ← Top.MatrixLinearNs2288.submodule_matrix_iff_lem_26] at f2
  have w : CoreArithmeticNs1732 D₁ D ⊤ (matrixMatrixDef_106 φ) D₁.y₀ y := ⟨e.1.1.1, fun a _ => ⟨fun b _ => by
    rw [mulVec_mulVec, mulVec_mulVec, Top.MatrixLinearNs2288.matrix_linear_eq_lem_1280 em.2], by rw [← matrix_eq_lem_1592, mulVec_mulVec, mulVec_mulVec, f2]⟩⟩
  have c1 : ∀ a b, polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 φ) *ᵥ matrix_linear_le_of_matrix_lem_2 D₁.L a b = matrix_linear_le_of_matrix_lem_2 D.L (polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 φ) *ᵥ a) (polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 φ) *ᵥ b) := fun a b => by
    rw [show polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 φ) = φ.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _, matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, mulVec_mulVec b, mulVec_mulVec b,
      Top.MatrixLinearNs2288.matrix_linear_eq_lem_1280 em.2]
  have c2 : ∀ a ∈ core_arithmetic_le_lem ⊤, polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 φ) *ᵥ a ∈ core_arithmetic_le_lem V := artin_galois_iff_lem_156 fun a _ => submodule_matrix_mem_lem_24 _ a ▸ submodule_le_lem_132 (l (u1 ⟨a, trivial, rfl⟩))
  have h' : WittSubspaceNs114 D₁.L (R.comp (polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 φ)).mulVecLin) (core_arithmetic_le_lem ⊤) := fun a u b v => (congrArg R (c1 a b)).trans (h _ (c2 a u) _ (c2 b v))
  have t' : CombinatoricsGraphNs618 D₁.L (R.comp (polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 φ)).mulVecLin) (core_arithmetic_le_lem ⊤) D₁.y₀ := fun σ => (t σ).imp fun X k => ⟨k.1, matrix_linear_eq_lem_8118 σ fun b u =>
    (k.2 _ (c2 _ u)).trans (congrArg (fun z => (2 * I) • R z) (by
      have := congrArg (·.map ofRealHom) f2
      simp only [Matrix.map_mul] at this
      rw [mulVecLin_apply, matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, ← matrix_eq_lem_270, ← matrix_eq_lem_1334 σ, ← matrix_linear_eq_lem_10968, ← matrix_linear_eq_lem_10968, ← matrix_eq_lem_270, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, smul_mulVec, smul_mulVec,
        mulVec_smul, mulVec_mulVec, mulVec_mulVec, matrix_eq_lem_400, matrix_eq_lem_400]
      exact congrArg (fun A => σ ∘ (-I • A *ᵥ b)) this))⟩
  obtain ⟨J, mvpolyPolyDef_950, E, r, A, cm, P, -⟩ := X.lie.1 _ _ _ D₁.mem ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
  obtain ⟨g, m, ⟨C⟩⟩ := (X.lie.2.1 _ _ J (WittSubspaceNs26.matrix_mem_lem_114 mvpolyPolyDef_950) E r A P cm).1 (or_iff_not_imp_left.2 fun z => prime_spectrum_ideal_norm_ideal_iff_lem_2 P (WittSubspaceNs26.matrix_mem_lem_114 mvpolyPolyDef_950) cm z h'
    (fun k => wittMvpolyPolyDef_84 (Submodule.map_le_iff_le_comap.2 fun a _ => (congrArg R (submodule_matrix_mem_lem_24 _ a).symm).trans (LinearMap.congr_fun k _)))
    (t'.move ⟨mvpolyPolyDef_950, o.2.1, matrix_linear_mem_lem_2534⟩ ⟨o.1, matrix_linear_mem_lem_2534⟩ h'))
  obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := w.symm o fun a _ k => ((s.2 (LinearMap.ker (matrixMatrixDef_106 φ).mulVecLin) fun b c (v : _ *ᵥ c = 0) =>
    ((w.2 b trivial).1 c trivial).trans (by rw [v, mulVec_zero])).resolve_right fun z => core_arithmetic_eq_lem_20322.1.2 (by
      rw [LinearMap.ker_eq_top.1 z, Submodule.map_zero])).le k
  exact (polynomial_rings_iff_of_ideal_lem.1 e).2.2 _ u1 core_arithmetic_eq_lem_20322.1.2 core_arithmetic_eq_lem_20322.1.1 (polynomial_rings_eq_lem_4406.IsConvexMeasureIffPred (U' := ⊤) (convex_measure_prop_lem_1186 fun a _ k => by
    rw [(mvpoly_poly_eq_lem_1986 a trivial).symm.trans k, map_zero]) (fun _ _ => trivial) (matrix_linear_eq_lem_13694 on C ((connectedComponentIn_eq mvpolyPolyDef_950).le o.1)))

end PureShimura.PolynomialRingsNs606.R
