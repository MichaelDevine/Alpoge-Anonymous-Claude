import Proofs.MatrixLinear.RMatrixLinearLePart2
import Proofs.ArtinGalois.MatrixLinearNs2288MvpolyPolyCoeff
import Proofs.MatrixLinear.UMatrixLinearNonempty
import Proofs.MatrixLinear.MatrixLinearNs2696MatrixLinearExistsPart2
import Proofs.CoreArithmetic.CoreArithmeticNs170CoreArithmeticIff
import Proofs.MatrixLinear.MatrixLinearNs2232MatrixSumProd
import Proofs.MatrixLinear.MatrixLinearNs2232MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1610MatrixLinearIff
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.R
open Matrix Module PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.E
variable {D D' D'' : PolynomialRingsNs280} {U V : MatrixLinearNs1520 D.n} {U' : MatrixLinearNs1520 D'.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {y' : IsPolynomialRingsEqPred490 D'.n ℝ} {y'' : IsPolynomialRingsEqPred490 D''.n ℝ} {α : MatrixLinearNs898 D D'} {β : MatrixLinearNs898 D' D''}

def CoreArithmeticNs1732 (D D' : PolynomialRingsNs280) (U : MatrixLinearNs1520 D.n) (α : MatrixLinearNs898 D D') (y : IsPolynomialRingsEqPred490 D.n ℝ) (y' : IsPolynomialRingsEqPred490 D'.n ℝ) : Prop :=
  y' ∈ D'.X ∧ ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
  ad D'.L ℝ y' *ᵥ matrix_linear_prop_of_prime_lem_26 (α *ᵥ x) = submoduleMatrixMatrixDef_2 α *ᵥ (ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x)
theorem convex_measure_prop_lem_1186 {P : IsPolynomialRingsEqPred490 D'.n ℚ → Prop} (h : ∀ a ∈ U, P (α.mulVecLin a)) : ∀ x ∈ U.map α.mulVecLin, P x := fun _ ⟨a, u, e⟩ => e ▸ h a u
theorem CoreArithmeticNs1732.mono (h : CoreArithmeticNs1732 D D' U α y y') (l : V ≤ U) : CoreArithmeticNs1732 D D' V α y y' :=
  ⟨h.1, fun a u => ⟨fun b v => (h.2 a (l u)).1 b (l v), (h.2 a (l u)).2⟩⟩
theorem CoreArithmeticNs1732.log_le_lem (h : CoreArithmeticNs1732 D D' U α y y') : ∀ w ∈ matrixLinearDef_666 U, ad D'.L ℝ y' *ᵥ submoduleMatrixMatrixDef_2 α *ᵥ w = submoduleMatrixMatrixDef_2 α *ᵥ ad D.L ℝ y *ᵥ w := by
  simp only [mulVec_mulVec]
  exact MatrixLinearNs2232.matrix_linear_mem_of_matrix_lem_70 fun a u => by rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1592, (h.2 a u).2]
theorem CoreArithmeticNs1732.comp (h : CoreArithmeticNs1732 D D' U α y y') (h' : CoreArithmeticNs1732 D' D'' U' β y' y'') (l : ∀ a ∈ U, α *ᵥ a ∈ U') : CoreArithmeticNs1732 D D'' U (β * α) y y'' :=
  ⟨h'.1, fun a u => by
    simp only [matrix_eq_lem_2850, ← mulVec_mulVec]
    exact ⟨fun b v => by rw [(h.2 a u).1 b v, (h'.2 _ (l a u)).1 _ (l b v)], by rw [(h'.2 _ (l a u)).2, (h.2 a u).2]⟩⟩
theorem CoreArithmeticNs1732.symm (h : CoreArithmeticNs1732 D D' U α y y') (o : D.ArtinGaloisNs1668 U y) (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) :
    ∃ β : MatrixLinearNs898 D' D, (∀ a ∈ U, β *ᵥ α *ᵥ a = a) ∧ CoreArithmeticNs1732 D' D (U.map α.mulVecLin) β y' y := by
  obtain ⟨f, e⟩ := (α.mulVecLin.comp U.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a u =>
    Subtype.ext (i a a.2 u))
  have k : ∀ a ∈ U, LinearMap.toMatrix' (U.subtype.comp f) *ᵥ α *ᵥ a = a := fun a u =>
    (LinearMap.toMatrix'_mulVec _ _).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨a, u⟩))
  refine ⟨_, k, o.1, convex_measure_prop_lem_1186 fun a u => ⟨convex_measure_prop_lem_1186 fun b v => ?_, ?_⟩⟩
  · rw [mulVecLin_apply, mulVecLin_apply, ← (h.2 a u).1 b v, k a u, k b v, k _ (o.2.1 a u b v)]
  · rw [mulVecLin_apply, k a u, (h.2 a u).2, mulVec_mulVec (_ *ᵥ _), MatrixLinearNs2232.matrix_linear_mem_of_matrix_lem_70 (B := 1) (fun b v => by
      rw [← mulVec_mulVec, matrix_eq_lem_1592, matrix_eq_lem_1592, k b v, one_mulVec]) _ (o.2.2 a u), one_mulVec]
theorem CoreArithmeticNs1732.matrix_linear_eq_zero_lem_1696 (h : CoreArithmeticNs1732 D D' U α y y') (t : D.CoreArithmeticNs236 U y) : D'.CoreArithmeticNs236 (U.map α.mulVecLin) y' := by
  refine ⟨⟨h.1, convex_measure_prop_lem_1186 fun a u => convex_measure_prop_lem_1186 fun b v => ⟨_, t.1.2.1 a u b v, (h.2 a u).1 b v⟩,
    convex_measure_prop_lem_1186 fun a u => (submodule_mem_lem_98 α).ge ⟨_, t.1.2.2 a u, (h.2 a u).2.symm⟩⟩, fun W s l =>
    Submodule.map_le_iff_le_comap.2 ((t.2 (U ⊓ W.comap α.mulVecLin) (fun a u b v => ⟨t.1.2.1 a u.1 b v.1,
      show α *ᵥ _ ∈ W from (h.2 a u.1).1 b v.1 ▸ s _ u.2 _ v.2⟩) fun w m => submodule_eq_lem_226.ge ⟨m.1, submodule_matrix_iff_lem_6.2 (l ⟨(submodule_mem_lem_98 α).ge
        ⟨w, m.1, rfl⟩, -(submoduleMatrixMatrixDef_2 α *ᵥ ad D.L ℝ y *ᵥ w), ?_⟩)⟩).trans inf_le_right)⟩
  rw [map_neg, mulVecLin_apply, h.log_le_lem _ (WittSubspaceNs26.matrix_linear_mem_lem_2298 t.1 m.1), matrix_linear_eq_lem_10982 t.1.1 m.2, mulVec_neg, neg_neg]
theorem matrix_linear_eq_lem_2702 (h : D.Hom D' α) (u : y ∈ D.X) : CoreArithmeticNs1732 D D' U α y (submoduleMatrixMatrixDef_2 α *ᵥ y) :=
  have k : ∀ a b, α *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (α *ᵥ a) *ᵥ α *ᵥ b := fun a b => by rw [mulVec_mulVec, h.1, mulVec_mulVec]
  ⟨h.2 y u, fun a _ => ⟨fun b _ => k a b, MatrixLinearNs1610.matrix_eq_zero_lem_182 fun φ => by rw [submodule_mem_lem_92, matrix_iff_lem_134, matrix_iff_lem_134, submodule_mem_lem_92, k]⟩⟩
theorem matrix_linear_eq_lem_6022 (u : x ∈ D.submoduleAbsDef (D.cen U) y) : CoreArithmeticNs1732 D D U 1 y x := ⟨u.1, fun a v => by
  simp only [one_mulVec, matrix_eq_lem_870, implies_true, true_and]
  rw [← sub_eq_zero, ← sub_mulVec, ← matrix_linear_eq_lem_7996, matrix_eq_lem_1910, matrix_linear_iff_lem_1038.1 u.2 _ (submodule_iff_lem_144 v), neg_zero]⟩
theorem matrix_linear_prop_lem_1822 (linear_recurrence_eq_lem_228 : PolynomialRingsNs2176) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (m0 : MatrixLinearNs14) (k : K) (matrix_linear_le_lem_368 : IsMatrixLinearEqPred1664) (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) (pc : TensorLiouvilleNs122) {C : D.LinearRecurrenceNs6} {C' : D'.LinearRecurrenceNs6} {σ u v}
    (r : PolynomialRingsNs756 D D' U α y y') (m : C.SchemesCurvesNs244 σ y y u) (m' : C'.SchemesCurvesNs244 σ y' y' v) : IsMatrixMatrixExistsPred14 u v U α α := by
  obtain ⟨E, e, P, h, i, co⟩ := pc D D' C C'
  obtain ⟨G, g⟩ := (complex_analytic_eq_lem_166 D D' E e h).1 U α
  have mp := (i σ _ _ fun N => matrixLinearDef_486 e (u N) (v N)).2 ⟨y, y, u, y', y', v, m, m', rfl, rfl, fun _ _ => artin_galois_eq_lem_6518⟩
  have c := ArtinGaloisNs1886.matrix_linear_prop_lem_760 linear_recurrence_eq_lem_228 core_arithmetic_le_lem_6338 m0 k matrix_linear_le_lem_368 co mp ((((complex_analytic_eq_lem_166 D D' E e h).2.2 U α G g).2.2 y y').2 r)
  rw [matrix_linear_iff_lem_410 (P.wf _ _ _ _ mp).2.2.2.1, CoreArithmeticNs170.polynomial_rings_eq_lem_3518] at c
  refine (matrix_linear_iff_lem_916 (C.wf _ _ _ _ m).2.2.2.1 (C'.wf _ _ _ _ m').2.2.2.1).2 fun z a => And.right ((CoreArithmeticNs170.core_arithmetic_iff_lem_832 g).1 ?_)
  rw [← CoreArithmeticNs170.abs_eq_lem_874]
  exact c _ ((CoreArithmeticNs170.core_arithmetic_iff_lem_832 g).2 ⟨a, rfl⟩)

variable (D U y) in
def MatrixLinearNs1250 : Prop := ∃ (g : ℕ) (ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) (τ : MatrixLinearNs2372.ArtinGaloisNs1088 g), τ ∈ MatrixLinearNs2372.absDef_314 g ∧ Set.InjOn ρ U ∧
  (∀ x ∈ U, MatrixLinearNs2372.PolynomialRingsNs660 (ρ x) ∧ ∀ x' ∈ U, ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ ∃ r : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] MatrixLinearNs2372.AbelianHeightsNs14 g ℝ,
    (∀ x, r (matrix_linear_prop_of_prime_lem_26 x) = MatrixLinearNs2372.toR (ρ x)) ∧ ∀ x ∈ matrixLinearDef_666 U, MatrixLinearNs2372.artinGaloisDef_132 τ * r x - r x * MatrixLinearNs2372.artinGaloisDef_132 τ = (2 : ℝ) • r (ad D.L ℝ y *ᵥ x)
theorem polynomial_rings_iff_of_ideal_lem : MatrixLinearNs2246 D U y ↔ D.CoreArithmeticNs236 U y ∧ U ≤ D.submoduleDef_14 y ∧ ∀ V ≤ U, V ≠ ⊥ → D.CoreArithmeticNs236 V y → ¬ MatrixLinearNs1250 D V y :=
  and_congr_right' (and_congr_right' (forall₃_congr fun _ _ _ => ⟨fun h t ⟨g, ρ, τ, r⟩ => h g ρ τ ⟨t, r⟩,
    fun h g ρ τ r => h r.1 ⟨g, ρ, τ, r.2⟩⟩))
theorem CoreArithmeticNs1732.IsConvexMeasureIffPred (h : CoreArithmeticNs1732 D D' U α y y') (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) (l : ∀ a ∈ U, α *ᵥ a ∈ U') (s : MatrixLinearNs1250 D' U' y') : MatrixLinearNs1250 D U y := by
  obtain ⟨g, ρ, τ, s1, s2, witt_subspace_eq_lem_2272, r, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560⟩ := s
  exact ⟨g, ρ.comp α.mulVecLin, τ, s1, fun a u b v e => sub_eq_zero.1 (i _ (sub_mem u v) ((mulVec_sub _ _ _).trans
    (sub_eq_zero.2 (s2 (l a u) (l b v) e)))), fun a u => ⟨(witt_subspace_eq_lem_2272 _ (l a u)).1, fun b v => (congrArg ρ ((h.2 a u).1 b v)).trans
      ((witt_subspace_eq_lem_2272 _ (l a u)).2 _ (l b v))⟩, r.comp (submoduleMatrixMatrixDef_2 α).mulVecLin, fun a => (congrArg r (matrix_eq_lem_1592 α a)).trans (witt_subspace_eq_lem_3180 _), fun w u =>
        (witt_subspace_le_lem_560 _ (submodule_matrix_iff_lem_6.1 (matrix_linear_iff_lem_238.2 l u))).trans (congrArg (fun z => (2 : ℝ) • r z) (h.log_le_lem w u))⟩
theorem matrix_linear_eq_lem_13694 (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) {g m : ℕ} {J : IsPolynomialRingsEqPred490 D.n ℝ} (c : MatrixLinearNs642.CombinatoricsGraphNs30 D.L J g m) (h : y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D.L J) : MatrixLinearNs1250 D ⊤ y := by
  obtain ⟨c⟩ := Top.U.matrix_linear_nonempty_lem_10 MatrixLinearNs2372.matrix_linear_eq_lem_7998 on c h
  let φ : MatrixLinearNs2372.AbelianHeightsNs14 g ℚ →+* MatrixLinearNs2372.AbelianHeightsNs14 g ℝ := (Rat.castHom ℝ).mapMatrix
  refine ⟨g, Fintype.linearCombination ℚ c.ρ, c.τ₀, c.mem, ((injective_iff_map_eq_zero _).2 fun a u =>
    funext (Fintype.linearIndependent_iff.1 c.ind a u)).injOn,
    fun a _ => ⟨?_, fun b _ => sum_eq_of_matrix_lem_116 _ c.lie a b⟩, Fintype.linearCombination ℝ fun k => φ (c.ρ k), fun a => ?_, fun w _ => ?_⟩
  · simp only [MatrixLinearNs2372.PolynomialRingsNs660, Fintype.linearCombination_apply, transpose_sum, transpose_smul, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, c.prop_fld_2142, smul_zero, Finset.sum_const_zero]
  · ext; simp [Fintype.linearCombination_apply, φ, MatrixLinearNs2372.toR, matrix_linear_prop_of_prime_lem_26, Matrix.sum_apply]
  · have := sum_eq_of_matrix_lem_116 (L := D.L) (fun k => φ (c.ρ k)) (fun i j => by
      rw [← map_mul, ← map_mul, ← map_sub, c.lie]
      ext; simp [φ, Matrix.sum_apply]) y w
    rw [← (((MatrixLinearNs2372.matrix_linear_eq_lem_7998 g).1 _ c.mem).2.2.2.2 _).1 c.artinGaloisDef_132, Fintype.linearCombination_apply, Fintype.linearCombination_apply, this,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
        (Commute.map ((c.cen k).1 i) φ).smul_right _).smul_left _ : Commute (∑ k, c.t k • (c.z k).map Rat.cast) _).eq,
      add_sub_add_right_eq_sub, smul_sub]
    rfl
theorem CoreArithmeticNs1732.IsSumPrimeExistsPred2 (h : CoreArithmeticNs1732 D D' U α y y') (e : MatrixLinearNs2246 D U y) (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) (l : U.map α.mulVecLin ≤ D'.submoduleDef_14 y') :
    MatrixLinearNs2246 D' (U.map α.mulVecLin) y' := by
  obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h.symm e.1.1 i
  refine polynomial_rings_iff_of_ideal_lem.2 ⟨h.matrix_linear_eq_zero_lem_1696 e.1, l, fun V u v t s => ?_⟩
  have k : ∀ w ∈ V, β *ᵥ w ∈ U ∧ α *ᵥ β *ᵥ w = w := fun w m => (u m).elim fun a p => by
    rw [← p.2, mulVecLin_apply, mvpoly_poly_eq_lem_1986 a p.1]; exact ⟨p.1, rfl⟩
  have l' : V.map β.mulVecLin ≤ U := Submodule.map_le_iff_le_comap.2 fun w m => (k w m).1
  exact (polynomial_rings_iff_of_ideal_lem.1 e).2.2 _ l' (fun z => v (eq_bot_iff.2 fun w m => (k w m).2.symm.trans ((congrArg _ (z.le ⟨w, m, rfl⟩)).trans
    (mulVec_zero _)))) ((polynomial_rings_eq_lem_4406.mono u).matrix_linear_eq_zero_lem_1696 t) ((h.mono l').IsConvexMeasureIffPred (fun a m => i a (l' m))
      (convex_measure_prop_lem_1186 fun w m => (k w m).2.symm ▸ m) s)
theorem matrix_linear_le_lem_1848 (h : D.ConvexMeasureNs1540 V y) : D.submoduleDef_14 y ≤ V := sInf_le h.2
theorem matrix_linear_le_lem_2342 (h : D.Hom D' α) (u : y ∈ D.X) : (D.submoduleDef_14 y).map α.mulVecLin ≤ D'.submoduleDef_14 (submoduleMatrixMatrixDef_2 α *ᵥ y) :=
  have a := matrix_linear_eq_lem_13516 (h.2 y u)
  Submodule.map_le_iff_le_comap.2 (matrix_linear_le_lem_1848 ⟨u, fun b v c w => show α *ᵥ _ ∈ D'.submoduleDef_14 _ from
    ((matrix_linear_eq_lem_2702 (U := ⊤) h u).2 b trivial).1 c trivial ▸ a.2.1 _ v _ w, submodule_matrix_iff_lem_6.2 a.2.2⟩)
theorem submodule_iff_lem_46 {a : IsPolynomialRingsEqPred490 D.n ℚ} : a ∈ matrixLinearDef_916 D U V ↔ ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ V := by
  simp only [matrixLinearDef_916, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, matrix_eq_lem_1910 a, neg_mem_iff]
theorem matrix_linear_le_lem_222 (h : D.ArtinGaloisNs1668 V y) : D.ConvexMeasureNs1540 (matrixLinearDef_916 D V V) y :=
  ⟨h.1, fun a u b v => submodule_iff_lem_46.2 fun c w => by
    rw [← sub_eq_of_eq_add (matrix_linear_eq_lem_128 a b c)]
    exact sub_mem (submodule_iff_lem_46.1 u _ (submodule_iff_lem_46.1 v c w)) (submodule_iff_lem_46.1 v _ (submodule_iff_lem_46.1 u c w)),
    matrix_linear_iff_lem_1258.2 fun φ => submodule_iff_lem_46.2 ((matrix_linear_iff_lem_1104.1 h).2.2 φ)⟩
theorem matrix_linear_le_lem_2146 (h : D.ArtinGaloisNs1668 V y) : matrixLinearDef_916 D V V ≤ V ⊔ D.cen V := fun a u => by
  obtain ⟨v, v1, v2⟩ := complex_analytic_exists_of_submodule_lem V (fun _ => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 h) a
  refine Submodule.mem_sup.2 ⟨v, v1, a - v, matrix_linear_iff_lem_1120.2 fun b w => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 h ?_ fun c m => ?_, add_sub_cancel _ _⟩
  · rw [mulVec_sub, matrix_eq_lem_1910]
    exact sub_mem (neg_mem (submodule_iff_lem_46.1 u b w)) (h.2.1 b w v v1)
  · rw [matrix_eq_lem_1636, v2 _ (h.2.1 b w c m), neg_zero]
abbrev MatrixLinearNs2886 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) : MatrixLinearNs1520 D.n → Prop := Minimal fun V => D.CoreArithmeticNs236 V y ∧ V ≠ ⊥
theorem split (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (t : D.CoreArithmeticNs236 U y) (l : U ≤ D.submoduleDef_14 y) (d : U ≠ ⊥) :
    ∃ V V', MatrixLinearNs2886 D y V ∧ D.CoreArithmeticNs236 V' y ∧ V' ≤ D.cen V ∧ U = V ⊔ V' ∧ V' < U := by
  obtain ⟨V, v, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V => D.CoreArithmeticNs236 V y ∧ V ≠ ⊥) U ⟨t, d⟩
  have o := m.1.1.1
  have o' := matrix_linear_mem_lem_2098 t.1 (core_arithmetic_le_lem_6338 D V y o).2.2.2.1
  obtain ⟨V', a1, a2, a3⟩ := (val_fld_3346 D _ y).1 o'
  have polynomial_rings_le_lem_1128 : U ≤ V ⊔ U ⊓ D.cen V := fun a u => by
    obtain ⟨b, mvpoly_poly_eq_lem_1986, c, c1, rfl⟩ := Submodule.mem_sup.1 (matrix_linear_le_lem_2146 o (matrix_linear_le_lem_1848 (matrix_linear_le_lem_222 o) (l u)))
    exact Submodule.add_mem_sup mvpoly_poly_eq_lem_1986 ⟨(U.add_mem_iff_right (v mvpoly_poly_eq_lem_1986)).1 u, c1⟩
  have polynomial_rings_le_lem_1056 : matrixLinearDef_666 (U ⊓ D.cen V) ⊓ D.pp y ≤ matrixLinearDef_666 V' := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (matrix_linear_iff_lem_238.2 a1)) (by
    rw [finrank_eq_lem_152 o', finrank_eq_lem_152 a2.1]
    exact Nat.mul_le_mul_left 2 ((val_fld_3436 D _ y o').2.1 V' a2.1 a3.ge).1)).ge.trans inf_le_left
  refine ⟨V, V', m, a2, a1.trans inf_le_right, le_antisymm (t.2 _ (fun a u b w => ?_) fun w u => ?_) (sup_le v (a1.trans inf_le_left)),
    (a1.trans inf_le_left).lt_of_ne fun e => m.1.2 (eq_bot_iff.2 (((val_fld_3346 D V y).2 m.1.1).2.1.ge.trans (Submodule.span_le.2 ?_)))⟩
  · obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 u
    obtain ⟨b, q, b', q', rfl⟩ := Submodule.mem_sup.1 w
    rw [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, matrix_linear_iff_lem_1120.1 (a1 q').2 a p, matrix_eq_lem_1910 a' b, matrix_linear_iff_lem_1120.1 (a1 p').2 b q, add_zero, neg_zero,
      zero_add]
    exact Submodule.add_mem_sup (o.2.1 a p b q) (a2.1.2.1 a' p' b' q')
  · obtain ⟨b, mvpoly_poly_eq_lem_1986, c, c1, rfl⟩ := Submodule.mem_sup.1 (matrix_linear_eq_lem_5590.le (matrix_linear_iff_lem_238.2 polynomial_rings_le_lem_1128 u.1))
    rw [matrix_linear_eq_lem_5590, ← neg_mem_iff, ← matrix_linear_eq_lem_10982 o.1 u.2, mulVec_add, mulVec_add]
    exact Submodule.add_mem_sup (WittSubspaceNs26.matrix_linear_mem_lem_2298 o (WittSubspaceNs26.matrix_linear_mem_lem_2298 o mvpoly_poly_eq_lem_1986)) (polynomial_rings_le_lem_1056 ⟨WittSubspaceNs26.matrix_linear_mem_lem_2298 o' (WittSubspaceNs26.matrix_linear_mem_lem_2298 o' c1), _, rfl⟩)
  · rintro _ ⟨a, p, b, q, rfl⟩
    exact matrix_linear_iff_lem_1120.1 (a1 (e.ge (v q))).2 a p
theorem sum_le_of_prime_lem_10 (e : MatrixLinearNs2246 D U y) (t : D.CoreArithmeticNs236 V y) (l : V ≤ U) : MatrixLinearNs2246 D V y := ⟨t, l.trans e.2.1, fun W u => e.2.2 W (u.trans l)⟩

end PureShimura.PolynomialRingsNs606.R
