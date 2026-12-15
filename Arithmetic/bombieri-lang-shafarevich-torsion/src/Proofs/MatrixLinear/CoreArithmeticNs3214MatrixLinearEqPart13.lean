import Proofs.MatrixLinear.CoreArithmeticNs3214MatrixLinearNs696

set_option autoImplicit false
noncomputable section
open Filter Topology Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
open MatrixLinearNs696
namespace MatrixLinearNs1398
variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀]

theorem matrix_linear_eq_lem_3874 (y : S →L[ℂ] S₀) (s : S) : y.completion s = (y s : S₀) := by simp
theorem abs_eq_lem_494 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (x : S →L[ℂ] S) (u : Completion S₀) : (sumDef_32 e e' x).completion u = e.completion (x.completion (e'.completion u)) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a => simp [sumDef_32]
theorem push {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} {y y' : S →L[ℂ] S₀} (h : ∀ s, y (X s) = X₀ (y' s)) {u a : Completion S} (l : MatrixLinearNs2860 X u a) :
    MatrixLinearNs2860 X₀ (y'.completion u) (y.completion a) := by
  obtain ⟨s, p, q⟩ := l
  exact ⟨fun j => y' (s j), ((y'.completion.continuous.tendsto _).comp p).congr fun j => matrix_linear_eq_lem_3874 _ _,
    ((y.completion.continuous.tendsto _).comp q).congr fun j => (matrix_linear_eq_lem_3874 _ _).trans (congrArg _ (h _))⟩
theorem matrix_linear_prop_lem_414 {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} {y y' : S →L[ℂ] S₀} (h : ∀ s, y (X s) = X₀ (y' s)) {u : Completion S} (l : MatrixLinearNs2860 X u 0) :
    MatrixLinearNs2860 X₀ (y'.completion u) 0 := map_zero y.completion ▸ push h l
theorem core_arithmetic_eq_of_tendsto_lem {X X' : Module.End ℂ S} (ad : MatrixLinearNs42 X X') {u : Completion S} (l : MatrixLinearNs2860 X u 0) : ConvexMeasureNs724 X' u := fun t => by
  obtain ⟨s, p, q⟩ := l
  refine (tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℂ) p) (((tendsto_const_nhds (x := (t : Completion S))).inner (𝕜 := ℂ) q).congr fun j => ?_)).trans
    (inner_zero_right _)
  rw [Completion.inner_coe, Completion.inner_coe, ad.symm]

variable (k : IsMatrixLinearMemPred6) (st : IsMatrixLinearIffPred2) (matrix_linear_le_lem_1054 : IsMatrixLinearExistsPred76) (artin_galois_le_lem_818 : IsFinrankMemPred4) {P : MatrixLinearNs696 S} {P₀ : MatrixLinearNs696 S₀} (p : P.IsMatrixLinearExistsPred410) (p₀ : P₀.IsMatrixLinearExistsPred410)
  {r r₀ : ℕ} {b : Fin r → Completion S} {b₀ : Fin r₀ → Completion S₀} (f : P.IsFrame b) (f₀ : P₀.IsFrame b₀)
include st p in
theorem matrix_linear_eq_zero_lem_1486 {u : Completion S} (m : u ∈ P.ConvexMeasureNs1628) : MatrixLinearNs2860 P.IsPolynomialRingsExistsPred102 u 0 := (((st S P p).1 u).1.1 m).imp fun _ a =>
  ⟨a.1, ((Completion.continuous_coe S).tendsto' 0 0 Completion.coe_zero).comp (a.2 _ (by simp))⟩
include k st matrix_linear_le_lem_1054 artin_galois_le_lem_818 p p₀ f f₀
theorem IsSubmoduleIffPred {y y' : S →L[ℂ] S₀} (h : ∀ s, y (P.IsPolynomialRingsExistsPred102 s) = P₀.IsPolynomialRingsExistsPred102 (y' s)) {u : Completion S} (l : MatrixLinearNs2860 P.IsPolynomialRingsExistsPred102 u 0) : co b₀ (y.completion u) = matrixDef_164 b₀ b y *ᵥ co b u := by
  have ad := (k S P p.1).1.adj
  have m : ∑ i, co b u i • b i ∈ P.ConvexMeasureNs1628 := f.2 ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨w, -, lw⟩ := matrix_linear_le_lem_1054 S P p (u - ∑ i, co b u i • b i) (((artin_galois_le_lem_818 S P p r b f).2.2.2.2.2.2.2.1 _).2.2.1 (funext fun i => by
    rw [co, inner_sub_right, f.1.inner_right_fintype]; exact sub_self _)) (P.IsPolynomialRingsExistsPred102, P.matrixLinearDef_476) (by simp) fun t => by
    rw [inner_sub_right, core_arithmetic_eq_of_tendsto_lem ad l t, core_arithmetic_eq_of_tendsto_lem ad (matrix_linear_eq_zero_lem_1486 st p m) t, sub_self]
  obtain ⟨s, -, q⟩ := push h lw
  funext i
  have z := tendsto_nhds_unique ((tendsto_const_nhds (x := b₀ i)).inner (𝕜 := ℂ) q)
    (tendsto_const_nhds.congr fun j => (congrFun (((artin_galois_le_lem_818 S₀ P₀ p₀ r₀ b₀ f₀).2.2.2.2.2.2.2.2.2.1 P₀.IsPolynomialRingsExistsPred102 (by simp)).1 (s j)) i).symm)
  rw [map_sub, inner_sub_right, Pi.zero_apply, sub_eq_zero, map_sum, inner_sum] at z
  refine z.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul, inner_smul_right, mul_comm]
  rfl

theorem monoAbsDef {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (h : ∀ s, e (P.IsPolynomialRingsExistsPred102 s) = P₀.IsPolynomialRingsExistsPred102 (e s)) (h' : ∀ s, e' (P₀.IsPolynomialRingsExistsPred102 s) = P.IsPolynomialRingsExistsPred102 (e' s)) {x x' x'' : S →L[ℂ] S}
    (a : ∀ s, x (P.IsPolynomialRingsExistsPred102 s) = P.IsPolynomialRingsExistsPred102 (x' s)) (a' : ∀ s, x'' (P.IsPolynomialRingsExistsPred102 s) = P.IsPolynomialRingsExistsPred102 (x s)) : matrixDef_164 b₀ b e * matrixLinearDef_1188 b x * matrixDef_164 b b₀ e' = matrixLinearDef_1188 b₀ (sumDef_32 e e' x) := by
  ext i j
  have l := matrix_linear_prop_lem_414 h' (matrix_linear_eq_zero_lem_1486 st p₀ (f₀.2.le (Submodule.subset_span ⟨j, rfl⟩)))
  have := IsSubmoduleIffPred k st matrix_linear_le_lem_1054 artin_galois_le_lem_818 p p₀ f f₀ h (matrix_linear_prop_lem_414 a' l)
  rw [IsSubmoduleIffPred k st matrix_linear_le_lem_1054 artin_galois_le_lem_818 p p f f a l, ← abs_eq_lem_494, mulVec_mulVec] at this
  exact (congrFun this i).symm
end MatrixLinearNs1398
open MatrixLinearNs1398

theorem matrix_linear_eq_lem_11364 : TensorLiouvilleStruct28 → IsMatrixLinearMemPred6 → IsMatrixLinearIffPred2 → IsMatrixLinearExistsPred76 → IsFinrankMemPred4 → IsMatrixLinearExistsPred6 → CoreArithmeticNs152 := by
  intro pl k st matrix_linear_le_lem_1054 artin_galois_le_lem_818 tr S _ _ P S₀ _ _ P₀ e e' r r₀ b b₀ p p₀ io f f₀ hN
  have n : ∀ s, e (P.N s) = P₀.N (e s) := fun s => by simp [← hN, sumDef_32, io.left]
  have h : ∀ s, e (P.IsPolynomialRingsExistsPred102 s) = P₀.IsPolynomialRingsExistsPred102 (e s) := fun s => by simp [MatrixLinearNs696.IsPolynomialRingsExistsPred102, MatrixLinearNs696.supp_coeff_eq_lem_16, n, io.d]
  have h' : ∀ s, e' (P₀.IsPolynomialRingsExistsPred102 s) = P.IsPolynomialRingsExistsPred102 (e' s) := fun s => by rw [← io.left (P.IsPolynomialRingsExistsPred102 _), h, io.right]
  have w : ∀ s, P.N (P.IsPolynomialRingsExistsPred102 s) = P.IsPolynomialRingsExistsPred102 (P.N s) - P.IsPolynomialRingsExistsPred102 s := fun s => by
    have := LinearMap.congr_fun (k S P p.1).2.2.2.2.2.2.2.2.1 s
    rw [neg_one_smul] at this
    exact (eq_add_of_sub_eq' this).trans (sub_eq_add_neg _ _).symm
  have coreArithmeticDef_782 : matrixDef_164 b₀ b e * matrixLinearDef_1188 b P.N * matrixDef_164 b b₀ e' = matrixLinearDef_1188 b₀ P₀.N :=
    hN ▸ monoAbsDef k st matrix_linear_le_lem_1054 artin_galois_le_lem_818 p p₀ f f₀ h h' (x' := P.N - 1) (x'' := P.N + 1) (fun s => by simp [w]) fun s => by simp [w]
  refine ⟨coreArithmeticDef_782, fun x c => monoAbsDef k st matrix_linear_le_lem_1054 artin_galois_le_lem_818 p p₀ f f₀ h h' (LinearMap.congr_fun c.eq) (LinearMap.congr_fun c.eq), fun s z => ?_, fun matrixLinearDef_216 => ?_⟩
  · rw [← matrix_linear_eq_lem_3874]
    exact IsSubmoduleIffPred k st matrix_linear_le_lem_1054 artin_galois_le_lem_818 p p₀ f f₀ h ⟨fun _ => s, tendsto_const_nhds, by simp only [z, Completion.coe_zero]; exact tendsto_const_nhds⟩
  obtain ⟨rfl, -, i, q, -, -, -, t⟩ := tr S P S₀ P₀ e e' r r₀ b b₀ p p₀ io f f₀
  obtain ⟨eL, matrix_linear_eq_lem_10958⟩ := t matrixLinearDef_216
  obtain ⟨-, -, -, -, g, s, -⟩ := artin_galois_le_lem_818 S P p r b f
  obtain ⟨-, -, -, -, -, s₀, -⟩ := artin_galois_le_lem_818 S₀ P₀ p₀ r b₀ f₀
  have eT : matrixLinearDef_1188 b₀ P₀.T * matrixDef_164 b₀ b e = matrixDef_164 b₀ b e * matrixLinearDef_1188 b P.T := by
    simp only [MatrixLinearNs696.T, map_add, map_smul, map_sub, ← coreArithmeticDef_782, ← eL, ← matrix_linear_eq_lem_10958, add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, i, mul_one]
  have c := ((pl _ P.n _).1 _ _ eT).2
  have o := ((pl _ P.n _).2.2.1 g).2.2.2.2.1
  rw [← s] at c o
  rw [io.n_eq, ← s₀, ← q, mul_assoc, i, mul_one] at c
  have := congrArg (· * matrixLinearDef_1188 b P.σ) c
  simp only [mul_assoc, o, mul_one] at this
  rw [← this, conjTranspose_conjTranspose]
end ProjectiveVarieties.CoreArithmeticNs3214
