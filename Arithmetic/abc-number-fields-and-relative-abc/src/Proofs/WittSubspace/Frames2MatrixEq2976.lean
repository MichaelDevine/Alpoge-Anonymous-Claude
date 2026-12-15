import Proofs.WittSubspace.Frames2MatrixZmodStruct6Part2

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace CoreArithmeticNs1820

variable {p : ℕ} [Fact p.Prime]

theorem matrix_eq_lem_2976 (σ : Type) [Fintype σ] [DecidableEq σ] : IsFrame (1 : Matrix σ σ (WittSubspaceNs46 p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (WittSubspaceNs46 p)) α l).coeff 0) = fun α =>
      Pi.single α (1 : MatrixLinearNs370.AlgClosureLoc6 p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold IsFrame
  rw [key]
  convert (Pi.basisFun (MatrixLinearNs370.AlgClosureLoc6 p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]

theorem core_arithmetic_le_lem_4018 {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith

theorem abs_le_lem_536 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x y x' y' : X)
    {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x' y'| ≤ norm_integral_eq_of_measurable_lem x * ε + (norm_integral_eq_of_measurable_lem y + ε) * ε := by
  have first : |tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x y'| ≤ norm_integral_eq_of_measurable_lem x * ε :=
    (abs_le_lem_896 x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (convex_measure_eq_zero_lem_728 x))
  have hny : norm_integral_eq_of_measurable_lem y' ≤ norm_integral_eq_of_measurable_lem y + ε := by
    have := dist_triangle y' y 0
    simp only [CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem] at *
    linarith
  have second : |tensorLiouvilleDef_126 x y' - tensorLiouvilleDef_126 x' y'| ≤ (norm_integral_eq_of_measurable_lem y + ε) * ε := by
    rw [convex_measure_eq_lem_500 x y', convex_measure_eq_lem_500 x' y']
    exact (abs_le_lem_896 y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((convex_measure_eq_zero_lem_728 y').trans hny))
  calc |tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x' y'| = |(tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x y') + (tensorLiouvilleDef_126 x y' - tensorLiouvilleDef_126 x' y')| := by ring_nf
    _ ≤ |tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x y'| + |tensorLiouvilleDef_126 x y' - tensorLiouvilleDef_126 x' y'| := abs_add_le _ _
    _ ≤ norm_integral_eq_of_measurable_lem x * ε + (norm_integral_eq_of_measurable_lem y + ε) * ε := add_le_add first second

end CoreArithmeticNs1820

open CoreArithmeticNs1820 in
theorem core_arithmetic_eq_lem_4244 : CoreArithmeticNs1820 := by
  intro h_ne_zero_hyp_354 p _ _ W n ζ ξ κ _ _ hex h_eq_hyp_6812 matrix_linear_mem_lem_1702 A σ _ _ _ _ Z w a b IsConvexMeasureExistsPred82 hw
  obtain ⟨κ₁, l, h_ne_zero_hyp_48⟩ := hex.zeta
  obtain ⟨E, hE, h_step_hyp_47996⟩ := matrix_linear_mem_lem_1702 (I := Bool) (τ := fun _ => σ) Z w
      (fun _ => (1 : Matrix σ σ (WittSubspaceNs46 p)))
    (fun i => if i then a else b) IsConvexMeasureExistsPred82 hw fun _ => matrix_eq_lem_2976 σ
  have hG := h_ne_zero_hyp_48.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * Heights.matrixMatrixDef_4 σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |tensorLiouvilleDef_126 (ξ Z w a) (ξ Z w b) - G| ≤
      (norm_integral_eq_of_measurable_lem (ξ Z w a) + norm_integral_eq_of_measurable_lem (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := h_step_hyp_47996 ε hε
    have h_step_hyp_35032 : ∀ c : σ × Fin n → ℝ≥0, MatrixLinearExpansionNs (artin_galois_eq_lem_1890 hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (artin_galois_eq_lem_1890 hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [h_eq_hyp_6812.base E c hE] at h
      exact (h_ne_zero_hyp_354 p W.M fun _ => artin_galois_eq_lem_1890 hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have artin_galois_eq_lem_276 := h_step_hyp_35032 a (by simpa using hN true)
    have cont_sum_eq_lem_2 := h_step_hyp_35032 b (by simpa using hN false)
    have hip : tensorLiouvilleDef_126 (artin_galois_eq_lem_1890 hΦ (ζ E a)) (artin_galois_eq_lem_1890 hΦ (ζ E b)) = G := by
      rw [ConvexMeasureNs826.convex_measure_eq_lem_7356]; exact hG
    have := abs_le_lem_536 (ξ Z w a) (ξ Z w b) _ _ artin_galois_eq_lem_276 cont_sum_eq_lem_2
    rw [hip] at this
    nlinarith
  have h0 := core_arithmetic_le_lem_4018 (add_nonneg (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace CoreArithmeticNs3982

variable {p : ℕ} [Fact p.Prime]

theorem core_arithmetic_le_lem_3692 {L : Type*} [CoreArithmeticExtendNs4 L] {x y : FilteredRingGrading L} (h : ∀ ε > 0, MatrixLinearExpansionNs x y ε) : x = y := by
  have le : ∀ {x y : FilteredRingGrading L}, (∀ ε > 0, MatrixLinearExpansionNs x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact FilteredRingGrading.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))

theorem core_arithmetic_eq_of_zmod_lem_50 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {q : ℕ} [NeZero q] {E : σ → towerBound → ZMod q}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (i : τ ↪ σ) : MatrixLinearNs1134 fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 f hf)

theorem core_arithmetic_prop_of_matrix_coeff_lem {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ)
    (M : Matrix τ σ (WittSubspaceNs46 p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : IsFrame M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (MatrixLinearNs370.AlgClosureLoc6 p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold IsFrame
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective

end CoreArithmeticNs3982

open CoreArithmeticNs3982 in
theorem ArtinGaloisNs962 : CoreArithmeticNs3982 := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a IsConvexMeasureExistsPred82 hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let artinGaloisDef_540 : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (WittSubspaceNs46 p) := fun b => match b with
    | false => (1 : Matrix σ σ (WittSubspaceNs46 p))
    | true => S.map (Int.cast : ℤ → WittSubspaceNs46 p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have absDef_256 : IsFrame (S.map (Int.cast : ℤ → WittSubspaceNs46 p)) := core_arithmetic_prop_of_matrix_coeff_lem i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have matrix_linear_le_lem_2192 : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], IsFrame (1 : Matrix ρ ρ (WittSubspaceNs46 p)) :=
      fun {ρ} _ _ =>
    core_arithmetic_prop_of_matrix_coeff_lem (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, sum_ne_zero_of_abs_lem⟩ := tr Z w L b IsConvexMeasureExistsPred82 hw fun b => by cases b; exacts [matrix_linear_le_lem_2192, absDef_256]
  have h_lt_hyp_2190 : MatrixLinearNs1134 fun ω k => E (i k) ω := core_arithmetic_eq_of_zmod_lem_50 hE i
  have lin_indep_exists_lem : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : MatrixLinearNs1134 fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert h_lt_hyp_2190 using 3 with ω k
    exact congrFun (congrFun lin_indep_exists_lem k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (WittSubspaceNs46 p)) a' hE hU matrix_linear_le_lem_2192
  rw [lin_indep_exists_lem, rule.base _ a' h_lt_hyp_2190, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have h_step_hyp_33792 : S.map (Int.cast : ℤ → WittSubspaceNs46 p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine core_arithmetic_le_lem_3692 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := sum_ne_zero_of_abs_lem (ε / 2) (half_pos hε)
  have h0 : MatrixLinearExpansionNs (artin_galois_eq_lem_1890 hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : MatrixLinearExpansionNs (artin_galois_eq_lem_1890 hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → WittSubspaceNs46 p)) a' := sub.trans pulled
    rw [e, ← h_step_hyp_33792]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace WittSubspaceNs986

variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_prop_of_matrix_det_lem {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (WittSubspaceNs46 p))
    (hM : IsUnit M.det) : IsFrame M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit

theorem core_arithmetic_le_lem_3692 (h_ne_zero_hyp_354 : CoreArithmeticNs2248) {M : ConvexMeasureNs826.{0} (MatrixLinearNs370.AlgClosureLoc6 p)} {x y : M.F}
    (h : ∀ ε > 0, MatrixLinearExpansionNs x y ε) : x = y := by
  have hx : IsPrimeEventuallyPred8 p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using MatrixLinearNs1650.MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 x le_rfl⟩
  have hy : IsPrimeEventuallyPred8 p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D :=
              pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (h_ne_zero_hyp_354 p M (fun _ => x)).2.1 x y hx hy

end WittSubspaceNs986

open WittSubspaceNs986 in
theorem witt_subspace_eq_lem_1624 : WittSubspaceNs986 := by
  intro h_ne_zero_hyp_354 p _ _ W n ζ ξ κ _ _ _ h_eq_hyp_6812 hT σ _ _ M a hM hbase A _ _ Z w IsConvexMeasureExistsPred82 hw
  obtain ⟨E, hE, h_step_hyp_47996⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1)
      (fun _ => a) IsConvexMeasureExistsPred82 hw
    (fun b => by cases b
                 · exact witt_subspace_prop_of_matrix_det_lem 1 (by simp)
                 · exact witt_subspace_prop_of_matrix_det_lem M hM)
  have statement_type_bridge : ξ E M a = ξ E 1 a := (hbase E hE).trans (h_eq_hyp_6812.base E a hE).symm
  refine core_arithmetic_le_lem_3692 h_ne_zero_hyp_354 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := h_step_hyp_47996 (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [statement_type_bridge] at top
  simpa using (top.symm.trans bot)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (MatrixLinearExpansionNs convexMeasureDef_274 ConvexMeasureCellNs8)

namespace WittSubspaceNs888

variable {p : ℕ} [Fact p.Prime]

def wittTeichmullerMatrixDef {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) :
    Matrix σ σ (WittSubspaceNs46 p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : MatrixLinearNs370.AlgClosureLoc6 p) else 1

theorem witt_subspace_eq_lem_76 {σ : Type} [DecidableEq σ] (t : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) :
    wittTeichmullerMatrixDef ∅ t = 1 := by
  simp [wittTeichmullerMatrixDef]

theorem witt_teichmuller_matrix_eq_lem {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) :
    wittTeichmullerMatrixDef Finset.univ t = Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : MatrixLinearNs370.AlgClosureLoc6 p) := by
  simp [wittTeichmullerMatrixDef]

theorem witt_subspace_eq_lem_1318 [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ}
    (hβ : β ∉ s)
    (t : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) : wittTeichmullerMatrixDef (insert β s) t =
        wittTeichmullerMatrixDef_2 β (t β) (wittTeichmullerMatrixDef s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [wittTeichmullerMatrixDef, wittTeichmullerMatrixDef_2, hβ]
    · simp [wittTeichmullerMatrixDef, wittTeichmullerMatrixDef_2, Matrix.diagonal_apply_ne _ hα]
  · simp [wittTeichmullerMatrixDef, wittTeichmullerMatrixDef_2, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all

theorem witt_subspace_prop_lem_106 [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (t : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) :
    IsFrame (wittTeichmullerMatrixDef s t) := by
  let u : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (wittTeichmullerMatrixDef s t α l).coeff 0) = u • fun α =>
      Pi.basisFun (MatrixLinearNs370.AlgClosureLoc6 p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [wittTeichmullerMatrixDef, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [wittTeichmullerMatrixDef, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold IsFrame
  rw [e]
  exact (Pi.basisFun (MatrixLinearNs370.AlgClosureLoc6 p) σ).linearIndependent.units_smul u

theorem witt_subspace_eq_lem_2438 (lim : CoreArithmeticNs2248) {M : ConvexMeasureNs826.{0} (MatrixLinearNs370.AlgClosureLoc6 p)} (N : ConvexMeasureCellNs8 M) {y z : M.F}
    (hy : N.WittSubspacePointsNs4 y)
    (s : ℕ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) (h : IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 (N.tor p D (s D)) • y) z) :
        z = y := by
  have fix : (fun D => convexMeasureDef_274 (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => PlacedTensorLiouville.MatrixLinearNs1650.convex_measure_eq_lem_7458 fun a => ConvexMeasureCellNs8.convex_measure_iff_lem_206 (hy a) _
  rw [fix] at h
  have const : IsPrimeEventuallyPred8 p (fun _ => y) y := ⟨0, .of_forall fun _ => MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const

end WittSubspaceNs888

open WittSubspaceNs888 in
theorem witt_subspace_eq_lem_1472 : WittSubspaceNs888 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (wittTeichmullerMatrixDef s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [witt_subspace_eq_lem_76]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, h_witt_le_hyp, h_step_hyp_50694⟩ := hR.convexMeasureDef_208 E β hE
      have h := h_step_hyp_50694 (wittTeichmullerMatrixDef s t) a (t β) (witt_subspace_prop_lem_106 s t)
      beta_reduce at h h_witt_le_hyp
      rw [ih, ← witt_subspace_eq_lem_1318 hβ] at h
      exact witt_subspace_eq_lem_2438 lim N (h_witt_le_hyp a) _ h
  simpa [witt_teichmuller_matrix_eq_lem] using key Finset.univ

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace MatrixLinearNs1256

def matrixDetDef_52 {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))

theorem det_eq_lem_156 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ)
    (c : R) :
    (matrixDetDef_52 α γ c).det = 1 := by
  have artin_galois_le_lem_3434 : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold matrixDetDef_52
  rw [artin_galois_le_lem_3434 α, artin_galois_le_lem_3434 γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]

theorem matrix_linear_eq_of_matrix_lem_330 {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = matrixDetDef_52 α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixDetDef_52, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply,
        Finset.sum_add_distrib,
      add_mul]
  · simp [matrixDetDef_52, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]

end MatrixLinearNs1256

theorem matrix_linear_eq_lem_8950 : MatrixLinearNs1256 := by
  intro hN h_step_hyp_16080 hSB p _ _ W n ζ ξ κ hn hp hex h_eq_hyp_6812 hT hU A σ _ _ _ _ Z w a α γ i χ coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 hw h_step_hyp_24042
  rw [MatrixLinearNs1256.matrix_linear_eq_of_matrix_lem_330]
  refine h_step_hyp_16080 hN p W n ζ ξ κ hn hp hex h_eq_hyp_6812 hT
      (MatrixLinearNs1256.matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i * χ)) a ?_ ?_ Z w IsConvexMeasureExistsPred82 hw
  · rw [MatrixLinearNs1256.det_eq_lem_156 coeff_ne_zero_of_val_lem]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex h_eq_hyp_6812 hT hU E a α γ i χ coeff_ne_zero_of_val_lem hE h_step_hyp_24042

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end
