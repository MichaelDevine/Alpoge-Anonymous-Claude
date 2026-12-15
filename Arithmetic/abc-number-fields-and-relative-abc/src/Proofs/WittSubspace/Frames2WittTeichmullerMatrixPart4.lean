import Proofs.WittSubspace.Frames2MatrixZmodStruct6Part2

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace WittSubspaceNs204

variable {p : ℕ} [Fact p.Prime]

theorem witt_teichmuller_matrix_prop_lem_2 {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l
        (WittVector.teichmuller p (t : MatrixLinearNs370.AlgClosureLoc6 p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one

theorem witt_teichmuller_matrix_eq_lem_2 {A σ : Type} [Fintype A] [DecidableEq A] (l : A)
    (t : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ)
    (w : Matrix σ A (WittSubspaceNs46 p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : MatrixLinearNs370.AlgClosureLoc6 p))) =
        wittTeichmullerMatrixDef_2 l t w := by
  ext α k
  rw [Matrix.mul_diagonal, wittTeichmullerMatrixDef_2, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]

theorem witt_subspace_exists_lem_10 {W : MatrixLinearNs370.primeZmodDef_40 p} (u : (PlacedTensorLiouville.MatrixLinearNs1650.TensorLiouvilleTellNs W.M)ˣ) :
    ∃ (Φ : W.M.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hΦ : ConvexMeasureNs826.ConvexMeasureNs748 Φ), ∀ x, artin_galois_eq_lem_1890 hΦ x =
        PlacedTensorLiouville.MatrixLinearNs1650.convexMeasureDef_274 u • x := by
  obtain ⟨Φ, hΦ, app⟩ := ConvexMeasureNs826.convex_measure_eq_lem_2804 u
  exact ⟨Φ, hΦ, fun x => FilteredRingGrading.ext (funext
      fun s => by rw [PlacedTensorLiouville.MatrixLinearNs1650.convex_measure_eq_lem_3580, PlacedTensorLiouville.MatrixLinearNs1650.convex_measure_eq_lem_5926, app])⟩

theorem prime_le_lem_94 (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop,
    c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)

end WittSubspaceNs204

open WittSubspaceNs204 in
theorem witt_subspace_eq_lem_3524 : WittSubspaceNs204 := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨witt_teichmuller_matrix_prop_lem_2 l t, fun Z I τ _ _ L a IsConvexMeasureExistsPred82 hL => ⟨Z, IsConvexMeasureExistsPred82, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, artin_galois_le_lem_2912⟩ := rule.convexMeasureDef_208 Z l IsConvexMeasureExistsPred82
  choose c hc using fun i => artin_galois_le_lem_2912 (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and
      (eventually_all.2 fun i => prime_le_lem_94 (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, h_diff_hyp_60⟩ := witt_subspace_exists_lem_10 (N.tor p D (wittSubspaceDef_788 D t))
  obtain ⟨Ψ, hΨ, h_step_hyp_34498⟩ := witt_subspace_exists_lem_10 (N.tor p D (wittSubspaceDef_788 D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [h_step_hyp_34498, h_diff_hyp_60, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [h_diff_hyp_60, witt_teichmuller_matrix_eq_lem_2]
    exact (hD.1 i).mono (hD.2 i)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)
open PlacedTensorLiouville.MatrixLinearNs370 (MatrixLinearNs1134 convex_measure_prop_of_surj_lem_8)

namespace MatrixLinearNs1096

def matrixSumDef_36 {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0

theorem sum_eq_lem_1560 {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((matrixSumDef_36 i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [matrixSumDef_36]

theorem matrix_linear_eq_of_matrix_lem_1202 {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) :
    (M * (matrixSumDef_36 i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [matrixSumDef_36]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [matrixSumDef_36, this]
  · simp

variable {p : ℕ} [Fact p.Prime]

theorem matrix_linear_prop_of_matrix_lem_16 {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (WittSubspaceNs46 p)} (hM : IsFrame M) :
        IsFrame (M * (matrixSumDef_36 i).map (Int.cast : ℤ → WittSubspaceNs46 p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs370.AlgClosureLoc6 p) fun β =>
      Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs370.AlgClosureLoc6 p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (matrixSumDef_36 i).map (Int.cast : ℤ → WittSubspaceNs46 p)) γ l).coeff 0) = fun γ β =>
          (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, matrix_linear_eq_of_matrix_lem_1202]
  rw [h]
  exact hM

theorem witt_subspace_prop_of_matrix_det_lem_4 {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (WittSubspaceNs46 p)} {w : Matrix σ A (WittSubspaceNs46 p)}
    (hL : IsFrame L) (hw : IsFrame w) : IsFrame (L * w) := by
  let f : WittSubspaceNs46 p →+* MatrixLinearNs370.AlgClosureLoc6 p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) :=
    Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l =>
      ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f,
        ← WittVector.constantCoeff_apply,
      map_sum]
  rw [h] at this
  exact this

end MatrixLinearNs1096

open MatrixLinearNs1096 in
theorem matrix_linear_eq_lem_12258 : MatrixLinearNs1096 := by
  intro linear_recurrence_eq_zero_of_submodule_matrix_lem_4 p _ _ W n ζ ξ κ _ _ _ rule core_arithmetic_exists_lem_1016 A σ I τ _ _ _ _ _ _ Z w L a IsConvexMeasureExistsPred82 hw hL
  classical
  obtain ⟨i, g, diff_det_eq_of_matrix_lem_6, hg⟩ := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 p A σ w hw
  obtain ⟨V, h_step_hyp_16490, -, -⟩ := rule.core_arithmetic_eq_lem_5888 (B := Unit) Z Z IsConvexMeasureExistsPred82 IsConvexMeasureExistsPred82
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (WittSubspaceNs46 p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (WittSubspaceNs46 p) := (matrixSumDef_36 i).map (Int.cast : ℤ → WittSubspaceNs46 p)
  let Q : Matrix A (A ⊕ Unit) (WittSubspaceNs46 p) :=
      (matrixSumDef_36 (Function.Embedding.refl A)).map (Int.cast : ℤ → WittSubspaceNs46 p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, diff_det_eq_of_matrix_lem_6]
  have h_tot_deg_le_hyp_60 : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, matrix_linear_eq_of_matrix_lem_1202]
      simp [g', e, P, Matrix.mul_apply, matrixSumDef_36, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, matrixSumDef_36, (hg α).1]
  obtain ⟨-, h_cont_hyp_126⟩ := core_arithmetic_exists_lem_1016 g' hdet'
  obtain ⟨E, hE, h_step_hyp_47996⟩ := h_cont_hyp_126 (Sum.elim Z V) (fun j => L j * P) a h_step_hyp_16490 fun j =>
      matrix_linear_prop_of_matrix_lem_16 i (hL j)
  have hsub : MatrixLinearNs1134 fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := h_step_hyp_47996 ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have h_exp_le_hyp_114 : (fun α ω => ∑ β, ((matrixSumDef_36 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α =>
      E (Sum.inl (i α)) := by
    funext α ω
    exact sum_eq_lem_1560 i (fun β => E β ω) α
  have h_step_hyp_398 : (fun ω α => ∑ β, ((matrixSumDef_36 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α =>
      E (Sum.inl (i α)) ω := by
    funext ω α
    exact sum_eq_lem_1560 i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((matrixSumDef_36 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact sum_eq_lem_1560 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h_sum_zmod_eq_hyp : (fun ω l => ∑ β, ((matrixSumDef_36 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact sum_eq_lem_1560 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (matrixSumDef_36 i) (L j) (a j) hE (by rw [h_step_hyp_398]; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (matrixSumDef_36 (Function.Embedding.refl A)) (L j * w) (a j) h_step_hyp_16490
    (by rw [h_sum_zmod_eq_hyp]; exact IsConvexMeasureExistsPred82) (witt_subspace_prop_of_matrix_det_lem_4 (hL j) hw)
  rw [h_exp_le_hyp_114] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← h_tot_deg_le_hyp_60, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

def WittSubspaceNs242 : Prop := CoreArithmeticNs2248 → WittSubspaceNs986 → WittSubspaceNs888 →
    IsPrimePrimeNePred fun {p} _ _ _ {n} ζ ξ _ =>
  IsMatrixZmodExistsPred6 ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a
      (α γ : σ) (i : ℕ)
    (t : MatrixLinearNs370.AlgClosureLoc6 p), α ≠ γ → MatrixLinearNs1134 (fun ω α => E α ω) →
        (∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) (m + i) ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (WittSubspaceNs46 p)).updateRow α
      (Pi.single α (1 : WittSubspaceNs46 p) + ((p : WittSubspaceNs46 p) ^ i * WittVector.teichmuller p t) •
          (Pi.single γ (1 : WittSubspaceNs46 p) : σ → WittSubspaceNs46 p)))
      a = ζ E a

def WittSubspacePointsNs2 : Prop := CoreArithmeticNs2248 → IsWittSubspaceEqPred638 → CoreArithmeticNs3982 → CoreArithmeticNs1820 → WittSubspaceNs986 → WittSubspaceNs888 →
    WittSubspaceNs242 →
  IsPrimePrimeNePred fun {p} _ _ _ {n} ζ ξ _ => IsMatrixZmodExistsPred6 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a (u : σ → WittSubspaceNs46 p),
    MatrixLinearNs1134 (fun ω α => E α ω) → (∀ α, (p : WittSubspaceNs46 p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open Arithmetic2.AllDegreesForm

theorem core_arithmetic_prop_lem_328 (h_step_hyp_7424 : IsWittSubspaceEqPred638) (gram : CoreArithmeticNs1820) (sub : CoreArithmeticNs3982) (h_step_hyp_41156 : WittSubspaceNs986)
    (witt_teichmuller_prop_lem_4 : WittSubspaceNs888) (h_step_hyp_53868 : WittSubspaceNs242) (one : WittSubspacePointsNs2) :
        IsMatrixZmodDvdPred :=
  fun lim => one lim h_step_hyp_7424 sub gram h_step_hyp_41156 witt_teichmuller_prop_lem_4 h_step_hyp_53868

theorem core_arithmetic_prop_lem_1962 (h_step_hyp_7424 : IsWittSubspaceEqPred638) (gram : CoreArithmeticNs1820) (sub : CoreArithmeticNs3982) (normal : ConvexMeasureNs1516)
    (h_step_hyp_41156 : WittSubspaceNs986)
    (witt_teichmuller_prop_lem_4 : WittSubspaceNs888) (h_step_hyp_53868 : WittSubspaceNs242) (one : WittSubspacePointsNs2)
    (unit : WittSubspaceNs530)
    (h_step_hyp_38226 : WittSubspaceRuleNs4) (wittSubspaceDef_454 : MatrixLinearNs1256) : IsWittSubspaceEqPred832 :=
  core_arithmetic_prop_lem_858 h_step_hyp_7424 gram sub normal h_step_hyp_41156 witt_teichmuller_prop_lem_4
    (core_arithmetic_prop_lem_328 h_step_hyp_7424 gram sub h_step_hyp_41156 witt_teichmuller_prop_lem_4 h_step_hyp_53868 one) unit h_step_hyp_38226 wittSubspaceDef_454

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

private theorem core_arithmetic_le_lem_3692 (lim : CoreArithmeticNs2248) {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (MatrixLinearNs370.AlgClosureLoc6 p)}
    {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, MatrixLinearExpansionNs x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 x (by simp)⟩
      ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e

private theorem core_arithmetic_prop_of_prime_lem_38 {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (MatrixLinearNs370.AlgClosureLoc6 p)} {x y : M.F} {c : ℝ}
    (t : ℝ≥0) (h : MatrixLinearExpansionNs x y c) : MatrixLinearExpansionNs (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [FilteredRingGrading.convex_measure_eq_lem_7182 ht, FilteredRingGrading.convex_measure_eq_lem_7182 ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp

private theorem matrix_eq_lem_2976 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    IsFrame (1 : Matrix σ σ (WittSubspaceNs46 p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (WittSubspaceNs46 p)) α l).coeff 0) = fun α =>
      Pi.basisFun (MatrixLinearNs370.AlgClosureLoc6 p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold IsFrame
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

theorem core_arithmetic_eq_lem_16066 : IsWittSubspaceEqPred638 := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b IsConvexMeasureExistsPred82 hw => ?_, fun {A σ} _ _ _ Z w t a IsConvexMeasureExistsPred82 hw => ?_⟩
  · obtain ⟨E, hE, sum_ne_zero_of_abs_lem⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] IsConvexMeasureExistsPred82 hw
      fun _ => matrix_eq_lem_2976
    refine core_arithmetic_le_lem_3692 lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := sum_ne_zero_of_abs_lem ε hε
    have n0 := hN 0
    have n1 := hN 1
    have polynomial_rings_not_lem_24 := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 polynomial_rings_not_lem_24
    rw [artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_lem_1150] at polynomial_rings_not_lem_24
    have := polynomial_rings_not_lem_24.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, sum_ne_zero_of_abs_lem⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] IsConvexMeasureExistsPred82 hw
      fun _ => matrix_eq_lem_2976
    refine core_arithmetic_le_lem_3692 lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := sum_ne_zero_of_abs_lem ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_zero_lem_1064] at n1
    have := n1.symm.trans (core_arithmetic_prop_of_prime_lem_38 t n0)
    exact this.mono (by nlinarith)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end
