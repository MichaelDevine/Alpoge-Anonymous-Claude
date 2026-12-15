import Proofs.LinearRecurrence.PolynomialRingsNs606DiscrPrimeExists
import Proofs.MatrixLinear.MatrixLinearNs1048SumEq1622
import Proofs.MatrixLinear.LTMatrixLinear828
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.ComplexAnalytic.LComplexAnalyticExists
import Proofs.PolynomialRings.PolynomialRingsEqPart7
import Proofs.ArtinGalois.FArtinGalois2266

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.R
open Matrix Complex PureShimura.L PureShimura.LT PureShimura.E.MatrixLinearNs1048
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (S : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ))

abbrev matrix_linear_le_of_matrix_lem_2 (a b : IsPolynomialRingsEqPred490 n ℂ) : IsPolynomialRingsEqPred490 n ℂ := ad L ℂ a *ᵥ b
abbrev matrixLinearDef_2 (a b : IsPolynomialRingsEqPred490 n ℂ) : ℂ := a ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ b
structure WittSubspaceNs628 : Prop where
  sub : ∀ a ∈ S, ∀ b ∈ S, matrix_linear_le_of_matrix_lem_2 L a b ∈ S
  convex_measure_exists_lem_240 : ∀ x, (∀ a ∈ S, matrix_linear_le_of_matrix_lem_2 L a x = 0) → ∀ a ∈ S, matrixLinearDef_2 L x a = 0
  inv : ∃ c : IsPolynomialRingsEqPred490 n ℂ → IsPolynomialRingsEqPred490 n ℂ, (∀ a b, c (matrix_linear_le_of_matrix_lem_2 L a (c b)) = matrix_linear_le_of_matrix_lem_2 L (c a) b) ∧ (∀ a ∈ S, c a ∈ S) ∧ ∀ a, matrixLinearDef_2 L a (c a) = 0 → a = 0
structure MatrixLinearNs1762 (e : CoreArithmeticNs1920 n ℂ) : Prop where
  id : e * e = e
  polynomialRingsDef_692 : ∀ a b, matrixLinearDef_2 L (e *ᵥ a) b = matrixLinearDef_2 L a (e *ᵥ b)
  ne : e ≠ 0
  le : ∀ a, e *ᵥ a ∈ S
  polyIdealPrimeDef : ∀ a ∈ S, ∀ b, e *ᵥ b = b → e *ᵥ matrix_linear_le_of_matrix_lem_2 L a b = matrix_linear_le_of_matrix_lem_2 L a b
  min : ∀ W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ), (∀ a ∈ S, ∀ b ∈ W, e *ᵥ b = b → matrix_linear_le_of_matrix_lem_2 L a b ∈ W) → ∀ x ∈ W, e *ᵥ x = x → x ≠ 0 → ∀ b, e *ᵥ b ∈ W
variable {L S} {e e' ω : CoreArithmeticNs1920 n ℂ} {a b x : IsPolynomialRingsEqPred490 n ℂ}
theorem matrix_linear_iff_lem_272 (a b x : IsPolynomialRingsEqPred490 n ℂ) : matrixLinearDef_2 L (matrix_linear_le_of_matrix_lem_2 L a b) x = matrixLinearDef_2 L a (matrix_linear_le_of_matrix_lem_2 L b x) := by
  rw [matrixLinearDef_2, matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910, neg_dotProduct, matrix_eq_lem_1636, neg_neg]
theorem submodule_iff_lem_108 : eᵀ * matrix_linear_mem_lem_2370 L ℂ = matrix_linear_mem_lem_2370 L ℂ * e' ↔ ∀ a b, matrixLinearDef_2 L (e *ᵥ a) b = matrixLinearDef_2 L a (e' *ᵥ b) := by
  simp only [matrixLinearDef_2, ← vecMul_transpose e, ← dotProduct_mulVec, mulVec_mulVec]
  exact ⟨fun h _ _ => by rw [h], mvpoly_poly_coeff_eq_lem_76⟩
theorem submodule_iff_lem_74 (i : e * e = e) (s : ∀ a b, matrixLinearDef_2 L (e *ᵥ a) b = matrixLinearDef_2 L a (e *ᵥ b)) : Minimal (fun V : Submodule ℂ _ =>
    V ≠ ⊥ ∧ V ≤ S ∧ ∀ a ∈ S, ∀ b ∈ V, matrix_linear_le_of_matrix_lem_2 L a b ∈ V) (LinearMap.range e.mulVecLin) ↔ MatrixLinearNs1762 L S e := by
  have m : ∀ b, b ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ b = b := fun b =>
    ⟨fun ⟨c, h⟩ => by rw [← h, mulVecLin_apply, mulVec_mulVec, i], fun h => ⟨b, h⟩⟩
  refine ⟨fun h => ⟨i, s, fun z => h.1.1 (by simp [z]), fun a => h.1.2.1 ⟨a, rfl⟩, fun a u b v => (m _).1 (h.1.2.2 a u b ((m b).2 v)),
    fun W w x u v d b => (h.2 (y := W ⊓ LinearMap.range e.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨x, ⟨u, x, v⟩, d⟩, inf_le_right.trans h.1.2.1, fun a u b v =>
      ⟨w a u b v.1 ((m b).1 v.2), h.1.2.2 a u b v.2⟩⟩ inf_le_right ⟨b, rfl⟩).1⟩, fun h => ⟨⟨fun z => h.ne (ext_iff_mulVec.2 fun v =>
    (z.le ⟨v, rfl⟩).trans (zero_mulVec v).symm), fun _ ⟨a, u⟩ => u ▸ h.le a, fun a u b v => (m _).2 (h.polyIdealPrimeDef a u b ((m b).1 v))⟩,
    fun W w l _ ⟨b, u⟩ => ?_⟩⟩
  obtain ⟨x, v, d⟩ := (Submodule.ne_bot_iff _).1 w.1
  exact u ▸ h.min W (fun a u b v _ => w.2.2 a u b v) x v ((m x).1 (l v)) d b
namespace WittSubspaceNs628
variable (s : WittSubspaceNs628 L S)
include s
theorem polynomial_rings_dvd_of_mvpoly_poly_lem (h : ∀ b, matrixLinearDef_2 L a b = 0) : a = 0 := s.inv.elim fun _ c => c.2.2 a (h _)
theorem matrix_linear_eq_zero_lem_434 (u : a ∈ S) (h : ∀ b ∈ S, matrixLinearDef_2 L a b = 0) : a = 0 := s.inv.elim fun _ c => c.2.2 a (h _ (c.2.1 a u))
theorem ext (h : ∀ x, matrixLinearDef_2 L a x = matrixLinearDef_2 L b x) : a = b := sub_eq_zero.1 (s.polynomial_rings_dvd_of_mvpoly_poly_lem fun x => (sub_dotProduct _ _ _).trans (sub_eq_zero.2 (h x)))
theorem matrix_linear_eq_zero_of_submodule_lem_42 {I : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (l : I ≤ S) (i : ∀ a ∈ S, ∀ b ∈ I, matrix_linear_le_of_matrix_lem_2 L a b ∈ I) :
    ∀ w ∈ I, (∀ x ∈ I, matrixLinearDef_2 L w x = 0) → w = 0 := by
  obtain ⟨c, c1, c2, matrix_linear_eq_lem_12938⟩ := s.inv
  refine fun w u k => s.matrix_linear_eq_zero_lem_434 (l u) (s.convex_measure_exists_lem_240 w fun a v => matrix_linear_eq_lem_12938 _ ?_)
  have := i a v w u
  rw [matrix_linear_iff_lem_272, matrix_linear_eq_lem_12938 (matrix_linear_le_of_matrix_lem_2 L w (c (matrix_linear_le_of_matrix_lem_2 L a w))) (by rw [c1, matrix_linear_iff_lem_272]; exact k _ (i _ (c2 _ (l this)) _ (i _ (c2 w (l u)) _ this))), matrixLinearDef_2,
    mulVec_zero, dotProduct_zero]
end WittSubspaceNs628
namespace MatrixLinearNs1762
variable (h : MatrixLinearNs1762 L S e)
include h
theorem complexAnalyticDef_42 (a : IsPolynomialRingsEqPred490 n ℂ) : e *ᵥ e *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, h.id]
theorem ex : ∃ x, e *ᵥ x = x ∧ x ≠ 0 := (not_forall.1 fun z => h.ne (ext_iff_mulVec.2 z)).elim fun v z =>
  ⟨e *ᵥ v, h.complexAnalyticDef_42 v, zero_mulVec v ▸ z⟩
theorem matrix_det_eq_lem_316 (T : CoreArithmeticNs1920 n ℂ) (t : ∀ b, e *ᵥ b = b → e *ᵥ T *ᵥ b = T *ᵥ b ∧ ∀ a ∈ S, T *ᵥ matrix_linear_le_of_matrix_lem_2 L a b = matrix_linear_le_of_matrix_lem_2 L a (T *ᵥ b)) :
    ∃ z : ℂ, T * e = z • e := by
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := h.ex
  let H := LinearMap.eqLocus e.mulVecLin LinearMap.id
  haveI : Nontrivial H := ⟨⟨x, x1⟩, 0, fun u => core_arithmetic_le_lem_5742 (congrArg Subtype.val u)⟩
  obtain ⟨z, v, u⟩ := (Module.End.exists_eigenvalue (T.mulVecLin.restrict (p := H) (q := H) fun b u => (t b u).1)).imp
    fun _ => Module.End.HasEigenvalue.exists_hasEigenvector
  refine ⟨z, ext_iff_mulVec.2 fun b => ?_⟩
  rw [← mulVec_mulVec, smul_mulVec]
  have m : ∀ b, b ∈ Module.End.eigenspace T.mulVecLin z ↔ T *ᵥ b = z • b := fun _ => Module.End.mem_eigenspace_iff
  exact (m _).1 (h.min _ (fun a u b v w => (m _).2 (((t b w).2 a u).trans ((congrArg _ ((m b).1 v)).trans (mulVec_smul _ _ _))))
    v.1 ((m _).2 (congrArg Subtype.val u.apply_eq_smul)) v.2 (fun d => u.2 (Subtype.ext d)) b)
variable (s : WittSubspaceNs628 L S)
include s
theorem polynomial_rings_dvd_of_mvpoly_poly_lem (u : e *ᵥ a = a) (k : ∀ b, e *ᵥ b = b → matrixLinearDef_2 L a b = 0) : a = 0 := s.polynomial_rings_dvd_of_mvpoly_poly_lem fun b => by rw [← u, h.polynomialRingsDef_692, k _ (h.complexAnalyticDef_42 b)]
theorem arithmeticAction (N : ∀ b ∈ S, matrix_linear_le_of_matrix_lem_2 L a b ∈ S) (u : e *ᵥ b = b) : matrix_linear_le_of_matrix_lem_2 L a b = matrix_linear_le_of_matrix_lem_2 L (e *ᵥ a) b :=
  sub_eq_zero.1 (s.matrix_linear_eq_zero_lem_434 (sub_mem (N b (u ▸ h.le b)) (s.sub _ (h.le a) _ (u ▸ h.le b))) fun x v => (sub_dotProduct _ _ _).trans
    (sub_eq_zero.2 ((matrix_linear_iff_lem_272 _ _ _).trans (Eq.symm ((matrix_linear_iff_lem_272 _ _ _).trans (by
      rw [h.polynomialRingsDef_692, matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910 b, mulVec_neg, h.polyIdealPrimeDef x v b u]))))))
theorem matrix_linear_prop_lem_2132 (N : ∀ b ∈ S, matrix_linear_le_of_matrix_lem_2 L a b ∈ S) (u : e *ᵥ b = b) : e *ᵥ matrix_linear_le_of_matrix_lem_2 L a b = matrix_linear_le_of_matrix_lem_2 L a b := by
  rw [h.arithmeticAction s N u, h.polyIdealPrimeDef _ (h.le a) b u]
theorem matrix_linear_mem_lem_14 (N : ∀ b ∈ S, matrix_linear_le_of_matrix_lem_2 L a b ∈ S) (x : IsPolynomialRingsEqPred490 n ℂ) : e *ᵥ matrix_linear_le_of_matrix_lem_2 L a x = matrix_linear_le_of_matrix_lem_2 L a (e *ᵥ x) := s.ext fun b => by
  rw [← h.matrix_linear_prop_lem_2132 s N (h.complexAnalyticDef_42 x), h.polynomialRingsDef_692, h.polynomialRingsDef_692, matrixLinearDef_2, matrixLinearDef_2, matrix_eq_lem_1636, matrix_eq_lem_1636]
  exact congrArg Neg.neg ((congrArg (matrixLinearDef_2 L x) (h.matrix_linear_prop_lem_2132 s N (h.complexAnalyticDef_42 b)).symm).trans (h.polynomialRingsDef_692 _ _).symm)
theorem hom (N : ∀ b ∈ S, matrix_linear_le_of_matrix_lem_2 L a b ∈ S) (x : IsPolynomialRingsEqPred490 n ℂ) : e *ᵥ matrix_linear_le_of_matrix_lem_2 L a x = matrix_linear_le_of_matrix_lem_2 L (e *ᵥ a) (e *ᵥ x) := by
  rw [h.matrix_linear_mem_lem_14 s N, h.arithmeticAction s N (h.complexAnalyticDef_42 x)]
theorem matrix_linear_exists_lem_604 (u : e *ᵥ x = x) (k : ∀ b, e *ᵥ b = b → matrix_linear_le_of_matrix_lem_2 L b x = 0) : x = 0 :=
  s.matrix_linear_eq_zero_lem_434 (u ▸ h.le x) (s.convex_measure_exists_lem_240 x fun a v => (h.arithmeticAction s (s.sub a v) u).trans (k _ (h.complexAnalyticDef_42 a)))
theorem cen (c : ω ∈ coeff_eq_lem_6 L ℂ) (o : ∀ a ∈ S, ω *ᵥ a ∈ S) : ∃ z : ℂ, ω * e = z • e ∧ e * ω = z • e := by
  have k : ∀ a b, ω *ᵥ matrix_linear_le_of_matrix_lem_2 L a b = matrix_linear_le_of_matrix_lem_2 L a (ω *ᵥ b) := fun a b => by rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, mulVec_mulVec, mulVec_mulVec, mvpoly_poly_eq_lem_914.1 c]
  have l : ∀ b, e *ᵥ b = b → e *ᵥ ω *ᵥ b = ω *ᵥ b := fun b u => sub_eq_zero.1 (s.matrix_linear_eq_zero_lem_434 (sub_mem (h.le _) (o b (u ▸ h.le b)))
    (s.convex_measure_exists_lem_240 _ fun a v => by
      rw [matrix_linear_le_of_matrix_lem_2, mulVec_sub, sub_eq_zero]
      refine (h.matrix_linear_mem_lem_14 s (s.sub a v) _).symm.trans ?_
      rw [matrix_linear_le_of_matrix_lem_2, mulVec_mulVec b, ← mvpoly_poly_eq_lem_914.1 c, ← submodule_matrix_mem_lem_6 c, h.polyIdealPrimeDef _ (o a v) b u]))
  obtain ⟨z, u⟩ := h.matrix_det_eq_lem_316 ω fun b u => ⟨l b u, fun a _ => k a b⟩
  refine ⟨z, u, ext_iff_mulVec.2 fun a => s.ext fun b => ?_⟩
  rw [← mulVec_mulVec, h.polynomialRingsDef_692, matrixLinearDef_2, matrix_linear_mem_lem_1862 c, mulVec_mulVec b, u, smul_mulVec, smul_mulVec, mulVec_smul, dotProduct_smul, matrixLinearDef_2,
    smul_dotProduct]
  exact congrArg _ (h.polynomialRingsDef_692 _ _).symm
theorem matrix_linear_eq_zero_lem_1342 (h' : MatrixLinearNs1762 L S e') (d : e ≠ e') : e * e' = 0 := by
  have k : ∀ {e e'}, MatrixLinearNs1762 L S e → MatrixLinearNs1762 L S e' → ∀ x, e *ᵥ x = x → e' *ᵥ x = x → x ≠ 0 → ∀ b, e' *ᵥ e *ᵥ b = e *ᵥ b :=
    fun h h' x u v z => h.min (LinearMap.eqLocus (mulVecLin _) LinearMap.id) (fun a w b t _ => h'.polyIdealPrimeDef a w b t) x v u z
  refine ext_iff_mulVec.2 fun a => (mulVec_mulVec _ _ _).symm.trans ((h.matrix_linear_exists_lem_604 s (h.complexAnalyticDef_42 _) fun b u => by_contra fun z => d
    (ext_iff_mulVec.2 fun v => s.ext fun w => ?_)).trans (zero_mulVec a).symm)
  have u1 := h.polyIdealPrimeDef _ (h'.le a) b u
  rw [matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910, neg_eq_zero, ← matrix_linear_le_of_matrix_lem_2, ← h.arithmeticAction s (s.sub _ (h'.le a)) u] at z
  have core_arithmetic_eq_lem_20322 : e' *ᵥ matrix_linear_le_of_matrix_lem_2 L (e' *ᵥ a) b = matrix_linear_le_of_matrix_lem_2 L (e' *ᵥ a) b := by
    rw [matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910, mulVec_neg, h'.polyIdealPrimeDef b (u ▸ h.le b) _ (h'.complexAnalyticDef_42 a)]
  rw [← k h h' _ u1 core_arithmetic_eq_lem_20322 z, h'.polynomialRingsDef_692, h.polynomialRingsDef_692, k h' h _ core_arithmetic_eq_lem_20322 u1 z, h'.polynomialRingsDef_692]
end MatrixLinearNs1762
theorem proj {M : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (h : ∀ w ∈ M, (∀ x ∈ M, matrixLinearDef_2 L w x = 0) → w = 0) :
    ∃ e : CoreArithmeticNs1920 n ℂ, e * e = e ∧ (∀ a b, matrixLinearDef_2 L (e *ᵥ a) b = matrixLinearDef_2 L a (e *ᵥ b)) ∧ LinearMap.range e.mulVecLin = M := by
  choose f f1 f2 using complex_analytic_exists_of_submodule_lem M h
  simp only [sub_dotProduct, sub_eq_zero] at f2
  have u : ∀ z, ∀ v ∈ M, (∀ x ∈ M, matrixLinearDef_2 L z x = matrixLinearDef_2 L v x) → f z = v := fun z v m k => sub_eq_zero.1 (h _ (sub_mem (f1 z) m)
    fun x w => (sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((f2 z x w).symm.trans (k x w))))
  have l : IsLinearMap ℂ f := ⟨fun a b => u _ _ (add_mem (f1 a) (f1 b)) fun x w => by simp only [add_dotProduct, ← f2 _ x w],
    fun c a => u _ _ (M.smul_mem c (f1 a)) fun x w => by simp only [smul_dotProduct, ← f2 _ x w]⟩
  have e : ∀ z, LinearMap.toMatrix' (l.mk' f) *ᵥ z = f z := LinearMap.toMatrix'_mulVec _
  refine ⟨LinearMap.toMatrix' (l.mk' f), ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, e, e, u _ _ (f1 z) fun _ _ => rfl],
    fun a b => ?_, le_antisymm (fun _ ⟨z, w⟩ => ((e z).symm.trans w) ▸ f1 z) fun z w => ⟨z, (e z).trans (u _ _ w fun _ _ => rfl)⟩⟩
  rw [e, e, matrixLinearDef_2, matrixLinearDef_2, f2 a _ (f1 b), matrix_linear_eq_lem_2948, f2 b _ (f1 a), matrix_linear_eq_lem_2948]
theorem WittSubspaceNs628.matrix_linear_exists_lem_22 (s : WittSubspaceNs628 L S) : ∃ T : Finset (CoreArithmeticNs1920 n ℂ), T.card ≤ n ∧ (∀ e, e ∈ T ↔ MatrixLinearNs1762 L S e) ∧ ∀ a ∈ S, ∑ e ∈ T, e *ᵥ a = a := by
  choose x x1 core_arithmetic_le_lem_5742 using fun e : {e | MatrixLinearNs1762 L S e} => e.2.ex
  have li : LinearIndependent ℂ x := linearIndependent_iff'.2 fun t g z i u => by
    have := congrArg i.1.mulVecLin z
    rw [map_sum, Finset.sum_eq_single_of_mem i u fun j _ d => by rw [map_smul, mulVecLin_apply, ← x1, mulVec_mulVec,
      i.2.matrix_linear_eq_zero_lem_1342 s j.2 (Subtype.coe_ne_coe.2 d.symm), zero_mulVec, smul_zero], map_smul, mulVecLin_apply, x1, map_zero] at this
    exact (smul_eq_zero.1 this).resolve_right (core_arithmetic_le_lem_5742 i)
  haveI := li.finite
  haveI := Fintype.ofFinite {e | MatrixLinearNs1762 L S e}
  have mt : ∀ e, e ∈ {e | MatrixLinearNs1762 L S e}.toFinset ↔ MatrixLinearNs1762 L S e := fun _ => Set.mem_toFinset
  refine ⟨{e | MatrixLinearNs1762 L S e}.toFinset, (Set.toFinset_card _).trans_le (li.fintype_card_le_finrank.trans_eq (by simp)),
    mt, fun a u => sub_eq_zero.1 (by_contra fun z => ?_)⟩
  obtain ⟨M, l, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V : Submodule ℂ _ => V ≠ ⊥ ∧ V ≤ S ∧ ∀ a ∈ S, ∀ b ∈ V, matrix_linear_le_of_matrix_lem_2 L a b ∈ V)
    (S ⊓ ⨅ e : {e | MatrixLinearNs1762 L S e}, LinearMap.ker e.1.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨_, ⟨sub_mem (sum_mem fun e v =>
      ((mt e).1 v).le a) u, (Submodule.mem_iInf _).2 fun e => by
        rw [LinearMap.mem_ker, map_sub, map_sum, Finset.sum_eq_single_of_mem e.1 (Set.mem_toFinset.2 e.2) fun j v d => by
          rw [mulVecLin_apply, mulVec_mulVec, e.2.matrix_linear_eq_zero_lem_1342 s ((mt j).1 v) d.symm, zero_mulVec]]
        exact sub_eq_zero.2 (e.2.complexAnalyticDef_42 a)⟩, z⟩, inf_le_left, fun a u b v => ⟨s.sub a u b v.1, (Submodule.mem_iInf _).2 fun e =>
      (e.2.matrix_linear_mem_lem_14 s (s.sub a u) b).trans ((congrArg _ ((Submodule.mem_iInf _).1 v.2 e)).trans (mulVec_zero _))⟩⟩
  obtain ⟨e, e1, e2, rfl⟩ := proj (s.matrix_linear_eq_zero_of_submodule_lem_42 m.1.2.1 m.1.2.2)
  have f := (submodule_iff_lem_74 e1 e2).1 m
  exact core_arithmetic_le_lem_5742 ⟨e, f⟩ ((x1 _).symm.trans ((Submodule.mem_iInf _).1 (l ⟨_, x1 ⟨e, f⟩⟩).2 ⟨e, f⟩))

section
variable (σ : ℂ ≃+* ℂ)
theorem matrix_linear_eq_lem_10968 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : IsPolynomialRingsEqPred490 n ℂ) : σ ∘ (A *ᵥ x) = A.map σ *ᵥ σ ∘ x :=
  funext fun i => (σ : ℂ →+* ℂ).map_mulVec A x i
theorem matrix_eq_lem_1334 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : (polynomial_rings_eq_of_matrix_lem_166 A).map σ = polynomial_rings_eq_of_matrix_lem_166 A := Matrix.ext fun _ _ => map_ratCast σ _
theorem matrix_linear_eq_lem_8118 {P : IsPolynomialRingsEqPred490 n ℂ → Prop} (h : ∀ x, P (σ ∘ x)) (x : IsPolynomialRingsEqPred490 n ℂ) : P x := core_arithmetic_eq_lem_12940 σ x ▸ h _
theorem matrix_linear_mem_lem_2692 (a b : IsPolynomialRingsEqPred490 n ℂ) : matrixLinearDef_2 L (σ ∘ a) (σ ∘ b) = σ (matrixLinearDef_2 L a b) := by simp [matrix_linear_mem_lem_2370, mulVec, dotProduct]
theorem matrix_linear_mem_lem_1146 {W : MatrixLinearNs1520 n} (h : x ∈ core_arithmetic_le_lem W) : σ ∘ x ∈ core_arithmetic_le_lem W :=
  convex_measure_iff_lem_52.2 fun φ => convex_measure_iff_lem_52.1 h (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
theorem MatrixLinearNs1762.map (h : MatrixLinearNs1762 L S e) (c : ∀ τ : ℂ ≃+* ℂ, ∀ a ∈ S, τ ∘ a ∈ S) : MatrixLinearNs1762 L S (e.map σ) :=
  have i : ∀ {a b : IsPolynomialRingsEqPred490 n ℂ}, σ ∘ a = σ ∘ b → a = b := fun u => σ.injective.comp_left u
  have c' : ∀ a, σ ∘ a ∈ S → a ∈ S := fun a u => core_arithmetic_eq_lem_12940 σ.symm a ▸ c σ.symm _ u
  ⟨(Matrix.map_mul (f := σ)).symm.trans (congrArg (·.map σ) h.id), matrix_linear_eq_lem_8118 σ fun a => matrix_linear_eq_lem_8118 σ fun b => by
    rw [← matrix_linear_eq_lem_10968, ← matrix_linear_eq_lem_10968, matrix_linear_mem_lem_2692, matrix_linear_mem_lem_2692, h.polynomialRingsDef_692], fun z => h.ne (Matrix.ext fun i j => σ.map_eq_zero_iff.1 (congrFun₂ z i j)),
    matrix_linear_eq_lem_8118 σ fun a => matrix_linear_eq_lem_10968 σ e a ▸ c σ _ (h.le a), matrix_linear_eq_lem_8118 σ fun a u => matrix_linear_eq_lem_8118 σ fun b v => by
      rw [matrix_linear_le_of_matrix_lem_2, ← matrix_eq_lem_910, ← matrix_linear_eq_lem_10968, h.polyIdealPrimeDef a (c' a u) b (i ((matrix_linear_eq_lem_10968 σ e b).trans v))],
    fun W w => matrix_linear_eq_lem_8118 σ fun x u v d => matrix_linear_eq_lem_8118 σ fun b => matrix_linear_eq_lem_10968 σ e b ▸ h.min (W.comap (⟨⟨(σ ∘ ·), fun _ _ => funext fun _ =>
      map_add σ _ _⟩, matrix_linear_eq_lem_13994 σ⟩ : IsPolynomialRingsEqPred490 n ℂ →ₛₗ[(σ : ℂ →+* ℂ)] IsPolynomialRingsEqPred490 n ℂ)) (fun a u b v t => show σ ∘ _ ∈ W from Set.mem_of_eq_of_mem (matrix_eq_lem_910 σ a b)
        (w _ (c σ a u) _ v ((matrix_linear_eq_lem_10968 σ e b).symm.trans (congrArg _ t)))) x u (i ((matrix_linear_eq_lem_10968 σ e x).trans v))
          (fun z => d (by rw [z]; exact funext fun _ => map_zero σ)) b⟩
end

theorem submodule_le_lem_38 {W : MatrixLinearNs1520 n} : core_arithmetic_le_lem W ≤ S ↔ ∀ a ∈ W, matrixLinearDef_828 n a ∈ S :=
  Submodule.span_le.trans (Set.image_subset_iff.trans (forall₂_congr fun a _ => by rw [matrix_linear_eq_lem_13572]; rfl))
theorem submodule_le_lem_132 {W : MatrixLinearNs1520 n} {a : IsPolynomialRingsEqPred490 n ℚ} (h : a ∈ W) : matrixLinearDef_828 n a ∈ core_arithmetic_le_lem W := submodule_le_lem_38.1 le_rfl a h
theorem submodule_matrix_mem_lem_24 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (a : IsPolynomialRingsEqPred490 n ℚ) : polynomial_rings_eq_of_matrix_lem_166 A *ᵥ matrixLinearDef_828 n a = matrixLinearDef_828 m (A *ᵥ a) :=
  funext fun i => ((Rat.castHom ℂ).map_mulVec A a i).symm
theorem artin_galois_iff_lem_156 {m : ℕ} {W : MatrixLinearNs1520 n} {A : Matrix (Fin m) (Fin n) ℂ} {V : Submodule ℂ (IsPolynomialRingsEqPred490 m ℂ)} (h : ∀ a ∈ W, A *ᵥ matrixLinearDef_828 n a ∈ V) :
    ∀ a ∈ core_arithmetic_le_lem W, A *ᵥ a ∈ V := (submodule_le_lem_38 (S := V.comap A.mulVecLin)).2 h
theorem linear_recurrence_eq_zero_lem_28 {W : MatrixLinearNs1520 n} (h : ∀ a ∈ W, matrix_linear_le_of_matrix_lem_2 L (matrixLinearDef_828 n a) b ∈ S) : ∀ a ∈ core_arithmetic_le_lem W, matrix_linear_le_of_matrix_lem_2 L a b ∈ S := fun a u => by
  rw [matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910]
  exact neg_mem (artin_galois_iff_lem_156 (fun a v => by rw [matrix_eq_lem_1910]; exact neg_mem (h a v)) a u)
theorem matrix_linear_mem_lem_540 {V W W' : MatrixLinearNs1520 n} (h : ∀ a ∈ V, ∀ b ∈ W, ad L ℚ a *ᵥ b ∈ W') : ∀ a ∈ core_arithmetic_le_lem V, ∀ b ∈ core_arithmetic_le_lem W, matrix_linear_le_of_matrix_lem_2 L a b ∈ core_arithmetic_le_lem W' :=
  fun a u b v => linear_recurrence_eq_zero_lem_28 (fun a u => artin_galois_iff_lem_156 (fun b v => matrix_linear_eq_lem_12662 a b ▸ submodule_le_lem_132 (h a u b v)) b v) a u
theorem matrix_linear_iff_lem_426 {W : MatrixLinearNs1520 n} {y : IsPolynomialRingsEqPred490 n ℝ} (h : y ∈ matrixLinearDef_666 W) : mvpoly_poly_eq_lem_10 y ∈ core_arithmetic_le_lem W :=
  convex_measure_iff_lem_52.2 fun φ => matrix_linear_iff_lem_1258.1 h (φ.comp (ofRealCLM.toLinearMap.restrictScalars ℚ))
variable {D D' : PolynomialRingsNs280} {U W : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ}
open scoped ComplexOrder in
theorem artin_galois_eq_of_separable_lem (h : D.ArtinGaloisNs1668 W y) (d : W ≤ D.deriv_sum_eq_of_coeff_lem W) : WittSubspaceNs628 D.L (core_arithmetic_le_lem W) := by
  have p := WittSubspaceNs26.matrix_mem_lem_114 h.1
  have t : matrixDef_210 D.L (mvpoly_poly_eq_lem_10 y) = (matrixDef_210 D.L y).map ofReal := by
    rw [matrixDef_210, matrixDef_210, matrix_eq_lem_400]
    ext i j
    simp [sq, mul_apply, one_apply, apply_ite ofReal]
  have u : ∀ a, starRingAut ∘ (matrixDef_210 D.L (mvpoly_poly_eq_lem_10 y) *ᵥ a) = matrixDef_210 D.L (mvpoly_poly_eq_lem_10 y) *ᵥ starRingAut ∘ a := fun a => by
    rw [matrix_linear_eq_lem_10968, t]
    exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => conj_ofReal _)
  refine ⟨matrix_linear_mem_lem_540 h.2.1, fun x k => (submodule_le_lem_38 (S := LinearMap.ker (toBilin' (matrix_linear_mem_lem_2370 D.L ℂ) x))).2 ?_ |>.trans' le_rfl |> fun l a m =>
    (toBilin'_apply' _ _ _).symm.trans (l m), fun a => matrixDef_210 D.L (mvpoly_poly_eq_lem_10 y) *ᵥ starRingAut ∘ a, fun a b => ?_,
    fun a m => artin_galois_iff_lem_156 (fun b v => ?_) _ (matrix_linear_mem_lem_1146 _ m), fun a k => by_contra fun z => ?_⟩
  · refine fun a m => (Submodule.span_le (p := ((LinearMap.ker (toBilin' (matrix_linear_mem_lem_2370 D.L ℂ) x)).restrictScalars ℚ).comap (matrixLinearDef_828 D.n))).2 ?_ (d m)
    rintro _ ⟨a, u, b, -, rfl⟩
    refine (toBilin'_apply' _ _ _).trans ?_
    rw [matrix_linear_eq_lem_12662, ← neg_eq_zero, ← matrix_eq_lem_1636, show _ *ᵥ x = 0 from k _ (submodule_le_lem_132 u), zero_dotProduct]
  · beta_reduce
    rw [matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_910, u, (matrix_linear_eq_lem_8440 (matrix_linear_eq_lem_2648 p)).matrix_linear_le_of_matrix_lem_2, mulVec_mulVec _ (matrixDef_210 D.L (mvpoly_poly_eq_lem_10 y)), matrix_linear_eq_lem_4560 (matrix_linear_eq_lem_2648 p), one_mulVec]
    exact congrArg _ (star_star b)
  · rw [t, matrix_linear_eq_lem_13572, ← matrix_linear_eq_of_matrix_lem_1158]
    exact matrix_linear_iff_lem_426 (WittSubspaceNs26.submodule_mem_lem_222 h (submodule_iff_lem_144 v))
  · refine ((artin_galois_lt_lem_414 p.2).dotProduct_mulVec_pos (star_ne_zero.2 z)).ne' ?_
    rw [star_star, ← neg_zero, ← k, matrixLinearDef_2, mulVec_mulVec, t, matrix_linear_mem_lem_940, ← dotProduct_neg, ← neg_mulVec]
    exact congrArg (a ⬝ᵥ · *ᵥ _) (Matrix.ext fun i j => by simp [matrixDef_210, mul_apply])
theorem submodule_iff_lem_190 {e : CoreArithmeticNs1920 D.n ℂ} : CoreArithmeticNs638 D U e ↔ MatrixLinearNs1762 D.L (core_arithmetic_le_lem (coreArithmeticDef_62 D U)) e := by
  have : (fun V : Submodule ℂ _ => V ≠ ⊥ ∧ V ≤ core_arithmetic_le_lem (coreArithmeticDef_62 D U) ∧ ∀ a ∈ coreArithmeticDef_62 D U, ∀ b ∈ V, polynomial_rings_eq_of_matrix_lem_166 (ad D.L ℚ a) *ᵥ b ∈ V) =
      fun V => V ≠ ⊥ ∧ V ≤ core_arithmetic_le_lem (coreArithmeticDef_62 D U) ∧ ∀ a ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U), ∀ b ∈ V, matrix_linear_le_of_matrix_lem_2 D.L a b ∈ V := funext fun V => propext
    (and_congr_right' (and_congr_right' ⟨fun h a u b v => linear_recurrence_eq_zero_lem_28 (fun a u => by rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_13454]; exact h a u b v) a u,
      fun h a u b v => by have := h _ (submodule_le_lem_132 u) b v; rwa [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_13454] at this⟩))
  rw [CoreArithmeticNs638, this, submodule_iff_lem_108]
  exact ⟨fun h => (submodule_iff_lem_74 h.1 h.2.1).1 h.2.2, fun h => ⟨h.id, h.polynomialRingsDef_692, (submodule_iff_lem_74 h.id h.polynomialRingsDef_692).2 h⟩⟩
theorem matrix_linear_le_of_card_lem_2 {V : MatrixLinearNs1520 D.n} : coreArithmeticDef_62 D U ≤ V ↔ ∀ ω ∈ coeff_eq_lem_6 D.L ℚ, ∀ a ∈ U, ω *ᵥ a ∈ V :=
  Submodule.span_le.trans ⟨fun h ω u a v => h ⟨ω, mvpoly_poly_eq_lem_914.1 u, a, v, rfl⟩, fun h _ ⟨ω, u, a, v, e⟩ => e ▸ h ω (mvpoly_poly_eq_lem_914.2 u) a v⟩
theorem matrix_linear_le_lem_1296 : U ≤ coreArithmeticDef_62 D U := fun a u => one_mulVec a ▸ matrix_linear_le_of_card_lem_2.1 le_rfl 1 (one_mem _) a u
theorem matrix_linear_mem_lem_2596 {ω : CoreArithmeticNs1920 D.n ℚ} (h : ω ∈ coeff_eq_lem_6 D.L ℚ) : ∀ a ∈ coreArithmeticDef_62 D U, ω *ᵥ a ∈ coreArithmeticDef_62 D U :=
  (matrix_linear_le_of_card_lem_2 (V := (coreArithmeticDef_62 D U).comap ω.mulVecLin)).2 fun ω' u a v => show ω *ᵥ _ ∈ coreArithmeticDef_62 D U from Set.mem_of_eq_of_mem (mulVec_mulVec _ _ _)
    (matrix_linear_le_of_card_lem_2.1 le_rfl _ (mul_mem h u) a v)
theorem matrix_linear_mem_lem_2688 {a : IsPolynomialRingsEqPred490 D.n ℚ} (h : ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ coreArithmeticDef_62 D W) : ∀ b ∈ coreArithmeticDef_62 D U, ad D.L ℚ a *ᵥ b ∈ coreArithmeticDef_62 D W :=
  (matrix_linear_le_of_card_lem_2 (V := (coreArithmeticDef_62 D W).comap (ad D.L ℚ a).mulVecLin)).2 fun ω u b v => show ad D.L ℚ a *ᵥ ω *ᵥ b ∈ coreArithmeticDef_62 D W from Set.mem_of_eq_of_mem (by
    rw [mulVec_mulVec, ← mvpoly_poly_eq_lem_914.1 u, mulVec_mulVec]) (matrix_linear_mem_lem_2596 u _ (h b v))
theorem matrix_linear_iff_lem_1104 : D.ArtinGaloisNs1668 U y ↔ y ∈ D.X ∧ D.Sub U ∧ ∀ φ : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ U, ad D.L ℚ (φ ∘ y) *ᵥ x ∈ U := by
  simp only [PolynomialRingsNs280.ArtinGaloisNs1668, matrix_linear_iff_lem_1258, submodule_mem_lem_92]
  exact and_congr_right' (and_congr_right' ⟨fun h φ x u => h x u φ, fun h x u φ => h φ x u⟩)
theorem matrix_linear_eq_lem_5026 (h : D.ArtinGaloisNs1668 U y) : D.ArtinGaloisNs1668 (coreArithmeticDef_62 D U) y := matrix_linear_iff_lem_1104.2 ⟨h.1, fun a u => matrix_linear_mem_lem_2688 fun b v => by
  rw [matrix_eq_lem_1910]
  exact neg_mem (matrix_linear_mem_lem_2688 (fun a u => matrix_linear_le_lem_1296 (h.2.1 b v a u)) a u), fun φ => matrix_linear_mem_lem_2688 fun b v => matrix_linear_le_lem_1296 ((matrix_linear_iff_lem_1104.1 h).2.2 φ b v)⟩
theorem submodule_eq_lem_126 (h : D.CoreArithmeticNs236 U y) : D.CoreArithmeticNs236 (coreArithmeticDef_62 D U) y := by
  refine ⟨matrix_linear_eq_lem_5026 h.1, fun V s l => matrix_linear_le_of_card_lem_2.2 fun ω u a v => (Submodule.mem_iInf _).1 (h.2 (⨅ ω : coeff_eq_lem_6 D.L ℚ, V.comap ω.1.mulVecLin) (fun a u b v =>
      (Submodule.mem_iInf _).2 fun ω => ?_) (fun w m => matrix_linear_iff_lem_1258.2 fun φ => (Submodule.mem_iInf _).2 fun ω =>
        matrix_linear_iff_lem_1258.1 (submodule_matrix_iff_lem_6.2 (l ⟨?_, ?_⟩)) φ) v) ⟨ω, u⟩⟩
  · rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, ← submodule_matrix_mem_lem_6 ω.2, ← one_mulVec b]
    exact s _ ((Submodule.mem_iInf _).1 u ω) _ ((Submodule.mem_iInf _).1 v 1)
  · exact submodule_matrix_iff_lem_6.1 (matrix_linear_iff_lem_238.2 (matrix_linear_le_of_card_lem_2.1 le_rfl _ ω.2) m.1)
  · obtain ⟨z, rfl⟩ := m.2
    exact ⟨submoduleMatrixMatrixDef_2 ω.1 *ᵥ z, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ z) (mvpoly_poly_eq_lem_914.1 (matrix_linear_mem_lem_1180 ω.2) y).symm).trans (mulVec_mulVec _ _ _).symm)⟩
theorem matrix_linear_mem_lem_1614 (val_fld_3346 : F.PolynomialRingsNs1912) (h : D.CoreArithmeticNs236 U y) : WittSubspaceNs628 D.L (core_arithmetic_le_lem (coreArithmeticDef_62 D U)) :=
  artin_galois_eq_of_separable_lem (submodule_eq_lem_126 h).1 ((val_fld_3346 D _ y).2 (submodule_eq_lem_126 h)).2.1.ge
theorem matrix_linear_exists_lem_486 {ω : CoreArithmeticNs1920 D.n ℚ} (h : ω ∈ coeff_eq_lem_6 D.L ℚ) : ∀ a ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U), polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ a ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U) :=
  artin_galois_iff_lem_156 fun a u => submodule_matrix_mem_lem_24 ω a ▸ submodule_le_lem_132 (matrix_linear_mem_lem_2596 h a u)
theorem MatrixLinearNs1762.combinatorics_graph_eq_lem_462 {e : CoreArithmeticNs1920 D.n ℂ} (h : MatrixLinearNs1762 D.L (core_arithmetic_le_lem (coreArithmeticDef_62 D U)) e) (s : WittSubspaceNs628 D.L (core_arithmetic_le_lem (coreArithmeticDef_62 D U))) (b : IsPolynomialRingsEqPred490 D.n ℂ) :
    ∃ a ∈ core_arithmetic_le_lem U, e *ᵥ a = e *ᵥ b := by
  refine h.complexAnalyticDef_42 b ▸ artin_galois_iff_lem_156 (V := (core_arithmetic_le_lem U).map e.mulVecLin) ((matrix_linear_le_of_card_lem_2 (V := ((((core_arithmetic_le_lem U).map e.mulVecLin).comap e.mulVecLin).restrictScalars
    ℚ).comap (matrixLinearDef_828 D.n))).2 fun ω u a v => ?_) _ (h.le b)
  obtain ⟨z, -, w⟩ := h.cen s (ω := polynomial_rings_eq_of_matrix_lem_166 ω) (matrix_linear_mem_lem_1180 u) (matrix_linear_exists_lem_486 u)
  exact ⟨z • matrixLinearDef_828 D.n a, Submodule.smul_mem _ _ (submodule_le_lem_132 v), show e *ᵥ _ = e *ᵥ _ by
    rw [← submodule_matrix_mem_lem_24, mulVec_mulVec, w, smul_mulVec, mulVec_smul]⟩
theorem matrix_linear_exists_of_matrix_lem_32 (val_fld_3346 : F.PolynomialRingsNs1912) {U' : MatrixLinearNs1520 D'.n} {y' β e e'} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ} (h : D.CoreArithmeticNs236 U y) (h' : D'.CoreArithmeticNs236 U' y')
    (t : CoreArithmeticNs6 ψ U U' β e e') (q : ℕ) : ∃ N, IsMatrixExistsPred156 ψ q N := by
  obtain ⟨T, -, a1, -⟩ := (matrix_linear_mem_lem_1614 val_fld_3346 h).matrix_linear_exists_lem_22
  obtain ⟨T', -, a2, -⟩ := (matrix_linear_mem_lem_1614 val_fld_3346 h').matrix_linear_exists_lem_22
  have fin : (⋃ e ∈ T, ⋃ e' ∈ T', {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ | ψ * e = ψ ∧
      ∀ a ∈ core_arithmetic_le_lem U, ψ *ᵥ a = e' *ᵥ polynomial_rings_eq_of_matrix_lem_166 β *ᵥ a}).Finite :=
    T.finite_toSet.biUnion fun e u => T'.finite_toSet.biUnion fun e' _ => Set.Subsingleton.finite fun ψ v ψ' w =>
      ext_iff_mulVec.2 fun b => by
        obtain ⟨a, m, k⟩ := ((a1 e).1 u).combinatorics_graph_eq_lem_462 (matrix_linear_mem_lem_1614 val_fld_3346 h) b
        rw [← v.1, ← w.1, ← mulVec_mulVec, ← mulVec_mulVec, ← k, mulVec_mulVec, mulVec_mulVec, v.1, w.1, v.2 a m, w.2 a m]
  have al : ∀ p : Fin D'.n × Fin D.n, ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • ψ p.1 p.2) := fun p => by
    refine ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (isIntegral_trans (A := (⊥ : IntermediateField ℚ ℂ)) _ (IsAlgebraic.isIntegral
      ((MatrixLinearNs2372.F.artin_galois_eq_lem_8254 MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 (⊥ : IntermediateField ℚ ℂ).toSubfield (IntermediateField.botEquiv ℚ ℂ).injective.countable).2.1 _
        ((fin.image fun ψ => ψ p.1 p.2).countable.mono ?_)))).isAlgebraic).exists_integral_multiple
    rintro _ ⟨σ, -, rfl⟩
    refine ⟨ψ.map σ, Set.mem_biUnion ((a1 _).2 ((submodule_iff_lem_190.1 t.fac.1).map σ fun τ _ => matrix_linear_mem_lem_1146 τ)) (Set.mem_biUnion ((a2 _).2
      ((submodule_iff_lem_190.1 t.fac.2).map σ fun τ _ => matrix_linear_mem_lem_1146 τ)) ⟨(Matrix.map_mul (f := σ)).symm.trans (congrArg (·.map σ) t.psi.1),
        matrix_linear_eq_lem_8118 σ fun a m => ?_⟩), rfl⟩
    rw [← matrix_eq_lem_1334 σ, ← matrix_linear_eq_lem_10968, ← matrix_linear_eq_lem_10968, ← matrix_linear_eq_lem_10968, t.psi.2 a (core_arithmetic_eq_lem_12940 σ.symm a ▸ matrix_linear_mem_lem_1146 σ.symm m)]
  choose d d0 d1 using al
  refine ⟨(∏ p, d p).natAbs, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => d0 p), 0, fun i j => ?_⟩
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ (i, j)))
  have := (d1 (i, j)).smul c
  rw [smul_smul, mul_comm, ← hc] at this
  simpa using this

end PureShimura.PolynomialRingsNs606.R
