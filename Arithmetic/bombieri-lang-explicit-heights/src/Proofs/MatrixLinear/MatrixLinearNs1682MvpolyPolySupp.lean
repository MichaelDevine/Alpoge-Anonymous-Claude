module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSub
public import Proofs.CoreArithmetic.MatrixLinearNs1682CoreArithmeticNs3684
public import Proofs.MatrixLinear.MatrixLinearNs1682SubmoduleMatrixMatrix
public import Proofs.MatrixLinear.MatrixLinearNs1682PolynomialRingsNs34

@[expose] public section

open Matrix
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1682

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : CoreArithmeticNs3684 R T) {ι κ : Type} [Fintype ι] [Fintype κ]

def CoreArithmeticNs1386.mvpolyPolySuppDef (w : CoreArithmeticNs1386 R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem CoreArithmeticNs1386.artin_galois_le_lem_924 {w w' : CoreArithmeticNs1386 R T ι} (h : w.val (IsSubmoduleIffPred40 R) ≤ w'.val (IsSubmoduleIffPred40 R)) : w.mvpolyPolySuppDef r ≤ w'.mvpolyPolySuppDef r := by
  obtain ⟨y, hy⟩ := mvpoly_poly_eq_zero_lem_108 w.a w.k
  obtain ⟨z, hz, hk, hp⟩ := matrix_linear_iff_of_matrix_lem_32.1 (h (matrix_linear_iff_of_matrix_lem_32.2 ⟨y, hy.mem, hy.ker, rfl⟩))
  obtain ⟨θ, hθ, lift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := lift w'.k 0 (hk.trans (matrix_eq_zero_lem_84 y).symm)
  obtain ⟨l', hl'⟩ := lift w'.p w.p hp
  exact r.core_arithmetic_le_of_matrix_lem_32 hθ (hl.trans (zero_add _)) hl'

variable (R T) in
@[reducible] def matrix_linear_ne_zero_lem_22 : CoreArithmeticNs170.{0} R :=
  CoreArithmeticNs170.convexMeasureDef_16 (GeneralPosition R T) (fun ι => Set.range (CoreArithmeticNs1386.val (IsSubmoduleIffPred40 R) : CoreArithmeticNs1386 R T ι → _)) (matrix_linear_eq_lem_814 matrix_linear_eq_lem_2520)

def mvpolyPolySuppDef (A : (matrix_linear_ne_zero_lem_22 R T).Sub ι) : ℝ := A.2.choose.mvpolyPolySuppDef r

theorem coeff_sum_mem_of_mvpoly_poly_lem_54 (A : (matrix_linear_ne_zero_lem_22 R T).Sub ι) (w : CoreArithmeticNs1386 R T ι) (h : w.val (IsSubmoduleIffPred40 R) = A.1) : mvpolyPolySuppDef r A = w.mvpolyPolySuppDef r :=
  le_antisymm (CoreArithmeticNs1386.artin_galois_le_lem_924 r (A.2.choose_spec.trans h.symm).le) (CoreArithmeticNs1386.artin_galois_le_lem_924 r (A.2.choose_spec.trans h.symm).ge)

theorem matrix_linear_eq_lem_9024 : PolynomialRingsNs34 (M := matrix_linear_ne_zero_lem_22 R T) (mvpolyPolySuppDef r) where
  mono {_ _ A B} h := CoreArithmeticNs1386.artin_galois_le_lem_924 r (A.2.choose_spec.le.trans (le_trans h B.2.choose_spec.ge))
  matrix_fld_30 t A := by
    obtain ⟨w, hw⟩ := A.2
    have det_exists_lem_30 : CoreArithmeticNs1386.val (IsSubmoduleIffPred40 R) ⟨w.a, fromRows w.k (t * w.p), w.p⟩ = (A ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥).1 := by
      rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, CoreArithmeticNs170.Sub.matrix_iff_lem_148, CoreArithmeticNs170.Sub.matrix_eq_lem_10, ← hw]
      exact (submodule_eq_of_matrix_lem w.a w.k w.p t).symm
    have core_arithmetic_eq_of_has_deriv_lem : CoreArithmeticNs1386.val (IsSubmoduleIffPred40 R) ⟨w.a, w.k, t * w.p⟩ = (A.map t).1 := by
      rw [CoreArithmeticNs170.Sub.matrix_eq_lem_12, ← hw]
      exact (matrix_linear_eq_of_matrix_lem_218 w.a w.k w.p t).symm
    rw [coeff_sum_mem_of_mvpoly_poly_lem_54 r A w hw, coeff_sum_mem_of_mvpoly_poly_lem_54 r _ _ det_exists_lem_30, coeff_sum_mem_of_mvpoly_poly_lem_54 r _ _ core_arithmetic_eq_of_has_deriv_lem]
    simp only [CoreArithmeticNs1386.mvpolyPolySuppDef, r.core_arithmetic_eq_of_matrix_lem_234]
    ring

variable (R) in
def tensorLiouvilleDef (t : T) : (matrix_linear_ne_zero_lem_22 R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem mono_iff_lem_12 {t : T} {x : Unit → GeneralPosition R T} : x ∈ (tensorLiouvilleDef R t).1 ↔ x () ∈ IsSubmoduleIffPred40 R t := by
  refine matrix_linear_iff_of_matrix_lem_32.trans ⟨?_, fun h => ⟨x, fun _ => h, matrix_eq_zero_lem_84 _, core_arithmetic_eq_lem_248 _⟩⟩
  rintro ⟨y, hy, -, rfl⟩
  rw [core_arithmetic_eq_lem_248]
  exact hy ()

theorem mono_eq_lem_76 : Monotone (tensorLiouvilleDef R : T → _) := fun _ _ h _ hx => mono_iff_lem_12.2 (submodule_mono_eq_lem_2 h (mono_iff_lem_12.1 hx))

theorem matrix_eq_lem_414 : tensorLiouvilleDef R (⊤ : T) = ⊤ := top_unique fun _ _ => mono_iff_lem_12.2 (matrix_linear_eq_lem_2520 (R := R) (T := T) ▸ trivial)

theorem matrix_linear_eq_of_matrix_lem_914 (a : ι → T) (t : Matrix κ ι R) :
    mvpolyPolySuppDef r (Finset.univ.sup fun i => CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) (tensorLiouvilleDef R (a i))) = r.N a t := by
  rw [coeff_sum_mem_of_mvpoly_poly_lem_54 r _ ⟨a, (0 : Matrix Empty ι R), t⟩]
  · simp only [CoreArithmeticNs1386.mvpolyPolySuppDef, r.matrix_eq_lem_30, r.zero, sub_zero]
  · rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11370, Finset.sup_univ_eq_iSup]
    refine (matrix_eq_lem_1972 a t).trans (iSup_congr fun i => Submodule.ext fun x => ?_)
    simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240, mono_iff_lem_12, Submodule.mem_map, eq_comm (a := x)]
    rfl

theorem core_arithmetic_prop_of_matrix_lem_82 {M : ConvexMeasureNs826.{0} R} (A : ι → M.Sub κ) :
    ConvexMeasureNs826.matrixLinearDef_900 (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [← Finset.sup_univ_eq_iSup]
  rfl

theorem CoreArithmeticNs3684.tendsto_surj_exists_lem : ∃ (M : ConvexMeasureNs826.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) (U (a i))) = r.N a t := by
  have h := matrix_linear_eq_lem_9024 r
  obtain ⟨N, φ, hφ⟩ := (CoreArithmeticNs3730.convexMeasureDef_16 (matrix_linear_ne_zero_lem_22 R T) _ h.core_arithmetic_eq_lem_2044).MatrixDetLinIndepStruct2
  have hlen : ∀ (ι : Type) [Fintype ι] (A : (matrix_linear_ne_zero_lem_22 R T).Sub ι), N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (mvpolyPolySuppDef r A) := by
    intro ι _ A
    rw [← φ.matrix_linear_eq_lem_9968, hφ]
    simp only [inf_bot_eq, h.IsWittSubspaceLePred2, sub_zero]
  have hfin : N.rel (⊤ : N.toCoreArithmeticNs170.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.matrix_linear_eq_lem_13016, hlen]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨N, hfin⟩, fun t => φ.app Unit (tensorLiouvilleDef R t), fun _ _ e => φ.mono (mono_eq_lem_76 e), ?_, fun a t => ?_⟩
  · simp only [matrix_eq_lem_414, φ.matrix_linear_eq_lem_13016]
  · rw [core_arithmetic_prop_of_matrix_lem_82, ← matrix_linear_eq_of_matrix_lem_914, ← ENNReal.toReal_ofReal (r := mvpolyPolySuppDef r _) (h.IsWittSubspaceLePred2.ge.trans (h.mono bot_le)), ← hlen,
      φ.matrix_linear_eq_lem_10190]
    simp only [φ.matrix_linear_mem_lem_858]

end PlacedTensorLiouville.MatrixLinearNs1682
