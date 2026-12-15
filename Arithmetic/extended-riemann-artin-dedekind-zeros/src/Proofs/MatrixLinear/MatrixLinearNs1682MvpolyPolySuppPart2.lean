module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2
public import Proofs.CoreArithmetic.MatrixLinearNs1682CoreArithmeticNs3684Part2
public import Proofs.MatrixLinear.MatrixLinearNs1682SubmoduleMatrixMatrixPart3
public import Proofs.MatrixLinear.MatrixLinearNs1682PolynomialRingsNs34Part2

@[expose] public section

open Matrix
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1682

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : CoreArithmeticNs3684 R T) {ι κ : Type}
  [Fintype ι] [Fintype κ]

def CoreArithmeticNs1386.mvpolyPolySuppDef (w : CoreArithmeticNs1386 R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem CoreArithmeticNs1386.artin_galois_le_lem_924 {w w' : CoreArithmeticNs1386 R T ι} (h : w.val (IsSubmoduleIffPred40 R) ≤ w'.val (IsSubmoduleIffPred40 R)) :
    w.mvpolyPolySuppDef r ≤ w'.mvpolyPolySuppDef r := by
  obtain ⟨y, hy⟩ := mvpoly_poly_eq_zero_lem_108 (R := R) w.a w.k
  have hmem : arithmeticAction (GeneralPosition R T) w.p y ∈ w'.val (IsSubmoduleIffPred40 R) :=
    h (matrix_linear_iff_of_matrix_lem_32.2 ⟨y, hy.mem, hy.ker, rfl⟩)
  obtain ⟨z, hz, h_step_hyp_56120, hpz⟩ := matrix_linear_iff_of_matrix_lem_32.1 hmem
  obtain ⟨θ, hθ, hlift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := hlift w'.k 0 (by rw [h_step_hyp_56120, matrix_eq_zero_lem_84])
  obtain ⟨l', hl'⟩ := hlift w'.p w.p hpz
  exact r.core_arithmetic_le_of_matrix_lem_32 hθ (l := l) (l' := l') (by rw [hl, zero_add]) hl'

variable (R T) in
@[reducible] def matrix_linear_ne_zero_lem_22 : CoreArithmeticNs170.{0} R :=
  CoreArithmeticNs170.convexMeasureDef_16 (GeneralPosition R T) (fun ι => Set.range (CoreArithmeticNs1386.val (IsSubmoduleIffPred40 R) : CoreArithmeticNs1386 R T ι → _)) (matrix_linear_eq_lem_814 matrix_linear_eq_lem_2520)

def mvpolyPolySuppDef (A : (matrix_linear_ne_zero_lem_22 R T).Sub ι) : ℝ := A.2.choose.mvpolyPolySuppDef r

theorem coeff_sum_mem_of_mvpoly_poly_lem_54 (A : (matrix_linear_ne_zero_lem_22 R T).Sub ι) (w : CoreArithmeticNs1386 R T ι) (h : w.val (IsSubmoduleIffPred40 R) = A.1) :
    mvpolyPolySuppDef r A = w.mvpolyPolySuppDef r :=
  le_antisymm (CoreArithmeticNs1386.artin_galois_le_lem_924 r (A.2.choose_spec.trans h.symm).le)
    (CoreArithmeticNs1386.artin_galois_le_lem_924 r (h.trans A.2.choose_spec.symm).le)

theorem matrix_linear_eq_lem_9024 : PolynomialRingsNs34 (M := matrix_linear_ne_zero_lem_22 R T) (mvpolyPolySuppDef r) where
  mono {ι} _ A B hAB := CoreArithmeticNs1386.artin_galois_le_lem_924 r (by rwa [A.2.choose_spec, B.2.choose_spec])
  matrix_fld_30 {ι κ} _ _ t A := by
    obtain ⟨w, hw⟩ := A.2
    rw [coeff_sum_mem_of_mvpoly_poly_lem_54 r A w hw, coeff_sum_mem_of_mvpoly_poly_lem_54 r (A.map t) ⟨w.a, w.k, t * w.p⟩ (by
        rw [CoreArithmeticNs170.Sub.matrix_eq_lem_12, ← hw]; exact (matrix_linear_eq_of_matrix_lem_218 _ _ _ _).symm),
      coeff_sum_mem_of_mvpoly_poly_lem_54 r _ ⟨w.a, fromRows w.k (t * w.p), w.p⟩ (by
        rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, CoreArithmeticNs170.Sub.matrix_iff_lem_148, CoreArithmeticNs170.Sub.matrix_eq_lem_10, ← hw]
        exact (submodule_eq_of_matrix_lem _ _ _ _).symm)]
    simp only [CoreArithmeticNs1386.mvpolyPolySuppDef, r.core_arithmetic_eq_of_matrix_lem_234]
    ring

variable (R) in
def tensorLiouvilleDef (t : T) : (matrix_linear_ne_zero_lem_22 R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem mono_iff_lem_12 {t : T} {x : Unit → GeneralPosition R T} : x ∈ (tensorLiouvilleDef R t).1 ↔ x () ∈ IsSubmoduleIffPred40 R t := by
  change x ∈ IsSubmoduleMatrixMatrixIffPred _ _ _ _ ↔ _
  simpa [matrix_linear_iff_of_matrix_lem_32] using ⟨fun h => h (), fun h _ => h⟩

theorem mono_eq_lem_76 : Monotone (tensorLiouvilleDef R : T → _) := fun _ _ h =>
  CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun _ hx => mono_iff_lem_12.2 (submodule_mono_eq_lem_2 h (mono_iff_lem_12.1 hx))

theorem matrix_eq_lem_414 : tensorLiouvilleDef R (⊤ : T) = ⊤ :=
  CoreArithmeticNs170.Sub.ext fun x => by simp [mono_iff_lem_12, matrix_linear_eq_lem_2520]

theorem matrix_linear_eq_of_matrix_lem_914 (a : ι → T) (t : Matrix κ ι R) :
    mvpolyPolySuppDef r (Finset.univ.sup fun i => CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) (tensorLiouvilleDef R (a i))) = r.N a t := by
  rw [coeff_sum_mem_of_mvpoly_poly_lem_54 r _ ⟨a, (0 : Matrix Empty ι R), t⟩ ?_]
  · simp only [CoreArithmeticNs1386.mvpolyPolySuppDef, r.matrix_eq_lem_30, r.zero, sub_zero]
  · change IsSubmoduleMatrixMatrixIffPred _ _ _ _ = _
    rw [matrix_eq_lem_1972, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11370, Finset.sup_univ_eq_iSup]
    refine iSup_congr fun i => Submodule.ext fun y => ?_
    simp [CoreArithmeticNs170.Sub.suppSumDef, mono_iff_lem_12, funext_iff, matrix_sum_iff_lem_12]
    exact ⟨fun ⟨w, hw, e⟩ => ⟨fun _ => w, hw, e⟩, fun ⟨x, hx, e⟩ => ⟨x (), hx, e⟩⟩

theorem core_arithmetic_prop_of_matrix_lem_82 {M : ConvexMeasureNs826.{0} R} (A : ι → M.Sub κ) :
    ConvexMeasureNs826.matrixLinearDef_900 (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [ConvexMeasureNs826.matrixLinearDef_900, Finset.sup_univ_eq_iSup]

theorem CoreArithmeticNs3684.tendsto_surj_exists_lem : ∃ (M : ConvexMeasureNs826.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) (U (a i))) = r.N a t := by
  have hx := matrix_linear_eq_lem_9024 r
  obtain ⟨N, φ, hφ⟩ := CoreArithmeticNs3730.MatrixDetLinIndepStruct2 (CoreArithmeticNs3730.convexMeasureDef_16 (matrix_linear_ne_zero_lem_22 R T) _ hx.core_arithmetic_eq_lem_2044)
  have key : ∀ {ι : Type} [Fintype ι] (A : (matrix_linear_ne_zero_lem_22 R T).Sub ι),
      N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (mvpolyPolySuppDef r A) := fun A => by
    rw [← φ.matrix_linear_eq_lem_9968, hφ]
    change ENNReal.ofReal (_ - mvpolyPolySuppDef r (A ⊓ ⊥)) = _
    simp [hx.IsWittSubspaceLePred2]
  refine ⟨⟨N, ?_⟩, fun s => φ.app Unit (tensorLiouvilleDef R s), fun _ _ h => φ.mono (mono_eq_lem_76 h),
    by simp only [matrix_eq_lem_414, φ.matrix_linear_eq_lem_13016], ?_⟩
  · rw [← φ.matrix_linear_eq_lem_13016, key]; exact ENNReal.ofReal_ne_top
  intro ι κ _ _ a t
  rw [core_arithmetic_prop_of_matrix_lem_82]
  change (N.rel _ ⊥).toReal = _
  simp only [← CoreArithmeticNs170.Hom.matrix_linear_mem_lem_858, ← CoreArithmeticNs170.Hom.matrix_linear_eq_lem_10190]
  rw [key, ENNReal.toReal_ofReal (hx.IsWittSubspaceLePred2.symm.le.trans (hx.mono bot_le)), matrix_linear_eq_of_matrix_lem_914]

end PlacedTensorLiouville.MatrixLinearNs1682
