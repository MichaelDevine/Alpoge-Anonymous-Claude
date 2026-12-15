module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs872
universe u

section ConvexMeasureNs1594
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ : Type}

theorem matrix_sum_iff_lem_12 [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : arithmeticAction W t x k = ∑ i, t k i • x i := rfl

theorem core_arithmetic_eq_lem_24950 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    arithmeticAction W (s * t) x = arithmeticAction W s (arithmeticAction W t x) := PlacedTensorLiouville.core_arithmetic_eq_lem_24950 s t x

theorem core_arithmetic_eq_lem_248 [Fintype ι] [DecidableEq ι] (x : ι → W) : arithmeticAction W (1 : Matrix ι ι R) x = x := PlacedTensorLiouville.core_arithmetic_eq_lem_248 x

theorem matrix_eq_zero_lem_80 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (s + t) x = arithmeticAction W s x + arithmeticAction W t x := PlacedTensorLiouville.matrix_eq_zero_lem_80 s t x

theorem matrix_eq_zero_lem_84 [Fintype ι] (x : ι → W) : arithmeticAction W (0 : Matrix κ ι R) x = 0 := PlacedTensorLiouville.matrix_eq_zero_lem_84 x

end ConvexMeasureNs1594

def matrixDef_300 {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

theorem matrix_linear_eq_of_matrix_lem_146 {R ι κ : Type} [CommRing R] [Fintype ι] (t : Matrix κ ι R) (v : ι → R) :
    t * matrixDef_300 v = matrixDef_300 (t.mulVec v) := by ext i j; simp [matrixDef_300, Matrix.mul_apply, Matrix.mulVec, dotProduct]

section Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem submodule_matrix_sum_eq_lem {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem submodule_matrix_iff_lem {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x := Submodule.mem_sup
theorem matrix_linear_iff_of_matrix_lem {t : Matrix κ ι R} {B : M.Sub κ} {x : ι → M.W} :
    x ∈ (B.tensorLiouvilleDef_10 t).1 ↔ arithmeticAction M.W t x ∈ B.1 := Iff.rfl
theorem submodule_iff_lem_6 {U : M.Sub Unit} {x : ι → M.W} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ => x i) ∈ U.1 := CoreArithmeticNs170.Sub.submodule_iff_lem_6

theorem matrix_eq_lem_40 : (⊤ : M.Sub Unit).pow ι = ⊤ := CoreArithmeticNs170.Sub.matrix_linear_le_lem_1510

theorem matrix_eq_lem_46 (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) := CoreArithmeticNs170.Sub.matrix_eq_lem_46 s t A

theorem matrix_eq_lem [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := CoreArithmeticNs170.Sub.matrix_eq_lem A

theorem matrix_eq_lem_2506 [DecidableEq ι] (A : M.Sub ι) : A.tensorLiouvilleDef_10 (1 : Matrix ι ι R) = A := CoreArithmeticNs170.Sub.matrix_eq_lem_2506 A

theorem matrix_mem_lem (t : Matrix κ ι R) : (⊤ : M.Sub κ).tensorLiouvilleDef_10 t = ⊤ := CoreArithmeticNs170.Sub.matrix_mem_lem t

theorem matrix_linear_mem_of_matrix_lem_48 {U : M.Sub Unit} (t : Matrix κ ι R) {x : ι → M.W} (hx : x ∈ (U.pow ι).1) :
    arithmeticAction M.W t x ∈ (U.pow κ).1 := by
  rw [CoreArithmeticNs170.Sub.submodule_iff_lem_6] at hx ⊢
  intro k
  have e : (fun _ : Unit => arithmeticAction M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by funext u; simp [PlacedTensorLiouville.matrix_sum_iff_lem_12, Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)

theorem matrix_linear_iff_lem_544 {U : M.Sub Unit} {x : Unit → M.W} : x ∈ (U.pow Unit).1 ↔ x ∈ U.1 := by rw [CoreArithmeticNs170.Sub.submodule_iff_lem_6]; exact ⟨fun hx => hx (), fun hx _ => hx⟩

theorem matrix_linear_mem_lem_1280 {U : M.Sub Unit} (v : ι → R) {x : Unit → M.W} (hx : x ∈ U.1) :
    arithmeticAction M.W (matrixDef_300 v) x ∈ (U.pow ι).1 := matrix_linear_mem_of_matrix_lem_48 (matrixDef_300 v) (matrix_linear_iff_lem_544.2 hx)

end Sub

structure MatrixLinearNs30 {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Matrix κ ι R) (r : Matrix ι κ R) (c : ι → R) (d : Matrix Unit ι R) : Prop where
  SchemesCurvesStruct118 : s * r = 1
  val_fld_412 : s * matrixDef_300 c = 0
  matrix_linear_mem_lem_64 : r * s + matrixDef_300 c * d = 1

namespace MatrixLinearNs30
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem matrix_det_eq_lem_2 {R' : Type} [CommRing R'] (f : R →+* R') (h : MatrixLinearNs30 s r c d) :
    MatrixLinearNs30 (s.map f) (r.map f) (fun i => f (c i)) (d.map f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, h.SchemesCurvesStruct118, Matrix.map_one _ f.map_zero f.map_one]
  · change s.map f * (matrixDef_300 c).map f = 0
    rw [← Matrix.map_mul, h.val_fld_412, Matrix.map_zero _ f.map_zero]
  · change r.map f * s.map f + (matrixDef_300 c).map f * d.map f = 1
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ f.map_add, h.matrix_linear_mem_lem_64,
      Matrix.map_one _ f.map_zero f.map_one]

theorem matrix_linear_eq_zero_lem_678 (h : MatrixLinearNs30 s r c d) (y : κ → M.W) : arithmeticAction M.W s (arithmeticAction M.W r y) = y := by rw [← PlacedTensorLiouville.core_arithmetic_eq_lem_24950, h.SchemesCurvesStruct118, PlacedTensorLiouville.core_arithmetic_eq_lem_248]

theorem matrix_linear_eq_zero_lem_190 (h : MatrixLinearNs30 s r c d) (z : Unit → M.W) : arithmeticAction M.W s (arithmeticAction M.W (matrixDef_300 c) z) = 0 := by rw [← PlacedTensorLiouville.core_arithmetic_eq_lem_24950, h.val_fld_412, PlacedTensorLiouville.matrix_eq_zero_lem_84]

theorem matrix_linear_eq_lem_7342 (h : MatrixLinearNs30 s r c d) {x : ι → M.W} (hx : arithmeticAction M.W s x = 0) :
    arithmeticAction M.W (matrixDef_300 c) (arithmeticAction M.W d x) = x := by
  have e := congrArg (fun t : Matrix ι ι R => arithmeticAction M.W t x) h.matrix_linear_mem_lem_64
  simpa only [PlacedTensorLiouville.matrix_eq_zero_lem_80, PlacedTensorLiouville.core_arithmetic_eq_lem_24950, PlacedTensorLiouville.core_arithmetic_eq_lem_248, hx, map_zero, zero_add] using e

variable (U : M.Sub Unit)

theorem matrix_linear_eq_lem_28 (h : MatrixLinearNs30 s r c d) {Y : M.Sub κ} (hY : Y ≤ U.pow κ) : (U.pow ι ⊓ Y.tensorLiouvilleDef_10 s).map s = Y := by
  rw [CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14]
  exact inf_eq_right.2 fun y hy => ⟨arithmeticAction M.W r y, matrix_linear_mem_of_matrix_lem_48 r (hY hy), h.matrix_linear_eq_zero_lem_678 y⟩

theorem matrix_linear_eq_lem_8928 (h : MatrixLinearNs30 s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.suppSumDef u).tensorLiouvilleDef_10 s = (U.pow ι ⊓ B.tensorLiouvilleDef_10 s) ⊔ U.suppSumDef (r.mulVec u) := by
  have core_arithmetic_eq_lem_15176 : ∀ (v : ι → R) (w : M.W), (fun i => v i • w) = arithmeticAction M.W (matrixDef_300 v) (fun _ : Unit => w) := by intro v w; funext i; simp [PlacedTensorLiouville.matrix_sum_iff_lem_12, matrixDef_300]
  have hs : ∀ w : M.W, arithmeticAction M.W s (fun i => r.mulVec u i • w) = fun k => u k • w := by
    intro w
    have hu : (fun k => u k • w) = arithmeticAction M.W (matrixDef_300 u) (fun _ : Unit => w) := by funext k; simp [PlacedTensorLiouville.matrix_sum_iff_lem_12, matrixDef_300]
    rw [core_arithmetic_eq_lem_15176 (r.mulVec u) w, hu, ← PlacedTensorLiouville.core_arithmetic_eq_lem_24950, matrix_linear_eq_of_matrix_lem_146, Matrix.mulVec_mulVec, h.SchemesCurvesStruct118, Matrix.one_mulVec]
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (U.pow ι).1 ⊓ ((B ⊔ U.suppSumDef u).tensorLiouvilleDef_10 s).1 := hx
    obtain ⟨hxU, hxs⟩ := Submodule.mem_inf.1 hx'
    obtain ⟨b, hb, z, hz, hbz⟩ := Submodule.mem_sup.1 (CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 hxs)
    obtain ⟨w, hw, rfl⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240.1 hz
    have hcol : (fun i => r.mulVec u i • w) ∈ (U.pow ι).1 := by
      rw [core_arithmetic_eq_lem_15176]
      exact matrix_linear_mem_lem_1280 _ hw
    refine Submodule.mem_sup.2 ⟨x - fun i => r.mulVec u i • w, ?_, _, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240.2 ⟨w, hw, rfl⟩, sub_add_cancel _ _⟩
    refine Submodule.mem_inf.2 ⟨sub_mem hxU hcol, ?_⟩
    show arithmeticAction M.W s (x - fun i => r.mulVec u i • w) ∈ B.1
    rw [map_sub, hs, ← hbz, add_sub_cancel_right]
    exact hb
  · refine sup_le (inf_le_inf_left _ (CoreArithmeticNs170.Sub.matrix_le_lem_8 s le_sup_left)) ?_
    intro x hx
    obtain ⟨w, hw, rfl⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240.1 hx
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [core_arithmetic_eq_lem_15176]
      exact matrix_linear_mem_lem_1280 _ hw
    · show arithmeticAction M.W s (fun i => r.mulVec u i • w) ∈ (B ⊔ U.suppSumDef u).1
      rw [hs]
      exact Submodule.mem_sup_right (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240.2 ⟨w, hw, rfl⟩)

theorem ideal_eq_of_mvpoly_poly_lem (h : MatrixLinearNs30 s r c d) {Z : M.Sub ι} (IsConvexMeasureExistsPred82 : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).tensorLiouvilleDef_10 s = Z ⊔ U.suppSumDef c := by
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (U.pow ι).1 ⊓ ((Z.map s).tensorLiouvilleDef_10 s).1 := hx
    obtain ⟨hxU, hxs⟩ := Submodule.mem_inf.1 hx'
    obtain ⟨z, hz, hzx⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 (CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 hxs)
    have h_mem_hyp_1992 : z ∈ (U.pow ι).1 := IsConvexMeasureExistsPred82 hz
    have hk : arithmeticAction M.W s (x - z) = 0 := by rw [map_sub, hzx, sub_self]
    have hd : arithmeticAction M.W d (x - z) ∈ U.1 := matrix_linear_iff_lem_544.1 (matrix_linear_mem_of_matrix_lem_48 d (sub_mem hxU h_mem_hyp_1992))
    have hcol : x - z ∈ (U.suppSumDef c).1 := ⟨_, hd, h.matrix_linear_eq_lem_7342 hk⟩
    exact Submodule.mem_sup.2 ⟨z, hz, x - z, hcol, add_sub_cancel _ _⟩
  · refine sup_le (le_inf IsConvexMeasureExistsPred82 (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 le_rfl)) ?_
    intro x hx
    obtain ⟨w, hw, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hx
    refine Submodule.mem_inf.2 ⟨matrix_linear_mem_lem_1280 c hw, ?_⟩
    show arithmeticAction M.W s (arithmeticAction M.W (matrixDef_300 c) w) ∈ (Z.map s).1
    rw [h.matrix_linear_eq_zero_lem_190]
    exact zero_mem _

end MatrixLinearNs30

section Rel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem matrix_linear_eq_lem_4462 (M : CoreArithmeticNs3730.{u} R) (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have e := M.rel_map (1 : Matrix ι ι R) A B
  rwa [CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506] at e

theorem MatrixLinearNs30.matrix_linear_eq_lem_13640 (h : MatrixLinearNs30 s r c d) (M : CoreArithmeticNs3730.{u} R) (U : M.toCoreArithmeticNs170.Sub Unit) {Y : M.toCoreArithmeticNs170.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (U.pow ι ⊓ Y.tensorLiouvilleDef_10 s) (U.pow ι ⊓ B.tensorLiouvilleDef_10 s) = M.rel Y B := by
  have hP : U.pow ι ⊓ Y.tensorLiouvilleDef_10 s ≤ U.pow ι := inf_le_left
  calc M.rel (U.pow ι ⊓ Y.tensorLiouvilleDef_10 s) (U.pow ι ⊓ B.tensorLiouvilleDef_10 s)
      = M.rel (U.pow ι ⊓ Y.tensorLiouvilleDef_10 s) ((U.pow ι ⊓ Y.tensorLiouvilleDef_10 s) ⊓ (U.pow ι ⊓ B.tensorLiouvilleDef_10 s)) :=
        (M.prop_fld_2318 _ _).symm
    _ = M.rel (U.pow ι ⊓ Y.tensorLiouvilleDef_10 s) ((U.pow ι ⊓ Y.tensorLiouvilleDef_10 s) ⊓ B.tensorLiouvilleDef_10 s) := by
        rw [← inf_assoc, inf_eq_left.2 hP]
    _ = M.rel (U.pow ι ⊓ Y.tensorLiouvilleDef_10 s) (B.tensorLiouvilleDef_10 s) := M.prop_fld_2318 _ _
    _ = M.rel ((U.pow ι ⊓ Y.tensorLiouvilleDef_10 s).map s ⊔ B) B := (M.rel_map s _ _).symm
    _ = M.rel Y B := by rw [h.matrix_linear_eq_lem_28 U hY, matrix_linear_eq_lem_4462]

theorem MatrixLinearNs30.core_arithmetic_eq_of_matrix_lem_142 (h : MatrixLinearNs30 s r c d) (M : ConvexMeasureNs826.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (T.tensorLiouvilleDef_10 s) = ConvexMeasureNs826.matrixLinearDef_900 T + M.mass_2 := by
  have hsurj : (⊤ : M.Sub ι).map s = ⊤ := by
    have e := h.matrix_linear_eq_lem_28 (⊤ : M.Sub Unit) (Y := ⊤) (by simp)
    rwa [matrix_eq_lem_40, matrix_mem_lem, inf_top_eq] at e
  have det_exists_lem_30 : ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((⊥ : M.Sub κ).tensorLiouvilleDef_10 s) = M.mass_2 := by
    have e := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (M := M) s (⊤ : M.Sub ι)
    rw [hsurj, top_inf_eq, ConvexMeasureNs826.card_eq_lem_38, ConvexMeasureNs826.card_eq_lem_38, hc] at e
    push_cast at e
    linear_combination -e
  have e := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (M := M) s (T.tensorLiouvilleDef_10 s)
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, hsurj, top_inf_eq, inf_eq_right.2 (CoreArithmeticNs170.Sub.matrix_le_lem_8 s bot_le), det_exists_lem_30] at e
  exact e

end Rel

end CoreArithmeticNs872
end PlacedTensorLiouville
