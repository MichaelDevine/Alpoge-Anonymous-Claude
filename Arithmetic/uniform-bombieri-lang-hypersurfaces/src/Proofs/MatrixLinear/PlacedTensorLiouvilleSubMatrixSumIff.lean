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
    arithmeticAction W (s * t) x = arithmeticAction W s (arithmeticAction W t x) := by
  funext m
  simp only [matrix_sum_iff_lem_12, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem core_arithmetic_eq_lem_248 [Fintype ι] [DecidableEq ι] (x : ι → W) : arithmeticAction W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [matrix_sum_iff_lem_12, Matrix.one_apply]

theorem matrix_eq_zero_lem_80 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (s + t) x = arithmeticAction W s x + arithmeticAction W t x := by
  funext k
  simp [matrix_sum_iff_lem_12, add_smul, Finset.sum_add_distrib]

theorem matrix_eq_zero_lem_84 [Fintype ι] (x : ι → W) : arithmeticAction W (0 : Matrix κ ι R) x = 0 := by
  funext k
  simp [matrix_sum_iff_lem_12]

end ConvexMeasureNs1594

def matrixDef_300 {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

theorem matrix_linear_eq_of_matrix_lem_146 {R ι κ : Type} [CommRing R] [Fintype ι] (t : Matrix κ ι R) (v : ι → R) :
    t * matrixDef_300 v = matrixDef_300 (t.mulVec v) := rfl

section Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem submodule_matrix_sum_eq_lem {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem submodule_matrix_iff_lem {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x :=
  Submodule.mem_sup
theorem matrix_linear_iff_of_matrix_lem {t : Matrix κ ι R} {B : M.Sub κ} {x : ι → M.W} :
    x ∈ (B.tensorLiouvilleDef_10 t).1 ↔ arithmeticAction M.W t x ∈ B.1 := Iff.rfl
theorem submodule_iff_lem_6 {U : M.Sub Unit} {x : ι → M.W} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ => x i) ∈ U.1 := by
  simp only [CoreArithmeticNs170.Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

theorem matrix_eq_lem_40 : (⊤ : M.Sub Unit).pow ι = ⊤ := top_le_iff.1 fun _ _ => submodule_iff_lem_6.2 fun _ => trivial

theorem matrix_eq_lem_46 (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) := by
  refine submodule_matrix_sum_eq_lem fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, core_arithmetic_eq_lem_24950 s t x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (core_arithmetic_eq_lem_24950 s t x).symm⟩

theorem matrix_eq_lem [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := by
  refine submodule_matrix_sum_eq_lem fun z => ⟨?_, fun hz => ⟨z, hz, core_arithmetic_eq_lem_248 z⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [core_arithmetic_eq_lem_248]

theorem matrix_eq_lem_2506 [DecidableEq ι] (A : M.Sub ι) : A.tensorLiouvilleDef_10 (1 : Matrix ι ι R) = A :=
  submodule_matrix_sum_eq_lem fun z => by rw [matrix_linear_iff_of_matrix_lem, core_arithmetic_eq_lem_248]

theorem matrix_mem_lem (t : Matrix κ ι R) : (⊤ : M.Sub κ).tensorLiouvilleDef_10 t = ⊤ := top_le_iff.1 fun _ _ => trivial

theorem matrix_linear_mem_of_matrix_lem_48 {U : M.Sub Unit} (t : Matrix κ ι R) {x : ι → M.W} (hx : x ∈ (U.pow ι).1) :
    arithmeticAction M.W t x ∈ (U.pow κ).1 := by
  refine submodule_iff_lem_6.2 fun k => ?_
  have : (fun _ : Unit => arithmeticAction M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext _
    simp [matrix_sum_iff_lem_12]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (submodule_iff_lem_6.1 hx i)

theorem matrix_linear_iff_lem_544 {U : M.Sub Unit} {x : Unit → M.W} : x ∈ (U.pow Unit).1 ↔ x ∈ U.1 :=
  submodule_iff_lem_6.trans ⟨fun h => h (), fun h _ => h⟩

theorem matrix_linear_mem_lem_1280 {U : M.Sub Unit} (v : ι → R) {x : Unit → M.W} (hx : x ∈ U.1) :
    arithmeticAction M.W (matrixDef_300 v) x ∈ (U.pow ι).1 := matrix_linear_mem_of_matrix_lem_48 _ (matrix_linear_iff_lem_544.2 hx)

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
    MatrixLinearNs30 (s.map f) (r.map f) (fun i => f (c i)) (d.map f) where
  SchemesCurvesStruct118 := by rw [← Matrix.map_mul, h.SchemesCurvesStruct118, Matrix.map_one _ f.map_zero f.map_one]
  val_fld_412 := by
    have : matrixDef_300 (fun i => f (c i)) = (matrixDef_300 c).map f := rfl
    rw [this, ← Matrix.map_mul, h.val_fld_412, Matrix.map_zero _ f.map_zero]
  matrix_linear_mem_lem_64 := by
    have : matrixDef_300 (fun i => f (c i)) = (matrixDef_300 c).map f := rfl
    rw [this, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ f.map_add, h.matrix_linear_mem_lem_64,
      Matrix.map_one _ f.map_zero f.map_one]

theorem matrix_linear_eq_zero_lem_678 (h : MatrixLinearNs30 s r c d) (y : κ → M.W) : arithmeticAction M.W s (arithmeticAction M.W r y) = y := by
  rw [← core_arithmetic_eq_lem_24950, h.SchemesCurvesStruct118, core_arithmetic_eq_lem_248]

theorem matrix_linear_eq_zero_lem_190 (h : MatrixLinearNs30 s r c d) (z : Unit → M.W) : arithmeticAction M.W s (arithmeticAction M.W (matrixDef_300 c) z) = 0 := by
  rw [← core_arithmetic_eq_lem_24950, h.val_fld_412, matrix_eq_zero_lem_84]

theorem matrix_linear_eq_lem_7342 (h : MatrixLinearNs30 s r c d) {x : ι → M.W} (hx : arithmeticAction M.W s x = 0) :
    arithmeticAction M.W (matrixDef_300 c) (arithmeticAction M.W d x) = x := by
  have := matrix_eq_zero_lem_80 (r * s) (matrixDef_300 c * d) x
  rw [h.matrix_linear_mem_lem_64, core_arithmetic_eq_lem_248, core_arithmetic_eq_lem_24950, core_arithmetic_eq_lem_24950, hx, map_zero, zero_add] at this
  exact this.symm

variable (U : M.Sub Unit)

theorem matrix_linear_eq_lem_28 (h : MatrixLinearNs30 s r c d) {Y : M.Sub κ} (hY : Y ≤ U.pow κ) : (U.pow ι ⊓ Y.tensorLiouvilleDef_10 s).map s = Y := by
  refine submodule_matrix_sum_eq_lem fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · refine ⟨arithmeticAction M.W r y, ⟨matrix_linear_mem_of_matrix_lem_48 r (hY hy), ?_⟩, h.matrix_linear_eq_zero_lem_678 y⟩
    exact matrix_linear_iff_of_matrix_lem.2 ((h.matrix_linear_eq_zero_lem_678 y).symm ▸ hy)

theorem matrix_linear_eq_lem_8928 (h : MatrixLinearNs30 s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.suppSumDef u).tensorLiouvilleDef_10 s = (U.pow ι ⊓ B.tensorLiouvilleDef_10 s) ⊔ U.suppSumDef (r.mulVec u) := by
  have hs : ∀ z, arithmeticAction M.W s (arithmeticAction M.W (matrixDef_300 (r.mulVec u)) z) = arithmeticAction M.W (matrixDef_300 u) z := fun z => by
    rw [← matrix_linear_eq_of_matrix_lem_146, core_arithmetic_eq_lem_24950, h.matrix_linear_eq_zero_lem_678]
  refine submodule_matrix_sum_eq_lem fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨b, hb, _, ⟨z, hz, rfl⟩, hsum⟩ := submodule_matrix_iff_lem.1 (matrix_linear_iff_of_matrix_lem.1 hx')
    refine submodule_matrix_iff_lem.2 ⟨x - arithmeticAction M.W (matrixDef_300 (r.mulVec u)) z, ⟨?_, ?_⟩, _, ⟨z, hz, rfl⟩, sub_add_cancel _ _⟩
    · exact Submodule.sub_mem _ hx (matrix_linear_mem_lem_1280 _ hz)
    · change arithmeticAction M.W s _ ∈ B.1
      rw [map_sub, hs, ← hsum]
      exact (add_sub_cancel_right b _).symm ▸ hb
  · obtain ⟨y, ⟨hy, hy'⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := submodule_matrix_iff_lem.1 hx
    refine ⟨Submodule.add_mem _ hy (matrix_linear_mem_lem_1280 _ hz), ?_⟩
    change arithmeticAction M.W s _ ∈ (B ⊔ U.suppSumDef u).1
    rw [map_add]
    exact submodule_matrix_iff_lem.2 ⟨_, hy', _, ⟨z, hz, (hs z).symm⟩, rfl⟩

theorem ideal_eq_of_mvpoly_poly_lem (h : MatrixLinearNs30 s r c d) {Z : M.Sub ι} (IsConvexMeasureExistsPred82 : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).tensorLiouvilleDef_10 s = Z ⊔ U.suppSumDef c := by
  refine submodule_matrix_sum_eq_lem fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, z, hz, log_height_finrank_log_le_lem_8⟩
    have det_exists_lem_30 : arithmeticAction M.W s (x - z) = 0 := by rw [map_sub, log_height_finrank_log_le_lem_8, sub_self]
    have hd : arithmeticAction M.W d (x - z) ∈ U.1 := matrix_linear_iff_lem_544.1 (matrix_linear_mem_of_matrix_lem_48 d (Submodule.sub_mem _ hx (IsConvexMeasureExistsPred82 hz)))
    exact submodule_matrix_iff_lem.2 ⟨z, hz, x - z, ⟨_, hd, h.matrix_linear_eq_lem_7342 det_exists_lem_30⟩, add_sub_cancel _ _⟩
  · obtain ⟨z, hz, _, ⟨w, hw, rfl⟩, rfl⟩ := submodule_matrix_iff_lem.1 hx
    refine ⟨Submodule.add_mem _ (IsConvexMeasureExistsPred82 hz) (matrix_linear_mem_lem_1280 _ hw), z, hz, ?_⟩
    have := h.matrix_linear_eq_zero_lem_190 (M := M) w
    rw [map_add]
    exact (add_zero _).symm.trans (congrArg _ this.symm)

end MatrixLinearNs30

section Rel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem matrix_linear_eq_lem_4462 (M : CoreArithmeticNs3730.{u} R) (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  have := M.rel_map (1 : Matrix ι ι R) A B
  rwa [matrix_eq_lem, matrix_eq_lem_2506] at this

theorem MatrixLinearNs30.matrix_linear_eq_lem_13640 (h : MatrixLinearNs30 s r c d) (M : CoreArithmeticNs3730.{u} R) (U : M.toCoreArithmeticNs170.Sub Unit) {Y : M.toCoreArithmeticNs170.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (U.pow ι ⊓ Y.tensorLiouvilleDef_10 s) (U.pow ι ⊓ B.tensorLiouvilleDef_10 s) = M.rel Y B := by
  have h1 := M.rel_map s (U.pow ι ⊓ Y.tensorLiouvilleDef_10 s) B
  rw [h.matrix_linear_eq_lem_28 U hY, matrix_linear_eq_lem_4462] at h1
  rw [h1, ← M.prop_fld_2318, ← M.prop_fld_2318 _ (B.tensorLiouvilleDef_10 s), ← inf_inf_distrib_left, inf_assoc]

theorem MatrixLinearNs30.core_arithmetic_eq_of_matrix_lem_142 (h : MatrixLinearNs30 s r c d) (M : ConvexMeasureNs826.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (T.tensorLiouvilleDef_10 s) = ConvexMeasureNs826.matrixLinearDef_900 T + M.mass_2 := by
  have key : ∀ T : M.Sub κ, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (T.tensorLiouvilleDef_10 s) =
      ConvexMeasureNs826.matrixLinearDef_900 T + ConvexMeasureNs826.matrixLinearDef_900 (M := M) (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 s (⊥ : M.Sub κ)) := fun T => by
    have mvpoly_poly_coeff_eq_lem_106 := h.matrix_linear_eq_lem_28 (⊤ : M.Sub Unit) (Y := T) (le_top.trans matrix_eq_lem_40.ge)
    rw [matrix_eq_lem_40, top_inf_eq] at mvpoly_poly_coeff_eq_lem_106
    have det_exists_lem_30 : T.tensorLiouvilleDef_10 s ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 s ⊥ = CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 s ⊥ :=
      inf_eq_right.2 fun x hx => (bot_le : ⊥ ≤ T) hx
    rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 s (T.tensorLiouvilleDef_10 s), mvpoly_poly_coeff_eq_lem_106, det_exists_lem_30]
  have htop := key ⊤
  rw [matrix_mem_lem, ConvexMeasureNs826.card_eq_lem_38, ConvexMeasureNs826.card_eq_lem_38, hc] at htop
  rw [key T]
  push_cast at htop
  linarith

end Rel

end CoreArithmeticNs872
end PlacedTensorLiouville
