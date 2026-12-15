module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1594
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart6
import Proofs.CoreArithmetic.PlacedTensorLiouvilleAbsLe318

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
open CoreArithmeticNs170.Sub Closed2 CoreArithmeticNs3282
universe u

structure ConvexMeasureNs1244 (M : ConvexMeasureNs826.{0} ℚ) (T : Closed2) where
  IsPolynomialRingsExistsPred102 : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.ConvexMeasureNs26 (IsPolynomialRingsExistsPred102 S) ∧ T.artinGaloisDef_56 (IsPolynomialRingsExistsPred102 S) = ConvexMeasureNs826.matrixLinearDef_900 S
  convex_measure_eq_lem_4092 : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    IsPolynomialRingsExistsPred102 (S.convex_measure_eq_lem_4092 S' : M.Sub (ι ⊕ κ)) = (IsPolynomialRingsExistsPred102 S).convex_measure_eq_lem_4092 (IsPolynomialRingsExistsPred102 S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    IsPolynomialRingsExistsPred102 (S ⊓ S'.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t)) = IsPolynomialRingsExistsPred102 S ⊓ (IsPolynomialRingsExistsPred102 S').tensorLiouvilleDef_10 t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (IsPolynomialRingsExistsPred102 S).map t ≤ IsPolynomialRingsExistsPred102 (S.map (matrixMatrixDef_262 ℚ t))

theorem convex_measure_eq_of_matrix_lem_46 (M : ConvexMeasureNs826.{0} ℚ) (hm : M.mass_2 = 1) (T : Closed2) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.ConvexMeasureGenNs (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.ConvexMeasureNs26 (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.artinGaloisDef_56 (T.IsAbsExistsPred10 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => V (a i))) = ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => U (a i))) :
    ∃ b : ConvexMeasureNs1244 M T, ∀ a, b.IsPolynomialRingsExistsPred102 (U a) = V a := by
  obtain ⟨f, atom, h_step_hyp_26128, h_step_hyp_20644, map_f⟩ := MatrixStruct76 gen pure (top.imp fun _ h => h.1) rk
  have mono : ∀ (ι : Type) [Fintype ι], Monotone fun S => (f ι S).1 := fun ι _ _ _ h =>
    Monotone.of_map_inf (h_step_hyp_20644 ι) h
  have map_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (matrixMatrixDef_262 ℚ t))).1 := fun t S => by
    rw [map_f]
    exact core_arithmetic_le_lem_1654 (T.matrix_mem_fld_2 t _ (f _ S).2.1) (core_arithmetic_le_of_matrix_lem_12 t (f _ S).2.2.1)
  have comap_f : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (B : M.Sub κ),
      (f ι (S ⊓ B.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t))).1 = (f ι S).1 ⊓ (f κ B).1.tensorLiouvilleDef_10 t := fun {ι κ} _ _ t S B => by
    have hS := (f ι S).2
    have hB := (f κ B).2
    refine (f ι _).2.abs_le_lem_12 (hS.convex_measure_prop_of_matrix_lem_4 t hB) (le_inf (mono ι inf_le_left)
      (matrix_iff_lem_18.1 ((map_le t _).trans (mono κ (matrix_iff_lem_18.2 inf_le_right))))) (le_of_eq ?_)
    have h₁ := core_arithmetic_eq_of_matrix_lem_718 (hS.convex_measure_prop_of_matrix_lem_4 t hB) t
    have h₂ := core_arithmetic_eq_of_matrix_lem_718 hS t
    have h₃ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ t) (S ⊓ B.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t))
    have h₄ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ t) S
    have h₅ : T.artinGaloisDef_56 (T.IsAbsExistsPred10 ((f ι S).1.map t)) = ConvexMeasureNs826.matrixLinearDef_900 (S.map (matrixMatrixDef_262 ℚ t) : M.Sub κ) := by
      rw [← h_step_hyp_26128, map_f]; rfl
    have h₆ : T.artinGaloisDef_56 (T.IsAbsExistsPred10 ((f ι S).1.map t) ⊓ (f κ B).1) = ConvexMeasureNs826.matrixLinearDef_900 (S.map (matrixMatrixDef_262 ℚ t) ⊓ B : M.Sub κ) := by
      rw [← h_step_hyp_26128, h_step_hyp_20644, map_f]; rfl
    rw [submodule_matrix_eq_lem_14, inf_assoc, ← CoreArithmeticNs170.Sub.matrix_eq_lem_32, inf_bot_eq] at h₁ h₃
    rw [convex_measure_eq_lem_5830 (T.matrix_mem_fld_2 t _ hS.1) (core_arithmetic_le_of_matrix_lem_12 t hS.2.1) hB.1 hB.2.1, matrix_le_lem_184 hB] at h₁
    rw [h_step_hyp_26128] at h₂ ⊢
    linarith
  have h_step_hyp_13164 : ∀ (ι : Type) [Fintype ι], (f ι ⊤).1 = T.o.pow ι := fun ι _ =>
    (f ι ⊤).2.abs_le_lem_12 card_eq_zero_lem_52.1 (f ι ⊤).2.2.1 (by rw [card_eq_zero_lem_52.2, h_step_hyp_26128, ConvexMeasureNs826.card_eq_lem_38, hm, mul_one])
  refine ⟨⟨fun {ι} _ => ⟨fun S => (f ι S).1, mono ι⟩, fun S => ⟨(f _ S).2, h_step_hyp_26128 _ S⟩, fun {ι κ} _ _ S B => ?_,
    comap_f, map_le⟩, atom⟩
  change (f _ (S.convex_measure_eq_lem_4092 B)).1 = (f ι S).1.convex_measure_eq_lem_4092 (f κ B).1
  rw [matrix_linear_eq_lem_10700, ← top_inf_eq (S.tensorLiouvilleDef_10 _), ← matrix_linear_eq_lem_5248 (R := ℚ), ← matrix_linear_eq_lem_5248 (R := ℚ), comap_f, comap_f, h_step_hyp_13164,
    inf_assoc, ← matrix_linear_eq_lem_10700, matrix_eq_lem_128, inf_eq_right.2 (matrix_linear_le_lem_498 (f ι S).2.2.1 (f κ B).2.2.1)]

namespace ConvexMeasureNs1244
variable {M : ConvexMeasureNs826.{0} ℚ} {T : Closed2} (b : ConvexMeasureNs1244 M T) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem core_arithmetic_eq_lem_14748 (hm : M.mass_2 = 1) : b.IsPolynomialRingsExistsPred102 (⊤ : M.Sub ι) = T.o.pow ι :=
  (b.pure ⊤).1.abs_le_lem_12 card_eq_zero_lem_52.1 (b.pure ⊤).1.2.1 (by rw [card_eq_zero_lem_52.2, (b.pure ⊤).2, ConvexMeasureNs826.card_eq_lem_38, hm, mul_one])
theorem matrix_eq_lem_1346 : b.IsPolynomialRingsExistsPred102 (⊥ : M.Sub ι) = ⊥ :=
  (convex_measure_eq_zero_lem_876.1.abs_le_lem_12 (b.pure ⊥).1 bot_le (by rw [convex_measure_eq_zero_lem_876.2, (b.pure ⊥).2, ConvexMeasureNs826.convex_measure_eq_zero_lem_754])).symm
theorem matrix_eq_lem_1782 (S S' : M.Sub ι) : b.IsPolynomialRingsExistsPred102 (S ⊓ S') = b.IsPolynomialRingsExistsPred102 S ⊓ b.IsPolynomialRingsExistsPred102 S' := by
  classical
  simpa only [matrix_inj_exists_lem_8, matrix_eq_lem_2506] using b.comap 1 S S'
private theorem convex_measure_eq_of_matrix_lem_88 (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.IsPolynomialRingsExistsPred102 (S.map (matrixMatrixDef_262 ℚ t)) = T.IsAbsExistsPred10 ((b.IsPolynomialRingsExistsPred102 S).map t) := by
  have hS := (b.pure S).1
  refine ((tendsto_le_lem_8 (T.matrix_mem_fld_2 t _ hS.1) (core_arithmetic_le_of_matrix_lem_12 t hS.2.1)).1.abs_le_lem_12 (b.pure _).1
    (convex_measure_le_lem_1360 (T.matrix_mem_fld_2 t _ hS.1) (b.pure _).1 (b.map t S)) (le_of_eq ?_)).symm
  have h := core_arithmetic_eq_of_matrix_lem_718 hS t
  rw [← b.matrix_eq_lem_1346, ← b.comap, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ t) S]
theorem convex_measure_eq_lem_2892 (S S' : M.Sub ι) : b.IsPolynomialRingsExistsPred102 (S ⊔ S') = T.IsAbsExistsPred10 (b.IsPolynomialRingsExistsPred102 S ⊔ b.IsPolynomialRingsExistsPred102 S') := by
  have hS := (b.pure S).1
  have hS' := (b.pure S').1
  have mem := (T.C ι).sup_mem hS.1 hS'.1
  refine ((tendsto_le_lem_8 mem (sup_le hS.2.1 hS'.2.1)).1.abs_le_lem_12 (b.pure _).1
    (convex_measure_le_lem_1360 mem (b.pure _).1 (b.IsPolynomialRingsExistsPred102.mono.le_map_sup S S')) (le_of_eq ?_)).symm
  have h := convex_measure_eq_lem_5210 hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [matrix_le_lem_184 hS, matrix_le_lem_184 hS', matrix_le_lem_184 (hS.convex_measure_prop_lem_8 hS'), ← b.matrix_eq_lem_1782, (b.pure _).2, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [ConvexMeasureNs826.convex_measure_eq_lem_6674 S S']
theorem convex_measure_le_lem_4302 (S S' : M.Sub ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (b.IsPolynomialRingsExistsPred102 S) (T.coreArithmeticDef_804 φ (b.IsPolynomialRingsExistsPred102 S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  refine ((b.pure S).1.convex_measure_le_lem_4302 (b.pure S').1 hφ).trans_eq ?_
  rw [← b.matrix_eq_lem_1782, (b.pure _).2, (b.pure _).2, ← ConvexMeasureNs826.core_arithmetic_le_lem_3296 inf_le_left, ENNReal.ofReal_mul hφ,
    ENNReal.ofReal_toReal (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _), M.prop_fld_2318]

section ConvexMeasureNs1594
variable {Γ : Type} [Group Γ] (a : CoreArithmeticNs170.ConvexMeasureNs1594 Γ M.toCoreArithmeticNs170) (a' : T.ConvexMeasureNs1594 Γ) (g : Γ)

private theorem convex_measure_eq_lem_6556 (hm : M.mass_2 = 1) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, a'.app g (b.IsPolynomialRingsExistsPred102 U) = b.IsPolynomialRingsExistsPred102 ((a.hom g).app Unit U)) {S : M.Sub ι} (hS : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) :
    a'.app g (b.IsPolynomialRingsExistsPred102 S) = b.IsPolynomialRingsExistsPred102 ((a.hom g).app ι S) := by
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968, b.matrix_eq_lem_1346, a'.IsWittSubspaceLePred2]
  | inf _ _ e e' => rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646, b.matrix_eq_lem_1782, b.matrix_eq_lem_1782, a'.convex_measure_prop_lem_8 g (b.pure _).1.1 (b.pure _).1.1, e, e']
  | @sup _ _ A B _ _ e e' =>
    have hA := (b.pure A).1
    have hB := (b.pure B).1
    rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1716, b.convex_measure_eq_lem_2892, b.convex_measure_eq_lem_2892,
      a'.IsAbsExistsPred10 g ((T.C _).sup_mem hA.1 hB.1) (sup_le hA.2.1 hB.2.1), a'.sup g _ hA.1 _ hB.1, e, e']
  | @map _ _ _ _ t A _ e =>
    have hA := (b.pure A).1
    obtain ⟨c, t, hc, rfl⟩ := matrix_exists_lem_248 t
    rw [matrix_linear_eq_of_matrix_lem_842 hc, CoreArithmeticNs170.Hom.core_arithmetic_eq_lem_4674, b.convex_measure_eq_of_matrix_lem_88, b.convex_measure_eq_of_matrix_lem_88,
      a'.IsAbsExistsPred10 g (T.matrix_mem_fld_2 t _ hA.1) (core_arithmetic_le_of_matrix_lem_12 t hA.2.1), a'.map g t _ hA.1, e]
  | @comap _ _ _ _ t B _ e =>
    obtain ⟨c, t, hc, rfl⟩ := matrix_exists_lem_248 t
    rw [matrix_linear_eq_of_matrix_lem_1384 hc, CoreArithmeticNs170.Hom.matrix_fld_26, ← top_inf_eq (B.tensorLiouvilleDef_10 _),
      ← top_inf_eq (((a.hom g).app _ B).tensorLiouvilleDef_10 _), b.comap, b.comap, b.core_arithmetic_eq_lem_14748 hm,
      a'.convex_measure_prop_of_matrix_lem_4 g t _ convex_measure_le_lem_3976 _ (b.pure B).1.1, a'.o, e]
end ConvexMeasureNs1594

theorem convex_measure_prop_lem_1384 (hm : M.mass_2 = 1) {Γ : Type} [Group Γ] (a : CoreArithmeticNs170.ConvexMeasureNs1594 Γ M.toCoreArithmeticNs170)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((a.hom g).app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S) (a' : T.ConvexMeasureNs1594 Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.ConvexMeasureGenNs 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.IsPolynomialRingsExistsPred102 U) = b.IsPolynomialRingsExistsPred102 ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.IsPolynomialRingsExistsPred102 S) = b.IsPolynomialRingsExistsPred102 ((a.hom g).app ι S) := by
  let f : M.Sub ι → CoreArithmeticStruct246 T ι := fun S => ⟨a'.app g (b.IsPolynomialRingsExistsPred102 S), (a'.convex_measure_le_lem_18 g (b.pure S).1).1⟩
  let f' : M.Sub ι → CoreArithmeticStruct246 T ι := fun S => ⟨b.IsPolynomialRingsExistsPred102 ((a.hom g).app ι S), (b.pure _).1⟩
  have hf : Monotone f := fun A B le => (a'.val_iff_lem g (b.pure A).1.1 (b.pure B).1.1).2 (b.IsPolynomialRingsExistsPred102.mono le)
  have hf' : Monotone f' := fun A B le => b.IsPolynomialRingsExistsPred102.mono ((a.hom g).mono le)
  exact congrArg Subtype.val (ConvexMeasureNs2062.core_arithmetic_eq_lem_12112 (s := {B | CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι B}) (f := f) (g := f')
    (Set.eq_univ_iff_forall.1 (gen ι))
    (ConvexMeasureNs2062.core_arithmetic_le_of_matrix_lem_52 hf fun A => (a'.convex_measure_le_lem_18 g (b.pure A).1).2.trans (b.pure A).2)
    (ConvexMeasureNs2062.core_arithmetic_le_of_matrix_lem_52 hf' fun A => (b.pure _).2.trans (ha g ι A))
    (fun B hB => Subtype.ext (b.convex_measure_eq_lem_6556 a a' g hm (h g) hB)) S)
end ConvexMeasureNs1244

end PlacedTensorLiouville
