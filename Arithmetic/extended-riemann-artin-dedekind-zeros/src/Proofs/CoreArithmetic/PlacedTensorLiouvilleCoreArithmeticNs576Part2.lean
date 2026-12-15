module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R] {M N : CoreArithmeticNs170.{u} R} {ι : Type} [hι : Fintype ι]

structure CoreArithmeticNs576 (C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ C ι
  inf : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊓ B ∈ C ι
  sup : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊔ B ∈ C ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ C ι → A.map t ∈ C κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ C κ → B.tensorLiouvilleDef_10 t ∈ C ι

theorem abs_iff_lem_208 (𝒰 : Set (M.Sub Unit)) : CoreArithmeticNs576 fun ι _ => {A | ConvexMeasureNs104 𝒰 ι A} where
  bot ι _ := ConvexMeasureNs104.bot ι
  inf a b := a.inf b
  sup a b := a.sup b
  map t _ a := a.map t
  comap t _ b := b.comap t

namespace CoreArithmeticNs576
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem mvpoly_poly_weighted_homog_iff_lem (A : M.Sub ι) :
    (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι := by
  refine ⟨fun ⟨_, H⟩ => H, fun hA => ⟨A.2, fun {inst} => ?_⟩⟩
  cases Subsingleton.elim inst hι
  exact hA

variable (h : CoreArithmeticNs576 C)
include h

theorem matrix_linear_eq_lem_9056 :
    SubmoduleStruct54 R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := ⟨M.bot_mem ι, fun {_} => h.bot ι⟩
  inf_mem := fun ⟨ha, h_disjoint_hyp_4⟩ ⟨hb, MatrixLinearNs796⟩ => ⟨M.inf_mem ha hb, fun {_} => h.inf h_disjoint_hyp_4 MatrixLinearNs796⟩
  sup_mem := fun ⟨ha, h_disjoint_hyp_4⟩ ⟨hb, MatrixLinearNs796⟩ =>
    ⟨M.sup_mem ha hb, fun {_} => by convert h.sup h_disjoint_hyp_4 MatrixLinearNs796⟩
  map_mem t := fun ⟨ha, h_disjoint_hyp_4⟩ => ⟨M.map_mem t ha, fun {_} => h.map t h_disjoint_hyp_4⟩
  polynomial_rings_mem_lem_380 := by
    rintro ι κ i₁ _ t B ⟨hb, MatrixLinearNs796⟩
    refine ⟨M.polynomial_rings_mem_lem_380 t hb, fun {i₂} => ?_⟩
    cases Subsingleton.elim i₁ i₂
    exact h.comap t MatrixLinearNs796

def matrix_linear_ne_zero_lem_22 : CoreArithmeticNs170.{u} R :=
  CoreArithmeticNs170.convexMeasureDef_16 M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι}) h.matrix_linear_eq_lem_9056

def IsTensorLiouvilleEqPred10 : h.matrix_linear_ne_zero_lem_22.Hom M where
  app _ _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  core_arithmetic_eq_lem_4674 _ _ := rfl
  matrix_fld_26 _ _ := rfl

theorem core_arithmetic_mem_lem_28 : Set.range (h.IsTensorLiouvilleEqPred10.app ι) = C ι := by
  ext A
  exact ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (mvpoly_poly_weighted_homog_iff_lem A).2 hA⟩, rfl⟩⟩

theorem abs_mem_lem_276 {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : ConvexMeasureNs104 𝒰 ι A) :
    A ∈ C ι := by
  induction hA with
  | gen hV => exact hU hV
  | bot ι => exact h.bot ι
  | inf _ _ ha hb => exact h.inf ha hb
  | sup _ _ ha hb => exact h.sup ha hb
  | map t _ ha => exact h.map t ha
  | comap t _ hb => exact h.comap t hb

def lift (φ : N.Hom M) (hφ : ∀ ι [Fintype ι] A, φ.app ι A ∈ C ι) : N.Hom h.matrix_linear_ne_zero_lem_22 where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, (mvpoly_poly_weighted_homog_iff_lem _).2 (hφ ι A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.matrix_linear_eq_lem_1716 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.matrix_linear_eq_lem_1646 A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.matrix_linear_eq_lem_13016 (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.matrix_linear_eq_lem_9968 (ι := ι)) :) }
  core_arithmetic_eq_lem_4674 t A := Subtype.ext (congrArg Subtype.val (φ.core_arithmetic_eq_lem_4674 t A) :)
  matrix_fld_26 t A := Subtype.ext (congrArg Subtype.val (φ.matrix_fld_26 t A) :)
end CoreArithmeticNs576

theorem Hom.abs_exists_lem_62 (φ : M.Hom N) (𝒱 : Set (M.Sub Unit)) :
    CoreArithmeticNs576 fun ι _ => {B | ∃ A, ConvexMeasureNs104 𝒱 ι A ∧ φ.app ι A = B} where
  bot ι _ := ⟨⊥, ConvexMeasureNs104.bot ι, φ.matrix_linear_eq_lem_9968⟩
  inf := fun ⟨A, hA, e⟩ ⟨B, hB, e'⟩ => ⟨A ⊓ B, hA.inf hB, by rw [φ.matrix_linear_eq_lem_1646, e, e']⟩
  sup := fun ⟨A, hA, e⟩ ⟨B, hB, e'⟩ => ⟨A ⊔ B, hA.sup hB, by rw [φ.matrix_linear_eq_lem_1716, e, e']⟩
  map t := fun ⟨A, hA, e⟩ => ⟨A.map t, hA.map t, by rw [φ.core_arithmetic_eq_lem_4674, e]⟩
  comap t := fun ⟨B, hB, e⟩ => ⟨B.tensorLiouvilleDef_10 t, hB.comap t, by rw [φ.matrix_fld_26, e]⟩

theorem Hom.core_arithmetic_le_of_prime_lem_10 (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : ConvexMeasureNs104 𝒰 ι B) :
    ∃ A, ConvexMeasureNs104 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.abs_exists_lem_62 𝒱).abs_mem_lem_276 (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end CoreArithmeticNs170

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem core_arithmetic_eq_lem_15694 (h : CoreArithmeticNs170.CoreArithmeticNs576 C) :
    CoreArithmeticNs170.CoreArithmeticNs576 fun ι _ => ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (L := M.Sub ι) (C ι) where
  bot ι _ := ConvexMeasureNs2062.convex_measure_subset_lem_38 _ (h.bot ι)
  inf {ι} _ {_ _} hA hB := ConvexMeasureNs2062.convex_measure_eq_lem_2614 (L := M.Sub ι) (fun _ ha _ hb => h.inf ha hb) hA hB
  sup {ι} _ {_ _} hA hB := ConvexMeasureNs2062.convex_measure_eq_lem_7398 (L := M.Sub ι) (fun _ ha _ hb => h.sup ha hb) hA hB
  map t A hA ε hε :=
    have ⟨B, hB, hAB⟩ := hA ε hε
    ⟨B.map t, h.map t hB, (matrix_le_lem_242 t A B).trans_lt hAB⟩
  comap t A hA ε hε :=
    have ⟨B, hB, hAB⟩ := hA ε hε
    ⟨B.tensorLiouvilleDef_10 t, h.comap t hB, (convex_measure_le_of_matrix_lem_14 t A B).trans_lt hAB⟩

theorem core_arithmetic_eq_lem_15994 (h : CoreArithmeticNs170.CoreArithmeticNs576 C) :
    ConvexMeasureStruct74 h.matrix_linear_ne_zero_lem_22 fun A B => M.rel (h.IsTensorLiouvilleEqPred10.app _ A) (h.IsTensorLiouvilleEqPred10.app _ B) where
  convex_measure_eq_zero_lem_766 hAB := M.convex_measure_eq_zero_lem_766 (h.IsTensorLiouvilleEqPred10.mono hAB)
  prop_fld_2318 A B := (h.IsTensorLiouvilleEqPred10.matrix_linear_eq_lem_1646 A B).symm ▸ M.prop_fld_2318 _ _
  rel_add hCB hBA := M.rel_add (h.IsTensorLiouvilleEqPred10.mono hCB) (h.IsTensorLiouvilleEqPred10.mono hBA)
  rel_map t A B := by rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1716, h.IsTensorLiouvilleEqPred10.core_arithmetic_eq_lem_4674, h.IsTensorLiouvilleEqPred10.matrix_fld_26]; exact M.rel_map t _ _

theorem core_arithmetic_mem_of_tendsto_lem {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ ConvexMeasureNs2062.core_arithmetic_eq_lem_154 s := by
  intro ε hε
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  obtain ⟨n, hn⟩ := (h'.eventually (gt_mem_nhds (by simpa using hε))).exists
  refine ⟨A n, hA n, ?_⟩
  simpa [ENNReal.toReal_add, core_arithmetic_ne_of_matrix_lem, core_arithmetic_eq_lem_10086, ConvexMeasureNs2062.convex_measure_le_lem_906, add_comm] using hn

theorem core_arithmetic_eq_lem_3664 (h : CoreArithmeticNs170.CoreArithmeticNs576 C)
    (hc : ∀ ι [Fintype ι], ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (L := M.Sub ι) (C ι) ⊆ C ι) : ConvexMeasureStruct120
    (CoreArithmeticNs3730.convexMeasureDef_16 h.matrix_linear_ne_zero_lem_22 (fun A B => M.rel (h.IsTensorLiouvilleEqPred10.app _ A) (h.IsTensorLiouvilleEqPred10.app _ B)) (core_arithmetic_eq_lem_15994 h)) where
  strict hAB := M.strict hAB
  fin := core_arithmetic_ne_of_matrix_lem _ _
  complete :=
    { up := by
        intro ι _ A hA hb
        have ⟨B, h0, hlim⟩ :=
          M.complete.up (fun n => h.IsTensorLiouvilleEqPred10.app ι (A n)) (fun _ _ hmn => h.IsTensorLiouvilleEqPred10.mono (hA hmn)) hb
        exact ⟨⟨B.1, (CoreArithmeticNs170.CoreArithmeticNs576.mvpoly_poly_weighted_homog_iff_lem B).2 <| hc ι <| core_arithmetic_mem_of_tendsto_lem
          (A := (h.IsTensorLiouvilleEqPred10.app ι <| A ·)) (fun n => (A n).2.2)
          (by simpa only [h0, zero_add] using hlim)⟩, h0, hlim⟩
      down := by
        intro ι _ A hA hb
        have ⟨B, h0, hlim⟩ :=
          M.complete.down (fun n => h.IsTensorLiouvilleEqPred10.app ι (A n)) (fun _ _ hmn => h.IsTensorLiouvilleEqPred10.mono (hA hmn)) hb
        exact ⟨⟨B.1, (CoreArithmeticNs170.CoreArithmeticNs576.mvpoly_poly_weighted_homog_iff_lem B).2 <| hc ι <| core_arithmetic_mem_of_tendsto_lem
          (A := (h.IsTensorLiouvilleEqPred10.app ι <| A ·)) (fun n => (A n).2.2)
          (by simpa only [h0, add_zero] using hlim)⟩, h0, hlim⟩ }
end ConvexMeasureNs826

end PlacedTensorLiouville
