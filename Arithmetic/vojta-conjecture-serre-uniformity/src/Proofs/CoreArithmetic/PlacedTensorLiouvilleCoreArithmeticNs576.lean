module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSub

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

theorem abs_iff_lem_208 (𝒰 : Set (M.Sub Unit)) : CoreArithmeticNs576 fun ι _ => {A | ConvexMeasureNs104 𝒰 ι A} :=
  ⟨fun ι _ => .bot ι, .inf, .sup, fun t _ => .map t, fun t _ => .comap t⟩

namespace CoreArithmeticNs576
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem mvpoly_poly_weighted_homog_iff_lem (A : M.Sub ι) : (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩⟩

variable (h : CoreArithmeticNs576 C)
include h

theorem matrix_linear_eq_lem_9056 : SubmoduleStruct54 R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := (mvpoly_poly_weighted_homog_iff_lem ⊥).2 (h.bot ι)
  inf_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (mvpoly_poly_weighted_homog_iff_lem (⟨A, a⟩ ⊓ ⟨B, b⟩)).2 (h.inf ha hb)
  sup_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (mvpoly_poly_weighted_homog_iff_lem (⟨A, a⟩ ⊔ ⟨B, b⟩)).2 (h.sup ha hb)
  map_mem := fun t A ⟨a, ha⟩ => (mvpoly_poly_weighted_homog_iff_lem (Sub.map t ⟨A, a⟩)).2 (h.map t ha)
  polynomial_rings_mem_lem_380 := fun t A ⟨a, ha⟩ => (mvpoly_poly_weighted_homog_iff_lem (Sub.tensorLiouvilleDef_10 t ⟨A, a⟩)).2 (h.comap t ha)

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

theorem core_arithmetic_mem_lem_28 : Set.range (h.IsTensorLiouvilleEqPred10.app ι) = C ι :=
  Set.ext fun A => ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (mvpoly_poly_weighted_homog_iff_lem A).2 hA⟩, rfl⟩⟩

theorem abs_mem_lem_276 {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : ConvexMeasureNs104 𝒰 ι A) : A ∈ C ι := by
  induction hA with
  | gen a => exact hU a
  | bot => exact h.bot _
  | inf _ _ a b => exact h.inf a b
  | sup _ _ a b => exact h.sup a b
  | map t _ a => exact h.map t a
  | comap t _ a => exact h.comap t a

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
  bot ι _ := ⟨⊥, .bot ι, φ.matrix_linear_eq_lem_9968⟩
  inf := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.inf b, e ▸ e' ▸ φ.matrix_linear_eq_lem_1646 A B⟩
  sup := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.sup b, e ▸ e' ▸ φ.matrix_linear_eq_lem_1716 A B⟩
  map := fun t _ ⟨A, a, e⟩ => ⟨_, a.map t, e ▸ φ.core_arithmetic_eq_lem_4674 t A⟩
  comap := fun t _ ⟨A, a, e⟩ => ⟨_, a.comap t, e ▸ φ.matrix_fld_26 t A⟩

theorem Hom.core_arithmetic_le_of_prime_lem_10 (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : ConvexMeasureNs104 𝒰 ι B) :
    ∃ A, ConvexMeasureNs104 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.abs_exists_lem_62 𝒱).abs_mem_lem_276 (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end CoreArithmeticNs170

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem core_arithmetic_eq_lem_15694 (h : CoreArithmeticNs170.CoreArithmeticNs576 C) : CoreArithmeticNs170.CoreArithmeticNs576 fun ι _ => ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (L := M.Sub ι) (C ι) where
  bot ι _ := ConvexMeasureNs2062.convex_measure_subset_lem_38 _ (h.bot ι)
  inf a b := ConvexMeasureNs2062.convex_measure_eq_lem_2614 (fun _ a _ b => h.inf a b) a b
  sup a b := ConvexMeasureNs2062.convex_measure_eq_lem_7398 (fun _ a _ b => h.sup a b) a b
  map t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.map t, h.map t hB, (matrix_le_lem_242 t A B).trans_lt d⟩
  comap t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.tensorLiouvilleDef_10 t, h.comap t hB, (convex_measure_le_of_matrix_lem_14 t A B).trans_lt d⟩

theorem core_arithmetic_eq_lem_15994 (h : CoreArithmeticNs170.CoreArithmeticNs576 C) :
    ConvexMeasureStruct74 h.matrix_linear_ne_zero_lem_22 fun A B => M.rel (h.IsTensorLiouvilleEqPred10.app _ A) (h.IsTensorLiouvilleEqPred10.app _ B) where
  convex_measure_eq_zero_lem_766 l := M.convex_measure_eq_zero_lem_766 (h.IsTensorLiouvilleEqPred10.mono l)
  prop_fld_2318 A B := by rw [h.IsTensorLiouvilleEqPred10.matrix_linear_eq_lem_1646, M.prop_fld_2318]
  rel_add l l' := M.rel_add (h.IsTensorLiouvilleEqPred10.mono l) (h.IsTensorLiouvilleEqPred10.mono l')
  rel_map t A B := by rw [h.IsTensorLiouvilleEqPred10.matrix_linear_eq_lem_1716, h.IsTensorLiouvilleEqPred10.core_arithmetic_eq_lem_4674, h.IsTensorLiouvilleEqPred10.matrix_fld_26, M.rel_map]

theorem core_arithmetic_mem_of_tendsto_lem {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ ConvexMeasureNs2062.core_arithmetic_eq_lem_154 s := fun ε hε => by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨A n, hA n, ?_⟩
  rw [convex_measure_eq_lem_6992, convex_measure_eq_lem_6992, ← ENNReal.ofReal_add (ConvexMeasureNs2062.convex_measure_le_lem_3808 ..) (ConvexMeasureNs2062.convex_measure_le_lem_3808 ..),
    ENNReal.ofReal_lt_ofReal_iff hε] at hn
  rwa [ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs2062.convex_measure_le_lem_906]

theorem core_arithmetic_eq_lem_3664 (h : CoreArithmeticNs170.CoreArithmeticNs576 C) (hc : ∀ ι [Fintype ι], ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (L := M.Sub ι) (C ι) ⊆ C ι) : ConvexMeasureStruct120
    (CoreArithmeticNs3730.convexMeasureDef_16 h.matrix_linear_ne_zero_lem_22 (fun A B => M.rel (h.IsTensorLiouvilleEqPred10.app _ A) (h.IsTensorLiouvilleEqPred10.app _ B)) (core_arithmetic_eq_lem_15994 h)) where
  strict e := M.strict e
  complete := CoreArithmeticNs3730.core_arithmetic_prop_of_tendsto_lem_18 fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.tendsto_eq_lem_416 (fun n => h.IsTensorLiouvilleEqPred10.app ι (A n)) hA
    obtain ⟨B', rfl⟩ := h.core_arithmetic_mem_lem_28.ge (hc ι (core_arithmetic_mem_of_tendsto_lem (fun n => h.core_arithmetic_mem_lem_28.le ⟨A n, rfl⟩) hB))
    exact ⟨B', hB⟩
  fin := M.fin
end ConvexMeasureNs826

end PlacedTensorLiouville
