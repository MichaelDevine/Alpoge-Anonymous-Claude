module

public import Proofs.CoreArithmetic.CoreArithmeticNs786CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs786PPConvexMeasureEq

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs786
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
universe u
variable {R : Type} [CommRing R] {N : ConvexMeasureNs1682.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N) in
def ArtinGaloisStruct12 (q : ℕ) : N.toCoreArithmeticNs170.Sub Unit := N.convexMeasureDef_204 q Unit

theorem core_arithmetic_eq_lem_822 : Antitone (ArtinGaloisStruct12 N) := fun _ _ h => core_arithmetic_eq_lem_3852 (Nat.cast_le.2 h)

@[simp] theorem core_arithmetic_eq_lem_24300 (q : ℕ) : (ArtinGaloisStruct12 N q).pow ι = N.convexMeasureDef_204 q ι := core_arithmetic_eq_lem_2274 q

def ConvexMeasureNs6 (B : N.toCoreArithmeticNs170.Sub ι) : Prop := Tendsto (fun q : ℕ => N.rel (N.convexMeasureDef_204 q ι) B) atTop (𝓝 0)

theorem matrix_eq_lem_1252 (h : N.ArtinGaloisNs2378) {B : N.toCoreArithmeticNs170.Sub ι} (hB : B ∈ N.L ι) : ConvexMeasureNs6 B :=
  CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_prop_of_tendsto_lem_26 ((h.tails B hB).comp tendsto_natCast_atTop_atTop) (.of_forall fun _ => le_add_self)

theorem ConvexMeasureNs6.tensorLiouvilleDef_10 {B : N.toCoreArithmeticNs170.Sub κ} (hB : ConvexMeasureNs6 B) (t : Matrix κ ι R) : ConvexMeasureNs6 (B.tensorLiouvilleDef_10 t) :=
  CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_prop_of_tendsto_lem_26 hB (.of_forall fun q => by
    rw [← N.matrix_linear_eq_of_matrix_lem_10]
    exact N.convex_measure_le_lem_2076 (core_arithmetic_le_of_matrix_lem_64 t q) B)

theorem ConvexMeasureNs6.sum_ne_zero_of_abs_lem {B : N.toCoreArithmeticNs170.Sub ι} (hB : ConvexMeasureNs6 B) : N.MatrixLinearExpansionNs atTop (fun q : ℕ => B ⊔ N.convexMeasureDef_204 q ι) fun _ => B :=
  (CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_le_lem_78 (.of_forall fun _ => le_rfl)).matrix_card_le_lem_2 hB

variable (r : CoreArithmeticNs42 N.toCoreArithmeticNs3730 (ArtinGaloisStruct12 N)) {A B : N.toCoreArithmeticNs170.Sub ι} {C : N.toCoreArithmeticNs170.Sub κ}

def IsCoreArithmeticEqPred10 (A : N.toCoreArithmeticNs170.Sub ι) : r.N.toCoreArithmeticNs170.Sub ι := r.lim fun _ => A

theorem core_arithmetic_eq_lem_15786 : IsCoreArithmeticEqPred10 r (⊥ : N.toCoreArithmeticNs170.Sub ι) = ⊥ := r.bot ι

theorem matrix_eq_lem_2882 (A B : N.toCoreArithmeticNs170.Sub ι) : IsCoreArithmeticEqPred10 r (A ⊔ B) = IsCoreArithmeticEqPred10 r A ⊔ IsCoreArithmeticEqPred10 r B := r.sup antitone_const antitone_const

theorem core_arithmetic_le_of_matrix_lem_76 (t : Matrix κ ι R) (A : N.toCoreArithmeticNs170.Sub ι) : IsCoreArithmeticEqPred10 r (A.map t) = (IsCoreArithmeticEqPred10 r A).map t := r.map t antitone_const

theorem core_arithmetic_le_lem_3348 (h : A ≤ B) : IsCoreArithmeticEqPred10 r A ≤ IsCoreArithmeticEqPred10 r B := r.mono antitone_const antitone_const fun _ => h

theorem core_arithmetic_eq_lem_4720 (U : N.toCoreArithmeticNs170.Sub Unit) : IsCoreArithmeticEqPred10 r (U.pow ι) = (IsCoreArithmeticEqPred10 r U).pow ι := by
  rw [convex_measure_eq_lem_2866, convex_measure_eq_lem_2866, Finset.apply_sup_eq_sup_comp (IsCoreArithmeticEqPred10 r) (matrix_eq_lem_2882 r) (core_arithmetic_eq_lem_15786 r)]
  exact Finset.sup_congr rfl fun j _ => core_arithmetic_le_of_matrix_lem_76 r _ U

theorem core_arithmetic_eq_lem_8914 (A : N.toCoreArithmeticNs170.Sub ι) (C : N.toCoreArithmeticNs170.Sub κ) : IsCoreArithmeticEqPred10 r (A.convex_measure_eq_lem_4092 C) = (IsCoreArithmeticEqPred10 r A).convex_measure_eq_lem_4092 (IsCoreArithmeticEqPred10 r C) := by
  classical
  rw [matrix_eq_lem_1318, matrix_eq_lem_1318, matrix_eq_lem_2882, core_arithmetic_le_of_matrix_lem_76, core_arithmetic_le_of_matrix_lem_76]

theorem core_arithmetic_eq_lem_1824 (A : N.toCoreArithmeticNs170.Sub ι) : MatrixLinearNs1514 (ArtinGaloisStruct12 N) fun q => A ⊔ (ArtinGaloisStruct12 N q).pow ι :=
  matrix_linear_eq_lem_7570 core_arithmetic_eq_lem_822 antitone_const

theorem core_arithmetic_eq_lem_21230 (A : N.toCoreArithmeticNs170.Sub ι) : IsCoreArithmeticEqPred10 r A = r.lim fun q => A ⊔ (ArtinGaloisStruct12 N q).pow ι :=
  (r.core_arithmetic_eq_lem_23708 core_arithmetic_eq_lem_822 antitone_const).symm

theorem core_arithmetic_eq_lem_25196 (A : N.toCoreArithmeticNs170.Sub ι) (hB : ConvexMeasureNs6 B) : r.N.rel (IsCoreArithmeticEqPred10 r A) (IsCoreArithmeticEqPred10 r B) = N.rel A B := by
  rw [IsCoreArithmeticEqPred10, IsCoreArithmeticEqPred10, r.rel antitone_const antitone_const, mvpolyPolySuppDef]
  simp only [iInf_const, core_arithmetic_eq_lem_24300]
  refine le_antisymm (iSup_le fun q => N.convex_measure_le_lem_3936 A le_sup_left) ?_
  have lim := Tendsto.const_add (⨆ q : ℕ, N.rel A (B ⊔ N.convexMeasureDef_204 q ι)) hB.sum_ne_zero_of_abs_lem
  rw [add_zero] at lim
  exact ge_of_tendsto' lim fun q => (N.convex_measure_le_lem_2974 A (B ⊔ N.convexMeasureDef_204 q ι) B).trans
    (add_le_add (le_iSup (fun q : ℕ => N.rel A (B ⊔ N.convexMeasureDef_204 q ι)) q) le_rfl)

theorem core_arithmetic_iff_lem_732 (hB : ConvexMeasureNs6 B) : IsCoreArithmeticEqPred10 r A ≤ IsCoreArithmeticEqPred10 r B ↔ A ≤ B :=
  ⟨fun h => N.strict ((core_arithmetic_eq_lem_25196 r A hB).symm.trans (r.N.convex_measure_eq_zero_lem_766 h)), core_arithmetic_le_lem_3348 r⟩

theorem matrix_eq_lem_2942 (hA : ConvexMeasureNs6 A) (hB : ConvexMeasureNs6 B) : IsCoreArithmeticEqPred10 r (A ⊓ B) = IsCoreArithmeticEqPred10 r A ⊓ IsCoreArithmeticEqPred10 r B := by
  refine le_antisymm (le_inf (core_arithmetic_le_lem_3348 r inf_le_left) (core_arithmetic_le_lem_3348 r inf_le_right)) ?_
  rw [core_arithmetic_eq_lem_21230 r A, core_arithmetic_eq_lem_21230 r B, ← r.inf (core_arithmetic_eq_lem_1824 A) (core_arithmetic_eq_lem_1824 B)]
  refine r.core_arithmetic_prop_of_tendsto_lem ((core_arithmetic_eq_lem_1824 A).convex_measure_prop_lem_8 (core_arithmetic_eq_lem_1824 B)).anti antitone_const fun q => ?_
  simp only [core_arithmetic_eq_lem_24300]
  exact (hA.sum_ne_zero_of_abs_lem.convex_measure_prop_lem_8 hB.sum_ne_zero_of_abs_lem).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_sup_left)

theorem matrix_eq_lem_2612 (t : Matrix κ ι R) (hC : ConvexMeasureNs6 C) : IsCoreArithmeticEqPred10 r (C.tensorLiouvilleDef_10 t) = (IsCoreArithmeticEqPred10 r C).tensorLiouvilleDef_10 t := by
  refine le_antisymm (matrix_iff_lem_18.1 ((core_arithmetic_le_of_matrix_lem_76 r t _).ge.trans (core_arithmetic_le_lem_3348 r (matrix_le_lem_4 t C)))) ?_
  rw [core_arithmetic_eq_lem_21230 r C, ← r.comap t (core_arithmetic_eq_lem_1824 C)]
  refine r.core_arithmetic_prop_of_tendsto_lem ((core_arithmetic_eq_lem_1824 C).tensorLiouvilleDef_10 t).anti antitone_const fun q => ?_
  simp only [core_arithmetic_eq_lem_24300]
  exact CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_prop_of_tendsto_lem_26 hC.sum_ne_zero_of_abs_lem
    (.of_forall fun _ => (N.convex_measure_le_lem_3936 _ le_sup_left).trans (N.matrix_linear_le_of_matrix_lem_42 t _ _))

variable (h : N.ArtinGaloisNs2378)
include h

theorem core_arithmetic_eq_of_matrix_lem_512 (t : Matrix κ ι R) (hA : A ∈ N.L ι) (hC : C ∈ N.L κ) :
    IsCoreArithmeticEqPred10 r (A ⊓ C.tensorLiouvilleDef_10 t) = IsCoreArithmeticEqPred10 r A ⊓ (IsCoreArithmeticEqPred10 r C).tensorLiouvilleDef_10 t := by
  rw [matrix_eq_lem_2942 r (matrix_eq_lem_1252 h hA) ((matrix_eq_lem_1252 h hC).tensorLiouvilleDef_10 t), matrix_eq_lem_2612 r t (matrix_eq_lem_1252 h hC)]

omit h in
theorem core_arithmetic_eq_lem_21336 : SupClosed (IsCoreArithmeticEqPred10 r '' (N.L ι : Set (N.toCoreArithmeticNs170.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).supClosed hA hB, matrix_eq_lem_2882 r A B⟩

theorem core_arithmetic_eq_lem_20774 : InfClosed (IsCoreArithmeticEqPred10 r '' (N.L ι : Set (N.toCoreArithmeticNs170.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).infClosed hA hB, matrix_eq_lem_2942 r (matrix_eq_lem_1252 h hA) (matrix_eq_lem_1252 h hB)⟩

def coreArithmeticDef_2772 (ι : Type) [Fintype ι] : Sublattice (r.N.toCoreArithmeticNs170.Sub ι) :=
  ⟨IsCoreArithmeticEqPred10 r '' (N.L ι : Set (N.toCoreArithmeticNs170.Sub ι)), core_arithmetic_eq_lem_21336 r, core_arithmetic_eq_lem_20774 r h⟩

theorem core_arithmetic_mem_lem_994 (hA : A ∈ N.L ι) : IsCoreArithmeticEqPred10 r A ∈ coreArithmeticDef_2772 r h ι := ⟨A, hA, rfl⟩

theorem core_arithmetic_eq_of_surj_lem_2 : Function.Surjective fun A : N.L ι => (⟨_, core_arithmetic_mem_lem_994 r h A.2⟩ : coreArithmeticDef_2772 r h ι) := by
  rintro ⟨_, A, hA, rfl⟩
  exact ⟨⟨A, hA⟩, rfl⟩

def surjDef_2 (ι : Type) [Fintype ι] : N.L ι ≃o coreArithmeticDef_2772 r h ι :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun A : N.L ι => (⟨_, core_arithmetic_mem_lem_994 r h A.2⟩ : coreArithmeticDef_2772 r h ι))
    fun _ B => core_arithmetic_iff_lem_732 r (matrix_eq_lem_1252 h B.2)) (core_arithmetic_eq_of_surj_lem_2 r h)

@[simp] theorem core_arithmetic_eq_lem_9566 (A : N.L ι) : (surjDef_2 r h ι A).1 = IsCoreArithmeticEqPred10 r A.1 := rfl

def coreArithmeticDef_716 (s : ℝ) (ι : Type) [Fintype ι] : coreArithmeticDef_2772 r h ι ≃o coreArithmeticDef_2772 r h ι :=
  ((surjDef_2 r h ι).symm.trans (N.shift s ι)).trans (surjDef_2 r h ι)

theorem core_arithmetic_eq_lem_10094 (s : ℝ) (A : N.L ι) : coreArithmeticDef_716 r h s ι (surjDef_2 r h ι A) = surjDef_2 r h ι (N.shift s ι A) := by
  simp only [coreArithmeticDef_716, OrderIso.trans_apply, OrderIso.symm_apply_apply]

theorem core_arithmetic_eq_lem_7684 (s : ℝ) {S : coreArithmeticDef_2772 r h ι} (A : N.L ι) (e : S.1 = IsCoreArithmeticEqPred10 r A.1) :
    (coreArithmeticDef_716 r h s ι S).1 = IsCoreArithmeticEqPred10 r (N.shift s ι A).1 := by
  rw [show S = surjDef_2 r h ι A from Subtype.ext e, core_arithmetic_eq_lem_10094, core_arithmetic_eq_lem_9566]

theorem core_arithmetic_mem_of_tendsto_lem_8 (S : ℕ → r.N.toCoreArithmeticNs170.Sub ι) (T : r.N.toCoreArithmeticNs170.Sub ι) (hS : ∀ n, S n ∈ coreArithmeticDef_2772 r h ι)
    (lim : Tendsto (fun n => r.N.rel (S n) T + r.N.rel T (S n)) atTop (𝓝 0)) : T ∈ coreArithmeticDef_2772 r h ι := by
  choose a ha e using hS
  have fwd : r.N.MatrixLinearExpansionNs atTop S fun _ => T := .core_arithmetic_prop_of_tendsto_lem_26 lim (.of_forall fun _ => le_self_add)
  have core_arithmetic_eq_lem_482 : r.N.MatrixLinearExpansionNs atTop (fun _ => T) S := .core_arithmetic_prop_of_tendsto_lem_26 lim (.of_forall fun _ => le_add_self)
  obtain ⟨b, hb⟩ := tendsto_eq_lem_416 (fun n => (⟨a n, ha n⟩ : N.L ι)) fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [← core_arithmetic_eq_lem_25196 r _ (matrix_eq_lem_1252 h (ha n)), ← core_arithmetic_eq_lem_25196 r _ (matrix_eq_lem_1252 h (ha m)), e, e, ← ENNReal.add_halves ε]
    refine lt_of_le_of_lt ?_ (ENNReal.add_lt_add (hk m hm) (hk n hn))
    refine (add_le_add (r.N.convex_measure_le_lem_2974 _ T _) (r.N.convex_measure_le_lem_2974 _ T _)).trans_eq ?_
    ac_rfl
  have polynomial_rings_prop_lem_2010 : r.N.MatrixLinearExpansionNs atTop S fun _ => IsCoreArithmeticEqPred10 r b.1 := .core_arithmetic_prop_of_tendsto_lem_26 hb (.of_forall fun n => by
    rw [← e, core_arithmetic_eq_lem_25196 r _ (matrix_eq_lem_1252 h b.2)]
    exact le_self_add)
  have h_step_hyp_59338 : r.N.MatrixLinearExpansionNs atTop (fun _ => IsCoreArithmeticEqPred10 r b.1) S := .core_arithmetic_prop_of_tendsto_lem_26 hb (.of_forall fun n => by
    rw [← e, core_arithmetic_eq_lem_25196 r _ (matrix_eq_lem_1252 h (ha n))]
    exact le_add_self)
  exact ⟨b.1, b.2, le_antisymm (r.N.core_arithmetic_le_lem_884 (h_step_hyp_59338.trans fwd)) (r.N.core_arithmetic_le_lem_884 (core_arithmetic_eq_lem_482.trans polynomial_rings_prop_lem_2010))⟩

def norm : ConvexMeasureNs1682.{u} R where
  toCoreArithmeticNs3872 := r.N
  o := IsCoreArithmeticEqPred10 r N.o
  L ι _ := coreArithmeticDef_2772 r h ι
  matrix_mem_lem_52 ι _ := ⟨_, N.matrix_mem_lem_52 ι, core_arithmetic_eq_lem_4720 r N.o⟩
  fin := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    rw [← core_arithmetic_eq_lem_4720, core_arithmetic_eq_lem_25196 r _ (matrix_eq_lem_1252 h hA), core_arithmetic_eq_lem_25196 r _ (matrix_eq_lem_1252 h (N.matrix_mem_lem_52 ι))]
    exact N.fin A hA
  core_arithmetic_prop_of_matrix_lem_134 t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.core_arithmetic_prop_of_matrix_lem_134 t A hA B hB, core_arithmetic_eq_of_matrix_lem_512 r h t hA hB⟩
  matrix_mem_fld t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.matrix_mem_fld t A hA B hB, by rw [matrix_eq_lem_2882, core_arithmetic_le_of_matrix_lem_76]⟩
  map_mem' t s primeSpectrumIdealPrimeDef := by
    constructor <;> rintro _ ⟨A, hA, rfl⟩
    exacts [⟨_, (N.map_mem' t s primeSpectrumIdealPrimeDef).1 A hA, core_arithmetic_le_of_matrix_lem_76 r t A⟩,
      ⟨_, (N.map_mem' t s primeSpectrumIdealPrimeDef).2 A hA, matrix_eq_lem_2612 r s (matrix_eq_lem_1252 h hA)⟩]
  prop_fld_1266 := by
    rintro ι κ _ _ _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.prop_fld_1266 A hA B hB, core_arithmetic_eq_lem_8914 r A B⟩
  closed := core_arithmetic_mem_of_tendsto_lem_8 r h
  shift s ι _ := coreArithmeticDef_716 r h s ι
  shift_add s t ι _ S := by
    obtain ⟨A, rfl⟩ := (surjDef_2 r h ι).surjective S
    rw [core_arithmetic_eq_lem_10094, core_arithmetic_eq_lem_10094, core_arithmetic_eq_lem_10094, N.shift_add]
  prop_fld_192 s ι _ S T := by
    obtain ⟨A, rfl⟩ := (surjDef_2 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (surjDef_2 r h ι).surjective T
    simp only [core_arithmetic_eq_lem_10094, core_arithmetic_eq_lem_9566]
    rw [core_arithmetic_eq_lem_25196 r _ (matrix_eq_lem_1252 h B.2), core_arithmetic_eq_lem_25196 r _ (matrix_eq_lem_1252 h (N.shift s ι B).2), N.prop_fld_192]
  prop_fld_1018 s ι _ hs := by
    rw [core_arithmetic_eq_lem_7684 r h s ⟨_, N.matrix_mem_lem_52 ι⟩ (core_arithmetic_eq_lem_4720 r N.o).symm, ← core_arithmetic_eq_lem_4720, core_arithmetic_eq_lem_25196 r _ (matrix_eq_lem_1252 h (N.matrix_mem_lem_52 ι))]
    exact ⟨core_arithmetic_le_lem_3348 r (N.prop_fld_1018 s ι hs).1, (N.prop_fld_1018 s ι hs).2⟩
  linear_recurrence_eq_lem_956 s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (surjDef_2 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (surjDef_2 r h κ).surjective T
    rw [core_arithmetic_eq_lem_7684 r h s ⟨_, N.matrix_mem_fld t A.1 A.2 B.1 B.2⟩ (by rw [matrix_eq_lem_2882, core_arithmetic_le_of_matrix_lem_76]; rfl), N.linear_recurrence_eq_lem_956,
      matrix_eq_lem_2882, core_arithmetic_le_of_matrix_lem_76, core_arithmetic_eq_lem_10094, core_arithmetic_eq_lem_10094, core_arithmetic_eq_lem_9566, core_arithmetic_eq_lem_9566]
  matrix_fld_4 s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (surjDef_2 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (surjDef_2 r h κ).surjective T
    rw [core_arithmetic_eq_lem_7684 r h s ⟨_, N.core_arithmetic_prop_of_matrix_lem_134 t A.1 A.2 B.1 B.2⟩ (core_arithmetic_eq_of_matrix_lem_512 r h t A.2 B.2).symm, N.matrix_fld_4,
      core_arithmetic_eq_of_matrix_lem_512 r h t (N.shift s ι A).2 (N.shift s κ B).2, core_arithmetic_eq_lem_10094, core_arithmetic_eq_lem_10094, core_arithmetic_eq_lem_9566, core_arithmetic_eq_lem_9566]
  matrix_fld s ι κ _ _ _ t t' h_ne_hyp_304 S := by
    obtain ⟨A, rfl⟩ := (surjDef_2 r h ι).surjective S
    rw [core_arithmetic_eq_lem_7684 r h s ⟨_, (N.map_mem' t t' h_ne_hyp_304).1 A.1 A.2⟩ (core_arithmetic_le_of_matrix_lem_76 r t A.1).symm,
      core_arithmetic_eq_lem_7684 r h s ⟨_, (N.map_mem' t t' h_ne_hyp_304).2 A.1 A.2⟩ (matrix_eq_lem_2612 r t' (matrix_eq_lem_1252 h A.2)).symm,
      (N.matrix_fld s t t' h_ne_hyp_304 A).1, (N.matrix_fld s t t' h_ne_hyp_304 A).2, core_arithmetic_le_of_matrix_lem_76,
      matrix_eq_lem_2612 r t' (matrix_eq_lem_1252 h (N.shift s ι A).2), core_arithmetic_eq_lem_10094, core_arithmetic_eq_lem_9566]
    exact ⟨rfl, rfl⟩
  prop_fld_314 s ι κ _ _ S T := by
    obtain ⟨A, rfl⟩ := (surjDef_2 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (surjDef_2 r h κ).surjective T
    rw [core_arithmetic_eq_lem_7684 r h s ⟨_, N.prop_fld_1266 A.1 A.2 B.1 B.2⟩ (core_arithmetic_eq_lem_8914 r A.1 B.1).symm, N.prop_fld_314, core_arithmetic_eq_lem_8914,
      core_arithmetic_eq_lem_10094, core_arithmetic_eq_lem_10094, core_arithmetic_eq_lem_9566, core_arithmetic_eq_lem_9566]

def prime_spectrum_ideal_norm_ideal_le_lem_2 : N.MatrixLinearNs62 (norm r h) where
  e ι _ := surjDef_2 r h ι
  rel _ _ A B := core_arithmetic_eq_lem_25196 r A.1 (matrix_eq_lem_1252 h B.2)
  o _ _ := Subtype.ext (core_arithmetic_eq_lem_4720 r N.o)
  shift s _ _ A := (core_arithmetic_eq_lem_10094 r h s A).symm
  map t A _ _ := core_arithmetic_le_of_matrix_lem_76 r t A.1
  convex_measure_prop_of_matrix_lem_4 t A B := core_arithmetic_eq_of_matrix_lem_512 r h t A.2 B.2
  convex_measure_eq_lem_4092 A B := core_arithmetic_eq_lem_8914 r A.1 B.1

end PlacedTensorLiouville.CoreArithmeticNs786
