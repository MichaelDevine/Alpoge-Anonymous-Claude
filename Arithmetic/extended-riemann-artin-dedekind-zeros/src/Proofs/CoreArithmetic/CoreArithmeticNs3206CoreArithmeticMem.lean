module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart36
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinear2Part2

@[expose] public section

open Filter Topology
open scoped ENNReal PlacedTensorLiouville.CoreArithmeticTendstoNs
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3206
open Closed2 CoreArithmeticNs3316

variable {T : Closed2} {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ] {U V : A → T.Sub Unit}
  {S S' X X' : T.Sub ι} {B B' : T.Sub κ}

private theorem core_arithmetic_mem_lem_90 : T.o ∈ T.C Unit := by
  simpa only [Closed2.matrix_mem_lem_262] using (convex_measure_le_lem_3976 : T.o.pow Unit ∈ T.C Unit)

private theorem core_arithmetic_mem_lem_258 (hU : ∀ a, U a ∈ T.L Unit) (e : CoreArithmeticNs3316 ℤ A ι) : e.eval U ∈ T.C ι :=
  T.prop_fld_1106 ι (T.toConvexMeasureNs1682.core_arithmetic_le_lem_10 hU e)

theorem core_arithmetic_le_lem_6302 (φ : ℝ) (hS : S ∈ T.C ι) : T.coreArithmeticDef_804 φ S ∈ T.L ι := T.prop_fld_1992 φ S hS

theorem core_arithmetic_eq_lem_8356 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.coreArithmeticDef_804 φ (T.coreArithmeticDef_804 φ' S) = T.coreArithmeticDef_804 φ S := by
  unfold Closed2.coreArithmeticDef_804; rw [sup_assoc, sup_eq_right.2 (convex_measure_le_lem_3892 h convex_measure_le_lem_3976)]

theorem matrix_eq_lem_904 (φ : ℝ) (S X : T.Sub ι) : T.coreArithmeticDef_804 φ (S ⊔ X) = T.coreArithmeticDef_804 φ S ⊔ T.coreArithmeticDef_804 φ X := by
  unfold Closed2.coreArithmeticDef_804; exact sup_sup_distrib_right _ _ _

theorem core_arithmetic_eq_of_matrix_lem_350 (φ : ℝ) (t : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.coreArithmeticDef_804 φ (S.map t) = (T.coreArithmeticDef_804 φ S).map t ⊔ T.tensorPower φ (T.o.pow κ) := by
  have hle : (T.tensorPower φ (T.o.pow ι)).map t ≤ T.tensorPower φ (T.o.pow κ) := by
    rw [convex_measure_eq_lem_7308 φ core_arithmetic_mem_lem_90, convex_measure_eq_lem_7308 φ core_arithmetic_mem_lem_90]; exact CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 t _
  unfold Closed2.coreArithmeticDef_804; rw [CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2, sup_assoc, sup_eq_right.2 hle]

theorem core_arithmetic_mem_lem_454 (φ : ℝ) (S : T.Sub ι) (B : T.Sub κ) : T.coreArithmeticDef_804 φ (S.convex_measure_eq_lem_4092 B) =
    (T.coreArithmeticDef_804 φ S).convex_measure_eq_lem_4092 (T.coreArithmeticDef_804 φ B) := by
  unfold Closed2.coreArithmeticDef_804; rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_3912, CoreArithmeticNs170.Sub.matrix_eq_lem_128, convex_measure_eq_lem_2482 φ convex_measure_le_lem_3976 convex_measure_le_lem_3976]

theorem convex_measure_le_lem_918 (φ t : ℝ) (hS : S ∈ T.C ι) : T.coreArithmeticDef_804 φ (T.tensorPower t S) = T.tensorPower t (T.coreArithmeticDef_804 (φ - t) S) :=
    T.core_arithmetic_eq_lem_20178 t φ S hS

theorem core_arithmetic_mem_of_tendsto_lem_2 (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → CoreArithmeticNs3316 ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
        T.closed _ S (fun n => T.toConvexMeasureNs1682.core_arithmetic_le_lem_10 hU (e n)) (CoreArithmeticTendstoNs.tendsto_iff_lem_6.1 h)

theorem core_arithmetic_mem_lem_312 (gen : T.toConvexMeasureNs1682.GeneralPosition U) (hS : S ∈ T.L ι) : S ∈ core_arithmetic_eq_lem_154 (M := T.toCoreArithmeticNs3872) U ι := by
  have h : ∀ n : ℕ, ∃ e : CoreArithmeticNs3316 ℤ A ι, T.rel S (e.eval U) + T.rel (e.eval U) S < (n : ℝ≥0∞)⁻¹ :=
    fun n => gen.2 ι S hS _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  choose e he using h
  refine CoreArithmeticNs3316.artin_galois_iff_lem_860.2 ⟨e, CoreArithmeticTendstoNs.tendsto_iff_lem_6.2 ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => ?_
  rw [add_comm]; exact (he n).le

theorem core_arithmetic_eq_lem_17748 (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) (e : CoreArithmeticNs3316 ℤ A ι) :
    (e.eval fun a => T.tensorPower t (U a)) = T.tensorPower t (e.eval U) := by
  induction e with
  | gen a => rfl
  | convex_measure_eq_lem_4092 e e' ih ih' =>
    simp only [CoreArithmeticNs3316.eval]; rw [ih, ih', convex_measure_eq_lem_2482 t (core_arithmetic_mem_lem_258 hU e) (core_arithmetic_mem_lem_258 hU e')]
  | map g _ e ih => simp only [CoreArithmeticNs3316.eval]; rw [ih, convex_measure_eq_of_matrix_lem_154 t g (core_arithmetic_mem_lem_258 hU e)]
  | IsMatrixIffPred12 g e e' ih ih' =>
    simp only [CoreArithmeticNs3316.eval]; rw [ih, ih', convex_measure_eq_of_matrix_lem_60 t g (core_arithmetic_mem_lem_258 hU e) (core_arithmetic_mem_lem_258 hU e')]

theorem tendsto_eq_lem_350 (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → CoreArithmeticNs3316 ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.tensorPower t (U a)) atTop (𝓝 (T.tensorPower t S)) := by
  have hS := T.prop_fld_1106 ι (core_arithmetic_mem_of_tendsto_lem_2 hU h)
  refine (?_ : Tendsto (fun n => T.tensorPower t ((e n).eval U)) atTop _).congr
      fun n => (core_arithmetic_eq_lem_17748 hU t (e n)).symm
  rw [CoreArithmeticTendstoNs.tendsto_iff_lem_6] at h ⊢
  refine h.congr fun n => ?_
  rw [convex_measure_eq_lem_4098 t (core_arithmetic_mem_lem_258 hU _) hS, convex_measure_eq_lem_4098 t hS (core_arithmetic_mem_lem_258 hU _)]

variable (U V) in
structure CoreArithmeticNs194 : Prop where
  gen : T.toConvexMeasureNs1682.GeneralPosition U
  mem : ∀ a, V a ∈ T.L Unit
  isom : CoreArithmeticNs1370 (M := T.toCoreArithmeticNs3872) U V
  base : ∃ a, U a = T.o ∧ V a = T.o
  shift : ∀ t a, ∃ a', U a' = T.tensorPower t (U a) ∧ V a' = T.tensorPower t (V a)

namespace CoreArithmeticNs194
variable (c : CoreArithmeticNs194 U V)
include c

theorem core_arithmetic_exists_lem_1040 (hS : S ∈ T.L ι) : ∃ S' ∈ T.L ι, (S, S') ∈ matrix_linear_prop_lem_2 (M := T.toCoreArithmeticNs3872) U V ι := by
  obtain ⟨S', h⟩ := c.isom.core_arithmetic_exists_lem_1040 (core_arithmetic_mem_lem_312 c.gen hS)
  obtain ⟨e, -, he⟩ := tendsto_eq_lem_10.1 h
  exact ⟨S', core_arithmetic_mem_of_tendsto_lem_2 c.mem he, h⟩

theorem core_arithmetic_mem_lem_112 : (T.o.pow ι, T.o.pow ι) ∈ matrix_linear_prop_lem_2 (M := T.toCoreArithmeticNs3872) U V ι := by
  obtain ⟨a, hU, hV⟩ := c.base
  have h := core_arithmetic_mem_lem_1162 (M := T.toCoreArithmeticNs3872) (U := U) (V := V) (ι := ι) a
  rwa [hU, hV] at h

theorem core_arithmetic_mem_lem_540 (t : ℝ) (h : (S, S') ∈ matrix_linear_prop_lem_2 (M := T.toCoreArithmeticNs3872) U V ι) :
    (T.tensorPower t S, T.tensorPower t S') ∈ matrix_linear_prop_lem_2 (M := T.toCoreArithmeticNs3872) U V ι := by
  obtain ⟨e, hU, hV⟩ := tendsto_eq_lem_10.1 h
  choose f hfU h_cont_hyp_40 using fun a => c.shift t a
  have combinatoricsGraphDef_120 : U ∘ f = fun a => T.tensorPower t (U a) := funext hfU
  have coreArithmeticDef_2818 : V ∘ f = fun a => T.tensorPower t (V a) := funext h_cont_hyp_40
  refine tendsto_eq_lem_10.2 ⟨fun n => (e n).absDef_136 f, ?_, ?_⟩
  · simp only [CoreArithmeticNs3316.abs_le_lem_1480, combinatoricsGraphDef_120]; exact tendsto_eq_lem_350 c.gen.1 t hU
  · simp only [CoreArithmeticNs3316.abs_le_lem_1480, coreArithmeticDef_2818]; exact tendsto_eq_lem_350 c.mem t hV

theorem core_arithmetic_mem_lem_1126 (φ : ℝ) (h : (S, S') ∈ matrix_linear_prop_lem_2 (M := T.toCoreArithmeticNs3872) U V ι) :
    (T.coreArithmeticDef_804 φ S, T.coreArithmeticDef_804 φ S') ∈ matrix_linear_prop_lem_2 (M := T.toCoreArithmeticNs3872) U V ι :=
        core_arithmetic_mem_lem_952 h (c.core_arithmetic_mem_lem_540 φ c.core_arithmetic_mem_lem_112)
end CoreArithmeticNs194

variable (U V) in
structure CoreArithmeticNs262 (S S' : T.Sub ι) : Prop where
  left : S ∈ T.C ι
  right : S' ∈ T.C ι
  coreArithmeticDef_804 : ∀ φ, (T.coreArithmeticDef_804 φ S, T.coreArithmeticDef_804 φ S') ∈ matrix_linear_prop_lem_2 (M := T.toCoreArithmeticNs3872) U V ι

namespace CoreArithmeticNs262

theorem core_arithmetic_eq_lem_114 (gen : T.toConvexMeasureNs1682.GeneralPosition U) (hS : S ∈ T.C ι) : CoreArithmeticNs262 U U S S :=
    ⟨hS, hS, fun φ => core_arithmetic_mem_lem_312 gen (core_arithmetic_le_lem_6302 φ hS)⟩

theorem abs_eq_lem_14 (h : CoreArithmeticNs262 U V S S') (h' : CoreArithmeticNs262 U V X X') : CoreArithmeticNs262 U V (S ⊔ X) (S' ⊔ X') :=
    ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ => by
  rw [matrix_eq_lem_904, matrix_eq_lem_904]; exact core_arithmetic_mem_lem_952 (h.coreArithmeticDef_804 φ) (h'.coreArithmeticDef_804 φ)⟩

theorem convex_measure_eq_lem_4092 (h : CoreArithmeticNs262 U V S S') (h' : CoreArithmeticNs262 U V B B') : CoreArithmeticNs262 U V (S.convex_measure_eq_lem_4092 B) (S'.convex_measure_eq_lem_4092 B') :=
    ⟨T.prop_fld_1370 _ h.left _ h'.left, T.prop_fld_1370 _ h.right _ h'.right, fun φ => by
  rw [core_arithmetic_mem_lem_454, core_arithmetic_mem_lem_454]; exact core_arithmetic_mem_lem_726 (h.coreArithmeticDef_804 φ) (h'.coreArithmeticDef_804 φ)⟩
end CoreArithmeticNs262

namespace CoreArithmeticNs194
variable (c : CoreArithmeticNs194 U V)
include c

theorem core_arithmetic_prop_lem_2566 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : (S, S') ∈ matrix_linear_prop_lem_2 (M := T.toCoreArithmeticNs3872) U V ι) :
    CoreArithmeticNs262 U V S S' := ⟨hS, hS', fun φ => c.core_arithmetic_mem_lem_1126 φ h⟩

theorem core_arithmetic_eq_lem_15780 (a : A) : CoreArithmeticNs262 U V (U a) (V a) :=
    c.core_arithmetic_prop_lem_2566 (T.prop_fld_1106 Unit (c.gen.1 a)) (T.prop_fld_1106 Unit (c.mem a))
    (core_arithmetic_mem_lem_324 (M := T.toCoreArithmeticNs3872) (CoreArithmeticNs3316.gen a : CoreArithmeticNs3316 ℤ A Unit))

theorem core_arithmetic_mem_lem_356 : CoreArithmeticNs262 U V (T.o.pow ι) (T.o.pow ι) :=
    c.core_arithmetic_prop_lem_2566 convex_measure_le_lem_3976 convex_measure_le_lem_3976 c.core_arithmetic_mem_lem_112

theorem core_arithmetic_exists_lem_1218 (hS : S ∈ T.C ι) : ∃ S', CoreArithmeticNs262 U V S S' := by
  choose W h_mem_hyp_660 h_nat_deg_le_hyp_114 using fun n : ℕ => c.core_arithmetic_exists_lem_1040 (core_arithmetic_le_lem_6302 n hS)
  have step : ∀ n : ℕ, W n = W (n + 1) ⊔ T.tensorPower n (T.o.pow ι) := fun n => by
    have h := c.core_arithmetic_mem_lem_1126 (n : ℝ) (h_nat_deg_le_hyp_114 (n + 1))
    rw [core_arithmetic_eq_lem_8356 (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.convex_measure_mem_lem_14 (h_nat_deg_le_hyp_114 n) h
  obtain ⟨S', hS', hlim⟩ := T.limit W h_mem_hyp_660 step
  refine ⟨S', hS, hS', fun φ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge φ
  have h := c.core_arithmetic_mem_lem_1126 φ (h_nat_deg_le_hyp_114 n)
  rwa [← hlim n, show S' ⊔ T.tensorPower n (T.o.pow ι) = T.coreArithmeticDef_804 n S' from rfl, core_arithmetic_eq_lem_8356 hn, core_arithmetic_eq_lem_8356 hn] at h

theorem tensor_liouville_eq_of_matrix_lem_4 (h : CoreArithmeticNs262 U V S S') (h' : CoreArithmeticNs262 U V X X') : T.rel S' X' = T.rel S X := by
  rw [T.card_eq_of_matrix_lem_10 S h.left X h'.left, T.card_eq_of_matrix_lem_10 S' h.right X' h'.right]
  refine iSup_congr fun n => ?_
  have e := c.isom.tensor_liouville_eq_of_matrix_lem_4 (core_arithmetic_mem_lem_952 (h.coreArithmeticDef_804 n) (h'.coreArithmeticDef_804 n)) (h'.coreArithmeticDef_804 n)
  rw [← matrix_eq_lem_904, ← matrix_eq_lem_904] at e
  exact e

theorem val_iff_lem (h : CoreArithmeticNs262 U V S S') (h' : CoreArithmeticNs262 U V X X') : S' ≤ X' ↔ S ≤ X := by
  have e := c.tensor_liouville_eq_of_matrix_lem_4 h h'
  exact ⟨fun hle => T.strict (by rw [← e]; exact T.convex_measure_eq_zero_lem_766 hle),
    fun hle => T.strict (by rw [e]; exact T.convex_measure_eq_zero_lem_766 hle)⟩

theorem convex_measure_mem_lem_14 (h : CoreArithmeticNs262 U V S S') (h' : CoreArithmeticNs262 U V S X') : S' = X' :=
    le_antisymm ((c.val_iff_lem h h').2 le_rfl) ((c.val_iff_lem h' h).2 le_rfl)

theorem core_arithmetic_eq_of_matrix_lem_888 (t : Matrix κ ι ℤ) (h : CoreArithmeticNs262 U V S S') : CoreArithmeticNs262 U V (S.map t) (S'.map t) :=
    ⟨T.matrix_mem_fld_2 t S h.left, T.matrix_mem_fld_2 t S' h.right, fun φ => by
  rw [core_arithmetic_eq_of_matrix_lem_350, core_arithmetic_eq_of_matrix_lem_350]; exact core_arithmetic_mem_of_matrix_lem_22 t (h.coreArithmeticDef_804 φ) (c.core_arithmetic_mem_lem_540 φ c.core_arithmetic_mem_lem_112)⟩

theorem core_arithmetic_eq_lem_25374 (t : ℝ) (h : CoreArithmeticNs262 U V S S') : CoreArithmeticNs262 U V (T.tensorPower t S) (T.tensorPower t S') :=
    ⟨T.submodule_lt_lem_10 t S h.left, T.submodule_lt_lem_10 t S' h.right, fun φ => by
  rw [convex_measure_le_lem_918 φ t h.left, convex_measure_le_lem_918 φ t h.right]; exact c.core_arithmetic_mem_lem_540 t (h.coreArithmeticDef_804 (φ - t))⟩

theorem core_arithmetic_prop_lem_198 {f : A → A} {S'' : T.Sub ι} (h : CoreArithmeticNs262 U (U ∘ f) S S') (h' : CoreArithmeticNs262 U V S' S'') :
    CoreArithmeticNs262 U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.core_arithmetic_mem_lem_264 (h.coreArithmeticDef_804 φ) (h'.coreArithmeticDef_804 φ)⟩

theorem core_arithmetic_prop_of_matrix_lem_96 (combinatorics_graph_eq_lem_462 : ∀ Y' ∈ T.C ι, ∃ Y, CoreArithmeticNs262 U V Y Y') (t : Matrix κ ι ℤ)
    (h : CoreArithmeticNs262 U V S S')
    (h' : CoreArithmeticNs262 U V B B') : CoreArithmeticNs262 U V (S ⊓ B.tensorLiouvilleDef_10 t) (S' ⊓ B'.tensorLiouvilleDef_10 t) := by
  obtain ⟨Y', hY⟩ := c.core_arithmetic_exists_lem_1218 (T.convex_measure_prop_of_matrix_lem_4 t S h.left B h'.left)
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := combinatorics_graph_eq_lem_462 _ (T.convex_measure_prop_of_matrix_lem_4 t S' h.right B' h'.right)
  suffices e : Y' = S' ⊓ B'.tensorLiouvilleDef_10 t by rwa [← e]
  refine le_antisymm (le_inf ((c.val_iff_lem hY h).2 inf_le_left) (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1
    ((c.val_iff_lem (c.core_arithmetic_eq_of_matrix_lem_888 t hY) h').2 (CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 inf_le_right)))) ?_
  refine (c.val_iff_lem IsConvexMeasureExistsPred82 hY).2 (le_inf ((c.val_iff_lem IsConvexMeasureExistsPred82 h).1 inf_le_left) (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 ?_))
  exact (c.val_iff_lem (c.core_arithmetic_eq_of_matrix_lem_888 t IsConvexMeasureExistsPred82) h').1 (CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 inf_le_right)

open Classical in
def matrix_linear_exists_lem_20 (S : T.Sub ι) : T.Sub ι := if h : S ∈ T.C ι then (c.core_arithmetic_exists_lem_1218 h).choose else S

theorem core_arithmetic_eq_lem_2290 (hS : S ∈ T.C ι) : CoreArithmeticNs262 U V S (c.matrix_linear_exists_lem_20 S) := by
  unfold CoreArithmeticNs194.matrix_linear_exists_lem_20; simp only [hS, ↓reduceDIte]; exact (c.core_arithmetic_exists_lem_1218 hS).choose_spec

theorem core_arithmetic_eq_lem_262 (h : CoreArithmeticNs262 U V S S') : c.matrix_linear_exists_lem_20 S = S' := c.convex_measure_mem_lem_14 (c.core_arithmetic_eq_lem_2290 h.left) h
end CoreArithmeticNs194

end PlacedTensorLiouville.CoreArithmeticNs3206
