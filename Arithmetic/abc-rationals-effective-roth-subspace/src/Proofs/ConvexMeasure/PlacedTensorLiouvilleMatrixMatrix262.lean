module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
import Proofs.MatrixLinear.MatrixLinearNs938CardNe16
import Proofs.MatrixLinear.PlacedTensorLiouvilleActMatrixLinearEq
import Proofs.CoreArithmetic.CoreArithmeticEvalNs2EvalCoreArithmeticNs1386

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

abbrev matrixMatrixDef_262 (R : Type) [CommRing R] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι R := t.map (↑)

def CoreArithmeticEvalNs {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ R) : Prop :=
  ∃ s : Matrix κ ρ R, ∀ j j', (v * s) j j' = open Classical in if j = j' then 1 else 0

private theorem matrix_eq_lem_1594 {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ R} :
    CoreArithmeticEvalNs v ↔ ∃ s : Matrix κ ρ R, v * s = 1 :=
  exists_congr fun s => by simp only [← Matrix.ext_iff, Matrix.one_apply]; congr!

private theorem surj_iff_of_matrix_lem {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : CoreArithmeticEvalNs v ↔ Function.Surjective (arithmeticAction R v) := by
  classical
  exact matrix_eq_lem_1594.trans Matrix.mulVec_surjective_iff_exists_right_inverse.symm

private theorem CoreArithmeticEvalNs.det_ne_zero_of_lin_indep_lem {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : CoreArithmeticEvalNs t) : CoreArithmeticEvalNs (Matrix.of fun r j => t r ((), j)) :=
  let ⟨s, hs⟩ := h
  ⟨Matrix.of fun j r => s ((), j) r, fun r r' => by simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'⟩

private theorem CoreArithmeticEvalNs.IsAbsPropPred {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : CoreArithmeticEvalNs (Matrix.fromRows k p)) : CoreArithmeticEvalNs k :=
  surj_iff_of_matrix_lem.2 fun y =>
    let ⟨x, hx⟩ := surj_iff_of_matrix_lem.1 h (Sum.elim y 0)
    ⟨x, (Sum.elim_eq_iff.1 ((matrix_eq_lem_2080 k p x).symm.trans hx)).1⟩

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R}

def Sub.submodule_abs_le_of_matrix_lem {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.suppSumDef (fun j => v j i) (U i)

theorem Sub.convex_measure_eq_of_matrix_lem_92 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.submodule_abs_le_of_matrix_lem v U = (Sub.coreArithmeticDef_34 U).map fun j (p : Unit × κ) => v j p.2 :=
  Subtype.ext (((Sub.matrix_linear_eq_lem_11370 ..).trans (Finset.sup_univ_eq_iSup _)).trans (MatrixLinearNs938.matrix_eq_lem_654 v U))
theorem Sub.convex_measure_eq_of_matrix_lem {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.submodule_abs_le_of_matrix_lem v U).map p = Sub.submodule_abs_le_of_matrix_lem (p * v) U := by
  rw [Sub.convex_measure_eq_of_matrix_lem_92, Sub.convex_measure_eq_of_matrix_lem_92]
  exact Sub.matrix_eq_lem_46 ..
private theorem Sub.matrix_eq_lem_1082 {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.coreArithmeticDef_34 U).map t = Sub.submodule_abs_le_of_matrix_lem (Matrix.of fun r j => t r ((), j)) U :=
  (Sub.convex_measure_eq_of_matrix_lem_92 (Matrix.of fun r j => t r ((), j)) U).symm
end CoreArithmeticNs170

theorem ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_80 {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v U : M.Sub ρ) = ⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun j => v j i) (U i) :=
  Finset.sup_univ_eq_iSup (β := M.Sub ρ) _

inductive ConvexMeasureNs1716 (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : ConvexMeasureNs1716 R A Unit
  | bot (ι : Type) [Fintype ι] : ConvexMeasureNs1716 R A ι
  | inf {ι : Type} [Fintype ι] (w w' : ConvexMeasureNs1716 R A ι) : ConvexMeasureNs1716 R A ι
  | sup {ι : Type} [Fintype ι] (w w' : ConvexMeasureNs1716 R A ι) : ConvexMeasureNs1716 R A ι
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : ConvexMeasureNs1716 R A ι) : ConvexMeasureNs1716 R A κ
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : ConvexMeasureNs1716 R A κ) : ConvexMeasureNs1716 R A ι

inductive CoreArithmeticNs3316 (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : CoreArithmeticNs3316 R A Unit
  | convex_measure_eq_lem_4092 {ι κ : Type} [Fintype ι] [Fintype κ] (e : CoreArithmeticNs3316 R A ι) (e' : CoreArithmeticNs3316 R A κ) : CoreArithmeticNs3316 R A (ι ⊕ κ)
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (h : CoreArithmeticEvalNs t) (e : CoreArithmeticNs3316 R A ι) : CoreArithmeticNs3316 R A κ
  | IsMatrixIffPred12 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (e : CoreArithmeticNs3316 R A ι) (e' : CoreArithmeticNs3316 R A κ) :
      CoreArithmeticNs3316 R A ι

variable {R : Type} [CommRing R] {A : Type}

def ConvexMeasureNs1716.eval {M : CoreArithmeticNs170.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], ConvexMeasureNs1716 R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @ConvexMeasureNs1716.bot _ _ _ _ _ => ⊥
  | _, _, @ConvexMeasureNs1716.inf _ _ _ _ _ w w' => w.eval U ⊓ w'.eval U
  | _, _, @ConvexMeasureNs1716.sup _ _ _ _ _ w w' => w.eval U ⊔ w'.eval U
  | _, _, @ConvexMeasureNs1716.map _ _ _ _ _ _ _ t w => (w.eval U).map t
  | _, _, @ConvexMeasureNs1716.comap _ _ _ _ _ _ _ t w => (w.eval U).tensorLiouvilleDef_10 t

def CoreArithmeticNs3316.eval {M : CoreArithmeticNs170.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], CoreArithmeticNs3316 R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @CoreArithmeticNs3316.convex_measure_eq_lem_4092 _ _ _ _ _ _ _ e e' => (e.eval U).convex_measure_eq_lem_4092 (e'.eval U)
  | _, _, @CoreArithmeticNs3316.map _ _ _ _ _ _ _ t _ e => (e.eval U).map t
  | _, _, @CoreArithmeticNs3316.IsMatrixIffPred12 _ _ _ _ _ _ _ t e e' => e.eval U ⊓ (e'.eval U).tensorLiouvilleDef_10 t

theorem CoreArithmeticNs170.convex_measure_eq_lem_716 {M : CoreArithmeticNs170.{u} R} (U : A → M.Sub Unit) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    CoreArithmeticNs170.ConvexMeasureNs104 (Set.range U) ι S ↔ ∃ w : ConvexMeasureNs1716 R A ι, w.eval U = S := by
  constructor
  · intro h
    induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU; exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.inf w', rfl⟩
    | sup _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.sup w', rfl⟩
    | map t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.map t, rfl⟩
    | comap t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.comap t, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | gen a => exact .gen ⟨a, rfl⟩
    | bot ι => exact .bot ι
    | inf _ _ a b => exact a.inf b
    | sup _ _ a b => exact a.sup b
    | map t _ a => exact a.map t
    | comap t _ a => exact a.comap t

private theorem ConvexMeasureNs1716.convex_measure_eq_lem_5988 {ι : Type} [Fintype ι] (w : ConvexMeasureNs1716 R A ι) : ∃ d : CoreArithmeticEvalNs2.CoreArithmeticNs1386 R (Option A) ι,
    ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by rw [CoreArithmeticEvalNs2.CoreArithmeticNs1386.matrix_eq_lem_812]; rfl⟩
  | bot ι => exact ⟨.IsWittSubspaceLePred2 ι, fun M U => by rw [CoreArithmeticEvalNs2.CoreArithmeticNs1386.core_arithmetic_eq_lem_2184]; rfl⟩
  | inf _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.IsMatrixIffPred12 1 d', fun M U => by rw [CoreArithmeticEvalNs2.CoreArithmeticNs1386.core_arithmetic_eq_of_matrix_lem_824, CoreArithmeticNs170.Sub.matrix_eq_lem_2506, ConvexMeasureNs1716.eval, hd, hd']⟩
  | sup _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.abs_eq_lem_14 d', fun M U => by rw [CoreArithmeticEvalNs2.CoreArithmeticNs1386.core_arithmetic_eq_lem_8768, ConvexMeasureNs1716.eval, hd, hd']⟩
  | map t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨d.map t, fun M U => by rw [CoreArithmeticEvalNs2.CoreArithmeticNs1386.core_arithmetic_eq_of_matrix_lem_12, ConvexMeasureNs1716.eval, hd]⟩
  | comap t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨(CoreArithmeticEvalNs2.CoreArithmeticNs1386.pow none _).IsMatrixIffPred12 t d, fun M U => by
      rw [CoreArithmeticEvalNs2.CoreArithmeticNs1386.core_arithmetic_eq_of_matrix_lem_824, CoreArithmeticEvalNs2.CoreArithmeticNs1386.matrix_eq_lem_18, Option.elim_none, CoreArithmeticNs170.Sub.matrix_linear_le_lem_1510, top_inf_eq, ConvexMeasureNs1716.eval, hd]⟩

private theorem CoreArithmeticNs3316.convex_measure_eq_lem_5988 {ι : Type} [Fintype ι] (e : CoreArithmeticNs3316 R A ι) : ∃ d : CoreArithmeticEvalNs2.CoreArithmeticNs1386 R A ι, d.CoreArithmeticEvalNs ∧
    ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, CoreArithmeticEvalNs2.CoreArithmeticNs1386.matrix_surj_eq_lem a, fun M U => by rw [CoreArithmeticEvalNs2.CoreArithmeticNs1386.matrix_eq_lem_812]; rfl⟩
  | convex_measure_eq_lem_4092 _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.convex_measure_eq_lem_4092 d', h.convex_measure_eq_lem_4092 h', fun M U => by rw [CoreArithmeticEvalNs2.CoreArithmeticNs1386.core_arithmetic_eq_lem_15138, CoreArithmeticNs3316.eval, hd, hd']⟩
  | map t ht _ a =>
    obtain ⟨d, h, hd⟩ := a
    exact ⟨d.map t, h.map (surj_iff_of_matrix_lem.1 ht), fun M U => by rw [CoreArithmeticEvalNs2.CoreArithmeticNs1386.core_arithmetic_eq_of_matrix_lem_12, CoreArithmeticNs3316.eval, hd]⟩
  | IsMatrixIffPred12 t _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.IsMatrixIffPred12 t d', h.IsMatrixIffPred12 t h', fun M U => by rw [CoreArithmeticEvalNs2.CoreArithmeticNs1386.core_arithmetic_eq_of_matrix_lem_824, CoreArithmeticNs3316.eval, hd, hd']⟩

theorem ConvexMeasureNs1716.mvpoly_poly_abs_eq_lem {ι : Type} [Fintype ι] (w : ConvexMeasureNs1716 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit),
        w.eval U = (CoreArithmeticNs170.Sub.coreArithmeticDef_34 (fun j => (a j).elim ⊤ U) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 k ⊥).map p :=
  let ⟨d, hd⟩ := w.convex_measure_eq_lem_5988
  let ⟨n, m, a, k, p, _, h⟩ := d.polynomial_rings_exists_lem_2
  ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem CoreArithmeticNs3316.mvpoly_poly_abs_eq_lem {ι : Type} [Fintype ι] (e : CoreArithmeticNs3316 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      CoreArithmeticEvalNs (Matrix.fromRows k p) ∧ ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit),
        e.eval U = (CoreArithmeticNs170.Sub.coreArithmeticDef_34 (fun j => U (a j)) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 k ⊥).map p :=
  let ⟨d, combinatorics_graph_eq_lem_462, hd⟩ := e.convex_measure_eq_lem_5988
  let ⟨n, m, a, k, p, surj, h⟩ := d.polynomial_rings_exists_lem_2
  ⟨n, m, a, k, p, surj_iff_of_matrix_lem.2 (surj combinatorics_graph_eq_lem_462), fun M U => (hd M U).trans (h M U)⟩

theorem ConvexMeasureNs1716.core_arithmetic_eq_lem_4750 {ι : Type} [Fintype ι] (w : ConvexMeasureNs1716 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ∀ (M : ConvexMeasureNs826.{u} R) (U : A → M.Sub Unit), ConvexMeasureNs826.matrixLinearDef_900 (M := M) (w.eval U) =
        ConvexMeasureNs826.matrixLinearDef_900 (M := M) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun j => (a j).elim ⊤ U) -
          ConvexMeasureNs826.matrixLinearDef_900 (M := M) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := w.mvpoly_poly_abs_eq_lem
  refine ⟨n, m, a, .of fun r j => Matrix.fromRows k p r ((), j), .of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h, CoreArithmeticEvalNs2.core_arithmetic_eq_of_matrix_lem_396, CoreArithmeticNs170.Sub.matrix_eq_lem_1082, CoreArithmeticNs170.Sub.matrix_eq_lem_1082]
theorem ConvexMeasureNs1716.tendsto_eq_lem_470 {I : Type*} (l : Filter I) (M : I → ConvexMeasureNs826.{u} R) (U : ∀ i, A → (M i).Sub Unit)
    (N : ConvexMeasureNs826.{u} R) (V : A → N.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → Option A),
      Tendsto (fun i => ConvexMeasureNs826.matrixLinearDef_900 (M := M i) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun j => (a j).elim ⊤ (U i))) l
        (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (M := N) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun j => (a j).elim ⊤ V))))
    {ι : Type} [Fintype ι] (w : ConvexMeasureNs1716 R A ι) :
    Tendsto (fun i => ConvexMeasureNs826.matrixLinearDef_900 (M := M i) (w.eval (U i))) l (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (M := N) (w.eval V))) := by
  obtain ⟨n, m, a, v, v', e⟩ := ConvexMeasureNs1716.core_arithmetic_eq_lem_4750.{u} w
  simp only [e]
  exact (h v a).sub (h v' a)
theorem ConvexMeasureNs1716.convex_measure_exists_lem {ι : Type} [Fintype ι] (w : ConvexMeasureNs1716 R A ι) : ∃ (l : List A), ∀ (M : ConvexMeasureNs826.{u} R)
    (U V : A → M.Sub Unit), ConvexMeasureNs2062.convexMeasureDef_34 (L := M.Sub ι) (w.eval U) (w.eval V) ≤
      (l.map fun a => ConvexMeasureNs2062.convexMeasureDef_34 (U a) (V a)).sum := by
  induction w with
  | gen a => exact ⟨[a], fun M U V => by simp [ConvexMeasureNs1716.eval]⟩
  | bot ι => exact ⟨[], fun M U V => (ConvexMeasureNs2062.convex_measure_eq_zero_lem_548 _).le⟩
  | inf w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 _ (w.eval V ⊓ w'.eval U) _).trans (add_le_add ((ConvexMeasureNs2062.mono_le_lem_122 ..).trans (h ..)) ?_)
    rw [ConvexMeasureNs1716.eval, inf_comm, inf_comm (w.eval V)]
    exact (ConvexMeasureNs2062.mono_le_lem_122 ..).trans (h' ..)
  | sup w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 _ (w.eval V ⊔ w'.eval U) _).trans (add_le_add ((ConvexMeasureNs2062.convex_measure_le_lem_3904 ..).trans (h ..)) ?_)
    rw [ConvexMeasureNs1716.eval, sup_comm, sup_comm (w.eval V)]
    exact (ConvexMeasureNs2062.convex_measure_le_lem_3904 ..).trans (h' ..)
  | map t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (ConvexMeasureNs826.matrix_le_lem_242 ..).trans (h ..)⟩
  | comap t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (ConvexMeasureNs826.convex_measure_le_of_matrix_lem_14 ..).trans (h ..)⟩
theorem submodule_le_lem_186 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : CoreArithmeticNs170.{u} ℚ) (U : κ → M.Sub Unit), CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v U = CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 ℚ v') U := by
  refine ⟨v.num, fun M U => ?_⟩
  have unit : IsUnit (v.den : ℚ)⁻¹ := (inv_ne_zero (Nat.cast_ne_zero.2 v.den_ne_zero)).isUnit
  rw [CoreArithmeticNs170.Sub.convex_measure_eq_of_matrix_lem_92, CoreArithmeticNs170.Sub.convex_measure_eq_of_matrix_lem_92, ← CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 unit (fun j p => matrixMatrixDef_262 ℚ v.num j _)]
  congr 1
  funext j p
  exact (congrFun₂ v.inv_denom_smul_num j p.2).symm

namespace ConvexMeasureNs1682
variable (N : ConvexMeasureNs1682.{u} R)
private theorem convex_measure_mem_of_matrix_lem_2 {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι R} (h : CoreArithmeticEvalNs t)
    {S : N.toCoreArithmeticNs170.Sub ι} (hS : S ∈ N.L ι) : S.map t ∈ N.L κ := by
  classical
  obtain ⟨s, hs⟩ := matrix_eq_lem_1594.1 h
  exact (N.map_mem' t s hs).1 S hS
theorem core_arithmetic_le_lem_10 {U : A → N.toCoreArithmeticNs170.Sub Unit} (hU : ∀ a, U a ∈ N.L Unit) {ι : Type} [Fintype ι]
    (e : CoreArithmeticNs3316 R A ι) : e.eval U ∈ N.L ι := by
  induction e with
  | gen a => exact hU a
  | convex_measure_eq_lem_4092 _ _ a b => exact N.prop_fld_1266 _ a _ b
  | map t ht _ a => exact N.convex_measure_mem_of_matrix_lem_2 ht a
  | IsMatrixIffPred12 t _ _ a b => exact N.core_arithmetic_prop_of_matrix_lem_134 t _ a _ b
theorem abs_le_lem_318 {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (core_arithmetic_eq_lem_15176 : CoreArithmeticEvalNs v)
    {U : κ → N.toCoreArithmeticNs170.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v U ∈ N.L ρ := by
  obtain ⟨s, hs⟩ := core_arithmetic_eq_lem_15176
  rw [CoreArithmeticNs170.Sub.convex_measure_eq_of_matrix_lem_92]
  refine N.convex_measure_mem_of_matrix_lem_2 (t := .of fun r p => v r p.2) ⟨.of fun p r => s p.2 r, fun r r' => ?_⟩ (convex_measure_mem_lem_408 hU)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'
def GeneralPosition (U : A → N.toCoreArithmeticNs170.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : CoreArithmeticNs3316 R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end ConvexMeasureNs1682

theorem CoreArithmeticNs3316.matrix_exists_lem_40 {ι : Type} [Fintype ι] (e : CoreArithmeticNs3316 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      CoreArithmeticEvalNs v ∧ CoreArithmeticEvalNs v' ∧ ∀ (N : ConvexMeasureNs1682.{u} R) (U : A → N.toCoreArithmeticNs170.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.convex_measure_eq_lem_7024 (e.eval U) = N.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun j => U (a j)) - N.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, combinatorics_graph_eq_lem_462, h⟩ := e.mvpoly_poly_abs_eq_lem
  refine ⟨n, m, a, _, _, combinatorics_graph_eq_lem_462.det_ne_zero_of_lin_indep_lem, combinatorics_graph_eq_lem_462.IsAbsPropPred.det_ne_zero_of_lin_indep_lem, fun N U hU => ?_⟩
  rw [h, CoreArithmeticEvalNs2.core_arithmetic_eq_of_matrix_lem_602 N _ k p (N.convex_measure_mem_of_matrix_lem_2 combinatorics_graph_eq_lem_462 (ConvexMeasureNs1682.convex_measure_mem_lem_408 fun j => hU (a j))),
    CoreArithmeticNs170.Sub.matrix_eq_lem_1082, CoreArithmeticNs170.Sub.matrix_eq_lem_1082]
theorem CoreArithmeticNs3316.convex_measure_eq_of_matrix_lem_130 (N N' : ConvexMeasureNs1682.{u} R) (U : A → N.toCoreArithmeticNs170.Sub Unit) (U' : A → N'.toCoreArithmeticNs170.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), CoreArithmeticEvalNs v →
      N'.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun j => U' (a j)) = c * N.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : CoreArithmeticNs3316 R A ι) : N'.convex_measure_eq_lem_7024 (e.eval U') = c * N.convex_measure_eq_lem_7024 (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have convex_measure_eq_lem_7024 : ∀ e : CoreArithmeticNs3316 R A ι, N'.convex_measure_eq_lem_7024 (e.eval U') = c * N.convex_measure_eq_lem_7024 (e.eval U) := fun e => by
    obtain ⟨n, m, a, v, v', core_arithmetic_eq_lem_15176, hv', value⟩ := e.matrix_exists_lem_40
    rw [value N U hU, value N' U' hU', h v a core_arithmetic_eq_lem_15176, h v' a hv', mul_sub]
  have rel : ∀ (P : ConvexMeasureNs1682.{u} R) (V : A → P.toCoreArithmeticNs170.Sub Unit), (∀ a, V a ∈ P.L Unit) → P.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (P.convex_measure_eq_lem_7024 (e.eval V) - P.convex_measure_eq_lem_7024 ((e.IsMatrixIffPred12 1 e').eval V)) := fun P V hV => by
    rw [CoreArithmeticNs3316.eval, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]
    exact ConvexMeasureNs1682.convex_measure_eq_lem_6992 ⟨_, P.core_arithmetic_le_lem_10 hV e⟩ ⟨_, P.core_arithmetic_le_lem_10 hV e'⟩
  refine ⟨convex_measure_eq_lem_7024 e, ?_⟩
  rw [rel N U hU, rel N' U' hU', convex_measure_eq_lem_7024, convex_measure_eq_lem_7024, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end PlacedTensorLiouville
