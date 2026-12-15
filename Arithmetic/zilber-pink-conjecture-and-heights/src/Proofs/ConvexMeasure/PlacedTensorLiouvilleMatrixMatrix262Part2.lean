module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
import Proofs.MatrixLinear.MatrixLinearNs938CardNe16Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleActMatrixLinearEqPart2
import Proofs.CoreArithmetic.CoreArithmeticEvalNs2EvalCoreArithmeticNs1386Part2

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

private theorem matrix_eq_lem_1594 {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ]
    {v : Matrix ρ κ R} : CoreArithmeticEvalNs v ↔ ∃ s : Matrix κ ρ R, v * s = 1 := by
  refine exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => ?_, fun h j j' => ?_⟩ <;>
    simp only [h, Matrix.one_apply] <;> split_ifs <;> rfl

private theorem surj_iff_of_matrix_lem {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : CoreArithmeticEvalNs v ↔ Function.Surjective (arithmeticAction R v) := by
  classical
  rw [matrix_eq_lem_1594]
  refine ⟨fun ⟨s, hs⟩ y => ⟨arithmeticAction R s y, by rw [core_arithmetic_eq_lem_6568, hs, core_arithmetic_eq_lem_248]⟩, fun h => ?_⟩
  choose x hx using fun j : ρ => h (Pi.single j 1)
  refine ⟨Matrix.of fun i j => x j i, Matrix.ext fun j j' => ?_⟩
  simpa [Matrix.mul_apply, matrix_sum_iff_lem_12, Pi.single_apply, Matrix.one_apply] using congrFun (hx j') j

private theorem CoreArithmeticEvalNs.det_ne_zero_of_lin_indep_lem {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : CoreArithmeticEvalNs t) : CoreArithmeticEvalNs (Matrix.of fun r j => t r ((), j)) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨Matrix.of fun j r => s ((), j) r, fun j j' => Eq.trans ?_ (hs j j')⟩
  change ∑ i, t j ((), i) * s ((), i) j' = ∑ q, t j q * s q j'
  rw [Fintype.sum_prod_type]; simp

private theorem CoreArithmeticEvalNs.IsAbsPropPred {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : CoreArithmeticEvalNs (Matrix.fromRows k p)) : CoreArithmeticEvalNs k := by
  obtain ⟨s, hs⟩ := h
  refine ⟨Matrix.of fun i j => s i (.inl j), fun j j' => (hs (.inl j) (.inl j')).trans ?_⟩
  by_cases h : j = j' <;> simp [h]

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R}

def Sub.submodule_abs_le_of_matrix_lem {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.suppSumDef (fun j => v j i) (U i)

theorem Sub.convex_measure_eq_of_matrix_lem_92 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.submodule_abs_le_of_matrix_lem v U = (Sub.coreArithmeticDef_34 U).map fun j (p : Unit × κ) => v j p.2 := Subtype.ext <| by
  rw [Sub.submodule_abs_le_of_matrix_lem, Sub.matrix_linear_eq_lem_11370, Finset.sup_univ_eq_iSup]
  exact MatrixLinearNs938.matrix_eq_lem_654 v U
theorem Sub.convex_measure_eq_of_matrix_lem {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.submodule_abs_le_of_matrix_lem v U).map p = Sub.submodule_abs_le_of_matrix_lem (p * v) U := by
  rw [convex_measure_eq_of_matrix_lem_92, convex_measure_eq_of_matrix_lem_92]
  exact matrix_eq_lem_46 p _ _

private theorem Sub.matrix_eq_lem_1082 {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.coreArithmeticDef_34 U).map t = Sub.submodule_abs_le_of_matrix_lem (Matrix.of fun r j => t r ((), j)) U := by
  rw [convex_measure_eq_of_matrix_lem_92]; rfl
end CoreArithmeticNs170

theorem ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_80 {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v U : M.Sub ρ) = ⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun j => v j i) (U i) := by
  rw [CoreArithmeticNs170.Sub.convex_measure_eq_of_matrix_lem_92]
  exact (ConvexMeasureNs826.matrix_eq_lem_654 v U).symm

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
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU; exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ h h' => obtain ⟨w, rfl⟩ := h; obtain ⟨w', rfl⟩ := h'; exact ⟨.inf w w', rfl⟩
    | sup _ _ h h' => obtain ⟨w, rfl⟩ := h; obtain ⟨w', rfl⟩ := h'; exact ⟨.sup w w', rfl⟩
    | map t _ h => obtain ⟨w, rfl⟩ := h; exact ⟨.map t w, rfl⟩
    | comap t _ h => obtain ⟨w, rfl⟩ := h; exact ⟨.comap t w, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | gen a => exact .gen ⟨a, rfl⟩
    | bot ι => exact .bot ι
    | inf _ _ h h' => exact .inf h h'
    | sup _ _ h h' => exact .sup h h'
    | map t _ h => exact .map t h
    | comap t _ h => exact .comap t h

open CoreArithmeticEvalNs2 in
private theorem ConvexMeasureNs1716.convex_measure_eq_lem_5988 {ι : Type} [Fintype ι] (w : ConvexMeasureNs1716 R A ι) : ∃ d : CoreArithmeticNs1386 R (Option A) ι,
    ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by simp [ConvexMeasureNs1716.eval, CoreArithmeticNs1386.matrix_eq_lem_812]⟩
  | bot ι => exact ⟨.IsWittSubspaceLePred2 ι, fun M U => by simp [ConvexMeasureNs1716.eval, CoreArithmeticNs1386.core_arithmetic_eq_lem_2184]⟩
  | inf _ _ h h' =>
    obtain ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩ := And.intro h h'
    exact ⟨d.IsMatrixIffPred12 1 d', fun M U => by simp [ConvexMeasureNs1716.eval, CoreArithmeticNs1386.core_arithmetic_eq_of_matrix_lem_824, hd, hd']⟩
  | sup _ _ h h' =>
    obtain ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩ := And.intro h h'
    exact ⟨d.abs_eq_lem_14 d', fun M U => by simp [ConvexMeasureNs1716.eval, CoreArithmeticNs1386.core_arithmetic_eq_lem_8768, hd, hd']⟩
  | map t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨d.map t, fun M U => by simp [ConvexMeasureNs1716.eval, CoreArithmeticNs1386.core_arithmetic_eq_of_matrix_lem_12, hd]⟩
  | comap t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨(CoreArithmeticNs1386.pow none _).IsMatrixIffPred12 t d, fun M U => by
      simp [ConvexMeasureNs1716.eval, CoreArithmeticNs1386.core_arithmetic_eq_of_matrix_lem_824, CoreArithmeticNs1386.matrix_eq_lem_18, hd]⟩

open CoreArithmeticEvalNs2 in
private theorem CoreArithmeticNs3316.convex_measure_eq_lem_5988 {ι : Type} [Fintype ι] (e : CoreArithmeticNs3316 R A ι) : ∃ d : CoreArithmeticNs1386 R A ι, d.CoreArithmeticEvalNs ∧
    ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, CoreArithmeticNs1386.matrix_surj_eq_lem a, fun M U => by simp [CoreArithmeticNs3316.eval, CoreArithmeticNs1386.matrix_eq_lem_812]⟩
  | convex_measure_eq_lem_4092 _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, ⟨d', o', hd'⟩⟩ := And.intro h h'
    exact ⟨d.convex_measure_eq_lem_4092 d', o.convex_measure_eq_lem_4092 o', fun M U => by simp [CoreArithmeticNs3316.eval, CoreArithmeticNs1386.core_arithmetic_eq_lem_15138, hd, hd']⟩
  | map t ht _ h =>
    obtain ⟨d, o, hd⟩ := h
    exact ⟨d.map t, o.map (surj_iff_of_matrix_lem.1 ht), fun M U => by
      simp [CoreArithmeticNs3316.eval, CoreArithmeticNs1386.core_arithmetic_eq_of_matrix_lem_12, hd]⟩
  | IsMatrixIffPred12 t _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, ⟨d', o', hd'⟩⟩ := And.intro h h'
    exact ⟨d.IsMatrixIffPred12 t d', o.IsMatrixIffPred12 t o', fun M U => by
      simp [CoreArithmeticNs3316.eval, CoreArithmeticNs1386.core_arithmetic_eq_of_matrix_lem_824, hd, hd']⟩

theorem ConvexMeasureNs1716.mvpoly_poly_abs_eq_lem {ι : Type} [Fintype ι] (w : ConvexMeasureNs1716 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit),
        w.eval U = (CoreArithmeticNs170.Sub.coreArithmeticDef_34 (fun j => (a j).elim ⊤ U) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 k ⊥).map p := by
  obtain ⟨d, hd⟩ := ConvexMeasureNs1716.convex_measure_eq_lem_5988.{u} w
  obtain ⟨n, m, a, k, p, -, h⟩ := CoreArithmeticEvalNs2.CoreArithmeticNs1386.polynomial_rings_exists_lem_2.{u} d
  exact ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem CoreArithmeticNs3316.mvpoly_poly_abs_eq_lem {ι : Type} [Fintype ι] (e : CoreArithmeticNs3316 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      CoreArithmeticEvalNs (Matrix.fromRows k p) ∧ ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit),
        e.eval U = (CoreArithmeticNs170.Sub.coreArithmeticDef_34 (fun j => U (a j)) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 k ⊥).map p := by
  obtain ⟨d, hd, he⟩ := CoreArithmeticNs3316.convex_measure_eq_lem_5988.{u} e
  obtain ⟨n, m, a, k, p, ho, h⟩ := CoreArithmeticEvalNs2.CoreArithmeticNs1386.polynomial_rings_exists_lem_2.{u} d
  exact ⟨n, m, a, k, p, surj_iff_of_matrix_lem.2 (ho hd), fun M U => (he M U).trans (h M U)⟩

theorem ConvexMeasureNs1716.core_arithmetic_eq_lem_4750 {ι : Type} [Fintype ι] (w : ConvexMeasureNs1716 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ∀ (M : ConvexMeasureNs826.{u} R) (U : A → M.Sub Unit), ConvexMeasureNs826.matrixLinearDef_900 (M := M) (w.eval U) =
        ConvexMeasureNs826.matrixLinearDef_900 (M := M) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun j => (a j).elim ⊤ U) -
          ConvexMeasureNs826.matrixLinearDef_900 (M := M) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := ConvexMeasureNs1716.mvpoly_poly_abs_eq_lem.{u} w
  refine ⟨n, m, a, Matrix.of fun r j => Matrix.fromRows k p r ((), j),
    Matrix.of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h M.toCoreArithmeticNs170 U, CoreArithmeticEvalNs2.core_arithmetic_eq_of_matrix_lem_396, CoreArithmeticNs170.Sub.matrix_eq_lem_1082, CoreArithmeticNs170.Sub.matrix_eq_lem_1082]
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

private theorem convex_measure_le_lem_920 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    ConvexMeasureNs2062.convexMeasureDef_34 (a ⊓ b) (a' ⊓ b') ≤ ConvexMeasureNs2062.convexMeasureDef_34 a a' + ConvexMeasureNs2062.convexMeasureDef_34 b b' := by
  have h := ConvexMeasureNs2062.mono_le_lem_122 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), ConvexMeasureNs2062.mono_le_lem_122 a a' b]
private theorem convex_measure_le_lem_3200 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    ConvexMeasureNs2062.convexMeasureDef_34 (a ⊔ b) (a' ⊔ b') ≤ ConvexMeasureNs2062.convexMeasureDef_34 a a' + ConvexMeasureNs2062.convexMeasureDef_34 b b' := by
  have h := ConvexMeasureNs2062.convex_measure_le_lem_3904 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), ConvexMeasureNs2062.convex_measure_le_lem_3904 a a' b]

theorem ConvexMeasureNs1716.convex_measure_exists_lem {ι : Type} [Fintype ι] (w : ConvexMeasureNs1716 R A ι) : ∃ (l : List A), ∀ (M : ConvexMeasureNs826.{u} R)
    (U V : A → M.Sub Unit), ConvexMeasureNs2062.convexMeasureDef_34 (L := M.Sub ι) (w.eval U) (w.eval V) ≤
      (l.map fun a => ConvexMeasureNs2062.convexMeasureDef_34 (U a) (V a)).sum := by
  induction w with
  | gen a => exact ⟨[a], fun M U V => by simp [ConvexMeasureNs1716.eval]⟩
  | bot ι => exact ⟨[], fun M U V => by simp [ConvexMeasureNs1716.eval, ConvexMeasureNs2062.convex_measure_eq_zero_lem_548]⟩
  | inf _ _ h h' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro h h'
    exact ⟨l ++ l', fun M U V => by
      rw [List.map_append, List.sum_append]
      exact (convex_measure_le_lem_920 _ _ _ _).trans (add_le_add (hl M U V) (hl' M U V))⟩
  | sup _ _ h h' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro h h'
    exact ⟨l ++ l', fun M U V => by
      rw [List.map_append, List.sum_append]
      exact (convex_measure_le_lem_3200 _ _ _ _).trans (add_le_add (hl M U V) (hl' M U V))⟩
  | map t _ h =>
    obtain ⟨l, hl⟩ := h
    exact ⟨l, fun M U V => (ConvexMeasureNs826.matrix_le_lem_242 t _ _).trans (hl M U V)⟩
  | comap t _ h =>
    obtain ⟨l, hl⟩ := h
    exact ⟨l, fun M U V => (ConvexMeasureNs826.convex_measure_le_of_matrix_lem_14 t _ _).trans (hl M U V)⟩
theorem submodule_le_lem_186 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : CoreArithmeticNs170.{u} ℚ) (U : κ → M.Sub Unit), CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v U = CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 ℚ v') U := by
  have hz : ∀ j i, ∃ z : ℤ, (z : ℚ) = (∏ j', ((v j' i).den : ℚ)) * v j i := fun j i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j' => (v j' i).den) (Finset.mem_univ j)
    refine ⟨c * (v j i).num, ?_⟩
    rw [← Nat.cast_prod, hc]
    push_cast
    linear_combination (-(c : ℚ)) * Rat.mul_den_eq_num (v j i)
  choose z hz using hz
  refine ⟨Matrix.of z, fun M U => Finset.sup_congr rfl fun i _ => ?_⟩
  have hd : IsUnit (∏ j', ((v j' i).den : ℚ)) :=
    isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (v j i).den_nz)
  rw [CoreArithmeticNs170.Sub.suppSumDef, CoreArithmeticNs170.Sub.suppSumDef, ← CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 hd]
  congr 1; ext j u; simp [hz]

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
  | convex_measure_eq_lem_4092 _ _ h h' => exact N.prop_fld_1266 _ h _ h'
  | map t ht _ h => exact convex_measure_mem_of_matrix_lem_2 N ht h
  | IsMatrixIffPred12 t _ _ h h' => exact N.core_arithmetic_prop_of_matrix_lem_134 t _ h _ h'
theorem abs_le_lem_318 {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (core_arithmetic_eq_lem_15176 : CoreArithmeticEvalNs v)
    {U : κ → N.toCoreArithmeticNs170.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v U ∈ N.L ρ := by
  rw [CoreArithmeticNs170.Sub.convex_measure_eq_of_matrix_lem_92]
  refine convex_measure_mem_of_matrix_lem_2 N ?_ (convex_measure_mem_lem_408 hU)
  obtain ⟨s, hs⟩ := core_arithmetic_eq_lem_15176
  refine ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩
  change ∑ p : Unit × κ, v j p.2 * s p.2 j' = ∑ i, v j i * s i j'
  rw [Fintype.sum_prod_type]; simp
def GeneralPosition (U : A → N.toCoreArithmeticNs170.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : CoreArithmeticNs3316 R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end ConvexMeasureNs1682

theorem CoreArithmeticNs3316.matrix_exists_lem_40 {ι : Type} [Fintype ι] (e : CoreArithmeticNs3316 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      CoreArithmeticEvalNs v ∧ CoreArithmeticEvalNs v' ∧ ∀ (N : ConvexMeasureNs1682.{u} R) (U : A → N.toCoreArithmeticNs170.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.convex_measure_eq_lem_7024 (e.eval U) = N.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun j => U (a j)) - N.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, ho, h⟩ := CoreArithmeticNs3316.mvpoly_poly_abs_eq_lem.{u} e
  refine ⟨n, m, a, Matrix.of fun r j => Matrix.fromRows k p r ((), j),
    Matrix.of fun r j => k r ((), j), ho.det_ne_zero_of_lin_indep_lem, ho.IsAbsPropPred.det_ne_zero_of_lin_indep_lem, fun N U hU => ?_⟩
  have hS := ConvexMeasureNs1682.abs_le_lem_318 N ho.det_ne_zero_of_lin_indep_lem fun j => hU (a j)
  rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_1082] at hS
  rw [h N.toCoreArithmeticNs170 U, CoreArithmeticEvalNs2.core_arithmetic_eq_of_matrix_lem_602 N _ k p hS, CoreArithmeticNs170.Sub.matrix_eq_lem_1082,
    CoreArithmeticNs170.Sub.matrix_eq_lem_1082]
theorem CoreArithmeticNs3316.convex_measure_eq_of_matrix_lem_130 (N N' : ConvexMeasureNs1682.{u} R) (U : A → N.toCoreArithmeticNs170.Sub Unit) (U' : A → N'.toCoreArithmeticNs170.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), CoreArithmeticEvalNs v →
      N'.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun j => U' (a j)) = c * N.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : CoreArithmeticNs3316 R A ι) : N'.convex_measure_eq_lem_7024 (e.eval U') = c * N.convex_measure_eq_lem_7024 (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have key : ∀ f : CoreArithmeticNs3316 R A ι, N'.convex_measure_eq_lem_7024 (f.eval U') = c * N.convex_measure_eq_lem_7024 (f.eval U) := fun f => by
    obtain ⟨n, m, a, v, v', core_arithmetic_eq_lem_15176, hv', hf⟩ := CoreArithmeticNs3316.matrix_exists_lem_40.{u} f
    rw [hf N U hU, hf N' U' hU', h v a core_arithmetic_eq_lem_15176, h v' a hv', mul_sub]
  have r : ∀ (N : ConvexMeasureNs1682.{u} R) (V : A → N.toCoreArithmeticNs170.Sub Unit), (∀ a, V a ∈ N.L Unit) →
      N.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (N.convex_measure_eq_lem_7024 (e.eval V) - N.convex_measure_eq_lem_7024 ((CoreArithmeticNs3316.IsMatrixIffPred12 1 e e').eval V)) := fun N V hV => by
    simp only [CoreArithmeticNs3316.eval, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]
    exact ConvexMeasureNs1682.convex_measure_eq_lem_6992 ⟨_, N.core_arithmetic_le_lem_10 hV e⟩ ⟨_, N.core_arithmetic_le_lem_10 hV e'⟩
  refine ⟨key e, ?_⟩
  rw [r N' U' hU', r N U hU, key, key, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]

end PlacedTensorLiouville
