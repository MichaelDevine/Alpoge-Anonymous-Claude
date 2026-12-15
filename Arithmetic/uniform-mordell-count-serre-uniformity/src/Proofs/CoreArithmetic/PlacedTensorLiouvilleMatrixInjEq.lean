module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix262
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLe
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart3

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville
universe u
variable {R : Type} [CommRing R] {A B : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

omit [Fintype κ] in
theorem matrix_inj_eq_lem_28 [DecidableEq κ] {t : Matrix κ ι R} : CoreArithmeticEvalNs t ↔ ∃ s : Matrix ι κ R, t * s = 1 := by
  refine exists_congr fun s => ?_
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun j j' => ?_
  rw [Matrix.one_apply]
  congr!

omit [Fintype κ] in
theorem matrix_eq_of_inj_lem_8 {f : κ → ι} (hf : Function.Injective f) : CoreArithmeticEvalNs (matrixDef_76 R f) := by
  classical
  exact ⟨(matrixDef_76 R f).transpose, fun j j' => by rw [core_arithmetic_eq_of_inj_lem_82 hf, Matrix.one_apply]⟩

theorem matrix_eq_lem_1922 [DecidableEq κ] (t : Matrix κ ι R) : CoreArithmeticEvalNs (Matrix.fromCols t (1 : Matrix κ κ R)) :=
  matrix_inj_eq_lem_28.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩

theorem CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_594 {M : CoreArithmeticNs170.{u} R} {t : Matrix κ ι R} (h : CoreArithmeticEvalNs t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := matrix_inj_eq_lem_28.1 h
  exact core_arithmetic_eq_of_matrix_lem_14 hs U

namespace CoreArithmeticNs3316

def absDef_136 (f : A → B) : ∀ {ι : Type} [Fintype ι], CoreArithmeticNs3316 R A ι → CoreArithmeticNs3316 R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @CoreArithmeticNs3316.convex_measure_eq_lem_4092 _ _ _ _ _ _ _ e e' => .convex_measure_eq_lem_4092 (e.absDef_136 f) (e'.absDef_136 f)
  | _, _, @CoreArithmeticNs3316.map _ _ _ _ _ _ _ t h e => .map t h (e.absDef_136 f)
  | _, _, @CoreArithmeticNs3316.IsMatrixIffPred12 _ _ _ _ _ _ _ t e e' => .IsMatrixIffPred12 t (e.absDef_136 f) (e'.absDef_136 f)

variable {M : CoreArithmeticNs170.{u} R}

theorem abs_le_lem_1480 (f : A → B) (U : B → M.Sub Unit) (e : CoreArithmeticNs3316 R A ι) : (e.absDef_136 f).eval U = e.eval (U ∘ f) := by
  induction e with
  | gen a => rfl
  | convex_measure_eq_lem_4092 e e' ih ih' => simp only [absDef_136, eval, ih, ih']
  | map t h e ih => simp only [absDef_136, eval, ih]
  | IsMatrixIffPred12 t e e' ih ih' => simp only [absDef_136, eval, ih, ih']

theorem core_arithmetic_le_lem_706 {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : CoreArithmeticNs3316 R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | convex_measure_eq_lem_4092 e e' ih ih' => exact matrix_linear_le_lem_498 ih ih'
  | map t _ e ih => exact matrix_le_lem_6 t ih
  | IsMatrixIffPred12 t e e' ih ih' => exact inf_le_inf ih (matrix_le_lem_8 t ih')

theorem abs_eq_lem_16 (V : M.Sub Unit) (e : CoreArithmeticNs3316 R A ι) : e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (matrix_mem_lem_262 V).symm
  | convex_measure_eq_lem_4092 e e' ih ih' => rw [eval, ih, ih', matrix_eq_lem_128]
  | map t h e ih => rw [eval, ih, core_arithmetic_eq_of_matrix_lem_594 h]
  | IsMatrixIffPred12 t e e' ih ih' => rw [eval, ih, ih', inf_eq_left.2 (matrix_iff_lem_18.1 (sum_le_of_matrix_lem_28 t V))]

theorem core_arithmetic_eq_lem_23732 (a : A) (ι : Type) [Fintype ι] : Nonempty (CoreArithmeticNs3316 R A ι) := by
  refine Fintype.induction_empty_option (P := fun ι _ => Nonempty (CoreArithmeticNs3316 R A ι)) ?_ ?_ ?_ ι
  · intro α β _ e ⟨x⟩
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact ⟨x.map _ (matrix_eq_of_inj_lem_8 e.symm.injective)⟩
  · exact ⟨(CoreArithmeticNs3316.gen a).map _ (matrix_eq_of_inj_lem_8 (f := PEmpty.elim) fun x => x.elim)⟩
  · intro α _ ⟨x⟩
    exact ⟨(x.convex_measure_eq_lem_4092 (.gen a)).map _ (matrix_eq_of_inj_lem_8 (Equiv.optionEquivSumPUnit.{0} α).injective)⟩

theorem fin_place_eq_of_prime_spectrum_lem (a : A) (ι : Type) [Fintype ι] :
    ∃ e : CoreArithmeticNs3316 R A ι, ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  obtain ⟨e⟩ := core_arithmetic_eq_lem_23732 (R := R) a ι
  exact ⟨e.absDef_136 fun _ => a, fun M U => by rw [abs_le_lem_1480]; exact abs_eq_lem_16 (U a) e⟩

theorem core_arithmetic_le_lem_556 (e : CoreArithmeticNs3316 R A ι) : ∃ l : List A, ∀ (M : CoreArithmeticNs3730.{u} R) (U V : A → M.toCoreArithmeticNs170.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | convex_measure_eq_lem_4092 e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append, eval, eval, M.core_arithmetic_eq_lem_420]
    exact add_le_add (h M U V) (h' M U V)
  | map t _ e ih =>
    obtain ⟨l, h⟩ := ih
    exact ⟨l, fun M U V => (M.convex_measure_le_of_mono_lem t _ _).trans (h M U V)⟩
  | IsMatrixIffPred12 t e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    exact (M.core_arithmetic_le_lem_6790 _ _ _ _).trans (add_le_add (h M U V) ((M.matrix_linear_le_of_matrix_lem_42 t _ _).trans (h' M U V)))

variable {M : CoreArithmeticNs3730.{u} R}

theorem core_arithmetic_ne_lem_80 {U V : A → M.toCoreArithmeticNs170.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : CoreArithmeticNs3316 R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨l, hl⟩ := e.core_arithmetic_le_lem_556
  refine ne_top_of_le_ne_top ?_ (hl M U V)
  clear hl
  induction l with
  | nil => simp
  | cons a l ih => simpa using ⟨h a, ih⟩

theorem core_arithmetic_eq_lem_22860 {α : Type} {l : Filter α} {U V : α → A → M.toCoreArithmeticNs170.Sub Unit}
    (h : ∀ a, M.MatrixLinearExpansionNs l (fun x => U x a) fun x => V x a) (e : CoreArithmeticNs3316 R A ι) :
    M.MatrixLinearExpansionNs l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := e.core_arithmetic_le_lem_556
  refine .core_arithmetic_prop_of_tendsto_lem_26 ?_ (.of_forall fun x => hs M (U x) (V x))
  simpa using tendsto_list_sum s fun a _ => h a

theorem core_arithmetic_eventually_lem_40 {M : CoreArithmeticNs170.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : CoreArithmeticNs3316 R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => exact (h a).mono fun x hx => (matrix_mem_lem_262 _).trans_le hx
  | convex_measure_eq_lem_4092 e e' ih ih' => exact (ih.and ih').mono fun x hx => (matrix_eq_lem_128 _).trans_le (matrix_linear_le_lem_498 hx.1 hx.2)
  | map t ht e ih => exact ih.mono fun x hx => (core_arithmetic_eq_of_matrix_lem_594 ht _).symm.trans_le (matrix_le_lem_6 t hx)
  | IsMatrixIffPred12 t e e' ih ih' =>
    exact (ih.and ih').mono fun x hx => le_inf hx.1 ((matrix_iff_lem_18.1 (sum_le_of_matrix_lem_28 t _)).trans (matrix_le_lem_8 t hx.2))
end CoreArithmeticNs3316

theorem CoreArithmeticNs3730.matrix_eq_lem_188 (M : CoreArithmeticNs3730.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : CoreArithmeticEvalNs (Matrix.fromRows k p)) {P : M.toCoreArithmeticNs170.Sub ι} {V : M.toCoreArithmeticNs170.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ tensorLiouvilleDef_10 k ⊥).map p) (V.pow κ) := by
  classical
  have hle : V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) := (core_arithmetic_eq_of_matrix_lem_594 h V).symm.trans_le (matrix_le_lem_6 _ hV)
  have hfst : (P.map (Matrix.fromRows k p)).map (matrixDef_76 R Sum.inl) = P.map k := by
    rw [Sub.matrix_eq_lem_46, core_arithmetic_eq_of_matrix_lem_92]; rfl
  have det_exists_lem_30 : P.map (Matrix.fromRows k p) ⊓ tensorLiouvilleDef_10 (matrixDef_76 R Sum.inl) ⊥ =
      ((P ⊓ tensorLiouvilleDef_10 k ⊥).map p).map (Matrix.fromRows 0 1) := by
    rw [← submodule_matrix_eq_lem_14, Sub.submodule_matrix_abs_lt_lem, core_arithmetic_eq_of_matrix_lem_92, Sub.matrix_eq_lem_46, Matrix.fromRows_mul, Matrix.zero_mul,
      Matrix.one_mul]
    refine submodule_iff_lem_212 fun y => exists_congr fun x => and_congr_right fun hx => ?_
    rw [matrix_eq_lem_2080, matrix_eq_lem_2080, matrix_eq_zero_lem_84, show arithmeticAction M.W k x = 0 from hx.2]
  have hsplit : Matrix.fromCols (0 : Matrix κ μ R) (1 : Matrix κ κ R) *
      Matrix.fromRows (0 : Matrix μ κ R) (1 : Matrix κ κ R) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  rw [M.core_arithmetic_eq_of_matrix_lem_782 (matrixDef_76 R Sum.inl) hle, hfst, core_arithmetic_eq_of_matrix_lem_594 (matrix_eq_of_inj_lem_8 Sum.inl_injective), det_exists_lem_30,
    M.matrix_linear_eq_of_matrix_lem_10 (Matrix.fromRows 0 1), core_arithmetic_eq_of_matrix_lem_464 hsplit]

end PlacedTensorLiouville
