module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix262Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart13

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
  refine exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => ?_, fun h j j' => ?_⟩ <;>
    by_cases hj : j = j' <;> simp_all [Matrix.one_apply]

omit [Fintype κ] in
theorem matrix_eq_of_inj_lem_8 {f : κ → ι} (hf : Function.Injective f) : CoreArithmeticEvalNs (matrixDef_76 R f) := by
  classical exact matrix_inj_eq_lem_28.2 ⟨_, core_arithmetic_eq_of_inj_lem_82 hf⟩

theorem matrix_eq_lem_1922 [DecidableEq κ] (t : Matrix κ ι R) : CoreArithmeticEvalNs (Matrix.fromCols t (1 : Matrix κ κ R)) :=
  matrix_inj_eq_lem_28.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩

theorem CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_594 {M : CoreArithmeticNs170.{u} R} {t : Matrix κ ι R} (h : CoreArithmeticEvalNs t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := matrix_inj_eq_lem_28.1 h
  exact core_arithmetic_eq_of_matrix_lem_14 hs U

private theorem matrix_linear_le_of_matrix_lem_42 (M : CoreArithmeticNs3730.{u} R) (t : Matrix κ ι R) (B B' : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (B.tensorLiouvilleDef_10 t) (B'.tensorLiouvilleDef_10 t) ≤ M.rel B B' := by
  rw [← M.rel_map t (B.tensorLiouvilleDef_10 t) B', ← M.matrix_linear_eq_lem_12718 B B']
  exact M.convex_measure_le_lem_2076 (sup_le_sup_right (matrix_le_lem_4 t B) _) _

namespace CoreArithmeticNs3316
def absDef_136 (f : A → B) : ∀ {ι : Type} [Fintype ι], CoreArithmeticNs3316 R A ι → CoreArithmeticNs3316 R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @CoreArithmeticNs3316.convex_measure_eq_lem_4092 _ _ _ _ _ _ _ e e' => .convex_measure_eq_lem_4092 (e.absDef_136 f) (e'.absDef_136 f)
  | _, _, @CoreArithmeticNs3316.map _ _ _ _ _ _ _ t h e => .map t h (e.absDef_136 f)
  | _, _, @CoreArithmeticNs3316.IsMatrixIffPred12 _ _ _ _ _ _ _ t e e' => .IsMatrixIffPred12 t (e.absDef_136 f) (e'.absDef_136 f)

variable {M : CoreArithmeticNs170.{u} R}
theorem abs_le_lem_1480 (f : A → B) (U : B → M.Sub Unit) (e : CoreArithmeticNs3316 R A ι) : (e.absDef_136 f).eval U = e.eval (U ∘ f) := by
  induction e <;> simp only [absDef_136, eval, Function.comp_apply, *]

theorem core_arithmetic_le_lem_706 {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : CoreArithmeticNs3316 R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | convex_measure_eq_lem_4092 _ _ ih ih' => exact Sub.matrix_linear_le_lem_498 ih ih'
  | map t _ _ ih => exact Sub.matrix_le_lem_6 t ih
  | IsMatrixIffPred12 t _ _ ih ih' => exact inf_le_inf ih (Sub.matrix_le_lem_8 t ih')

theorem abs_eq_lem_16 (V : M.Sub Unit) (e : CoreArithmeticNs3316 R A ι) : e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (matrix_mem_lem_262 V).symm
  | convex_measure_eq_lem_4092 _ _ ih ih' => simp only [eval, ih, ih', matrix_eq_lem_128]
  | map t h _ ih =>
    simp only [eval, ih]
    exact CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_594 h V
  | IsMatrixIffPred12 t _ _ ih ih' =>
    simp only [eval, ih, ih']
    exact inf_eq_left.2 (Sub.matrix_iff_lem_18.1 (sum_le_of_matrix_lem_28 t V))

private theorem core_arithmetic_eq_of_inj_lem_16 (a : A) {ι κ : Type} [Fintype ι] [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) (he : ∃ e : CoreArithmeticNs3316 R A ι, ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι) :
    ∃ e : CoreArithmeticNs3316 R A κ, ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow κ :=
  let ⟨e, he⟩ := he
  ⟨.map _ (matrix_eq_of_inj_lem_8 hf) e, fun M U => by
    simp only [eval, he]
    exact CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_594 (matrix_eq_of_inj_lem_8 hf) _⟩

theorem fin_place_eq_of_prime_spectrum_lem (a : A) (ι : Type) [Fintype ι] :
    ∃ e : CoreArithmeticNs3316 R A ι, ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∃ e : CoreArithmeticNs3316 R A ι, ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι)
    (fun α β _ e h => ?_) (core_arithmetic_eq_of_inj_lem_16 a (f := PEmpty.elim) (fun x => x.elim)
      ⟨.gen a, fun M U => (matrix_mem_lem_262 _).symm⟩) (fun α _ ⟨e, he⟩ => ?_) ι
  · let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact core_arithmetic_eq_of_inj_lem_16 a e.symm.injective h
  · refine core_arithmetic_eq_of_inj_lem_16 a (Equiv.optionEquivSumPUnit.{0} α).injective
      ⟨e.convex_measure_eq_lem_4092 (.gen a), fun M U => ?_⟩
    simp only [eval, he, matrix_eq_lem_128, matrix_mem_lem_262]

theorem core_arithmetic_eq_lem_23732 (a : A) (ι : Type) [Fintype ι] : Nonempty (CoreArithmeticNs3316 R A ι) :=
  (fin_place_eq_of_prime_spectrum_lem.{0} (R := R) a ι).elim fun e _ => ⟨e⟩

theorem core_arithmetic_le_lem_556 (e : CoreArithmeticNs3316 R A ι) : ∃ l : List A, ∀ (M : CoreArithmeticNs3730.{u} R) (U V : A → M.toCoreArithmeticNs170.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | convex_measure_eq_lem_4092 _ _ ih ih' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro ih ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    simp only [eval, M.core_arithmetic_eq_lem_420, List.map_append, List.sum_append]
    exact add_le_add (hl M U V) (hl' M U V)
  | map t _ _ ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨l, fun M U V => le_trans ?_ (hl M U V)⟩
    simp only [eval, M.core_arithmetic_eq_of_matrix_lem_388]
    exact M.convex_measure_le_lem_3936 _ le_sup_left
  | IsMatrixIffPred12 t _ _ ih ih' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro ih ih'
    refine ⟨l ++ l', fun M U V => (M.core_arithmetic_le_lem_6790 _ _ _ _).trans ?_⟩
    simp only [List.map_append, List.sum_append]
    exact add_le_add (hl M U V) ((matrix_linear_le_of_matrix_lem_42 M t _ _).trans (hl' M U V))

variable {M : CoreArithmeticNs3730.{u} R}
theorem core_arithmetic_ne_lem_80 {U V : A → M.toCoreArithmeticNs170.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : CoreArithmeticNs3316 R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨s, hs⟩ := core_arithmetic_le_lem_556 e
  refine ne_top_of_le_ne_top ?_ (hs M U V)
  clear hs
  induction s with
  | nil => simp
  | cons a s ih => simpa only [List.map_cons, List.sum_cons] using ENNReal.add_ne_top.2 ⟨h a, ih⟩

theorem core_arithmetic_eq_lem_22860 {α : Type} {l : Filter α} {U V : α → A → M.toCoreArithmeticNs170.Sub Unit}
    (h : ∀ a, M.MatrixLinearExpansionNs l (fun x => U x a) fun x => V x a) (e : CoreArithmeticNs3316 R A ι) :
    M.MatrixLinearExpansionNs l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := core_arithmetic_le_lem_556 e
  refine CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_prop_of_tendsto_lem_26 ?_ (.of_forall fun x => hs M (U x) (V x))
  clear hs
  induction s with
  | nil => simpa using (tendsto_const_nhds : Tendsto (fun _ : α => (0 : ℝ≥0∞)) l (𝓝 0))
  | cons a s ih => simpa only [List.map_cons, List.sum_cons, add_zero] using (h a).add ih

theorem core_arithmetic_eventually_lem_40 {M : CoreArithmeticNs170.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : CoreArithmeticNs3316 R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => simpa only [eval, matrix_mem_lem_262] using h a
  | convex_measure_eq_lem_4092 _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx => (matrix_eq_lem_128 _).trans_le (Sub.matrix_linear_le_lem_498 hx.1 hx.2)
  | map t ht _ ih =>
    exact ih.mono fun x hx => (CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_594 ht _).symm.trans_le (Sub.matrix_le_lem_6 t hx)
  | IsMatrixIffPred12 t _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx =>
      le_inf hx.1 ((Sub.matrix_iff_lem_18.1 (sum_le_of_matrix_lem_28 t _)).trans (Sub.matrix_le_lem_8 t hx.2))
end CoreArithmeticNs3316

theorem CoreArithmeticNs3730.matrix_eq_lem_188 (M : CoreArithmeticNs3730.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : CoreArithmeticEvalNs (Matrix.fromRows k p)) {P : M.toCoreArithmeticNs170.Sub ι} {V : M.toCoreArithmeticNs170.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ tensorLiouvilleDef_10 k ⊥).map p) (V.pow κ) := by
  classical
  have hk : matrixDef_76 R (Sum.inl : μ → μ ⊕ κ) * Matrix.fromRows k p = k := by ext; simp [core_arithmetic_eq_of_matrix_lem_92]
  have hp : matrixDef_76 R (Sum.inr : κ → μ ⊕ κ) * Matrix.fromRows k p = p := by ext; simp [core_arithmetic_eq_of_matrix_lem_92]
  have hB : V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) :=
    (CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_594 h V).symm.trans_le (Sub.matrix_le_lem_6 _ hV)
  set K := tensorLiouvilleDef_10 (matrixDef_76 R (Sum.inl : μ → μ ⊕ κ)) (⊥ : M.toCoreArithmeticNs170.Sub μ)
  have det_exists_lem_30 : K ⊓ tensorLiouvilleDef_10 (matrixDef_76 R Sum.inr) ⊥ = ⊥ :=
    le_bot_iff.1 fun x hx => Sub.submodule_iff_lem_2.2 <| funext fun j => by
      rw [matrix_linear_iff_lem_16, core_arithmetic_iff_lem_32, core_arithmetic_iff_lem_32, Sub.submodule_iff_lem_2, Sub.submodule_iff_lem_2] at hx
      rcases j with i | i
      exacts [congrFun hx.1 i, congrFun hx.2 i]
  have hV' : (V.pow (μ ⊕ κ) ⊓ K).map (matrixDef_76 R Sum.inr) = V.pow κ := by
    refine le_antisymm ((Sub.matrix_le_lem_6 _ inf_le_left).trans (sum_le_of_matrix_lem_28 _ _)) fun y hy => ?_
    refine ⟨Sum.elim 0 y, ⟨submodule_iff_lem_6.2 fun j => ?_, core_arithmetic_iff_lem_32.2 (Sub.submodule_iff_lem_2.2 rfl)⟩,
      by rw [core_arithmetic_iff_lem_188]; rfl⟩
    rcases j with i | i
    exacts [V.1.zero_mem, submodule_iff_lem_6.1 hy i]
  rw [M.core_arithmetic_eq_of_matrix_lem_782 (matrixDef_76 R (Sum.inl : μ → μ ⊕ κ)) hB, Sub.matrix_eq_lem_46, hk,
    CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_594 (matrix_eq_of_inj_lem_8 Sum.inl_injective)]
  congr 1
  rw [M.matrix_linear_le_lem_34 (B' := V.pow _ ⊓ K) (le_antisymm (le_inf inf_le_left (le_inf inf_le_right
      (inf_le_left.trans inf_le_right))) (inf_le_inf_left _ inf_le_left)),
    ← M.core_arithmetic_eq_of_matrix_lem_630 (matrixDef_76 R (Sum.inr : κ → μ ⊕ κ))
      (le_bot_iff.1 ((inf_le_inf_right _ (sup_le inf_le_right inf_le_right)).trans det_exists_lem_30.le)),
    ← Sub.submodule_matrix_eq_lem_14, Sub.submodule_matrix_abs_lt_lem, hk, Sub.matrix_eq_lem_46, hp, hV']

end PlacedTensorLiouville
