module

public import Proofs.Measure.MeasureMatrixTendsto8
public import Proofs.Matrix.MatrixEnnrealCardLe
public import Proofs.Topology.TendstoEventuallyNhdsLe4

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249
universe u
variable {R : Type} [CommRing R] {A B : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
open AuxStruct26 AuxStruct26.Sub

omit [Fintype κ] in
theorem matrix_iff_lem_13 [DecidableEq κ] {t : Matrix κ ι R} : AuxNs3403 t ↔ ∃ s : Matrix ι κ R, t * s = 1 := by
  refine exists_congr fun s => ?_
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun j j' => ?_
  rw [Matrix.one_apply]
  congr!

omit [Fintype κ] in
theorem aux_lem_24944 {f : κ → ι} (hf : Function.Injective f) : AuxNs3403 (matrixDef_26 R f) := by
  classical
  exact ⟨(matrixDef_26 R f).transpose, fun j j' => by rw [matrix_eq_lem_219 hf, Matrix.one_apply]⟩

theorem matrix_lem_91 [DecidableEq κ] (t : Matrix κ ι R) : AuxNs3403 (Matrix.fromCols t (1 : Matrix κ κ R)) :=
  matrix_iff_lem_13.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩

theorem AuxStruct26.Sub.eq_of_matrix_lem_617 {M : AuxStruct26.{u} R} {t : Matrix κ ι R} (h : AuxNs3403 t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := matrix_iff_lem_13.1 h
  exact aux_eq_lem_240 hs U

namespace aux_sym_8988

def auxDef_3046 (f : A → B) : ∀ {ι : Type} [Fintype ι], aux_sym_8988 R A ι → aux_sym_8988 R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @aux_sym_8988.aux_sym_6126 _ _ _ _ _ _ _ e e' => .aux_sym_6126 (e.auxDef_3046 f) (e'.auxDef_3046 f)
  | _, _, @aux_sym_8988.map _ _ _ _ _ _ _ t h e => .map t h (e.auxDef_3046 f)
  | _, _, @aux_sym_8988.aux_sym_7234 _ _ _ _ _ _ _ t e e' => .aux_sym_7234 t (e.auxDef_3046 f) (e'.auxDef_3046 f)

variable {M : AuxStruct26.{u} R}

theorem eval_eq_lem_83 (f : A → B) (U : B → M.Sub Unit) (e : aux_sym_8988 R A ι) : (e.auxDef_3046 f).eval U = e.eval (U ∘ f) := by
  induction e with
  | gen a => rfl
  | aux_sym_6126 e e' ih ih' => simp only [auxDef_3046, eval, ih, ih']
  | map t h e ih => simp only [auxDef_3046, eval, ih]
  | aux_sym_7234 t e e' ih ih' => simp only [auxDef_3046, eval, ih, ih']

theorem aux_sym_1237 {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : aux_sym_8988 R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | aux_sym_6126 e e' ih ih' => exact aux_le_lem_2000 ih ih'
  | map t _ e ih => exact aux_lem_91 t ih
  | aux_sym_7234 t e e' ih ih' => exact inf_le_inf ih (aux_lem_427 t ih')

theorem eval_eq_lem_3 (V : M.Sub Unit) (e : aux_sym_8988 R A ι) : e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (aux_eq_lem_16223 V).symm
  | aux_sym_6126 e e' ih ih' => rw [eval, ih, ih', aux_eq_lem_568]
  | map t h e ih => rw [eval, ih, eq_of_matrix_lem_617 h]
  | aux_sym_7234 t e e' ih ih' => rw [eval, ih, ih', inf_eq_left.2 (iff_of_matrix_lem_7.1 (le_of_matrix_lem_94 t V))]

theorem aux_nonempty_lem_102 (a : A) (ι : Type) [Fintype ι] : Nonempty (aux_sym_8988 R A ι) := by
  refine Fintype.induction_empty_option (P := fun ι _ => Nonempty (aux_sym_8988 R A ι)) ?_ ?_ ?_ ι
  · intro α β _ e ⟨x⟩
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact ⟨x.map _ (aux_lem_24944 e.symm.injective)⟩
  · exact ⟨(aux_sym_8988.gen a).map _ (aux_lem_24944 (f := PEmpty.elim) fun x => x.elim)⟩
  · intro α _ ⟨x⟩
    exact ⟨(x.aux_sym_6126 (.gen a)).map _ (aux_lem_24944 (Equiv.optionEquivSumPUnit.{0} α).injective)⟩

theorem aux_lem_5412 (a : A) (ι : Type) [Fintype ι] :
    ∃ e : aux_sym_8988 R A ι, ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  obtain ⟨e⟩ := aux_nonempty_lem_102 (R := R) a ι
  exact ⟨e.auxDef_3046 fun _ => a, fun M U => by rw [eval_eq_lem_83]; exact eval_eq_lem_3 (U a) e⟩

theorem list_eval_le_lem_2 (e : aux_sym_8988 R A ι) : ∃ l : List A, ∀ (M : AuxStruct318.{u} R) (U V : A → M.toAuxStruct26.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | aux_sym_6126 e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append, eval, eval, M.aux_eq_lem_368]
    exact add_le_add (h M U V) (h' M U V)
  | map t _ e ih =>
    obtain ⟨l, h⟩ := ih
    exact ⟨l, fun M U V => (M.aux_le_lem_1306 t _ _).trans (h M U V)⟩
  | aux_sym_7234 t e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    exact (M.aux_le_lem_10618 _ _ _ _).trans (add_le_add (h M U V) ((M.le_of_matrix_lem_122 t _ _).trans (h' M U V)))

variable {M : AuxStruct318.{u} R}

theorem eval_ne_lem {U V : A → M.toAuxStruct26.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : aux_sym_8988 R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨l, hl⟩ := e.list_eval_le_lem_2
  refine ne_top_of_le_ne_top ?_ (hl M U V)
  clear hl
  induction l with
  | nil => simp
  | cons a l ih => simpa using ⟨h a, ih⟩

theorem eval_of_filter_lem {α : Type} {l : Filter α} {U V : α → A → M.toAuxStruct26.Sub Unit}
    (h : ∀ a, M.aux_sym_7087 l (fun x => U x a) fun x => V x a) (e : aux_sym_8988 R A ι) :
    M.aux_sym_7087 l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := e.list_eval_le_lem_2
  refine .of_tendsto_eventually_lem_3 ?_ (.of_forall fun x => hs M (U x) (V x))
  simpa using tendsto_list_sum s fun a _ => h a

theorem eventually_eval_le_of_filter_lem {M : AuxStruct26.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : aux_sym_8988 R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => exact (h a).mono fun x hx => (aux_eq_lem_16223 _).trans_le hx
  | aux_sym_6126 e e' ih ih' => exact (ih.and ih').mono fun x hx => (aux_eq_lem_568 _).trans_le (aux_le_lem_2000 hx.1 hx.2)
  | map t ht e ih => exact ih.mono fun x hx => (eq_of_matrix_lem_617 ht _).symm.trans_le (aux_lem_91 t hx)
  | aux_sym_7234 t e e' ih ih' =>
    exact (ih.and ih').mono fun x hx => le_inf hx.1 ((iff_of_matrix_lem_7.1 (le_of_matrix_lem_94 t _)).trans (aux_lem_427 t hx.2))
end aux_sym_8988

theorem AuxStruct318.matrix_lem_10 (M : AuxStruct318.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : AuxNs3403 (Matrix.fromRows k p)) {P : M.toAuxStruct26.Sub ι} {V : M.toAuxStruct26.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ aux_sym_254 k ⊥).map p) (V.pow κ) := by
  classical
  have hle : V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) := (eq_of_matrix_lem_617 h V).symm.trans_le (aux_lem_91 _ hV)
  have hfst : (P.map (Matrix.fromRows k p)).map (matrixDef_26 R Sum.inl) = P.map k := by
    rw [Sub.aux_eq_lem_195, eq_of_matrix_lem_103]; rfl
  have aux_sym_5181 : P.map (Matrix.fromRows k p) ⊓ aux_sym_254 (matrixDef_26 R Sum.inl) ⊥ =
      ((P ⊓ aux_sym_254 k ⊥).map p).map (Matrix.fromRows 0 1) := by
    rw [← eq_of_matrix_lem_378, Sub.aux_eq_lem_255, eq_of_matrix_lem_103, Sub.aux_eq_lem_195, Matrix.fromRows_mul, Matrix.zero_mul,
      Matrix.one_mul]
    refine aux_eq_lem_16641 fun y => exists_congr fun x => and_congr_right fun hx => ?_
    rw [aux_sym_7577, aux_sym_7577, aux_sym_2933, show aux_sym_47 M.W k x = 0 from hx.2]
  have hsplit : Matrix.fromCols (0 : Matrix κ μ R) (1 : Matrix κ κ R) *
      Matrix.fromRows (0 : Matrix μ κ R) (1 : Matrix κ κ R) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  rw [M.eq_of_matrix_lem_835 (matrixDef_26 R Sum.inl) hle, hfst, eq_of_matrix_lem_617 (aux_lem_24944 Sum.inl_injective), aux_sym_5181,
    M.eq_of_matrix_lem_12 (Matrix.fromRows 0 1), eq_of_matrix_lem_463 hsplit]

end aux_sym_4249
