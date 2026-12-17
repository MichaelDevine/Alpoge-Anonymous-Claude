module
public import Proofs.Measure.MeasureMatrixTendsto16
public import Proofs.Matrix.MatrixEnnrealCardLe2
public import Proofs.Topology.TendstoEventuallyNhdsLe11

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
  refine exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => ?_, fun h j j' => ?_⟩ <;>
    by_cases hj : j = j' <;> simp_all [Matrix.one_apply]

omit [Fintype κ] in
theorem aux_lem_24944 {f : κ → ι} (hf : Function.Injective f) : AuxNs3403 (matrixDef_26 R f) := by
  classical exact matrix_iff_lem_13.2 ⟨_, matrix_eq_lem_219 hf⟩

theorem matrix_lem_91 [DecidableEq κ] (t : Matrix κ ι R) : AuxNs3403 (Matrix.fromCols t (1 : Matrix κ κ R)) :=
  matrix_iff_lem_13.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩

theorem AuxStruct26.Sub.eq_of_matrix_lem_617 {M : AuxStruct26.{u} R} {t : Matrix κ ι R} (h : AuxNs3403 t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := matrix_iff_lem_13.1 h
  exact aux_eq_lem_240 hs U

private theorem le_of_matrix_lem_122 (M : AuxStruct318.{u} R) (t : Matrix κ ι R) (B B' : M.toAuxStruct26.Sub κ) :
    M.rel (B.aux_sym_254 t) (B'.aux_sym_254 t) ≤ M.rel B B' := by
  rw [← M.rel_map t (B.aux_sym_254 t) B', ← M.aux_eq_lem_15046 B B']
  exact M.aux_le_lem_5168 (sup_le_sup_right (le_of_matrix_lem_3 t B) _) _

namespace aux_sym_8988
def auxDef_3046 (f : A → B) : ∀ {ι : Type} [Fintype ι], aux_sym_8988 R A ι → aux_sym_8988 R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @aux_sym_8988.aux_sym_6126 _ _ _ _ _ _ _ e e' => .aux_sym_6126 (e.auxDef_3046 f) (e'.auxDef_3046 f)
  | _, _, @aux_sym_8988.map _ _ _ _ _ _ _ t h e => .map t h (e.auxDef_3046 f)
  | _, _, @aux_sym_8988.aux_sym_7234 _ _ _ _ _ _ _ t e e' => .aux_sym_7234 t (e.auxDef_3046 f) (e'.auxDef_3046 f)

variable {M : AuxStruct26.{u} R}
theorem eval_eq_lem_83 (f : A → B) (U : B → M.Sub Unit) (e : aux_sym_8988 R A ι) : (e.auxDef_3046 f).eval U = e.eval (U ∘ f) := by
  induction e <;> simp only [auxDef_3046, eval, Function.comp_apply, *]

theorem aux_sym_1237 {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : aux_sym_8988 R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | aux_sym_6126 _ _ ih ih' => exact Sub.aux_le_lem_2000 ih ih'
  | map t _ _ ih => exact Sub.aux_lem_91 t ih
  | aux_sym_7234 t _ _ ih ih' => exact inf_le_inf ih (Sub.aux_lem_427 t ih')

theorem eval_eq_lem_3 (V : M.Sub Unit) (e : aux_sym_8988 R A ι) : e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (aux_eq_lem_16223 V).symm
  | aux_sym_6126 _ _ ih ih' => simp only [eval, ih, ih', aux_eq_lem_568]
  | map t h _ ih =>
    simp only [eval, ih]
    exact AuxStruct26.Sub.eq_of_matrix_lem_617 h V
  | aux_sym_7234 t _ _ ih ih' =>
    simp only [eval, ih, ih']
    exact inf_eq_left.2 (Sub.iff_of_matrix_lem_7.1 (le_of_matrix_lem_94 t V))

private theorem eval_eq_lem_20 (a : A) {ι κ : Type} [Fintype ι] [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) (he : ∃ e : aux_sym_8988 R A ι, ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι) :
    ∃ e : aux_sym_8988 R A κ, ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow κ :=
  let ⟨e, he⟩ := he
  ⟨.map _ (aux_lem_24944 hf) e, fun M U => by
    simp only [eval, he]
    exact AuxStruct26.Sub.eq_of_matrix_lem_617 (aux_lem_24944 hf) _⟩

theorem aux_lem_5412 (a : A) (ι : Type) [Fintype ι] :
    ∃ e : aux_sym_8988 R A ι, ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∃ e : aux_sym_8988 R A ι, ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι)
    (fun α β _ e h => ?_) (eval_eq_lem_20 a (f := PEmpty.elim) (fun x => x.elim)
      ⟨.gen a, fun M U => (aux_eq_lem_16223 _).symm⟩) (fun α _ ⟨e, he⟩ => ?_) ι
  · let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact eval_eq_lem_20 a e.symm.injective h
  · refine eval_eq_lem_20 a (Equiv.optionEquivSumPUnit.{0} α).injective
      ⟨e.aux_sym_6126 (.gen a), fun M U => ?_⟩
    simp only [eval, he, aux_eq_lem_568, aux_eq_lem_16223]

theorem aux_nonempty_lem_102 (a : A) (ι : Type) [Fintype ι] : Nonempty (aux_sym_8988 R A ι) :=
  (aux_lem_5412.{0} (R := R) a ι).elim fun e _ => ⟨e⟩

theorem list_eval_le_lem_2 (e : aux_sym_8988 R A ι) : ∃ l : List A, ∀ (M : AuxStruct318.{u} R) (U V : A → M.toAuxStruct26.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | aux_sym_6126 _ _ ih ih' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro ih ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    simp only [eval, M.aux_eq_lem_368, List.map_append, List.sum_append]
    exact add_le_add (hl M U V) (hl' M U V)
  | map t _ _ ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨l, fun M U V => le_trans ?_ (hl M U V)⟩
    simp only [eval, M.eq_of_matrix_lem_384]
    exact M.aux_le_lem_9646 _ le_sup_left
  | aux_sym_7234 t _ _ ih ih' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro ih ih'
    refine ⟨l ++ l', fun M U V => (M.aux_le_lem_10618 _ _ _ _).trans ?_⟩
    simp only [List.map_append, List.sum_append]
    exact add_le_add (hl M U V) ((le_of_matrix_lem_122 M t _ _).trans (hl' M U V))

variable {M : AuxStruct318.{u} R}
theorem eval_ne_lem {U V : A → M.toAuxStruct26.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : aux_sym_8988 R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨s, hs⟩ := list_eval_le_lem_2 e
  refine ne_top_of_le_ne_top ?_ (hs M U V)
  clear hs
  induction s with
  | nil => simp
  | cons a s ih => simpa only [List.map_cons, List.sum_cons] using ENNReal.add_ne_top.2 ⟨h a, ih⟩

theorem eval_of_filter_lem {α : Type} {l : Filter α} {U V : α → A → M.toAuxStruct26.Sub Unit}
    (h : ∀ a, M.aux_sym_7087 l (fun x => U x a) fun x => V x a) (e : aux_sym_8988 R A ι) :
    M.aux_sym_7087 l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := list_eval_le_lem_2 e
  refine AuxStruct318.aux_sym_7087.of_tendsto_eventually_lem_3 ?_ (.of_forall fun x => hs M (U x) (V x))
  clear hs
  induction s with
  | nil => simpa using (tendsto_const_nhds : Tendsto (fun _ : α => (0 : ℝ≥0∞)) l (𝓝 0))
  | cons a s ih => simpa only [List.map_cons, List.sum_cons, add_zero] using (h a).add ih

theorem eventually_eval_le_of_filter_lem {M : AuxStruct26.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : aux_sym_8988 R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => simpa only [eval, aux_eq_lem_16223] using h a
  | aux_sym_6126 _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx => (aux_eq_lem_568 _).trans_le (Sub.aux_le_lem_2000 hx.1 hx.2)
  | map t ht _ ih =>
    exact ih.mono fun x hx => (AuxStruct26.Sub.eq_of_matrix_lem_617 ht _).symm.trans_le (Sub.aux_lem_91 t hx)
  | aux_sym_7234 t _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx =>
      le_inf hx.1 ((Sub.iff_of_matrix_lem_7.1 (le_of_matrix_lem_94 t _)).trans (Sub.aux_lem_427 t hx.2))
end aux_sym_8988

theorem AuxStruct318.matrix_lem_10 (M : AuxStruct318.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : AuxNs3403 (Matrix.fromRows k p)) {P : M.toAuxStruct26.Sub ι} {V : M.toAuxStruct26.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ aux_sym_254 k ⊥).map p) (V.pow κ) := by
  classical
  have hk : matrixDef_26 R (Sum.inl : μ → μ ⊕ κ) * Matrix.fromRows k p = k := by ext; simp [eq_of_matrix_lem_103]
  have hp : matrixDef_26 R (Sum.inr : κ → μ ⊕ κ) * Matrix.fromRows k p = p := by ext; simp [eq_of_matrix_lem_103]
  have hB : V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) :=
    (AuxStruct26.Sub.eq_of_matrix_lem_617 h V).symm.trans_le (Sub.aux_lem_91 _ hV)
  set K := aux_sym_254 (matrixDef_26 R (Sum.inl : μ → μ ⊕ κ)) (⊥ : M.toAuxStruct26.Sub μ)
  have aux_sym_5181 : K ⊓ aux_sym_254 (matrixDef_26 R Sum.inr) ⊥ = ⊥ :=
    le_bot_iff.1 fun x hx => Sub.aux_sym_334.2 <| funext fun j => by
      rw [aux_iff_lem_49, aux_iff_lem_77, aux_iff_lem_77, Sub.aux_sym_334, Sub.aux_sym_334] at hx
      rcases j with i | i
      exacts [congrFun hx.1 i, congrFun hx.2 i]
  have hV' : (V.pow (μ ⊕ κ) ⊓ K).map (matrixDef_26 R Sum.inr) = V.pow κ := by
    refine le_antisymm ((Sub.aux_lem_91 _ inf_le_left).trans (le_of_matrix_lem_94 _ _)) fun y hy => ?_
    refine ⟨Sum.elim 0 y, ⟨aux_lem_614.2 fun j => ?_, aux_iff_lem_77.2 (Sub.aux_sym_334.2 rfl)⟩,
      by rw [aux_eq_lem_2384]; rfl⟩
    rcases j with i | i
    exacts [V.1.zero_mem, aux_lem_614.1 hy i]
  rw [M.eq_of_matrix_lem_835 (matrixDef_26 R (Sum.inl : μ → μ ⊕ κ)) hB, Sub.aux_eq_lem_195, hk,
    AuxStruct26.Sub.eq_of_matrix_lem_617 (aux_lem_24944 Sum.inl_injective)]
  congr 1
  rw [M.aux_eq_lem_146 (B' := V.pow _ ⊓ K) (le_antisymm (le_inf inf_le_left (le_inf inf_le_right
      (inf_le_left.trans inf_le_right))) (inf_le_inf_left _ inf_le_left)),
    ← M.eq_of_matrix_lem_661 (matrixDef_26 R (Sum.inr : κ → μ ⊕ κ))
      (le_bot_iff.1 ((inf_le_inf_right _ (sup_le inf_le_right inf_le_right)).trans aux_sym_5181.le)),
    ← Sub.eq_of_matrix_lem_378, Sub.aux_eq_lem_255, hk, Sub.aux_eq_lem_195, hp, hV']

end aux_sym_4249
