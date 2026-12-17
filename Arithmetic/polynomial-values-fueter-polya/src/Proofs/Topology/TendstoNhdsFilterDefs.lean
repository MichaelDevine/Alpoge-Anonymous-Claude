module

public import Proofs.Matrix.MatrixTendstoNhds4
public import Proofs.Measure.MeasureMatrixTendstoDefs3

@[expose] public section

open Filter Topology
open scoped ENNReal aux_sym_4249.aux_sym_3498
noncomputable section
namespace aux_sym_4249
universe u
open AuxStruct26 AuxStruct26.Sub aux_sym_8988

structure AuxNs2 {R : Type} [CommRing R] (M : AuxStruct328.{u} R) (A : Type) where
  U : A → M.toAuxStruct26.Sub Unit
  o : A
  σ : ℝ → A → A
  isom : ∀ s, AuxNs2406 U (U ∘ σ s)
  fld_18 : ∀ s t a, U (σ (s + t) a) = U (σ s (σ t a))
  fld_2615 : ∀ a, U (σ 0 a) = U a
  fin : ∀ a, M.rel (U a) (U o) ≠ ∞ ∧ M.rel (U o) (U a) ≠ ∞
  chain : ∀ s, 0 ≤ s → ∀ a, U a ≤ U (σ s a)
  ennreal_fld : ∀ s, 0 ≤ s → M.rel (U (σ s o)) (U o) = ENNReal.ofReal s

namespace AuxNs2
variable {R : Type} [CommRing R] {M : AuxStruct328.{u} R} {A : Type} (X : AuxNs2 M A) {ι κ : Type} [Fintype ι] [Fintype κ]

def L (ι : Type) [Fintype ι] : Sublattice (M.toAuxStruct26.Sub ι) where
  carrier := aux_decl_224 X.U ι
  supClosed' _ h _ h' := aux_mem_lem_1950 h h'
  infClosed' _ h _ h' := aux_mem_lem_2120 h h'

def auxDef_83 (s : ℝ) (S : X.L ι) : X.L ι :=
  ⟨((X.isom s).aux_mem_lem_2107 S.2).choose, aux_mem_lem_1562 ((X.isom s).aux_mem_lem_2107 S.2).choose_spec⟩

theorem aux_mem_lem_2455 (s : ℝ) (S : X.L ι) : (S.1, (X.auxDef_83 s S).1) ∈ aux_sym_38 X.U (X.U ∘ X.σ s) ι :=
  ((X.isom s).aux_mem_lem_2107 S.2).choose_spec

theorem aux_eq_lem_10612 {s : ℝ} {S : X.L ι} {S' : M.toAuxStruct26.Sub ι} (h : (S.1, S') ∈ aux_sym_38 X.U (X.U ∘ X.σ s) ι) :
    (X.auxDef_83 s S).1 = S' := (X.isom s).aux_lem_392 (X.aux_mem_lem_2455 s S) h

theorem aux_eq_lem_7536 (s t : ℝ) (S : X.L ι) : X.auxDef_83 (s + t) S = X.auxDef_83 s (X.auxDef_83 t S) := by
  refine Subtype.ext (X.aux_eq_lem_10612 ?_)
  rw [show X.U ∘ X.σ (s + t) = (X.U ∘ X.σ s) ∘ X.σ t from funext (X.fld_18 s t)]
  exact (X.isom s).aux_mem_lem_501 (X.aux_mem_lem_2455 t S) (X.aux_mem_lem_2455 s _)

theorem aux_eq_lem_11671 (S : X.L ι) : X.auxDef_83 0 S = S := by
  refine Subtype.ext (X.aux_eq_lem_10612 ?_)
  rw [show X.U ∘ X.σ 0 = X.U from funext X.fld_2615]
  exact S.2

def shift (s : ℝ) (ι : Type) [Fintype ι] : X.L ι ≃o X.L ι where
  toFun := X.auxDef_83 s
  invFun := X.auxDef_83 (-s)
  left_inv S := by rw [← aux_eq_lem_7536, neg_add_cancel, aux_eq_lem_11671]
  right_inv S := by rw [← aux_eq_lem_7536, add_neg_cancel, aux_eq_lem_11671]
  map_rel_iff' := (X.isom s).aux_sym_85 (X.aux_mem_lem_2455 s _) (X.aux_mem_lem_2455 s _)

theorem aux_eq_lem_14639 (s : ℝ) (a : A) :
    (X.auxDef_83 s ⟨(X.U a).pow ι, aux_mem_lem_2424 a⟩).1 = (X.U (X.σ s a)).pow ι := X.aux_eq_lem_10612 (aux_mem_lem_2424 a)

theorem aux_ne_lem_12 {S : M.toAuxStruct26.Sub ι} (hS : S ∈ X.L ι) :
    M.rel S ((X.U X.o).pow ι) ≠ ∞ ∧ M.rel ((X.U X.o).pow ι) S ≠ ∞ := by
  obtain ⟨e, he⟩ := eval_lt_of_ennreal_nnreal_lem hS zero_lt_one
  have aux_sym_7719 : edist S (e.eval X.U) ≠ ∞ := (he.trans ENNReal.one_lt_top).ne
  rw [← e.eval_eq_lem_3]
  constructor
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top aux_sym_7719 (aux_sym_3498.aux_le_lem_3030 _ _),
      e.eval_ne_lem fun a => (X.fin a).1⟩) (M.aux_le_lem_7259 _ _ _)
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨e.eval_ne_lem fun a => (X.fin a).2,
      ne_top_of_le_ne_top aux_sym_7719 (aux_sym_3498.aux_le_lem_7354 _ _)⟩) (M.aux_le_lem_7259 _ _ _)

theorem ennreal_card_eq_lem_4 {s : ℝ} (hs : 0 ≤ s) :
    M.rel ((X.U (X.σ s X.o)).pow ι) ((X.U X.o).pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  rw [M.card_eq_lem_202, X.ennreal_fld s hs, ENNReal.ofReal_mul hs, ENNReal.ofReal_natCast, mul_comm]

def auxDef_5020 : AuxStruct262.{u} R where
  toAuxStruct328 := M
  o := X.U X.o
  L := X.L
  aux_sym_2712 _ _ := aux_mem_lem_2424 X.o
  fin _ h := X.aux_ne_lem_12 h
  aux_sym_10104 t _ h _ h' := mem_of_matrix_lem_16 t h h'
  matrix_fld_12 t _ h _ h' := mem_of_matrix_lem_11 t h h'
  map_mem' _ s aux_sym_1270 :=
    ⟨fun _ h => mem_of_matrix_lem_4 (matrix_iff_lem_13.2 ⟨s, aux_sym_1270⟩) h, fun _ h => mem_of_matrix_lem_41 aux_sym_1270 h⟩
  fld_1620 _ h _ h' := aux_mem_lem_1539 h h'
  closed _ _ h hlim := aux_lem_8976.mem_of_tendsto (aux_sym_3498.tendsto_nhds_iff_of_filter_lem.2 hlim) (.of_forall h)
  shift := X.shift
  shift_add s t _ _ := X.aux_eq_lem_7536 s t
  fld_217 s _ _ S T := (X.isom s).aux_lem_343 (X.aux_mem_lem_2455 s S) (X.aux_mem_lem_2455 s T)
  fld_1308 s _ _ hs :=
    ⟨aux_le_lem_3819 (X.chain s hs) (X.aux_mem_lem_2455 s ⟨_, aux_mem_lem_2424 X.o⟩),
      (congrArg (M.rel · _) (X.aux_eq_lem_14639 s X.o)).trans (X.ennreal_card_eq_lem_4 hs)⟩
  aux_sym_10422 s _ _ _ _ t S B := X.aux_eq_lem_10612 (mem_of_matrix_lem_11 t (X.aux_mem_lem_2455 s S) (X.aux_mem_lem_2455 s B))
  matrix_fld_4 s _ _ _ _ t S B := X.aux_eq_lem_10612 (mem_of_matrix_lem_16 t (X.aux_mem_lem_2455 s S) (X.aux_mem_lem_2455 s B))
  matrix_fld r _ _ _ _ _ _ s aux_sym_1270 S :=
    ⟨X.aux_eq_lem_10612 (mem_of_matrix_lem_4 (matrix_iff_lem_13.2 ⟨s, aux_sym_1270⟩) (X.aux_mem_lem_2455 r S)),
      X.aux_eq_lem_10612 (mem_of_matrix_lem_41 aux_sym_1270 (X.aux_mem_lem_2455 r S))⟩
  fld_413 r _ _ _ _ S B := X.aux_eq_lem_10612 (aux_mem_lem_1539 (X.aux_mem_lem_2455 r S) (X.aux_mem_lem_2455 r B))

theorem aux_eq_lem_9248 (φ : ℝ) (ι : Type) [Fintype ι] : X.auxDef_5020.auxDef_3261 φ ι = (X.U (X.σ (-φ) X.o)).pow ι :=
  X.aux_eq_lem_14639 (-φ) X.o

theorem gen : X.auxDef_5020.AuxStruct27 X.U :=
  ⟨fun a => eval_mem_lem_2 (.gen a), fun _ _ _ hS _ hε => eval_lt_of_ennreal_nnreal_lem hS hε⟩

theorem aux_eq_lem_10305 (s : ℝ) (a : A) (h : X.U a ∈ X.auxDef_5020.L Unit) :
    (X.auxDef_5020.shift s Unit ⟨_, h⟩).1 = X.U (X.σ s a) := X.aux_eq_lem_10612 (eval_mem_lem_2 (.gen a))

theorem tendsto_nhds_of_filter_lem_6 {α : Type} {l : Filter α} {V V' : α → M.toAuxStruct26.Sub Unit}
    (h : ∀ a, M.aux_sym_7087 l (fun _ => X.U a) V) (h' : ∀ a, M.aux_sym_7087 l V' fun _ => X.U a) {S : M.toAuxStruct26.Sub ι}
    (hS : S ∈ X.L ι) : Tendsto (fun x => M.rel S ((V x).pow ι) + M.rel ((V' x).pow ι) S) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he⟩ := eval_lt_of_ennreal_nnreal_lem hS (ENNReal.half_pos hε.ne')
  have hlim : Tendsto (fun x => M.rel (e.eval X.U) ((V x).pow ι) + M.rel ((V' x).pow ι) (e.eval X.U)) l (𝓝 0) := by
    simpa only [eval_eq_lem_3, add_zero] using Tendsto.add (e.eval_of_filter_lem (V := fun x _ => V x) h)
      (e.eval_of_filter_lem (U := fun x _ => V' x) h')
  refine (ENNReal.tendsto_nhds_zero.1 hlim _ (ENNReal.half_pos hε.ne')).mono fun x hx => ?_
  calc _ ≤ M.rel S (e.eval X.U) + M.rel (e.eval X.U) ((V x).pow ι) +
        (M.rel ((V' x).pow ι) (e.eval X.U) + M.rel (e.eval X.U) S) :=
        add_le_add (M.aux_le_lem_7259 _ _ _) (M.aux_le_lem_7259 _ _ _)
    _ = edist S (e.eval X.U) + (M.rel (e.eval X.U) ((V x).pow ι) + M.rel ((V' x).pow ι) (e.eval X.U)) := by
        rw [aux_sym_3498.aux_eq_lem_3077]; ring
    _ ≤ ε / 2 + ε / 2 := add_le_add he.le hx
    _ = ε := ENNReal.add_halves ε

theorem aux_sym_939 (h : ∀ a, M.aux_sym_7087 atTop (fun _ => X.U a) fun φ : ℝ => X.U (X.σ φ X.o))
    (h' : ∀ a, M.aux_sym_7087 atTop (fun φ : ℝ => X.U (X.σ (-φ) X.o)) fun _ => X.U a) : X.auxDef_5020.AuxNs5212 where
  chain s hs _ _ S := aux_le_lem_3819 (X.chain s hs) (X.aux_mem_lem_2455 s S)
  tails S hS := by
    simp only [aux_eq_lem_9248, neg_neg]
    exact X.tendsto_nhds_of_filter_lem_6 h h' hS
end AuxNs2

end aux_sym_4249
