module
public import Proofs.General.AuxModule46
import Proofs.Matrix.MatrixSubmoduleTendstoEq2
import Proofs.Matrix.MatrixSubmoduleFinsetEq4
import Proofs.Matrix.MatrixEvalDefs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

abbrev aux_sym_9362 (R : Type) [CommRing R] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι R := t.map (↑)

def AuxNs3403 {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ R) : Prop :=
  ∃ s : Matrix κ ρ R, ∀ j j', (v * s) j j' = open Classical in if j = j' then 1 else 0

private theorem matrix_iff_lem_11 {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ]
    {v : Matrix ρ κ R} : AuxNs3403 v ↔ ∃ s : Matrix κ ρ R, v * s = 1 := by
  refine exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => ?_, fun h j j' => ?_⟩ <;>
    simp only [h, Matrix.one_apply] <;> split_ifs <;> rfl

private theorem iff_of_matrix_lem_29 {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : AuxNs3403 v ↔ Function.Surjective (aux_sym_47 R v) := by
  classical
  rw [matrix_iff_lem_11]
  refine ⟨fun ⟨s, hs⟩ y => ⟨aux_sym_47 R s y, by rw [aux_sym_2966, hs, aux_sym_324]⟩, fun h => ?_⟩
  choose x hx using fun j : ρ => h (Pi.single j 1)
  refine ⟨Matrix.of fun i j => x j i, Matrix.ext fun j j' => ?_⟩
  simpa [Matrix.mul_apply, aux_sym_9294, Pi.single_apply, Matrix.one_apply] using congrFun (hx j') j

private theorem AuxNs3403.aux_sym_3327 {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : AuxNs3403 t) : AuxNs3403 (Matrix.of fun r j => t r ((), j)) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨Matrix.of fun j r => s ((), j) r, fun j j' => Eq.trans ?_ (hs j j')⟩
  change ∑ i, t j ((), i) * s ((), i) j' = ∑ q, t j q * s q j'
  rw [Fintype.sum_prod_type]; simp

private theorem AuxNs3403.aux_decl_293 {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : AuxNs3403 (Matrix.fromRows k p)) : AuxNs3403 k := by
  obtain ⟨s, hs⟩ := h
  refine ⟨Matrix.of fun i j => s i (.inl j), fun j j' => (hs (.inl j) (.inl j')).trans ?_⟩
  by_cases h : j = j' <;> simp [h]

namespace AuxStruct26
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R}

def Sub.aux_decl_369 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.aux_sym_139 (fun j => v j i) (U i)

theorem Sub.eq_of_matrix_lem_548 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.aux_decl_369 v U = (Sub.aux_decl_151 U).map fun j (p : Unit × κ) => v j p.2 := Subtype.ext <| by
  rw [Sub.aux_decl_369, Sub.eq_of_finset_lem_355, Finset.sup_univ_eq_iSup]
  exact AuxNs2399.matrix_i_sup_lem v U
theorem Sub.aux_lem_36 {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.aux_decl_369 v U).map p = Sub.aux_decl_369 (p * v) U := by
  rw [eq_of_matrix_lem_548, eq_of_matrix_lem_548]
  exact aux_eq_lem_195 p _ _

private theorem Sub.matrix_eq_lem_120 {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.aux_decl_151 U).map t = Sub.aux_decl_369 (Matrix.of fun r j => t r ((), j)) U := by
  rw [eq_of_matrix_lem_548]; rfl
end AuxStruct26

theorem aux_sym_3844.i_sup_eq_of_matrix_lem_4 {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (AuxStruct26.Sub.aux_decl_369 v U : M.Sub ρ) = ⨆ i, AuxStruct26.Sub.aux_sym_139 (fun j => v j i) (U i) := by
  rw [AuxStruct26.Sub.eq_of_matrix_lem_548]
  exact (aux_sym_3844.matrix_i_sup_lem v U).symm

inductive AuxNs5377 (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : AuxNs5377 R A Unit
  | bot (ι : Type) [Fintype ι] : AuxNs5377 R A ι
  | inf {ι : Type} [Fintype ι] (w w' : AuxNs5377 R A ι) : AuxNs5377 R A ι
  | sup {ι : Type} [Fintype ι] (w w' : AuxNs5377 R A ι) : AuxNs5377 R A ι
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : AuxNs5377 R A ι) : AuxNs5377 R A κ
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : AuxNs5377 R A κ) : AuxNs5377 R A ι

inductive aux_sym_8988 (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : aux_sym_8988 R A Unit
  | aux_sym_6126 {ι κ : Type} [Fintype ι] [Fintype κ] (e : aux_sym_8988 R A ι) (e' : aux_sym_8988 R A κ) : aux_sym_8988 R A (ι ⊕ κ)
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (h : AuxNs3403 t) (e : aux_sym_8988 R A ι) : aux_sym_8988 R A κ
  | aux_sym_7234 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (e : aux_sym_8988 R A ι) (e' : aux_sym_8988 R A κ) :
      aux_sym_8988 R A ι

variable {R : Type} [CommRing R] {A : Type}

def AuxNs5377.eval {M : AuxStruct26.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], AuxNs5377 R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @AuxNs5377.bot _ _ _ _ _ => ⊥
  | _, _, @AuxNs5377.inf _ _ _ _ _ w w' => w.eval U ⊓ w'.eval U
  | _, _, @AuxNs5377.sup _ _ _ _ _ w w' => w.eval U ⊔ w'.eval U
  | _, _, @AuxNs5377.map _ _ _ _ _ _ _ t w => (w.eval U).map t
  | _, _, @AuxNs5377.comap _ _ _ _ _ _ _ t w => (w.eval U).aux_sym_254 t

def aux_sym_8988.eval {M : AuxStruct26.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], aux_sym_8988 R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @aux_sym_8988.aux_sym_6126 _ _ _ _ _ _ _ e e' => (e.eval U).aux_sym_6126 (e'.eval U)
  | _, _, @aux_sym_8988.map _ _ _ _ _ _ _ t _ e => (e.eval U).map t
  | _, _, @aux_sym_8988.aux_sym_7234 _ _ _ _ _ _ _ t e e' => e.eval U ⊓ (e'.eval U).aux_sym_254 t

theorem AuxStruct26.eval_iff_lem {M : AuxStruct26.{u} R} (U : A → M.Sub Unit) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    AuxStruct26.AuxNs457 (Set.range U) ι S ↔ ∃ w : AuxNs5377 R A ι, w.eval U = S := by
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

open MatrixEvalNs in
private theorem AuxNs5377.eval_eq_lem_108 {ι : Type} [Fintype ι] (w : AuxNs5377 R A ι) : ∃ d : AuxNs2430 R (Option A) ι,
    ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by simp [AuxNs5377.eval, AuxNs2430.eval_eq_lem_31]⟩
  | bot ι => exact ⟨.aux_decl_417 ι, fun M U => by simp [AuxNs5377.eval, AuxNs2430.eval_eq_lem_13]⟩
  | inf _ _ h h' =>
    obtain ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩ := And.intro h h'
    exact ⟨d.aux_sym_7234 1 d', fun M U => by simp [AuxNs5377.eval, AuxNs2430.eval_eq_of_matrix_lem_2, hd, hd']⟩
  | sup _ _ h h' =>
    obtain ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩ := And.intro h h'
    exact ⟨d.aux_decl_213 d', fun M U => by simp [AuxNs5377.eval, AuxNs2430.eval_eq_lem_45, hd, hd']⟩
  | map t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨d.map t, fun M U => by simp [AuxNs5377.eval, AuxNs2430.eval_eq_lem_5, hd]⟩
  | comap t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨(AuxNs2430.pow none _).aux_sym_7234 t d, fun M U => by
      simp [AuxNs5377.eval, AuxNs2430.eval_eq_of_matrix_lem_2, AuxNs2430.eval_eq_lem_2, hd]⟩

open MatrixEvalNs in
private theorem aux_sym_8988.eval_eq_lem_108 {ι : Type} [Fintype ι] (e : aux_sym_8988 R A ι) : ∃ d : AuxNs2430 R A ι, d.AuxNs3403 ∧
    ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, AuxNs2430.aux_lem_18541 a, fun M U => by simp [aux_sym_8988.eval, AuxNs2430.eval_eq_lem_31]⟩
  | aux_sym_6126 _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, ⟨d', o', hd'⟩⟩ := And.intro h h'
    exact ⟨d.aux_sym_6126 d', o.aux_sym_6126 o', fun M U => by simp [aux_sym_8988.eval, AuxNs2430.eval_eq_lem_78, hd, hd']⟩
  | map t ht _ h =>
    obtain ⟨d, o, hd⟩ := h
    exact ⟨d.map t, o.map (iff_of_matrix_lem_29.1 ht), fun M U => by
      simp [aux_sym_8988.eval, AuxNs2430.eval_eq_lem_5, hd]⟩
  | aux_sym_7234 t _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, ⟨d', o', hd'⟩⟩ := And.intro h h'
    exact ⟨d.aux_sym_7234 t d', o.aux_sym_7234 t o', fun M U => by
      simp [aux_sym_8988.eval, AuxNs2430.eval_eq_of_matrix_lem_2, hd, hd']⟩

theorem AuxNs5377.aux_lem_415 {ι : Type} [Fintype ι] (w : AuxNs5377 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit),
        w.eval U = (AuxStruct26.Sub.aux_decl_151 (fun j => (a j).elim ⊤ U) ⊓ AuxStruct26.Sub.aux_sym_254 k ⊥).map p := by
  obtain ⟨d, hd⟩ := AuxNs5377.eval_eq_lem_108.{u} w
  obtain ⟨n, m, a, k, p, -, h⟩ := MatrixEvalNs.AuxNs2430.aux_lem_89.{u} d
  exact ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem aux_sym_8988.aux_lem_415 {ι : Type} [Fintype ι] (e : aux_sym_8988 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      AuxNs3403 (Matrix.fromRows k p) ∧ ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit),
        e.eval U = (AuxStruct26.Sub.aux_decl_151 (fun j => U (a j)) ⊓ AuxStruct26.Sub.aux_sym_254 k ⊥).map p := by
  obtain ⟨d, hd, he⟩ := aux_sym_8988.eval_eq_lem_108.{u} e
  obtain ⟨n, m, a, k, p, ho, h⟩ := MatrixEvalNs.AuxNs2430.aux_lem_89.{u} d
  exact ⟨n, m, a, k, p, iff_of_matrix_lem_29.2 (ho hd), fun M U => (he M U).trans (h M U)⟩

theorem AuxNs5377.eval_lem_13 {ι : Type} [Fintype ι] (w : AuxNs5377 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ∀ (M : aux_sym_3844.{u} R) (U : A → M.Sub Unit), aux_sym_3844.aux_sym_6360 (M := M) (w.eval U) =
        aux_sym_3844.aux_sym_6360 (M := M) (AuxStruct26.Sub.aux_decl_369 v fun j => (a j).elim ⊤ U) -
          aux_sym_3844.aux_sym_6360 (M := M) (AuxStruct26.Sub.aux_decl_369 v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := AuxNs5377.aux_lem_415.{u} w
  refine ⟨n, m, a, Matrix.of fun r j => Matrix.fromRows k p r ((), j),
    Matrix.of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h M.toAuxStruct26 U, MatrixEvalNs.of_matrix_lem_175, AuxStruct26.Sub.matrix_eq_lem_120, AuxStruct26.Sub.matrix_eq_lem_120]
theorem AuxNs5377.tendsto_nhds_lem_231 {I : Type*} (l : Filter I) (M : I → aux_sym_3844.{u} R) (U : ∀ i, A → (M i).Sub Unit)
    (N : aux_sym_3844.{u} R) (V : A → N.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → Option A),
      Tendsto (fun i => aux_sym_3844.aux_sym_6360 (M := M i) (AuxStruct26.Sub.aux_decl_369 v fun j => (a j).elim ⊤ (U i))) l
        (𝓝 (aux_sym_3844.aux_sym_6360 (M := N) (AuxStruct26.Sub.aux_decl_369 v fun j => (a j).elim ⊤ V))))
    {ι : Type} [Fintype ι] (w : AuxNs5377 R A ι) :
    Tendsto (fun i => aux_sym_3844.aux_sym_6360 (M := M i) (w.eval (U i))) l (𝓝 (aux_sym_3844.aux_sym_6360 (M := N) (w.eval V))) := by
  obtain ⟨n, m, a, v, v', e⟩ := AuxNs5377.eval_lem_13.{u} w
  simp only [e]
  exact (h v a).sub (h v' a)

private theorem aux_le_lem_2142 {L : Type*} [Lattice L] [AuxStruct315 L] (a a' b b' : L) :
    AuxStruct315.aux_decl_247 (a ⊓ b) (a' ⊓ b') ≤ AuxStruct315.aux_decl_247 a a' + AuxStruct315.aux_decl_247 b b' := by
  have h := AuxStruct315.aux_le_lem_9678 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [AuxStruct315.aux_le_lem_7107 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), AuxStruct315.aux_le_lem_9678 a a' b]
private theorem aux_le_lem_7850 {L : Type*} [Lattice L] [AuxStruct315 L] (a a' b b' : L) :
    AuxStruct315.aux_decl_247 (a ⊔ b) (a' ⊔ b') ≤ AuxStruct315.aux_decl_247 a a' + AuxStruct315.aux_decl_247 b b' := by
  have h := AuxStruct315.aux_le_lem_9554 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [AuxStruct315.aux_le_lem_7107 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), AuxStruct315.aux_le_lem_9554 a a' b]

theorem AuxNs5377.list_eval_le_lem {ι : Type} [Fintype ι] (w : AuxNs5377 R A ι) : ∃ (l : List A), ∀ (M : aux_sym_3844.{u} R)
    (U V : A → M.Sub Unit), AuxStruct315.aux_decl_247 (L := M.Sub ι) (w.eval U) (w.eval V) ≤
      (l.map fun a => AuxStruct315.aux_decl_247 (U a) (V a)).sum := by
  induction w with
  | gen a => exact ⟨[a], fun M U V => by simp [AuxNs5377.eval]⟩
  | bot ι => exact ⟨[], fun M U V => by simp [AuxNs5377.eval, AuxStruct315.aux_sym_5233]⟩
  | inf _ _ h h' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro h h'
    exact ⟨l ++ l', fun M U V => by
      rw [List.map_append, List.sum_append]
      exact (aux_le_lem_2142 _ _ _ _).trans (add_le_add (hl M U V) (hl' M U V))⟩
  | sup _ _ h h' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro h h'
    exact ⟨l ++ l', fun M U V => by
      rw [List.map_append, List.sum_append]
      exact (aux_le_lem_7850 _ _ _ _).trans (add_le_add (hl M U V) (hl' M U V))⟩
  | map t _ h =>
    obtain ⟨l, hl⟩ := h
    exact ⟨l, fun M U V => (aux_sym_3844.le_of_matrix_lem_186 t _ _).trans (hl M U V)⟩
  | comap t _ h =>
    obtain ⟨l, hl⟩ := h
    exact ⟨l, fun M U V => (aux_sym_3844.le_of_matrix_lem_78 t _ _).trans (hl M U V)⟩
theorem aux_lem_21216 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : AuxStruct26.{u} ℚ) (U : κ → M.Sub Unit), AuxStruct26.Sub.aux_decl_369 v U = AuxStruct26.Sub.aux_decl_369 (aux_sym_9362 ℚ v') U := by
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
  rw [AuxStruct26.Sub.aux_sym_139, AuxStruct26.Sub.aux_sym_139, ← AuxStruct26.Sub.eq_of_matrix_lem_555 hd]
  congr 1; ext j u; simp [hz]

namespace AuxStruct262
variable (N : AuxStruct262.{u} R)
private theorem mem_of_matrix_lem_14 {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι R} (h : AuxNs3403 t)
    {S : N.toAuxStruct26.Sub ι} (hS : S ∈ N.L ι) : S.map t ∈ N.L κ := by
  classical
  obtain ⟨s, hs⟩ := matrix_iff_lem_11.1 h
  exact (N.map_mem' t s hs).1 S hS
theorem aux_lem_80 {U : A → N.toAuxStruct26.Sub Unit} (hU : ∀ a, U a ∈ N.L Unit) {ι : Type} [Fintype ι]
    (e : aux_sym_8988 R A ι) : e.eval U ∈ N.L ι := by
  induction e with
  | gen a => exact hU a
  | aux_sym_6126 _ _ h h' => exact N.fld_1620 _ h _ h'
  | map t ht _ h => exact mem_of_matrix_lem_14 N ht h
  | aux_sym_7234 t _ _ h h' => exact N.aux_sym_10104 t _ h _ h'
theorem aux_lem_4523 {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (aux_sym_6589 : AuxNs3403 v)
    {U : κ → N.toAuxStruct26.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : AuxStruct26.Sub.aux_decl_369 v U ∈ N.L ρ := by
  rw [AuxStruct26.Sub.eq_of_matrix_lem_548]
  refine mem_of_matrix_lem_14 N ?_ (aux_mem_lem_2124 hU)
  obtain ⟨s, hs⟩ := aux_sym_6589
  refine ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩
  change ∑ p : Unit × κ, v j p.2 * s p.2 j' = ∑ i, v j i * s i j'
  rw [Fintype.sum_prod_type]; simp
def AuxStruct27 (U : A → N.toAuxStruct26.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : aux_sym_8988 R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end AuxStruct262

theorem aux_sym_8988.matrix_eval_eq_lem {ι : Type} [Fintype ι] (e : aux_sym_8988 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      AuxNs3403 v ∧ AuxNs3403 v' ∧ ∀ (N : AuxStruct262.{u} R) (U : A → N.toAuxStruct26.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.aux_sym_10069 (e.eval U) = N.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun j => U (a j)) - N.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, ho, h⟩ := aux_sym_8988.aux_lem_415.{u} e
  refine ⟨n, m, a, Matrix.of fun r j => Matrix.fromRows k p r ((), j),
    Matrix.of fun r j => k r ((), j), ho.aux_sym_3327, ho.aux_decl_293.aux_sym_3327, fun N U hU => ?_⟩
  have hS := AuxStruct262.aux_lem_4523 N ho.aux_sym_3327 fun j => hU (a j)
  rw [← AuxStruct26.Sub.matrix_eq_lem_120] at hS
  rw [h N.toAuxStruct26 U, MatrixEvalNs.eq_of_matrix_lem_631 N _ k p hS, AuxStruct26.Sub.matrix_eq_lem_120,
    AuxStruct26.Sub.matrix_eq_lem_120]
theorem aux_sym_8988.aux_eq_lem_13753 (N N' : AuxStruct262.{u} R) (U : A → N.toAuxStruct26.Sub Unit) (U' : A → N'.toAuxStruct26.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), AuxNs3403 v →
      N'.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun j => U' (a j)) = c * N.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : aux_sym_8988 R A ι) : N'.aux_sym_10069 (e.eval U') = c * N.aux_sym_10069 (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have key : ∀ f : aux_sym_8988 R A ι, N'.aux_sym_10069 (f.eval U') = c * N.aux_sym_10069 (f.eval U) := fun f => by
    obtain ⟨n, m, a, v, v', aux_sym_6589, hv', hf⟩ := aux_sym_8988.matrix_eval_eq_lem.{u} f
    rw [hf N U hU, hf N' U' hU', h v a aux_sym_6589, h v' a hv', mul_sub]
  have r : ∀ (N : AuxStruct262.{u} R) (V : A → N.toAuxStruct26.Sub Unit), (∀ a, V a ∈ N.L Unit) →
      N.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (N.aux_sym_10069 (e.eval V) - N.aux_sym_10069 ((aux_sym_8988.aux_sym_7234 1 e e').eval V)) := fun N V hV => by
    simp only [aux_sym_8988.eval, AuxStruct26.Sub.aux_lem_27450]
    exact AuxStruct262.ennreal_eq_lem_27 ⟨_, N.aux_lem_80 hV e⟩ ⟨_, N.aux_lem_80 hV e'⟩
  refine ⟨key e, ?_⟩
  rw [r N' U' hU', r N U hU, key, key, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]

end aux_sym_4249
