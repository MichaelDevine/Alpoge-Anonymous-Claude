import Proofs.Matrix.MatrixZmodPrime11

open Filter Topology
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238
open aux_sym_4249 aux_sym_4249.AuxNs4096

namespace AuxNs2001

variable {α L : Type} [aux_sym_7861 L]

theorem eval_eq_lem_4 (Θ : LatticeHom L L) (s : α → L) (x : aux_sym_7815 α) :
    Θ (x.eval s) = x.eval fun a => Θ (s a) := by
  induction x with
  | atom a => simp [aux_sym_7815.eval]
  | sup x y hx hy => simp [aux_sym_7815.eval, hx, hy]
  | inf x y hx hy => simp [aux_sym_7815.eval, hx, hy]

theorem eval_le_lem_24 {s t : α → L} (x : aux_sym_7815 α) (h : x.AuxNs366 fun a => s a ≤ t a) : x.eval s ≤ x.eval t := by
  induction x with
  | atom a => simpa [aux_sym_7815.eval, aux_sym_7815.AuxNs366] using h
  | sup x y hx hy =>
    simp only [aux_sym_7815.AuxNs366] at h
    simpa [aux_sym_7815.eval] using sup_le_sup (hx h.1) (hy h.2)
  | inf x y hx hy =>
    simp only [aux_sym_7815.AuxNs366] at h
    simpa [aux_sym_7815.eval] using inf_le_inf (hx h.1) (hy h.2)

theorem aux_lem_10056 {p q : α → Prop} (x : aux_sym_7815 α) (h : x.AuxNs366 p) (hpq : ∀ a, p a → q a) : x.AuxNs366 q := by
  induction x with
  | atom a => simpa [aux_sym_7815.AuxNs366] using hpq a (by simpa [aux_sym_7815.AuxNs366] using h)
  | sup x y hx hy =>
    simp only [aux_sym_7815.AuxNs366] at h ⊢
    exact ⟨hx h.1, hy h.2⟩
  | inf x y hx hy =>
    simp only [aux_sym_7815.AuxNs366] at h ⊢
    exact ⟨hx h.1, hy h.2⟩

end AuxNs2001

open AuxNs2001 in
theorem aux_lem_28681 (h : tendstoNhdsEvalDef) : AuxNs2001 := by
  intro α L _ x f g b hΘ
  have key : ∀ (f g : α → aux_sym_6440 L), (∀ ε > 0, AuxStruct315.val (x.eval fun a => (g a).step (b a)) ≤
      AuxStruct315.val (x.eval fun a => (f a).step (b a - ε))) →
      AuxStruct315.val (x.eval fun a => (g a).step (b a)) ≤ AuxStruct315.val (x.eval fun a => (f a).step (b a)) :=
    fun f g hfg => ge_of_tendsto (h x f b) (eventually_of_mem self_mem_nhdsWithin hfg)
  refine le_antisymm (key g f fun ε hε => ?_) (key f g fun ε hε => ?_)
  · obtain ⟨Θ, aux_sym_1515, aux_sym_3246⟩ := hΘ ε hε
    have hle : (x.eval fun a => Θ ((f a).step (b a))) ≤ x.eval fun a => (g a).step (b a - ε) :=
      eval_le_lem_24 x (aux_lem_10056 x aux_sym_3246 fun a ha => (ha (b a)).1)
    rw [← aux_sym_1515, eval_eq_lem_4]
    exact AuxStruct315.strict.monotone hle
  · obtain ⟨Θ, aux_sym_1515, aux_sym_3246⟩ := hΘ ε hε
    have hle : (x.eval fun a => (g a).step (b a)) ≤ Θ (x.eval fun a => (f a).step (b a - ε)) := by
      rw [eval_eq_lem_4]
      exact eval_le_lem_24 x (aux_lem_10056 x aux_sym_3246 fun a ha => (ha (b a)).2)
    exact (AuxStruct315.strict.monotone hle).trans_eq (aux_sym_1515 _)

end aux_sym_5167.aux_sym_10058.aux_sym_8238
