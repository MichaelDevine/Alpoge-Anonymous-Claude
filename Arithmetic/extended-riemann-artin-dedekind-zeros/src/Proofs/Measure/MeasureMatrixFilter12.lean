module
public import Proofs.Measure.MeasureMatrixFilterDefs8

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

namespace aux_sym_6440
variable {L L' : Type*} [aux_sym_7861 L] [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

def AuxNs948 (x y : aux_sym_6440 L) : Prop := ∀ a b, val (f (x.step a) ⊓ f (y.step b)) = val (x.step a ⊓ y.step b)

variable {f}
theorem AuxNs948.aux_lem_575 {x y : aux_sym_6440 L} (h : AuxNs948 f x y) :
    dist (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) = dist x y := by
  have e : aux_decl_825 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) = aux_decl_825 x y :=
    eq_of_measure_lem_10 _ _ fun a b => by
      rw [aux_eq_lem_1601]
      exact (h a b).symm
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [aux_sym_6440.aux_sym_4449, aux_sym_6440.aux_sym_4449, e])

theorem AuxNs948.aux_eq_lem_12610 {x y : aux_sym_6440 L} (h : AuxNs948 f x y) :
    aux_decl_211 f aux_sym_6589 ht (x ⊞₂ y) = aux_decl_211 f aux_sym_6589 ht x ⊞₂ aux_decl_211 f aux_sym_6589 ht y :=
  eq_of_dist_lem_11 f aux_sym_6589 ht (h.aux_lem_575 aux_sym_6589 ht)

include aux_sym_6589 ht in
theorem AuxNs948.aux_lem_238 {x y : aux_sym_6440 L} (h : AuxNs948 f x y) (t : ℝ≥0) : AuxNs948 f (t • x) y := by
  intro a b
  rcases eq_or_ne t 0 with rfl | t0
  · simp only [aux_eq_lem_22, aux_lem_33349, ↓reduceIte, aux_sym_7735]
    split_ifs
    · rw [ht, top_inf_eq, top_inf_eq, aux_sym_6589]
    · rw [aux_eq_lem_5399 f aux_sym_6589, bot_inf_eq, bot_inf_eq, aux_sym_7861.val_bot, aux_sym_7861.val_bot]
  · rw [aux_sym_10291 t0]
    exact h _ b
end aux_sym_6440

namespace AuxStruct53
variable {K K' : Type} [Field K] [Field K'] (A : AuxStruct53 K)

structure AuxNs293 (N : aux_sym_3844.{0} K') (f : A.M.Sub Unit →o N.Sub Unit) (b : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) N) : Prop where
  aux_sym_6360 : ∀ S, aux_sym_3844.aux_sym_6360 (f S) = aux_sym_3844.aux_sym_6360 S
  top : f ⊤ = ⊤
  act : ∀ g S, (b.hom g).app Unit (f S) = f ((A.act.hom g).app Unit S)
  pair : ∀ x x' : aux_sym_1917 aux_sym_247, x.AuxNs392 → x'.AuxNs392 → aux_sym_6440.AuxNs948 f (A.F x) (A.F x')
  power : ∀ {m} (c : AuxNs6246 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K')
    (x : κ → Fin m → aux_sym_1917 aux_sym_247) (a : κ → ℝ), (∀ i j, (x i j).AuxNs6217 (c.I j)) →
    aux_sym_3844.aux_sym_6360 (M := N) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) (f ((A.F (c.pow (x i))).step (a i)))) =
      aux_sym_3844.aux_sym_6360 (M := N) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i)
        (f ((A.F (aux_sym_1917.listDef_84 (List.ofFn (x i)))).step (a i))))

variable {A} {N : aux_sym_3844.{0} K'} {f : A.M.Sub Unit →o N.Sub Unit} {b : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) N} (h : A.AuxNs293 N f b)

def AuxNs293.aux_decl_200 : AuxStruct53 K' where
  M := N
  mass := by
    show aux_sym_3844.aux_sym_6360 (⊤ : N.Sub Unit) = 1
    rw [← h.top, h.aux_sym_6360]
    exact A.mass
  F x := aux_sym_6440.aux_decl_211 f h.aux_sym_6360 h.top (A.F x)
  act := b.toAuxStruct247
  fld_1840 := b.aux_sym_6360
  aux_sym_9433 g x a hx := (h.act g _).trans (congrArg f (A.aux_sym_9433 g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a b => (h.pair x x' hx hx' a b).trans (e a b)⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, aux_sym_6440.eq_of_nnreal_lem_495]
  add I I' x x' hx hx' hd := by
    rw [A.add I I' x x' hx hx' hd]
    exact (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).aux_eq_lem_12610 h.aux_sym_6360 h.top
  lift ϱ I x hx := by
    have k := (h.pair _ x ⟨I, aux_sym_1917.aux_lem_28911 le_rfl⟩ ⟨I, hx⟩).aux_lem_238 h.aux_sym_6360 h.top ϱ
    rw [A.lift ϱ I x hx, k.aux_eq_lem_12610 h.aux_sym_6360 h.top, aux_sym_6440.eq_of_nnreal_lem_495]
  aux_sym_5311 ϱ I x x' hx hx' :=
    ((h.pair _ _ ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).aux_lem_575 h.aux_sym_6360 h.top).trans
      ((A.aux_sym_5311 ϱ I x x' hx hx').trans ((h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).aux_lem_575 h.aux_sym_6360 h.top).symm)
  power := h.power

end AuxStruct53

end aux_sym_4249
