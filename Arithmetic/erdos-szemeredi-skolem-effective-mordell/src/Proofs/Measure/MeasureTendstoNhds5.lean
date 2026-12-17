module

public import Proofs.Measure.MeasureIntegralTendsto4
public import Proofs.Measure.MeasureSubmoduleFilterEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3844
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R}
open aux_sym_10020

private theorem dist_nnreal_lem_5 (V x y : M.F) : BddBelow (Set.range fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

private theorem aux_le_lem_1068 {L : Type*} [aux_sym_7861 L] {c d S : L} (hc : c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h : d ≤ S ∨ S ≤ d) : c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [.inr le_top, .inl bot_le, h]

namespace AuxNs3039
variable (C : M.AuxNs3039) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem aux_eq_lem_13361 (x : M.F) : aux_sym_6129 (C.aux_decl_612 x) (C.aux_decl_612 V) = aux_sym_6129 x V :=
  C.aux_eq_lem_8745 x fun j a => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [.inr le_top, .inl bot_le, (le_total a t).imp (V.anti ·) (V.anti ·)]

private theorem dist_nnreal_le_lem_4 {x : M.F} {A : ℝ≥0} (hx : aux_sym_6440.AuxNs381 x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.aux_decl_612 x) (C.aux_decl_612 y) := by
  classical
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a by
    simpa only [exists_or, exists_const] using hC j
  refine (aux_sym_6440.dist_nnreal_le_lem_25 (Finset.univ.image g) (2 * A) V x y).trans ?_
  have aux_sym_5944 := fun j a => aux_le_lem_1068 (hg j)
    (aux_sym_6440.aux_le_lem_10670 (aux_sym_6440.aux_lem_10757 (Finset.univ.image g) (2 * A)) V (g j) a)
  have hX := fun j a => aux_le_lem_1068 (hg j)
    (aux_sym_6440.le_of_nnreal_lem_152 _ hx V (Finset.mem_image_of_mem g (Finset.mem_univ j)) a)
  generalize aux_sym_6440.comp _ (aux_sym_6440.aux_lem_10757 (Finset.univ.image g) (2 * A)) V = Z at aux_sym_5944 hX ⊢
  have iso : dist (C.aux_decl_612 (y ⊞₂ Z)) (C.aux_decl_612 (x ⊞₂ Z)) = dist (y ⊞₂ Z) (x ⊞₂ Z) :=
    aux_sym_6440.dist_eq_lem_48 _ _ _ (C.aux_eq_lem_8745 _ hX)
  have box : ∀ z, C.aux_decl_612 (z ⊞₂ Z) = C.aux_decl_612 z ⊞₂ C.aux_decl_612 Z := fun z =>
    C.aux_sym_10573.aux_eq_lem_15705 (C.aux_eq_lem_8745 z aux_sym_5944)
  rw [dist_comm, ← iso, box, box, dist_comm]
  simpa only [dist_self, add_zero] using dist_lem_19 _ (C.aux_decl_612 Z) _ (C.aux_decl_612 Z)

theorem dist_nnreal_le_lem_7 (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.aux_decl_612 x) (C.aux_decl_612 y) := by
  have lim : Tendsto (fun n : ℕ => dist (C.aux_decl_612 x) (C.aux_decl_612 y) + 2 * dist x (x.aux_decl_133 n)) atTop
      (𝓝 (dist (C.aux_decl_612 x) (C.aux_decl_612 y))) := by
    simpa using ((aux_sym_6440.tendsto_nhds_lem_263 x).const_mul 2).const_add (dist (C.aux_decl_612 x) (C.aux_decl_612 y))
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := dist_nnreal_le_lem_4 C hC (aux_sym_6440.of_nnreal_lem_371 x n) y
  have h₂ : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x (x.aux_decl_133 n) ≤
      ⨅ t : ℝ≥0, dist (x.aux_decl_133 n ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have := dist_lem_19 x (t • V) (x.aux_decl_133 n) (t • V)
    rw [dist_self, add_zero] at this
    linarith [ciInf_le (dist_nnreal_lem_5 V x y) t, dist_triangle (x ⊞₂ t • V) (x.aux_decl_133 n ⊞₂ t • V) (y ⊞₂ t • V)]
  have h₃ : dist (C.aux_decl_612 x) (C.aux_decl_612 (x.aux_decl_133 n)) ≤ dist x (x.aux_decl_133 n) := by
    simpa [AuxNs3039.aux_eq_lem_12887] using C.aux_sym_10573.aux_lem_6366.dist_le_mul x (x.aux_decl_133 n)
  linarith [dist_triangle_left (C.aux_decl_612 (x.aux_decl_133 n)) (C.aux_decl_612 y) (C.aux_decl_612 x)]
end AuxNs3039

theorem aux_eq_lem_8124 {W : M.F} (hW : (Set.range W.step).Finite) : ∃ (C : M.AuxNs3039) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.aux_decl_612 W = C.finsetDef_116 v := by
  obtain ⟨n, β, mono, top, eq⟩ := aux_sym_6440.i_sup_le_lem_24 hW
  let c : Fin (n + 2) → M.Sub Unit := Fin.snoc (fun i => W.step (β i)) ⊥
  have cast : ∀ i, c i.castSucc = W.step (β i) := fun i => Fin.snoc_castSucc ..
  have last : c (Fin.last _) = ⊥ := Fin.snoc_last ..
  have anti : Antitone c := fun i j h => by
    induction j using Fin.lastCases with
    | last => rw [last]; exact bot_le
    | cast j =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (h.trans_lt (Fin.castSucc_lt_last j)).ne
      rw [cast, cast]
      exact W.anti (mono.monotone (Fin.castSucc_le_castSucc_iff.1 h))
  refine ⟨⟨n + 1, c, anti, (cast 0).trans top, last⟩, β, fun j => ?_,
    AuxNs3039.aux_eq_lem_15703 _ (fun j => (cast j).le) fun j a ha => ?_⟩
  · induction j using Fin.lastCases with
    | last => exact .inl last
    | cast j => exact .inr ⟨_, cast j⟩
  · rw [eq a]
    refine iSup₂_le fun i hi => (cast i).ge.trans (anti ?_)
    exact Fin.succ_le_castSucc_iff.2 (mono.lt_iff_lt.1 (ha.trans_le hi))

theorem dist_lt_lem_4 (V : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (C : M.AuxNs3039) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.aux_decl_612 V) (C.finsetDef_116 v) < ε := by
  obtain ⟨W, fin, steps, aux_sym_3679⟩ := V.aux_lt_lem_152 hε
  obtain ⟨C, v, hC, e⟩ := aux_eq_lem_8124 fin
  refine ⟨C, v, fun j => ?_, ?_⟩
  · rcases hC j with h | ⟨a, h⟩
    · exact .inr (.inl h)
    · rw [h]; exact steps a
  · rw [← e]
    exact lt_of_le_of_lt (by simpa [AuxNs3039.aux_eq_lem_12887] using C.aux_sym_10573.aux_lem_6366.dist_le_mul V W) aux_sym_3679
end aux_sym_3844

end aux_sym_4249
