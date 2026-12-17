module

public import Proofs.Measure.MeasureIntegralTendsto7
public import Proofs.Measure.MeasureSubmoduleFilterEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3844
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R}
open aux_sym_10020

private theorem aux_le_lem_1068 {L : Type*} [aux_sym_7861 L] {c d S : L} (hc : c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h : d ≤ S ∨ S ≤ d) : c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [Or.inr le_top, Or.inl bot_le, h]

namespace AuxNs3039
variable (C : M.AuxNs3039) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem aux_eq_lem_13361 (x : M.F) : aux_sym_6129 (C.aux_decl_612 x) (C.aux_decl_612 V) = aux_sym_6129 x V := by
  refine C.aux_eq_lem_8745 x fun j a => ?_
  rcases hC j with h | h | ⟨b, h⟩ <;> rw [h]
  exacts [Or.inr le_top, Or.inl bot_le, (le_total a b).imp (V.anti ·) (V.anti ·)]

private theorem dist_nnreal_le_lem_4 {x : M.F} {A : ℝ≥0} (hx : aux_sym_6440.AuxNs381 x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.aux_decl_612 x) (C.aux_decl_612 y) := by
  have hg : ∀ j, ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a := fun j => by
    rcases hC j with h | h | ⟨a, h⟩
    exacts [⟨0, .inl h⟩, ⟨0, .inr (.inl h)⟩, ⟨a, .inr (.inr h)⟩]
  choose g hg using hg
  set s := Finset.univ.image g
  set W := aux_sym_6440.comp _ (aux_sym_6440.aux_lem_10757 s (2 * A)) V
  have hxW : ∀ j a, C.c j ≤ (x ⊞₂ W).step a ∨ (x ⊞₂ W).step a ≤ C.c j := fun j a =>
    aux_le_lem_1068 (hg j) (aux_sym_6440.le_of_nnreal_lem_152 s hx V (by simp [s]) a)
  have hW : ∀ j a, C.c j ≤ W.step a ∨ W.step a ≤ C.c j := fun j a =>
    aux_le_lem_1068 (hg j) (aux_sym_6440.aux_le_lem_10670 _ V (g j) a)
  have aux_sym_903 (z : M.F) : C.aux_decl_612 (z ⊞₂ W) = C.aux_decl_612 z ⊞₂ C.aux_decl_612 W := by
    simpa [aux_eq_lem_12887] using
      C.aux_sym_10573.aux_eq_lem_15705 (x := z) (y := W) (by simpa [aux_eq_lem_12887] using C.aux_eq_lem_8745 z hW)
  have hn (z : M.F) : aux_sym_2804 (C.aux_decl_612 z) = aux_sym_2804 z := by simpa [aux_eq_lem_12887] using C.aux_sym_10573.aux_eq_lem_13179 z
  have hdist : dist (x ⊞₂ W) (y ⊞₂ W) = dist (C.aux_decl_612 (x ⊞₂ W)) (C.aux_decl_612 (y ⊞₂ W)) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_lem, dist_lem, hn, hn, aux_sym_876 (C.aux_decl_612 _),
      C.aux_eq_lem_8745 _ hxW, aux_sym_876]
  refine (aux_sym_6440.dist_nnreal_le_lem_25 s (2 * A) V x y).trans ?_
  rw [hdist, aux_sym_903, aux_sym_903]
  simpa using dist_lem_19 (C.aux_decl_612 x) (C.aux_decl_612 W) (C.aux_decl_612 y) (C.aux_decl_612 W)

theorem dist_nnreal_le_lem_7 (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.aux_decl_612 x) (C.aux_decl_612 y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨z, A, -, hz, hxz⟩ := aux_sym_6440.dist_lt_lem x (half_pos hε)
  have hshift : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x z ≤
      ⨅ t : ℝ≥0, dist (z ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have h := dist_lem_19 x (t • V) z (t • V)
    rw [dist_self, add_zero] at h
    refine sub_le_iff_le_add.2 ((ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ t).trans ?_)
    linarith [dist_triangle (x ⊞₂ t • V) (z ⊞₂ t • V) (y ⊞₂ t • V)]
  linarith [C.dist_nnreal_le_lem_4 hC hz y, dist_triangle (C.aux_decl_612 z) (C.aux_decl_612 x) (C.aux_decl_612 y),
    dist_comm x z, (by simpa [aux_eq_lem_12887] using C.aux_sym_10573.aux_lem_6366.dist_le_mul z x :
      dist (C.aux_decl_612 z) (C.aux_decl_612 x) ≤ dist z x)]
end AuxNs3039

theorem aux_eq_lem_8124 {W : M.F} (hW : (Set.range W.step).Finite) :
    ∃ (C : M.AuxNs3039) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.aux_decl_612 W = C.finsetDef_116 v := by
  obtain ⟨n, β, hβ, htop, hrep⟩ := aux_sym_6440.i_sup_le_lem_24 hW
  let c : Fin (n + 2) → M.Sub Unit := fun k => ⨆ i : Fin (n + 1), ⨆ _ : (k : ℕ) ≤ i, W.step (β i)
  have aux_sym_1813 : ∀ (k : Fin (n + 2)) (i : Fin (n + 1)), (k : ℕ) ≤ i → W.step (β i) ≤ c k :=
    fun k i h => le_iSup₂ (f := fun (i : Fin (n + 1)) (_ : (k : ℕ) ≤ i) => W.step (β i)) i h
  have aux_sym_5834 : ∀ (k : Fin (n + 2)) (i : Fin (n + 1)), (i : ℕ) ≤ k → c k ≤ W.step (β i) :=
    fun k i h => iSup₂_le fun i' h' => W.anti (hβ.monotone (Fin.le_def.2 (h.trans h')))
  let C : M.AuxNs3039 :=
    { n := n + 1, c := c
      anti := fun k k' h =>
        iSup₂_mono' fun i hi => ⟨i, (Fin.le_def.1 h).trans hi, le_rfl⟩
      first := top_unique (htop ▸ aux_sym_1813 0 0 (by simp))
      last := bot_unique (iSup₂_le fun i hi => by simp at hi; omega) }
  refine ⟨C, β, fun k => ?_, C.aux_eq_lem_15703 (fun j => aux_sym_5834 _ j (by simp)) fun j a h => ?_⟩
  · by_cases hk : (k : ℕ) ≤ n
    · refine Or.inr ⟨β ⟨k, by omega⟩, le_antisymm (aux_sym_5834 _ _ le_rfl) ?_⟩
      rw [hrep]
      exact iSup₂_le fun i hi => aux_sym_1813 k i (hβ.le_iff_le.1 hi)
    · exact Or.inl (bot_unique (iSup₂_le fun i hi => by omega))
  · rw [hrep a]
    exact iSup₂_le fun i hi => aux_sym_1813 _ i (by simpa using hβ.lt_iff_lt.1 (h.trans_le hi))

theorem dist_lt_lem_4 (V : M.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : M.AuxNs3039) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.aux_decl_612 V) (C.finsetDef_116 v) < ε := by
  obtain ⟨W, hfin, hW, hVW⟩ := aux_sym_6440.aux_lt_lem_152 V hε
  obtain ⟨C, v, hC, hgr⟩ := aux_eq_lem_8124 hfin
  refine ⟨C, v, fun j => (hC j).elim (.inr ∘ .inl) fun ⟨a, h⟩ => h ▸ hW a, ?_⟩
  rw [← hgr]
  simpa [AuxNs3039.aux_eq_lem_12887] using (C.aux_sym_10573.aux_lem_6366.dist_le_mul V W).trans_lt (by simpa using hVW)
end aux_sym_3844

end aux_sym_4249
