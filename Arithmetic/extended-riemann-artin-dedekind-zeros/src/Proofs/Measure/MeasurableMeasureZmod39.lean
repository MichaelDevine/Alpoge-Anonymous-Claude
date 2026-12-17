module
public import Proofs.Measure.MeasurableMeasureZmodMem
public import Proofs.Measure.MeasurableMeasureZmod27
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689.AuxNs5876

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs4689
open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249.aux_sym_1256.aux_sym_1069 AuxNs355 aux_sym_10207.AuxNs4689.AuxNs2358

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

theorem of_list_lem_48 {κ : Type} {Γ : Type} {V : aux_sym_1797 → Γ} (x : κ → W.M.F) (hx : ∀ k, aux_sym_34 V (x k))
    (l : List κ) : aux_sym_34 V ((l.map x).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (aux_lem_5172 V).1.zero
  | cons k l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact aux_lem_26458 (hx k) ih

theorem of_measurable_zmod_lem_5 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) {Z₁ : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}
    (h_step_50207 : AuxNs2909 fun ω => (Z ω, Z₁ ω)) {κ : Type} (s : Finset κ) (I : κ → Set ℝ)
    (hI : ∀ k, MeasurableSet (I k)) (hdis : Set.PairwiseDisjoint (s : Set κ) I) (t m : κ → aux_decl_584 r)
    (ht : ∀ k, auxDef_3059 n (t k)) (hm : ∀ k, auxDef_3059 n (m k)) (h_step_16759 : ∀ k, auxDef_826 (I k) (t k))
    (h_step_24723 : ∀ k, auxDef_826 (I k) (m k)) (u : κ → AuxNs269) :
    aux_sym_4518 s (fun k => zmodDef_159 S n (t k) Z (u k)) ⊞₂ aux_sym_4518 s (fun k => zmodDef_159 S n (m k) Z₁ (u k)) =
      aux_sym_4518 s fun k => zmodDef_159 S n (t k) Z (u k) ⊞₂ zmodDef_159 S n (m k) Z₁ (u k) := by
  classical
  obtain ⟨aux_sym_5944, h_step_36164, hind⟩ := aux_sym_3104.1 h_step_50207
  have hoff : ∀ (l : List κ) (k : κ), k ∉ l → k ∈ s → (∀ j ∈ l, j ∈ s) → ∀ j ∈ l, auxDef_826 (I k)ᶜ (t j) := by
    intro l k aux_sym_8910 aux_sym_1427 hs j hj i a μ hμ
    have hjk : j ≠ k := fun h => aux_sym_8910 (h ▸ hj)
    have hd : Disjoint (I j) (I k) := hdis (Finset.mem_coe.2 (hs j hj)) (Finset.mem_coe.2 aux_sym_1427) hjk
    exact h_step_16759 j i a μ fun h_step_14393 => Set.disjoint_left.1 hd h_step_14393 (by simpa using hμ)
  have hN : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      AuxNs3846 ((l.map fun k => zmodDef_159 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ _ q _; simp
    | cons k l ih =>
      intro hnd hs
      have h_step_320 := List.nodup_cons.1 hnd
      have hs' : ∀ j ∈ l, j ∈ s := fun j hj => hs j (by simp [hj])
      simp only [List.map_cons, List.foldr_cons]
      exact of_measurable_lem_12 S hW aux_sym_5944 (hI k) ⟨t k, u k, ht k, h_step_16759 k, rfl⟩
        (eq_zero_of_list_lem_17 S t ht u (I k)ᶜ l (hoff l k h_step_320.1 (hs k (by simp)) hs')) (ih h_step_320.2 hs')
  have h_step_7688 : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      (l.map fun k => zmodDef_159 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0 ⊞₂
          (l.map fun k => zmodDef_159 S n (m k) Z₁ (u k)).foldr (· ⊞₂ ·) 0 =
        (l.map fun k => zmodDef_159 S n (t k) Z (u k) ⊞₂ zmodDef_159 S n (m k) Z₁ (u k)).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons k l ih =>
      intro hnd hs
      have h_step_320 := List.nodup_cons.1 hnd
      have hs' : ∀ j ∈ l, j ∈ s := fun j hj => hs j (by simp [hj])
      have h_step_35146 : AuxNs3846 (((k :: l).map fun k => zmodDef_159 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := hN _ hnd hs
      simp only [List.map_cons, List.foldr_cons] at h_step_35146 ⊢
      rw [← ih h_step_320.2 hs']
      exact (dist_eq_lem_155 hind (aux_lem_11483 S (ht k) aux_sym_5944 (u k)) (hN l h_step_320.2 hs') h_step_35146 (aux_lem_4526 S (ht k) aux_sym_5944 (u k))
        (of_list_lem_48 _ (fun j => aux_lem_4526 S (ht j) aux_sym_5944 (u j)) l) (aux_lem_4526 S (hm k) h_step_36164 (u k))
        (of_list_lem_48 _ (fun j => aux_lem_4526 S (hm j) h_step_36164 (u j)) l)).2.2.symm
  simp only [aux_sym_4518]
  exact h_step_7688 s.toList (Finset.nodup_toList s) fun k hk => Finset.mem_toList.1 hk

end aux_sym_10207.AuxNs4689.AuxNs5876
