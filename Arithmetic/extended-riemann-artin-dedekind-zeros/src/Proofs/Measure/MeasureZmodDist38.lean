module

public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Metric.DistNnrealFinset19
public import Proofs.Metric.DistNnrealFinset16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3800

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable (w : AuxNs1686) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem finset_of_list_lem_2 (A : aux_sym_279) {κ : Type} [Fintype κ] {Γ : κ → Type} {h_step_54834 : ∀ k, aux_sym_1797 → Γ k}
    (hX : AuxNs2970 h_step_54834) {ι : Type} (u : ι → κ → A.M.F) (hu : ∀ l k, u l k ∈ auxDef_11741 A (h_step_54834 k)) (t : List ι) :
    aux_sym_4518 Finset.univ (fun k => ((t.map fun l => u l k).foldr (· ⊞₂ ·) 0)) =
      (t.map fun l => aux_sym_4518 Finset.univ (u l)).foldr (· ⊞₂ ·) 0 := by
  induction t with
  | nil => simpa using aux_eq_zero_lem_1626 (s := (Finset.univ : Finset κ)) (u := fun _ => (0 : A.M.F)) (fun _ _ => rfl)
  | cons a t ih =>
    have hmem : ∀ k, (t.map fun l => u l k).foldr (· ⊞₂ ·) 0 ∈ auxDef_11741 A (h_step_54834 k) := by
      intro k
      clear ih
      induction t with
      | nil => exact (aux_lem_16178 A (h_step_54834 k)).zero
      | cons b t ih' => exact (aux_lem_16178 A (h_step_54834 k)).box _ (hu b k) _ ih'
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih, ← (dist_finset_eq_lem_6 A hX (fun k => hu a k) hmem).2]

private theorem finset_lem_82 (A : aux_sym_279) {κ : Type} [Fintype κ] {Γ : κ → Type} {h_step_54834 : ∀ k, aux_sym_1797 → Γ k}
    (hX : AuxNs2970 h_step_54834) {ι : Type} [Fintype ι] (u : ι → κ → A.M.F) (hu : ∀ l k, u l k ∈ auxDef_11741 A (h_step_54834 k)) :
    aux_sym_4518 Finset.univ (fun k => aux_sym_4518 Finset.univ fun l => u l k) =
      aux_sym_4518 Finset.univ fun l => aux_sym_4518 Finset.univ (u l) := by
  exact finset_of_list_lem_2 A hX u hu _

theorem finset_eq_of_zmod_nnreal_lem {sc sc' : AuxStruct286} (N L : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} {b : σ → Fin L → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (h_step_35441 : ∀ α l, w.AuxNs3805 sc' (q α) (b α l)) (c : ℝ≥0)
    (aux_sym_5952 : ∀ α (V : aux_sym_1797 → ZMod (q α)), (J α).Y V = aux_sym_4518 Finset.univ fun l => c • (h_step_35441 α l).Y V)
    (X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) (hX : AuxNs2909 (fun ω k => X k ω)) :
    w.zmodNnrealDef_11 N J X = aux_sym_4518 Finset.univ fun l => c • w.zmodNnrealDef_11 N (fun α => h_step_35441 α l) X := by
  obtain ⟨hU, hI⟩ := aux_iff_lem_1763.1 hX
  have hmem : ∀ (l : Fin L) (k : σ × Fin N), c • (h_step_35441 k.1 l).Y (X k) ∈ auxDef_11741 w.A (X k) := fun l k =>
    (aux_lem_16178 w.A (X k)).smul c _ ⟨(h_step_35441 k.1 l).fix _ (hU k), (h_step_35441 k.1 l).mean _ (hU k)⟩
  have e1 : w.zmodNnrealDef_11 N J X = aux_sym_4518 Finset.univ fun k : σ × Fin N => aux_sym_4518 Finset.univ fun l => c • (h_step_35441 k.1 l).Y (X k) :=
    aux_eq_lem_11186 fun k _ => aux_sym_5952 k.1 (X k)
  rw [e1, finset_lem_82 w.A hI (fun l k => c • (h_step_35441 k.1 l).Y (X k)) hmem]
  refine aux_eq_lem_11186 fun l _ => ?_
  unfold aux_sym_9833.AuxNs1686.zmodNnrealDef_11 aux_sym_9833.AuxNs1686.nnrealFinsetDef
  rw [aux_sym_4249.aux_sym_1256.aux_sym_670]

theorem dist_sum_eq_of_zmod_lem_2 {sc sc' : AuxStruct286} (N : ℕ) {a a' : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (q α) (a α))
    (J' : ∀ α, w.AuxNs3805 sc' (q α) (a' α)) (X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1))
    (hX : AuxNs2909 (fun ω k => X k ω)) :
    dist (w.zmodNnrealDef_11 N J X) (w.zmodNnrealDef_11 N J' X) ^ 2 = ∑ k : σ × Fin N, dist ((J k.1).Y (X k)) ((J' k.1).Y (X k)) ^ 2 := by
  obtain ⟨hU, hI⟩ := aux_iff_lem_1763.1 hX
  exact dist_finset_eq_lem_8 w.A hI _ _ (fun k => ⟨(J k.1).fix _ (hU k), (J k.1).mean _ (hU k)⟩)
    (fun k => ⟨(J' k.1).fix _ (hU k), (J' k.1).mean _ (hU k)⟩)

end aux_sym_10207.AuxNs3800

end
