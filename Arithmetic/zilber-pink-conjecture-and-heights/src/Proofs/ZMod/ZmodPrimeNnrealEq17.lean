module

public import Proofs.Measure.MeasurableMeasureIntegralEqZero7
public import Proofs.Measure.MeasurableMeasureIntegral124
public import Proofs.Measure.MeasureSubgroupZmodEq3
public import Proofs.Measure.MeasureZmodDist67
public import Proofs.Measure.MeasureZmodDistDefs4
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureFilterDistEq13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem Cone.eq_of_zmod_nnreal_lem_17 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}
    (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, AuxNs5949 n (a k)) {F : aux_sym_1797 → κ → ZMod (p ^ n)} (hF : AuxNs2909 F) :
    Cone.aux_decl_413 S n (fun i => a (e i)) (fun ω i => F ω (e i)) = Cone.aux_decl_413 S n a F := by
  have hU := (aux_iff_lem_1763 (E := fun k ω => F ω k)).1 hF
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 hU.2 (x := fun k => zmodPrimeNnrealDef_6 S n (a k) fun ω => F ω k) fun k =>
    ⟨(Cone.aux_sym_460 S (ha k)).aux_sym_3123 _ (hU.1 k), (Cone.aux_sym_460 S (ha k)).eqv.aux_sym_35 (hU.1 k)⟩
  have h := h_step_11735.eq_of_finset_lem_98 e.toEmbedding (t := Finset.univ) (u := fun k => zmodPrimeNnrealDef_6 S n (a k) fun ω => F ω k)
    fun i _ => hmem _
  rw [Finset.map_univ_equiv] at h
  exact h.symm

theorem AuxNs1686.eq_of_zmod_nnreal_lem_17 (w : AuxNs1686) (P : Nat.Primes) (n : ℕ) {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, AuxNs5949 n (a k))
    {E : κ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun ω k => E k ω) :
    w.aux_decl_413 P n (fun i => a (e i)) (fun i => E (e i)) = w.aux_decl_413 P n a E := by
  by_cases hP : 7 ≤ (P : ℕ)
  · unfold AuxNs1686.aux_decl_413 AuxNs1686.aux_decl_194
    simp only [dif_pos hP]
    rw [← eq_of_finset_lem_235, ← eq_of_finset_lem_235]
    congr 1
    exact Cone.eq_of_zmod_nnreal_lem_17 (w.sys P hP) e ha hE
  · unfold AuxNs1686.aux_decl_413 AuxNs1686.aux_decl_194
    simp only [dif_neg hP]
    rw [AuxNs2796.eq_zero_of_finset_lem_6 (fun _ _ => rfl), AuxNs2796.eq_zero_of_finset_lem_6 (fun _ _ => rfl)]

theorem AuxNs1686.AuxNs6522.aux_sym_89 {w : AuxNs1686} {sc : AuxStruct286} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} {V : κ → aux_sym_1797 → ℤ} {x : w.A.M.F}
    (ha : ∀ k, AuxNs5949 sc.n (a k)) (h : w.AuxNs6522 sc a V x) :
    w.AuxNs6522 sc (fun i => a (e i)) (fun i => V (e i)) x := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, ?_⟩
  unfold AuxNs26.AuxNs6603 at h2 ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) h2
  intro P hP
  simp only [Finset.mem_filter] at hP ⊢
  refine ⟨hP.1, fun hQ => hP.2 ?_⟩
  intro E hE h_step_1806
  have h_step_42058 : AuxNs2909 fun ω k => E (e.symm k) ω := by
    have := aux_sym_1069.aux_lem_17925 hE (Equiv.arrowCongr e (Equiv.refl _))
    convert this using 1
    funext ω k
    rfl
  have h_step_26848 : ∀ k, aux_sym_297 (fun ω => E (e.symm k) ω ≠ aux_sym_4713 _ (V k) ω) ≤ sc.τ := by
    intro k
    simpa [Equiv.apply_symm_apply] using h_step_1806 (e.symm k)
  have key := hQ (fun k => E (e.symm k)) h_step_42058 h_step_26848
  have aux_sym_8919 := w.eq_of_zmod_nnreal_lem_17 P sc.n e ha (E := fun k => E (e.symm k)) h_step_42058
  simp only [Equiv.symm_apply_apply] at aux_sym_8919
  unfold AuxNs1686.aux_decl_413 at aux_sym_8919
  rw [aux_sym_8919]
  exact key

end aux_sym_9833
