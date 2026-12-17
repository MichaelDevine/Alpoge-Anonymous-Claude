import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero
import Proofs.Valuation.ValuationSubmoduleLinIndepEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs5253

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν ν' : V → ℝ≥0}

theorem submodule_eq_of_sum_lem {n : ℕ}
    (ih : ∀ e f : Fin n → V, AuxNs3290 b ν e → AuxNs3290 b ν' f →
      Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) →
      ∃ (E : Fin n → V) (C : Fin n → Ω), Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        AuxNs3290 b ν E ∧ AuxNs3290 b ν' fun i => C i • E i)
    (e f : Fin (n + 1) → V) (g : Fin (n + 1) → Fin (n + 1) → Ω) (he : AuxNs3290 b ν e) (hf : AuxNs3290 b ν' f)
    (hfg : ∀ i, f i = ∑ j, g i j • e j) (hmax : ∀ i j, b (g i j) ≤ b (g 0 0)) (h0 : g 0 0 ≠ 0) :
    ∃ (E : Fin (n + 1) → V) (C : Fin (n + 1) → Ω),
      Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        AuxNs3290 b ν E ∧ AuxNs3290 b ν' fun i => C i • E i := by
  have aux_sym_989 : 0 < b (g 0 0) := (Valuation.pos_iff b).mpr h0
  have hq : ∀ i j, b (g i j / g 0 0) ≤ 1 := fun i j => by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hmax i j) aux_sym_989.le
  have aux_sym_7719 : AuxNs3290 b ν (Fin.cons (e 0) fun j : Fin n => e j.succ : Fin (n + 1) → V) := by
    have h1 : (Fin.cons (e 0) fun j : Fin n => e j.succ : Fin (n + 1) → V) = e := Fin.cons_self_tail e
    rwa [h1]
  have hf' : AuxNs3290 b ν' (Fin.cons (f 0) fun j : Fin n => f j.succ : Fin (n + 1) → V) := by
    have h1 : (Fin.cons (f 0) fun j : Fin n => f j.succ : Fin (n + 1) → V) = f := Fin.cons_self_tail f
    rwa [h1]
  set u := e 0 + ∑ j : Fin n, (g 0 j.succ / g 0 0) • e j.succ with h_step_24134
  have aux_sym_9572 := AuxNs3290.sum_lem_54 aux_sym_7719 (t := fun j : Fin n => g 0 j.succ / g 0 0) fun j => hq 0 j.succ
  have aux_sym_10464 := AuxNs3290.aux_lem_1032 hf' (t := fun i : Fin n => -(g i.succ 0 / g 0 0)) fun i => by
    rw [Valuation.map_neg]; exact hq i.succ 0
  set fs : Fin n → V := fun i => f i.succ + -(g i.succ 0 / g 0 0) • f 0 with h_step_20613
  set aux_sym_4847 : Fin n → V := fun j => e j.succ with h_step_17259
  have hu : g 0 0 • u = f 0 := by
    rw [hfg 0, Fin.sum_univ_succ, h_step_24134, smul_add, Finset.smul_sum]
    simp only [smul_smul, mul_div_cancel₀ _ h0]
  have hmem : ∀ i, fs i ∈ Submodule.span Ω (Set.range aux_sym_4847) := by
    intro i
    have hc : g i.succ 0 • e 0 + -(g i.succ 0 / g 0 0) • (g 0 0 • e 0) = 0 := by
      rw [smul_smul, ← add_smul, neg_mul, div_mul_cancel₀ _ h0, add_neg_cancel, zero_smul]
    have hsum : ∀ c : Fin n → Ω, ∑ j : Fin n, c j • e j.succ ∈ Submodule.span Ω (Set.range aux_sym_4847) := fun c =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hx : fs i = (g i.succ 0 • e 0 + -(g i.succ 0 / g 0 0) • (g 0 0 • e 0)) +
        (∑ j : Fin n, g i.succ j.succ • e j.succ + -(g i.succ 0 / g 0 0) • ∑ j : Fin n, g 0 j.succ • e j.succ) := by
      rw [h_step_20613]
      simp only
      rw [hfg, hfg, Fin.sum_univ_succ, Fin.sum_univ_succ, smul_add]
      abel
    rw [hx, hc, zero_add]
    exact Submodule.add_mem _ (hsum _) (Submodule.smul_mem _ _ (hsum _))
  have aux_sym_2136 : AuxNs3290 b ν aux_sym_4847 := AuxNs3290.aux_decl_195 aux_sym_7719
  have aux_sym_6822 : AuxNs3290 b ν' fs := AuxNs3290.aux_decl_195 aux_sym_10464
  have h_step_26873 : Submodule.span Ω (Set.range fs) = Submodule.span Ω (Set.range aux_sym_4847) :=
    submodule_eq_of_lin_indep_lem aux_sym_6822.lin_indep_lem aux_sym_2136.lin_indep_lem hmem
  obtain ⟨E', C', h_step_22654, h_step_17025, h_step_6301⟩ := ih aux_sym_4847 fs aux_sym_2136 aux_sym_6822 h_step_26873
  have h_step_44102 : AuxNs3290 b ν (Fin.cons u E' : Fin (n + 1) → V) := AuxNs3290.of_submodule_lem_23 aux_sym_9572 h_step_17025 h_step_22654
  have hCE : (fun i => (Fin.cons (g 0 0) C' : Fin (n + 1) → Ω) i • (Fin.cons u E' : Fin (n + 1) → V) i) =
      Fin.cons (f 0) fun i => C' i • E' i := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hu
    · simp
  refine ⟨Fin.cons u E', Fin.cons (g 0 0) C', ?_, h_step_44102, ?_⟩
  · refine submodule_eq_of_lin_indep_lem h_step_44102.lin_indep_lem he.lin_indep_lem fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩))
    · simp only [Fin.cons_succ]
      have h1 : E' i ∈ Submodule.span Ω (Set.range aux_sym_4847) := h_step_22654 ▸ Submodule.subset_span ⟨i, rfl⟩
      exact Submodule.span_mono (Set.range_comp_subset_range Fin.succ e) h1
  · rw [hCE]
    refine AuxNs3290.of_submodule_lem_23 (x := fs) aux_sym_10464 h_step_6301 ?_
    refine submodule_eq_of_lin_indep_lem h_step_6301.lin_indep_lem aux_sym_6822.lin_indep_lem fun i => ?_
    rw [h_step_26873, ← h_step_22654]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem aux_lem_6477 (n : ℕ) :
    ∀ e f : Fin n → V, AuxNs3290 b ν e → AuxNs3290 b ν' f →
      Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) →
      ∃ (E : Fin n → V) (C : Fin n → Ω), Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        AuxNs3290 b ν E ∧ AuxNs3290 b ν' fun i => C i • E i := by
  induction n with
  | zero =>
    intro e f he hf _
    refine ⟨e, fun _ => 0, rfl, he, ?_⟩
    have h1 : (fun i : Fin 0 => (0 : Ω) • e i) = f := funext fun i => i.elim0
    rw [h1]
    exact hf
  | succ n ih =>
    intro e f he hf hs
    have hmem : ∀ i, f i ∈ Submodule.span Ω (Set.range e) := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
    choose g hg using fun i => AuxNs3290.aux_sym_143 (f i) (hmem i)
    obtain ⟨⟨k, l⟩, -, aux_sym_8910⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin (n + 1) × Fin (n + 1) => b (g p.1 p.2)) Finset.univ_nonempty
    have h0 : g k l ≠ 0 := by
      intro h
      have hz : ∀ j, g 0 j = 0 := fun j => (Valuation.zero_iff b).mp
        (le_antisymm ((aux_sym_8910 (0, j) (Finset.mem_univ _)).trans (by rw [h, Valuation.map_zero])) (by positivity))
      have h1 := hf.apply 0
      rw [hg 0] at h1
      simp only [hz, zero_smul, Finset.sum_const_zero] at h1
      rw [hf.aux_eq_zero_lem_15] at h1
      exact zero_ne_one h1
    let σ := Equiv.swap (0 : Fin (n + 1)) k
    let τ := Equiv.swap (0 : Fin (n + 1)) l
    have hrange : Set.range (e ∘ τ) = Set.range e := τ.surjective.range_comp e
    obtain ⟨E, C, hE, h_step_44102, h_step_23767⟩ := submodule_eq_of_sum_lem ih (e ∘ τ) (f ∘ σ) (fun i j => g (σ i) (τ j))
      (AuxNs3290.aux_lem_610 he τ) (AuxNs3290.aux_lem_610 hf σ)
      (fun i => by
        simp only [Function.comp_apply]
        rw [hg (σ i)]
        exact (Equiv.sum_comp τ fun j => g (σ i) j • e j).symm)
      (fun i j => by
        simp only [σ, τ, Equiv.swap_apply_left]
        exact aux_sym_8910 (σ i, τ j) (Finset.mem_univ _))
      (by simpa [σ, τ] using h0)
    exact ⟨E, C, hE.trans (by rw [hrange]), h_step_44102, h_step_23767⟩

theorem sum_eq_of_submodule_lem_6 {r : ℕ} {W : Submodule Ω V} {E : Fin r → V} {C : Fin r → Ω} (h_step_49822 : valuationMatrixDetDef_4)
    (hE : Submodule.span Ω (Set.range E) = W) (h_step_44102 : AuxNs3290 b ν E) (h_step_23767 : AuxNs3290 b ν' fun i => C i • E i) :
    drop ν ν' W = ∑ i, aux_sym_6360 (b (C i)) := by
  have : FiniteDimensional Ω W := AuxNs420.aux_lem_142 ⟨r, E, hE, h_step_44102⟩
  have aux_sym_9176 : ∀ i, C i ≠ 0 := by
    intro i hi
    have h1 := h_step_23767.apply i
    simp only [hi, zero_smul] at h1
    rw [h_step_23767.aux_eq_zero_lem_15] at h1
    exact zero_ne_one h1
  let τ := finCongr (AuxNs420.finrank_eq_lem h_step_44102 hE)
  have h_step_42058 : Submodule.span Ω (Set.range (E ∘ τ)) = W := by
    rw [τ.surjective.range_comp E, hE]
  have hm : ∀ i, aux_sym_363 W i ∈ Submodule.span Ω (Set.range (E ∘ τ)) := fun i => by
    rw [h_step_42058]; exact aux_sym_10392 W i
  choose G' hG using fun i => AuxNs3290.aux_sym_143 (aux_sym_363 W i) (hm i)
  let G : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω := G'
  have hv1 : aux_sym_10069 Ω ν (aux_sym_363 W) = b G.det := by
    rw [show aux_sym_363 W = fun i => ∑ j, G i j • (E ∘ τ) j from funext hG]
    exact h_step_49822 Ω V b ν _ (E ∘ τ) G (AuxNs3290.aux_lem_610 h_step_44102 τ)
  let D : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω := Matrix.diagonal fun j => (C (τ j))⁻¹
  have aux_sym_3543 : aux_sym_10069 Ω ν' (aux_sym_363 W) = b (G * D).det := by
    have h1 : aux_sym_363 W = fun i => ∑ j, (G * D) i j • ((fun i => C i • E i) ∘ τ) j := by
      funext i
      rw [hG i]
      refine Finset.sum_congr rfl fun j _ => ?_
      show G' i j • E (τ j) = (G * Matrix.diagonal fun j => (C (τ j))⁻¹) i j • (C (τ j) • E (τ j))
      rw [smul_smul, Matrix.mul_diagonal, mul_assoc, inv_mul_cancel₀ (aux_sym_9176 _), mul_one]
    rw [h1]
    exact h_step_49822 Ω V b ν' _ ((fun i => C i • E i) ∘ τ) (G * D) (AuxNs3290.aux_lem_610 h_step_23767 τ)
  have h_step_41509 : G.det ≠ 0 := by
    intro h
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    refine hw0 (funext (Fintype.linearIndependent_iff.mp (submodule_lin_indep_eq_lem_5 W).1 w ?_))
    simp_rw [hG, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congrFun hw j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hj
    rw [hj, zero_smul]
  have hbG : b G.det ≠ 0 := (Valuation.ne_zero_iff b).mpr h_step_41509
  have hP : ∀ j ∈ Finset.univ, b (C (τ j))⁻¹ ≠ 0 := fun j _ =>
    (Valuation.ne_zero_iff b).mpr (inv_ne_zero (aux_sym_9176 _))
  unfold drop
  rw [hv1, aux_sym_3543, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_prod, aux_lem_10854 hbG
    (Finset.prod_ne_zero_iff.mpr hP), sum_prod_eq_of_nnreal_lem _ _ hP]
  simp only [map_inv₀, aux_eq_lem_503, Finset.sum_neg_distrib, sub_add_cancel_left, neg_neg]
  exact Equiv.sum_comp τ fun i => aux_sym_6360 (b (C i))

end AuxNs5253

open AuxNs5253 in
theorem aux_lem_13357 : auxDef_12577 := by
  intro _ h_step_49822 Ω V _ _ _ b ν ν' W hν hν'
  obtain ⟨r, e, aux_sym_2136, h_step_5554⟩ := hν
  obtain ⟨r', f, aux_sym_6822, h_step_32915⟩ := hν'
  obtain rfl : r' = r := (AuxNs420.finrank_eq_lem h_step_32915 aux_sym_6822).symm.trans (AuxNs420.finrank_eq_lem h_step_5554 aux_sym_2136)
  obtain ⟨E, C, hE, h_step_44102, h_step_23767⟩ := aux_lem_6477 r' e f h_step_5554 h_step_32915 (aux_sym_6822.trans aux_sym_2136.symm)
  exact ⟨r', E, C, hE.trans aux_sym_2136, h_step_44102, h_step_23767, sum_eq_of_submodule_lem_6 h_step_49822 (hE.trans aux_sym_2136) h_step_44102 h_step_23767⟩

end aux_sym_5167.AuxNs6291
