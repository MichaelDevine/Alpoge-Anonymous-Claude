import Proofs.Complex.RingHomComplex2

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open Module AuxNs5946 AuxNs6225 RingHomComplexNs2
open scoped Classical

namespace AuxNs2292

theorem aux_le_lem_9 {I J : Type} [Fintype I] [Finite J] (s : I → aux_sym_7787) (t : J → aux_sym_7787) (j : J) (hj : t j ≠ 0) (M : I → ℕ)
    (v : AbsoluteValue aux_sym_7787 ℝ) (hna : IsNonarchimedean v) (aux_sym_6589 : ∀ i, v (M i) * v (s i / t j) ≤ 1) :
    v (∏ i, M i : ℕ) * ((⨆ i, v (s i)) / ⨆ j, v (t j)) ≤ 1 := by
  have aux_sym_1276 : ∀ m : ℕ, v (m : aux_sym_7787) ≤ 1 := fun m => hna.apply_natCast_le_one (by simp) (by simp)
  have hMs : ∀ i, v ((∏ i, M i : ℕ) : aux_sym_7787) ≤ v (M i : aux_sym_7787) := fun i => by
    rw [Nat.cast_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (v.nonneg _) (Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun _ _ => aux_sym_1276 _)
  have h1 : v (t j) ≤ ⨆ j, v (t j) := le_ciSup (f := fun j => v (t j)) (Finite.bddAbove_range _) j
  have h2 := v.pos hj
  rw [← mul_div_assoc, div_le_one (h2.trans_le h1), Real.mul_iSup_of_nonneg (v.nonneg _)]
  refine Real.iSup_le (fun i => le_trans ?_ h1) (h2.le.trans h1)
  have := aux_sym_6589 i
  rw [map_div₀, ← mul_div_assoc, div_le_one h2] at this
  exact (mul_le_mul_of_nonneg_right (hMs i) (v.nonneg _)).trans this

end AuxNs2292

theorem aux_sym_8727 : AuxNs2592 := by
  intro hP hD A hA P _ V κ _ a R h_step_49178 aux_sym_2682 thin f ⟨I, J, S, T, hS, hT, hf⟩
  have := hS.1.1
  have := hT.1.1
  have hQ : auxDef_8412 V (fun π => I π × J π) fun π τ j => S π τ j.1 / T π τ j.2 := ⟨hS.1.aux_decl_100 hT.1,
    A.div (A.pull (ρ := fun p : Σ π, I π × J π => ⟨p.1, p.2.1⟩) hS.2 ((AuxNs5212.aux_decl_341 .id').aux_lem_24839 _))
      (A.pull (ρ := fun p : Σ π, I π × J π => ⟨p.1, p.2.2⟩) hT.2 ((AuxNs5212.aux_decl_341 .id').aux_lem_24839 _))⟩
  obtain ⟨c, aux_sym_6077, hc⟩ := hA P V κ a R h_step_49178 aux_sym_2682 thin _ _ hQ
  have aux_sym_2576 := hS.1.2
  refine ⟨fun π => (Nat.card (I π) * c π * c π : ℕ), by fun_prop, fun π σ y hy F _ _ _ hF => ?_⟩
  let s : I π → aux_sym_7787 := S π ⟨aux_sym_7787, y, .trivial⟩
  let t : J π → aux_sym_7787 := T π ⟨aux_sym_7787, y, .trivial⟩
  obtain ⟨j, hj⟩ : ∃ j, t j ≠ 0 := Function.ne_iff.1 (hf π ⟨aux_sym_7787, y, .trivial⟩).1
  obtain ⟨h1, h2⟩ := hc π σ y .trivial hy
  have key : ∀ i, ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ c π * finrank ℚ F * (c π * (ht (y ∘ a π) + 1)) ∧
      ∀ v : AbsoluteValue aux_sym_7787 ℝ, IsNonarchimedean v → v M * v (s i / t j) ≤ 1 := fun i => by
    obtain ⟨q, q0, aux_sym_1323, aux_sym_1492⟩ := h2 F hF (i, j)
    obtain ⟨M, M0, aux_sym_1090, M2⟩ := hD F (s i / t j) q q0 aux_sym_1492
    obtain ⟨p0, p1⟩ := hP.part.1 _ _ (fun j : I π × J π => s j.1 / t j.2) ![s i / t j] fun l =>
      .inr (.inr ⟨(i, j), by simp⟩)
    refine ⟨M, M0, aux_sym_1090.trans ?_, M2⟩
    gcongr
    exact p1.trans h1
  choose M M0 aux_sym_1090 M2 using key
  have := Fintype.ofFinite (I π)
  refine ⟨∏ i, M i, Finset.prod_ne_zero_iff.2 fun i _ => M0 i, ?_, fun v hna => ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (M0 i)]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => aux_sym_1090 i).trans (le_of_eq ?_)
    simp only [Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]
    push_cast
    ring
  · have e : f π ⟨aux_sym_7787, y, v⟩ = (⨆ i, v (s i)) / ⨆ j, v (t j) := (hf π _).2.trans (congrArg₂ _
      (iSup_congr fun i => congrArg v (aux_lem_150 hS π y _ _ i)) (iSup_congr fun i => congrArg v (aux_lem_150 hT π y _ _ i)))
    rw [e]
    exact AuxNs2292.aux_le_lem_9 s t j hj M v hna fun i => M2 i v hna

end aux_sym_5167.aux_sym_7037
