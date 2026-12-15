import Proofs.ArtinGalois.MatrixLinearNs1896ProdMem310
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K Y : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup Y] [Module Ω Y]
  {t : Ω} {Λ : ValuationSubring K → Set Y}

theorem Closed2.core_arithmetic_prop_lem_8 (h : Closed2 Ω Λ) {V : ValuationSubring K} {b : Valuation Ω ℝ≥0} (hV : ArtinGaloisMemNs2 b V) {S : Finset Y}
    {c : Y → Ω} (hc : ∀ s ∈ S, b (c s) ≤ 1) (hS : ∀ s ∈ S, s ∈ Λ V) : ∑ s ∈ S, c s • s ∈ Λ V :=
  Finset.sum_induction _ (· ∈ Λ V) (fun a b ha hb => (h V).2.1 a ha b hb) (h V).1 fun s hs =>
    (h V).2.2 _ (hV _ (hc s hs)) _ (hS s hs)

theorem artin_galois_eq_lem_8736 (hG : IsSubadditiveTensorNorm) (ht : CoreArithmeticValuesNs L t) (h : Closed2 Ω Λ) (S : Finset Y)
    (hS : ∀ V, Over L Ω V → ∀ s ∈ S, s ∈ Λ V) :
    ArtinGaloisDegreeNs Λ (fun b : ArtinGaloisDefsNs6 L t => expDef_2 b.1 (S : Set Y)) (.span Ω (S : Set Y)) ∧
      MatrixLinearNs622 (fun b : ArtinGaloisDefsNs6 L t => expDef_2 b.1 (S : Set Y)) (.span Ω (S : Set Y)) S := by
  obtain ⟨g1, g2⟩ := hG L Ω t ht Y S
  refine ⟨⟨g1, fun b V hV φ hφ hn => ?_⟩, fun s hs => ⟨Submodule.subset_span hs, fun b => ?_⟩⟩
  · obtain ⟨c, hc, rfl⟩ := (g2 b φ hφ 1).mp hn
    exact h.core_arithmetic_prop_lem_8 hV hc (hS V hV.over)
  · refine (g2 b s (Submodule.subset_span hs) 1).mpr ⟨fun z => if z = s then 1 else 0, fun z _ => ?_, ?_⟩
    · by_cases h : z = s <;> simp [h]
    · simp [ite_smul, Finset.mem_coe.mp hs]

theorem submodule_le_lem_42 (hG : IsSubadditiveTensorNorm) (ht : CoreArithmeticValuesNs L t) (S : Finset Y) (f : Y →ₗ[Ω] Y) {ν : ArtinGaloisDefsNs6 L t → Y → ℝ≥0}
    {U : Submodule Ω Y} (hU : MatrixLinearLocalNs ν U) (hS : ∀ s ∈ S, f s ∈ U ∧ ∀ b, ν b (f s) ≤ 1) :
    ∀ φ ∈ Submodule.span Ω (S : Set Y), f φ ∈ U ∧ ∀ b, ν b (f φ) ≤ expDef_2 b.1 (S : Set Y) φ := fun φ hφ => by
  refine ⟨(Submodule.span_le (p := U.comap f)).mpr (fun s hs => (hS s hs).1) hφ, fun b => ?_⟩
  obtain ⟨c, hc, e⟩ := ((hG L Ω t ht Y S).2 b φ hφ _).mp le_rfl
  generalize expDef_2 b.1 (S : Set Y) φ = r at hc
  rw [e, map_sum]
  refine sum_le_lem_694 (hU.1 b) _ fun s hs => ?_
  rw [map_smul, matrix_linear_eq_zero_lem_1018 (hU.1 b) _ (hS s hs).1]
  exact ⟨U.smul_mem _ (hS s hs).1, (mul_le_of_le_one_right' ((hS s hs).2 b)).trans (hc s hs)⟩

theorem abelian_heights_le_lem_6 (b : ArtinGaloisDefsNs6 L t) (c : L) : b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

end

theorem artin_galois_eq_lem_10552 : IsArtinGaloisEqPred1252 := by
  intro ⟨hC, hA⟩ hG h_step_hyp_25424 h_step_hyp_26900 h_step_hyp_11368 h_eq_hyp_544 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ ⟨j₀⟩ S₀ S hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := h_step_hyp_26900 L Ω K t x ht hx B hB F y hy
  have hD := h_step_hyp_11368 L Ω K t x ht hx B hB F y hy E l hL
  have convexMeasureDef_254 : ∀ j, ArtinGaloisMemNs (S j) := fun j => (hW j).2.1
  have n0 := (hW j₀).1
  obtain ⟨C, h_step_hyp_9172⟩ := h_eq_hyp_544 L Ω K t x ht hx B hB F y hy J S₀ S hW
  refine ⟨max C (sum_eq_lem_42 Ω y B (core_arithmetic_eq_lem_154 K S₀) (core_arithmetic_eq_lem_154 K S₀) / 2 -
    submoduleDef_78 (fun b : ArtinGaloisDefsNs6 L t => expDef_2 b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F))), fun α => ?_⟩
  induction α using artin_galois_prop_lem_2770 with
  | h0 =>
    intro ν U hI hH
    have hP := artin_galois_prop_lem_2722 h_step_hyp_25424 hL hW j₀ 0
    have e0 : core_arithmetic_eq_of_matrix_lem_476 K S₀ S 0 = core_arithmetic_eq_lem_154 K S₀ := by simp [core_arithmetic_eq_of_matrix_lem_476, mono]
    have e1 : prods_2 S₀ S 0 = S₀ := by simp [prods_2]
    rw [e0] at hP hI ⊢
    rw [e1] at hH
    obtain ⟨d1, d2⟩ := hD _ hP
    rw [(hL.cl _ n0).1, ← (hW j₀).2.2.1] at d1 d2
    have k := submodule_le_lem_42 hG ht S₀ LinearMap.id hI.1 hH
    have combinatoricsGraphDef_120 : U = Submodule.span Ω (S₀ : Set F) := le_antisymm (d2 ν U hI).1 fun φ h => (k φ h).1
    have linear_recurrence_eq_lem_500 := artin_galois_le_of_submodule_lem_6 hA ht (ν' := ν) LinearMap.id (hG L Ω t ht F S₀).1 (by rw [Submodule.map_id, ← combinatoricsGraphDef_120]; exact hI.1)
      (fun b v core_arithmetic_eq_lem_15176 => (k v core_arithmetic_eq_lem_15176).2 b) fun _ _ h => h
    rw [Submodule.map_id] at linear_recurrence_eq_lem_500
    refine ⟨combinatoricsGraphDef_120 ▸ d1, ?_⟩
    simp only [Finsupp.zero_apply, Nat.cast_zero, Finset.sum_const_zero, zero_add, mul_one]
    rw [combinatoricsGraphDef_120]
    linarith [le_max_right C (sum_eq_lem_42 Ω y B (core_arithmetic_eq_lem_154 K S₀) (core_arithmetic_eq_lem_154 K S₀) / 2 -
      submoduleDef_78 (fun b : ArtinGaloisDefsNs6 L t => expDef_2 b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F)))]
  | h α j ih =>
    intro ν U hI hH
    obtain ⟨c, a, ha, h⟩ := h_step_hyp_9172 j
    obtain ⟨g1, g2⟩ := artin_galois_eq_lem_8736 hG ht (val_eq_lem_200 (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α)) (prods_2 S₀ S α) fun V hV s hs =>
      artin_galois_mem_lem_662 n0 convexMeasureDef_254 α hV hs
    obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := ih _ _ g1 g2
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := h α _ rfl _ ν _ U g1 core_arithmetic_le_lem_4728 hI (submodule_le_lem_42 hG ht _ (LinearMap.mulLeft Ω a) hI.1 fun s hs => by
      have q : ∀ r : S j, algebraMap L Ω (c r) • (s * r) ∈ U ∧ ∀ b, ν b (algebraMap L Ω (c r) • (s * r)) ≤ 1 := fun r => by
        obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := hH (s * r) (by rw [artin_galois_eq_lem_10204]; exact Finset.mul_mem_mul hs r.2)
        exact ⟨U.smul_mem _ witt_subspace_eq_lem_336, fun b => by
          rw [matrix_linear_eq_zero_lem_1018 (hI.1.1 b) _ witt_subspace_eq_lem_336]; exact mul_le_one' (abelian_heights_le_lem_6 b _) (core_arithmetic_exists_lem_182 b)⟩
      have e : LinearMap.mulLeft Ω a s = ∑ r : S j, algebraMap L Ω (c r) • (s * r) := by
        rw [LinearMap.mulLeft_apply, ha, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by rw [Algebra.smul_def]; ring
      rw [e]
      exact ⟨sum_mem fun r _ => (q r).1, fun b => sum_le_lem_694 (hI.1.1 b) _ fun r _ => ⟨(q r).1, (q r).2 b⟩⟩) hH
    refine ⟨linear_recurrence_eq_lem_486, ?_⟩
    have e : ∑ i, ((α + Finsupp.single j 1 : J →₀ ℕ) i : ℝ) = ∑ i, (α i : ℝ) + 1 := by
      simp [Finset.sum_add_distrib, Finsupp.single_apply]
    rw [e]
    linarith [le_max_left C (sum_eq_lem_42 Ω y B (core_arithmetic_eq_lem_154 K S₀) (core_arithmetic_eq_lem_154 K S₀) / 2 -
      submoduleDef_78 (fun b : ArtinGaloisDefsNs6 L t => expDef_2 b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F)))]

end Arithmetic2.Parshin.MatrixLinearNs1896
