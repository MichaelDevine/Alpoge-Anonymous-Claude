import Proofs.IntermediateField.IntermediateFieldMvpolyLinearMap7
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K Y : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup Y] [Module Ω Y]
  {t : Ω} {Λ : ValuationSubring K → Set Y}

theorem aux_sym_223.aux_sym_39 (h : aux_sym_223 Ω Λ) {V : ValuationSubring K} {b : Valuation Ω ℝ≥0} (hV : AuxNs6750 b V) {S : Finset Y}
    {c : Y → Ω} (hc : ∀ s ∈ S, b (c s) ≤ 1) (hS : ∀ s ∈ S, s ∈ Λ V) : ∑ s ∈ S, c s • s ∈ Λ V :=
  Finset.sum_induction _ (· ∈ Λ V) (fun a b ha hb => (h V).2.1 a ha b hb) (h V).1 fun s hs =>
    (h V).2.2 _ (hV _ (hc s hs)) _ (hS s hs)

theorem of_finset_lem_330 (hG : AuxStruct2) (ht : AuxNs311 L t) (h : aux_sym_223 Ω Λ) (S : Finset Y)
    (hS : ∀ V, Over L Ω V → ∀ s ∈ S, s ∈ Λ V) :
    AuxNs29 Λ (fun b : aux_sym_3292 L t => aux_sym_156 b.1 (S : Set Y)) (.span Ω (S : Set Y)) ∧
      AuxNs1608 (fun b : aux_sym_3292 L t => aux_sym_156 b.1 (S : Set Y)) (.span Ω (S : Set Y)) S := by
  obtain ⟨g1, g2⟩ := hG L Ω t ht Y S
  refine ⟨⟨g1, fun b V hV φ hφ hn => ?_⟩, fun s hs => ⟨Submodule.subset_span hs, fun b => ?_⟩⟩
  · obtain ⟨c, hc, rfl⟩ := (g2 b φ hφ 1).mp hn
    exact h.aux_sym_39 hV hc (hS V hV.over)
  · refine (g2 b s (Submodule.subset_span hs) 1).mpr ⟨fun z => if z = s then 1 else 0, fun z _ => ?_, ?_⟩
    · by_cases h : z = s <;> simp [h]
    · simp [ite_smul, Finset.mem_coe.mp hs]

theorem aux_le_lem_1684 (hG : AuxStruct2) (ht : AuxNs311 L t) (S : Finset Y) (f : Y →ₗ[Ω] Y) {ν : aux_sym_3292 L t → Y → ℝ≥0}
    {U : Submodule Ω Y} (hU : AuxNs1126 ν U) (hS : ∀ s ∈ S, f s ∈ U ∧ ∀ b, ν b (f s) ≤ 1) :
    ∀ φ ∈ Submodule.span Ω (S : Set Y), f φ ∈ U ∧ ∀ b, ν b (f φ) ≤ aux_sym_156 b.1 (S : Set Y) φ := fun φ hφ => by
  refine ⟨(Submodule.span_le (p := U.comap f)).mpr (fun s hs => (hS s hs).1) hφ, fun b => ?_⟩
  obtain ⟨c, hc, e⟩ := ((hG L Ω t ht Y S).2 b φ hφ _).mp le_rfl
  generalize aux_sym_156 b.1 (S : Set Y) φ = r at hc
  rw [e, map_sum]
  refine sum_le_of_nnreal_finset_lem_2 (hU.1 b) _ fun s hs => ?_
  rw [map_smul, aux_eq_lem_10001 (hU.1 b) _ (hS s hs).1]
  exact ⟨U.smul_mem _ (hS s hs).1, (mul_le_of_le_one_right' ((hS s hs).2 b)).trans (hc s hs)⟩

theorem aux_le_lem_15 (b : aux_sym_3292 L t) (c : L) : b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

end

theorem aux_lem_33343 : auxDef_8220 := by
  intro ⟨hC, hA⟩ hG h_step_22483 h_step_23787 h_step_9985 h_step_3354 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ ⟨j₀⟩ S₀ S hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := h_step_23787 L Ω K t x ht hx B hB F y hy
  have hD := h_step_9985 L Ω K t x ht hx B hB F y hy E l hL
  have aux_sym_3125 : ∀ j, aux_sym_6166 (S j) := fun j => (hW j).2.1
  have n0 := (hW j₀).1
  obtain ⟨C, h_step_8071⟩ := h_step_3354 L Ω K t x ht hx B hB F y hy J S₀ S hW
  refine ⟨max C (aux_decl_262 Ω y B (aux_decl_224 K S₀) (aux_decl_224 K S₀) / 2 -
    aux_sym_2348 (fun b : aux_sym_3292 L t => aux_sym_156 b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F))), fun α => ?_⟩
  induction α using of_finsupp_lem_7 with
  | h0 =>
    intro ν U hI hH
    have hP := of_nnreal_lem_424 h_step_22483 hL hW j₀ 0
    have e0 : aux_sym_5807 K S₀ S 0 = aux_decl_224 K S₀ := by simp [aux_sym_5807, mono]
    have e1 : aux_decl_144 S₀ S 0 = S₀ := by simp [aux_decl_144]
    rw [e0] at hP hI ⊢
    rw [e1] at hH
    obtain ⟨d1, d2⟩ := hD _ hP
    rw [(hL.cl _ n0).1, ← (hW j₀).2.2.1] at d1 d2
    have k := aux_le_lem_1684 hG ht S₀ LinearMap.id hI.1 hH
    have aux_sym_1384 : U = Submodule.span Ω (S₀ : Set F) := le_antisymm (d2 ν U hI).1 fun φ h => (k φ h).1
    have aux_sym_5555 := le_of_submodule_linear_map_lem_4 hA ht (ν' := ν) LinearMap.id (hG L Ω t ht F S₀).1 (by rw [Submodule.map_id, ← aux_sym_1384]; exact hI.1)
      (fun b v aux_sym_6589 => (k v aux_sym_6589).2 b) fun _ _ h => h
    rw [Submodule.map_id] at aux_sym_5555
    refine ⟨aux_sym_1384 ▸ d1, ?_⟩
    simp only [Finsupp.zero_apply, Nat.cast_zero, Finset.sum_const_zero, zero_add, mul_one]
    rw [aux_sym_1384]
    linarith [le_max_right C (aux_decl_262 Ω y B (aux_decl_224 K S₀) (aux_decl_224 K S₀) / 2 -
      aux_sym_2348 (fun b : aux_sym_3292 L t => aux_sym_156 b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F)))]
  | h α j ih =>
    intro ν U hI hH
    obtain ⟨c, a, ha, h⟩ := h_step_8071 j
    obtain ⟨g1, g2⟩ := of_finset_lem_330 hG ht (aux_lem_13433 (aux_sym_5807 K S₀ S α)) (aux_decl_144 S₀ S α) fun V hV s hs =>
      aux_mem_lem_1324 n0 aux_sym_3125 α hV hs
    obtain ⟨aux_sym_7635, aux_sym_4725⟩ := ih _ _ g1 g2
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := h α _ rfl _ ν _ U g1 aux_sym_7635 hI (aux_le_lem_1684 hG ht _ (LinearMap.mulLeft Ω a) hI.1 fun s hs => by
      have q : ∀ r : S j, algebraMap L Ω (c r) • (s * r) ∈ U ∧ ∀ b, ν b (algebraMap L Ω (c r) • (s * r)) ≤ 1 := fun r => by
        obtain ⟨aux_sym_1323, aux_sym_1492⟩ := hH (s * r) (by rw [finsupp_eq_of_finset_lem_5]; exact Finset.mul_mem_mul hs r.2)
        exact ⟨U.smul_mem _ aux_sym_1323, fun b => by
          rw [aux_eq_lem_10001 (hI.1.1 b) _ aux_sym_1323]; exact mul_le_one' (aux_le_lem_15 b _) (aux_sym_1492 b)⟩
      have e : LinearMap.mulLeft Ω a s = ∑ r : S j, algebraMap L Ω (c r) • (s * r) := by
        rw [LinearMap.mulLeft_apply, ha, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by rw [Algebra.smul_def]; ring
      rw [e]
      exact ⟨sum_mem fun r _ => (q r).1, fun b => sum_le_of_nnreal_finset_lem_2 (hI.1.1 b) _ fun r _ => ⟨(q r).1, (q r).2 b⟩⟩) hH
    refine ⟨aux_sym_5336, ?_⟩
    have e : ∑ i, ((α + Finsupp.single j 1 : J →₀ ℕ) i : ℝ) = ∑ i, (α i : ℝ) + 1 := by
      simp [Finset.sum_add_distrib, Finsupp.single_apply]
    rw [e]
    linarith [le_max_left C (aux_decl_262 Ω y B (aux_decl_224 K S₀) (aux_decl_224 K S₀) / 2 -
      aux_sym_2348 (fun b : aux_sym_3292 L t => aux_sym_156 b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F)))]

end aux_sym_5167.AuxNs6225.AuxNs4727
