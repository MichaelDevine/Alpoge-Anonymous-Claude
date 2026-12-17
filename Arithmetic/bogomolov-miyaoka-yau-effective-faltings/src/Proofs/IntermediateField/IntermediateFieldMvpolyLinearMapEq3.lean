import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem6
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem finsupp_sum_eq_lem_4 {J : Type} [Fintype J] (α : J →₀ ℕ) (j : J) :
    ∑ i, ((α + Finsupp.single j 1 : J →₀ ℕ) i : ℝ) = ∑ i, (α i : ℝ) + 1 := by
  simp [Finset.sum_add_distrib, Finsupp.single_apply]

theorem aux_lem_3767 : auxDef_3557 := by
  intro _ h_step_1903 h_step_22483 h_step_23787 h_step_3354 h_step_14141 h_step_18801 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ ⟨j₀⟩ S₀ S R hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := h_step_23787 L Ω K t x ht hx B hB F y hy
  choose aux_sym_3055 aux_sym_2416 q aux_sym_1323 aux_sym_1492 using hW
  have n0 := (aux_sym_3055 j₀).1
  obtain ⟨T, hT⟩ : ∃ T : J ⊕ J → Finset F, T = Sum.elim S R := ⟨_, rfl⟩
  have hW : ∀ j, aux_sym_4585 Ω S₀ (T j) := by rintro (j | j) <;> simp [hT, aux_sym_3055, aux_sym_2416]
  have aux_sym_10039 : ∀ j, aux_sym_6166 (T j) := fun j => (hW j).2.1
  obtain ⟨C, h_step_8071⟩ := h_step_3354 L Ω K t x ht hx B hB F y hy _ S₀ T hW
  have up : ∀ β a, AuxNs346 L t y B (aux_sym_215 F (aux_sym_5807 K S₀ T β)) (fun _ : Unit => aux_sym_5807 K S₀ T β) a → ∀ γ,
      AuxNs346 L t y B (aux_sym_215 F (aux_sym_5807 K S₀ T (β + γ))) (fun _ : Unit => aux_sym_5807 K S₀ T (β + γ)) (a + C * ∑ i, (γ i : ℝ)) := by
    intro β a h γ
    induction γ using of_finsupp_lem_7 with
    | h0 => simpa using h
    | h γ j ih =>
      obtain ⟨ν, U, h1, h2, h3⟩ := ih
      obtain ⟨c, s, hs, k⟩ := h_step_8071 j
      rw [← add_assoc]
      obtain ⟨ν', U', a1, a2, a3, aux_sym_6438⟩ := h_step_1903 L Ω t ht F ν U (LinearMap.mulLeft Ω s)
        (aux_decl_144 S₀ T (β + γ + Finsupp.single j 1)) h1.1
      have hI : AuxNs29 (aux_sym_215 F (aux_sym_5807 K S₀ T (β + γ + Finsupp.single j 1))) ν' U' := ⟨a1, fun b V hV ψ hψ hn => by
        obtain ⟨φ, m1, aux_sym_1112, e, aux_sym_9946, rfl⟩ := aux_sym_6438 b ψ hψ hn
        refine (aux_lem_13433 (Ω := Ω) _ V).2.1 _ ?_ _
          ((aux_lem_13433 _).aux_sym_39 hV aux_sym_9946 fun s hs => aux_mem_lem_1324 n0 aux_sym_10039 _ hV.over hs)
        have aux_sym_3185 : V.valuation (algebraMap F K φ) ≤ aux_decl_53 (aux_sym_5807 K S₀ T (β + γ)) V := h1.2 b V hV φ m1 aux_sym_1112
        have aux_sym_8362 : V.valuation (algebraMap F K s) ≤ aux_decl_53 (aux_decl_224 K (T j)) V := by
          rw [hs, map_sum]
          refine V.valuation.map_sum_le fun r _ => ?_
          rw [map_mul, map_mul, aux_sym_2745, ← IsScalarTower.algebraMap_apply]
          exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (hV.over _))).trans (alg_hom_le_of_finset_lem (aux_sym_10039 j) V r.2)
        change V.valuation (algebraMap F K (s * φ)) ≤ aux_decl_53 _ V
        rw [aux_sym_9642, aux_lem_32305, map_mul, map_mul, mul_comm]
        exact mul_le_mul' aux_sym_3185 aux_sym_8362⟩
      simp only [Finset.univ_unique, Finset.sum_singleton] at h2 h3
      obtain ⟨aux_sym_5336, aux_sym_5555⟩ := k _ _ rfl ν ν' U U' h1 h2 hI a2 a3
      refine ⟨ν', U', hI, by simpa using aux_sym_5336, ?_⟩
      rw [finsupp_sum_eq_lem_4]
      simp only [Finset.univ_unique, Finset.sum_singleton]
      linarith
  obtain ⟨n, hn⟩ := (Set.finite_range fun j => ((q j).length : ℝ)).bddAbove
  have ex : ∀ α : J →₀ ℕ, ∃ (β γ : J ⊕ J →₀ ℕ) (z : List F), aux_sym_5807 K S₀ T β = aux_sym_5807 K S₀ S α ∧
      ∑ i, (γ i : ℝ) = ∑ i, (α i : ℝ) ∧ AuxNs2755 Ω z ∧ (z.length : ℝ) ≤ n * ∑ i, (α i : ℝ) ∧
      aux_sym_7859 L Ω (aux_sym_5807 K S₀ T (β + γ)) (aux_decl_224 K S₀ + (0 + listSumDef_10 K z)) := fun α => by
    induction α using of_finsupp_lem_7 with
    | h0 => exact ⟨0, 0, [], by simp [aux_sym_5807, mono], by simp, by simp [AuxNs2755], by simp, fun V _ => by
        simp [aux_sym_5807, mono, aux_sym_6194]⟩
    | h α j ih =>
      obtain ⟨β, γ, z, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩ := ih
      refine ⟨β + Finsupp.single (.inl j) 1, γ + Finsupp.single (.inr j) 1, z ++ q j, ?_, ?_, fun u hu => ?_, ?_,
        fun V hV => ?_⟩
      · rw [aux_sym_9642, aux_sym_9642, e1, hT]; rfl
      · rw [finsupp_sum_eq_lem_4, finsupp_sum_eq_lem_4, e2]
      · exact (List.mem_append.mp hu).elim (aux_sym_7858 u) (aux_sym_1323 j u)
      · rw [finsupp_sum_eq_lem_4, List.length_append]
        push_cast
        linarith [hn ⟨j, rfl⟩]
      · rw [← add_assoc, add_right_comm β, aux_sym_9642, aux_sym_9642, add_assoc, aux_lem_32305, aux_sym_6595 V hV, eq_of_list_lem_118, hT,
          Sum.elim_inl, Sum.elim_inr, ← aux_sym_1492 j V hV, ← aux_lem_32305]
        congr 1; abel
  have hP : AuxNs11 L t y B (aux_decl_224 K S₀ + 0) := by simpa [aux_sym_5807, mono] using of_nnreal_lem_424 h_step_22483 hL hW (.inl j₀) 0
  obtain ⟨C', hC'⟩ := h_step_18801 L Ω K t x ht hx B hB F y hy _ y hP (of_alg_hom_lem_141 hx hy)
  refine ⟨max (C + n) (C' - aux_decl_262 Ω y B (aux_decl_224 K S₀) (aux_decl_224 K S₀) / 2), fun α ν U hI hr => ?_⟩
  obtain ⟨β, γ, z, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩ := ex α
  obtain ⟨ν₁, U₁, h1, h2, h3⟩ := up β (aux_decl_262 Ω y B (aux_sym_5807 K S₀ S α) (aux_sym_5807 K S₀ S α) / 2 - aux_sym_2348 ν U)
    ⟨ν, U, e1 ▸ hI, by simpa [e1] using hr, by simp [e1]⟩ γ
  obtain ⟨ν₂, U₂, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := h_step_14141 L Ω K t x ht hx B hB F y hy F Unit _ _ (aux_lem_2910 (aux_decl_224 K S₀)) z 0 _ trivial aux_sym_7858
    (fun _ => hP) ⟨ν₁, U₁, h1.aux_sym_1626 aux_sym_6595, by simpa only [aux_sym_6595.aux_sym_378.aux_sym_74 hB] using h2, by
      simpa only [aux_sym_6595.aux_sym_378.aux_decl_262 hB aux_sym_6595.aux_sym_378] using h3⟩
  have aux_sym_9236 := hC' 0 ν₂ U₂ (by simpa using aux_sym_5336) (by simpa using aux_sym_5555)
  simp only [Finset.univ_unique, Finset.sum_singleton, add_zero, e2, Nat.cast_zero, zero_mul, zero_add] at aux_sym_3657 aux_sym_9236
  have s0 : 0 ≤ ∑ i, (α i : ℝ) := by positivity
  nlinarith [le_max_right (C + n) (C' - aux_decl_262 Ω y B (aux_decl_224 K S₀) (aux_decl_224 K S₀) / 2),
    mul_le_mul_of_nonneg_right (le_max_left (C + n) (C' - aux_decl_262 Ω y B (aux_decl_224 K S₀) (aux_decl_224 K S₀) / 2)) s0]

end aux_sym_5167.AuxNs6225.AuxNs4727
