import Proofs.IntermediateField.IntermediateFieldMvpolyNnreal2
import Proofs.IntermediateField.IntermediateFieldMvpolyLinearMapEq
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem aux_lem_19904 : auxDef_10767 := by
  intro ⟨hC, hA⟩ h_step_6291 h_step_22483 h_step_23787 h_step_51950 h_step_36235 h_step_19722 hTop h_step_50447 hUp L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M
    hc hσ o' M' hc'
  have := hx.closed
  obtain ⟨F, _, _, _, _, _, y, l, H, H', hy, -, hH, h_step_47210, hd⟩ := h_step_51950 L Ω K t x ht hx B hB W σ o G e M hc o' M' hc' 0
  generalize 0 + listSumDef_10 K l = E at hH h_step_47210
  obtain ⟨E', l', hL⟩ := h_step_23787 L Ω K t x ht hx B hB F y hy
  choose q R aux_sym_1323 nR aux_sym_10836 using fun i => h_step_6291 L Ω K t x ht hx F y hy _ (h_step_47210 i).2.1
  have my := of_alg_hom_lem_141 hx hy
  obtain ⟨S₀, hW⟩ := h_step_36235 Ω F (σ ⊕ σ ⊕ σ) (Sum.elim (fun i => (H i).image (· i))
      (Sum.elim (fun i => (H' i).image (· i)) fun i => {1, y} * R i)) (by
    rintro (i | i | i)
    · exact ⟨(hH i).2.1, (hd i).1⟩
    · exact ⟨(h_step_47210 i).2.1, (hd i).2⟩
    · have n := (finset_lem_56 y).mul (nR i)
      have := (hL.add _ _ (aux_decl_224 K ({1, y} * R i)) (of_finset_lem_265 (finset_lem_56 y)) (of_finset_lem_265 (nR i)) fun V _ => by
        rw [aux_lem_32305, ← eq_of_finset_lem_273 (finset_lem_56 y) (nR i)]).1
      rw [(hL.cl _ n).1, (hL.cl _ (nR i)).1, (hL.cl _ (finset_lem_56 y)).1] at this
      refine ⟨n, ?_⟩
      change 0 < (aux_sym_3308 Ω ({1, y} * R i)).aux_sym_377
      have h1 := ((h_step_22483 Ω F).1 _ (nR i)).2.1
      have h2 := ((h_step_22483 Ω F).2.2 y my).2
      rw [this, AuxNs84.aux_lem_25787]
      omega)
  have aux_sym_3055 : ∀ i, aux_sym_4585 Ω S₀ ((H i).image (· i)) := fun i => hW (.inl i)
  have aux_sym_2416 : ∀ i, aux_sym_4585 Ω S₀ ((H' i).image (· i)) := fun i => hW (.inr (.inl i))
  obtain ⟨C₁, hT⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o G e M hc hσ _ H hH S₀ aux_sym_3055
  obtain ⟨_, hT'⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o' G e M' hc' hσ _ H' h_step_47210 S₀ aux_sym_2416
  obtain ⟨C₂, hU⟩ := hUp L Ω K t x ht hx B hB F y hy σ S₀ _ (fun i => {1, y} * R i) fun i =>
    ⟨aux_sym_2416 i, hW (.inr (.inr i)), y :: q i, fun u hu => (List.mem_cons.mp hu).elim (fun h => my u (by simp [h])) (aux_sym_1323 i u),
      fun V hV => by rw [eq_of_list_lem_84, aux_lem_32305, aux_sym_10836 i V hV, aux_lem_32305, aux_lem_32305, eq_of_finset_lem_273 (finset_lem_56 y) (nR i), mul_left_comm]⟩
  refine ⟨E, aux_decl_224 K S₀, 2 * |C₁ + C₂|, fun m I hI => ?_⟩
  have low : ∀ o : aux_sym_1238 σ, auxDef_11444 o m I := fun o α h => ⟨(hI α).mp h, fun β hβ _ => (hI β).mpr hβ⟩
  obtain ⟨ν, U, a1, a2, a3⟩ := hT m I (low o)
  obtain ⟨ν', U', aux_sym_8407, aux_sym_6691, -⟩ := hT' m I (low o')
  obtain ⟨_, p, hp⟩ := (h_step_19722 L Ω K t x ht hx F W σ o G e M hc m I).1.aux_sym_6678
  obtain ⟨_, _, -, -, -, k⟩ := h_step_50447 L Ω K t x ht hx B hB F y hy _ I _ p _ ν' U' (hp _) aux_sym_8407
  have le := (k fun α => (of_nnreal_lem_424 h_step_22483 hL aux_sym_3055 hσ.some α.1).aux_sym_1626 hB (of_finset_sum_lem_11 hH S₀ ((hI α).mp α.2))).1
  clear k hp p
  obtain ⟨_, p, hp⟩ := (h_step_19722 L Ω K t x ht hx F W σ o' G e M' hc' m I).1.aux_sym_6678
  obtain ⟨ν₁, U₁, -, e2, aux_sym_5336, k⟩ := h_step_50447 L Ω K t x ht hx B hB F y hy _ I _ p _ ν U (hp _) a1
  have s' := fun α : I => of_finset_sum_lem_11 h_step_47210 S₀ ((hI α).mp α.2)
  obtain ⟨le', full⟩ := k fun α => (of_nnreal_lem_424 h_step_22483 hL aux_sym_2416 hσ.some α.1).aux_sym_1626 hB (s' α)
  have aux_sym_5555 : aux_sym_2348 ν U ≤ ∑ α : I, (aux_decl_262 Ω y B (mono M' α + (aux_decl_224 K S₀ + (m : ℚ) • E))
      (mono M' α + (aux_decl_224 K S₀ + (m : ℚ) • E)) / 2 + C₂ * (m + 1)) := by
    rw [e2]
    refine Finset.sum_le_sum fun α _ => ?_
    have := hU α.1 _ _ ((aux_sym_5336 α).1.aux_sym_1626 (s' α)) ((full (by linarith) α).trans ((s' α).aux_sym_378.aux_sym_74 hB))
    rw [(s' α).aux_sym_378.aux_decl_262 hB (s' α).aux_sym_378, ← (hI α).mp α.2]
    push_cast
    exact this
  have aux_sym_2971 : ∀ (M : σ → AuxNs190 K), ∑ α ∈ I, B (mono (fun i => M i + E) α + aux_decl_224 K S₀) (mono (fun i => M i + E) α + aux_decl_224 K S₀) =
      ∑ α : I, B (mono M α + (aux_decl_224 K S₀ + (m : ℚ) • E)) (mono M α + (aux_decl_224 K S₀ + (m : ℚ) • E)) := fun M => by
    rw [← Finset.sum_coe_sort I]
    exact Finset.sum_congr rfl fun α _ => by rw [sum_eq_lem_754, (hI α).mp α.2, add_assoc, add_comm (aux_decl_224 K S₀)]
  rw [aux_sym_2971, aux_sym_2971]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at aux_sym_5555
  simp only [aux_decl_262] at a3 aux_sym_5555
  rw [← Finset.sum_div, ← Finset.mul_sum] at a3 aux_sym_5555
  have d1 := aux_lem_386 hC hx hy
  have aux_sym_6438 : (C₁ + C₂) * (m + 1) * I.card ≤ |C₁ + C₂| * (m + 1) * I.card := by gcongr; exact le_abs_self _
  have aux_sym_6135 : 0 ≤ |C₁ + C₂| * (m + 1) * I.card := by positivity
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le d1)
  nlinarith [mul_le_mul_of_nonneg_right d1 aux_sym_6135]

theorem sum_eq_of_linear_map_lem_2 {K σ : Type} [Field K] [Fintype σ] (B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ) (M : σ → AuxNs190 K) (α : σ →₀ ℕ) :
    B (mono M α) (mono M α) = ∑ i, ∑ j, α i * α j * B (M i) (M j) := by
  rw [mono, LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [Nat.cast_smul_eq_nsmul]; ring

theorem aux_lem_20978 : auxDef_11878 := by
  intro h_step_24698 h_step_52128 hComp L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc'
  have := hx.closed
  rcases isEmpty_or_nonempty σ with _ | hσ
  · simp
  obtain ⟨E, D, C, h⟩ := hComp L Ω K t x ht hx B hB W σ o G e M hc hσ o' M' hc'
  have s := (h_step_24698 L Ω K t x ht hx W σ o G e M hc o' M' hc').aux_sym_378
  obtain ⟨c, c0, hb⟩ := aux_lem_31155 (B D) fun i => M i + E
  obtain ⟨c', h_step_5013, hb'⟩ := aux_lem_31155 (B D) fun i => M' i + E
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Fintype.card σ := ⟨_, rfl⟩
  have h_step_16186 : 1 ≤ ρ := by rw [hρ]; exact_mod_cast Fintype.card_pos
  have e1 : ∑ i, ∑ j, B (M i + E) (M j + E) = ∑ i, ∑ j, B (M' i + E) (M' j + E) := by
    have := s.add (aux_sym_9993.rfl (D := ∑ _i : σ, E))
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at this
    have := this.both hB this
    rw [LinearMap.map_sum₂, LinearMap.map_sum₂] at this
    simpa only [map_sum] using this
  have e2 : ∀ M : σ → AuxNs190 K, ∑ i, B (M i + E) (M i + E) = ∑ i, B (M i) (M i) + 2 * B E (∑ i, M i) + ∑ _i : σ, B E E :=
    fun M => by
      rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [map_add, LinearMap.add_apply, hB.symm (M i) E]; ring
  by_contra hn
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ∑ i, B (M i) (M i) - ∑ i, B (M' i) (M' i) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (ρ * (ρ + 1) * (|C| + 2 * c + 2 * c') / δ)
  rw [div_lt_iff₀ δ0] at hm
  obtain ⟨I, hI⟩ : ∃ I : Finset (σ →₀ ℕ), ∀ α, α ∈ I ↔ ∑ i, α i = m :=
    ⟨Finset.finsuppAntidiag Finset.univ m, fun α => by simp⟩
  have aux_sym_7350 : (0 : ℝ) < I.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨Finsupp.single hσ.some m, (hI _).mpr (by simp [Finsupp.single_apply])⟩
  have k : ∑ α ∈ I, B (mono (fun i => M i + E) α) (mono (fun i => M i + E) α) ≤
      ∑ α ∈ I, B (mono (fun i => M' i + E) α) (mono (fun i => M' i + E) α) + (|C| + 2 * c + 2 * c') * (m + 1) * I.card := by
    have h1 := h m I hI
    simp only [map_add, LinearMap.add_apply, hB.symm _ D, Finset.sum_add_distrib] at h1
    have a1 := Finset.card_nsmul_le_sum I (fun α => B D (mono (fun i => M i + E) α)) (-(c * m)) fun α hα => by
      rw [← (hI α).mp hα]; exact (abs_le.mp (hb α)).1
    have a2 := Finset.sum_le_card_nsmul I (fun α => B D (mono (fun i => M' i + E) α)) (c' * m) fun α hα => by
      rw [← (hI α).mp hα]; exact (abs_le.mp (hb' α)).2
    have a3 : C * (m + 1) * I.card ≤ |C| * (m + 1) * I.card := by gcongr; exact le_abs_self _
    rw [nsmul_eq_mul] at a1 a2
    nlinarith [mul_nonneg c0 aux_sym_7350.le, mul_nonneg h_step_5013 aux_sym_7350.le]
  simp only [sum_eq_of_linear_map_lem_2] at k
  have k' := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ ρ * (ρ + 1))
  rw [mul_add (ρ * (ρ + 1)), h_step_52128 σ m I hI _ ρ hρ, h_step_52128 σ m I hI _ ρ hρ, e1, e2, e2, s.right hB] at k'
  have m0 : (0 : ℝ) ≤ m := by positivity
  have aux_sym_5555 : I.card * (m * (m + ρ) * δ) ≤ I.card * (ρ * (ρ + 1) * (|C| + 2 * c + 2 * c') * (m + 1)) := by
    rw [hδ]; linarith
  have aux_sym_3657 := le_of_mul_le_mul_left aux_sym_5555 aux_sym_7350
  nlinarith [mul_lt_mul_of_pos_right hm (by positivity : (0 : ℝ) < m + 1), mul_nonneg (mul_nonneg m0 δ0.le) (sub_nonneg.mpr h_step_16186)]

end aux_sym_5167.AuxNs6225.AuxNs4727
