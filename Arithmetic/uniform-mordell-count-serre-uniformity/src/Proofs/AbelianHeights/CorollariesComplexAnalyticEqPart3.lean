module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart44
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq

@[expose] public section

namespace Corollaries

open Filter Topology

private lemma complex_analytic_eq_lem_28 (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (countable_of_Lindelof_of_discrete (X := L.lattice))

private lemma abelian_heights_le_lem_306 (L M : PeriodPair) (h₂ : L.g₂ = M.g₂) (h₃ : L.g₃ = M.g₃) :
    ∀ n, 2 ≤ n → L.G (2 * n) = M.G (2 * n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | h4
    · have h : (60 : ℂ) * L.G 4 = 60 * M.G 4 := h₂
      have := mul_left_cancel₀ (by norm_num : (60 : ℂ) ≠ 0) h
      simpa using this
    · have h : (140 : ℂ) * L.G 6 = 140 * M.G 6 := h₃
      have := mul_left_cancel₀ (by norm_num : (140 : ℂ) ≠ 0) h
      simpa using this
    · have hL := abelian_heights_exists_lem_160 L n h4
      have hM := abelian_heights_exists_lem_160 M n h4
      have hsum : ∑ m ∈ Finset.Icc 2 (n - 2), ((2 * (m : ℂ) - 1) * L.G (2 * m)) *
            ((2 * ((n - m : ℕ) : ℂ) - 1) * L.G (2 * (n - m))) =
          ∑ m ∈ Finset.Icc 2 (n - 2), ((2 * (m : ℂ) - 1) * M.G (2 * m)) *
            ((2 * ((n - m : ℕ) : ℂ) - 1) * M.G (2 * (n - m))) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        rw [ih m (by omega) hm.1, ih (n - m) (by omega) (by omega)]
      have h1 : (2 * (n : ℂ) + 1) ≠ 0 := by exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)
      have h2 : (n : ℂ) - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 3 by omega))
      have h3 : 2 * (n : ℂ) - 1 ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast (show 2 * n ≠ 1 by omega))
      have hX : ((2 * n + 1) * (n - 3) : ℂ) ≠ 0 := mul_ne_zero h1 h2
      have := mul_left_cancel₀ hX ((hL.trans (by rw [hsum])).trans hM.symm)
      exact mul_left_cancel₀ h3 this

private lemma abelian_heights_le_lem_590 (L M : PeriodPair) (h₂ : L.g₂ = M.g₂) (h₃ : L.g₃ = M.g₃) :
    ∀ r, 3 ≤ r → L.G r = M.G r := by
  intro r hr
  rcases Nat.even_or_odd r with ⟨n, rfl⟩ | hodd
  · have := abelian_heights_le_lem_306 L M h₂ h₃ n (by omega)
    rwa [two_mul] at this
  · rw [L.G_eq_zero_of_odd r hodd, M.G_eq_zero_of_odd r hodd]

private lemma abelian_heights_eq_lem_1810 (L M : PeriodPair) (h₂ : L.g₂ = M.g₂) (h₃ : L.g₃ = M.g₃) :
    ∀ z, z ∉ L.lattice → z ∉ M.lattice → L.weierstrassP z = M.weierstrassP z := by
  have hG := abelian_heights_le_lem_590 L M h₂ h₃
  have h_le_hyp_1048 := L.hasFPowerSeriesAt_weierstrassPExcept 0
  have hMs := M.hasFPowerSeriesAt_weierstrassPExcept 0
  have h_step_hyp_52186 : (FormalMultilinearSeries.ofScalars ℂ fun i : ℕ ↦
        if i = 0 then L.weierstrassPExcept 0 0 else (i + 1) * L.sumInvPow 0 (i + 2)) =
      (FormalMultilinearSeries.ofScalars ℂ fun i : ℕ ↦
        if i = 0 then M.weierstrassPExcept 0 0 else (i + 1) * M.sumInvPow 0 (i + 2)) := by
    congr 1
    funext i
    split_ifs with hi
    · simp
    · rw [PeriodPair.sumInvPow_zero, PeriodPair.sumInvPow_zero, hG _ (by omega)]
  rw [h_step_hyp_52186] at h_le_hyp_1048
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : L.weierstrassPExcept 0 =ᶠ[𝓝 0] M.weierstrassPExcept 0 := by
    have h := h_le_hyp_1048.sub hMs
    rw [sub_self] at h
    filter_upwards [h.eventually_eq_zero] with z hz
    simpa [sub_eq_zero] using hz
  set U : Set ℂ := ((L.lattice : Set ℂ) \ {0} ∪ ((M.lattice : Set ℂ) \ {0}))ᶜ with h_step_hyp_7584
  have hU : IsPreconnected U :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (((complex_analytic_eq_lem_28 L).mono Set.sdiff_subset).union
        ((complex_analytic_eq_lem_28 M).mono Set.sdiff_subset))).2
  have hf : AnalyticOnNhd ℂ (L.weierstrassPExcept 0) U :=
    (L.analyticOnNhd_weierstrassPExcept 0).mono
      (Set.compl_subset_compl.mpr Set.subset_union_left)
  have hg : AnalyticOnNhd ℂ (M.weierstrassPExcept 0) U :=
    (M.analyticOnNhd_weierstrassPExcept 0).mono
      (Set.compl_subset_compl.mpr Set.subset_union_right)
  have h0 : (0 : ℂ) ∈ U := by simp [h_step_hyp_7584]
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq hg hU h0 matrix_linear_eq_of_mvpoly_poly_lem_12
  intro z h_mem_hyp_3538 h_step_hyp_58938
  have h_mem_hyp_1992 : z ∈ U := by
    simp only [h_step_hyp_7584, Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, SetLike.mem_coe, not_or,
      not_and]
    exact ⟨fun h => absurd h h_mem_hyp_3538, fun h => absurd h h_step_hyp_58938⟩
  have h := heq h_mem_hyp_1992
  rw [L.weierstrassPExcept_def ⟨0, zero_mem _⟩, M.weierstrassPExcept_def ⟨0, zero_mem _⟩] at h
  exact add_right_cancel h

private lemma abelian_heights_le_lem_1174 (L M : PeriodPair) (h₂ : L.g₂ = M.g₂) (h₃ : L.g₃ = M.g₃) :
    M.lattice ≤ L.lattice := by
  intro ω hω
  have hP := abelian_heights_eq_lem_1810 L M h₂ h₃
  set S : Set ℂ := (L.lattice : Set ℂ) ∪ (M.lattice : Set ℂ) with hS
  have hSc : S.Countable := (complex_analytic_eq_lem_28 L).union (complex_analytic_eq_lem_28 M)
  set B : Set ℂ := S ∪ (fun z => z + ω) ⁻¹' S ∪ (fun z => 2 * z + ω) ⁻¹' (L.lattice : Set ℂ)
    with hB
  have hBc : B.Countable := by
    refine (hSc.union (hSc.preimage (add_left_injective ω))).union ?_
    refine (complex_analytic_eq_lem_28 L).preimage ?_
    intro a b hab
    have : 2 * a = 2 * b := add_right_cancel hab
    exact mul_left_cancel₀ two_ne_zero this
  obtain ⟨z, hz⟩ := (Set.Countable.dense_compl ℂ hBc).nonempty
  simp only [hB, hS, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, SetLike.mem_coe,
    not_or] at hz
  obtain ⟨⟨⟨h_mem_hyp_3538, h_step_hyp_58938⟩, h_step_hyp_43378, h_step_hyp_22506⟩, h2⟩ := hz
  have h1 : L.weierstrassP (z + ω) = L.weierstrassP z := by
    rw [hP (z + ω) h_step_hyp_43378 h_step_hyp_22506, hP z h_mem_hyp_3538 h_step_hyp_58938]
    exact M.weierstrassP_add_coe z ⟨ω, hω⟩
  rcases (deriv_eq_lem_500 L).2 (z + ω) h_step_hyp_43378 z h_mem_hyp_3538 h1 with h | h
  · simpa using h
  · exact absurd (by convert h using 1; ring) h2

theorem abelian_heights_eq_lem_2374 (L M : PeriodPair) (h₂ : L.g₂ = M.g₂) (h₃ : L.g₃ = M.g₃) :
    L.lattice = M.lattice :=
  le_antisymm (abelian_heights_le_lem_1174 M L h₂.symm h₃.symm) (abelian_heights_le_lem_1174 L M h₂ h₃)

theorem abelian_heights_eq_lem_1950 (L M : PeriodPair) (h : L.lattice = M.lattice) :
    L.weierstrassP = M.weierstrassP ∧ (∀ r, L.G r = M.G r) ∧ L.g₂ = M.g₂ ∧ L.g₃ = M.g₃ := by
  have hG : ∀ r, L.G r = M.G r := by
    intro r
    unfold PeriodPair.G
    rw [h]
  refine ⟨?_, hG, by simp [PeriodPair.g₂, hG], by simp [PeriodPair.g₃, hG]⟩
  funext z
  unfold PeriodPair.weierstrassP
  rw [h]

theorem abelian_heights_iff_lem_106 (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) :
    ∃ M : PeriodPair, (∀ z, z ∈ M.lattice ↔ c⁻¹ * z ∈ L.lattice) ∧ M.g₂ * c ^ 4 = L.g₂ ∧
      M.g₃ * c ^ 6 = L.g₃ ∧ ∀ z, M.weierstrassP (c * z) * c ^ 2 = L.weierstrassP z := by
  have det_exists_lem_30 : LinearMap.ker (LinearMap.mulLeft ℝ c : ℂ →ₗ[ℝ] ℂ) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact mul_right_injective₀ hc
  have hind : LinearIndependent ℝ ![c * L.ω₁, c * L.ω₂] := by
    have := L.indep.map' (LinearMap.mulLeft ℝ c) det_exists_lem_30
    convert this using 1
    ext i
    fin_cases i <;> simp
  let M : PeriodPair := ⟨c * L.ω₁, c * L.ω₂, hind⟩
  have hmem : ∀ z, z ∈ M.lattice ↔ c⁻¹ * z ∈ L.lattice := by
    intro z
    rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
    constructor
    · rintro ⟨m, n, h⟩
      refine ⟨m, n, ?_⟩
      rw [← h]
      simp only [M]
      field_simp
    · rintro ⟨m, n, h⟩
      refine ⟨m, n, ?_⟩
      simp only [M]
      have : z = c * (c⁻¹ * z) := by field_simp
      rw [this, ← h]
      ring
  have hto : ∀ l : L.lattice, c * (l : ℂ) ∈ M.lattice := fun l => (hmem _).2 (by
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]; exact l.2)
  let e : L.lattice ≃ M.lattice :=
    { toFun := fun l => ⟨c * l, hto l⟩
      invFun := fun m => ⟨c⁻¹ * m, (hmem _).1 m.2⟩
      left_inv := fun l => by ext; simp [hc]
      right_inv := fun m => by ext; simp [hc] }
  have hG : ∀ r, M.G r * c ^ r = L.G r := by
    intro r
    unfold PeriodPair.G
    rw [← e.tsum_eq, ← tsum_mul_right]
    congr 1
    funext l
    simp only [e, Equiv.coe_fn_mk]
    rw [mul_pow, mul_inv, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ hc), one_mul]
  refine ⟨M, hmem, ?_, ?_, ?_⟩
  · simp only [PeriodPair.g₂]
    rw [mul_assoc, hG]
  · simp only [PeriodPair.g₃]
    rw [mul_assoc, hG]
  · intro z
    unfold PeriodPair.weierstrassP
    rw [← e.tsum_eq, ← tsum_mul_right]
    congr 1
    funext l
    simp only [e, Equiv.coe_fn_mk]
    rw [← mul_sub]
    simp only [one_div, mul_pow, mul_inv]
    rw [sub_mul, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hc), one_mul, mul_right_comm,
      inv_mul_cancel₀ (pow_ne_zero 2 hc), one_mul]

end Corollaries
