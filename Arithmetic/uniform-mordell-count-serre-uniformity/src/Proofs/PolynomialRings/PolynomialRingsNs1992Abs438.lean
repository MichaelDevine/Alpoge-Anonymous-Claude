import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart2

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private def absDef_438 (r m : ℕ) :
    ({v : ConvexMeasureNs106 (primeDef_54 r (m + 1)) | v.1.2 = 0}ᶜ : Set (ConvexMeasureNs106 (primeDef_54 r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [primeDef_54] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [primeDef_54]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, core_arithmetic_eq_lem_15176⟩ := v
    have h₂ : j ≠ 0 := core_arithmetic_eq_lem_15176
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

private theorem ncard_abs_eq_zero_lem_4 (r m : ℕ) :
    ({v : ConvexMeasureNs106 (primeDef_54 r (m + 1)) | v.1.2 = 0}ᶜ : Set (ConvexMeasureNs106 (primeDef_54 r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (absDef_438 r m), Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem abs_ne_zero_lem_152 (r m : ℕ) : CoreArithmeticValuesNs {v : ConvexMeasureNs106 (primeDef_54 r (m + 1)) | v.1.2 = 0} := by
  intro v core_arithmetic_eq_lem_15176 u _ hu
  simp only [Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176 ⊢
  omega

private theorem polynomial_rings_prop_of_abs_lem_48 {r m : ℕ} {S : Set (ConvexMeasureNs106 (primeDef_54 r (m + 1)))} (hS : CoreArithmeticValuesNs S) {y : ConvexMeasureNs106 (primeDef_54 r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : ConvexMeasureNs106 (primeDef_54 r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) : CoreArithmeticValuesNs (S \ {y}) := by
  intro v core_arithmetic_eq_lem_15176 u hu₁ hu₂
  refine ⟨hS v core_arithmetic_eq_lem_15176.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨core_arithmetic_eq_lem_15176.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact core_arithmetic_eq_lem_15176.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

private theorem ncard_abs_eq_zero_of_prime_lem (h_step_hyp_35236 : IsPrimeNcardNeZeroPred) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : CoreArithmeticNs16 K (primeDef_54 r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ IsSubmoduleAbsLePred p _ K 1 γ) (hδ : 0 < δ)
    (h_le_hyp_10204 : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (ConvexMeasureNs106 (primeDef_54 r (m + 1)))) (c : ℝ), CoreArithmeticValuesNs S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → SchemesCurvesNs516 (IsIdealSuppAbsExistsPred p c Q) S →
      SchemesCurvesNs516 (IsIdealSuppAbsExistsPred p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ h_eq_hyp_9666
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using h_eq_hyp_9666
  | succ n ih =>
    intro S c hS hsub hn hc h_eq_hyp_9666
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have coeff_ne_zero_of_val_lem : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2) (hfin.toFinset_nonempty.mpr coeff_ne_zero_of_val_lem)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have h_log_hyp_54 : ∀ v ∈ S \ {v : ConvexMeasureNs106 (primeDef_54 r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v core_arithmetic_eq_lem_15176 =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr core_arithmetic_eq_lem_15176)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right he0 (by omega))) hp
    have core_arithmetic_exists_lem_630 := h_step_hyp_35236 p K r m S y Q c γ δ e hS hy0 hγ hδ h_le_hyp_10204 he hpk h_eq_hyp_9666
    have h_step_hyp_35856 := Set.ncard_add_ncard_compl S
    have h_card_hyp_80 := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have h_lt_hyp_2038 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (polynomial_rings_prop_of_abs_lem_48 hS hy0 h_log_hyp_54)
      (fun v core_arithmetic_eq_lem_15176 => ⟨hsub core_arithmetic_eq_lem_15176, by rintro rfl; exact hy0 core_arithmetic_eq_lem_15176⟩) hn' (by omega) core_arithmetic_exists_lem_630
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

theorem polynomial_rings_eq_lem_6176 : IsPolynomialRingsEqPred214 := by
  intro deriv_coeff_nat_deg_le_lem_6 h_step_hyp_35236 p _ K _ _ _ r m Q γ δ e hQ hγ hδ h_le_hyp_10204 he hp
  have hstart : SchemesCurvesNs516 (IsIdealSuppAbsExistsPred p 0 Q) (Set.univ : Set (ConvexMeasureNs106 (primeDef_54 r (m + 1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [deg_ne_lem], by rw [witt_subspace_eq_lem_1384]; rfl⟩, hQ, by simp [MvPolynomial.supported_univ]⟩
  have h_eq_hyp_9666 := ncard_abs_eq_zero_of_prime_lem h_step_hyp_35236 p K r m Q γ δ e hγ hδ h_le_hyp_10204 he hp (r * m) Set.univ 0 (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, ncard_abs_eq_zero_lem_4]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, IsPolyCoeffNatDegLePred6⟩ :=
    deriv_coeff_nat_deg_le_lem_6 p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e (abs_ne_zero_lem_152 r m) hγ hδ h_le_hyp_10204 he h_eq_hyp_9666
  rw [ncard_abs_eq_zero_lem_4] at IsPolyCoeffNatDegLePred6
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, IsPolyCoeffNatDegLePred6⟩

end Arithmetic2.PolynomialRingsNs1992
