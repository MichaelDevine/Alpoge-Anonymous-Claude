import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearFinrankPart2
import Proofs.AbelianHeights.CoreArithmeticNs120LogHeightFinrankPart2

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open NumberField CoreArithmeticNs120

theorem core_arithmetic_eq_lem_24492 {β S : ℕ → ℕ} (s : ∀ n, AbelianHeightsNs130 (β n) n (S n)) :
    IsDiscrFinrankExistsPred4 β (fun n => (abelianHeightsDef_578 (β n) (S n)).factorial) fun n k =>
      coreArithmeticDef_2888 (β n) n (S n) k := by
  intro K _ n A k R ζ hn hd matrix_linear_eq_lem_10600 ⟨d₂, good⟩ k₀ dvd root
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) matrix_linear_eq_lem_10600
  have : NeZero (artinGaloisDef_112 (schemesCurvesDef_674 A) k) :=
    ⟨by unfold artinGaloisDef_112 wittSubspaceDef_174; positivity⟩
  obtain ⟨e, he⟩ := core_arithmetic_eq_lem_68.1 root
  obtain ⟨F⟩ := ((matrix_linear_eq_lem_10028 K).2 A e).1
  obtain ⟨χ, hχ⟩ := (matrix_linear_eq_lem_10028 K).1
  obtain ⟨_, hE, inv⟩ := (s n).abelian_heights_exists_lem_138 K A e _ F d₁ d₂ hK good χ hχ
  obtain ⟨Y, cover⟩ := F.core_arithmetic_prop_lem_2340 hχ hE (Nat.factorial_ne_zero _) inv
  beta_reduce at dvd ⊢
  generalize (abelianHeightsDef_578 (β n) (S n)).factorial = q at *
  obtain ⟨j, hj⟩ : q ∣ k := ((dvd_mul_right _ _).mul_right _).trans dvd
  let X : CombinatoricsGraphNs30 (schemesCurvesDef_674 A) k (SchemesCurvesGaloisNs2 A (e.comp (algebraMap K ArtinGaloisStruct462)))
    (schemesCurvesDef_498 (e '' K)) :=
    { Y with
      ne_zero := k₀
      exponent := fun l => by rw [hj, mul_nsmul, map_nsmul, Y.exponent, nsmul_zero] }
  obtain ⟨c, ω, c₀, h, low⟩ := (s n).abelian_heights_eq_zero_lem_152 (abelianHeightsDef_582 (β n) k) K A e _ F d₁ d₂ hK good _
    (abelianHeightsDef_582 (schemesCurvesDef_674 A) k) X (by unfold abelianHeightsDef_582 wittSubspaceDef_174; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (abelian_heights_le_lem_1034 (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, valid, small, h_step_hyp_35862, classes, table⟩ :=
    matrix_linear_prop_of_finrank_lem_10 (X := X) matrix_linear_eq_lem_10028 core_arithmetic_eq_lem_21912
    core_arithmetic_eq_lem_18782 submodule_sum_ne_zero_lem cover d₂ hn hK.1 ((artin_galois_eq_lem_8414 K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans matrix_linear_eq_lem_10600))
    ⟨le_rfl, good⟩ c₀ h low rfl rfl
  simp only [coreArithmeticDef_2888]
  refine ⟨m, C, valid, small, h_step_hyp_35862, dvd, fun a ⟨t, ht⟩ => classes a ?_, e, X.Ω, c⁻¹, he,
    X.absDef_314,
    inv_ne_zero c₀, table⟩
  rw [ht, ← natCast_zsmul, core_arithmetic_eq_zero_lem_986, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  exact Y.exponent t

end CoreArithmeticNs2522.CoreArithmeticNs1526
