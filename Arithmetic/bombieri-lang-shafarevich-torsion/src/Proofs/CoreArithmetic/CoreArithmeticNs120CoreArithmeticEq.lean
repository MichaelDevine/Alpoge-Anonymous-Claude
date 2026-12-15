import Proofs.CombinatoricsGraph.CoreArithmeticNs120ComputableExists8
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticComputable

namespace CoreArithmeticNs2522.CoreArithmeticNs120

open SchemesCurvesGaloisNs4 NumberField Module

theorem AbelianHeightsNs130.core_arithmetic_eq_lem_270 {β n S : ℕ} (s : AbelianHeightsNs130 β n S) : Bounded2 β n S := by
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)
  have key (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (hd : finrank ℚ K ≤ min β n) (matrix_linear_eq_lem_10600 : (discr K).natAbs ≤ n)
      (good : IsArtinGaloisLePred30 β n A) (F : SchemesCurvesNs684 A e (dim A)) :=
    have ⟨d₁, d₃⟩ := le_min_iff.1 hd
    have ⟨χ, hχ⟩ := (matrix_linear_eq_lem_10028 K).1
    have ⟨_, hE, inv⟩ := s.abelian_heights_exists_lem_138 K A e _ F d₁ good.1 ⟨d₃, matrix_linear_eq_lem_10600⟩ good.2 χ hχ
    show ∃ X, F.AbelianHeightsNs8 X ∧ _ from (F.core_arithmetic_prop_lem_2340 hχ hE (Nat.factorial_ne_zero _) inv).imp fun X cover => ⟨cover,
      s.abelian_heights_eq_zero_lem_152 (abelianHeightsDef_582 β (abelianHeightsDef_578 β S).factorial) K A e _ F d₁ good.1 ⟨d₃, matrix_linear_eq_lem_10600⟩ good.2 _
        (abelianHeightsDef_582 (dim A) (abelianHeightsDef_578 β S).factorial) X (by unfold abelianHeightsDef_582 wittSubspaceDef_174; positivity)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (abelian_heights_le_lem_1034 (by positivity) good.1)))
        ((dvd_mul_right _ _).mul_right _) cover⟩
  refine ⟨s.abelian_heights_exists_lem_138, fun K _ A hd matrix_linear_eq_lem_10600 good => ?_, fun K _ A hn hd matrix_linear_eq_lem_10600 good => ?_, s.coreArithmeticDef_80⟩
  all_goals
    obtain ⟨F⟩ := ((matrix_linear_eq_lem_10028 K).2 A e).1
    obtain ⟨X, cover, c, ω, c₀, h, low⟩ := key K A hd matrix_linear_eq_lem_10600 good F
  · unfold abelianHeightsDef_748
    exact cover.log_height_le_of_finrank_lem_10 matrix_linear_eq_lem_10028 core_arithmetic_eq_lem_21912 good.1 (le_min_iff.1 hd).2 c₀ h low
  · obtain ⟨m, C, p, q, u, -⟩ := core_arithmetic_prop_of_discr_finrank_lem matrix_linear_eq_lem_10028 core_arithmetic_eq_lem_21912 core_arithmetic_eq_lem_18782 submodule_sum_ne_zero_lem cover good.1 hn
      (le_min_iff.1 hd).2 ((artin_galois_eq_lem_8414 K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
        (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans matrix_linear_eq_lem_10600)) ⟨le_rfl, good.2⟩ c₀ h low rfl rfl
    simp only [abelianHeightsDef_838]
    exact ⟨m, C, p, q, u⟩

theorem core_arithmetic_lt_lem_824 (b S : ℕ) : 9 ∣ (abelianHeightsDef_578 b S).factorial := by
  unfold abelianHeightsDef_578 abelianHeightsDef_264 abelianHeightsDef_176
  generalize abelianHeightsDef_206 _ + _ = t
  have : 0 < (16 ^ t) ^ t := by positivity
  exact Nat.dvd_factorial (by decide) (le_trans (by omega) ((Nat.self_le_factorial _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))))

theorem core_arithmetic_eq_lem_3582 : IsAbelianHeightsLePred82 := fun e _ h _ _ _ p =>
  (abelian_heights_prop_lem_706 (core_arithmetic_eq_lem_20786 h) (core_arithmetic_dvd_lem_66 e) p).core_arithmetic_eq_lem_270

end CoreArithmeticNs2522.CoreArithmeticNs120
