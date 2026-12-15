import Proofs.CoreArithmetic.CoreArithmeticNs806MvpolyPolyStruct6

namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs3354
open ArtinGaloisNs1868.V IsLocalRing Polynomial CoreArithmeticNs806

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U U' : ValuationSubring L}
  {f φ x : L}

theorem core_arithmetic_exists_lem_704 {C F : Type} [CommRing C] [Field F] (ρ : C →+* F) (I : Ideal C) (h : ∀ y ∈ I, ρ y ≠ 1) :
    ∃ O : ValuationSubring F, ∀ y, ρ y ∈ O ∧ (y ∈ I → O.valuation (ρ y) < 1) := by
  obtain ⟨O, h1, h2⟩ := (I.map ρ.rangeRestrict).image_subset_nonunits_valuationSubring fun e => by
    obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective _ ρ.rangeRestrict_surjective).1
      ((Ideal.eq_top_iff_one _).1 e)
    exact h y hy (congrArg Subtype.val e)
  exact ⟨O, fun y => ⟨h1 ⟨y, rfl⟩, fun hy => O.mem_nonunits_iff.1 (h2 ⟨_, Ideal.mem_map_of_mem _ hy, rfl⟩)⟩⟩

theorem val_iff_lem_274 {F : Type} [Field F] (O : ValuationSubring F) {y : F} : O.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ O := by
  rw [← O.mem_nonunits_iff, O.mem_nonunits_iff_or]

theorem coeff_val_iff_lem (hU : WittSubspaceWeightNs2 W U) {a : K} : U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rw [val_iff_lem_274, val_iff_lem_274, ← map_inv₀, hU, _root_.map_eq_zero]

theorem val_iff_lem_202 {F : Type} [Field F] (O : ValuationSubring F) {y z : F} (h : z ≠ 0) :
    y / z ∈ O ↔ O.valuation y ≤ O.valuation z := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (by simpa [zero_lt_iff] using h)]

theorem tensorLiouvilleDef_6 {T : Set (Comp2 L W)} (hT : T.Finite) (ne : T.Nonempty) (x0 : x ≠ 0)
    (h : ∀ V : Comp2 L W, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) : ∃ a : K, a ≠ 0 ∧
      (∃ V ∈ T, V.V.valuation x = V.V.valuation (algebraMap K L a)) ∧ ∀ V ∈ T, x / algebraMap K L a ∈ V.V := by
  choose a ha using h
  obtain ⟨V, hV, IsMatrixLinearLePred76⟩ := T.exists_max_image (fun V => W.valuation (a V)) hT ne
  have a0 : a V ≠ 0 := fun e => x0 (by simpa [e] using ha V)
  have h_ne_zero_hyp_606 : algebraMap K L (a V) ≠ 0 := by simpa using a0
  refine ⟨a V, a0, ⟨V, hV, ha V⟩, fun V' h' => ?_⟩
  rw [val_iff_lem_202 _ h_ne_zero_hyp_606, ha, ← val_iff_lem_202 _ h_ne_zero_hyp_606, ← map_div₀, V'.above, val_iff_lem_202 _ a0]
  exact IsMatrixLinearLePred76 V' h'

theorem val_exists_lem_14 {R R' : Subring K} (h : R ≤ R') : tendsto_eq_lem_112 R φ ≤ tendsto_eq_lem_112 R' φ := fun _ hy =>
  core_arithmetic_iff_lem_894.2 (artin_galois_prop_lem_24 (matrix_linear_eq_lem_1564 h subset_rfl) (core_arithmetic_iff_lem_894.1 hy))

theorem core_arithmetic_ne_zero_lem_692 (hφ : φ ∈ U) (hB : tendsto_eq_lem_112 W.toSubring φ ≤ U'.toSubring) (h : ¬ core_arithmetic_eq_lem_236 W φ U ≤ U'.toSubring) :
    ∃ s ∈ den W U φ, U'.valuation s < 1 := by
  by_contra! c
  refine h fun y hy => (U'.valuation_le_one_iff _).1 ?_
  obtain ⟨s, a, b⟩ := (val_iff_lem_444 hφ).1 hy
  refine le_trans ?_ ((U'.valuation_le_one_iff _).2 (hB b))
  rw [map_mul]
  exact le_mul_of_one_le_left' (c s a)

theorem clear [IsAlgClosed K] [CoreArithmeticNs2252 K L] (hφ : φ ∈ U)
    (top : ∀ x, x ∈ tendsto_eq_lem_112 (⊤ : Subring K) φ ↔ ∀ Q : CoreArithmeticNs226 K L, Q.1 φ ≤ 1 → Q.1 x ≤ 1)
    (h : ∀ Q : CoreArithmeticNs226 K L, (∀ y ∈ core_arithmetic_eq_lem_236 W φ U, Q.1 y ≤ 1) → Q.1 x ≤ 1) :
    ∃ s ∈ den W U φ, s * x ∈ tendsto_eq_lem_112 (⊤ : Subring K) φ := by
  classical
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨1, one_mem _, by simp⟩
  have hB : ∀ Q : CoreArithmeticNs226 K L, Q.1 φ ≤ 1 → tendsto_eq_lem_112 W.toSubring φ ≤ Q.1.valuationSubring.toSubring := fun Q hQ y hy =>
    (top y).1 (val_exists_lem_14 le_top hy) Q hQ
  obtain ⟨s, a, b⟩ := MvpolyPolyStruct6 (den W U φ) ((convex_measure_lt_lem_4 (k := K) x0).toFinset.filter fun Q => Q.1 φ ≤ 1)
    (fun Q => Q.1.valuationSubring.toSubring) (fun _ => x) (fun Q hQ s hs => hB Q (Finset.mem_filter.1 hQ).2 hs.1)
    fun Q hQ => by
      by_cases c : core_arithmetic_eq_lem_236 W φ U ≤ Q.1.valuationSubring.toSubring
      · exact ⟨1, one_mem _, by rw [one_mul]; exact h Q c⟩
      obtain ⟨s, a, b⟩ := core_arithmetic_ne_zero_lem_692 hφ (hB Q (Finset.mem_filter.1 hQ).2) c
      obtain ⟨N, hN⟩ := (artin_galois_lt_lem_642 Q (Q.1.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2 b) x 0).exists
      exact ⟨s ^ N, pow_mem a N, by rw [mul_comm]; exact hN.le⟩
  refine ⟨s, a, (top _).2 fun Q hQ => ?_⟩
  by_cases c : Q.1 x = 1
  · rw [map_mul, c, mul_one]; exact hB Q hQ a.1
  · exact b Q (by simp [hQ, c])

theorem artin_galois_mem_of_finrank_lem_2 (hU : WittSubspaceWeightNs2 W U) (ci : tot_deg_sum_prod_exists_lem W f⁻¹ = tot_deg_sum_prod_exists_lem W f) (hf : Transcendental K f) (m : ¬ ConvexMeasureNs1152 K U f) :
    ∃ φ ∈ U, Transcendental K φ ∧ ¬ ConvexMeasureNs1152 K U φ ∧ tot_deg_sum_prod_exists_lem W f = tot_deg_sum_prod_exists_lem W φ ∧ ∀ T, core_arithmetic_eq_lem_236 W f T = core_arithmetic_eq_lem_236 W φ T := by
  obtain ⟨φ, hφ, rfl | rfl, e⟩ := IsCoreArithmeticExistsPred22 W U f
  · exact ⟨_, hφ, hf, m, rfl, e⟩
  · exact ⟨_, hφ, fun c => hf (by simpa using c.inv), fun c => m ((Set.ext_iff.1 ci ⟨U, hU, _, c⟩).1 c),
      ci.symm, e⟩

theorem core_arithmetic_ne_zero_of_val_lem_2 (hx : x ∈ core_arithmetic_eq_lem_236 W f U) (h : U.valuation x < 1) : 1 - x ≠ 0 ∧ (1 - x)⁻¹ ∈ core_arithmetic_eq_lem_236 W f U := by
  have := U.valuation.map_one_sub_of_lt h
  exact ⟨fun e => by simp [e] at this, core_arithmetic_mem_of_val_lem_8 (sub_mem (one_mem _) hx) this⟩

end Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs3354
