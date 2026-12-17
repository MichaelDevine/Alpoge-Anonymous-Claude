import Proofs.Polynomial.PolyLocalRingRingHomMem

namespace aux_sym_5167.AuxNs99.PolyIdealNs4
open aux_sym_6463.V IsLocalRing Polynomial PolyLocalRingNs

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U U' : ValuationSubring L}
  {f φ x : L}

theorem aux_lem_16876 {C F : Type} [CommRing C] [Field F] (ρ : C →+* F) (I : Ideal C) (h : ∀ y ∈ I, ρ y ≠ 1) :
    ∃ O : ValuationSubring F, ∀ y, ρ y ∈ O ∧ (y ∈ I → O.valuation (ρ y) < 1) := by
  obtain ⟨O, h1, h2⟩ := (I.map ρ.rangeRestrict).image_subset_nonunits_valuationSubring fun e => by
    obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective _ ρ.rangeRestrict_surjective).1
      ((Ideal.eq_top_iff_one _).1 e)
    exact h y hy (congrArg Subtype.val e)
  exact ⟨O, fun y => ⟨h1 ⟨y, rfl⟩, fun hy => O.mem_nonunits_iff.1 (h2 ⟨_, Ideal.mem_map_of_mem _ hy, rfl⟩)⟩⟩

theorem aux_iff_lem_1121 {F : Type} [Field F] (O : ValuationSubring F) {y : F} : O.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ O := by
  rw [← O.mem_nonunits_iff, O.mem_nonunits_iff_or]

theorem aux_sym_3768 (hU : AuxNs4698 W U) {a : K} : U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rw [aux_iff_lem_1121, aux_iff_lem_1121, ← map_inv₀, hU, _root_.map_eq_zero]

theorem aux_iff_lem_803 {F : Type} [Field F] (O : ValuationSubring F) {y z : F} (h : z ≠ 0) :
    y / z ∈ O ↔ O.valuation y ≤ O.valuation z := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (by simpa [zero_lt_iff] using h)]

theorem aux_sym_226 {T : Set (AuxNs5 L W)} (hT : T.Finite) (ne : T.Nonempty) (x0 : x ≠ 0)
    (h : ∀ V : AuxNs5 L W, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) : ∃ a : K, a ≠ 0 ∧
      (∃ V ∈ T, V.V.valuation x = V.V.valuation (algebraMap K L a)) ∧ ∀ V ∈ T, x / algebraMap K L a ∈ V.V := by
  choose a ha using h
  obtain ⟨V, hV, aux_sym_4537⟩ := T.exists_max_image (fun V => W.valuation (a V)) hT ne
  have a0 : a V ≠ 0 := fun e => x0 (by simpa [e] using ha V)
  have h_step_17221 : algebraMap K L (a V) ≠ 0 := by simpa using a0
  refine ⟨a V, a0, ⟨V, hV, ha V⟩, fun V' h' => ?_⟩
  rw [aux_iff_lem_803 _ h_step_17221, ha, ← aux_iff_lem_803 _ h_step_17221, ← map_div₀, V'.above, aux_iff_lem_803 _ a0]
  exact aux_sym_4537 V' h'

theorem le_of_subring_lem {R R' : Subring K} (h : R ≤ R') : aux_sym_2147 R φ ≤ aux_sym_2147 R' φ := fun _ hy =>
  iff_of_subring_lem_4.2 (aux_lem_391 (aux_lem_3770 h subset_rfl) (iff_of_subring_lem_4.1 hy))

theorem aux_lem_29426 (hφ : φ ∈ U) (hB : aux_sym_2147 W.toSubring φ ≤ U'.toSubring) (h : ¬ aux_decl_367 W φ U ≤ U'.toSubring) :
    ∃ s ∈ den W U φ, U'.valuation s < 1 := by
  by_contra! c
  refine h fun y hy => (U'.valuation_le_one_iff _).1 ?_
  obtain ⟨s, a, b⟩ := (aux_lem_30767 hφ).1 hy
  refine le_trans ?_ ((U'.valuation_le_one_iff _).2 (hB b))
  rw [map_mul]
  exact le_mul_of_one_le_left' (c s a)

theorem clear [IsAlgClosed K] [aux_sym_6047 K L] (hφ : φ ∈ U)
    (top : ∀ x, x ∈ aux_sym_2147 (⊤ : Subring K) φ ↔ ∀ Q : aux_sym_360 K L, Q.1 φ ≤ 1 → Q.1 x ≤ 1)
    (h : ∀ Q : aux_sym_360 K L, (∀ y ∈ aux_decl_367 W φ U, Q.1 y ≤ 1) → Q.1 x ≤ 1) :
    ∃ s ∈ den W U φ, s * x ∈ aux_sym_2147 (⊤ : Subring K) φ := by
  classical
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨1, one_mem _, by simp⟩
  have hB : ∀ Q : aux_sym_360 K L, Q.1 φ ≤ 1 → aux_sym_2147 W.toSubring φ ≤ Q.1.valuationSubring.toSubring := fun Q hQ y hy =>
    (top y).1 (le_of_subring_lem le_top hy) Q hQ
  obtain ⟨s, a, b⟩ := aux_decl_428 (den W U φ) ((aux_lem_573 (k := K) x0).toFinset.filter fun Q => Q.1 φ ≤ 1)
    (fun Q => Q.1.valuationSubring.toSubring) (fun _ => x) (fun Q hQ s hs => hB Q (Finset.mem_filter.1 hQ).2 hs.1)
    fun Q hQ => by
      by_cases c : aux_decl_367 W φ U ≤ Q.1.valuationSubring.toSubring
      · exact ⟨1, one_mem _, by rw [one_mul]; exact h Q c⟩
      obtain ⟨s, a, b⟩ := aux_lem_29426 hφ (hB Q (Finset.mem_filter.1 hQ).2) c
      obtain ⟨N, hN⟩ := (eventually_filter_lt_lem_7 Q (Q.1.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2 b) x 0).exists
      exact ⟨s ^ N, pow_mem a N, by rw [mul_comm]; exact hN.le⟩
  refine ⟨s, a, (top _).2 fun Q hQ => ?_⟩
  by_cases c : Q.1 x = 1
  · rw [map_mul, c, mul_one]; exact hB Q hQ a.1
  · exact b Q (by simp [hQ, c])

theorem aux_lem_25660 (hU : AuxNs4698 W U) (ci : aux_decl_481 W f⁻¹ = aux_decl_481 W f) (hf : Transcendental K f) (m : ¬ AuxNs3684 K U f) :
    ∃ φ ∈ U, Transcendental K φ ∧ ¬ AuxNs3684 K U φ ∧ aux_decl_481 W f = aux_decl_481 W φ ∧ ∀ T, aux_decl_367 W f T = aux_decl_367 W φ T := by
  obtain ⟨φ, hφ, rfl | rfl, e⟩ := aux_sym_357 W U f
  · exact ⟨_, hφ, hf, m, rfl, e⟩
  · exact ⟨_, hφ, fun c => hf (by simpa using c.inv), fun c => m ((Set.ext_iff.1 ci ⟨U, hU, _, c⟩).1 c),
      ci.symm, e⟩

theorem aux_ne_zero_lem_1140 (hx : x ∈ aux_decl_367 W f U) (h : U.valuation x < 1) : 1 - x ≠ 0 ∧ (1 - x)⁻¹ ∈ aux_decl_367 W f U := by
  have := U.valuation.map_one_sub_of_lt h
  exact ⟨fun e => by simp [e] at this, aux_mem_lem_2436 (sub_mem (one_mem _) hx) this⟩

end aux_sym_5167.AuxNs99.PolyIdealNs4
