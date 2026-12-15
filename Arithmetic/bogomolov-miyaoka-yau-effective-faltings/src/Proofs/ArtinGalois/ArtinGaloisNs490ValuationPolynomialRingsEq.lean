import Proofs.WittSubspace.ArtinGaloisNs490ArtinGaloisNs20

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace ArtinGaloisValuationNs4

def polynomial_rings_eq_lem_2 (t : ℤ) : ℤ := 6 * t * (t + 1) * (3 * t - 1) * (t - 3)

theorem artin_galois_eq_lem_2092 {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (mvpolyPolyAbsDef t).map f = mvpolyPolyAbsDef (f t) := by
  simp [mvpolyPolyAbsDef, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow]

theorem deg_nat_deg_le_lem_6 {Λ : Type} [CommRing Λ] (t : Λ) : (mvpolyPolyAbsDef t).natDegree ≤ 6 := by
  unfold mvpolyPolyAbsDef
  compute_degree

theorem artin_galois_prop_lem_1062 {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') {R : Λ} {G : Λ[X]}
    (h : WittSubspaceNs516 R G) : WittSubspaceNs516 (f R) (G.map f) := by
  unfold WittSubspaceNs516 at *
  have := Ideal.mem_map_of_mem (Polynomial.mapRingHom f) h
  rw [Ideal.map_span, Set.image_pair] at this
  simpa [Polynomial.derivative_map] using this

theorem artin_galois_prop_lem_606 {Λ : Type} [CommRing Λ] {N : Λ} {G : Λ[X]} {a : ℕ} (h : WittSubspaceNs516 (N ^ a) G)
    (b : ℕ) : WittSubspaceNs516 (N ^ (a + b)) G := by
  unfold WittSubspaceNs516 at *
  rw [pow_add, C_mul]
  exact Ideal.mul_mem_right _ _ h

theorem artin_galois_prop_lem_1622 (rev : SeparableNatDegStruct) (sum_mem_of_ideal_lem_10 : PolynomialRingsDerivativeNs) (h_step_hyp_2038 : DerivStruct8) :
    ∃ e : ℕ, ∀ t : ℤ, WittSubspaceNs516 (polynomial_rings_eq_lem_2 t ^ e) (mvpolyPolyAbsDef t) ∧ WittSubspaceNs516 (polynomial_rings_eq_lem_2 t ^ e) (reflect 6 (mvpolyPolyAbsDef t)) := by
  set N : ℤ[X] := 6 * X * (X + 1) * (3 * X - 1) * (X - 3) with hN
  have h_step_hyp_58940 : ∀ (κ : Type) [Field κ] (ρ : ℤ[X] →+* κ), ρ N ≠ 0 →
      ArtinGaloisNs20 2 ((mvpolyPolyAbsDef (X : ℤ[X])).map ρ) := by
    intro κ _ ρ hρ
    rw [artin_galois_eq_lem_2092]
    have h_le_hyp_12874 : ρ N = 6 * (ρ X * (ρ X + 1) * (3 * ρ X - 1) * (ρ X - 3)) := by
      simp only [hN, map_mul, map_add, map_sub, map_ofNat, map_one]
      ring
    rw [h_le_hyp_12874] at hρ
    exact (h_step_hyp_2038 κ (ρ X) (left_ne_zero_of_mul hρ)).1 (right_ne_zero_of_mul hρ)
  obtain ⟨e₁, h₁⟩ := sum_mem_of_ideal_lem_10 ℤ[X] (mvpolyPolyAbsDef X) N fun κ _ ρ h => (h_step_hyp_58940 κ ρ h).2.1
  obtain ⟨e₂, h₂⟩ := sum_mem_of_ideal_lem_10 ℤ[X] (reflect 6 (mvpolyPolyAbsDef X)) N fun κ _ ρ h => by
    rw [← reflect_map]
    exact (rev κ κ 2 _ (h_step_hyp_58940 κ ρ h)).1
  refine ⟨e₁ + e₂, fun t => ?_⟩
  have hφ : Polynomial.evalRingHom t N = polynomial_rings_eq_lem_2 t := by simp [hN, polynomial_rings_eq_lem_2]
  have hf : (mvpolyPolyAbsDef (X : ℤ[X])).map (Polynomial.evalRingHom t) = mvpolyPolyAbsDef t := by
    rw [artin_galois_eq_lem_2092]; simp
  constructor
  · have := artin_galois_prop_lem_1062 (Polynomial.evalRingHom t) (artin_galois_prop_lem_606 h₁ e₂)
    rwa [map_pow, hφ, hf] at this
  · have := artin_galois_prop_lem_1062 (Polynomial.evalRingHom t) (add_comm e₂ e₁ ▸ artin_galois_prop_lem_606 h₂ e₁)
    rwa [map_pow, hφ, ← reflect_map, hf] at this

section valuation
variable {L : Type} [Field L] (O : ValuationSubring L)

theorem val_le_lem_34 (m : ℤ) : O.valuation (m : L) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (intCast_mem O m)

theorem artin_galois_prop_of_val_lem_26 {D : Derivation ℤ L L} {x y η η' : L} (h : CoreArithmeticNs2582 O D x y η')
    (hle : O.valuation η ≤ O.valuation η') : CoreArithmeticNs2582 O D x y η := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, hu, hle.trans h⟩

theorem artin_galois_prop_lem_1952 {D : Derivation ℤ L L} {x y η c : L} (hc : c ∈ O) (h : CoreArithmeticNs2582 O D x y η) :
    CoreArithmeticNs2582 O D x y (c * η) := by
  refine artin_galois_prop_of_val_lem_26 O h ?_
  rw [map_mul]
  exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hc)

theorem val_le_lem_64 (D : Derivation ℤ L L) {a u : L} (ha : a ∈ O) (hu : u ∈ O) :
    O.valuation (a * D u) ≤ O.valuation (D u / u) := by
  by_cases h0 : u = 0
  · simp [h0]
  · have : a * D u = (a * u) * (D u / u) := by field_simp
    rw [this, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (mul_mem ha hu))

theorem artin_galois_prop_lem_2810 (D : Derivation ℤ L L) {x y η a b u v : L} (ha : a ∈ O) (hb : b ∈ O)
    (hu : u ∈ O) (core_arithmetic_eq_lem_15176 : v ∈ O) (huc : u ∈ Subfield.closure {x, y})
    (hvc : v ∈ Subfield.closure {x, y}) (h : η = a * D u + b * D v) : CoreArithmeticNs2582 O D x y η := by
  rcases le_total (O.valuation (D u / u)) (O.valuation (D v / v)) with h1 | h1
  · refine ⟨v, hvc, ?_⟩
    rw [h]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((val_le_lem_64 O D ha hu).trans h1) (val_le_lem_64 O D hb core_arithmetic_eq_lem_15176))
  · refine ⟨u, huc, ?_⟩
    rw [h]
    exact (Valuation.map_add _ _ _).trans
      (max_le (val_le_lem_64 O D ha hu) ((val_le_lem_64 O D hb core_arithmetic_eq_lem_15176).trans h1))

theorem val_eq_lem_28 (core_arithmetic_eq_lem_23628 : O.valuation (6 : L) < 1) (m : ℤ) {s : L} (hs : O.valuation s = 1) :
    O.valuation (6 * (m : L) + s) = 1 := by
  rw [Valuation.map_add_eq_of_lt_right _ ?_, hs]
  rw [hs, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (val_le_lem_34 O m)) core_arithmetic_eq_lem_23628

theorem val_eq_lem_144 (core_arithmetic_eq_lem_23628 : O.valuation (6 : L) < 1) (t : ℤ) (ht : t % 12 = 1) (e : ℕ) (w : L) :
    O.valuation (((48 ^ e : ℕ) : L) * w) = O.valuation (algebraMap ℤ L (polynomial_rings_eq_lem_2 t ^ e) * w) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 12 * k + 1 := ⟨t / 12, by omega⟩
  have hfac : polynomial_rings_eq_lem_2 (12 * k + 1) =
      48 * ((6 * (2 * k) + 1) * (6 * k + 1) * (6 * (3 * k) + 1) * (6 * k + -1)) := by
    unfold polynomial_rings_eq_lem_2; ring
  have matrix_linear_le_lem_796 : O.valuation (1 : L) = 1 := map_one _
  have h_val_hyp_142 : O.valuation (-1 : L) = 1 := by rw [Valuation.map_neg, map_one]
  rw [algebraMap_int_eq, eq_intCast, hfac]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
    Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow]
  rw [show (6 : L) * (2 * (k : L)) = 6 * ((2 * k : ℤ) : L) by push_cast; ring,
    show (6 : L) * (3 * (k : L)) = 6 * ((3 * k : ℤ) : L) by push_cast; ring,
    val_eq_lem_28 O core_arithmetic_eq_lem_23628 _ matrix_linear_le_lem_796, val_eq_lem_28 O core_arithmetic_eq_lem_23628 _ matrix_linear_le_lem_796, val_eq_lem_28 O core_arithmetic_eq_lem_23628 _ matrix_linear_le_lem_796,
    val_eq_lem_28 O core_arithmetic_eq_lem_23628 _ h_val_hyp_142]
  simp

end valuation

section residue
variable {L : Type} [Field L] (O : ValuationSubring L)

theorem val_iff_lem_448 (w : O) : O.valuation (w : L) = 1 ↔ IsLocalRing.residue O w ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, O.valuation_eq_one_iff]

theorem val_iff_lem_18 (w : O) : O.valuation (w : L) < 1 ↔ IsLocalRing.residue O w = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]

theorem val_iff_lem_134 (m : ℤ) :
    O.valuation (m : L) = 1 ↔ (m : IsLocalRing.ResidueField O) ≠ 0 := by
  have := val_iff_lem_448 O (m : O)
  simpa using this

theorem val_iff_lem_240 (m : ℤ) :
    O.valuation (m : L) < 1 ↔ (m : IsLocalRing.ResidueField O) = 0 := by
  have := val_iff_lem_18 O (m : O)
  simpa using this

theorem val_iff_lem_250 (P : ℤ[X]) (w : O) :
    O.valuation (aeval (w : L) P) = 1 ↔
      (P.map (Int.castRingHom (IsLocalRing.ResidueField O))).eval
        (IsLocalRing.residue O w) ≠ 0 := by
  have h1 : aeval (w : L) P = ((aeval w P : O) : L) := by
    have := Polynomial.aeval_algebraMap_apply L w P
    exact this
  have h2 : IsLocalRing.residue O (aeval w P) =
      (P.map (Int.castRingHom _)).eval (IsLocalRing.residue O w) := by
    rw [aeval_def, Polynomial.hom_eval₂, eval_map]
    congr 1
  rw [h1, val_iff_lem_448, h2]

end residue

theorem artin_galois_prop_of_nat_deg_val_lem (res : NatDegStruct22) {L : Type} [Field L] (D : Derivation ℤ L L)
    (O : ValuationSubring L) (e : ℕ) (t : ℤ) (x y : L) (ht : t % 12 = 1) (hy : y ≠ 0)
    (hxy : y ^ 2 = aeval x (mvpolyPolyAbsDef t))
    (hk : WittSubspaceNs516 (polynomial_rings_eq_lem_2 t ^ e) (mvpolyPolyAbsDef t) ∧ WittSubspaceNs516 (polynomial_rings_eq_lem_2 t ^ e) (reflect 6 (mvpolyPolyAbsDef t)))
    (core_arithmetic_eq_lem_23628 : O.valuation (6 : L) < 1) (p : ℤ[X]) (hp : p.natDegree + 1 ≤ 2) :
    CoreArithmeticNs2582 O D x y (((48 ^ e : ℕ) : L) * (aeval x p / y * D x)) := by
  obtain ⟨a, ha, b, hb, u, hu, v, core_arithmetic_eq_lem_15176, huc, hvc, heq⟩ :=
    res ℤ L L D O 2 (mvpolyPolyAbsDef t) p (polynomial_rings_eq_lem_2 t ^ e) x y (fun c => by simp [intCast_mem])
      (deg_nat_deg_le_lem_6 t) hp hk.1 hk.2 hy hxy
  have diff_on_diff_exists_lem_8 : CoreArithmeticNs2582 O D x y (algebraMap ℤ L (polynomial_rings_eq_lem_2 t ^ e) * (aeval x p / y * D x)) := by
    refine artin_galois_prop_lem_2810 O D ha hb hu core_arithmetic_eq_lem_15176 huc hvc ?_
    rw [← smul_eq_mul a, ← smul_eq_mul b, ← heq, smul_eq_mul]
    ring
  exact artin_galois_prop_of_val_lem_26 O diff_on_diff_exists_lem_8 (val_eq_lem_144 O core_arithmetic_eq_lem_23628 t ht e _).le

theorem val_eq_lem_336 (matrix_linear_eq_lem_7754 : Node2) (h_step_hyp_2038 : DerivStruct8) (core_arithmetic_eq_zero_lem_48 : MatrixLinearNs1498) {L : Type} [Field L]
    (D : Derivation ℤ L L) (O : ValuationSubring L) (t : ℤ) (x y : L) (hy : y ≠ 0)
    (hxy : y ^ 2 = aeval x (mvpolyPolyAbsDef t)) (core_arithmetic_eq_lem_23628 : O.valuation (6 : L) = 1) {c : L} (hc : c ∈ O) :
    CoreArithmeticNs2582 O D x y (c * x / y * D x) ∧
      (O.valuation (t : L) = 1 → CoreArithmeticNs2582 O D x y (c / y * D x)) := by
  have h2 : O.valuation (2 : L) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) ?_
    calc (1 : _) = O.valuation (6 : L) := core_arithmetic_eq_lem_23628.symm
      _ = O.valuation (2 : L) * O.valuation (3 : L) := by rw [← map_mul]; norm_num
      _ ≤ O.valuation (2 : L) :=
        mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (ofNat_mem O 3))
  have h_ne_zero_hyp_708 : (6 : IsLocalRing.ResidueField O) ≠ 0 := by
    have := (val_iff_lem_134 O 6).1 (by exact_mod_cast core_arithmetic_eq_lem_23628)
    exact_mod_cast this
  have sumDef_588 : mvpolyPolyAbsDef (t : IsLocalRing.ResidueField O) =
      (mvpolyPolyAbsDef t).map (Int.castRingHom (IsLocalRing.ResidueField O)) := by
    rw [artin_galois_eq_lem_2092]; simp
  obtain ⟨-, hroots, hinf⟩ := h_step_hyp_2038 _ (t : IsLocalRing.ResidueField O) h_ne_zero_hyp_708
  by_cases hx : x ∈ O
  · by_cases core_arithmetic_eq_lem_7230 : ∀ i ≤ 2, (derivative^[i] (mvpolyPolyAbsDef (t : IsLocalRing.ResidueField O))).eval
        (IsLocalRing.residue O ⟨x, hx⟩) = 0
    · obtain ⟨matrix_linear_exists_lem_1318, hx0⟩ := hroots _ core_arithmetic_eq_lem_7230
      have htv : O.valuation (t : L) < 1 := (val_iff_lem_240 O t).2 matrix_linear_exists_lem_1318
      have hxv : O.valuation x < 1 := (val_iff_lem_18 O ⟨x, hx⟩).2 hx0
      have hcusp := core_arithmetic_eq_zero_lem_48 L D O t x y hy hxy core_arithmetic_eq_lem_23628 htv hxv
      refine ⟨?_, fun h => absurd h htv.ne⟩
      rw [show c * x / y * D x = c * (x / y * D x) by ring]
      exact artin_galois_prop_lem_1952 O hc hcusp
    · push Not at core_arithmetic_eq_lem_7230
      obtain ⟨i, hi, coeff_ne_zero_of_val_lem⟩ := core_arithmetic_eq_lem_7230
      have hunit : O.valuation (aeval x (derivative^[i] (mvpolyPolyAbsDef t))) = 1 := by
        rw [show x = ((⟨x, hx⟩ : O) : L) from rfl, val_iff_lem_250,
          ← iterate_derivative_map, ← sumDef_588]
        exact coeff_ne_zero_of_val_lem
      have coreArithmeticDef_2740 := matrix_linear_eq_lem_7754 L D O (mvpolyPolyAbsDef t) x y hx hy hxy h2 ⟨i, hi, hunit⟩
      refine ⟨?_, fun _ => ?_⟩
      · rw [show c * x / y * D x = (c * x) * (1 / y * D x) by ring]
        exact artin_galois_prop_lem_1952 O (mul_mem hc hx) coreArithmeticDef_2740
      · rw [show c / y * D x = c * (1 / y * D x) by ring]
        exact artin_galois_prop_lem_1952 O hc coreArithmeticDef_2740
  · have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem O)
    have IsConvexMeasureExistsPred82 : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have h_sum_hyp_2 : O.valuation x⁻¹ < 1 := by
      refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 IsConvexMeasureExistsPred82) fun h => hx ?_
      rw [← O.valuation_le_one_iff, ← inv_inv x, map_inv₀, h, inv_one]
    have h_diff_hyp : IsLocalRing.residue O ⟨x⁻¹, IsConvexMeasureExistsPred82⟩ = 0 := (val_iff_lem_18 O ⟨x⁻¹, IsConvexMeasureExistsPred82⟩).1 h_sum_hyp_2
    have hY : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (mvpolyPolyAbsDef t)) := by
      let := invertibleOfNonzero hx0
      have := eval₂_reflect_mul_pow (algebraMap ℤ L) x 6 (mvpolyPolyAbsDef t) (deg_nat_deg_le_lem_6 t)
      rw [invOf_eq_inv, ← aeval_def, ← aeval_def, ← hxy] at this
      rw [div_pow, ← this, ← pow_mul]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ hx0)
    obtain ⟨i, hi, coeff_ne_zero_of_val_lem⟩ := hinf
    have hunit : O.valuation (aeval x⁻¹ (derivative^[i] (reflect 6 (mvpolyPolyAbsDef t)))) = 1 := by
      rw [show x⁻¹ = ((⟨x⁻¹, IsConvexMeasureExistsPred82⟩ : O) : L) from rfl, val_iff_lem_250, h_diff_hyp,
        ← iterate_derivative_map, ← reflect_map, ← sumDef_588]
      exact coeff_ne_zero_of_val_lem
    have h_step_hyp_36436 : y / x ^ 3 ≠ 0 := div_ne_zero hy (pow_ne_zero _ hx0)
    obtain ⟨u, hu, hle⟩ :=
      matrix_linear_eq_lem_7754 L D O (reflect 6 (mvpolyPolyAbsDef t)) x⁻¹ (y / x ^ 3) IsConvexMeasureExistsPred82 h_step_hyp_36436 hY h2 ⟨i, hi, hunit⟩
    have polynomial_rings_eq_lem_148 : Subfield.closure {x⁻¹, y / x ^ 3} ≤ Subfield.closure {x, y} := by
      rw [Subfield.closure_le]
      rintro z (rfl | rfl)
      · exact inv_mem (Subfield.subset_closure (by simp))
      · exact div_mem (Subfield.subset_closure (by simp))
          (pow_mem (Subfield.subset_closure (by simp)) _)
    have sumDef_264 : 1 / (y / x ^ 3) * D x⁻¹ = -(x / y * D x) := by
      rw [Derivation.leibniz_inv, smul_eq_mul]
      field_simp
    have diff_on_diff_exists_lem_8 : CoreArithmeticNs2582 O D x y (x / y * D x) :=
      ⟨u, polynomial_rings_eq_lem_148 hu, by rw [← Valuation.map_neg, ← sumDef_264]; exact hle⟩
    refine ⟨?_, fun _ => ?_⟩
    · rw [show c * x / y * D x = c * (x / y * D x) by ring]
      exact artin_galois_prop_lem_1952 O hc diff_on_diff_exists_lem_8
    · rw [show c / y * D x = (c * x⁻¹) * (x / y * D x) by field_simp]
      exact artin_galois_prop_lem_1952 O (mul_mem hc IsConvexMeasureExistsPred82) diff_on_diff_exists_lem_8

end ArtinGaloisValuationNs4

theorem ArtinGaloisValuationNs4 : IsWittSubspaceEqPred1028 := by
  intro rev sum_mem_of_ideal_lem_10 res matrix_linear_eq_lem_7754 h_step_hyp_2038 core_arithmetic_eq_zero_lem_48
  obtain ⟨e, hk⟩ := ArtinGaloisValuationNs4.artin_galois_prop_lem_1622 rev sum_mem_of_ideal_lem_10 h_step_hyp_2038
  refine ⟨48 ^ e, by positivity, fun t L _ D O x y ht hy hxy => ?_⟩
  have hR : ((48 ^ e : ℕ) : L) ∈ O := natCast_mem O _
  by_cases core_arithmetic_eq_lem_23628 : O.valuation (6 : L) < 1
  · refine ⟨?_, fun _ => ?_⟩
    · have := ArtinGaloisValuationNs4.artin_galois_prop_of_nat_deg_val_lem res D O e t x y ht hy hxy (hk t) core_arithmetic_eq_lem_23628 X (by simp)
      rw [aeval_X] at this
      rw [show ((48 ^ e : ℕ) : L) * x / y * D x = ((48 ^ e : ℕ) : L) * (x / y * D x) by ring]
      exact this
    · have := ArtinGaloisValuationNs4.artin_galois_prop_of_nat_deg_val_lem res D O e t x y ht hy hxy (hk t) core_arithmetic_eq_lem_23628 1 (by simp)
      rw [map_one] at this
      rw [show ((48 ^ e : ℕ) : L) / y * D x = ((48 ^ e : ℕ) : L) * (1 / y * D x) by ring]
      exact this
  · have h_ne_zero_hyp_922 : O.valuation (6 : L) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).2 (ofNat_mem O 6)) (not_lt.1 core_arithmetic_eq_lem_23628)
    exact ArtinGaloisValuationNs4.val_eq_lem_336 matrix_linear_eq_lem_7754 h_step_hyp_2038 core_arithmetic_eq_zero_lem_48 D O t x y hy hxy h_ne_zero_hyp_922 hR

end Arithmetic2.MilnorWood.ArtinGaloisNs490
