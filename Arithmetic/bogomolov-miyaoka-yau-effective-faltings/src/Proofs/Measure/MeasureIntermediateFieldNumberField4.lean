import Proofs.Measure.MeasurableMeasureIntegral49

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs3539

def aux_sym_6 (t : ℤ) : ℤ := 6 * t * (t + 1) * (3 * t - 1) * (t - 3)

theorem aux_eq_lem_3452 {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (aux_sym_104 t).map f = aux_sym_104 (f t) := by
  simp [aux_sym_104, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow]

theorem poly_le_lem_126 {Λ : Type} [CommRing Λ] (t : Λ) : (aux_sym_104 t).natDegree ≤ 6 := by
  unfold aux_sym_104
  compute_degree

theorem aux_lem_10770 {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') {R : Λ} {G : Λ[X]}
    (h : AuxNs3129 R G) : AuxNs3129 (f R) (G.map f) := by
  unfold AuxNs3129 at *
  have := Ideal.mem_map_of_mem (Polynomial.mapRingHom f) h
  rw [Ideal.map_span, Set.image_pair] at this
  simpa [Polynomial.derivative_map] using this

theorem aux_lem_6246 {Λ : Type} [CommRing Λ] {N : Λ} {G : Λ[X]} {a : ℕ} (h : AuxNs3129 (N ^ a) G)
    (b : ℕ) : AuxNs3129 (N ^ (a + b)) G := by
  unfold AuxNs3129 at *
  rw [pow_add, C_mul]
  exact Ideal.mul_mem_right _ _ h

theorem aux_exists_lem_280 (rev : polyDef) (aux_sym_6549 : AuxNs320) (h_step_1761 : evalDef_10) :
    ∃ e : ℕ, ∀ t : ℤ, AuxNs3129 (aux_sym_6 t ^ e) (aux_sym_104 t) ∧ AuxNs3129 (aux_sym_6 t ^ e) (reflect 6 (aux_sym_104 t)) := by
  set N : ℤ[X] := 6 * X * (X + 1) * (3 * X - 1) * (X - 3) with hN
  have h_step_52168 : ∀ (κ : Type) [Field κ] (ρ : ℤ[X] →+* κ), ρ N ≠ 0 →
      AuxNs168 2 ((aux_sym_104 (X : ℤ[X])).map ρ) := by
    intro κ _ ρ hρ
    rw [aux_eq_lem_3452]
    have h_step_46271 : ρ N = 6 * (ρ X * (ρ X + 1) * (3 * ρ X - 1) * (ρ X - 3)) := by
      simp only [hN, map_mul, map_add, map_sub, map_ofNat, map_one]
      ring
    rw [h_step_46271] at hρ
    exact (h_step_1761 κ (ρ X) (left_ne_zero_of_mul hρ)).1 (right_ne_zero_of_mul hρ)
  obtain ⟨e₁, h₁⟩ := aux_sym_6549 ℤ[X] (aux_sym_104 X) N fun κ _ ρ h => (h_step_52168 κ ρ h).2.1
  obtain ⟨e₂, h₂⟩ := aux_sym_6549 ℤ[X] (reflect 6 (aux_sym_104 X)) N fun κ _ ρ h => by
    rw [← reflect_map]
    exact (rev κ κ 2 _ (h_step_52168 κ ρ h)).1
  refine ⟨e₁ + e₂, fun t => ?_⟩
  have hφ : Polynomial.evalRingHom t N = aux_sym_6 t := by simp [hN, aux_sym_6]
  have hf : (aux_sym_104 (X : ℤ[X])).map (Polynomial.evalRingHom t) = aux_sym_104 t := by
    rw [aux_eq_lem_3452]; simp
  constructor
  · have := aux_lem_10770 (Polynomial.evalRingHom t) (aux_lem_6246 h₁ e₂)
    rwa [map_pow, hφ, hf] at this
  · have := aux_lem_10770 (Polynomial.evalRingHom t) (add_comm e₂ e₁ ▸ aux_lem_6246 h₂ e₁)
    rwa [map_pow, hφ, ← reflect_map, hf] at this

section valuation
variable {L : Type} [Field L] (O : ValuationSubring L)

theorem aux_le_lem_1626 (m : ℤ) : O.valuation (m : L) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (intCast_mem O m)

theorem of_derivation_lem_144 {D : Derivation ℤ L L} {x y η η' : L} (h : AuxNs4408 O D x y η')
    (hle : O.valuation η ≤ O.valuation η') : AuxNs4408 O D x y η := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, hu, hle.trans h⟩

theorem of_derivation_lem_193 {D : Derivation ℤ L L} {x y η c : L} (hc : c ∈ O) (h : AuxNs4408 O D x y η) :
    AuxNs4408 O D x y (c * η) := by
  refine of_derivation_lem_144 O h ?_
  rw [map_mul]
  exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hc)

theorem le_of_derivation_lem_30 (D : Derivation ℤ L L) {a u : L} (ha : a ∈ O) (hu : u ∈ O) :
    O.valuation (a * D u) ≤ O.valuation (D u / u) := by
  by_cases h0 : u = 0
  · simp [h0]
  · have : a * D u = (a * u) * (D u / u) := by field_simp
    rw [this, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (mul_mem ha hu))

theorem of_derivation_subfield_lem_3 (D : Derivation ℤ L L) {x y η a b u v : L} (ha : a ∈ O) (hb : b ∈ O)
    (hu : u ∈ O) (aux_sym_6589 : v ∈ O) (huc : u ∈ Subfield.closure {x, y})
    (hvc : v ∈ Subfield.closure {x, y}) (h : η = a * D u + b * D v) : AuxNs4408 O D x y η := by
  rcases le_total (O.valuation (D u / u)) (O.valuation (D v / v)) with h1 | h1
  · refine ⟨v, hvc, ?_⟩
    rw [h]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((le_of_derivation_lem_30 O D ha hu).trans h1) (le_of_derivation_lem_30 O D hb aux_sym_6589))
  · refine ⟨u, huc, ?_⟩
    rw [h]
    exact (Valuation.map_add _ _ _).trans
      (max_le (le_of_derivation_lem_30 O D ha hu) ((le_of_derivation_lem_30 O D hb aux_sym_6589).trans h1))

theorem aux_eq_lem_1270 (aux_sym_10106 : O.valuation (6 : L) < 1) (m : ℤ) {s : L} (hs : O.valuation s = 1) :
    O.valuation (6 * (m : L) + s) = 1 := by
  rw [Valuation.map_add_eq_of_lt_right _ ?_, hs]
  rw [hs, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (aux_le_lem_1626 O m)) aux_sym_10106

theorem alg_hom_eq_lem_100 (aux_sym_10106 : O.valuation (6 : L) < 1) (t : ℤ) (ht : t % 12 = 1) (e : ℕ) (w : L) :
    O.valuation (((48 ^ e : ℕ) : L) * w) = O.valuation (algebraMap ℤ L (aux_sym_6 t ^ e) * w) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 12 * k + 1 := ⟨t / 12, by omega⟩
  have hfac : aux_sym_6 (12 * k + 1) =
      48 * ((6 * (2 * k) + 1) * (6 * k + 1) * (6 * (3 * k) + 1) * (6 * k + -1)) := by
    unfold aux_sym_6; ring
  have aux_sym_3753 : O.valuation (1 : L) = 1 := map_one _
  have h_step_23008 : O.valuation (-1 : L) = 1 := by rw [Valuation.map_neg, map_one]
  rw [algebraMap_int_eq, eq_intCast, hfac]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
    Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow]
  rw [show (6 : L) * (2 * (k : L)) = 6 * ((2 * k : ℤ) : L) by push_cast; ring,
    show (6 : L) * (3 * (k : L)) = 6 * ((3 * k : ℤ) : L) by push_cast; ring,
    aux_eq_lem_1270 O aux_sym_10106 _ aux_sym_3753, aux_eq_lem_1270 O aux_sym_10106 _ aux_sym_3753, aux_eq_lem_1270 O aux_sym_10106 _ aux_sym_3753,
    aux_eq_lem_1270 O aux_sym_10106 _ h_step_23008]
  simp

end valuation

section residue
variable {L : Type} [Field L] (O : ValuationSubring L)

theorem aux_iff_lem_1960 (w : O) : O.valuation (w : L) = 1 ↔ IsLocalRing.residue O w ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, O.valuation_eq_one_iff]

theorem aux_iff_lem_60 (w : O) : O.valuation (w : L) < 1 ↔ IsLocalRing.residue O w = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]

theorem local_ring_iff_lem_4 (m : ℤ) :
    O.valuation (m : L) = 1 ↔ (m : IsLocalRing.ResidueField O) ≠ 0 := by
  have := aux_iff_lem_1960 O (m : O)
  simpa using this

theorem local_ring_iff_lem_7 (m : ℤ) :
    O.valuation (m : L) < 1 ↔ (m : IsLocalRing.ResidueField O) = 0 := by
  have := aux_iff_lem_60 O (m : O)
  simpa using this

theorem local_ring_aeval_iff_of_poly_lem (P : ℤ[X]) (w : O) :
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
  rw [h1, aux_iff_lem_1960, h2]

end residue

theorem aeval_of_derivation_poly_lem (res : derivationPolyAlgHomDef_3) {L : Type} [Field L] (D : Derivation ℤ L L)
    (O : ValuationSubring L) (e : ℕ) (t : ℤ) (x y : L) (ht : t % 12 = 1) (hy : y ≠ 0)
    (hxy : y ^ 2 = aeval x (aux_sym_104 t))
    (hk : AuxNs3129 (aux_sym_6 t ^ e) (aux_sym_104 t) ∧ AuxNs3129 (aux_sym_6 t ^ e) (reflect 6 (aux_sym_104 t)))
    (aux_sym_10106 : O.valuation (6 : L) < 1) (p : ℤ[X]) (hp : p.natDegree + 1 ≤ 2) :
    AuxNs4408 O D x y (((48 ^ e : ℕ) : L) * (aeval x p / y * D x)) := by
  obtain ⟨a, ha, b, hb, u, hu, v, aux_sym_6589, huc, hvc, heq⟩ :=
    res ℤ L L D O 2 (aux_sym_104 t) p (aux_sym_6 t ^ e) x y (fun c => by simp [intCast_mem])
      (poly_le_lem_126 t) hp hk.1 hk.2 hy hxy
  have aux_sym_5417 : AuxNs4408 O D x y (algebraMap ℤ L (aux_sym_6 t ^ e) * (aeval x p / y * D x)) := by
    refine of_derivation_subfield_lem_3 O D ha hb hu aux_sym_6589 huc hvc ?_
    rw [← smul_eq_mul a, ← smul_eq_mul b, ← heq, smul_eq_mul]
    ring
  exact of_derivation_lem_144 O aux_sym_5417 (alg_hom_eq_lem_100 O aux_sym_10106 t ht e _).le

theorem eq_of_derivation_aeval_lem_3 (aux_sym_6153 : AuxNs269) (h_step_1761 : evalDef_10) (aux_sym_722 : AuxNs3719) {L : Type} [Field L]
    (D : Derivation ℤ L L) (O : ValuationSubring L) (t : ℤ) (x y : L) (hy : y ≠ 0)
    (hxy : y ^ 2 = aeval x (aux_sym_104 t)) (aux_sym_10106 : O.valuation (6 : L) = 1) {c : L} (hc : c ∈ O) :
    AuxNs4408 O D x y (c * x / y * D x) ∧
      (O.valuation (t : L) = 1 → AuxNs4408 O D x y (c / y * D x)) := by
  have h2 : O.valuation (2 : L) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) ?_
    calc (1 : _) = O.valuation (6 : L) := aux_sym_10106.symm
      _ = O.valuation (2 : L) * O.valuation (3 : L) := by rw [← map_mul]; norm_num
      _ ≤ O.valuation (2 : L) :=
        mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (ofNat_mem O 3))
  have h_step_20704 : (6 : IsLocalRing.ResidueField O) ≠ 0 := by
    have := (local_ring_iff_lem_4 O 6).1 (by exact_mod_cast aux_sym_10106)
    exact_mod_cast this
  have aux_sym_9871 : aux_sym_104 (t : IsLocalRing.ResidueField O) =
      (aux_sym_104 t).map (Int.castRingHom (IsLocalRing.ResidueField O)) := by
    rw [aux_eq_lem_3452]; simp
  obtain ⟨-, hroots, hinf⟩ := h_step_1761 _ (t : IsLocalRing.ResidueField O) h_step_20704
  by_cases hx : x ∈ O
  · by_cases aux_sym_3246 : ∀ i ≤ 2, (derivative^[i] (aux_sym_104 (t : IsLocalRing.ResidueField O))).eval
        (IsLocalRing.residue O ⟨x, hx⟩) = 0
    · obtain ⟨aux_sym_9449, hx0⟩ := hroots _ aux_sym_3246
      have htv : O.valuation (t : L) < 1 := (local_ring_iff_lem_7 O t).2 aux_sym_9449
      have hxv : O.valuation x < 1 := (aux_iff_lem_60 O ⟨x, hx⟩).2 hx0
      have hcusp := aux_sym_722 L D O t x y hy hxy aux_sym_10106 htv hxv
      refine ⟨?_, fun h => absurd h htv.ne⟩
      rw [show c * x / y * D x = c * (x / y * D x) by ring]
      exact of_derivation_lem_193 O hc hcusp
    · push Not at aux_sym_3246
      obtain ⟨i, hi, aux_sym_8036⟩ := aux_sym_3246
      have hunit : O.valuation (aeval x (derivative^[i] (aux_sym_104 t))) = 1 := by
        rw [show x = ((⟨x, hx⟩ : O) : L) from rfl, local_ring_aeval_iff_of_poly_lem,
          ← iterate_derivative_map, ← aux_sym_9871]
        exact aux_sym_8036
      have aux_sym_10268 := aux_sym_6153 L D O (aux_sym_104 t) x y hx hy hxy h2 ⟨i, hi, hunit⟩
      refine ⟨?_, fun _ => ?_⟩
      · rw [show c * x / y * D x = (c * x) * (1 / y * D x) by ring]
        exact of_derivation_lem_193 O (mul_mem hc hx) aux_sym_10268
      · rw [show c / y * D x = c * (1 / y * D x) by ring]
        exact of_derivation_lem_193 O hc aux_sym_10268
  · have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem O)
    have aux_sym_5944 : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have h_step_775 : O.valuation x⁻¹ < 1 := by
      refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 aux_sym_5944) fun h => hx ?_
      rw [← O.valuation_le_one_iff, ← inv_inv x, map_inv₀, h, inv_one]
    have h_step_1054 : IsLocalRing.residue O ⟨x⁻¹, aux_sym_5944⟩ = 0 := (aux_iff_lem_60 O ⟨x⁻¹, aux_sym_5944⟩).1 h_step_775
    have hY : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (aux_sym_104 t)) := by
      let := invertibleOfNonzero hx0
      have := eval₂_reflect_mul_pow (algebraMap ℤ L) x 6 (aux_sym_104 t) (poly_le_lem_126 t)
      rw [invOf_eq_inv, ← aeval_def, ← aeval_def, ← hxy] at this
      rw [div_pow, ← this, ← pow_mul]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ hx0)
    obtain ⟨i, hi, aux_sym_8036⟩ := hinf
    have hunit : O.valuation (aeval x⁻¹ (derivative^[i] (reflect 6 (aux_sym_104 t)))) = 1 := by
      rw [show x⁻¹ = ((⟨x⁻¹, aux_sym_5944⟩ : O) : L) from rfl, local_ring_aeval_iff_of_poly_lem, h_step_1054,
        ← iterate_derivative_map, ← reflect_map, ← aux_sym_9871]
      exact aux_sym_8036
    have h_step_32150 : y / x ^ 3 ≠ 0 := div_ne_zero hy (pow_ne_zero _ hx0)
    obtain ⟨u, hu, hle⟩ :=
      aux_sym_6153 L D O (reflect 6 (aux_sym_104 t)) x⁻¹ (y / x ^ 3) aux_sym_5944 h_step_32150 hY h2 ⟨i, hi, hunit⟩
    have aux_sym_446 : Subfield.closure {x⁻¹, y / x ^ 3} ≤ Subfield.closure {x, y} := by
      rw [Subfield.closure_le]
      rintro z (rfl | rfl)
      · exact inv_mem (Subfield.subset_closure (by simp))
      · exact div_mem (Subfield.subset_closure (by simp))
          (pow_mem (Subfield.subset_closure (by simp)) _)
    have aux_sym_4336 : 1 / (y / x ^ 3) * D x⁻¹ = -(x / y * D x) := by
      rw [Derivation.leibniz_inv, smul_eq_mul]
      field_simp
    have aux_sym_5417 : AuxNs4408 O D x y (x / y * D x) :=
      ⟨u, aux_sym_446 hu, by rw [← Valuation.map_neg, ← aux_sym_4336]; exact hle⟩
    refine ⟨?_, fun _ => ?_⟩
    · rw [show c * x / y * D x = c * (x / y * D x) by ring]
      exact of_derivation_lem_193 O hc aux_sym_5417
    · rw [show c / y * D x = (c * x⁻¹) * (x / y * D x) by field_simp]
      exact of_derivation_lem_193 O (mul_mem hc aux_sym_5944) aux_sym_5417

end AuxNs3539

theorem AuxNs3539 : auxDef_9040 := by
  intro rev aux_sym_6549 res aux_sym_6153 h_step_1761 aux_sym_722
  obtain ⟨e, hk⟩ := AuxNs3539.aux_exists_lem_280 rev aux_sym_6549 h_step_1761
  refine ⟨48 ^ e, by positivity, fun t L _ D O x y ht hy hxy => ?_⟩
  have hR : ((48 ^ e : ℕ) : L) ∈ O := natCast_mem O _
  by_cases aux_sym_10106 : O.valuation (6 : L) < 1
  · refine ⟨?_, fun _ => ?_⟩
    · have := AuxNs3539.aeval_of_derivation_poly_lem res D O e t x y ht hy hxy (hk t) aux_sym_10106 X (by simp)
      rw [aeval_X] at this
      rw [show ((48 ^ e : ℕ) : L) * x / y * D x = ((48 ^ e : ℕ) : L) * (x / y * D x) by ring]
      exact this
    · have := AuxNs3539.aeval_of_derivation_poly_lem res D O e t x y ht hy hxy (hk t) aux_sym_10106 1 (by simp)
      rw [map_one] at this
      rw [show ((48 ^ e : ℕ) : L) / y * D x = ((48 ^ e : ℕ) : L) * (1 / y * D x) by ring]
      exact this
  · have h_step_25839 : O.valuation (6 : L) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).2 (ofNat_mem O 6)) (not_lt.1 aux_sym_10106)
    exact AuxNs3539.eq_of_derivation_aeval_lem_3 aux_sym_6153 h_step_1761 aux_sym_722 D O t x y hy hxy h_step_25839 hR

end aux_sym_5167.aux_sym_7962.AuxNs1254
