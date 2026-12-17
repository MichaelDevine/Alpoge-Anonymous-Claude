module
public import Proofs.Derivation.DerivationMvpolyPolyDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.AuxNs1303

open Polynomial

namespace AuxNs5934

variable {Ω : Type} [Field Ω] [CharZero Ω] (O : ValuationSubring Ω) (D : Derivation ℚ Ω Ω)

private def subringDef_34 : Subring Ω where
  carrier := {y | y ∈ O ∧ D y ∈ O}
  mul_mem' := by
    rintro y z ⟨hy, h_step_12033⟩ ⟨hz, hDz⟩
    refine ⟨mul_mem hy hz, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hy hDz) (mul_mem hz h_step_12033)
  one_mem' := ⟨one_mem O, by rw [Derivation.map_one_eq_zero]; exact zero_mem O⟩
  add_mem' := by
    rintro y z ⟨hy, h_step_12033⟩ ⟨hz, hDz⟩
    exact ⟨add_mem hy hz, by rw [map_add]; exact add_mem h_step_12033 hDz⟩
  zero_mem' := ⟨zero_mem O, by rw [map_zero]; exact zero_mem O⟩
  neg_mem' := by
    rintro y ⟨hy, h_step_12033⟩
    exact ⟨neg_mem hy, by rw [map_neg]; exact neg_mem h_step_12033⟩

omit [CharZero Ω] in
private lemma aux_lt_lem_680 {y z : Ω} (hy : y ∈ O) (hz : O.valuation z < 1) :
    O.valuation (y * z) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff y).mpr hy)) hz

private def idealDef_98 : Ideal (subringDef_34 O D) where
  carrier := {y | O.valuation (y : Ω) < 1 ∧ O.valuation (D y) < 1}
  add_mem' := by
    rintro y z ⟨hy, h_step_12033⟩ ⟨hz, hDz⟩
    refine ⟨?_, ?_⟩
    · simpa using O.valuation.map_add_lt hy hz
    · simpa using O.valuation.map_add_lt h_step_12033 hDz
  zero_mem' := by simp
  smul_mem' := by
    rintro ⟨c, hc, h_step_3241⟩ ⟨y, hy, h_step_36128⟩ ⟨hy', h_step_12033⟩
    refine ⟨aux_lt_lem_680 O hc hy', ?_⟩
    change O.valuation (D (c * y)) < 1
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact O.valuation.map_add_lt (aux_lt_lem_680 O hc h_step_12033)
      (by rw [mul_comm]; exact aux_lt_lem_680 O h_step_3241 hy')

private lemma aux_eq_lem_203 (y z : Ω) (hz : z ≠ 0) : D (y / z) = y / z * (D y / y - D z / z) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private lemma aux_mem_lem_1888 {ρ d : Ω} (hρ : ρ ≠ 0) (hd : O.valuation d ≤ O.valuation ρ)
    (h_step_13692 : D ρ / ρ ∈ O) (h_step_16601 : D d / d ∈ O) : d / ρ ∈ subringDef_34 O D := by
  have h : d / ρ ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ hd zero_le
  refine ⟨h, ?_⟩
  rw [aux_eq_lem_203 D d ρ hρ]
  exact mul_mem h (sub_mem h_step_16601 h_step_13692)

private lemma aux_lt_lem_854 {ρ d : Ω} (hd : O.valuation ρ < O.valuation d)
    (h_step_13692 : D ρ / ρ ∈ O) (h_step_16601 : D d / d ∈ O) :
    O.valuation (ρ / d) < 1 ∧ O.valuation (D (ρ / d)) < 1 := by
  have aux_sym_6653 : d ≠ 0 := by
    rintro rfl
    rw [map_zero] at hd
    exact not_lt_of_ge zero_le hd
  have h : O.valuation (ρ / d) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le hd)).mpr hd
  refine ⟨h, ?_⟩
  rw [aux_eq_lem_203 D ρ d aux_sym_6653, mul_comm]
  exact aux_lt_lem_680 O (sub_mem h_step_13692 h_step_16601) h

private lemma sum_prod_eq_of_finset_lem_23 {n m : ℕ} {a ρ : Ω} {x : Fin n → Ω} {U : Finset (Fin n)} {l : Fin n}
    (ha : a ≠ 0) (hρ : ρ ≠ 0) (hU : ∀ k, k ∈ U ↔ O.valuation (x l - x k) ≤ O.valuation ρ)
    (hcard : U.card = m + 1) (h_step_13692 : D ρ / ρ ∈ O)
    (h_step_14152 : ∀ k, D (x l - x k) / (x l - x k) ∈ O) :
    ∃ e ∈ idealDef_98 O D, (e : Ω) = auxDef_4239 a x m l / (a * ρ * ∏ k ∈ Uᶜ, (x l - x k)) -
      ∑ k ∈ U, (x l - x k) / ρ := by
  have hlt : ∀ k ∈ Uᶜ, O.valuation ρ < O.valuation (x l - x k) := fun k hk =>
    lt_of_not_ge fun h => Finset.mem_compl.mp hk ((hU k).mpr h)
  have aux_sym_8036 : ∀ k ∈ Uᶜ, x l - x k ≠ 0 := by
    intro k hk h
    have h' := hlt k hk
    rw [h, map_zero] at h'
    exact not_lt_of_ge zero_le h'
  have hu : ∀ k ∈ U, (x l - x k) / ρ ∈ subringDef_34 O D := fun k hk =>
    aux_mem_lem_1888 O D hρ ((hU k).mp hk) h_step_13692 (h_step_14152 k)
  have hw : ∀ k ∈ Uᶜ, O.valuation (ρ / (x l - x k)) < 1 ∧
      O.valuation (D (ρ / (x l - x k))) < 1 := fun k hk =>
    aux_lt_lem_854 O D (hlt k hk) h_step_13692 (h_step_14152 k)
  have h_step_25227 : ∀ k ∈ Uᶜ, ρ / (x l - x k) ∈ subringDef_34 O D := fun k hk =>
    ⟨(O.valuation_le_one_iff _).mp (hw k hk).1.le, (O.valuation_le_one_iff _).mp (hw k hk).2.le⟩
  let A : (subringDef_34 O D)[X] := ∏ k ∈ U.attach, (X + C ⟨_, hu k k.2⟩)
  let B : (subringDef_34 O D)[X] := ∏ k ∈ Uᶜ.attach, (1 + C ⟨_, h_step_25227 k k.2⟩ * X)
  have hB : B - 1 ∈ Ideal.map (C : subringDef_34 O D →+* (subringDef_34 O D)[X])
      (idealDef_98 O D) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    simp only [B, map_prod, map_add, map_one]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ?_, add_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _
      (show (⟨_, h_step_25227 k k.2⟩ : subringDef_34 O D) ∈ idealDef_98 O D from hw k k.2))
  have hcoeff : (A * (B - 1)).coeff m ∈ idealDef_98 O D :=
    Ideal.mem_map_C_iff.mp (Ideal.mul_mem_left _ A hB) m
  refine ⟨_, hcoeff, ?_⟩
  set aux_sym_3450 : Polynomial Ω := ∏ k ∈ U, (X + C ((x l - x k) / ρ)) with h_step_13420
  set PB : Polynomial Ω := ∏ k ∈ Uᶜ, (1 + C (ρ / (x l - x k)) * X) with h_step_55255
  have h_step_25362 : A.map (subringDef_34 O D).subtype = aux_sym_3450 := by
    simp only [A, Polynomial.map_prod, Polynomial.map_add, map_X, map_C]
    exact Finset.prod_attach U (fun k => X + C ((x l - x k) / ρ))
  have h_step_54322 : B.map (subringDef_34 O D).subtype = PB := by
    simp only [B, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_mul, map_X, map_C,
      Polynomial.map_one]
    exact Finset.prod_attach Uᶜ (fun k => 1 + C (ρ / (x l - x k)) * X)
  have aux_sym_5060 : ((A * (B - 1)).coeff m : Ω) = (aux_sym_3450 * PB).coeff m - aux_sym_3450.coeff m := by
    have h := Polynomial.coeff_map (subringDef_34 O D).subtype (p := A * (B - 1)) m
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, h_step_25362, h_step_54322, mul_sub,
      mul_one, coeff_sub] at h
    exact h.symm
  have hA : aux_sym_3450.coeff m = ∑ k ∈ U, (x l - x k) / ρ := by
    rw [h_step_13420, Finset.prod_X_add_C_coeff _ _ (by rw [hcard]; omega), hcard,
      Nat.add_sub_cancel_left, Finset.powersetCard_one, Finset.sum_map]
    simp
  have aux_sym_8200 : ∏ k ∈ Uᶜ, (x l - x k) ≠ 0 := Finset.prod_ne_zero_iff.mpr aux_sym_8036
  have hQ : ((polyProdDef_8 a x).comp (X + C (x l))).comp (C ρ * X) =
      C (a * ρ ^ (m + 1) * ∏ k ∈ Uᶜ, (x l - x k)) * (aux_sym_3450 * PB) := by
    have h1 : ((polyProdDef_8 a x).comp (X + C (x l))).comp (C ρ * X) =
        C a * ∏ k, (C ρ * X + C (x l - x k)) := by
      simp only [polyProdDef_8, mul_comp, prod_comp, sub_comp, add_comp, X_comp, C_comp]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [C_sub]
      ring
    have h2 : ∏ k ∈ U, (C ρ * X + C (x l - x k)) = C (ρ ^ (m + 1)) * aux_sym_3450 := by
      rw [h_step_13420, C_pow, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [mul_add, ← C_mul, mul_div_cancel₀ _ hρ]
    have h3 : ∏ k ∈ Uᶜ, (C ρ * X + C (x l - x k)) = C (∏ k ∈ Uᶜ, (x l - x k)) * PB := by
      rw [h_step_55255, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [mul_add, mul_one, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ (aux_sym_8036 k hk)]
      ring
    rw [h1, ← Finset.prod_mul_prod_compl U, h2, h3, C_mul, C_mul]
    ring
  have hP : (aux_sym_3450 * PB).coeff m = auxDef_4239 a x m l / (a * ρ * ∏ k ∈ Uᶜ, (x l - x k)) := by
    have h := congrArg (fun p => p.coeff m) hQ
    simp only [comp_C_mul_X_coeff, coeff_C_mul] at h
    rw [← taylor_apply, taylor_coeff] at h
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero ha hρ) aux_sym_8200)]
    apply mul_right_cancel₀ (pow_ne_zero m hρ)
    rw [auxDef_4239, h]
    ring
  rw [aux_sym_5060, hP, hA]

end AuxNs5934

open AuxNs5934 in
theorem aux_sym_1642 : AuxNs5934 := by
  intro Ω _ _ O n m a ρ x U l ha hρ hU hcard η
  refine ⟨?_, fun D h_step_13692 h_step_14152 => ?_⟩
  · obtain ⟨e, he, hη⟩ := sum_prod_eq_of_finset_lem_23 O 0 ha hρ hU hcard (by simp) (by simp)
    have h : η = (e : Ω) := hη.symm
    rw [h]
    exact he.1
  · obtain ⟨e, he, hη⟩ := sum_prod_eq_of_finset_lem_23 O D ha hρ hU hcard h_step_13692 h_step_14152
    have h : η = (e : Ω) := hη.symm
    rw [h]
    exact he.2

end aux_sym_5167.V.AuxNs1303
