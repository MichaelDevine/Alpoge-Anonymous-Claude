import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
open HahnSeries (single)

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem core_arithmetic_eq_lem_25308 (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [CoreArithmeticNs2430.map]
  congr 1

private theorem coeff_sum_lt_lem_10 (n : ℤ) (ρ : R →+* R') : (single n (1 : R)).map ρ = single n 1 := by
  ext m
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem coeff_sum_eq_lem_2 (C : CoreArithmeticNs2430 R g) {a : ℕ} (b : Fin a → R) (n : ℤ) :
    (C.polynomial_rings_eq_lem_74 b).coeff n = (C.f a).coeff n + ∑ h, b h * (C.f h).coeff n := by
  simp [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, HahnSeries.coeff_sum, HahnSeries.coeff_smul]

private theorem core_arithmetic_eq_lem_14874 (C : CoreArithmeticNs2430 R g) {a : ℕ} (b : Fin a → R) (ρ : R →+* R') :
    (C.map ρ).polynomial_rings_eq_lem_74 (ρ ∘ b) = (C.polynomial_rings_eq_lem_74 b).map ρ := by
  ext n
  simp [coeff_sum_eq_lem_2, CoreArithmeticNs2430.map, map_sum]

private theorem polynomial_rings_eq_lem_2690 (C : CoreArithmeticNs2430 R g) (Φ : R⸨X⸩ → R⸨X⸩) (Φ' : R'⸨X⸩ → R'⸨X⸩) (ρ : R →+* R')
    (S : Finset ℕ) (h : ∀ y, Φ' (y.map ρ) = (Φ y).map ρ) :
    (C.map ρ).mvpolyPolyMatrixDef_90 Φ' S = ρ (C.mvpolyPolyMatrixDef_90 Φ S) := by
  simp only [CoreArithmeticNs2430.mvpolyPolyMatrixDef_90, RingHom.map_det]
  congr 1
  ext a b
  simp [CoreArithmeticNs2430.map, h]

private theorem polynomial_rings_eq_lem_7258 (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') (h : ℕ) : (C.map ρ).coeff_tot_deg_le_of_abs_lem h = ρ (C.coeff_tot_deg_le_of_abs_lem h) := by
  simp [CoreArithmeticNs2430.coeff_tot_deg_le_of_abs_lem, CoreArithmeticNs2430.map, CoreArithmeticNs2430.top]

private theorem polynomial_rings_prop_lem_1166 (C : CoreArithmeticNs2430 R g) (hC : C.CoreArithmeticModelNs) (hm : CoreArithmeticEchelonNs2 (2 * g) (C.f (2 * g)))
    (b : Fin (2 * g) → R) : CoreArithmeticEchelonNs2 (2 * g) (C.polynomial_rings_eq_lem_74 b) := by
  have hz : ∀ (h : Fin (2 * g)) (n : ℤ), n ≤ -(2 * g : ℕ) → (C.f h).coeff n = 0 := by
    intro h n hn
    by_cases hh : h.1 ∈ C.card_le_of_prime_lem_16
    · simp [hC.zero _ hh]
    · have hi : (-n).toNat ∉ C.card_le_of_prime_lem_16 := fun hi => by have := (hC.range _ hi).2; omega
      have e : n = -(((-n).toNat : ℕ) : ℤ) := by omega
      rw [e, hC.mvpoly_poly_submodule_exists_lem_28 h.1 hh _ hi]
      exact ite_eq_right_iff.mpr fun h' => absurd h'    (by omega)
  refine ⟨?_, fun n hn => ?_⟩
  · rw [coeff_sum_eq_lem_2, hm.1, Finset.sum_eq_zero fun h _ => by rw [hz h _ le_rfl, mul_zero], add_zero]
  · rw [coeff_sum_eq_lem_2, hm.2 n hn, Finset.sum_eq_zero fun h _ => by rw [hz h _ hn.le, mul_zero], add_zero]

private theorem matrix_linear_dvd_lem_58 (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) hs
  calc 2 * g ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

private theorem polynomial_rings_iff_lem_282 (p : ℕ → Prop) :
    (∀ i : Fin (4 * g), p i.1) ↔ (∀ h < 2 * g, p h) ∧ ∀ h < 2 * g, p (h + 2 * g) := by
  refine ⟨fun H => ⟨fun h hh => H ⟨h, by omega⟩, fun h hh => H ⟨h + 2 * g, by omega⟩⟩, fun H i => ?_⟩
  by_cases hi : i.1 < 2 * g
  · exact H.1 _ hi
  · have := H.2 (i.1 - 2 * g) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this

private theorem polynomial_rings_prop_lem_1598 (hs : IsUnit (small g : R)) (ρ : R →+* R') : IsUnit (small g : R') := by
  simpa using hs.map ρ

private theorem polynomial_rings_eq_lem_4166 (hc : IdealCoeffStruct) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 1 Φ) (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, IsCoeffEqZeroPred6 1 Φ' ∧ ∀ y, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨Φ', h1, h2⟩ := (((hc R).2 1).2 Φ hΦ).2.2.1 R' ρ
  exact ⟨Φ', by simpa using h1, h2⟩

theorem polynomial_rings_eq_lem_608 : IsCoreArithmeticEqPred2250 := by
  intro hs polynomial_rings_eq_lem_5442 R _ g C S hg polynomial_rings_eq_of_mvpoly_poly_lem_560 hC
  classical
  have hB := hs.val_fld_5560
  by_cases hS : IsCardLePred18 g S
  swap
  · refine ⟨0, 0, fun R' _ _ ρ b => ⟨fun ⟨C', hC'⟩ => absurd ?_ hS, fun h => absurd h.1 (by simp)⟩⟩
    obtain ⟨-, core_arithmetic_eq_lem_15176, h_step_hyp_2866, -⟩ := hC'.1
    rw [← h_step_hyp_2866]
    exact ⟨core_arithmetic_eq_lem_15176.card, core_arithmetic_eq_lem_15176.range⟩
  have h_step_hyp_18768 : ∀ {T : Type} [CommRing T] (D : CoreArithmeticNs2430 T g), D.CoreArithmeticModelNs → CoreArithmeticEchelonNs2 (2 * g) (D.f (2 * g)) :=
    fun D hD => (hB _ g D hD).2.1 _ le_rfl
  let A := MvPolynomial (Fin (2 * g)) R
  let ι : R →+* A := MvPolynomial.C
  let CA := C.map ι
  have hCA : CA.CoreArithmeticModelNs := ((hB R g C hC).2.2.2.2.2.1 A ι).1
  let b' : Fin (2 * g) → A := fun h => if h.1 ∈ C.card_le_of_prime_lem_16 then 0 else MvPolynomial.X h
  obtain ⟨Φ, ⟨h_cont_hyp_42, h_step_hyp_26326⟩, -⟩ := hs.root A (2 * g) (CA.polynomial_rings_eq_lem_74 b') (by omega)
    (matrix_linear_dvd_lem_58 hg (polynomial_rings_prop_lem_1598 polynomial_rings_eq_of_mvpoly_poly_lem_560 ι)) (polynomial_rings_prop_lem_1166 CA hCA (h_step_hyp_18768 CA hCA) b')
  let m0 := CA.mvpolyPolyMatrixDef_90 Φ S
  let L := Localization.Away m0
  let κ : A →+* L := algebraMap A L
  let CoreArithmeticNs2082 := CA.map κ
  have val_fld_4704 : CoreArithmeticNs2082.CoreArithmeticModelNs := ((hB A g CA hCA).2.2.2.2.2.1 L κ).1
  obtain ⟨h_step_hyp_35224, h_step_hyp_40664, h_coeff_mem_hyp_8⟩ := polynomial_rings_eq_lem_4166 hs.val_fld_4804 h_cont_hyp_42 κ
  have h_log_supp_eq_hyp_4 : IsUnit (CoreArithmeticNs2082.mvpolyPolyMatrixDef_90 h_step_hyp_35224 S) := by
    rw [polynomial_rings_eq_lem_2690 CA Φ h_step_hyp_35224 κ S h_coeff_mem_hyp_8]
    exact IsLocalization.Away.algebraMap_isUnit m0
  obtain ⟨C', h_eq_hyp_4094, h_step_hyp_28376, h_step_hyp_55858⟩ := (hs.move L g CoreArithmeticNs2082 1 h_step_hyp_35224 S val_fld_4704 h_step_hyp_40664 hS).1 h_log_supp_eq_hyp_4
  have h_eq_hyp_5870 : CoreArithmeticNs2082.IsWittSubspaceExistsPred278 S (κ ∘ b') C' := by
    refine ⟨fun h hh => ?_, h_eq_hyp_4094, h_step_hyp_28376, h_step_hyp_35224, h_step_hyp_55858, ?_⟩
    · have hh' : h.1 ∈ C.card_le_of_prime_lem_16 := hh
      simp [b', hh']
    · rw [core_arithmetic_eq_lem_14874 CA b' κ, h_coeff_mem_hyp_8, h_step_hyp_26326, coeff_sum_lt_lem_10]
  have val_fld_5846 := (polynomial_rings_eq_lem_5442 L g CoreArithmeticNs2082 hg (polynomial_rings_prop_lem_1598 polynomial_rings_eq_of_mvpoly_poly_lem_560 (κ.comp ι)) val_fld_4704).1 S _ C' h_eq_hyp_5870
  let num : L → A := fun z => (IsLocalization.surj (Submonoid.powers m0) z).choose.1
  let den : L → A := fun z => (IsLocalization.surj (Submonoid.powers m0) z).choose.2
  have hnum : ∀ z, z * κ (den z) = κ (num z) := fun z =>
    (IsLocalization.surj (Submonoid.powers m0) z).choose_spec
  have hden : ∀ z, ∃ k : ℕ, den z = m0 ^ k := fun z => by
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp
      (IsLocalization.surj (Submonoid.powers m0) z).choose.2.2
    exact ⟨k, hk.symm⟩
  let Q : ℕ → A := fun n => if hn : n < 2 * g then (if n ∈ C.card_le_of_prime_lem_16 then MvPolynomial.X ⟨n, hn⟩ else 0)
    else if n - 2 * g ∉ S then num (C'.coeff_tot_deg_le_of_abs_lem (n - 2 * g)) else 0
  refine ⟨fun i => Q i.1, m0 * num C'.matrix_linear_eq_lem_128, fun R' _ _ ρ b => ?_⟩
  let polynomial_rings_eq_lem_1186 : A →+* R' := MvPolynomial.eval₂Hom ρ b
  have h_le_hyp_9684 : C.map ρ = CA.map polynomial_rings_eq_lem_1186 := by
    rw [core_arithmetic_eq_lem_25308, MvPolynomial.eval₂Hom_comp_C]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ p : A, p.eval₂ ρ b = polynomial_rings_eq_lem_1186 p := fun p => rfl
  have hX : ∀ h, polynomial_rings_eq_lem_1186 (MvPolynomial.X h) = b h := fun h => MvPolynomial.eval₂_X ρ b h
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_12]
  have hP : (∀ i : Fin (4 * g), polynomial_rings_eq_lem_1186 (Q i.1) = 0) ↔ (∀ h : Fin (2 * g), h.1 ∈ C.card_le_of_prime_lem_16 → b h = 0) ∧
      ∀ h < 2 * g, h ∉ S → polynomial_rings_eq_lem_1186 (num (C'.coeff_tot_deg_le_of_abs_lem h)) = 0 := by
    rw [polynomial_rings_iff_lem_282 (g := g) (fun n => polynomial_rings_eq_lem_1186 (Q n) = 0)]
    refine and_congr ⟨fun H h hh => ?_, fun H h hh => ?_⟩ (forall₂_congr fun h hh => ?_)
    · simpa [Q, hX, h.2, hh] using H h.1 h.2
    · by_cases hg' : h ∈ C.card_le_of_prime_lem_16
      · simpa [Q, hX, hh, hg'] using H ⟨h, hh⟩ hg'
      · simp [Q, hh, hg']
    · have hn : ¬ (h + 2 * g < 2 * g) := by omega
      by_cases hh' : h ∈ S <;> simp [Q, hn, hh']
  have hb' : (∀ h : Fin (2 * g), h.1 ∈ C.card_le_of_prime_lem_16 → b h = 0) → polynomial_rings_eq_lem_1186 ∘ b' = b := fun H => funext fun h => by
    by_cases hh : h.1 ∈ C.card_le_of_prime_lem_16 <;> simp [b', hX, hh, H]
  have key : ∀ ψ : L →+* R', ψ.comp κ = polynomial_rings_eq_lem_1186 → (∀ h : Fin (2 * g), h.1 ∈ C.card_le_of_prime_lem_16 → b h = 0) →
      (C.map ρ).IsWittSubspaceExistsPred278 S b (C'.map ψ) := by
    intro ψ hψ H
    have h1 := val_fld_5846.2.2 R' ψ
    have e1 : CoreArithmeticNs2082.map ψ = C.map ρ := by
      rw [h_le_hyp_9684, ← hψ]
      exact core_arithmetic_eq_lem_25308 CA κ ψ
    have e2 : ψ ∘ (κ ∘ b') = b := by
      rw [← Function.comp_assoc, ← RingHom.coe_comp, hψ, hb' H]
    rwa [e1, e2] at h1
  have lift : IsUnit (polynomial_rings_eq_lem_1186 m0) → ∃ ψ : L →+* R', ψ.comp κ = polynomial_rings_eq_lem_1186 := fun hu =>
    ⟨IsLocalization.Away.lift (S := L) m0 hu, IsLocalization.Away.lift_comp m0 hu⟩
  have h_step_hyp_20104 : ∀ ψ : L →+* R', ψ.comp κ = polynomial_rings_eq_lem_1186 → ∀ z, ψ z * polynomial_rings_eq_lem_1186 (den z) = polynomial_rings_eq_lem_1186 (num z) := by
    intro ψ hψ z
    have := congrArg ψ (hnum z)
    rwa [map_mul, ← RingHom.comp_apply, ← RingHom.comp_apply, hψ] at this
  have h_step_hyp_4694 : IsUnit (polynomial_rings_eq_lem_1186 m0) → ∀ z, IsUnit (polynomial_rings_eq_lem_1186 (den z)) := fun hu z => by
    obtain ⟨k, hk⟩ := hden z
    rw [hk, map_pow]
    exact hu.pow k
  have h_step_hyp_5298 : ∀ ψ : L →+* R', (C'.map ψ).matrix_linear_eq_lem_128 = ψ C'.matrix_linear_eq_lem_128 := fun ψ =>
    ((hB L g C' h_eq_hyp_4094).2.2.2.2.2.1 R' ψ).2.1
  have h_step_hyp_30238 : ∀ (ψ : L →+* R') (h : ℕ), h ∉ (C'.map ψ).card_le_of_prime_lem_16 ↔ h ∉ S := fun ψ h => by
    change h ∉ C'.card_le_of_prime_lem_16 ↔ _
    rw [h_step_hyp_28376]
  rw [map_mul, IsUnit.mul_iff, hP]
  constructor
  · rintro ⟨C'', h_exists_hyp_20⟩
    have H : ∀ h : Fin (2 * g), h.1 ∈ C.card_le_of_prime_lem_16 → b h = 0 := h_exists_hyp_20.1.1
    obtain ⟨-, hv'', hS'', h_step_hyp_3940, hi'', h_step_hyp_26576⟩ := h_exists_hyp_20.1
    obtain ⟨h_step_hyp_15704, h_step_hyp_10524, h_step_hyp_7622⟩ := polynomial_rings_eq_lem_4166 hs.val_fld_4804 h_cont_hyp_42 polynomial_rings_eq_lem_1186
    have matrix_eq_lem_224 : (C.map ρ).polynomial_rings_eq_lem_74 b = (CA.polynomial_rings_eq_lem_74 b').map polynomial_rings_eq_lem_1186 := by
      rw [← core_arithmetic_eq_lem_14874, hb' H, ← h_le_hyp_9684]
    have h_eq_hyp_9348 : (C.map ρ).CoreArithmeticModelNs := ((hB R g C hC).2.2.2.2.2.1 R' ρ).1
    have heq : h_step_hyp_15704 = h_step_hyp_3940 := (hs.root R' (2 * g) ((C.map ρ).polynomial_rings_eq_lem_74 b) (by omega)
      (matrix_linear_dvd_lem_58 hg (polynomial_rings_prop_lem_1598 polynomial_rings_eq_of_mvpoly_poly_lem_560 ρ)) (polynomial_rings_prop_lem_1166 _ h_eq_hyp_9348 (h_step_hyp_18768 _ h_eq_hyp_9348) b)).unique
      ⟨h_step_hyp_10524, by rw [matrix_eq_lem_224, h_step_hyp_7622, h_step_hyp_26326, coeff_sum_lt_lem_10]⟩ ⟨hi''.1, h_step_hyp_26576⟩
    have hu : IsUnit (polynomial_rings_eq_lem_1186 m0) := by
      rw [← polynomial_rings_eq_lem_2690 CA Φ h_step_hyp_15704 polynomial_rings_eq_lem_1186 S h_step_hyp_7622, ← h_le_hyp_9684, heq]
      exact (hs.move R' g (C.map ρ) 1 h_step_hyp_3940 S h_eq_hyp_9348 hi''.1 hS).2 ⟨C'', hv'', hS'', hi''⟩
    obtain ⟨ψ, hψ⟩ := lift hu
    have hC'' : C'' = C'.map ψ :=
      ((polynomial_rings_eq_lem_5442 R' g (C.map ρ) hg (polynomial_rings_prop_lem_1598 polynomial_rings_eq_of_mvpoly_poly_lem_560 ρ) h_eq_hyp_9348).1 S b _ (key ψ hψ H)).2.1 C'' h_exists_hyp_20.1
    subst hC''
    obtain ⟨-, hN, matrix_eq_zero_lem_168⟩ := h_exists_hyp_20
    refine ⟨⟨hu, ?_⟩, H, fun h hh hS' => ?_⟩
    · rw [← h_step_hyp_20104 ψ hψ, ← h_step_hyp_5298]
      exact matrix_eq_zero_lem_168.mul (h_step_hyp_4694 hu _)
    · have := hN.2 h hh ((h_step_hyp_30238 ψ h).2 hS')
      change (C'.map ψ).coeff_tot_deg_le_of_abs_lem h = 0 at this
      rw [polynomial_rings_eq_lem_7258] at this
      rw [← h_step_hyp_20104 ψ hψ, this, zero_mul]
  · rintro ⟨⟨hu, matrix_eq_zero_lem_168⟩, H, hE⟩
    obtain ⟨ψ, hψ⟩ := lift hu
    refine ⟨C'.map ψ, key ψ hψ H, ⟨?_, fun h hh hS' => ?_⟩, ?_⟩
    · change (C'.f (2 * g)).map ψ = _
      rw [val_fld_5846.1, coeff_sum_lt_lem_10]
    · change (C'.map ψ).coeff_tot_deg_le_of_abs_lem h = 0
      rw [polynomial_rings_eq_lem_7258]
      have := hE h hh ((h_step_hyp_30238 ψ h).1 hS')
      rw [← h_step_hyp_20104 ψ hψ] at this
      exact (h_step_hyp_4694 hu _).mul_left_eq_zero.mp this
    · rw [h_step_hyp_5298]
      rw [← h_step_hyp_20104 ψ hψ] at matrix_eq_zero_lem_168
      exact isUnit_of_mul_isUnit_left matrix_eq_zero_lem_168

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
