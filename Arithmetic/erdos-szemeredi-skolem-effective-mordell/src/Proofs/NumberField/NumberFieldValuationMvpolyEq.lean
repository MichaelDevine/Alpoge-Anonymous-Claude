module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly43

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs816
open NumberField IsDedekindDomain
open scoped WithZero nonZeroDivisors

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} (w : HeightOneSpectrum (𝓞 L))
  (R : Subring K) (τ : R →+* MvPowerSeries (Fin g) L) (h_step_52912 : Valuation K ℤᵐ⁰)
  (h_step_41590 : ∀ r : R, h_step_52912 (r : K) = aux_decl_535 (w.valuation L) (τ r))

include h_step_41590 in
theorem alg_hom_lem_98 (hR : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ R)
    (h_step_30055 : ∀ (c : L) (h : algebraMap L K c ∈ R), w.valuation L c ≤ 1 → τ ⟨_, h⟩ = MvPowerSeries.C c) (c : L) :
    h_step_52912 (algebraMap L K c) = w.valuation L c := by
  have hint : ∀ c, w.valuation L c ≤ 1 → h_step_52912 (algebraMap L K c) = w.valuation L c := by
    intro c hc
    have h1 : AuxNs5667 (w.valuation L) (MvPowerSeries.C c : MvPowerSeries (Fin g) L) (w.valuation L c) := by
      simpa using aux_lem_26277 (aux_lem_1445 (v := w.valuation L) (g := g)) c
    have := h_step_41590 ⟨_, hR c hc⟩
    rw [h_step_30055 c _ hc, h1.aux_eq_lem_8254] at this
    exact this
  by_cases hc : w.valuation L c ≤ 1
  · exact hint c hc
  · have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have hinv : w.valuation L c⁻¹ ≤ 1 := ((Valuation.one_lt_val_iff _ hc0).1 (lt_of_not_ge hc)).le
    have := hint c⁻¹ hinv
    rw [map_inv₀, map_inv₀, map_inv₀] at this
    exact inv_injective this

variable {q : ℤᵐ⁰} (hq : q < 1) (h_step_3369 : ∀ r, auxDef_2499 (w.valuation L) q (τ r))

include h_step_41590 hq h_step_3369 in
theorem alg_hom_eq_lem_208 [IsFractionRing R K] (hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0)
    (aux_sym_1515 : ∀ c : L, h_step_52912 (algebraMap L K c) = w.valuation L c) (x : K) :
    ∃ c : L, h_step_52912 x = h_step_52912 (algebraMap L K c) := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  obtain ⟨α, hα⟩ := (aux_lem_13752 hq (h_step_3369 r)).2
  have hG := aux_lem_13752 hq (h_step_3369 s)
  obtain ⟨β, hβ⟩ := hG.2
  refine ⟨MvPowerSeries.coeff α (τ r) / MvPowerSeries.coeff β (τ s), ?_⟩
  rw [map_div₀ (algebraMap L K), map_div₀ h_step_52912, map_div₀ h_step_52912, aux_sym_1515, aux_sym_1515, hα, hβ]
  exact congrArg₂ (· / ·) (h_step_41590 r) (h_step_41590 s)

def mvpolyFinsetCoeffDef (N : ℕ) (H : MvPowerSeries (Fin g) L) : MvPolynomial (Fin g) L :=
  ∑ α ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N)).filter (fun α => α.degree < N),
    MvPolynomial.monomial α (MvPowerSeries.coeff α H)

omit [NumberField L] in
theorem coeff_lt_lem (N : ℕ) (H : MvPowerSeries (Fin g) L) (α : Fin g →₀ ℕ) :
    (mvpolyFinsetCoeffDef N H).coeff α = if α.degree < N then MvPowerSeries.coeff α H else 0 := by
  classical
  simp only [mvpolyFinsetCoeffDef, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hd : α.degree < N
  · have hmem : α ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N) := by
      rw [Finset.mem_Iic, Finsupp.le_def]
      intro j
      have : α j ≤ α.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simpa using (this.trans hd.le)
    simp [hd, hmem]
  · simp [hd]

include h_step_41590 in
theorem mvpoly_aeval_of_alg_hom_lem (T : Fin g → K) {π : L} (hπ : π ≠ 0)
    (aux_sym_1515 : ∀ c : L, h_step_52912 (algebraMap L K c) = w.valuation L c)
    (hS : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) = algebraMap L K (π ^ k) *
      MvPolynomial.aeval T P ∧ τ z = MvPowerSeries.C (π ^ k) * (P : MvPowerSeries (Fin g) L))
    (P : MvPolynomial (Fin g) L) :
    AuxNs5667 (w.valuation L) (P : MvPowerSeries (Fin g) L) (h_step_52912 (MvPolynomial.aeval T P)) := by
  obtain ⟨k₀, hk⟩ := hS P
  obtain ⟨z, h_step_43403, h_step_412⟩ := hk k₀ le_rfl
  obtain ⟨a, ha⟩ := exists_of_valuation_mvpoly_lem_2 (w.valuation L) P
  have h := h_step_41590 z
  rw [h_step_43403, h_step_412, (aux_lem_26277 ha _).aux_eq_lem_8254, map_mul, aux_sym_1515] at h
  have aux_sym_8036 : w.valuation L (π ^ k₀) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hπ)
  rwa [mul_left_cancel₀ aux_sym_8036 h]

include h_step_41590 hq h_step_3369 in
theorem aux_lem_9818 [IsFractionRing R K] (hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0)
    (aux_sym_1515 : ∀ c : L, h_step_52912 (algebraMap L K c) = w.valuation L c) (T : Fin g → K)
    (h_step_38659 : ∀ P : MvPolynomial (Fin g) L,
      AuxNs5667 (w.valuation L) (P : MvPowerSeries (Fin g) L) (h_step_52912 (MvPolynomial.aeval T P)))
    {π : L} (hπ : π ≠ 0)
    (hS : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) = algebraMap L K (π ^ k) *
      MvPolynomial.aeval T P ∧ τ z = MvPowerSeries.C (π ^ k) * (P : MvPowerSeries (Fin g) L))
    {x : K} (hx : h_step_52912 x ≤ 1) :
    ∃ (B A : MvPolynomial (Fin g) L) (b : L), b ≠ 0 ∧ h_step_52912 (MvPolynomial.aeval T B) = w.valuation L b ∧
      h_step_52912 (MvPolynomial.aeval T A) ≤ w.valuation L b ∧
      h_step_52912 (MvPolynomial.aeval T B * x - MvPolynomial.aeval T A) < w.valuation L b := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [show algebraMap R K r = (r : K) from rfl, show algebraMap R K s = (s : K) from rfl] at hx ⊢
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsK : (s : K) ≠ 0 := by simpa using hs0
  have hF := aux_lem_13752 hq (h_step_3369 r)
  have hG := aux_lem_13752 hq (h_step_3369 s)
  have hbv : aux_decl_535 (w.valuation L) (τ s) ≠ 0 := fun h => hinj s hs0 (hG.aux_iff_lem_18.1 h)
  obtain ⟨α₀, hα₀⟩ := hG.2
  have aux_sym_989 : MvPowerSeries.coeff α₀ (τ s) ≠ 0 := by
    intro h
    apply hbv
    rw [← hα₀, h, map_zero]
  have hrs : aux_decl_535 (w.valuation L) (τ r) ≤ aux_decl_535 (w.valuation L) (τ s) := by
    rw [map_div₀, h_step_41590 r, h_step_41590 s] at hx
    exact (div_le_one₀ (zero_lt_iff.2 hbv)).1 hx
  obtain ⟨N, hN⟩ := exists_pow_lt₀ hq (Units.mk0 _ hbv)
  simp only [Units.val_mk0] at hN
  set bv := aux_decl_535 (w.valuation L) (τ s)
  have h_step_41736 : ∀ H : MvPowerSeries (Fin g) L, auxDef_2499 (w.valuation L) q H → ∀ α,
      w.valuation L (MvPowerSeries.coeff α (H - (mvpolyFinsetCoeffDef N H : MvPowerSeries (Fin g) L))) < bv := by
    intro H hH α
    rw [map_sub, MvPolynomial.coeff_coe, coeff_lt_lem]
    split_ifs with hd
    · rw [sub_self, map_zero]
      exact zero_lt_iff.2 hbv
    · rw [sub_zero]
      exact (hH α).trans_lt ((pow_le_pow_right_of_le_one' hq.le (not_lt.1 hd)).trans_lt hN)
  have hle : ∀ (H : MvPowerSeries (Fin g) L) (a : ℤᵐ⁰), AuxNs5667 (w.valuation L) H a → a ≤ bv → ∀ α,
      w.valuation L (MvPowerSeries.coeff α (mvpolyFinsetCoeffDef N H : MvPowerSeries (Fin g) L)) ≤ bv := by
    intro H a ha hab α
    rw [MvPolynomial.coeff_coe, coeff_lt_lem]
    split_ifs
    · exact (ha.1 α).trans hab
    · rw [map_zero]
      exact zero_le'
  have h_step_50523 := hle (τ s) bv hG le_rfl
  have h_step_590 := hle (τ r) _ hF hrs
  have h_step_47554 : α₀.degree < N := by
    by_contra h
    have := (h_step_3369 s α₀).trans (pow_le_pow_right_of_le_one' hq.le (not_lt.1 h))
    rw [hα₀] at this
    exact absurd hN (not_lt.2 this)
  have hBmax : AuxNs5667 (w.valuation L) (mvpolyFinsetCoeffDef N (τ s) : MvPowerSeries (Fin g) L) bv :=
    ⟨h_step_50523, α₀, by rw [MvPolynomial.coeff_coe, coeff_lt_lem, if_pos h_step_47554, hα₀]⟩
  have h_step_35105 : h_step_52912 (MvPolynomial.aeval T (mvpolyFinsetCoeffDef N (τ s))) = bv := (h_step_38659 _).aux_lem_392 hBmax
  have h_step_14164 : h_step_52912 (MvPolynomial.aeval T (mvpolyFinsetCoeffDef N (τ r))) ≤ bv := by
    obtain ⟨α, hα⟩ := (h_step_38659 (mvpolyFinsetCoeffDef N (τ r))).2
    rw [← hα]
    exact h_step_590 α
  refine ⟨mvpolyFinsetCoeffDef N (τ s), mvpolyFinsetCoeffDef N (τ r), _, aux_sym_989, h_step_35105.trans hα₀.symm, hα₀.symm ▸ h_step_14164, ?_⟩
  rw [hα₀]
  obtain ⟨aux_sym_878, h_step_50299⟩ := hS (mvpolyFinsetCoeffDef N (τ s))
  obtain ⟨aux_sym_5822, h_step_54914⟩ := hS (mvpolyFinsetCoeffDef N (τ r))
  obtain ⟨aux_sym_3952, h_step_17570, h_step_33082⟩ := h_step_50299 (max aux_sym_878 aux_sym_5822) (le_max_left _ _)
  obtain ⟨aux_sym_5491, h_step_23355, h_step_27196⟩ := h_step_54914 (max aux_sym_878 aux_sym_5822) (le_max_right _ _)
  have hm0 : w.valuation L (π ^ max aux_sym_878 aux_sym_5822) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hπ)
  have aux_sym_2075 : (s : K) * ((r : K) / s) = r := by field_simp
  have h_step_27326 : ((aux_sym_3952 * r - aux_sym_5491 * s : R) : K) = algebraMap L K (π ^ max aux_sym_878 aux_sym_5822) * (s : K) *
      (MvPolynomial.aeval T (mvpolyFinsetCoeffDef N (τ s)) * ((r : K) / s) - MvPolynomial.aeval T (mvpolyFinsetCoeffDef N (τ r))) := by
    push_cast
    rw [h_step_17570, h_step_23355]
    simp only [map_pow]
    linear_combination (-(algebraMap L K π ^ max aux_sym_878 aux_sym_5822 * MvPolynomial.aeval T (mvpolyFinsetCoeffDef N (τ s)))) * aux_sym_2075
  have h_step_10546 : τ (aux_sym_3952 * r - aux_sym_5491 * s) = MvPowerSeries.C (π ^ max aux_sym_878 aux_sym_5822) *
      ((mvpolyFinsetCoeffDef N (τ s) : MvPowerSeries (Fin g) L) * τ r - (mvpolyFinsetCoeffDef N (τ r) : MvPowerSeries (Fin g) L) * τ s) := by
    rw [map_sub, map_mul, map_mul, h_step_33082, h_step_27196]
    ring
  have h_step_51704 : bv * bv ≠ 0 := mul_ne_zero hbv hbv
  have h_step_40203 : h_step_52912 ((aux_sym_3952 * r - aux_sym_5491 * s : R) : K) < w.valuation L (π ^ max aux_sym_878 aux_sym_5822) * (bv * bv) := by
    obtain ⟨γ, hγ⟩ := (aux_lem_13752 hq (h_step_3369 (aux_sym_3952 * r - aux_sym_5491 * s))).2
    rw [h_step_41590, ← hγ, h_step_10546, MvPowerSeries.coeff_C_mul, map_mul]
    refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.2 hm0)
    have aux_sym_8526 : (mvpolyFinsetCoeffDef N (τ s) : MvPowerSeries (Fin g) L) * τ r -
        (mvpolyFinsetCoeffDef N (τ r) : MvPowerSeries (Fin g) L) * τ s =
        (mvpolyFinsetCoeffDef N (τ s) : MvPowerSeries (Fin g) L) * (τ r - mvpolyFinsetCoeffDef N (τ r)) -
          (mvpolyFinsetCoeffDef N (τ r) : MvPowerSeries (Fin g) L) * (τ s - mvpolyFinsetCoeffDef N (τ s)) := by ring
    rw [aux_sym_8526, map_sub]
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [MvPowerSeries.coeff_mul]
      refine Valuation.map_sum_lt _ h_step_51704 fun p _ => ?_
      rw [map_mul]
      exact (mul_le_mul' (h_step_50523 p.1) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left (h_step_41736 _ (h_step_3369 r) p.2) (zero_lt_iff.2 hbv))
    · rw [MvPowerSeries.coeff_mul]
      refine Valuation.map_sum_lt _ h_step_51704 fun p _ => ?_
      rw [map_mul]
      exact (mul_le_mul' (h_step_590 p.1) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left (h_step_41736 _ (h_step_3369 s) p.2) (zero_lt_iff.2 hbv))
  rw [h_step_27326, map_mul, map_mul, aux_sym_1515, h_step_41590 s] at h_step_40203
  by_contra aux_sym_1561
  push_neg at aux_sym_1561
  have := mul_le_mul' (le_refl (w.valuation L (π ^ max aux_sym_878 aux_sym_5822) * bv)) aux_sym_1561
  exact absurd h_step_40203 (not_lt.2 (by rw [← mul_assoc]; exact this))

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs816
