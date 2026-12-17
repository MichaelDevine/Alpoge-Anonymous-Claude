import Proofs.NumberField.NumberFieldMvpolyPoly110
import Proofs.NumberField.NumberFieldFinrankAlgHomLe2

noncomputable section

namespace aux_sym_4781.AuxNs6255

open NumberField Polynomial Module aux_sym_4249 aux_sym_5167 aux_sym_5167.D aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

def auxDef_10293 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (1 + 4 * (N * (a * (N - 1))) + 2 * (cr a N d * (N + 1)))

section

variable {F : Type} [Field F] [NumberField F]

private theorem card_le_lem_406 {R : Type} [CommSemiring R]
    {P : MvPolynomial (Fin 2) R} {D : ℕ} (hP : P.IsHomogeneous D) : P.support.card ≤ D + 1 := by
  have aux_sym_8921 : ∀ m ∈ P.support, m 0 + m 1 = D := fun m hm => by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hP (MvPolynomial.mem_support_iff.1 hm)
  calc P.support.card ≤ (Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m 0) (fun m hm => ?_) fun m hm m' hm' h => ?_
        · simp only [Finset.coe_range, Set.mem_Iio]
          have := aux_sym_8921 m hm
          omega
        · have h1 := aux_sym_8921 m hm
          have h2 := aux_sym_8921 m' hm'
          simp only at h
          ext i
          fin_cases i <;> simp <;> omega
    _ = D + 1 := Finset.card_range _

private theorem ne_zero_of_witt_ring_hom_lem {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)) (u : 𝓞 F) (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) :
    wittRingHomPrimeDef (σ u) ≠ 0 := by
  intro h0
  obtain ⟨v, aux_sym_6589⟩ := norm_lem_24 u
  have h1 := congrArg (wittRingHomPrimeDef.comp σ) aux_sym_6589
  simp only [RingHom.comp_apply, map_intCast, map_mul, h0, zero_mul] at h1
  exact hp ((CharP.intCast_eq_zero_iff (aux_sym_7932 p) p _).1 h1)

private theorem mvpoly_of_ring_hom_lem_9 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvpolyPolyCoeffStruct2 a N G) (φ : R →+* S) :
    MvpolyPolyCoeffStruct2 a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  natDegree_eq := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  coeff_fld i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.coeff_fld i hi).map φ

private theorem aux_lem_14912 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (q : Fin 2) :
    mvpolyDef_220 (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (mvpolyDef_220 G m0
        q) := by
  fin_cases q
  · simp only [mvpolyDef_220, mvpolyEvalDef_16, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    exact RingHom.ext fun u => (MvPolynomial.map_rename φ _ u).symm
  · simp [mvpolyDef_220]

private theorem mvpoly_log_le_of_coeff_lem {P : MvPolynomial (Fin 2) (𝓞 F)} {D : ℕ} {B L : ℝ}
    (hP : P.IsHomogeneous D) (hB : ∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ B)
    (g : Fin 2 → 𝓞 F) (hg : ∀ i, Real.log (max 1 (house ((g i : 𝓞 F) : F))) ≤ L) :
    Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F))) ≤
      Real.log (D + 1) + B + D * L := by
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB 0)
  have h_step_14704 : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans (hg 0)
  have h_step_12338 : ∀ m ∈ P.support, house (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) ≤
      Real.exp B * Real.exp L ^ D := by
    intro m hm
    have aux_sym_8921 : m 0 + m 1 = D := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
        hP (MvPolynomial.mem_support_iff.1 hm)
    have h_step_54951 : ∀ i, house ((g i : 𝓞 F) : F) ≤ Real.exp L := fun i => aux_sym_3276 (hg i)
    have hcoe : (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) =
        ((P.coeff m : 𝓞 F) : F) * (((g 0 : 𝓞 F) : F) ^ m 0 * ((g 1 : 𝓞 F) : F) ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [hcoe, ← aux_sym_8921, pow_add]
    refine (house_mul_le _ _).trans (mul_le_mul (aux_sym_3276 (hB m))
      ((house_mul_le _ _).trans ?_) (house_nonneg _) (Real.exp_pos _).le)
    rw [house_pow, house_pow]
    exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (h_step_54951 0) _)
      (pow_le_pow_left₀ (house_nonneg _) (h_step_54951 1) _) (pow_nonneg (house_nonneg _) _) (by positivity)
  have hsum : house ((MvPolynomial.eval g P : 𝓞 F) : F) ≤
      (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    rw [MvPolynomial.eval_eq']
    refine (card_sum_le_of_number_field_lem _ _ h_step_12338).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_lem_406 hP)
      (by positivity)
  have hpos : (1 : ℝ) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp hB0) (one_le_pow₀ (Real.one_le_exp h_step_14704)))
  calc Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F)))
      ≤ Real.log ((D + 1) * (Real.exp B * Real.exp L ^ D)) :=
        Real.log_le_log (by positivity) (max_le hpos hsum)
    _ = Real.log (D + 1) + B + D * L := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_exp]
      ring

end

theorem witt_number_field_ne_zero_lem_4 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ
      → 0 ≤ L → E₃ ≠ 0 →
      MvpolyPolyCoeffStruct2 a N aux_sym_5294 → (∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) :
          F))) ≤ Λ) →
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
        L →
      m0 ≠ 0 → z 0 ≠ 0 →
      MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 →
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative
        (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 →
      (∀ q, MvPolynomial.eval z (mvpolyDef_220 aux_sym_5294 m0 q) = 0) →
      ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ aux_sym_5167.aux_sym_17 E ≤ aux_sym_5167.aux_sym_17 E₃ + (auxDef_10293 auxDef_8448) a N d * (1
          + Λ) + 2 *
        d * (a * N ^ 2 + 1) * L ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)), ¬ (p : ℤ) ∣ E →
          MvpolyPolyCoeffStruct2 a N (aux_sym_5294.map (MvPolynomial.map σ)) ∧
          MvPolynomial.eval ![0, 1] (aux_sym_81 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (derivative (wittNumberFieldMvpolyDef_8 σ aux_sym_5294))) ≠ 0 ∧
          MvPolynomial.eval ![wittRingHomPrimeDef (σ (z 0)), wittRingHomPrimeDef (σ (z 2))] (aux_sym_81 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294)
              (derivative
            (wittNumberFieldMvpolyDef_8 σ aux_sym_5294))) ≠ 0 ∧
          wittRingHomPrimeDef (σ (z 0)) ≠ 0 ∧ wittRingHomPrimeDef (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (mvpolyDef_220 (aux_sym_5294.map (MvPolynomial.map σ)) (σ m0) q) = 0
            := by
  intro a N d F _ _ hd aux_sym_5294 m0 z E₃ Λ L hΛ hL aux_sym_3652 h_step_41516 aux_sym_4071 aux_sym_7610 h_step_18726 hz2 hm0 hx0 aux_sym_3145 hxz hrel
  set D := N * (a * (N - 1)) with hD
  set R := mvpolyNormDef aux_sym_5294 (derivative aux_sym_5294)
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have h_step_14385 : aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (mvpoly_poly_lem_24 _ _ _ aux_sym_5294 _ h_step_41516.monic).symm
  have hRh : R.IsHomogeneous D := .of_map hinj
    (h_step_14385 ▸ aux_lem_19187 (of_mvpoly_lem_80 h_step_41516))
  have hH : ∀ i m, Real.log (max 1 (house ((((derivative aux_sym_5294).coeff i).coeff m : 𝓞 F) : F))) ≤
      Λ + N := by
    intro i m
    rw [mvpoly_coeff_eq_lem_69, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have aux_sym_11024 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      rw [show ((((i : 𝓞 F) + 1) * (aux_sym_5294.coeff (i + 1)).coeff m : 𝓞 F) : F) =
        (((i : 𝓞 F) + 1 : 𝓞 F) : F) * (((aux_sym_5294.coeff (i + 1)).coeff m : 𝓞 F) : F) by norm_cast]
      linarith [log_le_lem_122 (((i : 𝓞            F) + 1 : 𝓞 F) : F)
        (((aux_sym_5294.coeff (i + 1)).coeff m : 𝓞 F) : F),
        log_le_lem_643                             (F := F) i, aux_sym_4071 (i + 1) m]
    · have h0 : aux_sym_5294.coeff (i + 1) = 0 := coeff_eq_zero_of_natDegree_lt
        (by rw [h_step_41516.natDegree_eq]; omega)
      rw [h0, (by simp : (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff m = 0), mul_zero,
        log_eq_zero_lem_5]
      positivity
  have h_step_13274 : ∀ i, ((derivative aux_sym_5294).coeff i).totalDegree ≤ a * N := by
    intro i
    by_cases h0 : (derivative aux_sym_5294).coeff i = 0
    · simp [h0]
    · rw [(coeff_of_mvpoly_lem_20 h_step_41516 i).totalDegree h0]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤
      auxDef_8448 a N d * (1 + (Λ + N)) :=
    number_field_mvpoly_le_lem_2 a N d F hd aux_sym_5294 (derivative aux_sym_5294) (Λ + N) (by positivity) h_step_41516
      ((natDegree_derivative_le _).trans (by rw [h_step_41516.natDegree_eq]; omega)) h_step_13274
      (fun i m => (aux_sym_4071 i m).trans (by linarith)) hH
  set r1 := MvPolynomial.eval ![0, 1] R
  set r2 := MvPolynomial.eval ![z 0, z 2] R
  have h_step_27226 : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (algebraMap (𝓞 F) F ∘ g)
      (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) =
      algebraMap (𝓞 F) F (MvPolynomial.eval g R) := fun g => by rw [h_step_14385, MvPolynomial.map_eval]
  have h_step_29078 : r1 ≠ 0 := fun h => aux_sym_3145 <| by
    rw [show ![(0 : F), 1] = algebraMap (𝓞 F) F ∘ ![0, 1] by ext i; fin_cases i <;> simp, h_step_27226]
    exact (map_eq_zero_iff _ hinj).2 h
  have h_step_41671 : r2 ≠ 0 := fun h => hxz <| by
    rw [show ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] = algebraMap (𝓞 F) F ∘ ![z 0, z 2] by
      ext i; fin_cases i <;> rfl, h_step_27226]
    exact (map_eq_zero_iff _ hinj).2 h
  set E := E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
    (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))) with hE
  refine ⟨E, ?_, dvd_mul_right _ _, ?_, ?_⟩
  · simp only [hE, mul_ne_zero_iff, Algebra.norm_ne_zero_iff]
    exact ⟨aux_sym_3652, hx0, hm0, h_step_29078, h_step_41671⟩
  ·
    have hnorm : ∀ u : 𝓞 F, aux_sym_5167.aux_sym_17 (Algebra.norm ℤ u) ≤ d * Real.log (max 1 (house (u : F))) :=
      fun u => hd ▸ finrank_norm_le_of_number_field_lem_9 u
    have aux_sym_2616 := mvpoly_log_le_of_coeff_lem hRh hB ![0, 1] (L := 0) fun i => by
      fin_cases i <;> simp [aux_eq_zero_lem_58, aux_eq_lem_3208]
    have aux_sym_9157 := mvpoly_log_le_of_coeff_lem hRh hB ![z 0, z 2] fun i => by fin_cases i <;> assumption
    have h_step_41001 : Real.log ((D : ℝ) + 1) ≤ D := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (D : ℝ) + 1 by positivity)]
    have h_step_19628 : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        calc D ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hc0 : (0 : ℝ) ≤ auxDef_8448 a N d := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hsplit : aux_sym_5167.aux_sym_17 E ≤ aux_sym_5167.aux_sym_17 E₃ + (aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z 0)) + (aux_sym_5167.aux_sym_17 (Algebra.norm
        ℤ m0) +
        (aux_sym_5167.aux_sym_17 (Algebra.norm ℤ r1) + aux_sym_5167.aux_sym_17 (Algebra.norm ℤ r2)))) := by
      linarith [aux_le_lem_10091 E₃ (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
        (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))), aux_le_lem_10091 (Algebra.norm ℤ (z 0))
        (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)),
        aux_le_lem_10091 (Algebra.norm ℤ m0) (Algebra.norm ℤ r1 * Algebra.norm ℤ r2),
        aux_le_lem_10091 (Algebra.norm ℤ r1) (Algebra.norm ℤ r2)]
    have h_step_21260 : ((auxDef_10293 auxDef_8448 a N d : ℕ) : ℝ) =
        d * (1 + 4 * D + 2 * (auxDef_8448 a N d * (N + 1))) := by
      simp only [auxDef_10293, hD]
      push_cast
      ring
    rw [h_step_21260]
    have g1 := mul_le_mul_of_nonneg_left h_step_18726 aux_sym_6653
    have g2 := mul_le_mul_of_nonneg_left aux_sym_7610 aux_sym_6653
    have aux_sym_8244 := mul_le_mul_of_nonneg_left aux_sym_2616 aux_sym_6653
    have aux_sym_10718 := mul_le_mul_of_nonneg_left aux_sym_9157 aux_sym_6653
    have s1 : (d : ℝ) * (D * L) ≤ d * (a * N ^ 2 * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_19628 hL) aux_sym_6653
    have s2 : (d : ℝ) * (auxDef_8448 a N d * (1 + (Λ + N))) ≤
        d * (auxDef_8448 a N d * ((N + 1) * (1 + Λ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) aux_sym_6653
      nlinarith
    have t1 : 0 ≤ (d : ℝ) * D * Λ := by positivity
    have t2 : (d : ℝ) * Real.log (D + 1) ≤ d * D := mul_le_mul_of_nonneg_left h_step_41001 aux_sym_6653
    have aux_sym_9222 : 0 ≤ (d : ℝ) * L := by positivity
    have aux_sym_8421 : 0 ≤ (d : ℝ) * (a * N ^ 2 * L) := by positivity
    have aux_sym_9739 : 0 ≤ (d : ℝ) * D := by positivity
    linarith [hnorm (z 0), hnorm m0, hnorm r1, hnorm r2]
  · intro p _ σ h_step_43532
    have hnd : ∀ u : 𝓞 F, Algebra.norm ℤ u ∣ E → wittRingHomPrimeDef (σ u) ≠ 0 :=
      fun u hu => ne_zero_of_witt_ring_hom_lem σ u fun h => h_step_43532 (h.trans hu)
    have h_step_23599 : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (wittRingHomPrimeDef.comp σ ∘ g)
        (aux_sym_81 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (derivative (wittNumberFieldMvpolyDef_8 σ aux_sym_5294))) =
        wittRingHomPrimeDef.comp σ (MvPolynomial.eval g R) := by
      intro g
      rw [mvpoly_eq_of_witt_number_field_lem, Polynomial.derivative_map]
      change MvPolynomial.eval _ (mvpolyNormDef _ _) = _
      rw [← mvpoly_poly_lem_24 _ _ _ aux_sym_5294 _ h_step_41516.monic, MvPolynomial.map_eval]
    have h_step_33288 : Algebra.norm ℤ r1 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) _
    have h_step_18534 : Algebra.norm ℤ r2 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _) _
    refine ⟨mvpoly_of_ring_hom_lem_9 h_step_41516 σ, ?_, ?_, hnd _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _),
      hnd _ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _), fun q => ?_⟩
    · rw [show ![(0 : aux_sym_7932 p), 1] = wittRingHomPrimeDef.comp σ ∘ ![0, 1]
        by ext i; fin_cases i <;> simp, h_step_23599]
      exact hnd r1 h_step_33288
    · rw [show ![wittRingHomPrimeDef (σ (z 0)), wittRingHomPrimeDef (σ (z 2))] = wittRingHomPrimeDef.comp σ ∘ ![z 0, z
        2] by
        ext i; fin_cases i <;> rfl, h_step_23599]
      exact hnd r2 h_step_18534
    · have h := MvPolynomial.map_eval σ z (mvpolyDef_220 aux_sym_5294 m0 q)
      rw [hrel q, map_zero] at h
      rw [aux_lem_14912]
      exact h.symm

end aux_sym_4781.AuxNs6255
