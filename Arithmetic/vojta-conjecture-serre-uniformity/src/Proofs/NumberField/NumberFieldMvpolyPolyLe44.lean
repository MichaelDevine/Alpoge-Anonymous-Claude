import Proofs.NumberField.NumberFieldMvpolyPolyLe51
import Proofs.MvPolynomial.MvpolyPolyMatrixIff
import Proofs.MvPolynomial.MvpolyPoly2

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial aux_sym_5167.D

theorem card_le_of_mvpoly_lem_5 {R : Type} [CommSemiring R] {P : MvPolynomial (Fin 2) R} {D : ℕ}
    (hP : P.IsHomogeneous D) : P.support.card ≤ D + 1 := by
  have aux_sym_8921 : ∀ m ∈ P.support, m 0 + m 1 = D := by
    intro m hm
    have h := hP (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa [Fin.sum_univ_two] using h
  calc P.support.card ≤ (Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m 0) ?_ ?_
        · intro m hm
          have := aux_sym_8921 m hm
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro m hm m' hm' h
          have h1 := aux_sym_8921 m hm
          have h2 := aux_sym_8921 m' hm'
          simp only at h
          ext i
          fin_cases i <;> simp <;> omega
    _ = D + 1 := Finset.card_range _

theorem mvpoly_eval_eq_of_ring_hom_lem_14 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (P : MvPolynomial (Fin 2) R)
    (x z : R) : φ (MvPolynomial.eval ![x, z] P) = MvPolynomial.eval ![φ x, φ z] (MvPolynomial.map φ P) := by
  have h : (φ ∘ ![x, z]) = ![φ x, φ z] := by
    funext i
    fin_cases i <;> rfl
  rw [MvPolynomial.eval_map]
  show φ (MvPolynomial.eval₂ (RingHom.id R) ![x, z] P) = _
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id, h]

theorem mvpoly_coeff_eq_lem_19 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (i : ℕ) :
    (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm]
  congr 1
  rw [map_add (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R), map_natCast, map_one]

theorem mvpoly_of_ring_hom_lem_5 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : AuxNs6769 a N G) (φ : R →+* S) :
    AuxNs6769 a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.hom i hi).map φ

theorem coeff_lem_78 {K : Type} [Field K] {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G)
    (i : ℕ) : ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [mvpoly_coeff_eq_lem_19]
  by_cases hi : i + 1 ≤ N
  · have he : a * (N - 1) - a * i = 0 + a * (N - (i + 1)) := by
      rw [← mul_tsub, zero_add]
      congr 1
      omega
    rw [he]
    exact (MvPolynomial.isHomogeneous_C _ _).mul (hG.hom (i + 1) hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem coeff_eq_zero_lem_4 {K : Type} [Field K] {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G)
    (i : ℕ) (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have h := Nat.lt_of_mul_lt_mul_left hi
  rw [mvpoly_coeff_eq_lem_19, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]

variable {F : Type} [Field F] [NumberField F]

theorem of_mvpoly_lem_39 {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : AuxNs6769 a N G) : (mvpolyNormDef_2 G (derivative G)).IsHomogeneous (N * (a * (N - 1))) := by
  have hF : AuxNs781 a N (numberFieldMvpolyAlgHomDef_10 G) := by
    have h := mvpoly_of_ring_hom_lem_5 hG (algebraMap (𝓞 F) F)
    exact ⟨h.monic, h.deg, h.hom⟩
  have hres := of_coeff_lem_3 hF (coeff_lem_78 hF) (coeff_eq_zero_lem_4 hF)
  have aux_sym_5060 : aux_sym_81 (numberFieldMvpolyAlgHomDef_10 G) (derivative (numberFieldMvpolyAlgHomDef_10 G)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) (mvpolyNormDef_2 G (derivative G)) := by
    rw [aux_lem_6817 _ _ _ G _ hG.monic, Polynomial.derivative_map]
    rfl
  rw [aux_sym_5060] at hres
  intro m hm
  apply hres
  rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)]

theorem log_coeff_le_of_mvpoly_lem_8 {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hG : AuxNs6769 a N G) (hs : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative G).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  rw [mvpoly_coeff_eq_lem_19, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have hc : ((((i : 𝓞 F) + 1) * (G.coeff (i + 1)).coeff m : 𝓞 F) : F) =
        (((i + 1 : ℕ) : ℤ) : F) * (((G.coeff (i + 1)).coeff m : 𝓞 F) : F) := by
      push_cast
      rfl
    have hk : house ((((i + 1 : ℕ) : ℤ) : F)) = (i : ℝ) + 1 := by
      rw [house_intCast]
      push_cast
      exact abs_of_nonneg (by positivity)
    have h1 := house_mul_le ((((i + 1 : ℕ) : ℤ) : F)) (((G.coeff (i + 1)).coeff m : 𝓞 F) : F)
    rw [hk] at h1
    have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hmax : max 1 (house ((((i + 1 : ℕ) : ℤ) : F) * (((G.coeff (i + 1)).coeff m : 𝓞 F) : F))) ≤
        ((i : ℝ) + 1) * max 1 (house (((G.coeff (i + 1)).coeff m : 𝓞 F) : F)) :=
      max_le (one_le_mul_of_one_le_of_one_le hi1 (le_max_left _ _))
        (h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
    have aux_sym_5417 : Real.log ((i : ℝ) + 1) ≤ N := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (i : ℝ) + 1 by positivity)
      have aux_sym_11024 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      linarith
    rw [hc]
    calc Real.log (max 1 (house ((((i + 1 : ℕ) : ℤ) : F) * (((G.coeff (i + 1)).coeff m : 𝓞 F) : F))))
        ≤ Real.log (((i : ℝ) + 1) * max 1 (house (((G.coeff (i + 1)).coeff m : 𝓞 F) : F))) :=
          Real.log_le_log (by positivity) hmax
      _ = Real.log ((i : ℝ) + 1) + Real.log (max 1 (house (((G.coeff (i + 1)).coeff m : 𝓞 F) : F))) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ Λ + N := by linarith [hs (i + 1) m]
  · have hz : (G.coeff (i + 1)).coeff m = 0 := by
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
      simp
    rw [hz, mul_zero, aux_eq_zero_lem_1736, max_eq_left zero_le_one, Real.log_one]
    positivity

theorem log_coeff_le_of_mvpoly_lem_11 {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hG : AuxNs6769 a N G) (hs : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house (((mvpolyNormDef_2 G (derivative G)).coeff m : 𝓞 F) : F))) ≤
      N * (N + 2) * ((((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) + (Λ + N)) := by
  have h_step_8556 : (derivative G).natDegree ≤ N :=
    (natDegree_derivative_le _).trans (by rw [hG.deg]; omega)
  have h_step_13274 : ∀ i, ((derivative G).coeff i).totalDegree ≤ a * N := by
    intro i
    rw [mvpoly_coeff_eq_lem_19]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hG.mvpoly_coeff_le_lem_12 (i + 1)
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  exact log_coeff_le_of_mvpoly_lem_10 (by positivity) hG h_step_8556 h_step_13274 (fun i m => (hs i m).trans (by linarith))
    (log_coeff_le_of_mvpoly_lem_8 hΛ hG hs) m

theorem mvpoly_log_le_of_coeff_lem_2 {P : MvPolynomial (Fin 2) (𝓞 F)} {D : ℕ} {B L : ℝ}
    (hP : P.IsHomogeneous D) (hB : ∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ B) (g : Fin 2 → 𝓞 F)
    (hg : ∀ i, Real.log (max 1 (house ((g i : 𝓞 F) : F))) ≤ L) :
    Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F))) ≤ Real.log (D + 1) + B + D * L := by
  have aux_sym_4200 : ∀ {y : 𝓞 F} {c : ℝ}, Real.log (max 1 (house (y : F))) ≤ c → house (y : F) ≤ Real.exp c := fun h =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)
  have h_step_12338 : ∀ m ∈ P.support, house (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) ≤
      Real.exp B * Real.exp L ^ D := by
    intro m hm
    have aux_sym_8921 : m 0 + m 1 = D := by
      have h := hP (MvPolynomial.mem_support_iff.1 hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
      simpa [Fin.sum_univ_two] using h
    have h_step_14704 : ∀ i, house ((g i : 𝓞 F) : F) ≤ Real.exp L := fun i => aux_sym_4200 (hg i)
    have hcoe : (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) =
        ((P.coeff m : 𝓞 F) : F) * (((g 0 : 𝓞 F) : F) ^ m 0 * ((g 1 : 𝓞 F) : F) ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [hcoe, ← aux_sym_8921, pow_add]
    refine (house_mul_le _ _).trans (mul_le_mul (aux_sym_4200 (hB m)) ((house_mul_le _ _).trans ?_) (house_nonneg _)
      (Real.exp_pos _).le)
    rw [house_pow, house_pow]
    exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (h_step_14704 0) _) (pow_le_pow_left₀ (house_nonneg _) (h_step_14704 1) _)
      (pow_nonneg (house_nonneg _) _) (pow_nonneg (Real.exp_pos _).le _)
  have hsum : house ((MvPolynomial.eval g P : 𝓞 F) : F) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    have hc : ((MvPolynomial.eval g P : 𝓞 F) : F) =
        ∑ m ∈ P.support, (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) := by
      rw [MvPolynomial.eval_eq']
      push_cast
      rfl
    rw [hc]
    unfold house
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum h_step_12338).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_of_mvpoly_lem_5 hP) (by positivity)
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB 0)
  have h_step_14704 : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans (hg 0)
  have hpos : (1 : ℝ) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    have h1 : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    exact one_le_mul_of_one_le_of_one_le h1
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB0) (one_le_pow₀ (Real.one_le_exp h_step_14704)))
  calc Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F)))
      ≤ Real.log ((D + 1) * (Real.exp B * Real.exp L ^ D)) := Real.log_le_log (by positivity) (max_le hpos hsum)
    _ = Real.log (D + 1) + B + D * L := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_pow, Real.log_exp]
      ring

theorem log_le_lem_584 (x y : 𝓞 F) :
    Real.log (max 1 (house ((x * y : 𝓞 F) : F))) ≤
      Real.log (max 1 (house (x : F))) + Real.log (max 1 (house (y : F))) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (aux_le_lem_9513 x y).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (aux_le_lem_3442 y)
      (by positivity))

end aux_sym_5167.aux_sym_10058
