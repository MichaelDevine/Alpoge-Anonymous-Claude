import Proofs.WittVector.WittNumberFieldPlace4
import Proofs.MvPolynomial.MvpolyPolyMatrixIff
import Proofs.NumberField.NumberFieldMvpolyMatrix6

noncomputable section
namespace aux_sym_5167.D
open NumberField Polynomial aux_sym_4249
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

def auxDef_10293 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (1 + 4 * (N * (a * (N - 1))) + 2 * (cr a N d * (N + 1)))

section Lemmas

variable {F : Type} [Field F] [NumberField F]

private theorem card_le_lem_406 {R : Type} [CommSemiring R] {P : MvPolynomial (Fin 2) R} {D : ℕ}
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

private theorem ne_zero_of_witt_ring_hom_lem {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)) (u : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) : aux_decl_983 (σ u) ≠ 0 := by
  intro h0
  apply hp
  obtain ⟨v, aux_sym_6589⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {u}))
  have h1 : (((Ideal.absNorm (Ideal.span {u}) : ℕ)) : aux_sym_7932 p) = 0 := by
    have := congrArg (aux_decl_983.comp σ) aux_sym_6589
    rw [map_mul, map_natCast] at this
    rw [← this]
    simp [h0]
  rw [Ideal.absNorm_span_singleton, CharP.cast_eq_zero_iff (aux_sym_7932 p) p] at h1
  exact Int.natCast_dvd.2 h1

private theorem mvpoly_eval_eq_of_ring_hom_lem_17 {R S σ : Type} [CommRing R] [CommRing S] (φ : R →+* S) (g : σ → R)
    (P : MvPolynomial σ R) : φ (MvPolynomial.eval g P) = MvPolynomial.eval (φ ∘ g) (MvPolynomial.map φ P) := by
  rw [MvPolynomial.eval_map]
  show φ (MvPolynomial.eval₂ (RingHom.id R) g P) = _
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]

private theorem mvpoly_eval_eq_of_ring_hom_lem_6 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (P : MvPolynomial (Fin 2) R)
    (x z : R) : φ (MvPolynomial.eval ![x, z] P) = MvPolynomial.eval ![φ x, φ z] (MvPolynomial.map φ P) := by
  have h : (φ ∘ ![x, z]) = ![φ x, φ z] := by
    funext i
    fin_cases i <;> rfl
  rw [mvpoly_eval_eq_of_ring_hom_lem_17, h]

private theorem mvpoly_coeff_eq_lem_69 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (i : ℕ) :
    (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm]
  congr 1
  rw [map_add (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R), map_natCast, map_one]

private theorem mvpoly_of_ring_hom_lem_9 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : AuxNs6769 a N G) (φ : R →+* S) :
    AuxNs6769 a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.hom i hi).map φ

private theorem aux_lem_14912 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : (MvPolynomial (Fin 2) R)[X])
    (m0 : R) (q : Fin 2) : aux_sym_7793 (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (aux_sym_7793 G m0 q) := by
  fin_cases q
  · simp only [aux_sym_7793, auxDef_1973, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    exact RingHom.ext fun u => (MvPolynomial.map_rename φ _ u).symm
  · simp [aux_sym_7793]

private theorem coeff_lem_31 {K : Type} [Field K] {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G)
    (i : ℕ) : ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [mvpoly_coeff_eq_lem_69]
  by_cases hi : i + 1 ≤ N
  · have he : a * (N - 1) - a * i = 0 + a * (N - (i + 1)) := by
      rw [← mul_tsub, zero_add]
      congr 1
      omega
    rw [he]
    exact (MvPolynomial.isHomogeneous_C _ _).mul (hG.hom (i + 1) hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem coeff_eq_zero_lem_60 {K : Type} [Field K] {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G)
    (i : ℕ) (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have h := Nat.lt_of_mul_lt_mul_left hi
  rw [mvpoly_coeff_eq_lem_69, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]

private theorem of_mvpoly_lem_275 (hr : mvpolyPolyRingHomDef_10) {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : AuxNs6769 a N G) : (mvpolyNormDef_2 G (derivative G)).IsHomogeneous (N * (a * (N - 1))) := by
  have hF : AuxNs781 a N (numberFieldMvpolyAlgHomDef_10 G) := by
    have h := mvpoly_of_ring_hom_lem_9 hG (algebraMap (𝓞 F) F)
    exact ⟨h.monic, h.deg, h.hom⟩
  have hres := of_coeff_lem_3 hF (coeff_lem_31 hF) (coeff_eq_zero_lem_60 hF)
  have aux_sym_5060 : aux_sym_81 (numberFieldMvpolyAlgHomDef_10 G) (derivative (numberFieldMvpolyAlgHomDef_10 G)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) (mvpolyNormDef_2 G (derivative G)) := by
    rw [hr _ _ _ G _ hG.monic, Polynomial.derivative_map]
    rfl
  rw [aux_sym_5060] at hres
  intro m hm
  apply hres
  rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)]

private theorem mvpoly_log_le_of_coeff_lem {P : MvPolynomial (Fin 2) (𝓞 F)} {D : ℕ} {B L : ℝ} (hP : P.IsHomogeneous D)
    (hB : ∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ B) (g : Fin 2 → 𝓞 F)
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
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_lem_406 hP) (by positivity)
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

end Lemmas

theorem aux_lem_5756 {cr : ℕ → ℕ → ℕ → ℕ} (hr : mvpolyPolyRingHomDef_10) (hs : numberFieldMvpolyPolyDef_12 cr) : numberFieldDef_182 (auxDef_10293 cr) := by
  intro a N d F _ _ hd aux_sym_5294 m0 z E₃ Λ L hΛ hL aux_sym_3652 h_step_41516 aux_sym_4071 aux_sym_7610 h_step_18726 hz2 hm0 hx0 aux_sym_3145 hxz hrel
  set D := N * (a * (N - 1)) with hD
  set R := mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294) with hR
  have hRh : R.IsHomogeneous D := of_mvpoly_lem_275 hr h_step_41516
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hH : ∀ i m, Real.log (max 1 (house ((((derivative aux_sym_5294).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
    intro i m
    rw [mvpoly_coeff_eq_lem_69, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have hc : ((((i : 𝓞 F) + 1) * (aux_sym_5294.coeff (i + 1)).coeff m : 𝓞 F) : F) =
          (((i + 1 : ℕ) : ℤ) : F) * (((aux_sym_5294.coeff (i + 1)).coeff m : 𝓞 F) : F) := by
        push_cast
        rfl
      have hk : house ((((i + 1 : ℕ) : ℤ) : F)) = (i : ℝ) + 1 := by
        rw [house_intCast]
        push_cast
        exact abs_of_nonneg (by positivity)
      have h1 := house_mul_le ((((i + 1 : ℕ) : ℤ) : F)) (((aux_sym_5294.coeff (i + 1)).coeff m : 𝓞 F) : F)
      rw [hk] at h1
      have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      have hmax : max 1 (house ((((i + 1 : ℕ) : ℤ) : F) * (((aux_sym_5294.coeff (i + 1)).coeff m : 𝓞 F) : F))) ≤
          ((i : ℝ) + 1) * max 1 (house (((aux_sym_5294.coeff (i + 1)).coeff m : 𝓞 F) : F)) :=
        max_le (one_le_mul_of_one_le_of_one_le hi1 (le_max_left _ _))
          (h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
      have aux_sym_5417 : Real.log ((i : ℝ) + 1) ≤ N := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (i : ℝ) + 1 by positivity)
        have aux_sym_11024 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        linarith
      rw [hc]
      calc Real.log (max 1 (house ((((i + 1 : ℕ) : ℤ) : F) * (((aux_sym_5294.coeff (i + 1)).coeff m : 𝓞 F) : F))))
          ≤ Real.log (((i : ℝ) + 1) * max 1 (house (((aux_sym_5294.coeff (i + 1)).coeff m : 𝓞 F) : F))) :=
            Real.log_le_log (by positivity) hmax
        _ = Real.log ((i : ℝ) + 1) + Real.log (max 1 (house (((aux_sym_5294.coeff (i + 1)).coeff m : 𝓞 F) : F))) :=
            Real.log_mul (by positivity) (by positivity)
        _ ≤ Λ + N := by linarith [aux_sym_4071 (i + 1) m]
    · have hz : (aux_sym_5294.coeff (i + 1)).coeff m = 0 := by
        rw [coeff_eq_zero_of_natDegree_lt (by rw [h_step_41516.deg]; omega)]
        simp
      rw [hz, mul_zero]
      have h0 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) ≤ 0 := by
        have := aux_sym_349.aux_lem_18970 (F := F) (c := 0) (by norm_num)
        have h2 : house ((0 : 𝓞 F) : F) = 0 := by
          have := house_intCast (K := F) 0
          simpa using this
        rw [h2, max_eq_left zero_le_one, Real.log_one]
      linarith
  have h_step_8556 : (derivative aux_sym_5294).natDegree ≤ N :=
    (natDegree_derivative_le _).trans (by rw [h_step_41516.deg]; omega)
  have h_step_13274 : ∀ i, ((derivative aux_sym_5294).coeff i).totalDegree ≤ a * N := by
    intro i
    rw [mvpoly_coeff_eq_lem_69]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    by_cases hi : i + 1 ≤ N
    · by_cases h0 : aux_sym_5294.coeff (i + 1) = 0
      · simp [h0]
      · rw [(h_step_41516.hom (i + 1) hi).totalDegree h0]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [h_step_41516.deg]; omega)]
      simp
  have h_step_44942 := hs a N d F hd aux_sym_5294 (derivative aux_sym_5294) (Λ + N) (by positivity) h_step_41516 h_step_8556 h_step_13274
    (fun i m => (aux_sym_4071 i m).trans (by linarith)) hH
  have h_step_14385 : aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294)) = MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (hr _ _ _ aux_sym_5294 _ h_step_41516.monic).symm
  set r1 := MvPolynomial.eval ![0, 1] R with hr1
  set r2 := MvPolynomial.eval ![z 0, z 2] R with aux_sym_4352
  have h_step_29078 : r1 ≠ 0 := by
    intro h
    apply aux_sym_3145
    rw [h_step_14385]
    have := mvpoly_eval_eq_of_ring_hom_lem_6 (algebraMap (𝓞 F) F) R 0 1
    rw [← hr1, h, map_zero, map_one] at this
    exact this.symm
  have h_step_41671 : r2 ≠ 0 := by
    intro h
    apply hxz
    rw [h_step_14385]
    have := mvpoly_eval_eq_of_ring_hom_lem_6 (algebraMap (𝓞 F) F) R (z 0) (z 2)
    rw [← aux_sym_4352, h, map_zero] at this
    exact this.symm
  have h_step_14590 : ∀ u : 𝓞 F, u ≠ 0 → Algebra.norm ℤ u ≠ 0 := fun u hu => Algebra.norm_ne_zero_iff.2 hu
  refine ⟨E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))), ?_,
    dvd_mul_right _ _, ?_, ?_⟩
  · exact mul_ne_zero aux_sym_3652 (mul_ne_zero (h_step_14590 _ hx0) (mul_ne_zero (h_step_14590 _ hm0)
      (mul_ne_zero (h_step_14590 _ h_step_29078) (h_step_14590 _ h_step_41671))))
  ·
    have hnorm : ∀ u : 𝓞 F, aux_sym_17 (Algebra.norm ℤ u) ≤ d * Real.log (max 1 (house (u : F))) := by
      intro u
      have := aux_sym_349.finrank_norm_le_lem u
      rw [hd] at this
      exact this
    have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤ cr a N d * (1 + (Λ + N)) := h_step_44942
    have h_step_16640 : ∀ i, Real.log (max 1 (house (((![0, 1] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ 2 := by
      intro i
      fin_cases i
      · have := aux_sym_349.aux_lem_18970 (F := F) (c := 0) (by norm_num)
        simp only [Int.cast_zero] at this
        exact this
      · have := aux_sym_349.aux_lem_18970 (F := F) (c := 1) (by norm_num)
        simp only [Int.cast_one] at this
        exact this
    have h_step_31552 : ∀ i, Real.log (max 1 (house (((![z 0, z 2] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ L := by
      intro i
      fin_cases i
      · exact h_step_18726
      · exact hz2
    have e1 := hnorm (z 0)
    have e2 := hnorm m0
    have aux_sym_7858 := hnorm r1
    have aux_sym_755 := hnorm r2
    have aux_sym_2616 := mvpoly_log_le_of_coeff_lem hRh hB ![0, 1] h_step_16640
    have aux_sym_9157 := mvpoly_log_le_of_coeff_lem hRh hB ![z 0, z 2] h_step_31552
    have h_step_41001 : Real.log ((D : ℝ) + 1) ≤ D := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (D : ℝ) + 1 by positivity)
      linarith
    have h_step_19628 : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        rw [hD]
        calc N * (a * (N - 1)) ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hc0 : (0 : ℝ) ≤ cr a N d := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have g1 : (d : ℝ) * Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ d * L := mul_le_mul_of_nonneg_left h_step_18726 aux_sym_6653
    have g2 : (d : ℝ) * Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ d * Λ := mul_le_mul_of_nonneg_left aux_sym_7610 aux_sym_6653
    have aux_sym_8244 : (d : ℝ) * Real.log (max 1 (house ((r1 : 𝓞 F) : F))) ≤
        d * (D + 2 * cr a N d * (1 + (Λ + N)) / 2 + D * 2) := by
      refine mul_le_mul_of_nonneg_left (aux_sym_2616.trans ?_) aux_sym_6653
      linarith
    have aux_sym_10718 : (d : ℝ) * Real.log (max 1 (house ((r2 : 𝓞 F) : F))) ≤
        d * (D + cr a N d * (1 + (Λ + N)) + D * L) := by
      refine mul_le_mul_of_nonneg_left (aux_sym_9157.trans ?_) aux_sym_6653
      linarith
    have s1 : (d : ℝ) * (D * L) ≤ d * (a * N ^ 2 * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_19628 hL) aux_sym_6653
    have s2 : (d : ℝ) * (cr a N d * (1 + (Λ + N))) ≤ d * (cr a N d * ((N + 1) * (1 + Λ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) aux_sym_6653
      nlinarith
    have hsplit : aux_sym_17 (E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)))) ≤
        aux_sym_17 E₃ + (aux_sym_17 (Algebra.norm ℤ (z 0)) + (aux_sym_17 (Algebra.norm ℤ m0) + (aux_sym_17 (Algebra.norm ℤ r1) +
          aux_sym_17 (Algebra.norm ℤ r2)))) := by
      have aux_sym_5336 := aux_sym_349.aux_le_lem_3195 E₃ (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)))
      have aux_sym_5555 := aux_sym_349.aux_le_lem_3195 (Algebra.norm ℤ (z 0)) (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))
      have aux_sym_3657 := aux_sym_349.aux_le_lem_3195 (Algebra.norm ℤ m0) (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)
      have aux_sym_9236 := aux_sym_349.aux_le_lem_3195 (Algebra.norm ℤ r1) (Algebra.norm ℤ r2)
      linarith
    have h_step_21260 : ((auxDef_10293 cr a N d : ℕ) : ℝ) = d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) := by
      have h : auxDef_10293 cr a N d = d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) := rfl
      rw [h]
      push_cast
      ring
    rw [h_step_21260]
    have t1 : 0 ≤ (d : ℝ) * D * Λ := mul_nonneg (mul_nonneg aux_sym_6653 hD0) hΛ
    have t2 : 0 ≤ (d : ℝ) * L := mul_nonneg aux_sym_6653 hL
    have hsum := add_le_add (e1.trans g1) (add_le_add (e2.trans g2) (add_le_add (aux_sym_7858.trans aux_sym_8244) (aux_sym_755.trans aux_sym_10718)))
    have hfin : (d : ℝ) * L + ((d : ℝ) * Λ + ((d : ℝ) * (D + 2 * cr a N d * (1 + (Λ + N)) / 2 + D * 2) +
        (d : ℝ) * (D + cr a N d * (1 + (Λ + N)) + D * L))) ≤
        d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) * (1 + Λ) + 2 * d * (a * N ^ 2 + 1) * L := by
      nlinarith [t1, t2, s1, s2, aux_sym_6653]
    linarith [hsplit, hsum, hfin]
  · intro p _ σ h_step_43532
    haveI : Nontrivial (WittVector p (aux_sym_7932 p)) := (aux_decl_983 : WittVector p (aux_sym_7932 p) →+* aux_sym_7932 p).domain_nontrivial
    have hnd : ∀ u : 𝓞 F, Algebra.norm ℤ u ∣
        E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))) →
        aux_decl_983 (σ u) ≠ 0 :=
      fun u hu => ne_zero_of_witt_ring_hom_lem σ u fun h => h_step_43532 (h.trans hu)
    have h_step_23599 : aux_sym_81 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (derivative (wittNumberFieldMvpolyDef_8 σ aux_sym_5294)) = MvPolynomial.map (aux_decl_983.comp σ) R := by
      have he : wittNumberFieldMvpolyDef_8 σ aux_sym_5294 = aux_sym_5294.map (MvPolynomial.map (aux_decl_983.comp σ)) := by
        rw [wittNumberFieldMvpolyDef_8, Polynomial.map_map]
        congr 1
        ext <;> simp
      rw [he, Polynomial.derivative_map]
      exact (hr _ _ _ aux_sym_5294 _ h_step_41516.monic).symm
    refine ⟨mvpoly_of_ring_hom_lem_9 h_step_41516 σ, ?_, ?_, hnd _ ?_, hnd _ ?_, fun q => ?_⟩
    · rw [h_step_23599]
      have := mvpoly_eval_eq_of_ring_hom_lem_6 (aux_decl_983.comp σ) R 0 1
      rw [map_zero, map_one] at this
      rw [← this]
      exact hnd r1 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_right _ _) _) _) _)
    · rw [h_step_23599]
      intro h
      exact hnd r2 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_left _ _) _) _) _) ((mvpoly_eval_eq_of_ring_hom_lem_6 (aux_decl_983.comp σ) R (z 0) (z 2)).trans h)
    · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
    · rw [aux_lem_14912]
      have := mvpoly_eval_eq_of_ring_hom_lem_17 σ z (aux_sym_7793 aux_sym_5294 m0 q)
      rw [hrel q, map_zero] at this
      exact this.symm

end aux_sym_5167.D
