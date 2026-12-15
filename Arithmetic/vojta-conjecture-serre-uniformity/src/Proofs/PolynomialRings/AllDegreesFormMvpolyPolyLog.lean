import Proofs.PolynomialRings.AllDegreesFormMvpolyPolySupp
import Proofs.CombinatoricsGraph.CombinatoricsGraphShiftNShiftInfPlaceFinrank

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Polynomial Arithmetic2.D Arithmetic2.D.CoreArithmeticNs160 Arithmetic2.D.ConvexMeasureNs2232

variable {F : Type} [Field F] [NumberField F]

theorem mvpoly_poly_log_height_eq_zero_lem {a N : ℕ} {G : (ArtinGaloisNs1316 F)[X]} {α β : F} {lam : ArtinGaloisNs1316 F} (hD : Data2 a N G α β lam)
    {m : 𝓞 F} (hm0 : m ≠ 0) {B ℓ : ℝ} (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ) (h_abs_le_hyp_60 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 m ≤ B)
    (h_tendsto_hyp_40 : ∀ i e, ∃ y : 𝓞 F, (y : F) = m * (G.coeff i).coeff e ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y ≤ B)
    (h_exists_hyp_310 : ∀ e, ∃ y : 𝓞 F, (y : F) = m * lam.coeff e ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y ≤ B)
    (h_step_hyp_14290 : ∃ y : 𝓞 F, (y : F) = m * α ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y ≤ B)
    (h_step_hyp_11832 : ∃ y : 𝓞 F, (y : F) = m * β ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y ≤ B)
    (j : ℕ) (hj : Real.log (1 + j) ≤ ℓ) :
    ∃ (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_mvpoly_poly_hyp_52 : MvPolynomial (Fin 2) (𝓞 F)),
      wittMvpolyPolyDef_48 ArtinGaloisNs1534 = G.map (mvpolyPolyDef_1044 (m : F) (j : F) : ArtinGaloisNs1316 F →+* ArtinGaloisNs1316 F) ∧
      PolynomialRingsBoxNs2 a N ArtinGaloisNs1534 ∧ Data2 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (α₁ : F) (β₁ : F) (h_mvpoly_poly_hyp_52.map (algebraMap (𝓞 F) F)) ∧
      (∀ i e, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((ArtinGaloisNs1534.coeff i).coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ)) ∧
      (∀ i e, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (((derivative ArtinGaloisNs1534).coeff i).coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ) + N) ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 α₁ ≤ (a + 1) * (N + 1) * (1 + B + ℓ) ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 β₁ ≤ (a + 1) * (N + 1) * (1 + B + ℓ) ∧
      ∀ e, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (h_mvpoly_poly_hyp_52.coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ) := by
  classical
  set R := (algebraMap (𝓞 F) F).range with h_eq_hyp_7114
  set M : ℝ := (a + 1) * (N + 1) * (1 + B + ℓ) with h_step_hyp_22732
  have ha := hD.a1
  have hN := hD.N2
  have polynomial_rings_exists_lem_126 : (m : F) ≠ 0 := by exact_mod_cast hm0
  have h_log_hyp_542 : Real.log (max 1 (house (m : F))) ≤ B := h_abs_le_hyp_60
  have h_has_deriv_hyp_10 : ∀ i e, Real.log (max 1 (house ((m : F) * (G.coeff i).coeff e))) ≤ B := fun i e => by
    obtain ⟨y, hy, hl⟩ := h_tendsto_hyp_40 i e
    rw [← hy]
    exact hl
  have h_log_hyp_430 : ∀ e, Real.log (max 1 (house ((m : F) * lam.coeff e))) ≤ B := fun e => by
    obtain ⟨y, hy, hl⟩ := h_exists_hyp_310 e
    rw [← hy]
    exact hl
  have h_mem_hyp_1506 : ∀ i e, (m : F) * (G.coeff i).coeff e ∈ R := fun i e => by
    obtain ⟨y, hy, -⟩ := h_tendsto_hyp_40 i e
    exact ⟨y, hy⟩
  have h_step_hyp_8482 : ∀ e, (m : F) * lam.coeff e ∈ R := fun e => by
    obtain ⟨y, hy, -⟩ := h_exists_hyp_310 e
    exact ⟨y, hy⟩
  obtain ⟨h_step_hyp_43820, h_step_hyp_55800, h_log_height_le_hyp_8⟩ := h_step_hyp_14290
  obtain ⟨h_step_hyp_49274, h_eq_hyp_9130, h_step_hyp_15570⟩ := h_step_hyp_11832
  have hR1 : (1 : ℝ) ≤ (a + 1) * (N + 1) := by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a),
    (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h_card_le_hyp_130 : 1 + B + ℓ ≤ M := by rw [h_step_hyp_22732]; nlinarith
  have prop_fld_1538 : 0 ≤ M := by linarith
  have hcz : ∀ e, (0 : ArtinGaloisNs1316 F).coeff e = 0 := fun e => by simp
  have h_step_hyp_31008 : ∀ e, (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff e = 0 := fun e => by simp
  have h_log_le_hyp_542 : G.coeff N = 1 := by
    have := hD.form.monic.coeff_natDegree
    rwa [hD.form.deg] at this
  have h_step_hyp_45194 : ∀ i, (G.map (mvpolyPolyDef_1044 (m : F) (j : F) : ArtinGaloisNs1316 F →+* ArtinGaloisNs1316 F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    intro i
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | hi | hi
    · have h := mvpoly_poly_mem_of_supp_coeff_lem_2 (G.coeff i) m j 0 (fun e _ => h_mem_hyp_1506 i e) (fun e he => by
        have hw := hD.form.hom i hi.le (MvPolynomial.mem_support_iff.1 he)
        rw [polynomial_rings_eq_zero_lem_390] at hw
        have hk : 1 ≤ e 0 + e 1 := by
          rw [hw]
          exact Nat.mul_pos (by omega) (by omega)
        omega)
      rwa [pow_zero, map_one, one_mul] at h
    · rw [hi, h_log_le_hyp_542, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero]
      exact Subring.zero_mem _
  obtain ⟨ArtinGaloisNs1534, h_step_hyp_31806⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (h_step_hyp_45194 i))
  have h_step_hyp_24648 : wittMvpolyPolyDef_48 ArtinGaloisNs1534 = G.map (mvpolyPolyDef_1044 (m : F) (j : F) : ArtinGaloisNs1316 F →+* ArtinGaloisNs1316 F) := h_step_hyp_31806
  obtain ⟨h_mvpoly_poly_hyp_52, h_log_le_hyp_68⟩ := RingHom.mem_range.1
    (mvpoly_poly_mem_of_supp_coeff_lem_2 lam m j 2 (fun e _ => h_step_hyp_8482 e) (fun e _ => by omega))
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem ⟨h_step_hyp_43820, h_step_hyp_55800⟩ (R.mul_mem (natCast_mem R j) ⟨h_step_hyp_49274, h_eq_hyp_9130⟩))
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have h_step_hyp_12456 : Data2 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (α₁ : F) (h_step_hyp_49274 : F) (h_mvpoly_poly_hyp_52.map (algebraMap (𝓞 F) F)) := by
    rw [h_step_hyp_24648, h_log_le_hyp_68, hα₁', h_eq_hyp_9130]
    exact mvpoly_poly_prop_lem_300 hD polynomial_rings_exists_lem_126 (j : F)
  have h_step_hyp_46990 : PolynomialRingsBoxNs2 a N ArtinGaloisNs1534 := polynomial_rings_prop_of_mvpoly_poly_lem_60 RingOfIntegers.coe_injective (PolynomialRingsNs232.mvpoly_poly_deriv_eq_lem_242 h_step_hyp_12456.form)
  have h_step_hyp_23650 : ∀ i e, (((ArtinGaloisNs1534.coeff i).coeff e : 𝓞 F) : F) =
      ((G.map (mvpolyPolyDef_1044 (m : F) (j : F) : ArtinGaloisNs1316 F →+* ArtinGaloisNs1316 F)).coeff i).coeff e := by
    intro i e
    rw [← h_step_hyp_24648, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have h_eq_hyp_696 : ∀ i e, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((ArtinGaloisNs1534.coeff i).coeff e) ≤ M := by
    intro i e
    unfold Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2
    rw [h_step_hyp_23650, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have hn1 : 1 ≤ a * (N - i) + 0 := by
        have h1 : 1 ≤ N - i := by omega
        have h2 := Nat.mul_le_mul ha h1
        omega
      have h := mvpoly_poly_le_of_coeff_lem (hD.form.hom i hi.le) (m : F) j 0 hn1 hB hℓ h_log_hyp_542
        (h_has_deriv_hyp_10 i) hj e
      rw [pow_zero, map_one, one_mul] at h
      refine h.trans ?_
      have hn : ((a * (N - i) : ℕ) : ℝ) ≤ (a + 1) * (N + 1) := by
        have : a * (N - i) ≤ (a + 1) * (N + 1) :=
          Nat.mul_le_mul (Nat.le_succ a) ((Nat.sub_le N i).trans (Nat.le_succ N))
        exact_mod_cast this
      have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ ((a * (N - i) : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at hn core_arithmetic_le_lem_1142 ⊢
      rw [h_step_hyp_22732]
      nlinarith
    · have hle : house (((mvpolyPolyDef_1044 (m : F) (j : F)) (G.coeff i)).coeff e) ≤ 1 := by
        rcases hi.lt_or_eq with hi | hi
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero, hcz,
            witt_subspace_eq_zero_lem_18]
          exact zero_le_one
        · rw [← hi, h_log_le_hyp_542, map_one, MvPolynomial.coeff_one]
          split_ifs
          · rw [witt_subspace_le_lem_220]
          · rw [witt_subspace_eq_zero_lem_18]
            exact zero_le_one
      rw [log_eq_zero_lem_6 hle]
      exact prop_fld_1538
  have h_log_hyp_290 : ∀ e, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (h_mvpoly_poly_hyp_52.coeff e) ≤ M := by
    intro e
    unfold Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2
    have hce : ((h_mvpoly_poly_hyp_52.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * mvpolyPolyDef_1044 (m : F) (j : F) lam).coeff e := by
      rw [← h_log_le_hyp_68, MvPolynomial.coeff_map]
    rw [hce]
    have h := mvpoly_poly_le_of_coeff_lem hD.val_fld_4140 (m : F) j 2 (by omega) hB hℓ h_log_hyp_542 h_log_hyp_430 hj e
    refine h.trans ?_
    have e1 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub ha]; simp
    rw [e1]
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have h2 : (a : ℝ) - 1 + (a - 1 + 2) * B + (a - 1) * ℓ ≤ (a + 1) * (1 + B + ℓ) := by nlinarith
    have h3 : (a + 1 : ℝ) * (1 + B + ℓ) ≤ M := by
      rw [h_step_hyp_22732]
      have : (0 : ℝ) ≤ (a + 1) * N * (1 + B + ℓ) := by positivity
      nlinarith
    push_cast
    linarith
  have h_step_hyp_14310 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 α₁ ≤ M := by
    unfold Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (ℓ + B) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring, ← h_step_hyp_55800, ← h_eq_hyp_9130]
      calc house ((h_step_hyp_43820 : F) + (j : F) * (h_step_hyp_49274 : F)) ≤ house (h_step_hyp_43820 : F) + house (j : F) * house (h_step_hyp_49274 : F) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ Real.exp B + j * Real.exp B := by
            rw [combinatorics_graph_eq_lem_4902]
            exact add_le_add (exp_le_of_log_lem_26 h_log_height_le_hyp_8) (mul_le_mul_of_nonneg_left (exp_le_of_log_lem_26 h_step_hyp_15570)
              (Nat.cast_nonneg _))
        _ = (1 + j) * Real.exp B := by ring
        _ ≤ Real.exp ℓ * Real.exp B :=
            mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp (by positivity)).1 hj) (Real.exp_pos _).le
        _ = Real.exp (ℓ + B) := (Real.exp_add _ _).symm
    refine (log_le_of_exp_lem_52 (by positivity) h).trans ?_
    linarith
  have h_log_hyp_264 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 h_step_hyp_49274 ≤ M := by linarith
  have h_step_hyp_52604 : ∀ i e, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (((derivative ArtinGaloisNs1534).coeff i).coeff e) ≤ M + N := by
    intro i e
    unfold Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2
    have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    rw [mvpoly_poly_deriv_eq_lem_280, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have h1 : house (((((i : 𝓞 F) + 1) * (ArtinGaloisNs1534.coeff (i + 1)).coeff e : 𝓞 F) : F)) ≤ Real.exp (M + N) := by
        have e1 : ((((i : 𝓞 F) + 1) * (ArtinGaloisNs1534.coeff (i + 1)).coeff e : 𝓞 F) : F) =
            ((i + 1 : ℕ) : F) * (((ArtinGaloisNs1534.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
          push_cast
          ring
        rw [e1]
        refine (house_mul_le _ _).trans ?_
        rw [combinatorics_graph_eq_lem_4902, Real.exp_add, mul_comm (Real.exp M)]
        refine mul_le_mul ?_ (exp_le_of_log_lem_26 (h_eq_hyp_696 (i + 1) e)) (house_nonneg _) (Real.exp_pos _).le
        calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
          _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
      exact log_le_of_exp_lem_52 (by positivity) h1
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [h_step_hyp_46990.deg]; omega), h_step_hyp_31008, mul_zero]
      have h0 : house (((0 : 𝓞 F) : F)) = 0 := by
        rw [show ((0 : 𝓞 F) : F) = 0 by norm_cast, witt_subspace_eq_zero_lem_18]
      rw [h0, max_eq_left zero_le_one, Real.log_one]
      positivity
  exact ⟨ArtinGaloisNs1534, α₁, h_step_hyp_49274, h_mvpoly_poly_hyp_52, h_step_hyp_24648, h_step_hyp_46990, h_step_hyp_12456, h_eq_hyp_696, h_step_hyp_52604, h_step_hyp_14310, h_log_hyp_264, h_log_hyp_290⟩

end Arithmetic2.AllDegreesForm
