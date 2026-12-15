import Proofs.ArtinGalois.SharpFormLogPrimeEq
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe
import Proofs.AbelianHeights.PolynomialRingsNs1220LogLogHeight

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial NumberField Module Height Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.CompleteVarieties
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)

private theorem val_le_lem_160 {K : Type} [Field K] (O : ValuationSubring K) {c : K}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

private theorem abelian_heights_eq_lem_2794 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) {x : K}
    (hx : x ∈ z.A) (m : ℕ) : z.val (x ^ m) = z.val x ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, tensor_liouville_eq_zero_lem_2]
  | succ k ih => rw [pow_succ, artin_galois_mem_lem_24 z (pow_mem hx k) hx, ih, pow_succ]

private theorem abelian_heights_eq_lem_468 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) {x : K}
    (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ ∧ z.val x ≠ 0 := by
  have h : z.val x * z.val x⁻¹ = 1 := by rw [← artin_galois_mem_lem_24 z hx hx', mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

private theorem witt_subspace_le_lem_860 {F : Type} [Field F] [NumberField F] (hl : WittSubspaceNs188)
    (w : Place F) {N N' : ℕ+} (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨-, h2, -⟩ := hl F
  rw [(h2 w N k).2.1]
  have h1 := (h2 w N k).1
  have hk := (h2 w k N).1
  nlinarith

private theorem abelian_heights_dvd_lem_68 (N : ℕ+) {S S' : ℕ} (h : S ≤ S') : IsLogPrimeEqPred N S ∣ IsLogPrimeEqPred N S' := by
  unfold IsLogPrimeEqPred
  have h1 : factorial_2 (2 ^ S) ∣ factorial_2 (2 ^ S') :=
    PNat.dvd_iff.2 (Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by norm_num) h))
  exact (pow_dvd_pow_of_dvd (mul_dvd_mul_left N h1) S).trans (pow_dvd_pow _ h)

private theorem abelian_heights_prop_lem_288 {F : Type} [Field F] (𝒢 : Germ F) {a X L L' k k' : ℕ}
    (h : 𝒢.SchemesCurvesNs180 a X L k) (hL : L ≤ L') (hle : L' + sumDef_256 a k' ≤ L + sumDef_256 a k) :
    𝒢.SchemesCurvesNs180 a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs => h.2.2.2 H hH
    (core_arithmetic_le_lem_6308 (by have := h.2.2.1; omega) le_rfl (polynomial_rings_le_lem_1326 hle) hs)⟩

private theorem abelian_heights_le_lem_862 (L : ℕ) : L < size L :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private theorem abelian_heights_prop_lem_246 (hl : WittSubspaceNs188) (h_step_hyp_4060 : MvpolyPolySumStruct8) (hT : ValStruct60)
    {F : Type} [Field F] [NumberField F] (𝒢 : Germ F) {a L s m : ℕ} {t : Fin s → 𝒢.K}
    {f σ : 𝒢.K} (hP : 𝒢.SchemesCurvesNs180 a 2 L 3) (hs : s < a) (matrix_linear_mem_lem_2736 : m ≤ a) (ht : ∀ j, 𝒢.MatrixLinearNs2330 2 L (t j))
    (hf : 𝒢.MatrixLinearNs2330 2 L f) (hσ : 𝒢.MatrixLinearNs2330 2 L σ)
    (h_step_hyp_7254 : ∀ O : ValuationSubring 𝒢.K, SchemesCurvesSchemeNs O t → σ * f ^ m ∈ O) (w : Place F) (N : ℕ+)
    (hw : ∀ j, w.norm (𝒢.z.val (t j)) ≤ w.bound N) :
    w.norm (𝒢.z.val σ * 𝒢.z.val f ^ m) ≤ w.bound (IsLogPrimeEqPred N (size (L + sumDef_256 a 5))) := by
  classical
  obtain ⟨hN, hB, -⟩ := hl F
  have ha : 0 < a := by omega
  have h_lt_hyp_154 : a ≤ L := hP.2.1
  have hsa : 𝒢.s ≤ a := hP.1
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 m
  have hd : (d.sum fun _ e => e) = m + 1 := by
    simp only [d]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    omega
  have h_step_hyp_47216 : ConvexMeasurePermNs 2 (size L) (monomial d (1 : ℤ)) := by
    refine ⟨?_, ?_⟩
    · rw [totalDegree_monomial d one_ne_zero, hd]
      have := abelian_heights_le_lem_862 L
      omega
    · simp only [mvpolyPolySuppDef_48, support_monomial, one_ne_zero, ite_false, Finset.sum_singleton,
        coeff_monomial, ite_true, Int.natAbs_one]
      exact Nat.one_le_two_pow
  have hden : aeval ![σ, f] (monomial d (1 : ℤ)) = σ * f ^ m := by
    simp [d, aeval_monomial, Finsupp.prod_add_index', pow_add, Finsupp.prod_single_index]
  have hb : 𝒢.MatrixLinearNs2330 2 (L + sumDef_256 a 1) (σ * f ^ m) := by
    have h := (h_step_hyp_4060 F 𝒢 a 2 L).2.2.2.1 (Fin 2) ![σ, f] (monomial d 1) hsa h_lt_hyp_154 le_rfl
      (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
      (fun l => by fin_cases l <;> simpa) h_step_hyp_47216
    rwa [hden] at h
  have zmodDef_48 : 𝒢.z.val (σ * f ^ m) = 𝒢.z.val σ * 𝒢.z.val f ^ m := by
    rw [artin_galois_mem_lem_24 𝒢.z hσ.1 (pow_mem hf.1 m), abelian_heights_eq_lem_2794 𝒢.z hf.1]
  rw [← zmodDef_48]
  by_cases polynomial_rings_eq_lem_496 : σ * f ^ m = 0
  · rw [polynomial_rings_eq_lem_496, artin_galois_eq_zero_lem_6, ((hN w 0 0).2.2.2.1).2 rfl]
    exact zero_le_one.trans (hB w _ 1).1
  have hc1 := abelian_heights_le_lem_298 a 1
  have h_le_hyp_5458 : 2 * sumDef_256 a 1 ≤ sumDef_256 a 2 := mvpoly_poly_le_lem_146 a 1
  have h_le_hyp_9020 : 2 * sumDef_256 a 2 ≤ sumDef_256 a 3 := mvpoly_poly_le_lem_146 a 2
  have h_le_hyp_8732 : 2 * sumDef_256 a 3 ≤ sumDef_256 a 4 := mvpoly_poly_le_lem_146 a 3
  have h_le_hyp_6716 : 2 * sumDef_256 a 4 ≤ sumDef_256 a 5 := mvpoly_poly_le_lem_146 a 4
  have hR1 : 𝒢.SchemesCurvesNs180 a 2 (L + sumDef_256 a 1) 0 := abelian_heights_prop_lem_288 𝒢 hP (by omega) (by rw [polynomial_rings_eq_lem_1754]; omega)
  have h_le_hyp_12640 : 𝒢.MatrixLinearNs2330 2 (L + sumDef_256 a 1 + 1) (σ * f ^ m)⁻¹ :=
    ((h_step_hyp_4060 F 𝒢 a 2 (L + sumDef_256 a 1)).2.2.2.2.1 _ hR1 hb).2
  have h_le_hyp_668 : 𝒢.SchemesCurvesNs180 a 2 (L + sumDef_256 a 1 + 1) 0 :=
    abelian_heights_prop_lem_288 𝒢 hP (by omega) (by rw [polynomial_rings_eq_lem_1754]; omega)
  obtain ⟨-, -, hT'⟩ := hT F (Fin s) (Fin 1) 𝒢 a (L + sumDef_256 a 1 + 1) t (fun _ => (σ * f ^ m)⁻¹) h_le_hyp_668
    (by simp only [Fintype.card_fin]; omega)
    (fun j => 𝒢.polynomial_rings_le_lem_1544 (by norm_num) le_rfl (by omega) (ht j)) (fun _ => h_le_hyp_12640)
    (fun O hO => ⟨0, val_le_lem_160 O (inv_ne_zero polynomial_rings_eq_lem_496)
      (by rw [inv_inv]; exact h_step_hyp_7254 O hO)⟩) w N hw
  obtain ⟨hinv, coeff_ne_zero_of_val_lem⟩ := abelian_heights_eq_lem_468 𝒢.z hb.1 h_le_hyp_12640.1 polynomial_rings_eq_lem_496
  rw [hinv, (hN w _ 0).2.1] at hT'
  have hpos : 0 < w.norm (𝒢.z.val (σ * f ^ m)) :=
    lt_of_le_of_ne (hN w _ 0).2.2.1 fun h => coeff_ne_zero_of_val_lem (((hN w _ 0).2.2.2.1).1 h.symm)
  rw [← div_eq_mul_inv, one_le_div hpos] at hT'
  exact hT'.trans (witt_subspace_le_lem_860 hl w (abelian_heights_dvd_lem_68 N
    (polynomial_rings_le_lem_1326 (show L + sumDef_256 a 1 + 1 + sumDef_256 a 4 ≤ L + sumDef_256 a 5 by omega))))

private theorem poly_deriv_eq_of_mvpoly_lem_8 {σ : Type} (P : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none P) = Polynomial.derivative (optionEquivLeft ℤ σ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [Derivation.leibniz, hp, Polynomial.derivative_mul, optionEquivLeft_X_none,
      optionEquivLeft_X_some] <;> ring

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_666 {σ F : Type} [Field F] (w : σ → F) (y : F)
    (P : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y = aeval (fun o => o.elim y w) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    congr 1
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem log_height_finrank_le_lem_56 (h_step_hyp_4060 : MvpolyPolySumStruct8) (h_step_hyp_33998 : WittSubspaceStruct6) (h_step_hyp_16512 : CombinatoricsGraphNs518)
    {G : ℕ → ℕ} (hR : Lang.AbelianHeightsNs158 G) {F : Type} [Field F] [NumberField F] (𝒢 : Germ F)
    {a L : ℕ} (hP : 𝒢.SchemesCurvesNs180 a 2 L 3) (ha : 0 < a) {σ : Fin (𝒢.s + 1) → 𝒢.K}
    (hσ : ∀ l, 𝒢.MatrixLinearNs2330 2 L (σ l)) (h0 : σ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin 𝒢.s => σ l.succ / σ 0) (i : Fin 𝒢.s) :
    logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      G (size (L + 1 + sumDef_256 a 1 + sumDef_256 a 2)) *
        (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ)) := by
  classical
  set r : Fin 𝒢.s → 𝒢.K := fun l => σ l.succ / σ 0 with h_step_hyp_22344
  have h_lt_hyp_154 : a ≤ L := hP.2.1
  have hsa : 𝒢.s ≤ a := hP.1
  have hc1 := abelian_heights_le_lem_298 a 1
  have h_le_hyp_5458 : 2 * sumDef_256 a 1 ≤ sumDef_256 a 2 := mvpoly_poly_le_lem_146 a 1
  have h_le_hyp_9020 : 2 * sumDef_256 a 2 ≤ sumDef_256 a 3 := mvpoly_poly_le_lem_146 a 2
  have h_step_hyp_14068 : 𝒢.SchemesCurvesNs180 a 2 L 0 := 𝒢.matrix_linear_prop_lem_1478 (by norm_num) hP
  have h_eq_hyp_1090 := (h_step_hyp_4060 F 𝒢 a 2 L).2.2.2.2.1 (σ 0) h_step_hyp_14068 (hσ 0)
  have hr : ∀ l, 𝒢.MatrixLinearNs2330 2 (L + 1 + sumDef_256 a 1) (r l) := fun l => by
    have h := matrix_linear_prop_lem_2382 𝒢 (h_step_hyp_4060 F 𝒢 a 2 (L + 1)).2.2.2.1 hsa ha (by omega) le_rfl
      (𝒢.polynomial_rings_le_lem_1544 (by norm_num) le_rfl (by omega) (hσ l.succ)) h_eq_hyp_1090.2
    simpa [h_step_hyp_22344, div_eq_mul_inv] using h
  have h_le_hyp_13582 : 𝒢.SchemesCurvesNs180 a 2 (L + 1 + sumDef_256 a 1) 2 := abelian_heights_prop_lem_288 𝒢 hP (by omega) (by omega)
  have h_step_hyp_18004 : 𝒢.MatrixLinearNs2330 2 (L + 1 + sumDef_256 a 1) (𝒢.T i) :=
    𝒢.polynomial_rings_le_lem_1544 (by norm_num) le_rfl (by omega) (((h_step_hyp_4060 F 𝒢 a 2 L).2.1 le_rfl).2 i)
  have diff_deriv_eq_lem_12 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (r b) = 0) → d (𝒢.T i) = 0 := by
    intro d hd
    have hli : LinearIndependent 𝒢.K fun b j => 𝒢.D j (r b) := ((h_step_hyp_33998 F 𝒢 (Fin 𝒢.s) r).1).1 hind
    let M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b j => 𝒢.D j (r b)
    have hM : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.1 hli
    have hinj := Matrix.mulVec_injective_iff_isUnit.2 hM
    have hsum := (h_step_hyp_4060 F 𝒢 a 2 L).2.2.1 d
    have core_arithmetic_eq_lem_15176 : M.mulVec (fun j => d (𝒢.T j)) = M.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext b
      have h : d (r b) = ∑ j, d (𝒢.T j) * 𝒢.D j (r b) := by
        have h1 : ⇑(∑ j, d (𝒢.T j) • 𝒢.D j) = ∑ j, ⇑(d (𝒢.T j) • 𝒢.D j) :=
          map_sum Derivation.coeFnAddMonoidHom _ _
        calc d (r b) = (∑ j, d (𝒢.T j) • 𝒢.D j) (r b) := by rw [← hsum]
          _ = ∑ j, d (𝒢.T j) * 𝒢.D j (r b) := by
            rw [h1, Finset.sum_apply]
            simp [Derivation.smul_apply]
      rw [hd b] at h
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
      rw [h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact congrFun (hinj core_arithmetic_eq_lem_15176) i
  obtain ⟨P, hPs, hPe, h_eq_hyp_4996⟩ := (h_step_hyp_33998 F 𝒢 (Fin 𝒢.s) r).2 a 2 (L + 1 + sumDef_256 a 1) (𝒢.T i) h_le_hyp_13582 hind hr
    h_step_hyp_18004 diff_deriv_eq_lem_12
  set g₀ := size (L + 1 + sumDef_256 a 1 + sumDef_256 a 2) with hg₀
  have hbdd : Bounded2 g₀ P := ⟨hPs.1, hPs.2⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_51478, -⟩ :=
    h_step_hyp_16512 (Fin 𝒢.s) (Fin 𝒢.s) g₀ g₀ 0 0
  set R := optionEquivLeft ℤ (Fin 𝒢.s) P
  set w : Fin 𝒢.s → F := 𝒢.z.val ∘ r with h_step_hyp_24272
  set x := 𝒢.z.val (𝒢.T i)
  have hmem : ∀ o : Option (Fin 𝒢.s), o.elim (𝒢.T i) r ∈ 𝒢.z.A := by
    rintro (_ | l)
    · exact 𝒢.mem i
    · exact (hr l).1
  have h_eq_hyp_9734 : (fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (𝒢.T i) r)) = fun o => o.elim x w := by
    funext o
    cases o <;> rfl
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : R.eval₂ (aeval w).toRingHom x = 0 := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_666, ← h_eq_hyp_9734]
    have h := (mvpoly_poly_mem_lem_304 𝒢.z _ hmem P).2
    rw [hPe, artin_galois_eq_zero_lem_6] at h
    exact h.symm
  have h_step_hyp_40776 : ∃ k, aeval w (R.coeff k) ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    apply h_eq_hyp_4996
    rw [h_eq_hyp_9734, ← polynomial_rings_eq_of_mvpoly_poly_lem_666, poly_deriv_eq_of_mvpoly_lem_8, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := core_arithmetic_eq_lem_7230 (k + 1)
    rw [Polynomial.coeff_derivative]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    rw [hk, zero_mul, zero_mul]
  have h := hR g₀ F (Fin 𝒢.s) w x R (h_step_hyp_51478 P hbdd) h_step_hyp_40776 witt_subspace_prop_of_mvpoly_poly_lem_138
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hG : (0 : ℝ) ≤ G g₀ := Nat.cast_nonneg _
  simp only [AbcStatement.ht, ← Finset.sum_div] at h
  have h' : logHeight₁ x ≤ G g₀ * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    have h2 := mul_le_mul_of_nonneg_right h hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at h2
    calc logHeight₁ x ≤ G g₀ * (1 + (∑ l, logHeight₁ (w l)) / finrank ℚ F) * finrank ℚ F := h2
      _ = G g₀ * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by field_simp
  have hw : ∀ l, logHeight₁ (w l) ≤ logHeight (𝒢.z.val ∘ σ) := fun l => by
    have hq : w l = 𝒢.z.val (σ l.succ) / 𝒢.z.val (σ 0) := by
      simp only [h_step_hyp_24272, h_step_hyp_22344, Function.comp_apply, div_eq_mul_inv]
      rw [artin_galois_mem_lem_24 𝒢.z (hσ l.succ).1 h_eq_hyp_1090.2.1, (abelian_heights_eq_lem_468 𝒢.z (hσ 0).1 h_eq_hyp_1090.2.1 h0).1]
    rw [hq, logHeight₁_div_eq_logHeight]
    have he : ![𝒢.z.val (σ l.succ), 𝒢.z.val (σ 0)] = (𝒢.z.val ∘ σ) ∘ ![l.succ, 0] := by
      funext k
      fin_cases k <;> rfl
    rw [he]
    exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (w l) ≤ 𝒢.s * logHeight (𝒢.z.val ∘ σ) := by
    calc ∑ l, logHeight₁ (w l) ≤ ∑ _l : Fin 𝒢.s, logHeight (𝒢.z.val ∘ σ) :=
          Finset.sum_le_sum fun l _ => hw l
      _ = 𝒢.s * logHeight (𝒢.z.val ∘ σ) := by simp
  exact h'.trans (mul_le_mul_of_nonneg_left (by linarith) hG)

private theorem core_arithmetic_le_lem_1114 {a L n m k : ℕ} (h_lt_hyp_154 : a ≤ L) (hn : n ≤ a) (hm : m ≤ a)
    (hk : k ≤ (size (L + 1 + sumDef_256 a 1 + sumDef_256 a 2) + 2) ^ 11 ^ 18) :
    n * k * (n * m + 1) ≤ size (L + sumDef_256 a 3) := by
  set M := L + 1 + sumDef_256 a 1 + sumDef_256 a 2 with h_step_hyp_22732
  have h_ne_hyp_404 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hE : size M + 2 ≤ 2 ^ (2 ^ M + 1) := by
    have h2 : 2 ≤ 2 ^ 2 ^ M := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ M := Nat.pow_le_pow_right (by norm_num) h_ne_hyp_404
    unfold size
    rw [pow_succ]
    omega
  have h_step_hyp_13094 : 11 ^ 18 ≤ 2 ^ 63 := by norm_num
  have hk' : k ≤ 2 ^ 2 ^ (M + 64) := by
    have matrix_linear_eq_lem_5150 : (2 ^ M + 1) * 11 ^ 18 ≤ 2 ^ (M + 64) := by
      calc (2 ^ M + 1) * 11 ^ 18 ≤ 2 ^ (M + 1) * 2 ^ 63 :=
            Nat.mul_le_mul (by rw [pow_succ]; omega) h_step_hyp_13094
        _ = 2 ^ (M + 64) := by rw [← pow_add]
    calc k ≤ (2 ^ (2 ^ M + 1)) ^ 11 ^ 18 := hk.trans (Nat.pow_le_pow_left hE _)
      _ = 2 ^ ((2 ^ M + 1) * 11 ^ 18) := by rw [← pow_mul]
      _ ≤ 2 ^ 2 ^ (M + 64) := Nat.pow_le_pow_right (by norm_num) matrix_linear_eq_lem_5150
  have hnm : n * (n * m + 1) ≤ 2 ^ (3 * a) := by
    have matrix_linear_eq_lem_2406 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    calc n * (n * m + 1) ≤ (a + 1) * ((a + 1) * (a + 1)) :=
          Nat.mul_le_mul (by omega) (by nlinarith)
      _ = (a + 1) ^ 3 := by ring
      _ ≤ (2 ^ a) ^ 3 := Nat.pow_le_pow_left matrix_linear_eq_lem_2406 3
      _ = 2 ^ (3 * a) := by rw [← pow_mul, mul_comm]
  have h3a : 3 * a ≤ 2 ^ (M + 64) := by
    have haM : a ≤ M := by omega
    have hM2 : M < 2 ^ M := Nat.lt_two_pow_self
    have h4 : 2 ^ M * 4 ≤ 2 ^ (M + 64) := by
      calc 2 ^ M * 4 = 2 ^ (M + 2) := by rw [pow_add 2 M 2]; norm_num
        _ ≤ 2 ^ (M + 64) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hM : M + 65 ≤ L + sumDef_256 a 3 := by
    have h_le_hyp_5458 : 2 * sumDef_256 a 1 ≤ sumDef_256 a 2 := mvpoly_poly_le_lem_146 a 1
    have h_le_hyp_9020 : 2 * sumDef_256 a 2 ≤ sumDef_256 a 3 := mvpoly_poly_le_lem_146 a 2
    have hc1 : 1000 ≤ sumDef_256 a 1 := by
      simp only [sumDef_256, pow_one]
      omega
    omega
  calc n * k * (n * m + 1) = n * (n * m + 1) * k := by ring
    _ ≤ 2 ^ (3 * a) * 2 ^ 2 ^ (M + 64) := Nat.mul_le_mul hnm hk'
    _ = 2 ^ (3 * a + 2 ^ (M + 64)) := by rw [← pow_add]
    _ ≤ 2 ^ 2 ^ (M + 65) := by
        have h_step_hyp_5170 : 2 ^ (M + 65) = 2 ^ (M + 64) * 2 := pow_succ 2 (M + 64)
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = size (M + 65) := rfl
    _ ≤ size (L + sumDef_256 a 3) := polynomial_rings_le_lem_1326 hM

private theorem abelian_heights_le_lem_476 {A H Λ d ℓ m s Q S : ℝ} (hsum : A ≤ s * (Q * (d + s * H)))
    (h₁ : H ≤ m * Λ + 2 * d * ℓ) (h₂ : -(2 * d * ℓ) ≤ m * Λ) (hm : 1 ≤ m) (hd : 0 ≤ d)
    (hℓ : 0 ≤ ℓ) (hs : 0 ≤ s) (hQ : 0 ≤ Q) (hS : s * Q * (s * m + 1) ≤ S) :
    A ≤ S * (Λ + d * (1 + 2 * ℓ)) := by
  have h_step_hyp_1110 : 0 ≤ d * ℓ := mul_nonneg hd hℓ
  have hu : 0 ≤ Λ + 2 * d * ℓ := by
    rcases le_or_gt 0 Λ with hΛ | hΛ
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hm) (neg_nonneg.2 hΛ.le)]
  have hH : H ≤ m * (Λ + 2 * d * ℓ) := by nlinarith [mul_nonneg h_step_hyp_1110 (sub_nonneg.2 hm)]
  have h_le_hyp_532 : 0 ≤ s * Q := mul_nonneg hs hQ
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : 0 ≤ s * m := mul_nonneg hs (by linarith)
  have h_lt_hyp_898 : s * Q ≤ S := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ s * m + 1) h_le_hyp_532]
  have h_step_hyp_44554 : s * Q * (s * m) ≤ S := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : s * m ≤ s * m + 1) h_le_hyp_532]
  calc A ≤ s * (Q * (d + s * H)) := hsum
    _ = s * Q * d + s * Q * s * H := by ring
    _ ≤ s * Q * d + s * Q * s * (m * (Λ + 2 * d * ℓ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hH (mul_nonneg h_le_hyp_532 hs)]
    _ = s * Q * d + s * Q * (s * m) * (Λ + 2 * d * ℓ) := by ring
    _ ≤ S * d + S * (Λ + 2 * d * ℓ) := by
        nlinarith [mul_le_mul_of_nonneg_right h_lt_hyp_898 hd, mul_le_mul_of_nonneg_right h_step_hyp_44554 hu]
    _ = S * (Λ + d * (1 + 2 * ℓ)) := by ring

theorem abelian_heights_lt_lem_20 : PolynomialRingsNs1220 := by
  intro hl hF h_step_hyp_16512 hR h_step_hyp_4060 h_step_hyp_33998 hT F _ _ 𝒢 a L q s m t f σ hP hs hm₀ matrix_linear_mem_lem_2736 ht hf hσ h_le_hyp_11494 hind h_step_hyp_7254 c N
    hc
  classical
  have ha : 0 < a := by omega
  have hb : ∀ (w : Place F) l, w.norm ((𝒢.z.val ∘ σ) l * (fun i => 𝒢.z.val (f i)) (c w) ^ m) ≤
      w.bound (IsLogPrimeEqPred N (size (L + sumDef_256 a 5))) := fun w l =>
    abelian_heights_prop_lem_246 hl h_step_hyp_4060 hT 𝒢 hP hs matrix_linear_mem_lem_2736 (ht (c w)) (hf (c w)).2 (hσ l)
      (fun O hO => h_step_hyp_7254 (c w) O hO l) w N (hc w)
  have h_step_hyp_14068 : 𝒢.SchemesCurvesNs180 a 2 L 0 := 𝒢.matrix_linear_prop_lem_1478 (by norm_num) hP
  have h_step_hyp_5378 : 𝒢.z.val (σ 0) ≠ 0 := ((h_step_hyp_4060 F 𝒢 a 2 L).2.2.2.2.1 (σ 0) h_step_hyp_14068 (hσ 0)).1 h_le_hyp_11494
  have hβ : ∀ i, 𝒢.z.val (f i) ≠ 0 := fun i =>
    ((h_step_hyp_4060 F 𝒢 a 2 L).2.2.2.2.1 (f i) h_step_hyp_14068 (hf i).2).1 (hf i).1
  obtain ⟨h₁, h₂⟩ := Arithmetic2.CompleteVarieties.PolynomialRingsNs1220.log_prop_of_log_height_finrank_lem hl (𝒢.z.val ∘ σ)
    (fun i => 𝒢.z.val (f i)) c _ h_step_hyp_5378 hβ hb
  have h_eq_hyp_8782 : Lang.AbelianHeightsNs158 (coreArithmeticDef_1626 0)^[9] := hR 0 (coreArithmeticDef_1626 0) (coreArithmeticDef_1626 0)^[9] ⟨(hF 0).1, fun _ => le_rfl⟩
  have h_step_hyp_46074 := fun i => log_height_finrank_le_lem_56 h_step_hyp_4060 h_step_hyp_33998 h_step_hyp_16512 h_eq_hyp_8782 𝒢 hP ha hσ h_le_hyp_11494 hind i
  have hk := (hF 0).2.1 9 (size (L + 1 + sumDef_256 a 1 + sumDef_256 a 2))
  rw [zero_add, zero_add, show 2 * 9 = 18 from rfl] at hk
  have hnum := core_arithmetic_le_lem_1114 (n := 𝒢.s) hP.2.1 hP.1 matrix_linear_mem_lem_2736 hk
  have h_eq_hyp_1544 := (Nat.cast_le (α := ℝ)).2 hnum
  push_cast at h_eq_hyp_1544
  generalize (coreArithmeticDef_1626 0)^[9] (size (L + 1 + sumDef_256 a 1 + sumDef_256 a 2)) = Q at h_step_hyp_46074 h_eq_hyp_1544
  clear hk hnum h_eq_hyp_8782 hb
  have hsum : ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      𝒢.s * ((Q : ℝ) * (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ))) := by
    calc ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
          ∑ _i : Fin 𝒢.s, (Q : ℝ) * (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ)) :=
          Finset.sum_le_sum fun i _ => h_step_hyp_46074 i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact abelian_heights_le_lem_476 hsum h₁ h₂ (by exact_mod_cast hm₀) (Nat.cast_nonneg _)
    (Real.log_natCast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_eq_hyp_1544

end Arithmetic2.V.SharpForm
