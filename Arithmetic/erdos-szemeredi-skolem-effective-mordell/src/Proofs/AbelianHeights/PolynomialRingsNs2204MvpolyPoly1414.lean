module
public import Proofs.PolynomialRings.PolynomialRingsNs2204LawsPolynomialRingsMvpoly
public import Proofs.MatrixLinear.PolynomialRingsNs2204DetEqMatrix
public import Proofs.PolynomialRings.PolynomialRingsNs2204MvpolyPolyProd

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs2204

open MvPolynomial Matrix Arithmetic2.V.EffectiveForm NumberField Height Module Fintype

variable {𝒞 : Cone} {g : ℕ} (𝓗 : WittSubspaceLawsNs2 𝒞 g) {τ : Type} [DecidableEq τ] (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ}
  (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)

def mvpolyPolyDef_1414 (I : Fin k → 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  (Matrix.of fun a b => mvpolyPolyDef_1210 𝓗 a₀ (col b).1 (I a) (col b).2).det

theorem matrix_linear_eq_lem_4336 {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) (I : Fin k → 𝓗.E) :
    aeval (mvpolyPolyDef_1422 x v) (mvpolyPolyDef_1414 𝓗 a₀ col I) =
      IsSubmoduleMatrixDetExistsPred2 (fun e (q : τ × 𝓗.E) => 𝓗.derivDef_2 x a₀ (v q.1) e q.2) col I := by
  have h := RingHom.map_det (aeval (mvpolyPolyDef_1422 x v) : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] S).toRingHom
    (Matrix.of fun a b => mvpolyPolyDef_1210 𝓗 a₀ (col b).1 (I a) (col b).2)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [mvpolyPolyDef_1414, h, IsSubmoduleMatrixDetExistsPred2]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, polynomial_rings_eq_lem_6016]

theorem matrix_det_eq_lem_142 {K : Type} [CommRing K] (x : 𝒞.θ ⊕ 𝒞.η → K) (v : τ → 𝒞.θ ⊕ 𝒞.η → K)
    (I : Fin k → 𝓗.E) : aeval (mvpolyPolyDef_1422 x v) (mvpolyPolyCardDef_6 𝓗 a₀ E₀ col σ I) = (Matrix.of fun a b => Sum.elim
      (polynomialRingsDef_566 (fun j q => aeval (mvpolyPolyDef_1422 x v) (polynomialRingsDef_1046 𝓗 a₀ E₀ j q)) col σ)
      (fun i j => 𝓗.wittSubspaceDef_16 x E₀ (I i) j) a (σ b)).det := by
  have h := RingHom.map_det (aeval (mvpolyPolyDef_1422 x v) : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom
    (Matrix.of fun a b => Sum.elim (polynomialRingsDef_566 (polynomialRingsDef_1046 𝓗 a₀ E₀) col σ)
      (fun i => mvpolyPolyDef_630 𝓗 E₀ (I i)) a (σ b))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [mvpolyPolyCardDef_6, h]
  congr 1
  ext a b
  rcases a with i | i
  · simp [RingHom.mapMatrix_apply, polynomial_rings_eq_lem_5764]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Sum.elim_inr, mvpolyPolyDef_630,
      WittSubspaceLawsNs2.wittSubspaceDef_16, RingHom.coe_coe, aeval_rename]
    rfl

theorem abelian_heights_eq_lem_1912 {K : Type} [Field K] [CharZero K] (w : 𝒞.θ ⊕ 𝒞.η → K) (hw : ∀ G ∈ 𝒞.I, aeval w G = 0)
    (D : Derivation ℚ K K) : WittSubspaceLawsNs2.ConvexMeasureConeNs6 𝒞 w fun l => D (w l) := by
  intro G hG
  have h := Arithmetic2.V.PolynomialRingsNs106.Frames2.deriv_eq_of_mvpoly_poly_lem_214 D w G
  rw [hw G hG, map_zero] at h
  rw [h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

omit [DecidableEq τ] in
theorem abelian_heights_le_lem_470 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {s : ℕ} [Fintype τ] (hs : card (𝒞.θ ⊕ 𝒞.η) ≤ s)
    (hτ : card τ ≤ s) : card (Base 𝒞 τ) ≤ G^[2] s := by
  rw [Fintype.card_sum, Fintype.card_prod]
  exact hG.log_le_lem_14 (i := 1) (hs.trans (hG.core_arithmetic_le_lem_262 1 s)) (hG.tensor_liouville_le_lem_8 (i := 0) hτ hs)

theorem abelian_heights_le_lem_1084 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {s : ℕ} (hS : 𝓗.Sized2 s) (hk : k ≤ g) :
    card (Variants 𝓗 k) ≤ G^[5] s := by
  obtain ⟨hθ, -, hΦ, hE, hg, -⟩ := card_le_of_matrix_lem_2 hS
  have hr : g - k ≤ s := (Nat.sub_le g k).trans hg
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_unit]
  have h1 : (g - k) * g ≤ G^[1] s := hG.tensor_liouville_le_lem_8 (i := 0) hr hg
  have h2 : card 𝓗.E ^ k ≤ G^[1] s := hG.artin_galois_le_of_nat_deg_lem (i := 0) hE (hk.trans hg)
  have h3 : card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[2] s :=
    hG.tensor_liouville_le_lem_8 (i := 1) (hG.artin_galois_le_of_nat_deg_lem (i := 0) hE hg) (hΦ.trans (hG.core_arithmetic_le_lem_262 1 s))
  have h4 : card 𝒞.θ + 1 ≤ G^[2] s :=
    hG.up (i := 1) (by have := hG.core_arithmetic_le_lem_36 s; rw [Function.iterate_one]; omega) (by norm_num)
  have core_arithmetic_eq_lem_23628 : card 𝓗.E ^ k + (card 𝓗.E ^ g * card 𝒞.Φ + (card 𝒞.θ + 1)) ≤ G^[4] s :=
    hG.log_le_lem_14 (hG.up h2 (by norm_num)) (hG.log_le_lem_14 h3 h4)
  exact hG.log_le_lem_14 (hG.up h1 (by norm_num)) core_arithmetic_eq_lem_23628

theorem abelian_heights_eq_lem_2112 (hSK : IsDetSumExistsPred) (val_fld_1256 : IsMvpolyPolyNeZeroPred18) : PolynomialRingsNs2204 := by
  intro h_step_hyp_52528 G G' hL hT h_mem_hyp_862 s g b k 𝒞 𝓗 E _ _ F _ _ w a₀ T deriv_sum_eq_of_coeff_lem x v E₀ col hS h_eq_hyp_746 hbs h_step_hyp_3648 hF h_step_hyp_20206 h_step_hyp_31194 hD h_eq_hyp_7034
    h_step_hyp_62882
  intro π
  have hG : CoreArithmeticNs3170 G := hL.1
  obtain ⟨h_step_hyp_25158, h_step_hyp_56674, -, -, -, -, h_step_hyp_55670, h_step_hyp_4118, h_step_hyp_58122, -⟩ := hT.1.1
  obtain ⟨hθs, h_step_hyp_56530, hΦs, h_step_hyp_53932, hgs, h_step_hyp_57562⟩ := card_le_of_matrix_lem_2 hS
  have h_mem_hyp_4058 : card E.τ ≤ s := h_step_hyp_20206.lin_indep_exists_lem.1
  set W₀ : Base 𝒞 E.τ → E.K := mvpolyPolyDef_1422 w fun t l => deriv_sum_eq_of_coeff_lem t (w l) with h_step_hyp_49882
  set X₀ : Base 𝒞 E.τ → F := mvpolyPolyDef_1422 x v with h_step_hyp_40824
  have hspec : Specialises W₀ X₀ := h_step_hyp_20206.mvpoly_poly_eq_lem_874
  have h_supp_mem_hyp_54 : ∀ t, w (.inl (T t)) = E.y t := fun t => congrFun h_step_hyp_20206.free t
  set P := aeval w (𝓗.D E₀) with h_step_hyp_50862
  set A : Fin g → E.τ × 𝓗.E → E.K := fun j q => aeval W₀ (polynomialRingsDef_1046 𝓗 a₀ E₀ j q) with h_step_hyp_60346
  set C : 𝓗.E → Fin g → E.K := fun e j => 𝓗.wittSubspaceDef_16 w E₀ e j with h_step_hyp_33144
  obtain ⟨-, hL2, -, val_fld_1586⟩ := h_eq_hyp_746 E.K w h_step_hyp_31194
  have hA : ∀ j q, A j q = 𝓗.derivDef_2 w a₀ (fun l => deriv_sum_eq_of_coeff_lem q.1 (w l)) (E₀ j) q.2 :=
    fun j q => polynomial_rings_eq_lem_6016 𝓗 w _ a₀ q.1 (E₀ j) q.2
  have h_step_hyp_18170 : ∀ e (q : E.τ × 𝓗.E), 𝓗.derivDef_2 w a₀ (fun l => deriv_sum_eq_of_coeff_lem q.1 (w l)) e q.2 = P⁻¹ * ∑ j, C e j * A j q := by
    intro e q
    rw [eq_inv_mul_iff_mul_eq₀ hD]
    simp only [hA, h_step_hyp_33144]
    exact (val_fld_1586 _ (abelian_heights_eq_lem_1912 w h_step_hyp_31194.1 (deriv_sum_eq_of_coeff_lem q.1)) a₀ e q.2).2.2 E₀
  have hdiag : ∀ i j, C (E₀ i) j = if i = j then P else 0 := by
    intro i j
    split_ifs with h
    · subst h
      simp [h_step_hyp_33144, WittSubspaceLawsNs2.wittSubspaceDef_16, h_step_hyp_50862]
    · exact hL2 E₀ i j h
  have h_step_hyp_46188 : IsMatrixLinearNeZeroPred64 (fun e q => P⁻¹ * ∑ j, C e j * A j q) col := by
    have h : (fun e q => P⁻¹ * ∑ j, C e j * A j q) =
        fun e (q : E.τ × 𝓗.E) => 𝓗.derivDef_2 w a₀ (fun l => deriv_sum_eq_of_coeff_lem q.1 (w l)) e q.2 :=
      funext fun e => funext fun q => (h_step_hyp_18170 e q).symm
    rw [h]
    exact h_step_hyp_62882
  obtain ⟨hk, σ, hμ, det_exists_lem_30, coreArithmeticDef_2274⟩ := hSK E.K (E.τ × 𝓗.E) 𝓗.E g k A C E₀ P col hD hdiag h_step_hyp_46188
  have hG' : ∀ n ≤ 99, G^[n] s ≤ G' s := fun n hn => (hG.core_arithmetic_le_lem_2330 hn le_rfl).trans (hL.2 s)
  have h_eq_hyp_8098 : G (G^[11] s) = G^[12] s := (Function.iterate_succ_apply' G 11 s).symm
  have h_step_hyp_37360 : ∀ c : 𝒞.θ, ∃ Q : MvPolynomial (Option E.τ) ℤ, Bounded2 (G s) Q ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) Q = 0 ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none Q) ≠ 0 :=
    fun c => h_step_hyp_55670 E s (w (.inl c)) (h_step_hyp_20206.lin_indep_exists_lem.2.2 (.inl c))
  choose CoreArithmeticNs3006 h_step_hyp_24488 h_step_hyp_2284 h_step_hyp_35722 using h_step_hyp_37360
  obtain ⟨α, hα⟩ := h_step_hyp_31194.2
  obtain ⟨f, hf⟩ := h_eq_hyp_7034
  have hunit : aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero hα.ne_zero hf) hD
  have hμ' : aeval W₀ (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ) ≠ 0 := by
    have h : aeval W₀ (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ) = (matrixDef_244 A col σ).det := det_eq_lem_150 𝓗 a₀ E₀ col σ W₀
    rw [h]
    exact hμ
  have h_step_hyp_48420 : ∀ i q, ∑ j, aeval W₀ (polynomialRingsDef_566 (polynomialRingsDef_1046 𝓗 a₀ E₀) col σ i j) *
      aeval W₀ (polynomialRingsDef_1046 𝓗 a₀ E₀ j q) = 0 := by
    intro i q
    have h : ∀ j, aeval W₀ (polynomialRingsDef_566 (polynomialRingsDef_1046 𝓗 a₀ E₀) col σ i j) = polynomialRingsDef_566 A col σ i j :=
      fun j => polynomial_rings_eq_lem_5764 𝓗 a₀ E₀ col σ W₀ i j
    simp only [h]
    exact det_exists_lem_30 i q
  set w₁ := polynomialRingsDef_402 𝓗 a₀ E₀ col σ T CoreArithmeticNs3006 α f W₀ with hw₁
  have hden : ∀ j, aeval W₀ (mvpolyPolyDef_1118 𝓗 a₀ E₀ col σ T CoreArithmeticNs3006 α f j) ≠ 0 := by
    rintro (⟨i, j⟩ | I | q | c | u)
    · exact hμ'
    · simp only [mvpolyPolyDef_1118, map_mul, map_pow]
      refine mul_ne_zero (pow_ne_zero _ hμ') (pow_ne_zero _ ?_)
      rw [aeval_rename]
      exact hD
    · simp [mvpolyPolyDef_1118]
    · simp only [mvpolyPolyDef_1118]
      rw [aeval_rename]
      have hF : (W₀ ∘ fun o : Option E.τ => (.inl (.inl (o.elim c T)) : Base 𝒞 E.τ)) =
          fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
        funext o
        cases o with
        | none => rfl
        | some t => exact h_supp_mem_hyp_54 t
      rw [hF]
      exact h_step_hyp_35722 c
    · simp only [mvpolyPolyDef_1118]
      rw [aeval_rename]
      exact hunit
  have hbase : ∀ l, AlgOfSize (G^[2] s) E.y (W₀ l) := by
    rintro (l | ⟨t, l⟩)
    · exact artin_galois_prop_lem_3028 (h_step_hyp_20206.lin_indep_exists_lem.2.2 l) (hG.core_arithmetic_le_lem_262 2 s)
    · have diff_deriv_eq_lem_12 : E.ConvexMeasureNs1988 (G s) fun i => deriv_sum_eq_of_coeff_lem t (E.y i) := by
        refine ⟨h_mem_hyp_4058.trans (hG.core_arithmetic_le_lem_262 1 s), h_mem_hyp_4058.trans (hG.core_arithmetic_le_lem_262 1 s), fun i => ?_⟩
        have h := (h_step_hyp_25158 E s _ _ (h_step_hyp_20206.lin_indep_exists_lem.2.2 l) (h_step_hyp_20206.lin_indep_exists_lem.2.2 l)).2.2.2.2.2 (if t = i then 1 else 0)
          (by split_ifs <;> simp [Nat.one_le_two_pow])
        show AlgOfSize (G s) E.y (deriv_sum_eq_of_coeff_lem t (E.y i))
        rw [h_step_hyp_20206.dual]
        split_ifs at h ⊢ <;> simpa using h
      exact h_step_hyp_4118 E (G s) (deriv_sum_eq_of_coeff_lem t) (w l) diff_deriv_eq_lem_12 (artin_galois_prop_lem_3028 (h_step_hyp_20206.lin_indep_exists_lem.2.2 l) (hG.core_arithmetic_le_lem_262 1 s))
  have h_step_hyp_9142 : ∀ l, AlgOfSize (G^[10] s) E.y (w₁ l) := by
    rintro (l | j)
    · exact artin_galois_prop_lem_3028 (hbase l) (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
    · have h := (h_step_hyp_56674 E (G^[9] s) (Base 𝒞 E.τ)).1 W₀ (w₁ (.inr j))
        (fun l => artin_galois_prop_lem_3028 (hbase l) (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl))
        ⟨mvpolyPolyAbsDef_28 𝓗 a₀ E₀ col σ j, mvpolyPolyDef_1118 𝓗 a₀ E₀ col σ T CoreArithmeticNs3006 α f j, polynomial_rings_le_lem_338 hG hS a₀ E₀ col σ hk j,
          polynomial_rings_prop_lem_632 hG hS a₀ E₀ col σ T CoreArithmeticNs3006 α f hk h_step_hyp_24488 j, hden j, by
            simp only [hw₁, polynomialRingsDef_402, Sum.elim_inr]
            field_simp [hden j]⟩
      rw [show (10 : ℕ) = 9 + 1 from rfl, Function.iterate_succ_apply']
      exact h
  set IsPolynomialRingsExistsPred124 : E.τ → Base 𝒞 E.τ := fun t => .inl (.inl (T t)) with h_le_hyp_12414
  have h_step_hyp_5276 : W₀ ∘ IsPolynomialRingsExistsPred124 = E.y := funext h_supp_mem_hyp_54
  set matrix_linear_eq_of_mvpoly_poly_lem_444 := mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ * rename Sum.inl (𝓗.D E₀) * ∏ j, mvpolyPolyDef_1118 𝓗 a₀ E₀ col σ T CoreArithmeticNs3006 α f j
    with h_step_hyp_12934
  have h_eq_hyp_6446 : Bounded2 (G^[11] s) matrix_linear_eq_of_mvpoly_poly_lem_444 := by
    have h1 : Bounded2 (G^[4] s + s + (Finset.univ : Finset (Variants 𝓗 k)).card * G^[9] s) matrix_linear_eq_of_mvpoly_poly_lem_444 :=
      polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_le_lem_1394 hG hS a₀ E₀ col σ hk) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hS.forms.2.1 E₀) _))
        (prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ fun j _ => polynomial_rings_prop_lem_632 hG hS a₀ E₀ col σ T CoreArithmeticNs3006 α f hk h_step_hyp_24488 j)
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 h1 ?_
    rw [Finset.card_univ]
    have hc := abelian_heights_le_lem_1084 𝓗 hG hS hk
    have h2 : card (Variants 𝓗 k) * G^[9] s ≤ G^[10] s := hG.tensor_liouville_le_lem_8 (hG.up hc (by norm_num)) le_rfl
    have h3 : G^[4] s + s ≤ G^[10] s := hG.up (hG.log_le_lem_14 (i := 4) le_rfl (hG.core_arithmetic_le_lem_262 4 s)) (by norm_num)
    exact hG.log_le_lem_14 h3 h2
  have infPlaceFinPlaceDiscrDef : aeval W₀ matrix_linear_eq_of_mvpoly_poly_lem_444 ≠ 0 := by
    rw [h_step_hyp_12934, map_mul, map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero hμ' ?_) (Finset.prod_ne_zero_iff.mpr fun j _ => hden j)
    rw [aeval_rename]
    exact hD
  obtain ⟨H, h_ne_zero_hyp_280, h_le_hyp_3870, h_step_hyp_24646⟩ := h_step_hyp_58122 E (G^[11] s) (Base 𝒞 E.τ) W₀ IsPolynomialRingsExistsPred124 matrix_linear_eq_of_mvpoly_poly_lem_444 h_step_hyp_5276
    (fun l => artin_galois_prop_lem_3028 (hbase l) (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)) h_eq_hyp_6446 infPlaceFinPlaceDiscrDef
  by_cases hx : aeval X₀ matrix_linear_eq_of_mvpoly_poly_lem_444 = 0
  · left
    refine ⟨H, h_ne_zero_hyp_280, witt_subspace_prop_of_mvpoly_poly_lem_190 h_le_hyp_3870 ?_, h_step_hyp_24646 F X₀ hspec hx⟩
    rw [h_eq_hyp_8098]
    exact hG' 12 (by norm_num)
  have hx' : aeval X₀ (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ) * aeval X₀ (rename Sum.inl (𝓗.D E₀)) *
      ∏ j, aeval X₀ (mvpolyPolyDef_1118 𝓗 a₀ E₀ col σ T CoreArithmeticNs3006 α f j) ≠ 0 := by
    have h := hx
    rw [h_step_hyp_12934, map_mul, map_mul, map_prod] at h
    exact h
  have h_step_hyp_19850 : aeval X₀ (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx')
  have hPx : aeval x (𝓗.D E₀) ≠ 0 := by
    have h := right_ne_zero_of_mul (left_ne_zero_of_mul hx')
    rw [aeval_rename] at h
    exact h
  have h_step_hyp_39030 : ∀ j, aeval X₀ (mvpolyPolyDef_1118 𝓗 a₀ E₀ col σ T CoreArithmeticNs3006 α f j) ≠ 0 :=
    fun j => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx') j (Finset.mem_univ j)
  have hWx : aeval x (𝒞.W f) ≠ 0 := by
    have h := h_step_hyp_39030 (.inr (.inr (.inr (.inr ()))))
    change aeval X₀ (rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)) ≠ 0 at h
    rw [aeval_rename, map_mul, map_mul] at h
    exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
  set x' : Base 𝒞 E.τ ⊕ Variants 𝓗 k → F :=
    Sum.elim X₀ fun j => aeval X₀ (mvpolyPolyAbsDef_28 𝓗 a₀ E₀ col σ j) / aeval X₀ (mvpolyPolyDef_1118 𝓗 a₀ E₀ col σ T CoreArithmeticNs3006 α f j) with h_step_hyp_40498
  have h_step_hyp_30448 : Specialises w₁ x' :=
    val_fld_1256 (Base 𝒞 E.τ) (Variants 𝓗 k) E.K F W₀ X₀ (mvpolyPolyAbsDef_28 𝓗 a₀ E₀ col σ) (mvpolyPolyDef_1118 𝓗 a₀ E₀ col σ T CoreArithmeticNs3006 α f) hspec hden h_step_hyp_39030
  have h_matrix_sum_eq_hyp : (Matrix.of fun a b => ∑ j, C (E₀ (σ (.inr a))) j * A j (col b)) = P • matrixDef_244 A col σ := by
    ext a b
    simp [hdiag, matrixDef_244]
  have hN₀ : (Matrix.of fun a b => Sum.elim (polynomialRingsDef_566 A col σ) (fun i => C (E₀ (σ (.inr i)))) a (σ b)).det =
      (matrixDef_244 A col σ).det ^ (g - k) * P ^ k := by
    have h := coreArithmeticDef_2274 (E₀ ∘ σ ∘ .inr)
    simp only [Function.comp_apply] at h
    rw [h_matrix_sum_eq_hyp, det_smul, Fintype.card_fin] at h
    apply mul_left_cancel₀ hμ
    rw [← h]
    ring
  have h_step_hyp_33360 : ∀ I, aeval W₀ (mvpolyPolyCardDef_6 𝓗 a₀ E₀ col σ I) =
      (Matrix.of fun a b => Sum.elim (polynomialRingsDef_566 A col σ) (fun i => C (I i)) a (σ b)).det :=
    fun I => matrix_det_eq_lem_142 𝓗 a₀ E₀ col σ w (fun t l => deriv_sum_eq_of_coeff_lem t (w l)) I
  have h_step_hyp_48220 : aeval W₀ (rename Sum.inl (𝓗.D E₀)) = P := by
    rw [aeval_rename]
    rfl
  have h_step_hyp_18784 : aeval W₀ (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ) = (matrixDef_244 A col σ).det :=
    det_eq_lem_150 𝓗 a₀ E₀ col σ W₀
  let Λ := IsCardAbsSumLePred2 𝓗 E w deriv_sum_eq_of_coeff_lem a₀ E₀ col σ T CoreArithmeticNs3006 α f h_step_hyp_31194 h_step_hyp_20206.one h_supp_mem_hyp_54 h_step_hyp_20206.dual hD hμ' h_step_hyp_48420 hunit
    fun c => ⟨h_step_hyp_2284 c, h_step_hyp_35722 c⟩
  have val_fld_6544 := h_step_hyp_52528 𝒞 g (g - k) k b s 𝓗 σ (Base 𝒞 E.τ ⊕ Variants 𝓗 k) E.K E.τ w₁ Λ h_eq_hyp_746 h_step_hyp_3648
  have h_step_hyp_33038 : Λ.u = fun I => (.inr (.inr (.inl I)) : Base 𝒞 E.τ ⊕ Variants 𝓗 k) := rfl
  have h_step_hyp_35108 : ∀ j, w₁ (.inr j) = aeval W₀ (mvpolyPolyAbsDef_28 𝓗 a₀ E₀ col σ j) / aeval W₀ (mvpolyPolyDef_1118 𝓗 a₀ E₀ col σ T CoreArithmeticNs3006 α f j) :=
    fun j => rfl
  have hu : w₁ ∘ Λ.u ≠ 0 := by
    intro h
    have h0 : w₁ (Λ.u (E₀ ∘ σ ∘ .inr)) = 0 := congrFun h (E₀ ∘ σ ∘ .inr)
    rw [h_step_hyp_33038] at h0
    dsimp only at h0
    rw [h_step_hyp_35108] at h0
    change aeval W₀ (rename Sum.inl (𝓗.D E₀) * mvpolyPolyCardDef_6 𝓗 a₀ E₀ col σ (E₀ ∘ σ ∘ .inr)) /
      aeval W₀ (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k) = 0 at h0
    rw [map_mul, map_mul, map_pow, map_pow, h_step_hyp_48220, h_step_hyp_18784, h_step_hyp_33360] at h0
    simp only [Function.comp_apply] at h0
    rw [hN₀] at h0
    have coeff_ne_zero_of_val_lem : (matrixDef_244 A col σ).det ^ (g - k) * P ^ k ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ) (pow_ne_zero _ hD)
    rw [mul_div_assoc, div_self coeff_ne_zero_of_val_lem, mul_one] at h0
    exact hD h0
  have core_arithmetic_eq_lem_15176 : w₁ ∘ Λ.target ≠ 0 := by
    intro h
    have h0 := congrFun h (E₀, f)
    change aeval W₀ (rename Sum.inl (𝓗.D E₀ * 𝒞.W f ^ (g - k))) / aeval W₀ 1 = 0 at h0
    rw [map_one, div_one, aeval_rename, map_mul, map_pow] at h0
    exact mul_ne_zero hD (pow_ne_zero _ hf) h0
  have h_step_hyp_278 : card (𝒞.θ ⊕ 𝒞.η) ≤ s := by
    have h := hS.matrix_linear_le_lem_2140
    omega
  have matrix_linear_le_lem_2438 : E.ConvexMeasureNs1988 (G^[11] s) w₁ := by
    refine ⟨h_mem_hyp_4058.trans (hG.core_arithmetic_le_lem_262 11 s), ?_, fun l => artin_galois_prop_lem_3028 (h_step_hyp_9142 l) (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)⟩
    rw [Fintype.card_sum]
    have core_arithmetic_eq_lem_23628 : card (Base 𝒞 E.τ) + card (Variants 𝓗 k) ≤ G^[6] s :=
      hG.log_le_lem_14 (hG.up (abelian_heights_le_lem_470 hG h_step_hyp_278 h_mem_hyp_4058) (by norm_num : 2 ≤ 5)) (abelian_heights_le_lem_1084 𝓗 hG hS hk)
    exact hG.up core_arithmetic_eq_lem_23628 (by norm_num : 6 ≤ 11)
  have h_step_hyp_51670 : card 𝒞.θ + card (Fin k → 𝓗.E) + card ((Fin g → 𝓗.E) × 𝒞.Φ) + (g - k) * (𝒞.k₁ + 1) +
      (g - k) * b ≤ G^[11] s := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hr : g - k ≤ s := (Nat.sub_le g k).trans hgs
    have h1 : card 𝓗.E ^ k ≤ G^[2] s := hG.up (hG.artin_galois_le_of_nat_deg_lem (i := 0) h_step_hyp_53932 (hk.trans hgs)) (by norm_num)
    have h2 : card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[2] s :=
      hG.tensor_liouville_le_lem_8 (i := 1) (hG.artin_galois_le_of_nat_deg_lem (i := 0) h_step_hyp_53932 hgs) (hΦs.trans (hG.core_arithmetic_le_lem_262 1 s))
    have h3 : (g - k) * (𝒞.k₁ + 1) ≤ G^[2] s :=
      hG.tensor_liouville_le_lem_8 (i := 1) (hr.trans (hG.core_arithmetic_le_lem_262 1 s)) (by have := hG.core_arithmetic_le_lem_36 s; rw [Function.iterate_one]; omega)
    have h4 : (g - k) * b ≤ G^[2] s := hG.up (hG.tensor_liouville_le_lem_8 (i := 0) hr hbs) (by norm_num)
    have h0 : card 𝒞.θ ≤ G^[2] s := hθs.trans (hG.core_arithmetic_le_lem_262 2 s)
    have s1 : card 𝒞.θ + card 𝓗.E ^ k ≤ G^[3] s := hG.log_le_lem_14 h0 h1
    have s2 : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[4] s :=
      hG.log_le_lem_14 s1 (hG.up h2 (by norm_num : 2 ≤ 3))
    have witt_subspace_eq_lem_2272 : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ + (g - k) * (𝒞.k₁ + 1) ≤ G^[5] s :=
      hG.log_le_lem_14 s2 (hG.up h3 (by norm_num : 2 ≤ 4))
    have witt_subspace_eq_lem_3180 : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ + (g - k) * (𝒞.k₁ + 1) + (g - k) * b ≤
        G^[6] s := hG.log_le_lem_14 witt_subspace_eq_lem_2272 (hG.up h4 (by norm_num : 2 ≤ 5))
    exact hG.up witt_subspace_eq_lem_3180 (by norm_num : 6 ≤ 11)
  have h_eq_hyp_6732 := h_mem_hyp_862 E (G^[11] s) ((g - k) * (𝒞.k₁ + 1)) ((g - k) * b) (Base 𝒞 E.τ ⊕ Variants 𝓗 k) 𝒞.θ (Fin k → 𝓗.E)
    ((Fin g → 𝓗.E) × 𝒞.Φ) w₁ (Λ.point ∘ .inl) Λ.u Λ.target T matrix_linear_le_lem_2438 h_step_hyp_51670 (funext h_supp_mem_hyp_54) ⟨a₀, h_step_hyp_20206.one⟩ hu core_arithmetic_eq_lem_15176
    (polynomial_rings_prop_lem_396 val_fld_6544 (hG.core_arithmetic_le_lem_262 11 s)) F x' (hF.trans (hG.core_arithmetic_le_lem_262 11 s)) h_step_hyp_30448
  rcases h_eq_hyp_6732 with hex | hineq
  · left
    refine abelian_heights_prop_lem_178 hex ?_
    rw [h_eq_hyp_8098]
    exact hG' 12 (by norm_num)
  right
  have h_step_hyp_33034 : x' ∘ (Λ.point ∘ Sum.inl) = x ∘ Sum.inl := rfl
  have core_arithmetic_eq_lem_3266 : x' ∘ Λ.target = fun q : (Fin g → 𝓗.E) × 𝒞.Φ =>
      (fun E' => aeval x (𝓗.D E')) q.1 * ((fun f' => aeval x (𝒞.W f')) ^ (g - k)) q.2 := by
    funext q
    change aeval X₀ (rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))) / aeval X₀ 1 = _
    rw [map_one, div_one, aeval_rename, map_mul, map_pow]
    rfl
  have h_eq_hyp_7576 : aeval X₀ (rename Sum.inl (𝓗.D E₀)) = aeval x (𝓗.D E₀) := by
    rw [aeval_rename]
    rfl
  have h_step_hyp_61118 : ∀ I, x' (Λ.u I) = aeval x (𝓗.D E₀) / aeval X₀ (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ) * π I := by
    intro I
    have h_step_hyp_16744 : aeval W₀ (rename Sum.inl (𝓗.D E₀) ^ k * mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ ^ (g - k) *
        mvpolyPolyDef_1414 𝓗 a₀ col I - mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ * mvpolyPolyCardDef_6 𝓗 a₀ E₀ col σ I) = 0 := by
      have matrix_linear_eq_lem_9940 : aeval W₀ (mvpolyPolyDef_1414 𝓗 a₀ col I) =
          P⁻¹ ^ k * (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)).det := by
        have h' : aeval W₀ (mvpolyPolyDef_1414 𝓗 a₀ col I) = IsSubmoduleMatrixDetExistsPred2 (fun e (q : E.τ × 𝓗.E) =>
            𝓗.derivDef_2 w a₀ (fun l => deriv_sum_eq_of_coeff_lem q.1 (w l)) e q.2) col I :=
          matrix_linear_eq_lem_4336 𝓗 a₀ col w (fun t l => deriv_sum_eq_of_coeff_lem t (w l)) I
        rw [h']
        show (Matrix.of fun i j => 𝓗.derivDef_2 w a₀ (fun l => deriv_sum_eq_of_coeff_lem (col j).1 (w l)) (I i) (col j).2).det = _
        have hm : (Matrix.of fun i j => 𝓗.derivDef_2 w a₀ (fun l => deriv_sum_eq_of_coeff_lem (col j).1 (w l)) (I i) (col j).2) =
            P⁻¹ • Matrix.of fun a b => ∑ j, C (I a) j * A j (col b) := by
          ext a b
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
          exact h_step_hyp_18170 (I a) (col b)
        rw [hm, det_smul, Fintype.card_fin]
      rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, h_step_hyp_48220, h_step_hyp_18784, matrix_linear_eq_lem_9940, h_step_hyp_33360, ← coreArithmeticDef_2274 I, sub_eq_zero]
      have h_mem_hyp_1110 : P ^ k * P⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hD, one_pow]
      linear_combination ((matrixDef_244 A col σ).det ^ (g - k) *
        (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)).det) * h_mem_hyp_1110
    have hrel := hspec _ h_step_hyp_16744
    rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, sub_eq_zero, h_eq_hyp_7576] at hrel
    have h_step_hyp_19980 : aeval X₀ (mvpolyPolyDef_1414 𝓗 a₀ col I) = π I := matrix_linear_eq_lem_4336 𝓗 a₀ col x v I
    rw [h_step_hyp_19980] at hrel
    have hN' : aeval X₀ (mvpolyPolyCardDef_6 𝓗 a₀ E₀ col σ I) = aeval x (𝓗.D E₀) ^ k *
        aeval X₀ (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ) ^ (g - k) * π I / aeval X₀ (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ) := by
      rw [eq_div_iff h_step_hyp_19850, hrel]
      ring
    change aeval X₀ (rename Sum.inl (𝓗.D E₀) * mvpolyPolyCardDef_6 𝓗 a₀ E₀ col σ I) /
      aeval X₀ (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k) = _
    rw [map_mul, map_mul, map_pow, map_pow, h_eq_hyp_7576, hN']
    field_simp <;> ring
  have h_log_le_hyp_1198 : logHeight (x' ∘ Λ.u) = logHeight π := by
    have h : x' ∘ Λ.u = (aeval x (𝓗.D E₀) / aeval X₀ (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ)) • π := funext fun I => h_step_hyp_61118 I
    rw [h, logHeight_smul_eq_logHeight _ (div_ne_zero hPx h_step_hyp_19850)]
  have h_log_height_hyp_12 : logHeight (x' ∘ Λ.target) = logHeight (fun E' => aeval x (𝓗.D E')) +
      ((g - k : ℕ) : ℝ) * logHeight (fun f' => aeval x (𝒞.W f')) := by
    rw [core_arithmetic_eq_lem_3266, logHeight_fun_mul_eq (x := fun E' => aeval x (𝓗.D E')) (y := (fun f' => aeval x (𝒞.W f')) ^ (g - k))
      (fun h => hPx (congrFun h E₀)) (fun h => pow_ne_zero (g - k) hWx (congrFun h f)), logHeight_pow]
  rw [h_log_height_hyp_12, h_log_le_hyp_1198, h_step_hyp_33034] at hineq
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hnum : 0 ≤ logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)| := by
    have := logHeight_nonneg π
    have := logHeight_nonneg (x ∘ Sum.inl)
    linarith
  have log_height_le_lem_26 : (logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)|) / ((G^[11] s : ℕ) + 1 : ℝ) ≤
      (logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)|) / ((s : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left hnum (by positivity)
    have := hG.core_arithmetic_le_lem_262 11 s
    exact_mod_cast Nat.add_le_add_right this 1
  have hC : ((G (G^[11] s) : ℕ) : ℝ) ≤ (G' s : ℝ) := by
    rw [h_eq_hyp_8098]
    exact_mod_cast hG' 12 (by norm_num)
  have hcast : ((g - k : ℕ) : ℝ) = (g : ℝ) - k := Nat.cast_sub hk
  rw [Nat.cast_mul, hcast] at hineq
  push_cast at hineq
  linarith [hineq, log_height_le_lem_26, hC]

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs2204

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836

public theorem convex_measure_eq_lem_6388 : PolynomialRingsNs2204 :=
  PolynomialRingsNs2204.abelian_heights_eq_lem_2112 PolynomialRingsNs2204.sum_eq_lem_528 PolynomialRingsNs2204.mvpoly_poly_prod_exists_lem_10

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
