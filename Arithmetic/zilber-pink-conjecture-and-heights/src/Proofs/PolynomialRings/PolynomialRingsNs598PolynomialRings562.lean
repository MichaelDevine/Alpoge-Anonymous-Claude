import Proofs.ComplexAnalytic.FAckermannBound
import Proofs.PolynomialRings.PolynomialRingsNs1584MvpolyPolyCoeff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.F.PolynomialRingsNs598

open Filter Topology

noncomputable section

def polynomialRingsDef_562 {N : ℕ} (s : ℕ) (u : Fin N → ℂ) : Fin (N - s) → ℂ :=
  fun i => u ⟨s + i, by have := i.isLt; omega⟩

def IsWittSubspaceLtPred2 {N : ℕ} (s : ℕ) (v : Fin (N - s) → ℂ) : Fin N → ℂ :=
  fun i => if h : s ≤ (i : ℕ) then v ⟨i - s, by have := i.isLt; omega⟩ else 0

theorem polynomial_rings_le_lem_738 {N : ℕ} (s : ℕ) (u : Fin N → ℂ) : IsWittSubspaceLtPred2 s (polynomialRingsDef_562 s u) = IsCoreArithmeticLtPred56 s u := by
  funext i
  simp only [IsWittSubspaceLtPred2, polynomialRingsDef_562, IsCoreArithmeticLtPred56]
  by_cases h : s ≤ (i : ℕ)
  · rw [dif_pos h, if_neg (by omega)]
    congr 1
    apply Fin.ext
    show s + ((i : ℕ) - s) = (i : ℕ)
    omega
  · rw [dif_neg h, if_pos (by omega)]

def polynomialRingsDef_1154 {N : ℕ} (s : ℕ) : (Fin (N - s) → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := IsWittSubspaceLtPred2 s
  map_add' a b := by
    funext i
    simp only [IsWittSubspaceLtPred2, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    funext i
    simp only [IsWittSubspaceLtPred2, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def polynomialRingsDef_1108 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ) → ℂ :=
  fun w => φ (w.1, w.2.1, A.symm (IsWittSubspaceLtPred2 s w.2.2))

theorem polynomial_rings_prop_lem_1420 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    {φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hφ : AnalyticAt ℂ φ 0) :
    AnalyticAt ℂ (polynomialRingsDef_1108 s A φ) 0 := by
  let L : ((Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ)) →ₗ[ℂ]
      ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :=
    LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id (A.symm.toLinearMap ∘ₗ polynomialRingsDef_1154 s))
  have h1 : AnalyticAt ℂ (⇑(LinearMap.toContinuousLinearMap L)) 0 :=
    ContinuousLinearMap.analyticAt _ _
  rw [LinearMap.coe_toContinuousLinearMap'] at h1
  have h2 : AnalyticAt ℂ φ (L 0) := by rw [map_zero]; exact hφ
  have h3 : polynomialRingsDef_1108 s A φ = φ ∘ ⇑L := by
    funext w
    simp [polynomialRingsDef_1108, L, polynomialRingsDef_1154]
  rw [h3]
  exact h2.comp h1

def polynomialRingsDef_1002 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ) :=
  (w.1, w.2.1, polynomialRingsDef_562 s (A w.2.2))

theorem cont_prop_lem_92 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) :
    Continuous (polynomialRingsDef_1002 (r := r) (p := p) s A) := by
  have hA : Continuous (fun t : Fin N → ℂ => A t) := A.toLinearMap.continuous_of_finiteDimensional
  have core_arithmetic_eq_lem_15176 : Continuous (fun u : Fin N → ℂ => polynomialRingsDef_562 s u) := continuous_pi fun i => continuous_apply _
  exact continuous_fst.prodMk (continuous_snd.fst.prodMk (core_arithmetic_eq_lem_15176.comp (hA.comp continuous_snd.snd)))

theorem polynomial_rings_prop_lem_1904 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) :
    polynomialRingsDef_1002 (r := r) (p := p) s A 0 = 0 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  simp [polynomialRingsDef_1002, polynomialRingsDef_562]

def MatrixLinearNs1182 {r p N k : ℕ} (J : Fin k → Fin N) (β : Fin k → ℕ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) : ℂ :=
  ∏ i, w.2.2 (J i) ^ β i

theorem polynomial_rings_prop_lem_1208 {r p N k : ℕ} (J : Fin k → Fin N) (β : Fin k → ℕ) :
    AnalyticAt ℂ (MatrixLinearNs1182 (r := r) (p := p) J β) 0 := by
  unfold MatrixLinearNs1182
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  have h : AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.2 (J i)) 0 :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) (J i)).comp
      ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt 0
  exact h.pow _

theorem norm_lt_lem_106 {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] (a : E) (b : F) (c : G) (r : ℝ) (ha : ‖a‖ < r) (hb : ‖b‖ < r)
    (hc : ‖c‖ < r) : ‖(a, b, c)‖ < r := by
  have h1 : ‖(b, c)‖ < r := by rw [Prod.norm_def]; exact max_lt hb hc
  rw [Prod.norm_def]; exact max_lt ha h1

def MatrixLinearNs2108 (k D : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Finset.range (D + 1)

theorem card_iff_lem_24 (k D : ℕ) : (MatrixLinearNs2108 k D).card = (D + 1) ^ k := by
  simp [MatrixLinearNs2108, Fintype.card_piFinset]

theorem mvpoly_poly_iff_lem_26 {k D : ℕ} {β : Fin k → ℕ} : β ∈ MatrixLinearNs2108 k D ↔ ∀ i, β i ≤ D := by
  simp [MatrixLinearNs2108, Fintype.mem_piFinset]

def mvpolyPolySumDef_6 (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) : MvPolynomial (Fin k) ℂ :=
  ∑ β ∈ MatrixLinearNs2108 k D, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
    ((ω β : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, β i))

theorem mvpoly_poly_sum_mem_lem_26 (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (y : Fin k → ℂ) :
    MvPolynomial.eval y (mvpolyPolySumDef_6 k D T ω) =
      ∑ β ∈ MatrixLinearNs2108 k D, (ω β : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, β i) * ∏ i, y i ^ β i := by
  simp only [mvpolyPolySumDef_6, map_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp

theorem polynomial_rings_ne_zero_lem_120 (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (hT : T ≠ 0)
    (h : ∃ β ∈ MatrixLinearNs2108 k D, ω β ≠ 0) : mvpolyPolySumDef_6 k D T ω ≠ 0 := by
  classical
  obtain ⟨h_ne_zero_hyp_1158, h_ne_zero_hyp_1696, coeff_ne_zero_of_val_lem⟩ := h
  intro h0
  have hc := congrArg (fun q => q.coeff (Finsupp.equivFunOnFinite.symm h_ne_zero_hyp_1158)) h0
  rw [MvPolynomial.coeff_zero, mvpolyPolySumDef_6, MvPolynomial.coeff_sum, Finset.sum_eq_single h_ne_zero_hyp_1158] at hc
  · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hc
    have : (ω h_ne_zero_hyp_1158 : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, h_ne_zero_hyp_1158 i) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast coeff_ne_zero_of_val_lem) (pow_ne_zero _ (by exact_mod_cast hT))
    exact this hc
  · intro β _ hβ
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro he
    exact hβ (Finsupp.equivFunOnFinite.symm.injective he)
  · intro h; exact absurd h_ne_zero_hyp_1696 h

theorem tot_deg_le_lem_130 (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) :
    (mvpolyPolySumDef_6 k D T ω).totalDegree ≤ k * D := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_)
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hb := mvpoly_poly_iff_lem_26.1 hβ
  calc ∑ i, id ((Finsupp.equivFunOnFinite.symm β) i) = ∑ i, β i := by simp
    _ ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => hb i
    _ = k * D := by simp

theorem mvpoly_poly_sum_mem_lem (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (y : Fin k → ℂ) (z : Fin k → ℤ)
    (hz : ∀ i, ((T : ℝ) : ℂ) * y i = z i) :
    MvPolynomial.eval y (mvpolyPolySumDef_6 k D T ω) = ((∑ β ∈ MatrixLinearNs2108 k D, ω β * ∏ i, z i ^ β i : ℤ) : ℂ) := by
  rw [mvpoly_poly_sum_mem_lem_26]
  push_cast
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow, hz i]

theorem abs_eq_zero_of_norm_lem (z : ℤ) (h : ‖(z : ℂ)‖ < 1) : z = 0 := by
  rw [Complex.norm_intCast] at h
  have : |z| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.mp this

theorem polynomial_rings_le_lem_614 (k n b : ℕ) (η : ℝ) (hη : 0 < η) (hk : 1 ≤ k) (hb : b ≤ k - 1) :
    ∃ D : ℕ, 8 * n * ⌈(2 * k * D + 3 : ℝ) / η⌉₊ ^ b ≤ (D + 1) ^ k := by
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (2 * k + 3) / η + 1 := ⟨_, rfl⟩
  have hq : 0 ≤ (2 * (k : ℝ) + 3) / η := by positivity
  have h_le_hyp_5660 : 1 ≤ c0 := by rw [hc0]; linarith
  refine ⟨⌈8 * n * c0 ^ (k - 1)⌉₊, ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌈8 * n * c0 ^ (k - 1)⌉₊ := ⟨_, rfl⟩
  rw [← hD]
  have hD1 : (8 * n * c0 ^ (k - 1) : ℝ) ≤ D := by rw [hD]; exact Nat.le_ceil _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn' : (⌈(2 * k * D + 3 : ℝ) / η⌉₊ : ℝ) ≤ c0 * (D + 1) := by
    have h1 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (2 * k * D + 3) / η by positivity)
    have h2 : (2 * k * D + 3 : ℝ) / η ≤ (2 * k + 3) / η * (D + 1) := by
      rw [div_mul_eq_mul_div]
      gcongr
      nlinarith
    have h3 : c0 * (D + 1) = (2 * k + 3) / η * (D + 1) + (D + 1) := by rw [hc0]; ring
    linarith
  have hbase : (1:ℝ) ≤ c0 * (D + 1) := by nlinarith
  have key : ((8 * n * ⌈(2 * k * D + 3 : ℝ) / η⌉₊ ^ b : ℕ) : ℝ) ≤ (((D + 1) ^ k : ℕ) : ℝ) := by
    push_cast
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ 8 * n := by positivity
    calc 8 * (n:ℝ) * (⌈(2 * k * D + 3 : ℝ) / η⌉₊ : ℝ) ^ b ≤ 8 * n * (c0 * (D + 1)) ^ b :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' b) core_arithmetic_le_lem_1142
      _ ≤ 8 * n * (c0 * (D + 1)) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hb) core_arithmetic_le_lem_1142
      _ = 8 * n * c0 ^ (k - 1) * ((D:ℝ) + 1) ^ (k - 1) := by rw [mul_pow]; ring
      _ ≤ ((D:ℝ) + 1) * ((D:ℝ) + 1) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((D:ℝ) + 1) ^ k := by
          rw [← pow_succ']
          congr 1
          omega
  exact_mod_cast key

theorem polynomial_rings_prop_of_norm_abs_lem {ι Γ K : Type} [Fintype Γ] [Fintype K] (B : Finset ι) (ω : ι → ℤ) (τ : ι → ℝ)
    (IsDiffOnDiffNormExistsPred X CombinatoricsGraphNs366 e ε0 : ℝ) (CombinatoricsGraphNs820 : Γ → ℂ) (coreArithmeticDef_584 : K → ℂ) (ch : ι → Γ → K → ℂ) (φv : ι → Γ → ℂ)
    (val_fld_256 : 0 < IsDiffOnDiffNormExistsPred) (hX : 0 ≤ X) (h_step_hyp_39844 : 0 ≤ CombinatoricsGraphNs366) (he : 0 ≤ e)
    (h_le_hyp_8702 : ∀ β ∈ B, 0 ≤ τ β) (hτ : ∀ β ∈ B, τ β ≤ IsDiffOnDiffNormExistsPred) (hω : ∀ β ∈ B, |(ω β : ℝ)| ≤ X)
    (hM : ∀ γ, ‖CombinatoricsGraphNs820 γ‖ ≤ CombinatoricsGraphNs366) (h_step_hyp_45388 : ∀ α, ‖coreArithmeticDef_584 α‖ ≤ 1)
    (hφ : ∀ β ∈ B, ∀ γ, ‖φv β γ - ∑ α, ch β γ α * coreArithmeticDef_584 α‖ ≤ e)
    (hL : ∀ γ α, ‖∑ β ∈ B, (ω β : ℂ) * (((τ β / IsDiffOnDiffNormExistsPred : ℝ) : ℂ) * ch β γ α)‖ ≤ ε0) :
    ‖∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * CombinatoricsGraphNs820 γ‖ ≤
      IsDiffOnDiffNormExistsPred * (Fintype.card Γ * Fintype.card K * (CombinatoricsGraphNs366 * ε0)) +
        B.card * (X * IsDiffOnDiffNormExistsPred * (Fintype.card Γ * (e * CombinatoricsGraphNs366))) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ, Q = ∑ γ, ∑ α, CombinatoricsGraphNs820 γ * coreArithmeticDef_584 α *
      ((IsDiffOnDiffNormExistsPred : ℂ) * ∑ β ∈ B, (ω β : ℂ) * (((τ β / IsDiffOnDiffNormExistsPred : ℝ) : ℂ) * ch β γ α)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℂ, R = ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) *
      ∑ γ, (φv β γ - ∑ α, ch β γ α * coreArithmeticDef_584 α) * CombinatoricsGraphNs820 γ := ⟨_, rfl⟩
  have h_ne_zero_hyp_248 : (IsDiffOnDiffNormExistsPred : ℂ) ≠ 0 := by exact_mod_cast val_fld_256.ne'
  have hQ' : Q = ∑ β ∈ B, ∑ γ, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * coreArithmeticDef_584 α * CombinatoricsGraphNs820 γ) := by
    rw [hQ]
    calc _ = ∑ γ, ∑ α, ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * coreArithmeticDef_584 α * CombinatoricsGraphNs820 γ) := by
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          push_cast
          field_simp
      _ = ∑ γ, ∑ β ∈ B, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * coreArithmeticDef_584 α * CombinatoricsGraphNs820 γ) :=
          Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hsplit : ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * CombinatoricsGraphNs820 γ = Q + R := by
    rw [hQ', hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h1 : ∀ γ, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * coreArithmeticDef_584 α * CombinatoricsGraphNs820 γ) =
        (ω β : ℂ) * (τ β : ℂ) * ((∑ α, ch β γ α * coreArithmeticDef_584 α) * CombinatoricsGraphNs820 γ) := by
      intro γ
      rw [Finset.sum_mul, Finset.mul_sum]
    simp only [h1]
    rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun γ _ => by ring
  have hQb : ‖Q‖ ≤ IsDiffOnDiffNormExistsPred * (Fintype.card Γ * Fintype.card K * (CombinatoricsGraphNs366 * ε0)) := by
    rw [hQ]
    calc ‖∑ γ, ∑ α, CombinatoricsGraphNs820 γ * coreArithmeticDef_584 α *
          ((IsDiffOnDiffNormExistsPred : ℂ) * ∑ β ∈ B, (ω β : ℂ) * (((τ β / IsDiffOnDiffNormExistsPred : ℝ) : ℂ) * ch β γ α))‖
        ≤ ∑ h_sum_hyp_148 : Γ, ∑ _α : K, CombinatoricsGraphNs366 * (IsDiffOnDiffNormExistsPred * ε0) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos val_fld_256]
          have h1 : ‖CombinatoricsGraphNs820 γ‖ * ‖coreArithmeticDef_584 α‖ ≤ CombinatoricsGraphNs366 := by
            calc ‖CombinatoricsGraphNs820 γ‖ * ‖coreArithmeticDef_584 α‖ ≤ CombinatoricsGraphNs366 * 1 := mul_le_mul (hM γ) (h_step_hyp_45388 α) (norm_nonneg _) h_step_hyp_39844
              _ = CombinatoricsGraphNs366 := mul_one _
          have h2 : IsDiffOnDiffNormExistsPred * ‖∑ β ∈ B, (ω β : ℂ) * (((τ β / IsDiffOnDiffNormExistsPred : ℝ) : ℂ) * ch β γ α)‖ ≤ IsDiffOnDiffNormExistsPred * ε0 :=
            mul_le_mul_of_nonneg_left (hL γ α) val_fld_256.le
          exact mul_le_mul h1 h2 (by positivity) h_step_hyp_39844
      _ = IsDiffOnDiffNormExistsPred * (Fintype.card Γ * Fintype.card K * (CombinatoricsGraphNs366 * ε0)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hRb : ‖R‖ ≤ B.card * (X * IsDiffOnDiffNormExistsPred * (Fintype.card Γ * (e * CombinatoricsGraphNs366))) := by
    rw [hR]
    have h_abs_hyp_36 : ∀ β ∈ B, ‖(ω β : ℂ) * (τ β : ℂ) *
        ∑ γ, (φv β γ - ∑ α, ch β γ α * coreArithmeticDef_584 α) * CombinatoricsGraphNs820 γ‖ ≤ X * IsDiffOnDiffNormExistsPred * (Fintype.card Γ * (e * CombinatoricsGraphNs366)) := by
      intro β hβ
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (h_le_hyp_8702 β hβ)]
      have hs : ‖∑ γ, (φv β γ - ∑ α, ch β γ α * coreArithmeticDef_584 α) * CombinatoricsGraphNs820 γ‖ ≤ Fintype.card Γ * (e * CombinatoricsGraphNs366) := by
        calc _ ≤ ∑ h_sum_hyp_148 : Γ, e * CombinatoricsGraphNs366 := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
              rw [norm_mul]
              exact mul_le_mul (hφ β hβ γ) (hM γ) (norm_nonneg _) he
          _ = Fintype.card Γ * (e * CombinatoricsGraphNs366) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h1 : |(ω β : ℝ)| * τ β ≤ X * IsDiffOnDiffNormExistsPred := mul_le_mul (hω β hβ) (hτ β hβ) (h_le_hyp_8702 β hβ) hX
      exact mul_le_mul h1 hs (norm_nonneg _) (mul_nonneg hX val_fld_256.le)
    calc _ ≤ ∑ β ∈ B, ‖(ω β : ℂ) * (τ β : ℂ) *
          ∑ γ, (φv β γ - ∑ α, ch β γ α * coreArithmeticDef_584 α) * CombinatoricsGraphNs820 γ‖ := norm_sum_le _ _
      _ ≤ ∑ _β ∈ B, X * IsDiffOnDiffNormExistsPred * (Fintype.card Γ * (e * CombinatoricsGraphNs366)) := Finset.sum_le_sum h_abs_hyp_36
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hQb hRb)

theorem polynomial_rings_eq_lem_4340 (hF : IsComplexAnalyticExistsPred66) : ArtinGaloisNs94 := by
  intro h_sum_hyp_216 N ℓ s k T hT S π A P h_exists_hyp_322 h_step_hyp_20566 hk hsk J h_step_hyp_52666 hInt
  obtain ⟨-, -, h_step_hyp_17662, -⟩ := h_sum_hyp_216
  obtain ⟨η, hη, h_step_hyp_15360⟩ := h_exists_hyp_322
  obtain ⟨hsN, h_step_hyp_14174, h_step_hyp_1460⟩ := h_step_hyp_20566
  have h_eq_hyp_6574 : IsComplexAnalyticPropPred2 A P := ⟨hsN, fun j => ⟨(h_step_hyp_1460 j).1, (h_step_hyp_1460 j).2.1, (h_step_hyp_1460 j).2.2.1⟩⟩
  obtain ⟨n, M, hM, h_mem_hyp_2074⟩ := hF π.r π.p N s A P h_eq_hyp_6574
  have hb : N - s ≤ k - 1 := by omega
  obtain ⟨D, hD⟩ := polynomial_rings_le_lem_614 k n (N - s) η hη hk hb
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n' = ⌈(2 * k * D + 3 : ℝ) / η⌉₊ := ⟨_, rfl⟩
  rw [← hn'] at hD
  have h_lt_hyp_634 : 0 < n' := by rw [hn']; exact Nat.ceil_pos.2 (by positivity)
  have h_le_hyp_7842 : (2 * k * D + 3 : ℝ) ≤ η * n' := by
    have := Nat.le_ceil ((2 * k * D + 3 : ℝ) / η)
    rw [← hn', div_le_iff₀ hη] at this
    linarith
  refine ⟨k * D, ?_⟩
  choose φ H hφ hH h_zmod_eq_hyp_14 using fun β : Fin k → ℕ =>
    h_mem_hyp_2074 (MatrixLinearNs1182 (r := π.r) (p := π.p) J β) (polynomial_rings_prop_lem_1208 J β)
  choose C c h_step_hyp_61688 hCe using fun (β : Fin k → ℕ) (γ : Fin n) =>
    h_step_hyp_17662 (Fin π.r) (Fin π.p) (Fin (N - s)) (polynomialRingsDef_1108 s A (φ β γ)) (polynomial_rings_prop_lem_1420 s A (hφ β γ).1) n'
  have e1 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ γ, ‖M γ w‖ ≤ ‖M γ 0‖ + 1 := by
    rw [Filter.eventually_all]
    intro γ
    exact ((hM γ).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).mono
      fun w hw => hw.le
  have e2 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ β ∈ MatrixLinearNs2108 k D,
      MatrixLinearNs1182 J β w = ∑ γ, φ β γ w * M γ w + ∑ j, H β j w * P j w :=
    (Filter.eventually_all_finset _).2 fun β _ => h_zmod_eq_hyp_14 β
  have matrix_linear_eq_lem_9940 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ β ∈ MatrixLinearNs2108 k D, ∀ γ,
      φ β γ w = polynomialRingsDef_1108 s A (φ β γ) (polynomialRingsDef_1002 s A w) := by
    refine (Filter.eventually_all_finset _).2 fun β _ => Filter.eventually_all.2 fun γ => ?_
    refine (hφ β γ).2.mono fun w hw => ?_
    rw [hw]
    simp only [polynomialRingsDef_1108, polynomialRingsDef_1002, polynomial_rings_le_lem_738]
  have matrix_linear_eq_lem_662 := (Filter.eventually_all_finset (MatrixLinearNs2108 k D)).2 fun β _ =>
    Filter.eventually_all.2 fun γ =>
      ((cont_prop_lem_92 (r := π.r) (p := π.p) s A).tendsto' 0 0 (polynomial_rings_prop_lem_1904 s A)).eventually (hCe β γ)
  obtain ⟨ε, hε, h_step_hyp_19706⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (matrix_linear_eq_lem_9940.and matrix_linear_eq_lem_662)))
  obtain ⟨h_step_hyp_28228, h_step_hyp_13248⟩ : ∃ h_step_hyp_28228 : ℝ, h_step_hyp_28228 = ∑ β ∈ MatrixLinearNs2108 k D, ∑ γ, |C β γ| := ⟨_, rfl⟩
  have h_le_hyp_6862 : 0 ≤ h_step_hyp_28228 := by rw [h_step_hyp_13248]; positivity
  have h_le_hyp_9172 : ∀ β ∈ MatrixLinearNs2108 k D, ∀ γ, |C β γ| ≤ h_step_hyp_28228 := by
    intro β hβ γ
    rw [h_step_hyp_13248]
    calc |C β γ| ≤ ∑ γ', |C β γ'| :=
          Finset.single_le_sum (f := fun γ' => |C β γ'|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ γ)
      _ ≤ ∑ β' ∈ MatrixLinearNs2108 k D, ∑ γ', |C β' γ'| :=
          Finset.single_le_sum (f := fun β' => ∑ γ', |C β' γ'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hβ
  obtain ⟨h_step_hyp_37344, h_step_hyp_30306⟩ : ∃ h_step_hyp_37344 : ℝ, h_step_hyp_37344 = ∑ γ, (‖M γ 0‖ + 1) := ⟨_, rfl⟩
  have h_le_hyp_15428 : 0 ≤ h_step_hyp_37344 := by rw [h_step_hyp_30306]; positivity
  have h_norm_le_hyp_156 : ∀ γ, ‖M γ 0‖ + 1 ≤ h_step_hyp_37344 := fun γ => by
    rw [h_step_hyp_30306]
    exact Finset.single_le_sum (f := fun γ' => ‖M γ' 0‖ + 1) (fun _ _ => by positivity)
      (Finset.mem_univ γ)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ‖LinearMap.toContinuousLinearMap A.toLinearMap‖ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact norm_nonneg _
  have h_le_hyp_8720 : ∀ t : Fin N → ℂ, ‖A t‖ ≤ a * ‖t‖ := fun t => by
    rw [ha]
    have := (LinearMap.toContinuousLinearMap A.toLinearMap).le_opNorm t
    simpa using this
  obtain ⟨core_arithmetic_le_lem_3520, h_le_hyp_3448⟩ : ∃ core_arithmetic_le_lem_3520 : ℕ, core_arithmetic_le_lem_3520 = (D + 1) ^ k := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = n * n' ^ (N - s) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = 4 * Q * h_step_hyp_37344 + 2 * core_arithmetic_le_lem_3520 * h_step_hyp_28228 + 7 := ⟨_, rfl⟩
  have h_le_hyp_7092 : 0 ≤ c1 := by rw [hc1]; positivity
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = core_arithmetic_le_lem_3520 * (c1 * (n * (h_step_hyp_37344 * (h_step_hyp_28228 * (a ^ n' + 1))))) := ⟨_, rfl⟩
  have h_le_hyp_9126 : 0 ≤ K0 := by rw [hK0]; positivity
  have h_step_hyp_19836 : ∀ c' : ℝ, 0 < c' → Tendsto (fun m => T m ^ (-c')) PolynomialRingsNs2228 (𝓝 0) :=
    fun c' hc' => (tendsto_rpow_neg_atTop hc').comp hT
  have h_step_hyp_27326 : 0 < η * n' := mul_pos hη (by exact_mod_cast h_lt_hyp_634)
  have matrix_linear_prop_of_mvpoly_poly_lem_276 : ∀ᶠ m in PolynomialRingsNs2228, max 1 (2 * K0 + 1) ≤ T m := hT.eventually_ge_atTop _
  have polynomial_rings_eq_of_mvpoly_poly_lem_288 : ∀ᶠ m in PolynomialRingsNs2228, ‖π.lam m‖ < ε := by
    have := π.tendsto_eventually_lem_16.eventually (Metric.ball_mem_nhds (0 : Fin π.r → ℂ) hε)
    exact this.mono fun m hm => by simpa [Metric.mem_ball, dist_zero_right] using hm
  have ideal_lt_lem_4 : ∀ᶠ m in PolynomialRingsNs2228, T m ^ (-η) < min ε (1 / (a + 1)) :=
    (tendsto_order.1 (h_step_hyp_19836 η hη)).2 _ (lt_min hε (by positivity))
  have h_eventually_hyp_26 : ∀ᶠ m in PolynomialRingsNs2228, T m ^ (-(η * n')) < ε := (tendsto_order.1 (h_step_hyp_19836 _ h_step_hyp_27326)).2 ε hε
  have h_norm_eventually_hyp : ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, ‖x.1‖ ≤ T m ^ (-η) := h_step_hyp_15360
  have h_norm_eventually_hyp_2 : ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, ‖π.nu_2 m x.2‖ ≤ T m ^ (-(η * n')) := h_step_hyp_14174 (η * n')
  have h_eventually_hyp_112 : ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, IsComplexAnalyticExistsPred54 T J m x := hInt
  have h_eventually_hyp_124 : ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, ∀ j, P j (π.arg m x) = 0 := by
    have := Filter.eventually_all.2 fun j => (h_step_hyp_1460 j).2.2.2
    exact this.mono fun m hm x hx j => (hm j x hx).1
  filter_upwards [matrix_linear_prop_of_mvpoly_poly_lem_276, polynomial_rings_eq_of_mvpoly_poly_lem_288, ideal_lt_lem_4, h_eventually_hyp_26, h_norm_eventually_hyp, h_norm_eventually_hyp_2, h_eventually_hyp_112, h_eventually_hyp_124] with m h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98
  have val_fld_5822 : 1 ≤ T m := le_trans (le_max_left _ _) h1
  have hTK : 2 * K0 + 1 ≤ T m := le_trans (le_max_right _ _) h1
  have val_fld_2864 : 0 < T m := by linarith
  obtain ⟨IsDiffOnDiffNormExistsPred, val_fld_256⟩ : ∃ IsDiffOnDiffNormExistsPred : ℝ, IsDiffOnDiffNormExistsPred = T m ^ (k * D) := ⟨_, rfl⟩
  have h_le_hyp_2408 : 1 ≤ IsDiffOnDiffNormExistsPred := by rw [val_fld_256]; exact one_le_pow₀ val_fld_5822
  have hτ : ∀ β ∈ MatrixLinearNs2108 k D, T m ^ (∑ i, β i) ≤ IsDiffOnDiffNormExistsPred := by
    intro β hβ
    rw [val_fld_256]
    apply pow_le_pow_right₀ val_fld_5822
    calc ∑ i, β i ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => mvpoly_poly_iff_lem_26.1 hβ i
      _ = k * D := by simp
  have hw0 : dist ((π.lam m, 0, 0) : π.W N) 0 < ε := by
    rw [dist_zero_right]
    exact norm_lt_lem_106 _ _ _ _ h2 (by simpa using hε) (by simpa using hε)
  have hcb : ∀ β ∈ MatrixLinearNs2108 k D, ∀ γ α, ‖c β γ α (π.lam m)‖ ≤ h_step_hyp_28228 := fun β hβ γ α =>
    (((h_step_hyp_19706 hw0).2.2.2 β hβ γ).1 α).trans ((le_abs_self _).trans (h_le_hyp_9172 β hβ γ))
  obtain ⟨ch, hch⟩ : ∃ ch : (Fin k → ℕ) → Fin n → (Fin (N - s) → Fin n') → ℂ,
      ch = fun β γ α => if ∑ i, (α i : ℕ) < n' then c β γ α (π.lam m) else 0 := ⟨_, rfl⟩
  obtain ⟨τ, h_step_hyp_3828⟩ : ∃ τ : (Fin k → ℕ) → ℝ, τ = fun β => T m ^ (∑ i, β i) := ⟨_, rfl⟩
  obtain ⟨cf, h_step_hyp_10284⟩ : ∃ cf : Fin n × (Fin (N - s) → Fin n') → (Fin k → ℕ) → ℂ,
      cf = fun q β => (((τ β / IsDiffOnDiffNormExistsPred : ℝ)) : ℂ) * ch β q.1 q.2 := ⟨_, rfl⟩
  have h_step_hyp_27886 : ∀ β ∈ MatrixLinearNs2108 k D, ∀ γ α, ‖ch β γ α‖ ≤ h_step_hyp_28228 := by
    intro β hβ γ α
    rw [hch]
    beta_reduce
    split_ifs
    · exact hcb β hβ γ α
    · simpa using h_le_hyp_6862
  have h_le_hyp_8384 : ∀ β ∈ MatrixLinearNs2108 k D, 0 ≤ τ β := fun β _ => by rw [h_step_hyp_3828]; exact pow_nonneg val_fld_2864.le _
  have hτ' : ∀ β ∈ MatrixLinearNs2108 k D, τ β ≤ IsDiffOnDiffNormExistsPred := fun β hβ => by rw [h_step_hyp_3828]; exact hτ β hβ
  have hcf : ∀ q, ∀ β ∈ MatrixLinearNs2108 k D, ‖cf q β‖ ≤ h_step_hyp_28228 := by
    intro q β hβ
    rw [h_step_hyp_10284]
    beta_reduce
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have matrix_linear_le_lem_662 : |τ β / IsDiffOnDiffNormExistsPred| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (h_le_hyp_8384 β hβ) (by linarith))]
      exact (div_le_one (by linarith)).2 (hτ' β hβ)
    exact (mul_le_mul matrix_linear_le_lem_662 (h_step_hyp_27886 β hβ q.1 q.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h_le_hyp_8906 : 0 ≤ 4 * IsDiffOnDiffNormExistsPred * Q * h_step_hyp_37344 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg Q)) h_le_hyp_15428
  have h_le_hyp_7536 : 0 ≤ 2 * (core_arithmetic_le_lem_3520 : ℝ) * h_step_hyp_28228 := mul_nonneg (by positivity) h_le_hyp_6862
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈4 * IsDiffOnDiffNormExistsPred * Q * h_step_hyp_37344 + 2 * core_arithmetic_le_lem_3520 * h_step_hyp_28228 + 6⌉₊ := ⟨_, rfl⟩
  have h_le_hyp_540 : 4 * IsDiffOnDiffNormExistsPred * Q * h_step_hyp_37344 + 2 * core_arithmetic_le_lem_3520 * h_step_hyp_28228 + 6 ≤ X := by rw [hX]; exact Nat.le_ceil _
  have h_lt_hyp_52 : (X : ℝ) < 4 * IsDiffOnDiffNormExistsPred * Q * h_step_hyp_37344 + 2 * core_arithmetic_le_lem_3520 * h_step_hyp_28228 + 6 + 1 := by
    rw [hX]; exact Nat.ceil_lt_add_one (by linarith)
  have h_step_hyp_62182 : (6 : ℝ) ≤ X := by linarith
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have h_eq_hyp_5888 : Fintype.card (Fin n × (Fin (N - s) → Fin n')) = Q := by
    rw [hQ]; simp [Fintype.card_prod]
  have hBc : (MatrixLinearNs2108 k D).card = core_arithmetic_le_lem_3520 := by rw [h_le_hyp_3448]; exact card_iff_lem_24 k D
  have hcard := PolynomialRingsNs360.H.PolynomialRingsNs1584.polynomial_rings_lt_lem_10 X (MatrixLinearNs2108 k D).card
    (2 * Fintype.card (Fin n × (Fin (N - s) → Fin n'))) h_step_hyp_28228 h_le_hyp_6862 hX1
    (by rw [hBc]; linarith)
    (by
      rw [hBc, h_eq_hyp_5888, h_le_hyp_3448, hQ]
      calc 4 * (2 * (n * n' ^ (N - s))) = 8 * n * n' ^ (N - s) := by ring
        _ ≤ _ := hD)
    (by rw [hBc, h_le_hyp_3448]; exact Nat.one_le_pow _ _ (Nat.succ_pos _))
  obtain ⟨ω, h_step_hyp_53440, h_step_hyp_37126, h_mem_hyp_254⟩ := PolynomialRingsNs360.H.PolynomialRingsNs1584.norm_abs_exists_of_card_lem (MatrixLinearNs2108 k D) cf h_step_hyp_28228 hcf X hX1 hcard
  refine ⟨mvpolyPolySumDef_6 k D (T m) ω, polynomial_rings_ne_zero_lem_120 k D (T m) ω val_fld_2864.ne' h_step_hyp_53440, tot_deg_le_lem_130 k D (T m) ω, ?_⟩
  intro x hx
  choose z hz using h7 x hx
  have hint := mvpoly_poly_sum_mem_lem k D (T m) ω (fun i => x.1 (J i)) z hz
  have h_le_hyp_12450 : dist (π.arg m x) 0 < ε := by
    rw [dist_zero_right]
    exact norm_lt_lem_106 _ _ _ _ h2 ((core_arithmetic_eq_lem_23628 x hx).trans_lt h4)
      ((h5 x hx).trans_lt (h3.trans_le (min_le_left _ _)))
  obtain ⟨hMb, mvpoly_poly_submodule_exists_lem_6, core_arithmetic_prop_of_abs_lem_6, h_step_hyp_46168⟩ := h_step_hyp_19706 h_le_hyp_12450
  have core_arithmetic_eq_lem_15176 : ‖polynomialRingsDef_562 s (A x.1)‖ ≤ a * T m ^ (-η) := by
    have h_eq_hyp_8490 : ‖polynomialRingsDef_562 s (A x.1)‖ ≤ ‖A x.1‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (A x.1) _
    exact h_eq_hyp_8490.trans ((h_le_hyp_8720 x.1).trans (mul_le_mul_of_nonneg_left (h5 x hx) ha0))
  have hv1 : ‖polynomialRingsDef_562 s (A x.1)‖ ≤ 1 := by
    have h_eq_hyp_9622 : T m ^ (-η) < 1 / (a + 1) := h3.trans_le (min_le_right _ _)
    have hpos : 0 ≤ T m ^ (-η) := Real.rpow_nonneg val_fld_2864.le _
    rw [lt_div_iff₀ (by linarith)] at h_eq_hyp_9622
    have h_eq_hyp_32 : T m ^ (-η) * (a + 1) = a * T m ^ (-η) + T m ^ (-η) := by ring
    have : a * T m ^ (-η) ≤ 1 := by linarith
    exact core_arithmetic_eq_lem_15176.trans this
  have zmodDef_48 : MvPolynomial.eval (fun i => x.1 (J i)) (mvpolyPolySumDef_6 k D (T m) ω) =
      ∑ β ∈ MatrixLinearNs2108 k D, (ω β : ℂ) * ((T m ^ (∑ i, β i) : ℝ) : ℂ) *
        ∑ γ, φ β γ (π.arg m x) * M γ (π.arg m x) := by
    rw [mvpoly_poly_sum_mem_lem_26]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hs := mvpoly_poly_submodule_exists_lem_6 β hβ
    have h_step_hyp_21172 : ∑ j, H β j (π.arg m x) * P j (π.arg m x) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [h_dvd_hyp_98 x hx j, mul_zero]
    rw [h_step_hyp_21172, add_zero] at hs
    rw [← hs]
    simp only [MatrixLinearNs1182, ConvexMeasureNs1122.arg]
    push_cast
    ring
  obtain ⟨coreArithmeticDef_584, h_step_hyp_6184⟩ : ∃ coreArithmeticDef_584 : (Fin (N - s) → Fin n') → ℂ,
      coreArithmeticDef_584 = fun α => ∏ i, polynomialRingsDef_562 s (A x.1) i ^ (α i : ℕ) := ⟨_, rfl⟩
  obtain ⟨CombinatoricsGraphNs820, h_step_hyp_10468⟩ : ∃ CombinatoricsGraphNs820 : Fin n → ℂ, CombinatoricsGraphNs820 = fun γ => M γ (π.arg m x) := ⟨_, rfl⟩
  obtain ⟨φv, h_step_hyp_13608⟩ : ∃ φv : (Fin k → ℕ) → Fin n → ℂ, φv = fun β γ => φ β γ (π.arg m x) :=
    ⟨_, rfl⟩
  have h_step_hyp_45388 : ∀ α, ‖coreArithmeticDef_584 α‖ ≤ 1 := by
    intro α
    rw [h_step_hyp_6184]
    beta_reduce
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans hv1)
  have h_step_hyp_61964 : ∀ γ, ‖CombinatoricsGraphNs820 γ‖ ≤ h_step_hyp_37344 := fun γ => by
    rw [h_step_hyp_10468]; exact (hMb γ).trans (h_norm_le_hyp_156 γ)
  have he0 : 0 ≤ h_step_hyp_28228 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) :=
    mul_nonneg h_le_hyp_6862 (add_nonneg (pow_nonneg (mul_nonneg ha0 (Real.rpow_nonneg val_fld_2864.le _)) _)
      (Real.rpow_nonneg val_fld_2864.le _))
  have h_step_hyp_20040 : ∀ β ∈ MatrixLinearNs2108 k D, ∀ γ, ‖φv β γ - ∑ α, ch β γ α * coreArithmeticDef_584 α‖ ≤
      h_step_hyp_28228 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) := by
    intro β hβ γ
    have hT' := (h_step_hyp_46168 β hβ γ).2
    beta_reduce at hT'
    rw [← core_arithmetic_prop_of_abs_lem_6 β hβ γ] at hT'
    have hsum : ∑ α, ch β γ α * coreArithmeticDef_584 α = ∑ α : Fin (N - s) → Fin n',
        (if ∑ i, (α i : ℕ) < n' then c β γ α (polynomialRingsDef_1002 s A (π.arg m x)).1 *
          ∏ i, (polynomialRingsDef_1002 s A (π.arg m x)).2.2 i ^ (α i : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hch, h_step_hyp_6184]
      beta_reduce
      split_ifs <;> simp [polynomialRingsDef_1002, ConvexMeasureNs1122.arg]
    rw [hsum, h_step_hyp_13608]
    beta_reduce
    refine hT'.trans ?_
    have h_eq_hyp_2426 : ‖(polynomialRingsDef_1002 s A (π.arg m x)).2.1‖ ≤ T m ^ (-(η * n')) := core_arithmetic_eq_lem_23628 x hx
    have h_eq_hyp_9068 : ‖(polynomialRingsDef_1002 s A (π.arg m x)).2.2‖ ^ n' ≤ (a * T m ^ (-η)) ^ n' :=
      pow_le_pow_left₀ (norm_nonneg _) core_arithmetic_eq_lem_15176 n'
    have hpos : 0 ≤ ‖(polynomialRingsDef_1002 s A (π.arg m x)).2.2‖ ^ n' + ‖(polynomialRingsDef_1002 s A (π.arg m x)).2.1‖ := by
      positivity
    calc C β γ * (‖(polynomialRingsDef_1002 s A (π.arg m x)).2.2‖ ^ n' + ‖(polynomialRingsDef_1002 s A (π.arg m x)).2.1‖)
        ≤ h_step_hyp_28228 * (‖(polynomialRingsDef_1002 s A (π.arg m x)).2.2‖ ^ n' + ‖(polynomialRingsDef_1002 s A (π.arg m x)).2.1‖) :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h_le_hyp_9172 β hβ γ)) hpos
      _ ≤ h_step_hyp_28228 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) :=
          mul_le_mul_of_nonneg_left (add_le_add h_eq_hyp_9068 h_eq_hyp_2426) h_le_hyp_6862
  have h_abs_mem_hyp_8 : ∀ β ∈ MatrixLinearNs2108 k D, |(ω β : ℝ)| ≤ (X : ℝ) := fun β _ => by exact_mod_cast h_step_hyp_37126 β
  have hL : ∀ γ α, ‖∑ β ∈ MatrixLinearNs2108 k D, (ω β : ℂ) * (((τ β / IsDiffOnDiffNormExistsPred : ℝ) : ℂ) * ch β γ α)‖ ≤ 2 / X := by
    intro γ α
    have h := h_mem_hyp_254 (γ, α)
    rw [h_step_hyp_10284] at h
    exact h
  have h_norm_lt_hyp_26 := polynomial_rings_prop_of_norm_abs_lem (MatrixLinearNs2108 k D) ω τ IsDiffOnDiffNormExistsPred X h_step_hyp_37344
    (h_step_hyp_28228 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n')))) (2 / X) CombinatoricsGraphNs820 coreArithmeticDef_584 ch φv
    (by linarith) (Nat.cast_nonneg _) h_le_hyp_15428 he0 h_le_hyp_8384 hτ' h_abs_mem_hyp_8 h_step_hyp_61964 h_step_hyp_45388 h_step_hyp_20040 hL
  have h_mvpoly_poly_hyp_94 : MvPolynomial.eval (fun i => x.1 (J i)) (mvpolyPolySumDef_6 k D (T m) ω) =
      ∑ β ∈ MatrixLinearNs2108 k D, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * CombinatoricsGraphNs820 γ := by
    rw [zmodDef_48, h_step_hyp_3828, h_step_hyp_13608, h_step_hyp_10468]
  rw [← h_mvpoly_poly_hyp_94] at h_norm_lt_hyp_26
  have h_le_hyp_15204 : Fintype.card (Fin (N - s) → Fin n') = n' ^ (N - s) := by simp
  rw [Fintype.card_fin, h_le_hyp_15204, hBc] at h_norm_lt_hyp_26
  have h_norm_lt_hyp_42 : (0 : ℝ) < X := by linarith
  have h_eq_hyp_6570 : (Q : ℝ) = n * n' ^ (N - s) := by rw [hQ]; push_cast; ring
  have finrank_card_le_lem_54 : IsDiffOnDiffNormExistsPred * ((n : ℝ) * (n' : ℝ) ^ (N - s) * (h_step_hyp_37344 * (2 / X))) ≤ 1 / 2 := by
    rw [show IsDiffOnDiffNormExistsPred * ((n : ℝ) * (n' : ℝ) ^ (N - s) * (h_step_hyp_37344 * (2 / X))) = 2 * (IsDiffOnDiffNormExistsPred * Q * h_step_hyp_37344) / X by
      rw [h_eq_hyp_6570]; field_simp]
    rw [div_le_iff₀ h_norm_lt_hyp_42]
    linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T m ^ (-(η * n')) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg val_fld_2864.le _
  have h_eq_hyp_5180 : (a * T m ^ (-η)) ^ n' = a ^ n' * u := by
    rw [mul_pow, hu, ← Real.rpow_natCast (T m ^ (-η)), ← Real.rpow_mul val_fld_2864.le]
    congr 2
    ring
  have h_step_hyp_4510 : u * T m ^ (2 * (k * D) + 3) ≤ 1 := by
    have hle : u ≤ T m ^ (-((2 * (k * D) + 3 : ℕ) : ℝ)) := by
      rw [hu]
      apply Real.rpow_le_rpow_of_exponent_le val_fld_5822
      push_cast
      linarith
    rw [Real.rpow_neg val_fld_2864.le, Real.rpow_natCast] at hle
    have hp : 0 < T m ^ (2 * (k * D) + 3) := pow_pos val_fld_2864 _
    calc u * T m ^ (2 * (k * D) + 3) ≤ (T m ^ (2 * (k * D) + 3))⁻¹ * T m ^ (2 * (k * D) + 3) :=
          mul_le_mul_of_nonneg_right hle hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have h_card_eq_hyp_30 : (X : ℝ) ≤ c1 * IsDiffOnDiffNormExistsPred := by
    have h7 : 2 * (core_arithmetic_le_lem_3520 : ℝ) * h_step_hyp_28228 + 7 ≤ (2 * core_arithmetic_le_lem_3520 * h_step_hyp_28228 + 7) * IsDiffOnDiffNormExistsPred :=
      le_mul_of_one_le_right (by linarith) h_le_hyp_2408
    have h_dvd_hyp_98 : c1 * IsDiffOnDiffNormExistsPred = 4 * IsDiffOnDiffNormExistsPred * Q * h_step_hyp_37344 + (2 * core_arithmetic_le_lem_3520 * h_step_hyp_28228 + 7) * IsDiffOnDiffNormExistsPred := by rw [hc1]; ring
    linarith
  have matrix_linear_exists_lem_400 : (core_arithmetic_le_lem_3520 : ℝ) * (X * IsDiffOnDiffNormExistsPred * (n * (h_step_hyp_28228 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) * h_step_hyp_37344)))
      < 1 / 2 := by
    rw [h_eq_hyp_5180, ← hu]
    have hy0 : 0 ≤ IsDiffOnDiffNormExistsPred ^ 2 * u := by positivity
    have hyT : IsDiffOnDiffNormExistsPred ^ 2 * u * T m ≤ 1 := by
      have h_le_hyp_5804 : T m ≤ T m ^ 3 := le_self_pow₀ val_fld_5822 (by norm_num)
      calc IsDiffOnDiffNormExistsPred ^ 2 * u * T m ≤ IsDiffOnDiffNormExistsPred ^ 2 * u * T m ^ 3 := mul_le_mul_of_nonneg_left h_le_hyp_5804 hy0
        _ = u * T m ^ (2 * (k * D) + 3) := by rw [val_fld_256]; ring
        _ ≤ 1 := h_step_hyp_4510
    have h_cont_hyp_52 : (core_arithmetic_le_lem_3520 : ℝ) * (X * IsDiffOnDiffNormExistsPred * (n * (h_step_hyp_28228 * (a ^ n' * u + u) * h_step_hyp_37344))) ≤ K0 * (IsDiffOnDiffNormExistsPred ^ 2 * u) := by
      rw [hK0]
      have h_prod_mem_hyp_4 : 0 ≤ (core_arithmetic_le_lem_3520 : ℝ) * (IsDiffOnDiffNormExistsPred * (n * (h_step_hyp_28228 * (a ^ n' * u + u) * h_step_hyp_37344))) := by positivity
      calc (core_arithmetic_le_lem_3520 : ℝ) * (X * IsDiffOnDiffNormExistsPred * (n * (h_step_hyp_28228 * (a ^ n' * u + u) * h_step_hyp_37344)))
          = (X : ℝ) * ((core_arithmetic_le_lem_3520 : ℝ) * (IsDiffOnDiffNormExistsPred * (n * (h_step_hyp_28228 * (a ^ n' * u + u) * h_step_hyp_37344)))) := by ring
        _ ≤ (c1 * IsDiffOnDiffNormExistsPred) * ((core_arithmetic_le_lem_3520 : ℝ) * (IsDiffOnDiffNormExistsPred * (n * (h_step_hyp_28228 * (a ^ n' * u + u) * h_step_hyp_37344)))) :=
          mul_le_mul_of_nonneg_right h_card_eq_hyp_30 h_prod_mem_hyp_4
        _ = _ := by ring
    refine h_cont_hyp_52.trans_lt ?_
    by_contra hcon
    push Not at hcon
    have hA1 := mul_le_mul_of_nonneg_right hcon (show (0 : ℝ) ≤ T m by linarith)
    have hA2 : K0 * (IsDiffOnDiffNormExistsPred ^ 2 * u) * T m ≤ K0 := by
      rw [mul_assoc]; exact mul_le_of_le_one_right h_le_hyp_9126 hyT
    linarith
  have hlt : ‖MvPolynomial.eval (fun i => x.1 (J i)) (mvpolyPolySumDef_6 k D (T m) ω)‖ < 1 := by
    push_cast at h_norm_lt_hyp_26
    refine h_norm_lt_hyp_26.trans_lt ?_
    linarith
  rw [hint] at hlt ⊢
  rw [abs_eq_zero_of_norm_lem _ hlt, Int.cast_zero]

end

end TensorLiouvilleNs66.F.PolynomialRingsNs598
