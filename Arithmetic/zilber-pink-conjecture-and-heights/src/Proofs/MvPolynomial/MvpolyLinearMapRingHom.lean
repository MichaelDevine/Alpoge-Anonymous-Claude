import Proofs.MvPolynomial.MvpolyMatrixDet53
import Proofs.MvPolynomial.MvpolySubalgebraComplex

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.F.MvpolyLinearMapNs

open Filter Topology

noncomputable section

def aux_sym_5049 {N : ℕ} (s : ℕ) (u : Fin N → ℂ) : Fin (N - s) → ℂ :=
  fun i => u ⟨s + i, by have := i.isLt; omega⟩

def aux_sym_287 {N : ℕ} (s : ℕ) (v : Fin (N - s) → ℂ) : Fin N → ℂ :=
  fun i => if h : s ≤ (i : ℕ) then v ⟨i - s, by have := i.isLt; omega⟩ else 0

theorem eq_of_complex_lem_413 {N : ℕ} (s : ℕ) (u : Fin N → ℂ) : aux_sym_287 s (aux_sym_5049 s u) = aux_sym_6659 s u := by
  funext i
  simp only [aux_sym_287, aux_sym_5049, aux_sym_6659]
  by_cases h : s ≤ (i : ℕ)
  · rw [dif_pos h, if_neg (by omega)]
    congr 1
    apply Fin.ext
    show s + ((i : ℕ) - s) = (i : ℕ)
    omega
  · rw [dif_neg h, if_pos (by omega)]

def linearMapRingHomComplexDef_4 {N : ℕ} (s : ℕ) : (Fin (N - s) → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := aux_sym_287 s
  map_add' a b := by
    funext i
    simp only [aux_sym_287, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    funext i
    simp only [aux_sym_287, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def auxDef_12523 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ) → ℂ :=
  fun w => φ (w.1, w.2.1, A.symm (aux_sym_287 s w.2.2))

theorem complex_analytic_of_linear_map_lem_8 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    {φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hφ : AnalyticAt ℂ φ 0) :
    AnalyticAt ℂ (auxDef_12523 s A φ) 0 := by
  let L : ((Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ)) →ₗ[ℂ]
      ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :=
    LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id (A.symm.toLinearMap ∘ₗ linearMapRingHomComplexDef_4 s))
  have h1 : AnalyticAt ℂ (⇑(LinearMap.toContinuousLinearMap L)) 0 :=
    ContinuousLinearMap.analyticAt _ _
  rw [LinearMap.coe_toContinuousLinearMap'] at h1
  have h2 : AnalyticAt ℂ φ (L 0) := by rw [map_zero]; exact hφ
  have h3 : auxDef_12523 s A φ = φ ∘ ⇑L := by
    funext w
    simp [auxDef_12523, L, linearMapRingHomComplexDef_4]
  rw [h3]
  exact h2.comp h1

def aux_decl_900 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ) :=
  (w.1, w.2.1, aux_sym_5049 s (A w.2.2))

theorem continuous_of_linear_map_complex_lem_2 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) :
    Continuous (aux_decl_900 (r := r) (p := p) s A) := by
  have hA : Continuous (fun t : Fin N → ℂ => A t) := A.toLinearMap.continuous_of_finiteDimensional
  have aux_sym_6589 : Continuous (fun u : Fin N → ℂ => aux_sym_5049 s u) := continuous_pi fun i => continuous_apply _
  exact continuous_fst.prodMk (continuous_snd.fst.prodMk (aux_sym_6589.comp (hA.comp continuous_snd.snd)))

theorem eq_zero_of_linear_map_complex_lem_13 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) :
    aux_decl_900 (r := r) (p := p) s A 0 = 0 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  simp [aux_decl_900, aux_sym_5049]

def AuxNs3026 {r p N k : ℕ} (J : Fin k → Fin N) (β : Fin k → ℕ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) : ℂ :=
  ∏ i, w.2.2 (J i) ^ β i

theorem complex_analytic_lem_87 {r p N k : ℕ} (J : Fin k → Fin N) (β : Fin k → ℕ) :
    AnalyticAt ℂ (AuxNs3026 (r := r) (p := p) J β) 0 := by
  unfold AuxNs3026
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  have h : AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.2 (J i)) 0 :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) (J i)).comp
      ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt 0
  exact h.pow _

theorem norm_lt_lem_34 {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] (a : E) (b : F) (c : G) (r : ℝ) (ha : ‖a‖ < r) (hb : ‖b‖ < r)
    (hc : ‖c‖ < r) : ‖(a, b, c)‖ < r := by
  have h1 : ‖(b, c)‖ < r := by rw [Prod.norm_def]; exact max_lt hb hc
  rw [Prod.norm_def]; exact max_lt ha h1

def aux_sym_8115 (k D : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Finset.range (D + 1)

theorem card_eq_lem_86 (k D : ℕ) : (aux_sym_8115 k D).card = (D + 1) ^ k := by
  simp [aux_sym_8115, Fintype.card_piFinset]

theorem aux_iff_lem_418 {k D : ℕ} {β : Fin k → ℕ} : β ∈ aux_sym_8115 k D ↔ ∀ i, β i ≤ D := by
  simp [aux_sym_8115, Fintype.mem_piFinset]

def mvpolySumDef_5 (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) : MvPolynomial (Fin k) ℂ :=
  ∑ β ∈ aux_sym_8115 k D, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
    ((ω β : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, β i))

theorem aux_lem_22214 (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (y : Fin k → ℂ) :
    MvPolynomial.eval y (mvpolySumDef_5 k D T ω) =
      ∑ β ∈ aux_sym_8115 k D, (ω β : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, β i) * ∏ i, y i ^ β i := by
  simp only [mvpolySumDef_5, map_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp

theorem aux_ne_zero_lem_264 (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (hT : T ≠ 0)
    (h : ∃ β ∈ aux_sym_8115 k D, ω β ≠ 0) : mvpolySumDef_5 k D T ω ≠ 0 := by
  classical
  obtain ⟨h_step_31829, h_step_45916, aux_sym_8036⟩ := h
  intro h0
  have hc := congrArg (fun q => q.coeff (Finsupp.equivFunOnFinite.symm h_step_31829)) h0
  rw [MvPolynomial.coeff_zero, mvpolySumDef_5, MvPolynomial.coeff_sum, Finset.sum_eq_single h_step_31829] at hc
  · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hc
    have : (ω h_step_31829 : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, h_step_31829 i) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast aux_sym_8036) (pow_ne_zero _ (by exact_mod_cast hT))
    exact this hc
  · intro β _ hβ
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro he
    exact hβ (Finsupp.equivFunOnFinite.symm.injective he)
  · intro h; exact absurd h_step_45916 h

theorem mvpoly_le_lem_237 (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) :
    (mvpolySumDef_5 k D T ω).totalDegree ≤ k * D := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_)
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hb := aux_iff_lem_418.1 hβ
  calc ∑ i, id ((Finsupp.equivFunOnFinite.symm β) i) = ∑ i, β i := by simp
    _ ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => hb i
    _ = k * D := by simp

theorem mvpoly_complex_eq_lem_4 (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (y : Fin k → ℂ) (z : Fin k → ℤ)
    (hz : ∀ i, ((T : ℝ) : ℂ) * y i = z i) :
    MvPolynomial.eval y (mvpolySumDef_5 k D T ω) = ((∑ β ∈ aux_sym_8115 k D, ω β * ∏ i, z i ^ β i : ℤ) : ℂ) := by
  rw [aux_lem_22214]
  push_cast
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow, hz i]

theorem eq_zero_of_complex_norm_lem_3 (z : ℤ) (h : ‖(z : ℂ)‖ < 1) : z = 0 := by
  rw [Complex.norm_intCast] at h
  have : |z| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.mp this

theorem aux_le_lem_3317 (k n b : ℕ) (η : ℝ) (hη : 0 < η) (hk : 1 ≤ k) (hb : b ≤ k - 1) :
    ∃ D : ℕ, 8 * n * ⌈(2 * k * D + 3 : ℝ) / η⌉₊ ^ b ≤ (D + 1) ^ k := by
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (2 * k + 3) / η + 1 := ⟨_, rfl⟩
  have hq : 0 ≤ (2 * (k : ℝ) + 3) / η := by positivity
  have h_step_20317 : 1 ≤ c0 := by rw [hc0]; linarith
  refine ⟨⌈8 * n * c0 ^ (k - 1)⌉₊, ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌈8 * n * c0 ^ (k - 1)⌉₊ := ⟨_, rfl⟩
  rw [← hD]
  have hD1 : (8 * n * c0 ^ (k - 1) : ℝ) ≤ D := by rw [hD]; exact Nat.le_ceil _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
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
    have aux_sym_1930 : (0 : ℝ) ≤ 8 * n := by positivity
    calc 8 * (n:ℝ) * (⌈(2 * k * D + 3 : ℝ) / η⌉₊ : ℝ) ^ b ≤ 8 * n * (c0 * (D + 1)) ^ b :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' b) aux_sym_1930
      _ ≤ 8 * n * (c0 * (D + 1)) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hb) aux_sym_1930
      _ = 8 * n * c0 ^ (k - 1) * ((D:ℝ) + 1) ^ (k - 1) := by rw [mul_pow]; ring
      _ ≤ ((D:ℝ) + 1) * ((D:ℝ) + 1) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((D:ℝ) + 1) ^ k := by
          rw [← pow_succ']
          congr 1
          omega
  exact_mod_cast key

theorem aux_lem_11453 {ι Γ K : Type} [Fintype Γ] [Fintype K] (B : Finset ι) (ω : ι → ℤ) (τ : ι → ℝ)
    (aux_sym_2685 X aux_sym_3590 e ε0 : ℝ) (aux_sym_8306 : Γ → ℂ) (aux_sym_2167 : K → ℂ) (ch : ι → Γ → K → ℂ) (φv : ι → Γ → ℂ)
    (aux_sym_812 : 0 < aux_sym_2685) (hX : 0 ≤ X) (h_step_35176 : 0 ≤ aux_sym_3590) (he : 0 ≤ e)
    (h_step_31128 : ∀ β ∈ B, 0 ≤ τ β) (hτ : ∀ β ∈ B, τ β ≤ aux_sym_2685) (hω : ∀ β ∈ B, |(ω β : ℝ)| ≤ X)
    (hM : ∀ γ, ‖aux_sym_8306 γ‖ ≤ aux_sym_3590) (h_step_40064 : ∀ α, ‖aux_sym_2167 α‖ ≤ 1)
    (hφ : ∀ β ∈ B, ∀ γ, ‖φv β γ - ∑ α, ch β γ α * aux_sym_2167 α‖ ≤ e)
    (hL : ∀ γ α, ‖∑ β ∈ B, (ω β : ℂ) * (((τ β / aux_sym_2685 : ℝ) : ℂ) * ch β γ α)‖ ≤ ε0) :
    ‖∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * aux_sym_8306 γ‖ ≤
      aux_sym_2685 * (Fintype.card Γ * Fintype.card K * (aux_sym_3590 * ε0)) +
        B.card * (X * aux_sym_2685 * (Fintype.card Γ * (e * aux_sym_3590))) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ, Q = ∑ γ, ∑ α, aux_sym_8306 γ * aux_sym_2167 α *
      ((aux_sym_2685 : ℂ) * ∑ β ∈ B, (ω β : ℂ) * (((τ β / aux_sym_2685 : ℝ) : ℂ) * ch β γ α)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℂ, R = ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) *
      ∑ γ, (φv β γ - ∑ α, ch β γ α * aux_sym_2167 α) * aux_sym_8306 γ := ⟨_, rfl⟩
  have h_step_7460 : (aux_sym_2685 : ℂ) ≠ 0 := by exact_mod_cast aux_sym_812.ne'
  have hQ' : Q = ∑ β ∈ B, ∑ γ, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * aux_sym_2167 α * aux_sym_8306 γ) := by
    rw [hQ]
    calc _ = ∑ γ, ∑ α, ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * aux_sym_2167 α * aux_sym_8306 γ) := by
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          push_cast
          field_simp
      _ = ∑ γ, ∑ β ∈ B, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * aux_sym_2167 α * aux_sym_8306 γ) :=
          Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hsplit : ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * aux_sym_8306 γ = Q + R := by
    rw [hQ', hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h1 : ∀ γ, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * aux_sym_2167 α * aux_sym_8306 γ) =
        (ω β : ℂ) * (τ β : ℂ) * ((∑ α, ch β γ α * aux_sym_2167 α) * aux_sym_8306 γ) := by
      intro γ
      rw [Finset.sum_mul, Finset.mul_sum]
    simp only [h1]
    rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun γ _ => by ring
  have hQb : ‖Q‖ ≤ aux_sym_2685 * (Fintype.card Γ * Fintype.card K * (aux_sym_3590 * ε0)) := by
    rw [hQ]
    calc ‖∑ γ, ∑ α, aux_sym_8306 γ * aux_sym_2167 α *
          ((aux_sym_2685 : ℂ) * ∑ β ∈ B, (ω β : ℂ) * (((τ β / aux_sym_2685 : ℝ) : ℂ) * ch β γ α))‖
        ≤ ∑ h_step_26639 : Γ, ∑ _α : K, aux_sym_3590 * (aux_sym_2685 * ε0) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos aux_sym_812]
          have h1 : ‖aux_sym_8306 γ‖ * ‖aux_sym_2167 α‖ ≤ aux_sym_3590 := by
            calc ‖aux_sym_8306 γ‖ * ‖aux_sym_2167 α‖ ≤ aux_sym_3590 * 1 := mul_le_mul (hM γ) (h_step_40064 α) (norm_nonneg _) h_step_35176
              _ = aux_sym_3590 := mul_one _
          have h2 : aux_sym_2685 * ‖∑ β ∈ B, (ω β : ℂ) * (((τ β / aux_sym_2685 : ℝ) : ℂ) * ch β γ α)‖ ≤ aux_sym_2685 * ε0 :=
            mul_le_mul_of_nonneg_left (hL γ α) aux_sym_812.le
          exact mul_le_mul h1 h2 (by positivity) h_step_35176
      _ = aux_sym_2685 * (Fintype.card Γ * Fintype.card K * (aux_sym_3590 * ε0)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hRb : ‖R‖ ≤ B.card * (X * aux_sym_2685 * (Fintype.card Γ * (e * aux_sym_3590))) := by
    rw [hR]
    have h_step_12338 : ∀ β ∈ B, ‖(ω β : ℂ) * (τ β : ℂ) *
        ∑ γ, (φv β γ - ∑ α, ch β γ α * aux_sym_2167 α) * aux_sym_8306 γ‖ ≤ X * aux_sym_2685 * (Fintype.card Γ * (e * aux_sym_3590)) := by
      intro β hβ
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (h_step_31128 β hβ)]
      have hs : ‖∑ γ, (φv β γ - ∑ α, ch β γ α * aux_sym_2167 α) * aux_sym_8306 γ‖ ≤ Fintype.card Γ * (e * aux_sym_3590) := by
        calc _ ≤ ∑ h_step_26639 : Γ, e * aux_sym_3590 := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
              rw [norm_mul]
              exact mul_le_mul (hφ β hβ γ) (hM γ) (norm_nonneg _) he
          _ = Fintype.card Γ * (e * aux_sym_3590) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h1 : |(ω β : ℝ)| * τ β ≤ X * aux_sym_2685 := mul_le_mul (hω β hβ) (hτ β hβ) (h_step_31128 β hβ) hX
      exact mul_le_mul h1 hs (norm_nonneg _) (mul_nonneg hX aux_sym_812.le)
    calc _ ≤ ∑ β ∈ B, ‖(ω β : ℂ) * (τ β : ℂ) *
          ∑ γ, (φv β γ - ∑ α, ch β γ α * aux_sym_2167 α) * aux_sym_8306 γ‖ := norm_sum_le _ _
      _ ≤ ∑ _β ∈ B, X * aux_sym_2685 * (Fintype.card Γ * (e * aux_sym_3590)) := Finset.sum_le_sum h_step_12338
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hQb hRb)

theorem aux_lem_19613 (hF : linearMapComplexAnalyticDef_6) : AuxNs459 := by
  intro h_step_35753 N ℓ s k T hT S π A P h_step_39148 h_step_18195 hk hsk J h_step_46629 hInt
  obtain ⟨-, -, h_step_15573, -⟩ := h_step_35753
  obtain ⟨η, hη, h_step_13568⟩ := h_step_39148
  obtain ⟨hsN, h_step_12497, h_step_1243⟩ := h_step_18195
  have h_step_37764 : linearMapComplexAnalyticDef_3 A P := ⟨hsN, fun j => ⟨(h_step_1243 j).1, (h_step_1243 j).2.1, (h_step_1243 j).2.2.1⟩⟩
  obtain ⟨n, M, hM, h_step_26873⟩ := hF π.r π.p N s A P h_step_37764
  have hb : N - s ≤ k - 1 := by omega
  obtain ⟨D, hD⟩ := aux_le_lem_3317 k n (N - s) η hη hk hb
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n' = ⌈(2 * k * D + 3 : ℝ) / η⌉₊ := ⟨_, rfl⟩
  rw [← hn'] at hD
  have h_step_16502 : 0 < n' := by rw [hn']; exact Nat.ceil_pos.2 (by positivity)
  have h_step_28037 : (2 * k * D + 3 : ℝ) ≤ η * n' := by
    have := Nat.le_ceil ((2 * k * D + 3 : ℝ) / η)
    rw [← hn', div_le_iff₀ hη] at this
    linarith
  refine ⟨k * D, ?_⟩
  choose φ H hφ hH h_step_12015 using fun β : Fin k → ℕ =>
    h_step_26873 (AuxNs3026 (r := π.r) (p := π.p) J β) (complex_analytic_lem_87 J β)
  choose C c h_step_54585 hCe using fun (β : Fin k → ℕ) (γ : Fin n) =>
    h_step_15573 (Fin π.r) (Fin π.p) (Fin (N - s)) (auxDef_12523 s A (φ β γ)) (complex_analytic_of_linear_map_lem_8 s A (hφ β γ).1) n'
  have e1 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ γ, ‖M γ w‖ ≤ ‖M γ 0‖ + 1 := by
    rw [Filter.eventually_all]
    intro γ
    exact ((hM γ).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).mono
      fun w hw => hw.le
  have e2 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ β ∈ aux_sym_8115 k D,
      AuxNs3026 J β w = ∑ γ, φ β γ w * M γ w + ∑ j, H β j w * P j w :=
    (Filter.eventually_all_finset _).2 fun β _ => h_step_12015 β
  have aux_sym_7858 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ β ∈ aux_sym_8115 k D, ∀ γ,
      φ β γ w = auxDef_12523 s A (φ β γ) (aux_decl_900 s A w) := by
    refine (Filter.eventually_all_finset _).2 fun β _ => Filter.eventually_all.2 fun γ => ?_
    refine (hφ β γ).2.mono fun w hw => ?_
    rw [hw]
    simp only [auxDef_12523, aux_decl_900, eq_of_complex_lem_413]
  have aux_sym_755 := (Filter.eventually_all_finset (aux_sym_8115 k D)).2 fun β _ =>
    Filter.eventually_all.2 fun γ =>
      ((continuous_of_linear_map_complex_lem_2 (r := π.r) (p := π.p) s A).tendsto' 0 0 (eq_zero_of_linear_map_complex_lem_13 s A)).eventually (hCe β γ)
  obtain ⟨ε, hε, h_step_17449⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (aux_sym_7858.and aux_sym_755)))
  obtain ⟨h_step_24953, h_step_11683⟩ : ∃ h_step_24953 : ℝ, h_step_24953 = ∑ β ∈ aux_sym_8115 k D, ∑ γ, |C β γ| := ⟨_, rfl⟩
  have h_step_24673 : 0 ≤ h_step_24953 := by rw [h_step_11683]; positivity
  have h_step_32698 : ∀ β ∈ aux_sym_8115 k D, ∀ γ, |C β γ| ≤ h_step_24953 := by
    intro β hβ γ
    rw [h_step_11683]
    calc |C β γ| ≤ ∑ γ', |C β γ'| :=
          Finset.single_le_sum (f := fun γ' => |C β γ'|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ γ)
      _ ≤ ∑ β' ∈ aux_sym_8115 k D, ∑ γ', |C β' γ'| :=
          Finset.single_le_sum (f := fun β' => ∑ γ', |C β' γ'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hβ
  obtain ⟨h_step_32969, h_step_26750⟩ : ∃ h_step_32969 : ℝ, h_step_32969 = ∑ γ, (‖M γ 0‖ + 1) := ⟨_, rfl⟩
  have h_step_56009 : 0 ≤ h_step_32969 := by rw [h_step_26750]; positivity
  have h_step_51319 : ∀ γ, ‖M γ 0‖ + 1 ≤ h_step_32969 := fun γ => by
    rw [h_step_26750]
    exact Finset.single_le_sum (f := fun γ' => ‖M γ' 0‖ + 1) (fun _ _ => by positivity)
      (Finset.mem_univ γ)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ‖LinearMap.toContinuousLinearMap A.toLinearMap‖ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact norm_nonneg _
  have h_step_31185 : ∀ t : Fin N → ℂ, ‖A t‖ ≤ a * ‖t‖ := fun t => by
    rw [ha]
    have := (LinearMap.toContinuousLinearMap A.toLinearMap).le_opNorm t
    simpa using this
  obtain ⟨aux_sym_5718, h_step_12549⟩ : ∃ aux_sym_5718 : ℕ, aux_sym_5718 = (D + 1) ^ k := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = n * n' ^ (N - s) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = 4 * Q * h_step_32969 + 2 * aux_sym_5718 * h_step_24953 + 7 := ⟨_, rfl⟩
  have h_step_25428 : 0 ≤ c1 := by rw [hc1]; positivity
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = aux_sym_5718 * (c1 * (n * (h_step_32969 * (h_step_24953 * (a ^ n' + 1))))) := ⟨_, rfl⟩
  have h_step_32553 : 0 ≤ K0 := by rw [hK0]; positivity
  have h_step_17555 : ∀ c' : ℝ, 0 < c' → Tendsto (fun m => T m ^ (-c')) aux_sym_10496 (𝓝 0) :=
    fun c' hc' => (tendsto_rpow_neg_atTop hc').comp hT
  have h_step_24164 : 0 < η * n' := mul_pos hη (by exact_mod_cast h_step_16502)
  have aux_sym_5830 : ∀ᶠ m in aux_sym_10496, max 1 (2 * K0 + 1) ≤ T m := hT.eventually_ge_atTop _
  have aux_sym_2598 : ∀ᶠ m in aux_sym_10496, ‖π.lam m‖ < ε := by
    have := π.aux_sym_4491.eventually (Metric.ball_mem_nhds (0 : Fin π.r → ℂ) hε)
    exact this.mono fun m hm => by simpa [Metric.mem_ball, dist_zero_right] using hm
  have aux_sym_4472 : ∀ᶠ m in aux_sym_10496, T m ^ (-η) < min ε (1 / (a + 1)) :=
    (tendsto_order.1 (h_step_17555 η hη)).2 _ (lt_min hε (by positivity))
  have h_step_6206 : ∀ᶠ m in aux_sym_10496, T m ^ (-(η * n')) < ε := (tendsto_order.1 (h_step_17555 _ h_step_24164)).2 ε hε
  have h_step_7813 : ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, ‖x.1‖ ≤ T m ^ (-η) := h_step_13568
  have h_step_26917 : ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, ‖π.aux_sym_344 m x.2‖ ≤ T m ^ (-(η * n')) := h_step_12497 (η * n')
  have h_step_25971 : ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, complexDef_378 T J m x := hInt
  have h_step_28668 : ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, ∀ j, P j (π.arg m x) = 0 := by
    have := Filter.eventually_all.2 fun j => (h_step_1243 j).2.2.2
    exact this.mono fun m hm x hx j => (hm j x hx).1
  filter_upwards [aux_sym_5830, aux_sym_2598, aux_sym_4472, h_step_6206, h_step_7813, h_step_26917, h_step_25971, h_step_28668] with m h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241
  have aux_sym_9572 : 1 ≤ T m := le_trans (le_max_left _ _) h1
  have hTK : 2 * K0 + 1 ≤ T m := le_trans (le_max_right _ _) h1
  have aux_sym_4786 : 0 < T m := by linarith
  obtain ⟨aux_sym_2685, aux_sym_812⟩ : ∃ aux_sym_2685 : ℝ, aux_sym_2685 = T m ^ (k * D) := ⟨_, rfl⟩
  have h_step_8838 : 1 ≤ aux_sym_2685 := by rw [aux_sym_812]; exact one_le_pow₀ aux_sym_9572
  have hτ : ∀ β ∈ aux_sym_8115 k D, T m ^ (∑ i, β i) ≤ aux_sym_2685 := by
    intro β hβ
    rw [aux_sym_812]
    apply pow_le_pow_right₀ aux_sym_9572
    calc ∑ i, β i ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => aux_iff_lem_418.1 hβ i
      _ = k * D := by simp
  have hw0 : dist ((π.lam m, 0, 0) : π.W N) 0 < ε := by
    rw [dist_zero_right]
    exact norm_lt_lem_34 _ _ _ _ h2 (by simpa using hε) (by simpa using hε)
  have hcb : ∀ β ∈ aux_sym_8115 k D, ∀ γ α, ‖c β γ α (π.lam m)‖ ≤ h_step_24953 := fun β hβ γ α =>
    (((h_step_17449 hw0).2.2.2 β hβ γ).1 α).trans ((le_abs_self _).trans (h_step_32698 β hβ γ))
  obtain ⟨ch, hch⟩ : ∃ ch : (Fin k → ℕ) → Fin n → (Fin (N - s) → Fin n') → ℂ,
      ch = fun β γ α => if ∑ i, (α i : ℕ) < n' then c β γ α (π.lam m) else 0 := ⟨_, rfl⟩
  obtain ⟨τ, h_step_3369⟩ : ∃ τ : (Fin k → ℕ) → ℝ, τ = fun β => T m ^ (∑ i, β i) := ⟨_, rfl⟩
  obtain ⟨cf, h_step_9050⟩ : ∃ cf : Fin n × (Fin (N - s) → Fin n') → (Fin k → ℕ) → ℂ,
      cf = fun q β => (((τ β / aux_sym_2685 : ℝ)) : ℂ) * ch β q.1 q.2 := ⟨_, rfl⟩
  have h_step_24646 : ∀ β ∈ aux_sym_8115 k D, ∀ γ α, ‖ch β γ α‖ ≤ h_step_24953 := by
    intro β hβ γ α
    rw [hch]
    beta_reduce
    split_ifs
    · exact hcb β hβ γ α
    · simpa using h_step_24673
  have h_step_30010 : ∀ β ∈ aux_sym_8115 k D, 0 ≤ τ β := fun β _ => by rw [h_step_3369]; exact pow_nonneg aux_sym_4786.le _
  have hτ' : ∀ β ∈ aux_sym_8115 k D, τ β ≤ aux_sym_2685 := fun β hβ => by rw [h_step_3369]; exact hτ β hβ
  have hcf : ∀ q, ∀ β ∈ aux_sym_8115 k D, ‖cf q β‖ ≤ h_step_24953 := by
    intro q β hβ
    rw [h_step_9050]
    beta_reduce
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have aux_sym_3145 : |τ β / aux_sym_2685| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (h_step_30010 β hβ) (by linarith))]
      exact (div_le_one (by linarith)).2 (hτ' β hβ)
    exact (mul_le_mul aux_sym_3145 (h_step_24646 β hβ q.1 q.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h_step_31888 : 0 ≤ 4 * aux_sym_2685 * Q * h_step_32969 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg Q)) h_step_56009
  have h_step_26950 : 0 ≤ 2 * (aux_sym_5718 : ℝ) * h_step_24953 := mul_nonneg (by positivity) h_step_24673
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈4 * aux_sym_2685 * Q * h_step_32969 + 2 * aux_sym_5718 * h_step_24953 + 6⌉₊ := ⟨_, rfl⟩
  have h_step_1948 : 4 * aux_sym_2685 * Q * h_step_32969 + 2 * aux_sym_5718 * h_step_24953 + 6 ≤ X := by rw [hX]; exact Nat.le_ceil _
  have h_step_1819 : (X : ℝ) < 4 * aux_sym_2685 * Q * h_step_32969 + 2 * aux_sym_5718 * h_step_24953 + 6 + 1 := by
    rw [hX]; exact Nat.ceil_lt_add_one (by linarith)
  have h_step_55049 : (6 : ℝ) ≤ X := by linarith
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have h_step_33885 : Fintype.card (Fin n × (Fin (N - s) → Fin n')) = Q := by
    rw [hQ]; simp [Fintype.card_prod]
  have hBc : (aux_sym_8115 k D).card = aux_sym_5718 := by rw [h_step_12549]; exact card_eq_lem_86 k D
  have hcard := aux_sym_1422.H.MvpolySubalgebraNs.aux_lt_lem_64 X (aux_sym_8115 k D).card
    (2 * Fintype.card (Fin n × (Fin (N - s) → Fin n'))) h_step_24953 h_step_24673 hX1
    (by rw [hBc]; linarith)
    (by
      rw [hBc, h_step_33885, h_step_12549, hQ]
      calc 4 * (2 * (n * n' ^ (N - s))) = 8 * n * n' ^ (N - s) := by ring
        _ ≤ _ := hD)
    (by rw [hBc, h_step_12549]; exact Nat.one_le_pow _ _ (Nat.succ_pos _))
  obtain ⟨ω, h_step_47319, h_step_32790, h_step_2733⟩ := aux_sym_1422.H.MvpolySubalgebraNs.aux_sym_10126 (aux_sym_8115 k D) cf h_step_24953 hcf X hX1 hcard
  refine ⟨mvpolySumDef_5 k D (T m) ω, aux_ne_zero_lem_264 k D (T m) ω aux_sym_4786.ne' h_step_47319, mvpoly_le_lem_237 k D (T m) ω, ?_⟩
  intro x hx
  choose z hz using h7 x hx
  have hint := mvpoly_complex_eq_lem_4 k D (T m) ω (fun i => x.1 (J i)) z hz
  have h_step_44696 : dist (π.arg m x) 0 < ε := by
    rw [dist_zero_right]
    exact norm_lt_lem_34 _ _ _ _ h2 ((aux_sym_10106 x hx).trans_lt h4)
      ((h5 x hx).trans_lt (h3.trans_le (min_le_left _ _)))
  obtain ⟨hMb, aux_sym_2720, aux_sym_4142, h_step_40749⟩ := h_step_17449 h_step_44696
  have aux_sym_6589 : ‖aux_sym_5049 s (A x.1)‖ ≤ a * T m ^ (-η) := by
    have h_step_48525 : ‖aux_sym_5049 s (A x.1)‖ ≤ ‖A x.1‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (A x.1) _
    exact h_step_48525.trans ((h_step_31185 x.1).trans (mul_le_mul_of_nonneg_left (h5 x hx) ha0))
  have hv1 : ‖aux_sym_5049 s (A x.1)‖ ≤ 1 := by
    have h_step_54981 : T m ^ (-η) < 1 / (a + 1) := h3.trans_le (min_le_right _ _)
    have hpos : 0 ≤ T m ^ (-η) := Real.rpow_nonneg aux_sym_4786.le _
    rw [lt_div_iff₀ (by linarith)] at h_step_54981
    have h_step_256 : T m ^ (-η) * (a + 1) = a * T m ^ (-η) + T m ^ (-η) := by ring
    have : a * T m ^ (-η) ≤ 1 := by linarith
    exact aux_sym_6589.trans this
  have aux_sym_1515 : MvPolynomial.eval (fun i => x.1 (J i)) (mvpolySumDef_5 k D (T m) ω) =
      ∑ β ∈ aux_sym_8115 k D, (ω β : ℂ) * ((T m ^ (∑ i, β i) : ℝ) : ℂ) *
        ∑ γ, φ β γ (π.arg m x) * M γ (π.arg m x) := by
    rw [aux_lem_22214]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hs := aux_sym_2720 β hβ
    have h_step_18726 : ∑ j, H β j (π.arg m x) * P j (π.arg m x) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [h_step_21241 x hx j, mul_zero]
    rw [h_step_18726, add_zero] at hs
    rw [← hs]
    simp only [AuxNs3026, aux_sym_5591.arg]
    push_cast
    ring
  obtain ⟨aux_sym_2167, h_step_5391⟩ : ∃ aux_sym_2167 : (Fin (N - s) → Fin n') → ℂ,
      aux_sym_2167 = fun α => ∏ i, aux_sym_5049 s (A x.1) i ^ (α i : ℕ) := ⟨_, rfl⟩
  obtain ⟨aux_sym_8306, h_step_9203⟩ : ∃ aux_sym_8306 : Fin n → ℂ, aux_sym_8306 = fun γ => M γ (π.arg m x) := ⟨_, rfl⟩
  obtain ⟨φv, h_step_12004⟩ : ∃ φv : (Fin k → ℕ) → Fin n → ℂ, φv = fun β γ => φ β γ (π.arg m x) :=
    ⟨_, rfl⟩
  have h_step_40064 : ∀ α, ‖aux_sym_2167 α‖ ≤ 1 := by
    intro α
    rw [h_step_5391]
    beta_reduce
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans hv1)
  have h_step_54861 : ∀ γ, ‖aux_sym_8306 γ‖ ≤ h_step_32969 := fun γ => by
    rw [h_step_9203]; exact (hMb γ).trans (h_step_51319 γ)
  have he0 : 0 ≤ h_step_24953 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) :=
    mul_nonneg h_step_24673 (add_nonneg (pow_nonneg (mul_nonneg ha0 (Real.rpow_nonneg aux_sym_4786.le _)) _)
      (Real.rpow_nonneg aux_sym_4786.le _))
  have h_step_17733 : ∀ β ∈ aux_sym_8115 k D, ∀ γ, ‖φv β γ - ∑ α, ch β γ α * aux_sym_2167 α‖ ≤
      h_step_24953 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) := by
    intro β hβ γ
    have hT' := (h_step_40749 β hβ γ).2
    beta_reduce at hT'
    rw [← aux_sym_4142 β hβ γ] at hT'
    have hsum : ∑ α, ch β γ α * aux_sym_2167 α = ∑ α : Fin (N - s) → Fin n',
        (if ∑ i, (α i : ℕ) < n' then c β γ α (aux_decl_900 s A (π.arg m x)).1 *
          ∏ i, (aux_decl_900 s A (π.arg m x)).2.2 i ^ (α i : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hch, h_step_5391]
      beta_reduce
      split_ifs <;> simp [aux_decl_900, aux_sym_5591.arg]
    rw [hsum, h_step_12004]
    beta_reduce
    refine hT'.trans ?_
    have h_step_13830 : ‖(aux_decl_900 s A (π.arg m x)).2.1‖ ≤ T m ^ (-(η * n')) := aux_sym_10106 x hx
    have h_step_51869 : ‖(aux_decl_900 s A (π.arg m x)).2.2‖ ^ n' ≤ (a * T m ^ (-η)) ^ n' :=
      pow_le_pow_left₀ (norm_nonneg _) aux_sym_6589 n'
    have hpos : 0 ≤ ‖(aux_decl_900 s A (π.arg m x)).2.2‖ ^ n' + ‖(aux_decl_900 s A (π.arg m x)).2.1‖ := by
      positivity
    calc C β γ * (‖(aux_decl_900 s A (π.arg m x)).2.2‖ ^ n' + ‖(aux_decl_900 s A (π.arg m x)).2.1‖)
        ≤ h_step_24953 * (‖(aux_decl_900 s A (π.arg m x)).2.2‖ ^ n' + ‖(aux_decl_900 s A (π.arg m x)).2.1‖) :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h_step_32698 β hβ γ)) hpos
      _ ≤ h_step_24953 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) :=
          mul_le_mul_of_nonneg_left (add_le_add h_step_51869 h_step_13830) h_step_24673
  have h_step_28782 : ∀ β ∈ aux_sym_8115 k D, |(ω β : ℝ)| ≤ (X : ℝ) := fun β _ => by exact_mod_cast h_step_32790 β
  have hL : ∀ γ α, ‖∑ β ∈ aux_sym_8115 k D, (ω β : ℂ) * (((τ β / aux_sym_2685 : ℝ) : ℂ) * ch β γ α)‖ ≤ 2 / X := by
    intro γ α
    have h := h_step_2733 (γ, α)
    rw [h_step_9050] at h
    exact h
  have h_step_20283 := aux_lem_11453 (aux_sym_8115 k D) ω τ aux_sym_2685 X h_step_32969
    (h_step_24953 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n')))) (2 / X) aux_sym_8306 aux_sym_2167 ch φv
    (by linarith) (Nat.cast_nonneg _) h_step_56009 he0 h_step_30010 hτ' h_step_28782 h_step_54861 h_step_40064 h_step_17733 hL
  have h_step_34727 : MvPolynomial.eval (fun i => x.1 (J i)) (mvpolySumDef_5 k D (T m) ω) =
      ∑ β ∈ aux_sym_8115 k D, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * aux_sym_8306 γ := by
    rw [aux_sym_1515, h_step_3369, h_step_12004, h_step_9203]
  rw [← h_step_34727] at h_step_20283
  have h_step_55273 : Fintype.card (Fin (N - s) → Fin n') = n' ^ (N - s) := by simp
  rw [Fintype.card_fin, h_step_55273, hBc] at h_step_20283
  have h_step_24650 : (0 : ℝ) < X := by linarith
  have h_step_37700 : (Q : ℝ) = n * n' ^ (N - s) := by rw [hQ]; push_cast; ring
  have aux_sym_9800 : aux_sym_2685 * ((n : ℝ) * (n' : ℝ) ^ (N - s) * (h_step_32969 * (2 / X))) ≤ 1 / 2 := by
    rw [show aux_sym_2685 * ((n : ℝ) * (n' : ℝ) ^ (N - s) * (h_step_32969 * (2 / X))) = 2 * (aux_sym_2685 * Q * h_step_32969) / X by
      rw [h_step_37700]; field_simp]
    rw [div_le_iff₀ h_step_24650]
    linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T m ^ (-(η * n')) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg aux_sym_4786.le _
  have h_step_30067 : (a * T m ^ (-η)) ^ n' = a ^ n' * u := by
    rw [mul_pow, hu, ← Real.rpow_natCast (T m ^ (-η)), ← Real.rpow_mul aux_sym_4786.le]
    congr 2
    ring
  have h_step_3958 : u * T m ^ (2 * (k * D) + 3) ≤ 1 := by
    have hle : u ≤ T m ^ (-((2 * (k * D) + 3 : ℕ) : ℝ)) := by
      rw [hu]
      apply Real.rpow_le_rpow_of_exponent_le aux_sym_9572
      push_cast
      linarith
    rw [Real.rpow_neg aux_sym_4786.le, Real.rpow_natCast] at hle
    have hp : 0 < T m ^ (2 * (k * D) + 3) := pow_pos aux_sym_4786 _
    calc u * T m ^ (2 * (k * D) + 3) ≤ (T m ^ (2 * (k * D) + 3))⁻¹ * T m ^ (2 * (k * D) + 3) :=
          mul_le_mul_of_nonneg_right hle hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have h_step_18364 : (X : ℝ) ≤ c1 * aux_sym_2685 := by
    have h7 : 2 * (aux_sym_5718 : ℝ) * h_step_24953 + 7 ≤ (2 * aux_sym_5718 * h_step_24953 + 7) * aux_sym_2685 :=
      le_mul_of_one_le_right (by linarith) h_step_8838
    have h_step_21241 : c1 * aux_sym_2685 = 4 * aux_sym_2685 * Q * h_step_32969 + (2 * aux_sym_5718 * h_step_24953 + 7) * aux_sym_2685 := by rw [hc1]; ring
    linarith
  have aux_sym_3108 : (aux_sym_5718 : ℝ) * (X * aux_sym_2685 * (n * (h_step_24953 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) * h_step_32969)))
      < 1 / 2 := by
    rw [h_step_30067, ← hu]
    have hy0 : 0 ≤ aux_sym_2685 ^ 2 * u := by positivity
    have hyT : aux_sym_2685 ^ 2 * u * T m ≤ 1 := by
      have h_step_20833 : T m ≤ T m ^ 3 := le_self_pow₀ aux_sym_9572 (by norm_num)
      calc aux_sym_2685 ^ 2 * u * T m ≤ aux_sym_2685 ^ 2 * u * T m ^ 3 := mul_le_mul_of_nonneg_left h_step_20833 hy0
        _ = u * T m ^ (2 * (k * D) + 3) := by rw [aux_sym_812]; ring
        _ ≤ 1 := h_step_3958
    have h_step_9040 : (aux_sym_5718 : ℝ) * (X * aux_sym_2685 * (n * (h_step_24953 * (a ^ n' * u + u) * h_step_32969))) ≤ K0 * (aux_sym_2685 ^ 2 * u) := by
      rw [hK0]
      have h_step_12352 : 0 ≤ (aux_sym_5718 : ℝ) * (aux_sym_2685 * (n * (h_step_24953 * (a ^ n' * u + u) * h_step_32969))) := by positivity
      calc (aux_sym_5718 : ℝ) * (X * aux_sym_2685 * (n * (h_step_24953 * (a ^ n' * u + u) * h_step_32969)))
          = (X : ℝ) * ((aux_sym_5718 : ℝ) * (aux_sym_2685 * (n * (h_step_24953 * (a ^ n' * u + u) * h_step_32969)))) := by ring
        _ ≤ (c1 * aux_sym_2685) * ((aux_sym_5718 : ℝ) * (aux_sym_2685 * (n * (h_step_24953 * (a ^ n' * u + u) * h_step_32969)))) :=
          mul_le_mul_of_nonneg_right h_step_18364 h_step_12352
        _ = _ := by ring
    refine h_step_9040.trans_lt ?_
    by_contra hcon
    push Not at hcon
    have hA1 := mul_le_mul_of_nonneg_right hcon (show (0 : ℝ) ≤ T m by linarith)
    have hA2 : K0 * (aux_sym_2685 ^ 2 * u) * T m ≤ K0 := by
      rw [mul_assoc]; exact mul_le_of_le_one_right h_step_32553 hyT
    linarith
  have hlt : ‖MvPolynomial.eval (fun i => x.1 (J i)) (mvpolySumDef_5 k D (T m) ω)‖ < 1 := by
    push_cast at h_step_20283
    refine h_step_20283.trans_lt ?_
    linarith
  rw [hint] at hlt ⊢
  rw [eq_zero_of_complex_norm_lem_3 _ hlt, Int.cast_zero]

end

end aux_sym_2662.F.MvpolyLinearMapNs
