import Proofs.General.AuxLemmas407
import Proofs.MvPolynomial.MvpolyPolyComplexLe2
import Proofs.MvPolynomial.MvpolyPolyComplexLe
import Proofs.Polynomial.PolyComplexFinset

noncomputable section

open Metric Set Filter Topology

namespace aux_sym_5167.AuxNs5459

open AuxNs3344.AuxNs5818.MvpolyPolyNs39 AuxNs3344.AuxNs5818.MvpolyPolyNs78
  AuxNs3344.AuxNs5818.PolyComplexNs4

variable {n : ℕ}

private def mvpolyPolyComplexDef_38 (P : Polynomial (MvPolynomial (Fin n) ℂ)) (j : ℕ) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    if j < k then Polynomial.C (P.coeff k) * Polynomial.X ^ (k - 1 - j) else 0

private def polyDef_175 (P : Polynomial (MvPolynomial (Fin n) ℂ)) (ξ : AuxStruct22 n) : Polynomial ℂ :=
  P.map (MvPolynomial.eval ξ)

private def poly_sum_aux (Z : aux_sym_280 n) (b : Polynomial (MvPolynomial (Fin n) ℂ)) (h : AuxStruct22 n × ℂ → ℂ) (j : ℕ)
    (ξ : AuxStruct22 n) : ℂ :=
  ∑ r ∈ (polyDef_175 Z.eqn ξ).roots.toFinset, h (ξ, r) * aux_sym_636 b (ξ, r) * aux_sym_636 (mvpolyPolyComplexDef_38 Z.eqn j) (ξ, r)

private theorem poly_eq_of_mvpoly_complex_lem (P : Polynomial (MvPolynomial (Fin n) ℂ)) (j : ℕ) (ξ : AuxStruct22 n) (r : ℂ) :
    aux_sym_636 (mvpolyPolyComplexDef_38 P j) (ξ, r) = polyComplexFinsetDef_5 (polyDef_175 P ξ) P.natDegree j r := by
  simp only [aux_sym_636, mvpolyPolyComplexDef_38, polyComplexFinsetDef_5, polyDef_175, Polynomial.eval₂_finsetSum, Polynomial.coeff_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

private theorem poly_eq_lem_67 (Z : aux_sym_280 n) (ξ : AuxStruct22 n) :
    (polyDef_175 Z.eqn ξ).natDegree = Z.eqn.natDegree :=
  Z.monic.natDegree_map _

private theorem aux_ne_zero_lem_143 (Z : aux_sym_280 n) (ξ : AuxStruct22 n) : polyDef_175 Z.eqn ξ ≠ 0 :=
  (Z.monic.map _).ne_zero

private theorem mem_of_mvpoly_complex_lem_2 (Z : aux_sym_280 n) {ξ : AuxStruct22 n} {r : ℂ} (hξ : MvPolynomial.eval ξ Z.aux_sym_8326 ≠ 0)
    (hr : r ∈ (polyDef_175 Z.eqn ξ).roots.toFinset) : (ξ, r) ∈ Z.aux_sym_8060 := by
  refine ⟨?_, hξ⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (aux_ne_zero_lem_143 Z ξ), Polynomial.IsRoot.def] at hr
  simpa [aux_sym_636, polyDef_175, Polynomial.eval_map] using hr

private theorem mem_of_complex_lem_199 (Z : aux_sym_280 n) {p : AuxStruct22 n × ℂ} (hp : p ∈ Z.aux_sym_8060) :
    p.2 ∈ (polyDef_175 Z.eqn p.1).roots.toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (aux_ne_zero_lem_143 Z p.1), Polynomial.IsRoot.def]
  simpa [aux_sym_636, polyDef_175, Polynomial.eval_map] using hp.1

private theorem mvpoly_poly_mem_of_complex_lem (Z : aux_sym_280 n) (a b : Polynomial (MvPolynomial (Fin n) ℂ))
    (hab : a * Z.eqn + b * Z.eqn.derivative = Polynomial.C Z.aux_sym_8326) (h : AuxStruct22 n × ℂ → ℂ) (p : AuxStruct22 n × ℂ)
    (hp : p ∈ Z.aux_sym_8060) : ∑ j ∈ Finset.range Z.eqn.natDegree, poly_sum_aux Z b h j p.1 * p.2 ^ j =
      MvPolynomial.eval p.1 Z.aux_sym_8326 * h p := by
  have aux_sym_5102 : (polyDef_175 Z.eqn p.1).IsRoot p.2 := by
    have := mem_of_complex_lem_199 Z hp
    rwa [Multiset.mem_toFinset, Polynomial.mem_roots (aux_ne_zero_lem_143 Z p.1)] at this
  have hb : aux_sym_636 b p * (polyDef_175 Z.eqn p.1).derivative.eval p.2 = MvPolynomial.eval p.1 Z.aux_sym_8326 := by
    have := congrArg (fun q => (q.map (MvPolynomial.eval p.1)).eval p.2) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.map_C, Polynomial.eval_C, ← Polynomial.derivative_map] at this
    have h0 : (Z.eqn.map (MvPolynomial.eval p.1)).eval p.2 = 0 := aux_sym_5102
    rw [h0, mul_zero, zero_add] at this
    simpa [aux_sym_636, polyDef_175, Polynomial.eval_map] using this
  have key := finset_eval_mem_of_poly_lem_2 (poly_eq_lem_67 Z p.1).le (aux_ne_zero_lem_143 Z p.1)
    (fun r => h (p.1, r) * aux_sym_636 b (p.1, r)) aux_sym_5102
  simp only [poly_sum_aux, poly_eq_of_mvpoly_complex_lem]
  rw [key, mul_assoc, Prod.mk.eta, hb, mul_comm]


private theorem aux_sym_6697 (ξ : AuxStruct22 n) : 0 ≤ aux_sym_1914 ξ :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem aux_le_lem_837 (ξ : AuxStruct22 n) : aux_sym_1914 ξ ≤ n * (1 + ‖ξ‖) ^ 2 := by
  have h1 : aux_sym_1914 ξ ≤ n * ‖ξ‖ ^ 2 := by
    unfold aux_sym_1914
    calc ∑ i, ‖ξ i‖ ^ 2 ≤ ∑ _i : Fin n, ‖ξ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ξ i) 2
      _ = n * ‖ξ‖ ^ 2 := by simp
  have h2 : ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  calc aux_sym_1914 ξ ≤ n * ‖ξ‖ ^ 2 := h1
    _ ≤ n * (1 + ‖ξ‖) ^ 2 := by gcongr

private theorem dist_norm_le_lem_3 (hS : AuxNs5779) (Z : aux_sym_280 n) : ∃ a₀ : ℕ, ∀ p ∈ Z.aux_sym_8060,
    ‖p.2‖ ≤ (2 + aux_sym_1914 p.1) ^ a₀ ∧ ∃ t, Z.auxDef_2664 (ball p.1 (Z.aux_sym_10411 a₀ p.1)) t ∧ t p.1 = p.2 := by
  obtain ⟨-, -, aux_sym_398⟩ := hS n 0 0 Z Fin.elim0
  obtain ⟨a₀, ha₀⟩ := aux_sym_398.exists
  refine ⟨a₀, fun p hp => ⟨(ha₀ p hp).2.1, ?_⟩⟩
  obtain ⟨t, ht, ht₀, -⟩ := (ha₀ p hp).2.2
  exact ⟨t, ht, ht₀⟩

private theorem complex_norm_le_of_mvpoly_lem_3 (M : Polynomial (MvPolynomial (Fin n) ℂ)) (a₀ : ℕ) : ∃ (K : ℝ) (k : ℕ), 0 ≤ K ∧
    ∀ (ξ : AuxStruct22 n) (r : ℂ), ‖r‖ ≤ (2 + aux_sym_1914 ξ) ^ a₀ → ‖aux_sym_636 M (ξ, r)‖ ≤ K * (1 + ‖ξ‖) ^ k := by
  obtain ⟨C, k, hC⟩ := norm_eval_le_of_complex_lem_2 M
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (by simpa using hC 0 0)
  refine ⟨C * (2 * (n + 2) ^ a₀) ^ k, k + 2 * a₀ * k, by positivity, fun ξ r hr => ?_⟩
  have hu : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have h2 : 2 + aux_sym_1914 ξ ≤ (n + 2) * (1 + ‖ξ‖) ^ 2 := by
    have := aux_le_lem_837 ξ
    nlinarith [one_le_pow₀ (n := 2) hu]
  have h3 : (2 + aux_sym_1914 ξ) ^ a₀ ≤ ((n + 2) * (1 + ‖ξ‖) ^ 2) ^ a₀ :=
    pow_le_pow_left₀ (by linarith [aux_sym_6697 ξ]) h2 a₀
  have h4 : 1 ≤ ((n + 2 : ℝ) * (1 + ‖ξ‖) ^ 2) ^ a₀ :=
    one_le_pow₀ (by nlinarith [one_le_pow₀ (n := 2) hu])
  have h5 : 1 + ‖r‖ ≤ 2 * (n + 2) ^ a₀ * (1 + ‖ξ‖) ^ (2 * a₀) := by
    rw [mul_pow, ← pow_mul] at h3 h4
    linarith
  calc ‖aux_sym_636 M (ξ, r)‖ ≤ C * (1 + ‖ξ‖) ^ k * (1 + ‖r‖) ^ k := hC ξ r
    _ ≤ C * (1 + ‖ξ‖) ^ k * (2 * (n + 2) ^ a₀ * (1 + ‖ξ‖) ^ (2 * a₀)) ^ k := by gcongr
    _ = C * (2 * (n + 2) ^ a₀) ^ k * (1 + ‖ξ‖) ^ (k + 2 * a₀ * k) := by
      rw [mul_pow, ← pow_mul, pow_add]; ring

private theorem mvpoly_norm_ne_zero_of_poly_lem (hS : AuxNs5779) (Z : aux_sym_280 n) (b : Polynomial (MvPolynomial (Fin n) ℂ))
    (h : AuxStruct22 n × ℂ → ℂ) (hg : ∃ (B : ℝ) (a : ℕ), ∀ p ∈ Z.aux_sym_8060, ‖h p‖ ≤ B * (1 + aux_sym_1914 p.1) ^ a) (j : ℕ) :
    ∃ (K : ℝ) (k : ℕ), ∀ ξ, MvPolynomial.eval ξ Z.aux_sym_8326 ≠ 0 → ‖poly_sum_aux Z b h j ξ‖ ≤ K * (1 + ‖ξ‖) ^ k := by
  obtain ⟨B, a, hB⟩ := hg
  obtain ⟨a₀, ha₀⟩ := dist_norm_le_lem_3 hS Z
  obtain ⟨aux_sym_7932, aux_sym_1352, h_step_25016, h_step_33515⟩ := complex_norm_le_of_mvpoly_lem_3 b a₀
  obtain ⟨aux_sym_5105, aux_sym_5119, h_step_11521, h_step_47465⟩ := complex_norm_le_of_mvpoly_lem_3 (mvpolyPolyComplexDef_38 Z.eqn j) a₀
  set L : ℝ := |B| * (n + 1) ^ a * aux_sym_7932 * aux_sym_5105
  refine ⟨Z.eqn.natDegree * L, 2 * a + aux_sym_1352 + aux_sym_5119, fun ξ hξ => ?_⟩
  have hu : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have h_step_12338 : ∀ r ∈ (polyDef_175 Z.eqn ξ).roots.toFinset,
      ‖h (ξ, r) * aux_sym_636 b (ξ, r) * aux_sym_636 (mvpolyPolyComplexDef_38 Z.eqn j) (ξ, r)‖ ≤ L * (1 + ‖ξ‖) ^ (2 * a + aux_sym_1352 + aux_sym_5119) := by
    intro r hr
    have hp := mem_of_mvpoly_complex_lem_2 Z hξ hr
    have hr₀ : ‖r‖ ≤ (2 + aux_sym_1914 ξ) ^ a₀ := (ha₀ _ hp).1
    have hh : ‖h (ξ, r)‖ ≤ |B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a) := by
      have h1 : 1 + aux_sym_1914 ξ ≤ (n + 1) * (1 + ‖ξ‖) ^ 2 := by
        have := aux_le_lem_837 ξ
        nlinarith [one_le_pow₀ (n := 2) hu]
      calc ‖h (ξ, r)‖ ≤ B * (1 + aux_sym_1914 ξ) ^ a := hB _ hp
        _ ≤ |B| * (1 + aux_sym_1914 ξ) ^ a := by
          gcongr
          · exact pow_nonneg (by linarith [aux_sym_6697 ξ]) a
          · exact le_abs_self B
        _ ≤ |B| * ((n + 1) * (1 + ‖ξ‖) ^ 2) ^ a := by
          gcongr
          linarith [aux_sym_6697 ξ]
        _ = |B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a) := by rw [mul_pow, ← pow_mul]; ring
    rw [norm_mul, norm_mul]
    calc ‖h (ξ, r)‖ * ‖aux_sym_636 b (ξ, r)‖ * ‖aux_sym_636 (mvpolyPolyComplexDef_38 Z.eqn j) (ξ, r)‖
        ≤ (|B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a)) * (aux_sym_7932 * (1 + ‖ξ‖) ^ aux_sym_1352) * (aux_sym_5105 * (1 + ‖ξ‖) ^ aux_sym_5119) := by
          gcongr
          · exact h_step_33515 ξ r hr₀
          · exact h_step_47465 ξ r hr₀
      _ = L * (1 + ‖ξ‖) ^ (2 * a + aux_sym_1352 + aux_sym_5119) := by simp only [L, pow_add]; ring
  have hcard : ((polyDef_175 Z.eqn ξ).roots.toFinset.card : ℝ) ≤ Z.eqn.natDegree := by
    have := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (polyDef_175 Z.eqn ξ))
    rw [poly_eq_lem_67] at this
    exact_mod_cast this
  have hL : 0 ≤ L := by positivity
  calc ‖poly_sum_aux Z b h j ξ‖ ≤ ∑ r ∈ (polyDef_175 Z.eqn ξ).roots.toFinset,
        ‖h (ξ, r) * aux_sym_636 b (ξ, r) * aux_sym_636 (mvpolyPolyComplexDef_38 Z.eqn j) (ξ, r)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ (polyDef_175 Z.eqn ξ).roots.toFinset, L * (1 + ‖ξ‖) ^ (2 * a + aux_sym_1352 + aux_sym_5119) := Finset.sum_le_sum h_step_12338
    _ = (polyDef_175 Z.eqn ξ).roots.toFinset.card * (L * (1 + ‖ξ‖) ^ (2 * a + aux_sym_1352 + aux_sym_5119)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Z.eqn.natDegree * (L * (1 + ‖ξ‖) ^ (2 * a + aux_sym_1352 + aux_sym_5119)) := by gcongr
    _ = Z.eqn.natDegree * L * (1 + ‖ξ‖) ^ (2 * a + aux_sym_1352 + aux_sym_5119) := by ring

private theorem of_mvpoly_eval_lem (Z : aux_sym_280 n) {ξ : AuxStruct22 n} (hξ : MvPolynomial.eval ξ Z.aux_sym_8326 ≠ 0) :
    (polyDef_175 Z.eqn ξ).Separable := by
  obtain ⟨a, b, hab⟩ := Z.aux_sym_1393
  have aux_sym_5060 := congrArg (Polynomial.map (MvPolynomial.eval ξ)) hab
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map] at aux_sym_5060
  unfold Polynomial.Separable IsCoprime
  refine ⟨Polynomial.C (MvPolynomial.eval ξ Z.aux_sym_8326)⁻¹ * a.map (MvPolynomial.eval ξ),
    Polynomial.C (MvPolynomial.eval ξ Z.aux_sym_8326)⁻¹ * b.map (MvPolynomial.eval ξ), ?_⟩
  calc Polynomial.C (MvPolynomial.eval ξ Z.aux_sym_8326)⁻¹ * a.map (MvPolynomial.eval ξ) * polyDef_175 Z.eqn ξ +
        Polynomial.C (MvPolynomial.eval ξ Z.aux_sym_8326)⁻¹ * b.map (MvPolynomial.eval ξ) *
          Polynomial.derivative (polyDef_175 Z.eqn ξ)
      = Polynomial.C (MvPolynomial.eval ξ Z.aux_sym_8326)⁻¹ * (a.map (MvPolynomial.eval ξ) * polyDef_175 Z.eqn ξ +
          b.map (MvPolynomial.eval ξ) * Polynomial.derivative (polyDef_175 Z.eqn ξ)) := by ring
    _ = Polynomial.C (MvPolynomial.eval ξ Z.aux_sym_8326)⁻¹ * Polynomial.C (MvPolynomial.eval ξ Z.aux_sym_8326) := by
      rw [polyDef_175, aux_sym_5060]
    _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hξ, Polynomial.C_1]

private theorem complex_deriv_of_mvpoly_lem_25 (hS : AuxNs5779) (Z : aux_sym_280 n) (b : Polynomial (MvPolynomial (Fin n) ℂ))
    (h : AuxStruct22 n × ℂ → ℂ) (hh : Z.complexDerivDef_10 h) (j : ℕ) (h_step_30717 : AuxStruct22 n) (hξ : MvPolynomial.eval h_step_30717 Z.aux_sym_8326 ≠ 0) :
    DifferentiableAt ℂ (poly_sum_aux Z b h j) h_step_30717 := by
  obtain ⟨a₀, ha₀⟩ := dist_norm_le_lem_3 hS Z
  obtain ⟨R, hR⟩ : ∃ R, R = (polyDef_175 Z.eqn h_step_30717).roots.toFinset := ⟨_, rfl⟩
  obtain ⟨ρ, h_step_44124⟩ : ∃ ρ, ρ = Z.aux_sym_10411 a₀ h_step_30717 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    have h1 : 0 < ‖MvPolynomial.eval h_step_30717 Z.aux_sym_8326‖ := norm_pos_iff.2 hξ
    have h2 : 0 < 2 + aux_sym_1914 h_step_30717 := by linarith [aux_sym_6697 h_step_30717]
    rw [h_step_44124, aux_sym_280.aux_sym_10411]
    positivity
  have hcard : R.card = Z.eqn.natDegree := by
    rw [hR, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (of_mvpoly_eval_lem Z hξ)),
      IsAlgClosed.card_roots_eq_natDegree, poly_eq_lem_67]
  have hex : ∀ r : R, ∃ t, Z.auxDef_2664 (ball h_step_30717 ρ) t ∧ t h_step_30717 = r := fun r => by
    obtain ⟨t, h1, h2⟩ := (ha₀ (h_step_30717, r.1) (mem_of_mvpoly_complex_lem_2 Z hξ (hR ▸ r.2))).2
    exact ⟨t, h_step_44124 ▸ h1, h2⟩
  choose t ht ht₀ using hex
  have hcont : ∀ r, ContinuousAt (t r) h_step_30717 := fun r =>
    ((ht r).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).continuousAt
  have aux_sym_8036 : ∀ᶠ ξ in 𝓝 h_step_30717, ∀ r r' : R, r ≠ r' → t r ξ ≠ t r' ξ := by
    refine Filter.eventually_all.2 fun r => Filter.eventually_all.2 fun r' => ?_
    by_cases h_step_12771 : r = r'
    · exact Filter.Eventually.of_forall fun _ h' => absurd h_step_12771 h'
    · have : t r h_step_30717 ≠ t r' h_step_30717 := by
        rw [ht₀, ht₀]; exact fun e => h_step_12771 (Subtype.ext e)
      exact ((hcont r).sub (hcont r')).eventually_ne (sub_ne_zero.2 this) |>.mono
        fun _ h' _ e => h' (sub_eq_zero.2 e)
  have hball : ∀ᶠ ξ in 𝓝 h_step_30717, ξ ∈ ball h_step_30717 ρ := isOpen_ball.mem_nhds (mem_ball_self hρ)
  have heq : poly_sum_aux Z b h j =ᶠ[𝓝 h_step_30717] fun ξ => ∑ r : R,
      h (ξ, t r ξ) * aux_sym_636 b (ξ, t r ξ) * aux_sym_636 (mvpolyPolyComplexDef_38 Z.eqn j) (ξ, t r ξ) := by
    filter_upwards [aux_sym_8036, hball] with ξ h_step_40222 h_step_29888
    have hinj : Function.Injective fun r : R => t r ξ := fun r r' e => by
      by_contra h_step_12771; exact h_step_40222 r r' h_step_12771 e
    have hsub : Finset.univ.image (fun r : R => t r ξ) ⊆ (polyDef_175 Z.eqn ξ).roots.toFinset := by
      intro s hs
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hs
      have hp : (ξ, t r ξ) ∈ Z.aux_sym_8060 := (ht r).2.2 ξ h_step_29888
      show t r ξ ∈ (polyDef_175 Z.eqn ξ).roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (aux_ne_zero_lem_143 Z ξ), Polynomial.IsRoot.def]
      simpa [aux_sym_636, polyDef_175, Polynomial.eval_map] using hp.1
    have h_step_10179 : Finset.univ.image (fun r : R => t r ξ) = (polyDef_175 Z.eqn ξ).roots.toFinset := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hcard]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (poly_eq_lem_67 Z ξ).le)
    unfold poly_sum_aux
    rw [← h_step_10179, Finset.sum_image fun r _ r' _ e => hinj e]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  refine DifferentiableAt.fun_sum fun r _ => ?_
  have htd : DifferentiableAt ℂ (t r) h_step_30717 := (ht r).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have h_step_3438 : DifferentiableAt ℂ (fun ξ => h (ξ, t r ξ)) h_step_30717 :=
    (hh _ _ (ht r)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  exact (h_step_3438.mul (mvpoly_complex_of_poly_lem_4 b htd)).mul (mvpoly_complex_of_poly_lem_4 _ htd)

private theorem mvpoly_complex_of_norm_lem (f : AuxStruct22 n → ℂ) (D : MvPolynomial (Fin n) ℂ)
    (hd : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → DifferentiableAt ℂ f ξ) (K : ℝ) (k : ℕ)
    (hK : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k) :
    Differentiable ℂ fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ := by
  intro h_step_30717
  have hu := complex_deriv_of_mvpoly_lem_6 D
  by_cases h₀ : MvPolynomial.eval h_step_30717 D = 0
  · have hball : ∀ᶠ ξ in 𝓝 h_step_30717, ‖MvPolynomial.eval ξ D * f ξ‖ ≤
        (|K| * (2 + ‖h_step_30717‖) ^ k) * ‖MvPolynomial.eval ξ D‖ := by
      filter_upwards [Metric.ball_mem_nhds h_step_30717 one_pos] with ξ hξ
      by_cases h_step_17685 : MvPolynomial.eval ξ D = 0
      · simp [h_step_17685]
      · rw [norm_mul, mul_comm]
        gcongr
        have hle : ‖ξ‖ ≤ ‖h_step_30717‖ + 1 := by
          have := norm_le_norm_add_norm_sub' ξ h_step_30717
          rw [mem_ball, dist_eq_norm] at hξ
          linarith
        calc ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k := hK ξ h_step_17685
          _ ≤ |K| * (1 + ‖ξ‖) ^ k := by gcongr; exact le_abs_self K
          _ ≤ |K| * (2 + ‖h_step_30717‖) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) (abs_nonneg K)
    have h_step_26234 : (fun ξ => MvPolynomial.eval ξ D * f ξ) =O[𝓝 h_step_30717] fun ξ => MvPolynomial.eval ξ D :=
      Asymptotics.IsBigO.of_bound _ hball
    have ht : Tendsto (fun ξ => MvPolynomial.eval ξ D) (𝓝 h_step_30717) (𝓝 0) := by
      simpa [h₀] using (hu h_step_30717).continuousAt.tendsto
    have ho₁ : (fun ξ => MvPolynomial.eval ξ D) =o[𝓝 h_step_30717] fun _ => (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 ht
    have h_step_14987 : (fun ξ => MvPolynomial.eval ξ D) =O[𝓝 h_step_30717] fun ξ => ‖ξ - h_step_30717‖ := by
      simpa [h₀] using (hu h_step_30717).hasFDerivAt.isBigO_sub.norm_right
    have h_step_7688 : (fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ) =o[𝓝 h_step_30717] fun ξ => ‖ξ - h_step_30717‖ * 1 :=
      (h_step_14987.mul_isLittleO (h_step_26234.trans_isLittleO ho₁)).congr_left fun ξ => by ring
    have hfd : HasFDerivAt (fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ) (0 : AuxStruct22 n →L[ℂ] ℂ) h_step_30717 := by
      rw [hasFDerivAt_iff_isLittleO]
      simp only [h₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
        zero_apply]
      have h₂ : (fun ξ : AuxStruct22 n => ‖ξ - h_step_30717‖ * 1) =O[𝓝 h_step_30717] fun ξ => ξ - h_step_30717 := by
        simpa using (Asymptotics.isBigO_refl (fun ξ : AuxStruct22 n => ξ - h_step_30717) (𝓝 h_step_30717)).norm_left
      simpa using h_step_7688.trans_isBigO h₂
    exact hfd.differentiableAt
  · exact ((hu h_step_30717).pow 2).mul (hd h_step_30717 h₀)

private theorem mvpoly_norm_le_of_complex_lem_5 (f : AuxStruct22 n → ℂ) (D : MvPolynomial (Fin n) ℂ) (K : ℝ) (k : ℕ)
    (hK : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k) :
    ∃ (K' : ℝ) (k' : ℕ), ∀ ξ, ‖MvPolynomial.eval ξ D ^ 2 * f ξ‖ ≤ K' * (1 + ‖ξ‖) ^ k' := by
  obtain ⟨C, m, hC⟩ := norm_eval_le_lem D
  refine ⟨C ^ 2 * |K|, 2 * m + k, fun ξ => ?_⟩
  have h1 : 0 ≤ 1 + ‖ξ‖ := by positivity
  by_cases hξ : MvPolynomial.eval ξ D = 0
  · simp only [hξ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, norm_zero]
    positivity
  · rw [norm_mul, norm_pow]
    have hf : ‖f ξ‖ ≤ |K| * (1 + ‖ξ‖) ^ k := (hK ξ hξ).trans (by gcongr; exact le_abs_self K)
    have hD : ‖MvPolynomial.eval ξ D‖ ^ 2 ≤ (C * (1 + ‖ξ‖) ^ m) ^ 2 := by
      gcongr
      exact hC ξ
    calc ‖MvPolynomial.eval ξ D‖ ^ 2 * ‖f ξ‖ ≤ (C * (1 + ‖ξ‖) ^ m) ^ 2 * (|K| * (1 + ‖ξ‖) ^ k) := by
          gcongr
      _ = C ^ 2 * |K| * (1 + ‖ξ‖) ^ (2 * m + k) := by ring

theorem aux_lem_31536 : AuxNs5818 := by
  intro _ hS n Z
  obtain ⟨a, b, hab⟩ := Z.aux_sym_1393
  refine ⟨3, fun h hh hg => ?_⟩
  have key : ∀ j, ∃ M : MvPolynomial (Fin n) ℂ, ∀ ξ,
      MvPolynomial.eval ξ M = MvPolynomial.eval ξ Z.aux_sym_8326 ^ 2 * poly_sum_aux Z b h j ξ := by
    intro j
    obtain ⟨K, k, hK⟩ := mvpoly_norm_ne_zero_of_poly_lem hS Z b h hg j
    obtain ⟨K', k', hK'⟩ := mvpoly_norm_le_of_complex_lem_5 _ Z.aux_sym_8326 K k hK
    exact mvpoly_complex_eq_of_deriv_lem _
      (mvpoly_complex_of_norm_lem _ Z.aux_sym_8326 (complex_deriv_of_mvpoly_lem_25 hS Z b h hh j) K k hK) K' k' hK'
  choose M hM using key
  refine ⟨∑ j ∈ Finset.range Z.eqn.natDegree, Polynomial.C (M j) * Polynomial.X ^ j, ?_, ?_⟩
  · have hd := Z.degree_pos
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := Z.eqn.natDegree - 1) ?_) (by omega)
    intro j hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by simp at hj; omega)
  · intro p hp
    have := mvpoly_poly_mem_of_complex_lem Z a b hab h p hp
    simp only [aux_sym_636, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, hM]
    calc ∑ j ∈ Finset.range Z.eqn.natDegree, MvPolynomial.eval p.1 Z.aux_sym_8326 ^ 2 * poly_sum_aux Z b h j p.1 * p.2 ^ j
        = MvPolynomial.eval p.1 Z.aux_sym_8326 ^ 2 *
            ∑ j ∈ Finset.range Z.eqn.natDegree, poly_sum_aux Z b h j p.1 * p.2 ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [this]; ring

end aux_sym_5167.AuxNs5459
