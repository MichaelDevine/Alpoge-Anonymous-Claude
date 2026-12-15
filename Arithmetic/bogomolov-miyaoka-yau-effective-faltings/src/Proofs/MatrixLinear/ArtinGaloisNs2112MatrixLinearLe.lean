import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

theorem matrix_linear_le_lem_1352 {a m e l w : ℕ} {μ : ENNReal} (hμ : μ = (l : ENNReal) / w)
    (h : (a : ENNReal) + m / (e * μ) ≤ m) : a ≤ m ∧ m * w ≤ (m - a) * e * l := by
  have ham : a ≤ m := by
    have : (a : ENNReal) ≤ m := le_trans le_self_add h
    exact_mod_cast this
  refine ⟨ham, ?_⟩
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  subst hμ
  have h1 : (m : ENNReal) / (e * ((l : ENNReal) / w)) ≤ ((m - a : ℕ) : ENNReal) := by
    rw [ENNReal.natCast_sub]
    exact ENNReal.le_sub_of_add_le_left (ENNReal.natCast_ne_top _) h
  have hw0 : (w : ENNReal) ≠ 0 := by exact_mod_cast hw.ne'
  have coeff_ne_zero_of_val_lem : (e : ENNReal) * ((l : ENNReal) / w) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hw0)
  rw [ENNReal.div_le_iff_le_mul (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl coeff_ne_zero_of_val_lem)] at h1
  have h2 : (m : ENNReal) * w ≤ ((m - a : ℕ) : ENNReal) * e * l :=
    calc (m : ENNReal) * w ≤ ((m - a : ℕ) : ENNReal) * (e * ((l : ENNReal) / w)) * w := by gcongr
      _ = ((m - a : ℕ) : ENNReal) * e * l := by
        rw [mul_assoc, mul_assoc, mul_assoc, ENNReal.div_mul_cancel hw0 (ENNReal.natCast_ne_top _)]
  exact_mod_cast h2

theorem matrix_linear_le_lem_214 {a m e l w k : ℕ} (hl : 0 < l) (hwl : w ≤ l) (artin_galois_eq_lem_8704 : k ≤ m)
    (ham : a ≤ m) (h : m * w ≤ (m - a) * e * l) : a * e + k ≤ m * e + k * (l - w) / l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ham
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hwl
  simp only [Nat.add_sub_cancel_left] at h ⊢
  have log_height_le_lem_26 := Nat.div_add_mod (k * v) (w + v)
  have absDef_164 := Nat.mod_lt (k * v) hl
  by_contra hc
  push Not at hc
  have h3 : d * e + k * v / (w + v) + 1 ≤ k := by nlinarith
  nlinarith [Nat.mul_le_mul_left (w + v) h3, Nat.mul_le_mul_right w artin_galois_eq_lem_8704]

theorem matrix_linear_le_lem_1778 {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {γ x : Γ₀}
    (h0 : γ ≠ 0) (h1 : γ ≤ 1) {N M : ℕ} (hNM : N ≤ M) (h : γ ^ N * x ≤ γ ^ M) : x ≤ 1 :=
  (pow_ne_zero N h0).isUnit.le_of_mul_le_mul_left
    (by rw [mul_one]; exact h.trans (pow_le_pow_right_of_le_one' h1 hNM))

theorem det_mem_of_matrix_lem_40 {K : Type} [Field K] (O : ValuationSubring K) {p : ℕ}
    (M : Matrix (Fin p) (Fin p) K) (h : ∀ a i, M a i ∈ O) : M.det ∈ O := by
  have hM : M = (O.subtype : O →+* K).mapMatrix (Matrix.of fun a i => (⟨M a i, h a i⟩ : O)) := by
    ext a i; rfl
  rw [hM, ← RingHom.map_det]
  exact (Matrix.det (Matrix.of fun a i => (⟨M a i, h a i⟩ : O))).2

theorem val_sum_le_lem_2 {K : Type} [Field K] (O : ValuationSubring K) {π U G : K}
    {t m a e : ℕ} {c : Fin t → K} (M : Fin t → Fin m → K) (cf : Fin m → ℕ)
    (hU : O.valuation U = O.valuation π ^ e) (heq : U ^ a * G = ∑ i, c i * ∏ j, M i j)
    (hc : ∀ i, c i ∈ O)
    (hM : ∀ i j, O.valuation (M i j) * O.valuation π ^ cf j ≤ O.valuation π ^ e) :
    O.valuation π ^ (a * e + ∑ j, cf j) * O.valuation G ≤ O.valuation π ^ (m * e) := by
  have hs : O.valuation ((∑ i, c i * ∏ j, M i j) * π ^ ∑ j, cf j) ≤ O.valuation π ^ (m * e) := by
    rw [Finset.sum_mul]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_mul, map_mul, map_prod, map_pow, ← Finset.prod_pow_eq_pow_sum, mul_assoc,
      ← Finset.prod_mul_distrib]
    calc _ ≤ 1 * ∏ j : Fin m, O.valuation π ^ e :=
          mul_le_mul' ((O.valuation_le_one_iff _).2 (hc i)) (Finset.prod_le_prod fun j _ => hM i j)
      _ = _ := by
        rw [one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [← heq, map_mul, map_mul, map_pow, map_pow, hU] at hs
  convert hs using 1
  rw [← pow_mul, pow_add, mul_comm e a, mul_right_comm]

theorem card_sum_eq_lem_24 {m p n : ℕ} (J : Fin m → Fin p → Fin n) (i : Fin n) :
    Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} =
      ∑ e, (Finset.univ.filter fun a => J e a = i).card := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

theorem matrix_linear_eq_lem_2460 : IsArtinGaloisEqPred856 := by
  intro h_step_hyp_53560 h_step_hyp_53914 h_step_hyp_32340 h_computable_hyp_72 h_step_hyp_21922 h_eq_hyp_2228 h_step_hyp_52250 L K _ _ _ _ X Δ n p m E Y τ g b q z ι h_step_hyp_18170 h_step_hyp_31208 hτ
    h_step_hyp_17640 hq matrix_det_le_of_cont_lem
  obtain ⟨hn, h_step_hyp_4128, hwl, -⟩ := h_step_hyp_18170
  obtain ⟨D, h_sum_hyp_218, h_step_hyp_15138⟩ := h_step_hyp_32340 L K X n b q z hn hq matrix_det_le_of_cont_lem.parameters
  have h_step_hyp_21172 : ∀ j i, ι j = some i → z i ≠ 0 := by
    intro j i hji hz
    obtain ⟨l, hl⟩ := Δ.proper j
    have hmem := artin_galois_mem_of_prime_lem_42 q (mvpolyPolyDef_636 Δ b j) l
    rw [matrix_det_le_of_cont_lem.ideal j, hji] at hmem
    obtain ⟨c, -, hc⟩ := hmem
    simp only [Option.elim, hz, Fin.sum_univ_one, Matrix.cons_val_zero, mul_zero] at hc
    simp only [mvpolyPolyDef_636, div_eq_zero_iff, pow_eq_zero_iff', X.x_ne b, false_and, or_false] at hc
    exact hl hc
  refine ⟨fun J => (g : K) * (∏ e, mvpolyPolyMvpolyDef (D ∘ J e) fun a => (τ a : K)) / (p.factorial : K) ^ m *
    ∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} * (Δ.level - Δ.weight j) / Δ.level),
    fun J => ?_, ?_⟩
  swap
  · rw [h_computable_hyp_72 L K n p m D z (fun a => (τ a : K)) (g : K) h_sum_hyp_218]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_div_cancel_right₀]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    cases hj : ι j with
    | none => exact one_ne_zero
    | some i => exact pow_ne_zero _ (h_step_hyp_21172 j i hj)
  apply h_step_hyp_53914 L K X n b q _ hn h_step_hyp_4128
  intro O p' h_step_hyp_50426 hp' h_eq_hyp_1350
  have hmem : ∀ w, w ∈ O ↔ w ∈ X.localRing b p' := fun w => by rw [← h_eq_hyp_1350]; rfl
  have h_step_hyp_52242 : ∀ c : L, algebraMap L K c ∈ O := fun c =>
    (hmem _).2 (ideal_prime_mem_lem_18 p' ((X.artin_galois_eq_lem_7100 b).algebraMap_mem c))
  have prop_fld_2140 : ∀ i, ∀ w ∈ O, D i w ∈ O := fun i w hw => (hmem _).2 (h_step_hyp_15138 p' hp' i w ((hmem w).1 hw))
  have h_poly_hyp_98 : X.localRing b q ⊆ O := fun w hw => (hmem w).2 (prime_subset_lem_6 hp' hw)
  have h_mem_hyp_2126 : ∀ i, z i ∈ O := fun i =>
    h_poly_hyp_98 (prime_mem_lem_10 q (by rw [← matrix_det_le_of_cont_lem.parameters]; exact artin_galois_mem_of_prime_lem_42 q z i))
  have h_step_hyp_56208 : PolynomialRingsTransportNs2 X O := ⟨h_step_hyp_50426, b, p', h_eq_hyp_1350⟩
  have hfac : ((p.factorial : K) ^ m)⁻¹ ∈ O := by
    have := h_step_hyp_52242 (((p.factorial : L) ^ m)⁻¹)
    simpa using this
  have h_step_hyp_18124 : ∀ (j) (f : Fin n → ℕ), (ι j).elim 1 (fun i => z i ^ f i) ∈ O := by
    intro j f
    cases ι j with
    | none => exact O.one_mem
    | some i => exact pow_mem (h_mem_hyp_2126 i) _
  have h_step_hyp_37100 : ∀ f : Fin Δ.count → Fin n → ℕ, (∏ j, (ι j).elim 1 fun i => z i ^ f j i) ∈ O :=
    fun f => prod_mem fun j _ => h_step_hyp_18124 j (f j)
  beta_reduce
  rw [div_eq_mul_inv, mul_right_comm]
  refine mul_mem ?_ hfac
  rcases h_step_hyp_31208 O h_step_hyp_56208 with hW | hW
  · have hE : ∀ x : E, (x : K) ∈ O := fun x => by
      have : x ∈ O.comap (algebraMap E K) := hW ▸ ValuationSubring.mem_top x
      exact ValuationSubring.mem_comap.1 this
    refine mul_mem (mul_mem (hE g) (prod_mem fun e _ => ?_)) (h_step_hyp_37100 _)
    exact det_mem_of_matrix_lem_40 O _ fun a i => prop_fld_2140 _ _ (hE _)
  obtain ⟨u, a, hu, ham, hreg⟩ := h_step_hyp_17640 _ hW
  have h_step_hyp_34394 : IsRegularOn L p m (O.comap (algebraMap E K) : Set E) (power_2 L m τ (u ^ a * g)) := by
    simpa only [power_2, smul_smul] using hreg
  obtain ⟨t, c, y, hc, hy, hpb⟩ := h_step_hyp_21922 L K E p m τ (u ^ a * g) _ hτ h_step_hyp_34394
  have h_mem_hyp_2236 : ∀ i, (c i : K) ∈ O := fun i => ValuationSubring.mem_comap.1 (hc i)
  have h_mem_hyp_2612 : ∀ i e i', (y i e i' : K) ∈ O := fun i e i' => ValuationSubring.mem_comap.1 (hy i e i')
  have heq : ∀ J : Fin m → Fin p → Fin n,
      (u : K) ^ a * ((g : K) * ∏ e, mvpolyPolyMvpolyDef (D ∘ J e) fun a => (τ a : K)) =
      ∑ i, (c i : K) * ∏ e, mvpolyPolyMvpolyDef (D ∘ J e) fun i' => (y i e i' : K) := fun J => by
    have h := hpb fun e => D ∘ J e
    push_cast at h
    rw [← h, mul_assoc]
  obtain ⟨-, π, hπ, hdisc⟩ := h_step_hyp_53560 L K X O h_step_hyp_56208
  have hu0 : (u : K) ≠ 0 := by simpa using hu.1
  have h_val_hyp_30 : O.valuation (u : K) < 1 := (val_iff_lem_86 (algebraMap E K) O u).1 hu.val_lt_of_irred_lem
  obtain ⟨j, hj⟩ := hdisc _ hu0
  have nat_deg_lt_fld_2 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ.1
  have h_step_hyp_15080 : O.valuation π < 1 := hπ.val_lt_of_irred_lem
  have h_lt_hyp_1296 : 0 ≤ j := by
    by_contra hneg
    push Not at hneg
    have := one_le_zpow_of_nonpos₀ (zero_lt_iff.2 nat_deg_lt_fld_2) h_step_hyp_15080.le hneg.le
    rw [← hj] at this
    exact absurd h_val_hyp_30 (not_lt.2 this)
  obtain ⟨e0, rfl⟩ := Int.eq_ofNat_of_zero_le h_lt_hyp_1296
  rw [zpow_natCast] at hj
  have h_eq_hyp_3328 : ArtinGaloisNs2368 E O (O.comap (algebraMap E K)) e0 := ⟨rfl, π, u, hπ, hu, hj⟩
  have he0 := h_eq_hyp_3328.nat_deg_exists_lem_2
  have artin_galois_exists_lem_376 : artinGaloisDef_496 X (IsValExistsPred4 Δ) E (O.comap (algebraMap E K)) ≤
      e0 * IsValExistsPred4 Δ O :=
    iInf_le_of_le O (iInf_le_of_le e0 (iInf_le_of_le ⟨h_step_hyp_56208, h_eq_hyp_3328⟩ le_rfl))
  have h_le_hyp_5828 : (a : ENNReal) + m / (e0 * IsValExistsPred4 Δ O) ≤ m :=
    le_trans (add_le_add_right (ENNReal.div_le_div_left artin_galois_exists_lem_376 _) _) ham
  have h_le_hyp_5486 : HasTrdeg L E p := ⟨τ, hτ⟩
  rcases h_step_hyp_52250 L K X Δ n b q z ι D O matrix_det_le_of_cont_lem h_sum_hyp_218 h_step_hyp_56208 h_poly_hyp_98 prop_fld_2140 with hμ | ⟨ideal_zmod_eventually_lem, i0, hj0, hzi, hμ⟩
  · obtain ⟨ha, core_arithmetic_prop_lem_2620⟩ := matrix_linear_le_lem_1352 (l := 1) (w := 1) (by rw [hμ]; simp) h_le_hyp_5828
    refine mul_mem ?_ (h_step_hyp_37100 _)
    rw [← O.valuation_le_one_iff]
    refine matrix_linear_le_lem_1778 nat_deg_lt_fld_2 h_step_hyp_15080.le (N := a * e0 + ∑ _e : Fin m, 1) (M := m * e0) ?_
      (val_sum_le_lem_2 O _ (fun _ => 1) hj (heq J) h_mem_hyp_2236 fun i e => ?_)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at core_arithmetic_prop_lem_2620 ⊢
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
      simp only [Nat.add_sub_cancel_left] at core_arithmetic_prop_lem_2620
      nlinarith
    · rw [pow_one, ← hj]
      exact (h_eq_hyp_2228 L K E p e0 O π u (D ∘ J e) (y i e) h_le_hyp_5486 h_step_hyp_52242 hπ hu hj (fun a' => prop_fld_2140 _)
        (h_mem_hyp_2612 i e)).1
  have hγ : O.valuation π = O.valuation (z i0) := hπ.eq hzi
  rw [hγ] at hj
  have h_log_hyp_186 : O.valuation (z i0) ≠ 0 := (Valuation.ne_zero_iff _).2 hzi.1
  obtain ⟨ha, core_arithmetic_prop_lem_2620⟩ := matrix_linear_le_lem_1352 hμ h_le_hyp_5828
  by_cases hinj : ∀ e, Function.Injective (J e)
  swap
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨e, a1, a2, h12, coeff_ne_zero_of_val_lem⟩ := hinj
    have diff_det_eq_of_matrix_lem_6 : mvpolyPolyMvpolyDef (D ∘ J e) (fun a => (τ a : K)) = 0 :=
      Matrix.det_zero_of_row_eq coeff_ne_zero_of_val_lem (funext fun i => by simp [h12])
    rw [Finset.prod_eq_zero (Finset.mem_univ e) diff_det_eq_of_matrix_lem_6, mul_zero, zero_mul]
    exact O.zero_mem
  set cf : Fin m → ℕ := fun e => (Finset.univ.filter fun a => J e a = i0).card with hcf
  have h_le_hyp_8828 : ∀ e, cf e ≤ 1 := fun e => Finset.card_le_one.2 fun a1 h1 a2 h2 => hinj e (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1, h2])
  have hk : ∑ e, cf e ≤ m :=
    calc ∑ e, cf e ≤ ∑ _e : Fin m, 1 := Finset.sum_le_sum fun e _ => h_le_hyp_8828 e
      _ = m := by simp
  have hcard : Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i0} = ∑ e, cf e :=
    card_sum_eq_lem_24 J i0
  have supp_coeff_le_of_mvpoly_poly_lem_80 := val_sum_le_lem_2 O _ cf hj (heq J) h_mem_hyp_2236 fun i e => by
    by_cases hce : cf e = 0
    · rw [hce, pow_zero, mul_one, ← hj]
      refine (h_eq_hyp_2228 L K E p e0 O (z i0) u (D ∘ J e) (y i e) h_le_hyp_5486 h_step_hyp_52242 hzi hu hj (fun a' => prop_fld_2140 _)
        (h_mem_hyp_2612 i e)).2 fun a' => ?_
      have coeff_ne_zero_of_val_lem : J e a' ≠ i0 := Finset.card_filter_eq_zero_iff.1 hce a' (Finset.mem_univ _)
      simp [h_sum_hyp_218.1, coeff_ne_zero_of_val_lem]
    · rw [le_antisymm (h_le_hyp_8828 e) (Nat.pos_of_ne_zero hce), pow_one, ← hj]
      exact (h_eq_hyp_2228 L K E p e0 O (z i0) u (D ∘ J e) (y i e) h_le_hyp_5486 h_step_hyp_52242 hzi hu hj (fun a' => prop_fld_2140 _)
        (h_mem_hyp_2612 i e)).1
  have h_prod_le_hyp_14 : O.valuation (∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} * (Δ.level - Δ.weight j) /
        Δ.level)) ≤
      O.valuation (z i0) ^ ((∑ e, cf e) * (Δ.level - Δ.weight ideal_zmod_eventually_lem) / Δ.level) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ideal_zmod_eventually_lem), hj0, map_mul, Option.elim_some, map_pow,
      hcard]
    refine le_trans (mul_le_mul' le_rfl (d := 1) ?_) (le_of_eq (mul_one _))
    rw [map_prod]
    exact Finset.prod_le_one fun j _ => (O.valuation_le_one_iff _).2 (h_step_hyp_18124 j _)
  rw [← O.valuation_le_one_iff, map_mul]
  refine matrix_linear_le_lem_1778 h_log_hyp_186 hzi.val_lt_of_irred_lem.le (N := a * e0 + ∑ e, cf e)
    (M := m * e0 + (∑ e, cf e) * (Δ.level - Δ.weight ideal_zmod_eventually_lem) / Δ.level)
    (matrix_linear_le_lem_214 Δ.witt_subspace_le_lem_176 (hwl ideal_zmod_eventually_lem) hk ha core_arithmetic_prop_lem_2620) ?_
  rw [← mul_assoc, pow_add _ (m * e0)]
  exact mul_le_mul' supp_coeff_le_of_mvpoly_poly_lem_80 h_prod_le_hyp_14


end Arithmetic2.ArtinGaloisNs2112
