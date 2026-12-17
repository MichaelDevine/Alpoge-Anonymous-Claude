import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix178
import Proofs.MvPolynomial.MvpolyPolyMatrix33
import Proofs.MvPolynomial.MvpolyMatrixDetEq10
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem norm_card_le_of_complex_lem_24 {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒰 : Finset κ} {c₀ : κ} (hc : c₀ ∈ 𝒰) {T : A}
    (hT : T ∈ complexFinsetProdDef_5 X θ 𝒰) : ‖θ T‖ ≤ (2 + ‖aux_sym_8103 θ c₀ 𝒰 T‖) * ‖θ T c₀‖ ∧
      ∀ k ∈ 𝒰, ‖θ T‖ ≤ (2 + ‖aux_sym_8103 θ c₀ 𝒰 T‖) ^ (𝒰.card + 1) * ‖θ T k‖ := by
  classical
  set R := 2 + ‖aux_sym_8103 θ c₀ 𝒰 T‖ with hR
  have h_step_12408 : 0 < R := by positivity
  have h0 : 0 < ‖θ T c₀‖ := norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 hT.2 c₀ hc)
  have hle : ∀ j, ‖aux_sym_8103 θ c₀ 𝒰 T j‖ ≤ R := fun j => (norm_le_pi_norm _ j).trans (by linarith)
  have h1 : ∀ k, ‖θ T k‖ ≤ R * ‖θ T c₀‖ := fun k => by
    have := hle (some k)
    rwa [show aux_sym_8103 θ c₀ 𝒰 T (some k) = θ T k / θ T c₀ from rfl, norm_div, div_le_iff₀ h0] at this
  have h2 : ‖θ T‖ ≤ R * ‖θ T c₀‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 h1
  refine ⟨h2, fun k hk => h2.trans ?_⟩
  have h3 := hle none
  rw [show aux_sym_8103 θ c₀ 𝒰 T none = θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k from rfl, norm_div,
    div_le_iff₀ (norm_pos_iff.2 hT.2), norm_pow, norm_prod, ← Finset.mul_prod_erase _ _ hk] at h3
  have h4 : ∏ j ∈ 𝒰.erase k, ‖θ T j‖ ≤ (R * ‖θ T c₀‖) ^ (𝒰.erase k).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h1 j
  rw [← Finset.card_erase_add_one hk] at h3 ⊢
  set n := (𝒰.erase k).card
  have h5 : ‖θ T c₀‖ ^ n * ‖θ T c₀‖ ≤ ‖θ T c₀‖ ^ n * (R ^ (n + 1) * ‖θ T k‖) := by
    calc _ = ‖θ T c₀‖ ^ (n + 1) := (pow_succ _ _).symm
      _ ≤ R * (‖θ T k‖ * (R * ‖θ T c₀‖) ^ n) := h3.trans (by gcongr)
      _ = _ := by rw [mul_pow]; ring
  rw [pow_succ' R (n + 1), mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h5 (pow_pos h0 n)) h_step_12408.le

theorem of_complex_norm_lem_6 {G : ℕ} {m : Type} [Fintype m] {U : AuxNs2909 G m} {φ : complexDef_360 G → ℂ} (C : ℝ) (n : ℕ) (hC : 0 ≤ C)
    (h : ∀ v ∈ U.Ω, ‖φ v‖ ≤ C * (2 + ‖U.x v‖) ^ n) : AuxNs5212 U φ := by
  rintro β ⟨-, hm, C', hC'⟩
  refine ⟨C * (2 + |C'|) ^ n + n * |C'|, fun u _ hu => ?_⟩
  have hu' : u ∈ AuxNs14 := lt_of_lt_of_le one_pos hu
  have ha := abs_nonneg C'
  have he : 1 ≤ Real.exp (|C'| * u.im) := Real.one_le_exp (by positivity)
  have h1 : 2 + ‖U.x (β u)‖ ≤ (2 + |C'|) * Real.exp (|C'| * u.im) := by
    have : C' * Real.exp (C' * u.im) ≤ |C'| * Real.exp (|C'| * u.im) :=
      mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)))
        (Real.exp_pos _).le ha
    nlinarith [hC' u hu']
  calc ‖φ (β u)‖ ≤ C * ((2 + |C'|) * Real.exp (|C'| * u.im)) ^ n := (h _ (hm hu')).trans (by gcongr)
    _ = C * (2 + |C'|) ^ n * Real.exp (n * |C'| * u.im) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, mul_assoc]
    _ ≤ _ := by
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left (by positivity)

theorem aux_lem_17930 : auxDef_9013 := by
  intro aux_sym_9404 n0 aux_sym_1335 aux_sym_2362 aux_sym_4537 aux_sym_2578 aux_sym_5595 aux_sym_4867 aux_sym_1794 g r M c 𝒯 hG f e N C hd hinv hgr
  refine ⟨{Φ ∈ F.aux_sym_4243 (co M) | ∀ T ∈ aux_sym_10858 g r, f T = 0 → Φ T = 0}, fun _ h => h.1, Set.ext fun aux_sym_8380 =>
    ⟨fun h => ⟨h.1, fun Φ hΦ => hΦ.2 _ h.1 h.2⟩, fun h => ⟨h.1, by_contra fun hf => ?_⟩⟩⟩
  obtain ⟨aux_sym_4786, aux_sym_3246⟩ := h
  obtain ⟨𝒰, h_step_34892, h𝒰⟩ := finset_iff_of_complex_lem ((aux_sym_9404 g r M c 𝒯 hG).off aux_sym_8380 aux_sym_4786)
  obtain ⟨c₀, hc₀⟩ := h_step_34892.2 none
  obtain ⟨U, ⟨-, h_step_54887, hx⟩, hU, aux_sym_5944⟩ := (aux_sym_2578 g r M c 𝒯 hG).2 𝒰 h_step_34892 _ hc₀
  have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ complexFinsetProdDef_5 (aux_sym_10858 g r) (co M) 𝒰 := fun v => by rw [h_step_54887]; rfl
  have hxp : ∀ v, U.x v = aux_sym_8103 (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  have h_step_6769 : aux_sym_8380 ∈ complexFinsetProdDef_5 (aux_sym_10858 g r) (co M) 𝒰 := ⟨aux_sym_4786, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have h_step_36781 : ∀ T ∈ complexFinsetProdDef_5 (aux_sym_10858 g r) (co M) 𝒰, aux_sym_1184 T ∈ U.Ω := fun T h => by rwa [hO, aux_eq_lem_13595 h.1.1]
  have aux_sym_8036 : ∀ v ∈ U.Ω, co M (sym v) (none, c₀) ≠ 0 := fun v aux_sym_6589 => Finset.prod_ne_zero_iff.1 ((hO v).1 aux_sym_6589).2 _ hc₀
  obtain ⟨P, hP⟩ := aux_sym_5944 ⟨_, h_step_36781 _ h_step_6769⟩
  obtain ⟨k, hk⟩ := (aux_sym_2578 g r M c 𝒯 hG).1 (none, c₀) (aux_sym_1184 aux_sym_8380) (hU.mem _ (h_step_36781 _ h_step_6769)) (aux_sym_8036 _ (h_step_36781 _ h_step_6769))
  have hk' : Function.Injective (fderiv ℂ (fun y p => U.x y (some (k p))) (aux_sym_1184 aux_sym_8380)) := by rw [hx]; exact hk
  obtain ⟨aux_sym_9255, -, 𝓗, hH, -, -, aux_sym_8282, -⟩ := aux_sym_4537 g r
  let φ : complexDef_360 (g + r) → ℂ := fun v => f (sym v) / co M (sym v) (none, c₀) ^ e
  have h_step_46656 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v' = U.x v → φ v' = φ v := fun v aux_sym_6589 v' hv' h => by
    have h1 := aux_sym_8036 v aux_sym_6589
    have h2 := aux_sym_8036 v' hv'
    have := hinv _ (hU.mem v aux_sym_6589) _ (hU.mem v' hv') (co M (sym v') (none, c₀) / co M (sym v) (none, c₀))
      (funext fun j => by
        have h3 : co M (sym v') j / _ = co M (sym v) j / _ := congrFun ((hxp v').symm.trans (h.trans (hxp v))) (some j)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← h3, div_mul_cancel₀ _ h2])
    simp only [φ, this, div_pow]
    field_simp
  have h_step_35405 := aux_sym_1335 _ (fun v => f (sym v)) _ aux_sym_9255 (DifferentiableOn.comp (f := fun v i j => sym v i j) hd
    (fun v _ => (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      (complex_analytic_lem_51 analyticAt_id i j).differentiableAt).differentiableWithinAt) fun v aux_sym_6589 => aux_sym_6589)
  have hφ : AnalyticOnNhd ℂ φ U.Ω := fun v aux_sym_6589 => (h_step_35405 v (hU.mem v aux_sym_6589)).div
    ((((hH _).1 (aux_sym_8282 M _)).1 v (hU.mem v aux_sym_6589)).pow e) (pow_ne_zero _ (aux_sym_8036 v aux_sym_6589))
  have h_step_6903 : AuxNs5212 U φ := of_complex_norm_lem_6 |C| ((𝒰.card + 1) * 4 ^ g * N + e) (abs_nonneg _) fun v aux_sym_6589 => by
    obtain ⟨h1, h2⟩ := norm_card_le_of_complex_lem_24 hc₀ ((hO v).1 aux_sym_6589)
    rw [← hxp] at h1 h2
    obtain ⟨T, hT, hT'⟩ := h_step_34892.1
    set R := 2 + ‖U.x v‖ with hR
    have h_step_2433 : 2 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
    have h3 := hgr _ (hU.mem v aux_sym_6589) T hT (R ^ ((𝒰.card + 1) * 4 ^ g))
      (h_step_2433.trans (le_self_pow₀ (by linarith) (by positivity))) (by
        rw [pow_mul, ← hG.base.card T hT, norm_prod, ← Finset.prod_const, ← Finset.prod_const,
          ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => h2 _ (hT' j hj)) (fun o => by
        obtain ⟨j, hj⟩ := h_step_34892.2 o
        exact (h2 _ hj).trans (mul_le_mul (pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right _ (by positivity)))
          (norm_le_pi_norm (fun c => co M (sym v) (o, c)) j) (norm_nonneg _) (by positivity)))
    simp only [φ]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (aux_sym_8036 v aux_sym_6589)) e), pow_add, pow_mul R _ N,
      ← mul_assoc, mul_assoc _ (R ^ e), ← mul_pow]
    exact h3.trans (by gcongr; exact le_abs_self _)
  obtain ⟨halg, h_step_3772⟩ := aux_sym_5595 _ _ U P (fun p => some (k p)) hP hU.conn
  have h_step_5317 : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (auxDef_2809 γ v) = φ v := fun γ hγ v aux_sym_6589 =>
    h_step_46656 v aux_sym_6589 _ (U.aux_sym_940 γ hγ v aux_sym_6589).1 (U.aux_sym_940 γ hγ v aux_sym_6589).2
  obtain ⟨U', -, h_step_27742, hx'⟩ := aux_sym_4867 _ _ Unit U (fun _ => 1) (fun v _ => φ v) analyticOnNhd_const
    (fun v aux_sym_6589 => analyticAt_pi_iff.2 fun _ => hφ v aux_sym_6589.1) fun γ hγ v aux_sym_6589 _ => ⟨rfl, funext fun _ => h_step_5317 γ hγ v aux_sym_6589⟩
  have h_step_23740 : U'.Ω = U.Ω := by rw [h_step_27742]; simp
  obtain ⟨P', -, hP'⟩ := aux_sym_1794 _ _ U' (fun p => .inl (some (k p))) (h_step_23740 ▸ hU.conn)
    ⟨aux_sym_1184 aux_sym_8380, h_step_23740 ▸ h_step_36781 _ h_step_6769, by rw [hx']; exact hk'⟩ (by
      rw [h_step_23740, hx']
      rintro (j | _ | j)
      · exact halg j
      · exact ((n0 _ _ U.Ω _).2.1 1).congr fun _ _ => by simp
      · exact h_step_3772 _ (h_step_36781 _ h_step_6769) hk' φ hφ h_step_5317 h_step_6903)
  rw [h_step_23740, hx'] at hP'
  let ζ : Option Unit → ℂ := fun o => o.elim 1⁻¹ fun _ => 0
  have hz : Sum.elim (U.x (aux_sym_1184 aux_sym_8380)) ζ ∉ MvPolynomial.zeroLocus ℂ P' := by
    rw [hP']
    rintro ⟨v, aux_sym_6589, h⟩
    have h1 : φ v = 0 := congrFun h (.inr (some ()))
    rw [h_step_46656 _ (h_step_36781 _ h_step_6769) v aux_sym_6589 (funext fun j => congrFun h (.inl j))] at h1
    simp only [φ, aux_eq_lem_13595 aux_sym_4786.1] at h1
    exact div_ne_zero hf (pow_ne_zero _ ((h𝒰 _).1 hc₀)) h1
  obtain ⟨Q, hQ, h_step_17208⟩ : ∃ Q ∈ P', MvPolynomial.aeval (Sum.elim (U.x (aux_sym_1184 aux_sym_8380)) ζ) Q ≠ 0 := by
    by_contra h
    exact hz fun Q hQ => by_contra fun h1 => h ⟨Q, hQ, h1⟩
  have hq : ∀ y, MvPolynomial.eval y (MvPolynomial.aeval (Sum.elim MvPolynomial.X fun o => MvPolynomial.C (ζ o)) Q) =
      MvPolynomial.aeval (Sum.elim y ζ) Q := fun y => by
    rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext j
    rcases j with j | j <;> simp
  obtain ⟨Φ, hΦ, h_step_6692⟩ := (aux_sym_2362 _ _ (aux_sym_10858 g r) (co M) 𝒰 _ hc₀).1
    (MvPolynomial.aeval (Sum.elim MvPolynomial.X fun o => MvPolynomial.C (ζ o)) Q)
  refine (h_step_6692 aux_sym_8380 aux_sym_4786).2 ⟨h_step_6769, by rwa [hq, ← aux_eq_lem_13595 aux_sym_4786.1, ← hxp]⟩ (aux_sym_3246 Φ ⟨hΦ, fun T hT h0 => by_contra fun h1 => ?_⟩)
  obtain ⟨h2, h3⟩ := (h_step_6692 T hT).1 h1
  rw [hq, ← aux_eq_lem_13595 hT.1, ← hxp] at h3
  refine h3 ((hP' ▸ ⟨aux_sym_1184 T, h_step_36781 T h2, ?_⟩ : _ ∈ MvPolynomial.zeroLocus ℂ P') Q hQ)
  simp only [φ, aux_eq_lem_13595 hT.1, h0, zero_div]
  rfl

theorem aux_eq_lem_8891 {g r : ℕ} (M : ℕ) (T : aux_sym_3628 (g + r)) (c : aux_sym_6119 g M) : co M T (none, c) = aux_sym_9136 M (aux_sym_358 T) c := by
  unfold co aux_sym_376 aux_sym_9136 aux_sym_5344
  refine tsum_congr fun n => ?_
  simp [dotProduct, mulVec, Fin.sum_univ_add, aux_sym_358]

theorem aux_lem_11594 : auxDef_7845 := by
  intro good _ aux_sym_9404 aux_sym_5948 aux_sym_4537 aux_sym_2578 h_step_2372 h_step_2821 aux_sym_10673 h_step_32721 aux_sym_3622 aux_sym_1794 g
  classical
  obtain ⟨M₀, aux_sym_7333, h_step_21305⟩ := good g
  refine ⟨M₀, aux_sym_7333, fun M hM hd r c₀ => ⟨M * M, Nat.mul_pos hM hM, dvd_mul_right _ _, ?_⟩⟩
  obtain ⟨c, 𝒯, hG⟩ := h_step_21305 M hM hd
  obtain ⟨c', h_step_53088, hG'⟩ := h_step_21305 (M * M) (Nat.mul_pos hM hM) (hd.mul_right M)
  have h_step_50112 : 2 ∣ M := (show 2 ∣ 4 by norm_num).trans hG.aux_sym_5190.2.1
  let up : aux_sym_3063 g r M → aux_sym_3063 g r (M * M) := fun k => (k.1, fun i => ⟨k.2 i * M, Nat.mul_lt_mul_of_pos_right (k.2 i).2 hM⟩)
  have aux_sym_10764 : ∀ T k, co (M * M) T (up k) = co M T k := fun T k => by
    have : ∀ n : ℕ, ((n * M : ℕ) : ℚ) / ((M * M : ℕ) : ℚ) = (n : ℚ) / M := fun n => by
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hM.ne')]
    simp only [co, up, this]
  obtain ⟨-, -, 𝓗, hH, -, -, aux_sym_8282, hpure⟩ := aux_sym_4537 g r
  let Ok : Finset (aux_sym_3063 g r (M * M)) × (aux_sym_6959 (g + r) → aux_sym_3063 g r M) × aux_sym_6119 g M × (Fin g → aux_sym_6119 g M) × (Fin r → aux_sym_6119 g M) →
      complexDef_360 (g + r) → Prop := fun i v => (aux_sym_6058 h_step_53088 i.1 ∧ up c₀ ∈ i.1 ∧ up (none, i.2.2.1) ∈ i.1) ∧
    sym v ∈ complexFinsetProdDef_5 (aux_sym_10858 g r) (co (M * M)) i.1 ∧ (aux_sym_3730 M i.2.2.1 i.2.2.2.1 i.2.2.2.2 v).det ≠ 0 ∧
      Function.Injective (fderiv ℂ (fun y p => F.aux_sym_138 (co M) c₀ (sym y) (i.2.1 p)) v)
  have key : ∀ i : {i // ∃ v, Ok i v}, ∃ X : AuxStruct68 g r M (M * M) c₀, ∀ v, Ok i.1 v → v ∈ X.U.Ω := by
    rintro ⟨⟨𝒰, f, θ, y, k⟩, v1, ⟨h_step_34892, hc₀, hθ⟩, hv1⟩
    obtain ⟨U, h_step_50177, hU, aux_sym_5944⟩ := (aux_sym_2578 g r _ c' h_step_53088 hG').2 𝒰 h_step_34892 _ hc₀
    obtain ⟨𝓜, aux_sym_3024, hinv, h_step_6903, hM'⟩ := h_step_2372 g r _ c' h_step_53088 hG' 𝒰 h_step_34892 _ hc₀ U h_step_50177 hU
    obtain ⟨hΓ, h_step_54887, hx⟩ := h_step_50177
    have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ complexFinsetProdDef_5 (aux_sym_10858 g r) (co (M * M)) 𝒰 := fun v => by rw [h_step_54887]; rfl
    have hxr : ∀ v j, U.x v (some (up j)) = F.aux_sym_138 (co M) c₀ (sym v) j := fun v j => by
      rw [hx]
      simp only [aux_sym_8103, Option.elim, F.aux_sym_138, aux_sym_10764]
    have aux_sym_8036 : ∀ v ∈ U.Ω, ∀ j, up j ∈ 𝒰 → co M (sym v) j ≠ 0 := fun v aux_sym_6589 j hj =>
      aux_sym_10764 _ _ ▸ Finset.prod_ne_zero_iff.1 ((hO v).1 aux_sym_6589).2 _ hj
    have h_step_54337 : ∀ v ∈ U.Ω, aux_sym_9136 M (aux_sym_358 (sym v)) θ ≠ 0 := fun v aux_sym_6589 => aux_eq_lem_8891 M _ θ ▸ aux_sym_8036 v aux_sym_6589 _ hθ
    obtain ⟨P, hP⟩ := aux_sym_5944 ⟨v1, (hO _).2 hv1.1⟩
    have h_step_455 := hM' P (fun p => up (f p)) hP ⟨v1, (hO _).2 hv1.1, by simpa only [hxr] using hv1.2.2⟩
    have h_step_20762 := hinv _ hθ
    simp only [aux_sym_10764] at h_step_20762
    obtain ⟨h_step_25479, -, n, hn, hw⟩ := aux_sym_10673 g r M _ c' h_step_53088 hG' hM h_step_50112 (by rw [sq]) θ y k
    obtain ⟨δ, hδ, h_step_19398, aux_sym_6035, hC⟩ := h_step_32721 _ _ U _ 𝓜 h_step_455 (aux_sym_3730 M θ y k) (fun v => (co M (sym v) (none, θ))⁻¹ ^ (2 * n)) n hn
      (fun a b => by
        refine Fin.addCases (fun b => ?_) (fun i => ?_) b
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) a
          · have h1 := aux_sym_3024 _ ((hH _).1 (hpure _ ((aux_sym_5948 g fun i => ((y b i : ℕ) : ℚ) / M).2 j)))
            have h2 : ∀ v : complexDef_360 (g + r), sym (aux_sym_1184 (aux_sym_358 (sym v))) = aux_sym_358 (sym v) := fun v =>
              aux_eq_lem_13595 (by rw [aux_sym_358, transpose_submatrix, aux_eq_lem_10538])
            simp only [h2, Rat.cast_div, Rat.cast_natCast] at h1
            simp only [aux_sym_3730, of_apply, Fin.addCases_left, ← aux_eq_lem_8891, div_eq_mul_inv (aux_sym_10000 _ _ _)]
            exact 𝓜.mul_mem h1 h_step_20762
          · simp only [aux_sym_3730, of_apply, Fin.addCases_left, Fin.addCases_right]
            exact mem_of_complex_lem_184 _
        · simp only [aux_sym_3730, of_apply, Fin.addCases_right]
          exact h_step_455.aux_sym_1508 _ (𝓜.mul_mem (aux_sym_3024 _ ((hH _).1 (aux_sym_8282 M _))) h_step_20762) _)
      (𝓜.pow_mem h_step_20762 _) (fun γ hγ => by
        obtain ⟨ε, hε, hl⟩ := h_step_25479 γ (hΓ ▸ hγ)
        refine ⟨ε, hε, fun v aux_sym_6589 => ⟨hl v (hU.mem v aux_sym_6589) (h_step_54337 v aux_sym_6589), ?_⟩⟩
        have h5 := hw γ (hΓ ▸ hγ) v (hU.mem v aux_sym_6589)
        have aux_sym_10106 := U.aux_sym_8917 γ hγ v aux_sym_6589
        have h7 := h_step_54337 v aux_sym_6589
        simp only [aux_eq_lem_8891]
        rw [inv_pow, inv_pow, h5]
        field_simp)
    have h_step_6258 : ∀ v, Ok (𝒰, f, θ, y, k) v → v ∈ U.Ω ∧ δ v ≠ 0 := fun v h =>
      ⟨(hO _).2 h.2.1, aux_sym_6035 v ((hO _).2 h.2.1) h.2.2.1 (pow_ne_zero _ (inv_ne_zero (aux_sym_8036 v ((hO _).2 h.2.1) _ hθ)))
        (by simpa only [hxr] using h.2.2.2)⟩
    obtain ⟨h1, h2⟩ := h_step_6258 v1 ⟨⟨h_step_34892, hc₀, hθ⟩, hv1⟩
    obtain ⟨C, hCf, h_step_19205, h_step_41414, h_step_48981, h_step_38903⟩ := hC v1 h1 h2
    obtain ⟨n', U', C', ι, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197, h_step_33036, aux_sym_8291⟩ := aux_sym_3622 _ _ U v1 C δ (h_step_455.aux_sym_5420 δ hδ) h_step_41414
      (hCf ▸ (h_step_455.alg δ hδ h_step_19398).mono C.sub) fun γ hγ v aux_sym_6589 => ⟨h_step_19398 γ hγ v (C.sub aux_sym_6589), (h_step_38903 γ hγ).1 v aux_sym_6589⟩
    have hsub : U'.Ω ⊆ U.Ω := e2 ▸ C.sub
    have hnorm : ∀ v, ‖U.x v‖ ≤ ‖U'.x v‖ := fun v =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => h_step_33036 v j ▸ norm_le_pi_norm _ _
    have hcon : IsPreconnected U'.Ω := by rw [e2, h_step_41414]; exact (h_step_6903 δ hδ).2
    have aux_sym_3246 : C'.W = U'.Ω := aux_sym_7858.trans e2.symm
    obtain ⟨P', hP'⟩ := aux_sym_1794 _ _ U' C'.f hcon ⟨v1, C'.sub C'.mem, C'.aux_sym_7565 v1 C'.mem⟩ (aux_sym_3246 ▸ C'.aux_sym_9447)
    refine ⟨⟨n', U', v1, C', P', fun j => ι (some (up j)), ⟨e1 ▸ hU.aux_sym_5410, fun v aux_sym_6589 => hU.mem v (hsub aux_sym_6589), ?_,
      fun v aux_sym_6589 v' hv' h => e1 ▸ hU.sep v (hsub aux_sym_6589) v' (hsub hv') (funext fun j => by rw [← h_step_33036, ← h_step_33036, h]), hcon⟩,
      ⟨⟨aux_sym_3246, aux_sym_755.trans h_step_19205⟩, fun γ hγ => ?_, fun i j β hβ => ?_, fun a i j => (aux_sym_8291 a i j).imp fun _ h v _ => h v⟩, hP',
      e1.trans hΓ, fun v aux_sym_6589 => ⟨aux_sym_8036 v (hsub aux_sym_6589) _ hc₀, fun j => (h_step_33036 v _).trans (hxr v j)⟩,
      fun p => ⟨f p, by rw [aux_sym_8197, hCf]; rfl⟩⟩, fun v h => ?_⟩
    · obtain ⟨K, hK⟩ := hU.aux_sym_6938
      refine ⟨|K|, fun v aux_sym_6589 i j => (hK v (hsub aux_sym_6589) i j).trans ?_⟩
      have := norm_nonneg (U.x v)
      exact mul_le_mul (le_abs_self _) (Real.log_le_log (by positivity) (by linarith [hnorm v]))
        (Real.log_nonneg (by linarith)) (abs_nonneg _)
    · rw [aux_sym_6595]
      exact (h_step_38903 γ (e1 ▸ hγ)).2.imp fun ε h => ⟨h.1, fun v aux_sym_6589 => h.2 v (hsub aux_sym_6589)⟩
    · rw [aux_sym_6595]
      exact (h_step_6903 _ (h_step_48981 i j)).1 β ⟨hβ.1, fun u hu => hsub (hβ.2.1 hu),
        hβ.2.2.imp fun K hK u hu => (hnorm _).trans (hK u hu)⟩
    · show v ∈ U'.Ω
      rw [e2, h_step_41414]
      exact h_step_6258 v h
  choose X hX using key
  refine ⟨Set.range X, Set.finite_range X, fun v aux_sym_6589 h0 => ?_⟩
  obtain ⟨𝒰, h_step_34892, h𝒰⟩ := finset_iff_of_complex_lem ((aux_sym_9404 g r _ c' h_step_53088 hG').off _ aux_sym_6589)
  obtain ⟨f, hf⟩ := (aux_sym_2578 g r M c 𝒯 hG).1 c₀ v aux_sym_6589 h0
  choose k hk using ((aux_sym_9404 g r M c 𝒯 hG).off _ aux_sym_6589).2
  have h2 : sym (aux_sym_1184 (aux_sym_358 (sym v))) = aux_sym_358 (sym v) := aux_eq_lem_13595 aux_sym_6589.2.1
  obtain ⟨y, hy⟩ := (h_step_2821 g M hM h_step_50112).1 (aux_sym_1184 (aux_sym_358 (sym v))) (by show sym _ ∈ aux_sym_5808 g; rw [h2]; exact aux_sym_6589.2)
  rw [h2] at hy
  have h_step_6258 : Ok (𝒰, f, k none, y, fun i => k (some ⟨(i, i), le_rfl⟩)) v :=
    ⟨⟨h_step_34892, (h𝒰 _).2 (by rwa [aux_sym_10764]), (h𝒰 _).2 (by rw [aux_sym_10764]; exact hk none)⟩,
      ⟨aux_sym_6589, Finset.prod_ne_zero_iff.2 fun j hj => (h𝒰 j).1 hj⟩,
      (aux_sym_10673 g r M _ c' h_step_53088 hG' hM h_step_50112 (by rw [sq]) _ y _).2.1 v aux_sym_6589 (aux_eq_lem_8891 M _ _ ▸ hk none) (fun i => hk _) hy, hf⟩
  exact ⟨_, ⟨⟨_, v, h_step_6258⟩, rfl⟩, hX _ v h_step_6258⟩

end aux_sym_2832.aux_sym_5475
