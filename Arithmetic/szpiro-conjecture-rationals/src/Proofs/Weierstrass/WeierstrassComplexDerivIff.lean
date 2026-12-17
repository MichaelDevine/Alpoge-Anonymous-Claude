module
public import Proofs.General.AuxLemmas1289

@[expose] public section

namespace AuxNs3019

open Real UpperHalfPlane CongruenceSubgroup

private theorem complex_iff_lem_64 (Λ : PeriodPair) :
    ∃ Ω : ℝ, ∀ x : ℝ, (x : ℂ) ∈ Λ.lattice ↔ ∃ n : ℤ, x = n * Ω := by
  let S : AddSubgroup ℝ := Λ.lattice.toAddSubgroup.comap Complex.ofRealHom.toAddMonoidHom
  have hS : ∀ x : ℝ, x ∈ S ↔ (x : ℂ) ∈ Λ.lattice := fun x => Iff.rfl
  have hdisc : DiscreteTopology S := by
    let e : S → Λ.lattice := fun x => ⟨((x : ℝ) : ℂ), (hS x).1 x.2⟩
    have hc : Continuous e :=
      (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _
    have hi : Function.Injective e := by
      intro x y h
      exact Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val h))
    exact DiscreteTopology.of_continuous_injective hc hi
  have hcyc : IsAddCyclic S := AddSubgroup.discrete_iff_addCyclic.mpr hdisc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  refine ⟨(g : ℝ), fun x => ?_⟩
  rw [← hS]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨x, hx⟩)
    refine ⟨n, ?_⟩
    have h := congrArg Subtype.val hn
    simp only [AddSubgroup.coe_zsmul] at h
    rw [← h, zsmul_eq_mul]
  · rintro ⟨n, rfl⟩
    rw [← zsmul_eq_mul]
    exact S.zsmul_mem g.2 n

private theorem complex_lt_of_deriv_lem_2 {L G : ℂ → ℂ} {σ : ℝ} (hσ : σ < 2)
    (hL : DifferentiableOn ℂ L {s : ℂ | σ < s.re}) (hG : Differentiable ℂ G)
    (h : ∀ s : ℂ, 2 < s.re → L s = G s) : ∀ s : ℂ, σ < s.re → L s = G s := by
  have hU : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h_step_20551 := hL.analyticOnNhd hU
  have h_step_16401 : AnalyticOnNhd ℂ G {s : ℂ | σ < s.re} := fun s _ => hG.analyticAt s
  have hpre : IsPreconnected {s : ℂ | σ < s.re} := (convex_halfSpace_re_gt σ).isPreconnected
  have h3 : (3 : ℂ) ∈ {s : ℂ | σ < s.re} := by
    change σ < (3 : ℂ).re
    norm_num
    linarith
  have aux_sym_398 : L =ᶠ[nhds (3 : ℂ)] G := by
    have hmem : {s : ℂ | (2 : ℝ) < s.re} ∈ nhds (3 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with s hs
    exact h s hs
  intro s hs
  exact h_step_20551.eqOn_of_preconnected_of_eventuallyEq h_step_16401 hpre h3 aux_sym_398 hs

open scoped Classical in
private theorem prod_eq_of_weierstrass_lem_3 (W : WeierstrassCurve ℤ) :
    aux_sym_5228 W = ∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p := by
  unfold aux_sym_5228 prodDef_40
  exact Finset.prod_congr rfl fun p _ => by split_ifs <;> rfl

private theorem le_of_weierstrass_lem_7 (W : WeierstrassCurve ℤ) : 1 ≤ aux_sym_5228 W := by
  unfold aux_sym_5228 prodDef_40
  change 0 < _
  refine Finset.prod_pos fun p hp => ?_
  have := Nat.pos_of_mem_primeFactors hp
  split_ifs <;> positivity

private theorem log_lt_lem_30 : Real.log 110592 < 12 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : Real.exp 12 = Real.exp 1 ^ 12 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  calc (110592 : ℝ) < 2.7182818283 ^ 12 := by norm_num
    _ ≤ Real.exp 1 ^ 12 :=
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 12

private theorem log_le_lem_793 {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (h : (M : ℝ) ≤ 110592 * N) :
    0 ≤ 1 + Real.log M ∧ 1 + Real.log M ≤ 13 + Real.log N := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ Real.log M := Real.log_nonneg hM'
  refine ⟨by linarith, ?_⟩
  have h1 : Real.log M ≤ Real.log (110592 * N) := Real.log_le_log (by linarith) h
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  linarith [log_lt_lem_30]

private theorem aux_le_lem_9342 {M N : ℕ} (h : (M : ℝ) ≤ 110592 * N) :
    (M : ℝ) ^ (1 / 4 : ℝ) ≤ 19 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  calc (M : ℝ) ^ (1 / 4 : ℝ) ≤ (110592 * N : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = (110592 : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 19 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        gcongr
        calc (110592 : ℝ) ^ (1 / 4 : ℝ) ≤ ((19 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = 19 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num

private theorem aux_le_lem_2973 {M N : ℕ} (n : ℕ) (h : (M : ℝ) ≤ 110592 * N) :
    (M : ℝ) ^ (1 / (n + 1) : ℝ) ≤ 110592 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
  have he0 : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  have he1 : (1 / (n + 1) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  calc (M : ℝ) ^ (1 / (n + 1) : ℝ) ≤ (110592 * N : ℝ) ^ (1 / (n + 1) : ℝ) :=
        Real.rpow_le_rpow (by positivity) h he0
    _ = (110592 : ℝ) ^ (1 / (n + 1) : ℝ) * (N : ℝ) ^ (1 / (n + 1) : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 110592 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
        gcongr
        calc (110592 : ℝ) ^ (1 / (n + 1) : ℝ) ≤ (110592 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
          _ = 110592 := Real.rpow_one _

private theorem aux_le_lem_7137 {a b x y S : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hx0 : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ≤ 19 * y) (hS : 0 ≤ S) :
    10 ^ 9 * a ^ 3 * (1 * 10 ^ 4 * 1 * x * a) * S ≤ 10 ^ 15 * b ^ 4 * y * S := by
  have aux_sym_989 : 0 ≤ b := ha0.trans hab
  have h1 : a ^ 4 * x ≤ b ^ 4 * (19 * y) := by gcongr
  have hP : 0 ≤ b ^ 4 * y * S := by positivity
  calc 10 ^ 9 * a ^ 3 * (1 * 10 ^ 4 * 1 * x * a) * S = 10 ^ 13 * (a ^ 4 * x) * S := by ring
    _ ≤ 10 ^ 13 * (b ^ 4 * (19 * y)) * S := by gcongr
    _ = 19 / 100 * (10 ^ 15 * b ^ 4 * y * S) := by ring
    _ ≤ 10 ^ 15 * b ^ 4 * y * S := by nlinarith

private theorem aux_le_lem_10355 {C a b x y S : ℝ} (hC : 0 ≤ C) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hx0 : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ 110592 * y) (hS : 0 ≤ S) :
    10 ^ 9 * a ^ 3 * (C * x) * S ≤ 10 ^ 15 * C * b ^ 3 * y * S := by
  have aux_sym_989 : 0 ≤ b := ha0.trans hab
  have hP : 0 ≤ C * b ^ 3 * y * S := by positivity
  calc 10 ^ 9 * a ^ 3 * (C * x) * S ≤ 10 ^ 9 * b ^ 3 * (C * (110592 * y)) * S := by gcongr
    _ = 110592 / 10 ^ 6 * (10 ^ 15 * C * b ^ 3 * y * S) := by ring
    _ ≤ 10 ^ 15 * C * b ^ 3 * y * S := by nlinarith

private theorem aux_le_lem_8481 {ε K : ℝ} (hK : 1 ≤ K) (N : ℕ) : 0 ≤ aux_sym_7981 ε K N := by
  unfold aux_sym_7981
  have : 0 ≤ K * (36 * (N : ℝ)) ^ (1 + ε) := mul_nonneg (by linarith) (by positivity)
  positivity

private theorem complex_log_iff_of_weierstrass_lem (h_step_46287 : weierstrassComplexLogDef_8) (h_step_34781 : auxDef_12913) (aux_sym_4697 : weierstrassDef_57)
    (h_step_33546 : complexDef_469) (h_step_26054 : AuxNs1978) {ε K : ℝ} (hε : 0 < ε) (h_step_55810 : ε < 1 / 5)
    (hK : 1 ≤ K) (h_step_10543 : aux_sym_4157.NaturalInequalityAtInternal ε K) (W : WeierstrassCurve ℤ) (Λ : PeriodPair) (M : ℕ)
    (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2) (w : ℤ) (σ : ℝ) (L : ℂ → ℂ) (hΔ : W.Δ ≠ 0)
    (aux_sym_2099 : ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
      W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|)
    (hg₂ : Λ.g₂ = (W.c₄ : ℂ) / 12) (hg₃ : Λ.g₃ = (W.c₆ : ℂ) / 216) (hM : 1 ≤ M)
    (hq : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
      (((W.baseChange ℚ).LFunction n : ℤ) : ℂ))
    (hw : w = 1 ∨ w = -1) (hf : ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
      f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ)
    (hσ : σ < 1) (h_step_30822 : DifferentiableOn ℂ L {s : ℂ | σ < s.re})
    (h_step_3799 : ∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) (aux_sym_9303 : L 1 ≠ 0) :
    ∃ G : ℂ → ℂ, (∀ s : ℂ, σ < s.re → L s = G s) ∧ complexDef_604 f ∧
      (M : ℝ) ≤ 110592 * aux_sym_5228 W ∧ ∀ B : ℝ, complexLogDef_5 f G 0 B →
        ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ Λ.lattice ↔ ∃ n : ℤ, x = n * Ω) ∧ ∀ r : ℚ, L 1 = r * Ω →
          |(r.num : ℝ)| ≤ 10 ^ 9 * (1 + Real.log M) ^ 3 * B * aux_sym_7981 ε K (aux_sym_5228 W) := by
  have hper : weierstrassComplexDef_10 (W.map (Int.castRingHom ℂ)) Λ :=
    ⟨by rw [hg₂, WeierstrassCurve.map_c₄]; simp, by rw [hg₃, WeierstrassCurve.map_c₆]; simp⟩
  have h_step_6957 : weierstrassComplexDef_33 W Λ f := ⟨hΔ, aux_sym_2099, hper, hM, hq⟩
  have hfr : complexDef_604 f := by
    rcases hw with rfl | rfl
    · exact ⟨1, by simpa using hf⟩
    · exact ⟨-1, by simpa using hf⟩
  have h_step_9816 := h_step_26054 W hΔ aux_sym_2099
  have h_step_26215 := h_step_34781 M f _ hM hq (by rw [h_step_9816.2.1]; norm_num) hfr
  have hdvd := aux_sym_4697 W _ M hΔ h_step_9816 h_step_26215
  have hN1 := le_of_weierstrass_lem_7 W
  have hMN : M ≤ 110592 * aux_sym_5228 W :=
    Nat.le_of_dvd (by positivity) (by simpa using hdvd)
  obtain ⟨G, hG⟩ := (h_step_33546 M f _ hM hq).1
  have h_step_22934 : ∀ s : ℂ, σ < s.re → L s = G s := by
    refine complex_lt_of_deriv_lem_2 (by linarith) h_step_30822 hG.1 fun s hs => ?_
    rw [h_step_3799 s (by linarith), hG.2 s hs]
    rfl
  refine ⟨G, h_step_22934, hfr, by exact_mod_cast hMN, fun B hB => ?_⟩
  obtain ⟨Ω, h_step_54887⟩ := complex_iff_lem_64 Λ
  refine ⟨Ω, h_step_54887, fun r hr => ?_⟩
  have h1 : L 1 = G 1 := h_step_22934 1 (by simpa using hσ)
  rw [h1] at hr aux_sym_9303
  exact h_step_46287 ε K hε h_step_55810 hK h_step_10543 W Λ M f G B h_step_6957 hG hB Ω h_step_54887 r hr aux_sym_9303

theorem aux_lem_4420 : auxDef_13806 := by
  intro h_step_46287 h_step_34781 aux_sym_4697 h_step_33546 h_step_26054 ε K hε h_step_55810 hK h_step_10543
  refine ⟨?_, fun n => ?_⟩
  · intro W Λ M f w σ L hΔ aux_sym_2099 hg₂ hg₃ hM hq hw hf hσ h_step_30822 h_step_3799 _ aux_sym_9303
    obtain ⟨G, -, hfr, hMN, h_step_7688⟩ := complex_log_iff_of_weierstrass_lem h_step_46287 h_step_34781 aux_sym_4697 h_step_33546 h_step_26054 hε h_step_55810 hK h_step_10543
      W Λ M f w σ L hΔ aux_sym_2099 hg₂ hg₃ hM hq hw hf hσ h_step_30822 h_step_3799 aux_sym_9303
    obtain ⟨Ω, h_step_54887, aux_sym_7917⟩ := h_step_7688 _ (Or.inl ⟨hfr, rfl⟩)
    refine ⟨Ω, h_step_54887, fun r hr => (aux_sym_7917 r hr).trans ?_⟩
    rw [← prod_eq_of_weierstrass_lem_3]
    obtain ⟨ha0, hab⟩ := log_le_lem_793 hM (le_of_weierstrass_lem_7 W) hMN
    have hx := aux_le_lem_9342 hMN
    have hS := aux_le_lem_8481 (ε := ε) hK (aux_sym_5228 W)
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, zero_add, pow_one]
    exact aux_le_lem_7137 ha0 hab (by positivity) (by positivity) hx hS
  · intro W Λ M f w σ L hΔ aux_sym_2099 hg₂ hg₃ hM hq hw hf hσ h_step_30822 h_step_3799 aux_sym_5944 aux_sym_9303
    obtain ⟨G, h_step_22934, -, hMN, h_step_7688⟩ := complex_log_iff_of_weierstrass_lem h_step_46287 h_step_34781 aux_sym_4697 h_step_33546 h_step_26054 hε h_step_55810 hK h_step_10543
      W Λ M f w σ L hΔ aux_sym_2099 hg₂ hg₃ hM hq hw hf hσ h_step_30822 h_step_3799 aux_sym_9303
    have h_step_7652 : ∀ s : ℂ, 1 < s.re → G s ≠ 0 := fun s hs => by
      rw [← h_step_22934 s (by linarith)]
      exact aux_sym_5944 s hs
    obtain ⟨Ω, h_step_54887, aux_sym_7917⟩ := h_step_7688 _ (Or.inr ⟨h_step_7652, n, rfl⟩)
    refine ⟨Ω, h_step_54887, fun r hr => (aux_sym_7917 r hr).trans ?_⟩
    rw [← prod_eq_of_weierstrass_lem_3]
    obtain ⟨ha0, hab⟩ := log_le_lem_793 hM (le_of_weierstrass_lem_7 W) hMN
    have hx := aux_le_lem_2973 n hMN
    have hS := aux_le_lem_8481 (ε := ε) hK (aux_sym_5228 W)
    exact aux_le_lem_10355 (Nat.cast_nonneg _) ha0 hab (by positivity) (by positivity) hx hS

end AuxNs3019
