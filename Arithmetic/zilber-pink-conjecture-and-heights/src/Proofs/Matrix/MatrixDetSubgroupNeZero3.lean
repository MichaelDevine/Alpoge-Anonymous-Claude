import Proofs.MvPolynomial.MvpolyMatrixDet216

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxStruct23.aux_sym_6412
open Matrix Complex Set Filter Topology aux_sym_2281.B aux_sym_2281.AuxNs2912
open aux_sym_6671.aux_sym_10665 (aux_sym_364 aux_sym_5701 aux_decl_156)
variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)}

theorem aux_sym_7086 (lv : F.aux_sym_3085) (fr : auxDef_9268) (ho : complexContinuousNormDef_2) (le : Γ ≤ D.aux_sym_5807 1) : ∃ d : aux_sym_2504 D.L D.y₀ → ℂ,
    (∀ y F, AuxNs564 D.L D.y₀ y F → d F ≠ 0) ∧ (∀ y ∈ D.X, ∃ F, AuxNs564 D.L D.y₀ y F) ∧
    (∀ f k, AuxNs2025 D.L D.y₀ Γ k f → ∃ φ, (D.aux_sym_8435 φ ∧ aux_sym_4778 D Γ k φ ∧ aux_sym_5701 D k φ) ∧ ∀ y F, AuxNs564 D.L D.y₀ y F → f F * d F ^ k = φ y) ∧
    ∀ φ k, D.aux_sym_8435 φ → aux_sym_4778 D Γ k φ → aux_sym_5701 D k φ → ∃ f, AuxNs2025 D.L D.y₀ Γ k f ∧ ∀ y F, AuxNs564 D.L D.y₀ y F → f F = φ y / d F ^ k := by
  obtain ⟨B, T, d, c, c0, aux_sym_5420, ⟨E, e⟩, h⟩ := fr D
  have aux_sym_3558 : ∀ (F : Matrix (Fin D.n) (Fin (aux_sym_6671.aux_sym_3558 D.L D.y₀)) ℂ) (u : aux_sym_5046 (aux_sym_6671.aux_sym_3558 D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  refine ⟨d, fun y F b => ((h y b.1).2.2.2.2.2 F b).2.elim fun _ w => w.2.2.trans_ne w.1, fun y u => ⟨_, (h y u).1⟩,
    fun f k a => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := a.bdd
    refine ⟨fun y => f (aux_sym_304 D B y), ⟨⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((of_complex_lem_518 ξ).mul (aux_sym_2281.AuxNs3645.aux_sym_10665.const _)).aux_decl_151.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩,
      fun y F b => ?_⟩
    · have u' := aux_sym_9938 lv (le v) u
      obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := ((h _ u').2.2.2.2.2 _ (complex_lem_254 (aux_decl_416 lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w aux_sym_6643).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (aux_sym_2416.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f aux_sym_3055.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
    · obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := ((h y b.1).2.2.2.2.2 F b).2
      exact (congrArg₂ (· * · ^ k) (congrArg f aux_sym_3055) aux_sym_2416).trans (a.wt _ _ (h y b.1).1 w aux_sym_6643)
  rintro f k a l ⟨C, hC⟩
  obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
  have v : ∀ y F, AuxNs564 D.L D.y₀ y F → φ (T F) = f y ∧ d F ≠ 0 := fun y F b =>
    have := (h y b.1).2.2.2.2.2 F b
    ⟨(congrArg φ this.1).trans (p2 y b.1).symm, this.2.elim fun _ w => w.2.2.trans_ne w.1⟩
  refine ⟨fun F => φ (T F) / d F ^ k, ⟨fun F ⟨y, b⟩ => (((p1 _ ⟨y, b.1, ((h y b.1).2.2.2.2.2 F b).1.symm⟩).comp
    ((aux_sym_5420 F).2 (v y F b).2)).div ((aux_sym_5420 F).1.pow k) (pow_ne_zero _ (v y F b).2)).analyticWithinAt, fun y F b u u0 => ?_,
    fun γ t y F b => ?_, C * c ^ k, fun y F b => ?_⟩, fun y F b => congrArg (· / _) (v y F b).1⟩
  · rw [(v y _ (of_matrix_det_lem_8 b u0)).1, (v y F b).1, aux_sym_3558, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ u0)]
    rfl
  · obtain ⟨w, -, aux_sym_3055, aux_sym_2416⟩ := ((h y b.1).2.2.2.2.2 F b).2
    obtain ⟨a1, a2⟩ := v _ _ (complex_lem_254 (aux_decl_416 lv (le t)) b)
    have a3 : d (aux_sym_7426 ℂ γ * of F :) = D.aux_sym_9256 (aux_sym_364 D γ) y * d F :=
      (congrArg d ((congrArg (aux_sym_7426 ℂ γ * ·) aux_sym_3055).trans (Matrix.mul_assoc _ _ w).symm)).trans
        ((aux_sym_3558 _ w).trans (congrArg₂ (· * ·) ((h y b.1).2.2.2.2.1 _) aux_sym_2416.symm))
    rw [a3] at a2
    rw [a1, a3, (v y F b).1, l γ t y b.1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (left_ne_zero_of_mul a2))]
  · obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := ((h y b.1).2.2.2.2.2 F b).2
    have := norm_pos_iff.2 aux_sym_6643
    have g : ‖((of F)ᴴ * aux_sym_9261 D.L ℂ * of F).det‖ = ‖w.det‖ ^ 2 * (c * aux_sym_10665.aux_decl_156 D y) :=
      (congrArg (fun G : Matrix (Fin D.n) (Fin (aux_sym_6671.aux_sym_3558 D.L D.y₀)) ℂ => ‖(Gᴴ * aux_sym_9261 D.L ℂ * G).det‖) aux_sym_3055).trans
        ((aux_sym_2281.AuxNs2912.aux_decl_156 (aux_sym_304 D B y) w).trans (congrArg (‖w.det‖ ^ 2 * ·) (h y b.1).2.2.2.1))
    have e2 : (‖w.det‖ ^ 2) ^ k = (‖w.det‖ ^ k) ^ 2 := pow_right_comm _ _ _
    show ‖φ (T F) / d F ^ k‖ ^ 2 * ‖((of F)ᴴ * aux_sym_9261 D.L ℂ * of F).det‖ ^ k ≤ _
    rw [(v y F b).1, g, aux_sym_2416, norm_div, norm_pow]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hC y b.1) (by positivity))
    rw [mul_pow, mul_pow, div_pow, e2, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    ring

theorem aux_lem_379 {a : ℝ} (a0 : 0 < a) (e : ℕ) : ∃ C, ∀ τ : ℝ, 0 ≤ τ → (1 + τ) ^ e * Real.exp (-(a * τ)) ≤ C :=
  ⟨e.factorial * Real.exp a / a ^ e, fun τ h => by
    have := Real.pow_div_factorial_le_exp (a * (1 + τ)) (by positivity) e
    rw [div_le_iff₀ (by positivity), mul_pow, mul_add a, mul_one, Real.exp_add] at this
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith⟩
variable {M : ℕ} {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
theorem norm_prod_le_of_complex_lem (ch : auxDef_11976) (M0 : 0 < M) (b : D.Base M θ 𝒯) {T} (v : T ∈ 𝒯) {h : aux_sym_3583 D.n ℝ → ℂ} (hh : h ∈ aux_sym_6909 D.X ℂ) {c : D.AuxNs3719} {Θ}
    (a : c.Ext M θ 𝒯 Θ) (aux_sym_6438 : ∀ p ∈ Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K), Θ p ≠ 0) :
    ∃ C, ∀ y ∈ c.set, ‖(∏ i ∈ T, θ y i) * h y‖ ≤ C := by
  obtain ⟨a1, a2, η, aux_sym_5940, a3⟩ := a
  obtain ⟨B, hB⟩ := c.aux_sym_2926
  have p := (isCompact_closedBall (0 : Fin c.m → ℂ) 1).prod (c.aux_sym_1588.1.image_of_continuousOn ((ch D).1.mono c.aux_sym_1588.2))
  obtain ⟨δ, δ0, hδ⟩ := p.exists_forall_le' (f := fun q => ‖Θ q‖) (a := 0) a1.continuousOn.norm fun q w => norm_pos_iff.2 (aux_sym_6438 q w)
  have aux_sym_5420 : AnalyticOnNhd ℂ (fun q => ∏ i ∈ T, Θ q i) _ := fun q w =>
    Finset.analyticAt_fun_prod T fun i _ => analyticAt_pi_iff.1 (a1 q w) i
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := fun q => ∏ i ∈ T, Θ q i) p fun q w =>
    ((aux_sym_5420 q w).contDiffAt (n := 1)).exists_lipschitzOnWith.imp fun _ ⟨t, u, z⟩ => ⟨t, mem_nhdsWithin_of_mem_nhds u, z⟩
  obtain ⟨S, hS⟩ := p.exists_bound_of_continuousOn aux_sym_5420.continuousOn
  have nm : ∀ f ∈ aux_sym_6909 D.X ℂ, (fun y => ‖f y‖) ∈ aux_sym_6909 D.X ℝ := fun f ⟨C, k, u⟩ => ⟨C, k, fun y w => (norm_norm _).trans_le (u y w)⟩
  obtain ⟨C, e, hC⟩ := mul_mem (pow_mem (aux_sym_5526 (s := .univ) fun i _ => nm _ (b.aux_sym_5811 i).2) T.card) (nm h hh)
  obtain ⟨Z, aux_sym_5944⟩ := aux_lem_379 (div_pos Real.pi_pos (Nat.cast_pos.2 M0)) e
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ j, ‖fun i => (c.N j i : ℝ)‖ := ⟨_, rfl⟩
  have aux_sym_2105 : 0 ≤ A := hA ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(L + |S|) * |C| * (1 + |B| + A) ^ e / δ ^ T.card * Z, ?_⟩
  rintro y ⟨t, t0, x, hx, tr⟩
  obtain ⟨s, s0, aux_sym_4847⟩ := (a3 x hx).self_of_nhdsWithin (c.aux_sym_1588.2 hx) _ y (fun j => by simpa using by linarith [t0 j]) tr
  have n : ∀ j, ‖aux_sym_9078.ex (I * t j / (2 * M))‖ = Real.exp (-(Real.pi / M * t j)) := fun j => by
    rw [aux_sym_9078.ex, show 2 * Real.pi * I * (I * t j / (2 * M)) = (-(Real.pi / M * t j) : ℝ) by
      push_cast; linear_combination (Real.pi * (t j / M) : ℂ) * I_mul_I, norm_exp_ofReal]
  obtain ⟨q, aux_sym_4847, n⟩ : ∃ q : Fin c.m → ℂ, θ y = s • Θ (q, D.co D.y₀ x) ∧ ∀ j, ‖q j‖ = Real.exp (-(Real.pi / M * t j)) := ⟨_, aux_sym_4847, n⟩
  have aux_sym_1323 : ∀ j, ‖q j‖ ≤ 1 := fun j => (n j).trans_le (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) (t0 j))))
  have mem : ∀ q : Fin c.m → ℂ, (∀ j, ‖q j‖ ≤ 1) → (q, D.co D.y₀ x) ∈ Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K) := fun q h =>
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 h), x, hx, rfl⟩
  obtain ⟨τ, h_step_23458, h_step_31902, h_step_21510⟩ : ∃ τ, 0 ≤ τ ∧ (∀ j, t j ≤ τ) ∧
      ‖∏ i ∈ T, Θ (q, D.co D.y₀ x) i‖ ≤ (L + |S|) * Real.exp (-(Real.pi / M * τ)) := by
    rcases isEmpty_or_nonempty (Fin c.m) with z | z
    · exact ⟨0, le_rfl, z.elim, (hS _ (mem q aux_sym_1323)).trans (by
        rw [mul_zero, neg_zero, Real.exp_zero, mul_one]; linarith [le_abs_self S, L.coe_nonneg])⟩
    obtain ⟨j, hj⟩ := Finite.exists_max t
    have m' := mem (Function.update q j 0) fun i => by by_cases k : i = j <;> simp [k, aux_sym_1323]
    have := hL.dist_le_mul _ (mem q aux_sym_1323) _ m'
    simp only [a2 _ m' T v ⟨j, Function.update_self _ _ _⟩, dist_zero_right] at this
    refine ⟨t j, t0 j, hj, this.trans (mul_le_mul (le_add_of_nonneg_right (abs_nonneg S)) ?_ dist_nonneg (by positivity))⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, ← n j]
    exact (dist_pi_le_iff (norm_nonneg _)).2 fun i => by by_cases k : i = j <;> simp [k]
  have r : 1 + ‖y‖ ≤ (1 + |B| + A) * (1 + τ) := by
    have : ‖y‖ ≤ B + τ * A := (norm_le_add_norm_add y _).trans (add_le_add (hB t t0 x hx y tr) ((norm_sum_le _ _).trans (by
      rw [hA, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right (by
        rw [Real.norm_of_nonneg (by linarith [t0 j])]; linarith [t0 j, h_step_31902 j]) (norm_nonneg _)))))
    nlinarith [le_abs_self B, mul_nonneg (abs_nonneg B) h_step_23458]
  have s1 : ‖s‖ * δ ≤ ∑ i, ‖θ y i‖ := (mul_le_mul_of_nonneg_left (hδ _ (mem q aux_sym_1323)) (norm_nonneg s)).trans (by
    rw [← norm_smul, ← aux_sym_4847]
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun i =>
      Finset.single_le_sum (f := fun i => ‖θ y i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have s2 : (‖s‖ * δ) ^ T.card * ‖h y‖ ≤ |C| * ((1 + |B| + A) * (1 + τ)) ^ e :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) s1 _) (norm_nonneg _)).trans ((le_abs_self _).trans
      ((hC y tr.1).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) r e) (by positivity) (abs_nonneg C))))
  have e1 : ∏ i ∈ T, θ y i = s ^ T.card * ∏ i ∈ T, Θ (q, D.co D.y₀ x) i := by
    simp only [aux_sym_4847, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]
  rw [e1, norm_mul, norm_mul, norm_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos δ0 _)]
  refine le_of_eq_of_le ?_ ((mul_le_mul s2 h_step_21510 (norm_nonneg _) (by positivity)).trans
    (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (aux_sym_5944 τ h_step_23458) (by positivity)))) <;> rw [mul_pow] <;> ring
theorem aux_sym_554 (lv : F.aux_sym_3085) (ch : auxDef_11976) (nu : AuxNs1720) (M0 : 0 < M) (b : D.Base M θ 𝒯) {T} (v : T ∈ 𝒯) {f h : aux_sym_3583 D.n ℝ → ℂ}
    (hh : h ∈ aux_sym_6909 D.X ℂ) {w : ℕ} (l : aux_sym_4778 D (D.aux_sym_5807 M) w f) (e : ∀ y, f y = (∏ i ∈ T, θ y i) * h y) : aux_sym_5701 D w f := by
  obtain ⟨𝒞, aux_sym_4494, aux_sym_5928, H⟩ := b.low
  obtain ⟨C, hC⟩ := ((eventually_all_finite (l := atTop) (p := fun (c : D.AuxNs3719) (C : ℝ) => ∀ y ∈ c.set, ‖f y‖ ≤ C) aux_sym_4494).2 fun c u => by
    obtain ⟨Θ, a, aux_sym_6438⟩ := H c u
    obtain ⟨C, hC⟩ := norm_prod_le_of_complex_lem ch M0 b v hh a aux_sym_6438
    exact (eventually_ge_atTop C).mono fun _ k y z => e y ▸ (hC y z).trans k).exists
  have K := (nu D).2 (D.aux_sym_5807 M) fun _ u => aux_mem_lem_1826 lv (aux_decl_416 lv u)
  obtain ⟨G, n, n0, hG⟩ := K.dec
  refine ⟨(C * max 1 G ^ w) ^ 2, fun y u => ?_⟩
  obtain ⟨γ, g, c, hc, m⟩ := aux_sym_5928 y u
  have u' := aux_sym_9938 lv g u
  have k : √(aux_decl_156 D (aux_sym_47 γ y)) ≤ max 1 G := (le_total _ 1).elim le_max_of_le_left fun z => le_max_of_le_right
    (((le_self_pow₀ z n0.ne').trans (le_mul_of_one_le_right (by positivity) (K.pos _ u').2)).trans (hG _ u'))
  have j : ‖D.aux_sym_9256 (aux_sym_364 D γ) y‖ * √(aux_decl_156 D (aux_sym_47 γ y)) = √(aux_decl_156 D y) := K.aux_sym_3790 ⟨γ, g⟩ y u
  have aux_sym_6713 : 0 ≤ aux_decl_156 D y := norm_nonneg _
  rw [← Real.sq_sqrt aux_sym_6713, pow_right_comm, ← mul_pow, ← j, mul_pow ‖D.aux_sym_9256 _ _‖, ← mul_assoc,
    mul_comm ‖f y‖, ← norm_pow, ← norm_mul, ← l γ g y u]
  have p := pow_nonneg (Real.sqrt_nonneg (aux_decl_156 D (aux_sym_47 γ y))) w
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) p) (mul_le_mul (hC c hc _ m) (pow_le_pow_left₀ (Real.sqrt_nonneg _) k w) p
    ((norm_nonneg _).trans (hC c hc _ m))) 2
end aux_sym_6671.AuxStruct23.aux_sym_6412
