import Proofs.Matrix.MatrixDetFinrankEq28
import Proofs.MvPolynomial.MvpolyMatrixSubgroupDefs
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEqZero
import Proofs.Scheme.SchemeMvpolyPoly

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxNs2056
open Matrix Complex aux_sym_2281.B aux_sym_6671.AuxStruct23 Filter Topology Metric
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_6119 aux_sym_5458 aux_sym_2941 aux_sym_5808 aux_sym_822 den aux_sym_9136 aux_sym_5344 aux_sym_472 aux_sym_5591)
open aux_sym_9078.aux_sym_918 (aux_sym_3555 aux_sym_4059 aux_sym_7137 aux_eq_lem_14113)
variable {g : ℕ} {κ : Type}

theorem aux_sym_4537 [Fintype κ] {x : κ → ℂ} (h : x ≠ 0) : ∃ c, x c ≠ 0 ∧ ‖x‖ ≤ ‖x c‖ := by
  have : Nonempty κ := (Function.ne_iff.1 h).nonempty
  obtain ⟨c, a⟩ := Finite.exists_max fun i => ‖x i‖
  have b := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 a
  exact ⟨c, norm_pos_iff.1 ((norm_pos_iff.2 h).trans_le b), b⟩
theorem aux_sym_638 {ε a b : ℝ} {e : ℕ} (e0 : e ≠ 0) (ε0 : 0 < ε) (a0 : 0 ≤ a) (aux_sym_3389 : 0 ≤ b) (h : ε * a ^ e ≤ b ^ e) :
    min ε 1 * a ≤ b := le_of_pow_le_pow_left₀ e0 aux_sym_3389 (by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right ((pow_le_of_le_one (lt_min ε0 one_pos).le (min_le_right _ _) e0).trans
    (min_le_left _ _)) (by positivity)).trans h)
theorem aux_sym_187 {x y : κ → ℂ} {a a' : ℂ} (a0 : a ≠ 0) (a1 : a' ≠ 0) (h : ∀ i, y i * a' = x i * a) : aux_sym_5591 x y :=
  ⟨a / a', div_ne_zero a0 a1, funext fun i => show y i = a / a' * x i by rw [div_mul_eq_mul_div, eq_div_iff a1, h, mul_comm]⟩
theorem aux_sym_10745 {f : ℂ → κ → ℂ} (G : ℂ → ℂ) (hf : ∀ i, DifferentiableAt ℂ (fun t => f t i) 0) (hg : DifferentiableAt ℂ G 0)
    (aux_sym_6713 : G 0 ≠ 0) {s : ℂ} (h : ∀ i, deriv (fun t => f t i * G t) 0 = s * (f 0 i * G 0)) (i : κ) :
    deriv (fun t => f t i) 0 = (s - deriv G 0 / G 0) * f 0 i := by
  have : deriv (fun t => f t i) 0 * G 0 + f 0 i * deriv G 0 = s * (f 0 i * G 0) :=
    ((hf i).hasDerivAt.mul hg.hasDerivAt).deriv.symm.trans (h i)
  refine mul_right_cancel₀ aux_sym_6713 ?_
  linear_combination this + f 0 i * div_mul_cancel₀ (deriv G 0) aux_sym_6713
theorem complex_deriv_lem_22 {D : AuxStruct54} {y f} (a : D.AuxNs4853 y) (h : D.aux_sym_8435 f) : DifferentiableAt ℂ (fun t => f (y t)) 0 :=
  let ⟨_, p, q⟩ := h
  ((p.comp (differentiableOn_pi.2 a.1) fun t u => ⟨_, a.2.1 t u, rfl⟩).congr fun t u =>
    q _ (a.2.1 t u)).differentiableAt (ball_mem_nhds 0 one_pos)
theorem aux_sym_3836 {e : ℕ} (a : ℂ) (x : κ → ℂ) (i c : κ) :
    a * ∏ l, x ((Fin.cons i fun _ => c : Fin (e + 1) → κ) l) = x i * (a * x c ^ e) := by
  simp [Fin.prod_univ_succ, mul_left_comm]

theorem aux_sym_176 (t0 : aux_sym_9078.complexSumDef_75) (u : ℕ → AuxNs196 g ℤ) {M : ℕ} (hM : 0 < M) : ∃ (ρ : aux_sym_6119 g M → aux_sym_6119 g M) (ζ : aux_sym_6119 g M → ℂ), ∀ σ x x',
    aux_sym_9078.aux_sym_2561 σ u (2 * M ^ 2) x x' → ∃ k : ℂ, k ≠ 0 ∧ ∀ c, σ (aux_sym_9136 M x c) = k * (ζ c * aux_sym_9136 M x' (ρ c)) := by
  have red : ∀ w : aux_sym_6975 g → ℤ, ∃ (c : aux_sym_6119 g M) (ζ : ℂ), ∀ τ : aux_sym_3628 g, (aux_sym_5344 τ fun i => (w i : ℚ) / M) = ζ * aux_sym_9136 M τ c := by
    intro w
    have a : ∀ i, 0 ≤ w i % M := fun i => Int.emod_nonneg _ (by omega)
    have b : ∀ i, w i % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
    refine ⟨fun i => ⟨(w i % M).toNat, by have := a i; have := b i; omega⟩, _, fun τ =>
      Eq.trans ?_ ((t0 g).1 τ _ fun i => w i / M)⟩
    congr 1; funext i
    have m0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have e := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv (w i) M)
    rw [← Int.cast_natCast (w i % M).toNat, Int.toNat_of_nonneg (a i), ← e]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
  choose ρ ζ hρ using fun c : aux_sym_6119 g M => red (u (2 * M ^ 2) *ᵥ fun i => ((c i : ℕ) : ℤ))
  refine ⟨ρ, ζ, fun σ x x' ⟨v, mv, aux_sym_3836⟩ => mv.val.imp fun k a => ⟨a.1, fun c => ?_⟩⟩
  have := a.2 M _ (by positivity) dvd_rfl fun i => ((c i : ℕ) : ℤ)
  simp only [Int.cast_natCast] at this
  rw [← hρ, ← aux_sym_9078.aux_sym_918.aux_lem_17960 t0 x' hM (w' := v (2 * M ^ 2) *ᵥ fun i => ((c i : ℕ) : ℤ)) fun i => ?_]
  · exact this
  · rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (aux_sym_3836 i j).mul_right _
theorem deriv_of_complex_eventually_lem_4 {M c 𝒯} (B : aux_sym_9078.Base g M c 𝒯) {x : ℂ → Fin g → Fin g → ℂ} (d : DifferentiableAt ℂ x 0)
    (m : ∀ᶠ r in 𝓝 (0 : ℂ), of (x r) ∈ aux_sym_5808 g) {s : ℂ}
    (h : ∀ i, deriv (fun r => aux_sym_9136 M (of (x r)) i) 0 = s * aux_sym_9136 M (of (x 0)) i) : HasDerivAt x 0 0 := by
  have d1 := d.hasDerivAt
  generalize deriv x 0 = Δ at d1
  have m0 := m.self_of_nhds
  have en := fun i j => hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j
  have aux_sym_4960 : ∀ i j, Δ j i = Δ i j := fun i j =>
    ((en j i).congr_of_eventuallyEq (m.mono fun r u => u.1.apply j i)).unique (en i j)
  have l : HasDerivAt (fun r : ℂ => x 0 + r • Δ) Δ 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (x 0)
  have aux_sym_7933 : x 0 = x 0 + (0 : ℂ) • Δ := by rw [zero_smul, add_zero]
  have e : ∀ r : ℂ, AuxNs383.aux_sym_4958.aux_sym_4960 (x 0 + r • Δ) = of (x 0 + r • Δ) := fun r => Matrix.ext fun i j => by
    have : x 0 j i = x 0 i j := m0.1.apply i j
    simp only [AuxNs383.aux_sym_4958.aux_sym_4960, of_apply, Pi.add_apply, Pi.smul_apply, this, aux_sym_4960 i j]
    ring
  have ev : ∀ᶠ r : ℂ in 𝓝 0, of (x 0 + r • Δ) ∈ aux_sym_5808 g :=
    (l.continuousAt.eventually (AuxNs383.aux_sym_4958.aux_lem_1473 (by rw [e, ← aux_sym_7933]; exact m0))).mono fun r u => e r ▸ u
  obtain rfl : Δ = 0 := B.aux_sym_8220 _ m0 (of Δ) s (Matrix.ext aux_sym_4960) fun i =>
    have f := (B.aux_sym_5811 i _ m0).hasFDerivWithinAt
    (f.comp_hasDerivAt_of_eq 0 l ev aux_sym_7933).deriv.trans ((f.comp_hasDerivAt 0 d1 m).deriv.symm.trans (h i))
  exact d1

theorem aux_sym_6059 (aux_sym_5190 : aux_sym_9078.auxDef_1590) (a2 : aux_sym_9078.aux_sym_10) (st : aux_sym_9078.mvpolySubgroupComplexDef_13) (lc : aux_sym_9078.aux_sym_672) (t0 : aux_sym_9078.complexSumDef_75) (c0 : aux_sym_9078.AuxNs195) (aux_sym_1654 : aux_sym_9078.auxDef_2370) (aux_sym_4350 : aux_sym_9078.aux_sym_5475.aux_sym_2033)
    (aux_sym_9701 : aux_sym_9078.aux_sym_5475.complexDef_634) (aux_sym_4243 : aux_sym_2281.auxDef_12162) (fr : auxDef_9268) (lv : F.aux_sym_3085) : matrixSubgroupComplexDef_2 := fun g D _ π s T is M m0 aux_sym_9946 => by
  classical
  obtain ⟨b, rfl, h⟩ := eq_of_linear_map_lem_29 s
  have l1 := aux_sym_9078.aux_lem_18853
  have aux_sym_1247 := aux_sym_9078.aux_lem_15994
  replace is := aux_iff_lem_1650.1 is
  obtain ⟨N, 𝒯, aux_sym_1412, aux_sym_9989⟩ : ∃ N 𝒯, M ∣ N ∧ aux_sym_9078.AuxNs5727 g N 𝒯 :=
    let ⟨M₀, a, q⟩ := aux_sym_5190 g; let ⟨𝒯, r⟩ := q (M₀ * M) (mul_pos a m0) (Dvd.intro _ rfl); ⟨_, 𝒯, Dvd.intro_left _ rfl, r⟩
  obtain ⟨s1, -, s2, n0, -⟩ := a2 g N 𝒯 aux_sym_9989
  obtain ⟨e, e0, -, aux_sym_7098⟩ := st g N 𝒯 aux_sym_9989
  replace lc := lc g N 𝒯 aux_sym_9989
  obtain ⟨aux_sym_3759, -, _, c', _, -, -, -, -, -, B⟩ := aux_sym_9989
  obtain ⟨t, ht⟩ : ∃ t : aux_sym_3583 D.n ℝ → aux_sym_3628 g, ∀ τ ∈ aux_sym_5808 g, t (π τ) = τ := ⟨_, h.bij.2.1.leftInvOn_invFunOn⟩
  have ind : ∀ {P : aux_sym_3583 D.n ℝ → Prop}, (∀ τ ∈ aux_sym_5808 g, P (π τ)) → ∀ y ∈ D.X, P y := fun a y m =>
    let ⟨τ, u, q⟩ := h.bij.2.2 m; q ▸ a τ u
  obtain ⟨im, H, h1, p, q, p0, q0, h2⟩ := h.wt ht fr aux_sym_4243
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * e * q := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨Φ, f1, f2⟩ : ∃ Φ : aux_sym_5458 g →* aux_sym_5527 D.n, (∀ β, auxDef_4889 D.L D.y₀ (Φ β)) ∧ ∀ β, aux_sym_6157 b β.1 (Φ β).1 := by
    choose Φ f1 f2 using h.aux_sym_5902 aux_sym_1247
    exact ⟨.mk' Φ fun β δ => Units.ext ((f2 _).aux_lem_361 h.inj (aux_eq_lem_14113 _) ((f2 β).mul (f2 δ))), f1, f2⟩
  have le : (aux_sym_472 g N).map Φ ≤ D.aux_sym_5807 M := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D M).1 _).2 ⟨f1 β, aux_iff_lem_342.2 (((f2 β).aux_sym_27 M).aux_lem_361 (w' := aux_sym_3555 M β⁻¹.1) (h.aux_sym_3339 m0)
      (by rw [← map_mul, aux_eq_lem_14113, map_one]) fun x => ?_)⟩
    rcases B.aux_sym_6874 β u with a | a <;> rw [aux_sym_4059.1 (aux_sym_7137 (aux_sym_1412.mul_left 2) a)] <;> simp
  have nm : ∀ i, (fun y => aux_sym_9136 N (t y) i) ∈ AuxStruct23.aux_sym_5355 D := fun i => h.aux_sym_5355 ht fr aux_sym_4243 (f := fun τ => aux_sym_9136 N τ i) (B.aux_sym_5811 i)
    (AuxNs383.AuxNs1725.norm_lem_25 aux_sym_4350 aux_sym_9701 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ aux_sym_5808 g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  refine ⟨(aux_sym_472 g N).map Φ, p * e, Fin (r + 1) → aux_sym_6119 g N, inferInstance, fun y I => H y ^ (p * e) * ∏ l, aux_sym_9136 N (t y) (I l),
    ⟨⟨mul_pos p0 e0, m0, aux_sym_9946, ⟨le, ⟨fun z => ?_⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (prod_lem_85 fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩, fun σ y y' u mk => ?_⟩
  · refine (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map Φ (aux_sym_472 g N))).index_ne_zero ?_
    rw [Subgroup.index_comap]
    refine Subgroup.relIndex_eq_zero_of_le_right (fun γ u => ?_) z
    obtain ⟨β, a⟩ := h.aux_sym_2719 aux_sym_1247 l1 (aux_decl_416 lv u)
    exact ⟨β, Units.ext ((f2 β).aux_lem_361 h.inj (aux_eq_lem_14113 _) a)⟩
  · rintro _ ⟨β, u, rfl⟩
    refine ind fun τ m => ?_
    obtain ⟨z, -, a⟩ := (s1 β).1 u τ m
    obtain ⟨c, c1, -⟩ := aux_sym_4537 (n0 τ m)
    have w := (aux_sym_7098 1 _ (MvPolynomial.isHomogeneous_X ℂ c)).inv β u τ m
    simp only [MvPolynomial.eval_X, a, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at w
    beta_reduce
    rw [← h.aux_sym_47 aux_sym_1247 (f2 β) m, ht τ m, ht _ (aux_sym_9078.aux_sym_918.aux_sym_9938 aux_sym_1247 β m), a]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
    rw [show z ^ (r + 1) = ((den β.1 τ).det ^ q) ^ e by
      rw [hr, pow_mul, mul_right_cancel₀ (pow_ne_zero _ c1) w, pow_right_comm], pow_mul, ← mul_assoc, ← mul_pow, (h2 τ m).2 β _ (f2 β)]
    ring
  · obtain ⟨c, c1, -⟩ := aux_sym_4537 (n0 τ m)
    have a' : ∀ i, aux_sym_9136 N τ' i * (H (π τ') ^ (p * e) * aux_sym_9136 N τ' c ^ r) = aux_sym_9136 N τ i * (z * (H (π τ) ^ (p * e) * aux_sym_9136 N τ c ^ r)) :=
      fun i => by
        have := congrFun a (Fin.cons i fun _ => c)
        simp only [Pi.smul_apply, smul_eq_mul, aux_sym_3836, ht τ m, ht τ' m'] at this
        rw [this, mul_left_comm]
    have aux_sym_6713 := mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (p * e) (h2 τ m).1) (pow_ne_zero r c1))
    obtain ⟨β, u, rfl⟩ := B.sep τ m τ' m' (aux_sym_187 aux_sym_6713 (right_ne_zero_of_mul ((a' c).trans_ne (mul_ne_zero c1 aux_sym_6713))) a')
    exact ⟨_, le ⟨β, u, rfl⟩, _, rfl, h.aux_sym_47 aux_sym_1247 (f2 β) m⟩
  · have o := H0 _ (a.2.1 0 (mem_ball_self one_pos))
    obtain ⟨c, c1, -⟩ := aux_sym_4537 (n0 _ o.2)
    exact im y a (deriv_of_complex_eventually_lem_4 B (x := fun r => t (y r)) (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      complex_deriv_lem_22 a (h.aux_sym_6188 ht fr aux_sym_4243 i j).1) (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (H0 _ (a.2.1 r u)).2)
      (aux_sym_10745 (f := fun r => aux_sym_9136 N (t (y r))) (fun x => H (y x) ^ (p * e) * aux_sym_9136 N (t (y x)) c ^ r) (fun i => complex_deriv_lem_22 a (nm i).1)
        (((complex_deriv_lem_22 a h1.1).pow _).mul ((complex_deriv_lem_22 a (nm c).1).pow r)) (mul_ne_zero o.1 (pow_ne_zero r c1))
        fun i => by simpa only [aux_sym_3836] using w (Fin.cons i fun _ => c)))
  · obtain ⟨S, u, a⟩ := B.aux_sym_4076 τ m
    have ev : ∀ y, MvPolynomial.eval (fun I : Fin (r + 1) → aux_sym_6119 g N => H y ^ (p * e) * ∏ l, aux_sym_9136 N (t y) (I l))
        (∏ i ∈ S, MvPolynomial.X fun _ => i) = (H y ^ (p * e)) ^ 4 ^ g * aux_sym_9078.aux_sym_4076 N S (t y) ^ (r + 1) := fun y => by
      simp only [map_prod, MvPolynomial.eval_X, Fin.prod_const]
      rw [Finset.prod_mul_distrib, Finset.prod_const, B.card S u, Finset.prod_pow, aux_sym_9078.aux_sym_4076]
    obtain ⟨l, hl⟩ := (aux_sym_74 ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.aux_sym_9417)
    have pc : ContinuousOn π (aux_sym_5808 g) := ((l.continuous_of_finiteDimensional.comp_continuousOn (l1 g).2.2.1).const_smul
      (2 : ℝ)⁻¹).congr fun x v => by
        change _ = (2 : ℝ)⁻¹ • l (aux_sym_822 x)
        rw [h.aux_sym_822 x v, map_smul, inv_smul_smul₀ two_ne_zero]
        exact (LinearMap.congr_fun hl _).symm
    refine ⟨4 ^ g, ∏ i ∈ S, MvPolynomial.X fun _ => i, by positivity, ?_, (ev _).trans_ne (mul_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (h2 τ m).1)) (pow_ne_zero _ (by rw [ht τ m]; exact a))), fun ε ε0 => ?_⟩
    · rw [← B.card S u, Finset.card_eq_sum_ones]
      exact .prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ _
    obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := lc _ (lt_min ε0 one_pos)
    refine ⟨π '' K, Set.forall_mem_image.2 fun x v => h.bij.1 (aux_sym_5336 v), aux_sym_5555.image_of_continuousOn (pc.mono aux_sym_5336), ind fun x v w _ => ?_⟩
    obtain ⟨β, o, x', v', rfl⟩ := aux_sym_3657 S u x v (aux_sym_638 r.succ_ne_zero ε0 (by positivity) (norm_nonneg _) (by
      obtain ⟨c, -, c1⟩ := aux_sym_4537 (n0 x v)
      have := norm_le_pi_norm (fun I : Fin (r + 1) → aux_sym_6119 g N => H (π x) ^ (p * e) * ∏ l, aux_sym_9136 N x (I l)) fun _ => c
      rw [Fin.prod_const, norm_mul, norm_pow (aux_sym_9136 N x c)] at this
      rw [ev, ht x v, norm_mul, norm_pow (_ ^ _), norm_pow (aux_sym_9078.aux_sym_4076 N S x)] at w
      refine le_of_mul_le_mul_left (le_trans ?_ w) (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (h2 x v).1)) _)
      rw [mul_left_comm, pow_right_comm ‖aux_sym_9136 N x‖, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) c1 _) (norm_nonneg _)).trans this) _) ε0.le))
    exact ⟨_, ⟨β, o, rfl⟩, _, ⟨x', v', rfl⟩, h.aux_sym_47 aux_sym_1247 (f2 β) (aux_sym_5336 v')⟩
  · obtain ⟨aux_sym_10146, τ, _, w, ⟨τ₁, v, β, m, -, aux_sym_8790⟩, -, -, a⟩ := (is σ y y' u).1 mk
    obtain ⟨ρ, ζ, a1⟩ := aux_sym_176 t0 v aux_sym_3759
    obtain ⟨ρ', ζ', -, -, a2⟩ := B.mono β⁻¹
    obtain ⟨v', m', aux_sym_1850⟩ := (c0 g _ _ _ _ m).1
    have o : 0 < 2 * N ^ 2 := by positivity
    refine ⟨of fun I I' => if (fun l => ρ'.symm (ρ (I l))) = I' then ∏ l, ζ (I l) * ζ' (ρ'.symm (ρ (I l))) else 0, ind fun x' z' => ?_⟩
    obtain ⟨x, aux_sym_1372⟩ := aux_sym_1654 g _ _ _ _ m' _ o _ (aux_sym_9078.aux_sym_918.aux_sym_9938 aux_sym_1247 β⁻¹ z')
    replace aux_sym_1372 := ((aux_sym_1850 _ o).2.2 _ _).2 aux_sym_1372
    obtain ⟨k, aux_sym_5270, a1⟩ := a1 σ _ _ aux_sym_1372
    obtain ⟨z, z0, a2⟩ := a2 x' z'
    replace z0 : z ≠ 0 := fun y => pow_ne_zero _ (((aux_sym_1247 g).2.1 β⁻¹).2 x' z').1 (by rw [← z0, y, zero_pow (by positivity)])
    obtain ⟨v₁, m₁, c₁⟩ := aux_sym_1372
    have e₁ : aux_sym_9407 σ x x' fun K => β.1 * v₁ K := ⟨_, v₁, β, m₁, (aux_sym_9078.aux_sym_918.aux_sym_3653 aux_sym_1247 β z').symm, fun _ _ => rfl⟩
    obtain ⟨u₁, a₁⟩ := e₁.aux_lem_19315 aux_sym_1247 c0 aux_sym_1654 h.toAuxStruct24
    have aux_sym_5336 : ∀ K, K ∣ M → aux_sym_3459 K (u₁ K) = aux_sym_3459 K (u K) := fun K d => by
      have K0 := Nat.pos_of_dvd_of_pos d m0
      have d' : K ∣ 2 * N ^ 2 := (((d.trans aux_sym_1412).trans (dvd_pow_self N two_ne_zero))).mul_left 2
      obtain ⟨_, i⟩ := e₁.aux_sym_303 aux_sym_1247 c0 aux_sym_1654 K0
      refine (a₁ K K0).aux_lem_361 (h.aux_sym_3339 K0) i ?_
      rw [map_mul, aux_sym_4059.1 (m₁.aux_sym_6375 K _ o d'), aux_sym_4059.1 (aux_sym_7137 d' c₁), ← aux_sym_4059.1 (m.aux_sym_6375 K _ o d'), ← map_mul, ← aux_sym_8790 K K0]
      exact a K K0
    refine ⟨π x, ⟨u₁, (is _ _ _ _).2 ⟨aux_iff_lem_342.2 ((aux_sym_5336 3 aux_sym_9946).trans (aux_iff_lem_342.1 aux_sym_10146)), _, _, _, e₁, rfl, rfl, a₁⟩, aux_iff_lem_342.2 (aux_sym_5336 M dvd_rfl)⟩,
      aux_sym_187 (pow_ne_zero (p * e) (h2 x' z').1) (mul_ne_zero ((map_ne_zero σ).2 (pow_ne_zero (p * e) (h2 x m₁.src).1))
        (pow_ne_zero (r + 1) (mul_ne_zero aux_sym_5270 z0))) fun I => ?_⟩
    have a3 : ∀ c, σ (aux_sym_9136 N x c) = k * z * (ζ c * ζ' (ρ'.symm (ρ c)) * aux_sym_9136 N x' (ρ'.symm (ρ c))) := fun c => by
      rw [a1, ← ρ'.apply_symm_apply (ρ c), a2, ρ'.apply_symm_apply]
      ring
    simp only [mulVec, dotProduct, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, map_mul, map_prod,
      ht x' z', ht x m₁.src, a3]
    simp only [Finset.prod_mul_distrib, Fin.prod_const]
    ring

end aux_sym_6671.aux_sym_2902.AuxNs2056
