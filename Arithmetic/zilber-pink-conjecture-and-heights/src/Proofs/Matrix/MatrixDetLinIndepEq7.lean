import Proofs.Convex.ConvexMvpolyMatrix10
import Proofs.Matrix.MatrixLinearMapComplexEq11
import Proofs.Matrix.MatrixSubmoduleLinearMap101
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.MatrixDetNs6
open Matrix Complex Filter Topology aux_sym_6671.L W aux_sym_10278.A
open aux_sym_298 (AuxStruct68 auxDef_11976)
open aux_sym_10665 (aux_sym_4497 aux_decl_156 aux_sym_6806 auxDef_10560)
open aux_sym_10665.P (aux_sym_4150 aux_sym_8271 aux_sym_10006 aux_sym_9876)
open aux_sym_10278 (aux_sym_10170)
open Z.aux_sym_4567 (aux_lem_27576)

section
variable {D : AuxStruct54} (c : AuxStruct68 D) {e : ℕ}
theorem aux_sym_53 (h : e = aux_decl_190 D) {b : Fin e → aux_sym_3583 D.n ℂ} (i : LinearIndependent ℂ b) (p : ∀ k, D.pm D.y₀ *ᵥ b k = b k) :
    ∃ T : (Fin e → ℂ) ≃L[ℂ] Fin c.N → ℂ, ∀ v, c.B *ᵥ T v = ∑ k, v k • b k := by
  choose w hw using fun k => aux_sym_298.MatrixDetNs28.aux_decl_369 c aux_lem_25823 aux_lem_31058 (b k)
  have h_step_2207 : ∀ v, c.B *ᵥ Fintype.linearCombination ℂ w v = ∑ k, v k • b k := fun v => by
    simp only [Fintype.linearCombination_apply, mulVec_sum, mulVec_smul, hw, p]
  exact ⟨(LinearMap.linearEquivOfInjective (Fintype.linearCombination ℂ w) (fun v v' q =>
    i.fintypeLinearCombination_injective (((h_step_2207 v).symm.trans (congrArg _ q)).trans (h_step_2207 v'))) (by
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun, h, MatrixLinearMapNs.aux_eq_lem_15609 aux_lem_25823 aux_lem_31058 c])).toContinuousLinearEquiv, h_step_2207⟩
theorem aux_sym_10565 {f : aux_sym_3583 D.n ℝ → ℂ} {y : aux_sym_3583 D.n ℝ} (m : y ∈ D.X) {F : (Fin c.N → ℂ) →L[ℂ] ℂ}
    (d : HasFDerivAt (fun v => f (c.pt v)) F (c.cd y)) (w : Fin c.N → ℂ) : aux_decl_266 D (c.B *ᵥ w) f y = F w := by
  have inj : Set.InjOn (D.co D.y₀) D.X := fun x hx y hy e => by
    rw [← (c.bij.2 x hx).2.1, ← (c.bij.2 y hy).2.1,
      c.op.2.2.2.1 ((c.bij.2 x hx).2.2.trans (e.trans (c.bij.2 y hy).2.2.symm))]
  have l : HasDerivAt (fun s : ℂ => c.cd y + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (c.cd y)
  refine ((d.comp_hasDerivAt_of_eq 0 l (by simp)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [l.continuousAt.eventually (c.op.1.eventually_mem (by simpa using (c.bij.2 y m).1))] with s hs
  refine congrArg f ?_
  rw [← (c.bij.2 y m).2.2, ← mulVec_smul, ← mulVec_add, ← aux_sym_298.aux_sym_3719.aux_lem_31147 c hs]
  exact inj.leftInvOn_invFunOn (c.bij.1 _ hs).1
theorem aux_sym_110 {O : Set (Fin e → ℂ)} (o : IsOpen O) (S T : (Fin e → ℂ) ≃L[ℂ] Fin c.N → ℂ) {p : (Fin e → ℂ) → aux_sym_3583 D.n ℝ}
    (h : ∀ v ∈ O, p v ∈ D.X ∧ c.cd (p v) = T v) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ t, aux_sym_4497 D t → ∀ v ∈ O, ∃ A : (Fin e → ℂ) →L[ℂ] Fin e → ℂ,
      HasFDerivAt (fun v => S.symm (c.cd (t *ᵥ p v))) A v ∧ aux_sym_10170 D t (p v) * A.det = κ := by
  have q : ∀ v ∈ O, T v ∈ c.Ω ∧ c.pt (T v) = p v := fun v m =>
    (h v m).2 ▸ ⟨(c.bij.2 _ (h v m).1).1, (c.bij.2 _ (h v m).1).2.1⟩
  refine ⟨_, (T.trans S.symm).toLinearEquiv.isUnit_det'.ne_zero, fun t g v m => ?_⟩
  have j := Z.aux_sym_4567.det_linear_map_eq_lem_2 c g (q v m).1
  have d := (Z.aux_sym_4567.complex_analytic_lem_14 c g (q v m).1).differentiableAt.hasFDerivAt
  generalize fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) (T v) = F at j d
  refine ⟨_, (S.symm.hasFDerivAt.comp v (d.comp v T.hasFDerivAt)).congr_of_eventuallyEq
    ((o.eventually_mem m).mono fun x hx => by simp only [Function.comp, (q x hx).2]), ?_⟩
  rw [LinearMap.det_toMatrix', (q v m).2, ← LinearMap.det_conj _ T.symm.toLinearEquiv] at j
  rw [← mul_one (LinearMap.det _), ← j, mul_left_comm, ← LinearMap.det_comp]
  exact congrArg (_ * LinearMap.det ·) (LinearMap.ext fun x => by simp)
theorem aux_lem_11536 {γ : aux_sym_5527 D.n} (r : aux_sym_4497 D (aux_sym_7426 ℝ γ)) (r' : aux_sym_4497 D (aux_sym_7426 ℝ γ⁻¹)) : auxDef_4889 D.L D.y₀ γ := by
  have mp : ∀ y : aux_sym_3583 D.n ℤ, (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ y) = ad D.L ℝ fun i => y i := fun y => by
    ext p q
    simp only [RingHom.mapMatrix_apply, eq_intCast, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum,
      Int.cast_mul, Int.cast_id]
  refine ⟨fun x => Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective ?_,
    Set.Subset.antisymm (Set.image_subset_iff.2 r.2) fun y m => ⟨_, r'.2 y m, ?_⟩⟩
  · change (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix _
    rw [map_mul, map_mul, mp, mp]
    exact (r.1.2 _).trans (congrArg (ad D.L ℝ · * _) (funext fun i => ((Int.castRingHom ℝ).map_mulVec γ.1 x i).symm))
  · rw [aux_sym_47, mulVec_mulVec, (aux_eq_lem_10532 γ).1, one_mulVec]
end

theorem aux_sym_5607 (cn : auxDef_10560) (aux_sym_1771 : auxDef_11976) : detComplexDerivDef := fun D β hβ => by
  obtain ⟨cd, k⟩ := K.ex (MatrixLinearMapNs.aux_sym_2103 aux_lem_25823 aux_lem_31058 aux_sym_1771) hβ
  obtain ⟨c, -⟩ := aux_sym_1771 D
  obtain ⟨T, hT⟩ := aux_sym_53 c rfl hβ.1 hβ.2
  obtain ⟨κ, h_step_15108, hk⟩ := aux_sym_110 c k.op T T (p := aux_sym_283 D β) fun v m => ⟨(k.mem v m).1, c.op.2.2.2.1 (by
    rw [hT, (c.bij.2 _ (k.mem v m).1).2.2, ← k.co _ (k.mem v m).1, (k.mem v m).2])⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 (T.symm.toContinuousLinearMap.lipschitz.isBounded_image c.op.2.2.1)
  have := FiniteDimensional.proper ℂ ((Fin (aux_decl_190 D) → ℂ) →L[ℂ] Fin (aux_decl_190 D) → ℂ)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin (aux_decl_190 D) → ℂ) →L[ℂ] Fin (aux_decl_190 D) → ℂ) (R / 1)).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  refine ⟨(C / ‖κ‖) ^ 2, fun φ d m => ?_⟩
  have z : (0 : Fin (aux_decl_190 D) → ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  obtain ⟨g, g', -, r, e, y⟩ := Z.aux_sym_4567.aux_eq_lem_9659 (k.mem _ (m z)).1
  have w := fun u hu => Set.mem_image_of_mem T.symm (c.bij.2 _ (r.2 _ (k.mem _ (@m u hu)).1)).1
  have s := Complex.norm_fderiv_le_div_of_mapsTo_ball (f := (fun v => T.symm (c.cd (g' *ᵥ aux_sym_283 D β v))) ∘ φ) (R₂ := R)
    (fun u hu => let ⟨_, a, _⟩ := hk g' r _ (m hu); a.differentiableAt.comp_differentiableWithinAt u (d u hu))
    (fun u hu => hR (w u hu) (w 0 z)) one_pos
  obtain ⟨A, a, j⟩ := hk g' r _ (m z)
  rw [(a.comp 0 (d.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).hasFDerivAt).fderiv] at s
  have q := aux_eq_lem_15060 r (k.mem _ (m z)).1
  rw [show g' *ᵥ aux_sym_283 D β (φ 0) = D.y₀ by rw [← y, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec], aux_sym_10665.aux_decl_156, aux_eq_lem_10140 cn aux_sym_4150, norm_one,
    mul_one] at q
  rw [← q, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 h_step_15108), ← j, norm_mul, mul_left_comm, mul_comm, ← norm_mul, mul_comm _ A.det]
  exact mul_le_mul_of_nonneg_right ((congrArg norm (LinearMap.det_comp _ _).symm).trans_le (hC _ (mem_closedBall_zero_iff.2 s)))
    (norm_nonneg _)

theorem aux_sym_4629 {n N M : ℕ} {L L' : MatrixSumStruct n} {g g' : aux_sym_5046 n ℝ} (i : Is L' L g g') {A γ : aux_sym_5046 n ℤ} (a : A.map (↑) = (N : ℤ) • g)
    (h : aux_sym_2711 (M * N ^ 2 * (aux_sym_9261 L' ℤ).det.natAbs) γ 1) : ∃ Z : aux_sym_5046 n ℤ, aux_sym_2711 M Z 1 ∧ Z.map (↑) * g = g * γ.map (↑) := by
  choose E hE using fun p q => show (M * N ^ 2 * (aux_sym_9261 L' ℤ).det : ℤ) ∣ (γ - 1) p q from
    Dvd.dvd.trans (by push_cast; exact mul_dvd_mul_left _ (self_dvd_abs _)) (h p q)
  let φ : aux_sym_5046 n ℤ →+* aux_sym_5046 n ℝ := (Int.castRingHom ℝ).mapMatrix
  have k : ∀ L : MatrixSumStruct n, φ (aux_sym_9261 L ℤ) = aux_sym_9261 L ℝ := fun _ => rfl
  have a1 : φ A = (N : ℤ) • g := a
  have a2 : φ Aᵀ = (N : ℤ) • gᵀ := congrArg transpose a
  have t : φ (adjugate (aux_sym_9261 L' ℤ) * (Aᵀ * aux_sym_9261 L ℤ)) * g = ((N : ℤ) * (aux_sym_9261 L' ℤ).det) • 1 := by
    rw [map_mul, map_mul, a2, k, mul_assoc, smul_mul_assoc, smul_mul_assoc, i.aux_sym_9261, ← k, mul_smul_comm, ← map_mul, adjugate_mul,
      map_zsmul, map_one, smul_smul]
  refine ⟨1 + (M : ℤ) • (A * of E * (adjugate (aux_sym_9261 L' ℤ) * (Aᵀ * aux_sym_9261 L ℤ))), fun p q => ⟨_, by rw [add_sub_cancel_left]; rfl⟩, ?_⟩
  change φ _ * g = g * φ γ
  rw [eq_add_of_sub_eq' (Matrix.ext hE : γ - 1 = (_ : ℤ) • of E), map_add, map_add, map_zsmul, map_zsmul, map_mul, map_mul, map_one, add_mul,
    mul_add, smul_mul_assoc, mul_assoc, t, a1]
  simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul]
  congr 2
  ring

theorem aux_sym_299 {u j s j' s' d κ : ℂ} (a : u * j * s = 1) (b : u * j' * s' = 1) (c : j' * d = κ) : d * j * s = κ * s' := by
  linear_combination d * j' * s' * a - d * j * s * b + s' * c

theorem aux_sym_211 (cn : auxDef_10560) (aux_sym_1771 : auxDef_11976) : auxDef_6107 := by
  intro D D' α N β β' hα den _ hβ hβ'
  have h2 := aux_eq_lem_6556 hα.2.2
  have u := (matrix_subset_lem hα).1.2
  have b : ∀ y ∈ D'.X, aux_sym_4062 α *ᵥ y ∈ D.X := hα.2.2.2
  obtain ⟨A₀, a0⟩ : ∃ A : Matrix _ _ ℤ, A.map Int.cast = (N : ℤ) • aux_sym_4062 α := by
    choose q hq using den
    refine ⟨of fun i k => q i k * (α i k).num, Matrix.ext fun i k => ?_⟩
    change (((q i k : ℤ) * (α i k).num : ℤ) : ℝ) = (N : ℤ) • (α i k : ℝ)
    rw [hq i k, zsmul_eq_mul]
    exact_mod_cast (by rw [← Rat.mul_den_eq_num]; ring : (q i k * (α i k).num : ℚ) = (α i k).den * q i k * α i k)
  rw [show aux_sym_816 α = fun x => aux_sym_4062 α *ᵥ x from rfl]
  generalize aux_sym_4062 α = g at h2 u b a0
  obtain ⟨cd, k⟩ := K.ex (MatrixLinearMapNs.aux_sym_2103 aux_lem_25823 aux_lem_31058 aux_sym_1771) hβ'
  obtain ⟨c, -⟩ := aux_sym_1771 D
  have T := aux_sym_79 cn aux_sym_1771 D' D g
  have m0 : D'.y₀ ∈ D'.X := aux_sym_4150
  obtain ⟨⟨n, L, a, m⟩, n', L', a', m'⟩ := D, D'
  obtain ⟨-, rfl : n' = n, -⟩ := hα
  replace u := mulVec_surjective_iff_isUnit.1 u
  have i : Is L' L g g⁻¹ := ⟨mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 u), h2⟩
  obtain ⟨aux_sym_8152, -, -, hl, j, -, aux_sym_9735, aux_sym_7353, aux_sym_7980⟩ := T ⟨(rank_of_isUnit g u).trans (Fintype.card_fin _), rfl, h2, b _ m0⟩
  obtain ⟨h₀, G, G', r, s, e, eg⟩ := i.aux_sym_9828 (m' := m) (b _ m0)
  have h : aux_decl_190 ⟨n', L', a', m'⟩ = aux_decl_190 ⟨n', L, a, m⟩ := show (ad L' ℝ a').rank / 2 = (ad L ℝ a).rank / 2 by
    rw [e, s.ad, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse s.e),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse s.e)]
  have mG : ∀ x ∈ aux_sym_94 L' a', G *ᵥ x ∈ aux_sym_94 L a := fun x => s.aux_sym_94 (by rw [← e]; exact mem_connectedComponentIn m) m'
  have aux_sym_5889 : ∀ x, g *ᵥ x = h₀ *ᵥ G *ᵥ x := fun x => by rw [mulVec_mulVec, ← eg]
  obtain ⟨S, hS⟩ := aux_sym_53 c h (hβ.1.comp _ (Fin.cast_injective h)) fun _ => hβ.2 _
  obtain ⟨T, hT⟩ := aux_sym_53 c h (b := fun k => G.map ofReal *ᵥ β' k) (hβ'.1.map' (G.map ofReal).mulVecLin (LinearMap.ker_eq_bot.2
    (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse s.aux_sym_4538))))) fun k =>
      (congrArg (AuxStruct54.pm ⟨n', L, a, m⟩ · *ᵥ _) e).trans (by rw [s.pm (m := m'), s.eq_of_complex_lem_915, hβ'.2])
  obtain ⟨κ, h_step_15108, hk⟩ := aux_sym_110 c k.op S T (p := fun v => G *ᵥ aux_sym_283 _ β' v) fun v o => ⟨mG _ (k.mem v o).1, c.op.2.2.2.1 (by
    rw [hT, (c.bij.2 _ (mG _ (k.mem v o).1)).2.2]
    have := s.co (m := m') (m' := m) a' (aux_sym_283 _ β' v)
    rw [← e] at this
    refine this.trans ?_
    rw [← k.co _ (k.mem v o).1, (k.mem v o).2, mulVec_sum]
    simp only [mulVec_smul])⟩
  choose! A hA aux_sym_8124 using hk h₀ r
  obtain ⟨κ', h_step_29649, aux_sym_10016⟩ : ∃ κ' : ℂ, κ' ≠ 0 ∧ ∀ y ∈ aux_sym_94 L' a', (LinearMap.toMatrix' (A (cd y)).toLinearMap)ᵀ.det * j y = κ' := by
    have p1 := fun y hy => ((aux_sym_7353 y hy).2 _ m0).trans (aux_eq_lem_10140 cn hy)
    have p2 := fun y hy => (aux_eq_lem_11187 r (mG y hy) aux_sym_4150).trans (aux_eq_lem_10140 cn (mG y hy))
    have s1 := right_ne_zero_of_mul_eq_one (p1 _ m0)
    refine ⟨_, div_ne_zero (mul_ne_zero h_step_15108 (right_ne_zero_of_mul_eq_one (p2 _ m0))) s1, fun y hy => eq_div_of_mul_eq s1 ?_⟩
    have aux_sym_1323 := p1 y hy
    have aux_sym_1492 := p2 y hy
    have aux_sym_4257 := aux_sym_8124 _ (k.inv y hy).1
    rw [aux_sym_5889, aux_sym_5889 y, ← e] at aux_sym_1323
    rw [(k.inv y hy).2, ContinuousLinearMap.det] at aux_sym_4257
    rw [det_transpose, LinearMap.det_toMatrix']
    exact aux_sym_299 aux_sym_1323 aux_sym_1492 aux_sym_4257
  have aux_sym_3336 := fun y hy => right_ne_zero_of_mul (aux_sym_10016 y hy ▸ h_step_29649 :)
  have aux_sym_5355 := aux_sym_9876 ((aux_sym_10006 _).smul_mem aux_sym_9735 κ') fun y hy => (eq_mul_inv_iff_mul_eq₀ (aux_sym_3336 y hy)).2 (aux_sym_10016 y hy)
  refine ⟨aux_sym_8152.surjOn, h, fun y => (LinearMap.toMatrix' (A (cd y)).toLinearMap)ᵀ, fun y hy => left_ne_zero_of_mul (aux_sym_10016 y hy ▸ h_step_29649 :),
    aux_sym_5355.1, fun f hf => ⟨(hl f).1 hf, fun y hy p => ?_⟩, fun M w f hf => ⟨(aux_sym_10006 _).mul_mem ((aux_sym_10006 _).pow_mem aux_sym_5355 w) ?_, fun γ hγ y hy => ?_⟩⟩
  · have d := (((aux_sym_8271 c).1 hf).differentiableAt (c.op.1.mem_nhds (c.bij.2 _ (b y hy)).1)).hasFDerivAt
    generalize fderiv ℂ (fun v => f (c.pt v)) (c.cd (g *ᵥ y)) = F at d
    have q := (HasFDerivAt.comp (cd y) (g := fun v => f (c.pt v)) (by
      rw [Function.comp, S.apply_symm_apply, (k.inv y hy).2, ← aux_sym_5889]; exact d)
        (S.hasFDerivAt.comp _ (hA _ (k.inv y hy).1))).congr_of_eventuallyEq (f₁ := fun v => f (g *ᵥ aux_sym_283 _ β' v))
          ((k.op.eventually_mem (k.inv y hy).1).mono fun v o => by
            simp only [Function.comp, S.apply_symm_apply, ← aux_sym_5889, (c.bij.2 _ (b _ (k.mem v o).1)).2.1])
    rw [k.aux_decl_204 ((hl f).1 hf) hy, q.fderiv]
    change F (S (A (cd y) (Pi.single p 1))) = _
    rw [pi_eq_sum_univ' (A (cd y) _), map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, ← aux_sym_10565 c (b y hy) d, hS]
    simp [Pi.single_apply, ite_smul]
  · obtain ⟨o, C, l, t⟩ := hf.1
    obtain ⟨B, p, v⟩ := g.mulVecLin.toContinuousLinearMap.bound
    refine ⟨(hl f).1 o, |C| * (1 + B) ^ l, l, fun y hy => (t _ (b y hy)).trans ?_⟩
    have : ‖g *ᵥ y‖ ≤ B * ‖y‖ := v y
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) l) (by positivity) (abs_nonneg C)
  obtain ⟨a1, c1⟩ := ((aux_lem_8125 _ _).1 γ).1 hγ
  obtain ⟨a2, c2⟩ := ((aux_lem_8125 _ _).1 _).1 (inv_mem hγ)
  obtain ⟨Z, z0, aux_sym_7014⟩ := aux_sym_4629 i a0 c1
  obtain ⟨Z', -, aux_sym_619⟩ := aux_sym_4629 i a0 c2
  have aux_sym_5578 : Z * Z' = 1 := Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective (u.mul_right_cancel (by
    change (Int.castRingHom ℝ).mapMatrix _ * g = (Int.castRingHom ℝ).mapMatrix _ * g
    rw [map_mul, map_one, mul_assoc]
    exact (congrArg _ aux_sym_619).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) aux_sym_7014).trans (by
      rw [mul_assoc, (aux_eq_lem_10532 γ).1, mul_one, one_mul])))))
  have r1 := (aux_sym_7980 _ _ aux_sym_7014).1.2 (aux_lem_27576 a1)
  have t := hf.2 ⟨Z, Z', aux_sym_5578, mul_eq_one_comm.1 aux_sym_5578⟩ (((aux_lem_8125 _ _).1 _).2 ⟨aux_lem_11536 r1 ((aux_sym_7980 _ _ aux_sym_619).1.2 (aux_lem_27576 a2)), z0⟩) _ (b y hy)
  have v := (aux_sym_7980 _ _ aux_sym_7014).2.2 r1 y hy
  have o : ∀ Y : aux_sym_5046 n' ℤ, (Y.map ((↑) : ℤ → ℝ)).map ofReal = Y.map (↑) := fun Y => Matrix.ext fun _ _ => ofReal_intCast _
  rw [aux_sym_10170, aux_sym_10170, o, o] at v
  rw [aux_sym_47, mulVec_mulVec, aux_sym_7014, ← mulVec_mulVec] at t
  have d1 := aux_sym_10016 _ (aux_sym_10665.P.aux_sym_9938 a1 hy)
  refine (congrArg _ t).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
  refine congrArg (· ^ w * _) (mul_right_cancel₀ (aux_sym_3336 y hy) ?_)
  rw [mul_assoc, v, mul_assoc, aux_sym_10016 y hy, ← mul_assoc, mul_comm]
  exact congrArg _ d1

end aux_sym_6671.aux_sym_7188.MatrixDetNs6
