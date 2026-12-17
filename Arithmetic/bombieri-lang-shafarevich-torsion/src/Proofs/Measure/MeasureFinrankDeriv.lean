import Mathlib
import Proofs.Measure.MeasureFinrankDerivLe

set_option autoImplicit false

namespace aux_sym_3620.aux_sym_10360

open AuxNs1566.K AuxNs1566.K.AuxNs2291 AuxNs1566.K.FinrankLinearMapNs2 AuxNs1566.K.MatrixDetNs42 AuxNs1566.K.AuxNs4438 Set Module MeasureTheory Filter Topology Function

theorem aux_lem_21063 {X μ : Type} [Fintype μ] {C : AuxStruct76 X} {d e : ℕ} (m : (μ → ℝ) →L[ℝ] (μ → ℝ) →L[ℝ] μ → ℝ) {a b : X → μ → ℝ}
    (ha : normDef_36 C d a) (hb : normDef_36 C e b) : normDef_36 C (d + e) fun x => m (a x) (b x) := fun φ => by
  classical
  exact .congr (fun x _ => ((φ.comp (m (a x))).toLinearMap.pi_apply_eq_sum_univ (b x)).trans
    (Finset.sum_congr rfl fun i _ => mul_comm _ _)) (sum_lem_34 Finset.univ fun i =>
      .mul (ha (φ.comp (m.flip fun j => if i = j then 1 else 0))) (hb (.proj i)))

theorem aux_sym_3240 {X κ μ ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Fintype κ] [Fintype μ]
    [Fintype ι] [Nonempty ι] {C : AuxStruct76 X} {y : ℕ} {ξ : X → X →L[ℝ] X} {b : ℕ → ℕ} (aux_sym_9404 : Monotone b) (hC : aux_sym_8530 C y ξ)
    (hb : aux_sym_8569 C b) (hy : 16 ≤ y) (h1 : finrank ℝ X = Fintype.card κ) (h2 : Fintype.card κ ≤ y) (h3 : Fintype.card μ ≤ y)
    (h4 : Fintype.card ι ≤ y) (m : (μ → ℝ) →L[ℝ] (μ → ℝ) →L[ℝ] μ → ℝ) (o : μ → ℝ)
    (as : ∀ u v w, m (m u v) w = m u (m v w)) (aux_sym_9003 : ∀ u, m u o = u) (aux_sym_6212 : ∀ u, m o u = u) (aux_sym_2337 : ‖o‖ ≤ 1)
    (nm : ∀ u v, ‖m u v‖ ≤ y * ‖u‖ * ‖v‖) (c c' : X → μ → ℝ) (Ω : X → X → μ → ℝ) (ψ : ι → X → ℝ)
    (cd : ContDiffOn ℝ 1 c C.U) (h_step_28977 : ∀ e, normDef_36 C y fun x => Ω x e) (h_step_49657 : ∀ j, aux_sym_7951 C y (ψ j))
    (h : ∀ x ∈ C.U, m (c x) (c' x) = o ∧ m (c' x) (c x) = o ∧ ‖c x‖ ≤ y ∧ ‖c' x‖ ≤ y ∧ (∀ j, |ψ j x| ≤ y) ∧
      (∀ e, fderiv ℝ c x (ξ x e) = m (c x) (Ω x e)) ∧ ∀ ζ, ∃ j, ‖fderiv ℝ c x ζ‖ ≤ y * |fderiv ℝ (ψ j) x ζ|)
    (F : X × (μ → ℝ) → κ → ℝ) (aux_sym_6514 : normDef_36 (C.ext (μ → ℝ)) y F) {N : ℕ} (hN : 0 ∈ auxDef_4963 C.U (fun x => F (x, c x)) N) :
    N ≤ (y ^ 12) ^ y * b ((y ^ 2) ^ (2 * y + 1)) := by
  classical
  have aux_sym_2778 : (16 : ℝ) ≤ y := by exact_mod_cast hy
  have aux_sym_1670 := hC.smooth.1
  have h_step_32550 : ContDiffOn ℝ 1 c' C.U := by
    have u : ∀ x ∈ C.U, ∃ u : ((μ → ℝ) →L[ℝ] μ → ℝ)ˣ, m (c x) = u ∧ c' x = Ring.inverse (m (c x)) o := fun x hx =>
      have ⟨u, u1, aux_sym_8753⟩ : ∃ u : ((μ → ℝ) →L[ℝ] μ → ℝ)ˣ, m (c x) = u ∧ m (c' x) = ↑u⁻¹ :=
        ⟨⟨m (c x), m (c' x), ContinuousLinearMap.ext fun v => (as _ _ v).symm.trans (by rw [(h x hx).1, aux_sym_6212]; rfl),
          ContinuousLinearMap.ext fun v => (as _ _ v).symm.trans (by rw [(h x hx).2.1, aux_sym_6212]; rfl)⟩, rfl, rfl⟩
      ⟨u, u1, by rw [u1, Ring.inverse_unit, ← aux_sym_8753, aux_sym_9003]⟩
    refine ContDiffOn.congr (ContDiffOn.clm_apply (fun x hx => ?_) contDiffOn_const) fun x hx => (u x hx).choose_spec.2
    obtain ⟨v, e, -⟩ := u x hx
    exact ContDiffAt.comp_contDiffWithinAt (g := Ring.inverse) x (e ▸ contDiffAt_ringInverse ℝ v)
      (m.contDiff.comp_contDiffOn cd x hx)
  have aux_sym_10678 := (aux_lem_16087 X (μ → ℝ) C y ξ (by omega) hC).2.1
  have N2 := (aux_lem_16087 _ (μ → ℝ) _ y _ (by omega) aux_sym_10678).2.1
  have h_step_1671 := N2.smooth.1
  let P : (X × (μ → ℝ)) × (μ → ℝ) → μ → ℝ := fun p => m p.2 p.1.2
  let l : (X × (μ → ℝ)) × (μ → ℝ) → μ → ℝ := fun p => m (P p) (c' p.1.1)
  have aux_sym_5409 : normDef_36 ((C.ext (μ → ℝ)).ext (μ → ℝ)) 2 P := aux_lem_21063 (d := 1) (e := 1) m (fun φ => .gen (Or.inr ⟨φ, rfl⟩))
    fun φ => aux_sym_2556 (f := fun p : X × (μ → ℝ) => φ p.2) (.gen (Or.inr ⟨φ, rfl⟩))
  have cl : ContDiffOn ℝ 1 l ((C.ext (μ → ℝ)).ext (μ → ℝ)).U :=
    (m.contDiff.comp_contDiffOn (aux_lem_22232 N2.smooth aux_sym_5409)).clm_apply (h_step_32550.comp (by fun_prop) fun p hp => hp.1.1)
  have aux_sym_7769 := fun x hx => (cd.differentiableOn one_ne_zero).differentiableAt (aux_sym_1670.mem_nhds (x := x) hx)
  have dl := fun p hp => (cl.differentiableOn one_ne_zero).differentiableAt (h_step_1671.mem_nhds (x := p) hp)
  have cc : ∀ x ∈ C.U, ∀ v, m (m v (c x)) (c' x) = v ∧ m (m v (c' x)) (c x) = v := fun x hx v =>
    ⟨by rw [as, (h x hx).1, aux_sym_9003], by rw [as, (h x hx).2.1, aux_sym_9003]⟩
  have aux_sym_2935 : ∀ p ζ, fderiv ℝ P p ζ = m p.2 ζ.1.2 + m ζ.2 p.1.2 := fun p ζ => by
    rw [HasFDerivAt.fderiv (f := P) (m.hasFDerivAt_of_bilinear hasFDerivAt_snd (hasFDerivAt_fst.snd))]; rfl
  have key : ∀ p ∈ ((C.ext (μ → ℝ)).ext (μ → ℝ)).U, ∀ ζ,
      m (fderiv ℝ l p ζ) (c p.1.1) = fderiv ℝ P p ζ - m (l p) (fderiv ℝ c p.1.1 ζ.1.1) := fun p hp ζ => by
    rw [((m.hasFDerivAt_of_bilinear (dl p hp).hasFDerivAt ((aux_sym_7769 _ hp.1.1).hasFDerivAt.comp p
      (hasFDerivAt_fst.fst))).congr_of_eventuallyEq (f₁ := P)
        (mem_of_superset (h_step_1671.mem_nhds hp) fun q hq => (cc _ hq.1.1 _).2.symm)).fderiv]
    exact eq_sub_of_add_eq' rfl
  have aux_sym_6050 : ∀ n ∈ Metric.ball o (1 / (2 * y) : ℝ), ‖n‖ ≤ 2 ∧ ∀ v, m n v = 0 → v = 0 := fun n hn => by
    have a : y * ‖o - n‖ < 1 / 2 := by
      rw [Metric.mem_ball', dist_eq_norm, lt_div_iff₀ (by positivity)] at hn; linarith
    refine ⟨by nlinarith [norm_sub_norm_le n o, norm_sub_rev n o, norm_nonneg (o - n)], fun v e => ?_⟩
    have := nm (o - n) v
    rw [map_sub, ContinuousLinearMap.sub_apply, e, aux_sym_6212, sub_zero] at this
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])
  have hd : finrank ℝ ((X × (μ → ℝ)) × (μ → ℝ)) = Fintype.card κ + Fintype.card μ + Fintype.card μ := by simp [h1]
  have h_step_46027 : ∀ i, aux_sym_7951 ((C.ext (μ → ℝ)).ext (μ → ℝ)) (3 * y) fun p => Sum.elim (F p.1) p.2 i := by
    rintro (i | i)
    exacts [(aux_sym_2556 (aux_sym_6514 (.proj i))).mono (by omega), (aux_sym_7951.gen (Or.inr ⟨.proj i, rfl⟩)).mono (by omega)]
  have aux_sym_9215 : (y : ℝ) ^ 2 ≤ y ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have main := aux_sym_7835 (N := N) (K := 3 * y ^ 4) (l := l) (ψ := Sum.elim (fun j p => ψ j p.1.1) fun a p => P p a)
    (g := fun n => Sum.elim (0 : κ → ℝ) n) (Metric.isOpen_ball (x := o) (ε := 1 / (2 * y))) (by simp [hd])
    (continuous_pi (by rintro (i | i); exacts [continuous_const, continuous_apply i])) Finset.univ aux_sym_9404
    ((aux_lem_20809.1 _ _ y _).1 (3 * y) (by omega) N2) (aux_lem_15360 aux_sym_10678.smooth (aux_lem_15360 hC.smooth hb))
    ⟨cl, ⟨fun p => m.flip (c p.1.1), fun p hp u v e => by
        rw [← (cc _ hp.1.1 u).1, show m u _ = m v _ from e, (cc _ hp.1.1 v).1], fun e φ => .congr (fun p hp => by
        have e1 : m (P p) (Ω p.1.1 e.1.1) = m (l p) (fderiv ℝ c p.1.1 (ξ p.1.1 e.1.1)) := by
          rw [(h _ hp.1.1).2.2.2.2.2.1, ← as, show m (l p) _ = P p from (cc _ hp.1.1 (P p)).2]
        beta_reduce
        rw [m.flip_apply, key p hp, map_sub, neg_one_mul, ← sub_eq_add_neg, e1]
        rfl) ((aux_lem_11402 (deriv_lem_10 aux_lem_6537 N2 aux_sym_5409 e φ) (aux_lem_21063 m aux_sym_5409 (fun φ => aux_sym_2556 (aux_sym_2556 (h_step_28977 e.1.1 φ))) φ)
          (-1)).mono (by omega))⟩,
      by rintro (j | a); exacts [(aux_sym_2556 (aux_sym_2556 (h_step_49657 j))).mono (by omega), (aux_sym_5409 (.proj a)).mono (by omega)],
      fun p hp hB => by
        obtain ⟨-, -, aux_sym_8407, aux_sym_6691, aux_sym_5404, -, aux_sym_9087⟩ := h _ hp.1.1
        have aux_sym_7089 := (aux_sym_6050 _ hB).1
        push_cast
        refine ⟨?_, fun a ζ => ?_⟩
        · rintro (j | a)
          · exact (aux_sym_5404 j).trans (by nlinarith)
          · refine (norm_le_pi_norm (P p) a).trans ((congrArg norm (cc _ hp.1.1 (P p)).2).ge.trans ((nm (l p) _).trans ?_))
            exact le_trans (b := (y : ℝ) * 2 * y) (by gcongr) (by nlinarith [sq_nonneg (y : ℝ)])
        obtain ⟨j, hj⟩ := Finite.exists_max fun j => |fderiv ℝ (Sum.elim (fun j p => ψ j p.1.1) (fun a p => P p a) j) p ζ|
        refine ⟨j, ?_⟩
        have t0 := abs_nonneg (fderiv ℝ (Sum.elim (fun j p => ψ j p.1.1) (fun a p => P p a) j) p ζ)
        generalize |fderiv ℝ (Sum.elim (fun j p => ψ j p.1.1) (fun a p => P p a) j) p ζ| = t at hj t0
        have t1 : ‖fderiv ℝ P p ζ‖ ≤ t := (pi_norm_le_iff_of_nonneg t0).2 fun a =>
          (congrArg abs (deriv_eq_lem_7 (deriv_lem_12 aux_lem_6537 N2.smooth aux_sym_5409 hp) ζ a)).le.trans (hj (.inr a))
        obtain ⟨j, t2⟩ := aux_sym_9087 ζ.1.1
        have aux_sym_9222 := hj (.inl j)
        rw [Sum.elim_inl, HasFDerivAt.fderiv (f := fun p : (X × (μ → ℝ)) × (μ → ℝ) => ψ j p.1.1)
          ((deriv_lem_23 hC.smooth (h_step_49657 j) hp.1.1).hasFDerivAt.comp p (hasFDerivAt_fst.fst))] at aux_sym_9222
        have aux_sym_8421 : ‖m (l p) (fderiv ℝ c p.1.1 ζ.1.1)‖ ≤ y * 2 * (y * t) :=
          (nm _ _).trans (by gcongr; exact t2.trans (mul_le_mul_of_nonneg_left aux_sym_9222 y.cast_nonneg))
        rw [← deriv_eq_lem_7 (dl p hp), ← (cc _ hp.1.1 (fderiv ℝ l p ζ)).1, key p hp]
        refine (norm_le_pi_norm _ a).trans ((nm _ _).trans (le_trans (b := y * (t + y * 2 * (y * t)) * y) ?_ ?_))
        · gcongr
          exact norm_sub_le_of_le t1 aux_sym_8421
        · nlinarith [mul_le_mul_of_nonneg_right aux_sym_9215 t0]⟩ (by omega) (by omega) h_step_46027 0
  obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := hN
  replace main := le_trans (mul_le_mul_right (measure_mono (s := Metric.ball o (1 / (2 * y))) fun n hn => by
    refine ⟨hn, Z.image fun x => ((x, c x), n), aux_sym_7014.trans (Finset.card_image_of_injective _ fun _ _ e =>
      congrArg (fun p : (X × (μ → ℝ)) × (μ → ℝ) => p.1.1) e).ge, fun p hp => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨⟨hU, inj⟩, hz⟩ := aux_sym_619 x hx
    have hp : ((x, c x), n) ∈ ((C.ext (μ → ℝ)).ext (μ → ℝ)).U := ⟨⟨hU, trivial⟩, trivial⟩
    have ln : l ((x, c x), n) = n := (cc x hU n).1
    refine ⟨⟨hp, (injective_iff_map_eq_zero _).2 fun ζ e => ?_⟩, by simp only [ln, hz, Finset.piecewise_univ]⟩
    have aux_sym_5884 := deriv_lem_12 aux_lem_6537 aux_sym_10678.smooth aux_sym_6514 hp.1
    rw [deriv_eq_lem (deriv_lem_12 aux_lem_6537 N2.smooth (aux_lem_10107 h_step_46027) hp) (dl _ hp), deriv_eq_lem (x := ((x, c x), n))
      (H := fun p : (X × (μ → ℝ)) × (μ → ℝ) => F p.1) (l := Prod.snd) (aux_sym_5884.comp ((x, c x), n) differentiableAt_fst)
      differentiableAt_snd, deriv_eq_of_norm_lem (p := ((x, c x), n)) aux_sym_5884, fderiv_snd] at e
    have e1 : ζ.2 = 0 := funext fun i => congrFun e (.inl (.inr i))
    have e2 := key _ hp ζ
    rw [show fderiv ℝ l _ ζ = 0 from funext fun i => congrFun e (.inr i), aux_sym_2935, e1, ln] at e2
    simp only [map_zero, ContinuousLinearMap.zero_apply, add_zero] at e2
    have aux_sym_7858 : ζ.1.2 = fderiv ℝ c x ζ.1.1 := sub_eq_zero.1 ((aux_sym_6050 n hn).2 _ ((map_sub _ _ _).trans e2.symm))
    have aux_sym_755 : ζ.1.1 = 0 := (injective_iff_map_eq_zero _).1 inj _ (by
      rw [HasFDerivAt.fderiv (f := fun x => F (x, c x))
        (aux_sym_5884.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (aux_sym_7769 x hU).hasFDerivAt))]
      exact (congrArg (fderiv ℝ F (x, c x)) (show (ζ.1.1, fderiv ℝ c x ζ.1.1) = ζ.1 from Prod.ext rfl aux_sym_7858.symm)).trans
        (funext fun i => congrFun e (.inl (.inl i))))
    exact Prod.ext (Prod.ext aux_sym_755 (aux_sym_7858.trans (by rw [aux_sym_755, map_zero]; rfl))) e1) _) main
  rw [Real.volume_pi_ball _ (by positivity), ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul N.cast_nonneg,
    ENNReal.ofReal_le_natCast, show (2 * (1 / (2 * y)) : ℝ) = (y : ℝ)⁻¹ by field_simp, inv_pow,
    mul_inv_le_iff₀' (by positivity), ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, ← mul_assoc, ← mul_pow, hd,
    Finset.card_univ, Fintype.card_sum, Fintype.card_sum] at main
  refine main.trans (Nat.mul_le_mul ((Nat.pow_le_pow_left ?_ _).trans (Nat.pow_le_pow_right (by positivity) h3)) (aux_sym_9404 ?_))
  · calc _ ≤ y * ((y + y) * (3 * y ^ 4) * (2 * (3 * y ^ 4))) := by gcongr
      _ = 36 * y ^ 10 := by ring
      _ ≤ y ^ 2 * y ^ 10 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  · rw [pow_succ]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by nlinarith) _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))) (by nlinarith)

end aux_sym_3620.aux_sym_10360
