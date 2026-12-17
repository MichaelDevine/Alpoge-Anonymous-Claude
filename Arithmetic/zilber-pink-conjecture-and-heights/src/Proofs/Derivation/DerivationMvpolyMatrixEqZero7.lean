import Proofs.Matrix.MatrixDetLinearMap27
import Proofs.Derivation.DerivationMvpolyPoly65
import Proofs.MvPolynomial.MvpolyMatrixSubmodule90
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex Filter Topology aux_sym_9078
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_1184)
open MvPolynomial (X aeval rename)

theorem complex_eq_zero_of_derivation_filter_lem {𝒰 : Ultrafilter ℕ} (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) {ζ : ℂ} {n : ℕ}
    (h : ζ ^ (n + 1) = 1) : δ (fun _ => ζ : ℕ → ℂ) = 0 := by
  let G := aux_sym_7426 𝒰 fun _ => RingHom.id ℂ
  have a1 := δ.leibniz_pow (G ζ) (n + 1)
  rw [← map_pow, h, map_one, Derivation.map_one_eq_zero, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, ← map_pow,
    ← map_natCast G, ← map_mul] at a1
  refine (mul_eq_zero.1 a1.symm).resolve_left ((_root_.map_ne_zero G).2 (mul_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero)
    (pow_ne_zero _ ?_)))
  rintro rfl
  simp at h

theorem aux_eq_lem_6551 {M : ℕ} (M0 : 0 < M) : aux_sym_7288.aux_sym_9820 M ^ (8 * M ^ 2 - 1 + 1) = 1 := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  rw [Nat.sub_add_cancel (show 0 < 8 * M ^ 2 by positivity), aux_sym_7288.aux_sym_9820, ex, ← Complex.exp_nat_mul]
  refine Eq.trans (congrArg exp ?_) Complex.exp_two_pi_mul_I
  push_cast
  field_simp

theorem aux_lem_12481 (aux_sym_1247 : AuxNs459) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (c0 : aux_sym_5475.AuxNs195) (ci : aux_sym_5475.complexAnalyticDerivDef_5) (dq : aux_sym_6091.aux_sym_8132) (aux_sym_1112 : auxDef_12460)
    (aux_sym_9946 : auxDef_13014) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_8407 : aux_sym_10729) (good : auxDef_1748) (aux_sym_9404 : aux_sym_7922) (gc : aux_sym_5553) (cl : aux_sym_5538) : auxDef_12293 := by
  intro g
  obtain ⟨M₀, h₀, hM⟩ := good g
  refine ⟨M₀, h₀, fun M M0 hd r 𝒰 T h_step_9706 δ hT h1 h2 => ?_⟩
  obtain ⟨c', 𝒯, aux_sym_1573⟩ := hM M M0 hd
  have b := aux_sym_9404 g r M c' 𝒯 aux_sym_1573
  have U := aux_sym_1874.aux_sym_3790 aux_sym_1247 aux_sym_4350 aux_sym_725 aux_sym_1112 aux_sym_9946 aux_sym_8407 b
  obtain ⟨𝔭, -, hp⟩ := (aux_sym_8362 g r).2.1
  obtain ⟨c₀, hc₀⟩ := Ultrafilter.eventually_exists_iff.1
    (Eventually.of_forall (f := (𝒰 : Filter ℕ)) fun m => (b.off _ (hT m)).2 none)
  obtain ⟨𝓔, aux_sym_10280, E2⟩ := aux_sym_1874.aux_decl_124 dq (Y := aux_sym_10858 g r) (θ := aux_sym_2832.co M) (ζ := aux_sym_7288.aux_sym_9820 M)
    (O := fun x => aux_sym_10349 𝒯 x) (fun x o => (hp _ (hT 0)).2.1 ▸
      (cl g r M c' 𝒯 aux_sym_1573 𝔭 _ (hp _ (hT 0)).1).2.2.2 x o) (fun σ u p v => (gc g r M aux_sym_1573.aux_sym_5190.1 aux_sym_1573.aux_sym_7594 σ (by
        rw [aux_sym_10572.aux_eq_lem_5501, map_pow]; exact congrArg (· ^ 4) u) p v).imp fun _ w => w.elim fun _ w => w.2) (none, c₀)
  have hz : δ (fun _ => aux_sym_7288.aux_sym_9820 M : ℕ → ℂ) = 0 := complex_eq_zero_of_derivation_filter_lem δ (aux_eq_lem_6551 M0)
  have aux_sym_5058 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ k, aux_sym_2832.co M (T m) k ≠ 0 → ∀ᶠ m' in (𝒰 : Filter ℕ), aux_sym_2832.co M (T m') k ≠ 0 :=
    eventually_all.2 fun k => (𝒰.em fun m => aux_sym_2832.co M (T m) k ≠ 0).elim (fun h => .of_forall fun _ _ => h)
      fun h => h.mono fun _ a a' => absurd a' a
  filter_upwards [hc₀, aux_sym_5058, mvpoly_complex_eq_zero_lem_21 (δ := δ) c0 (fun m (o : Option (aux_sym_3063 g r M × aux_sym_3063 g r M)) => o.elim (aux_sym_7288.aux_sym_9820 M) (aux_sym_638 (aux_sym_2832.co M (T m))))
    (fun m o => o.elim 0 (h_step_9706 m)) {none} (by rintro (_ | j); exacts [hz, h1 j]) (by rintro _ rfl m; rfl)]
    with m n0 pm ⟨x, x1, aux_sym_9368, aux_sym_9616, aux_sym_647, aux_sym_3929⟩
  have h_step_34083 : sym (aux_sym_1184 (T m)) = T m := aux_sym_10572.aux_eq_lem_13595 (hT m).1
  have v0 : aux_sym_1184 (T m) ∈ {v : complexDef_360 (g + r) | sym v ∈ aux_sym_10858 g r} := show sym _ ∈ aux_sym_10858 g r by rw [h_step_34083]; exact hT m
  let y : ℂ → aux_sym_3063 g r M → ℂ := fun s k => x s (some (k, (none, c₀)))
  have xa := analyticAt_pi_iff.1 x1
  have aux_sym_2778 : AnalyticAt ℂ y 0 := analyticAt_pi_iff.2 fun k => xa _
  have aux_sym_3129 : ∀ k, y 0 k = aux_sym_2832.co M (T m) k / aux_sym_2832.co M (T m) (none, c₀) := fun k => congrFun aux_sym_9368 _
  have on : aux_sym_1874.aux_sym_7508 {v : complexDef_360 (g + r) | sym v ∈ aux_sym_10858 g r} (fun v => aux_sym_2832.co M (sym v)) (none, c₀) (aux_sym_1184 (T m)) (y 0) :=
    ⟨v0, by simpa only [h_step_34083] using n0, funext fun k => by simp only [F.aux_sym_138, h_step_34083, aux_sym_3129]⟩
  obtain ⟨ψ, aux_sym_11010, aux_sym_7854, aux_sym_6728⟩ := U.lift ci h_step_14905 on
  have aux_sym_2052 : ψ (y 0) = aux_sym_1184 (T m) := on.2.2 ▸ aux_sym_7854.self_of_nhds
  have ne : ∀ k, aux_sym_2832.co M (T m) k ≠ 0 → ∀ᶠ s in 𝓝 0, y s k ≠ 0 := fun k hk =>
    (xa _).continuousAt.eventually_ne ((aux_sym_3129 k).trans_ne (div_ne_zero hk n0))
  have off : ∀ᶠ s in 𝓝 0, aux_sym_10349 𝒯 (y s) := by
    obtain ⟨⟨V, hV, a1⟩, a2⟩ := b.off _ (hT m)
    choose c hc using a2
    filter_upwards [V.eventually_all.2 fun c hc => ne _ (Finset.prod_ne_zero_iff.1 a1 c hc),
      eventually_all.2 fun o => ne _ (hc o)] with s s1 s2
    exact ⟨⟨V, hV, Finset.prod_ne_zero_iff.2 s1⟩, fun o => ⟨c o, s2 o⟩⟩
  have aux_sym_2835 : ∀ᶠ s in 𝓝 0, ∀ f ∈ 𝓔, aeval (x s) (rename (Option.map (·, (none, c₀))) f) = 0 :=
    𝓔.eventually_all.2 fun f hf => aux_sym_3929 _ (hc₀.mono fun m' hm' => by
      rw [MvPolynomial.aeval_rename, ← aux_sym_10280 _ (hT m') hm' f hf]
      congr 2
      funext o; cases o <;> rfl)
  have aux_sym_4565 : ∀ᶠ s in 𝓝 0, aux_sym_1874.aux_sym_7508 {v : complexDef_360 (g + r) | sym v ∈ aux_sym_10858 g r} (fun v => aux_sym_2832.co M (sym v)) (none, c₀) (ψ (y s)) (y s) := by
    filter_upwards [off, aux_sym_2835, aux_sym_647, aux_sym_2778.continuousAt.eventually aux_sym_6728] with s s1 s2 aux_sym_7098 aux_sym_9858
    obtain ⟨τ, t1, t2, aux_sym_9222⟩ := E2 (y s) (fun f hf => by
      rw [← s2 f hf, MvPolynomial.aeval_rename]
      congr 2
      funext o
      cases o
      exacts [(aux_sym_7098 none rfl).symm, rfl]) s1
    have := aux_sym_10572.aux_eq_lem_13595 t1.1
    exact aux_sym_9858 ⟨aux_sym_1184 τ, show sym _ ∈ aux_sym_10858 g r by rwa [this], by simpa only [this] using t2,
      funext fun k => by simpa only [F.aux_sym_138, this] using congrFun aux_sym_9222 k⟩
  obtain ⟨w, hw⟩ : ∃ w, HasDerivAt (fun s => ψ (y s)) w 0 := ⟨_, (aux_sym_11010.comp aux_sym_2778).differentiableAt.hasDerivAt⟩
  have ln : HasDerivAt (fun s : ℂ => aux_sym_1184 (T m) + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (aux_sym_1184 (T m))
  have sl : ∀ s : ℂ, sym (aux_sym_1184 (T m) + s • w) = T m + s • sym w := fun s =>
    ((aux_sym_10572.linearMapDef_78 _).map_add _ _).trans (congrArg₂ (· + ·) h_step_34083 ((aux_sym_10572.linearMapDef_78 _).map_smul _ _))
  have aux_sym_741 := analyticAt_pi_iff.1 (U.aux_sym_5420 _ v0)
  have main : ∀ j : aux_sym_3063 g r M × aux_sym_3063 g r M, aux_sym_2832.co M (T m) j.2 ≠ 0 →
      HasDerivAt (fun s : ℂ => aux_sym_638 (aux_sym_2832.co M (T m + s • sym w)) j) (h_step_9706 m j) 0 := fun j hj => by
    have a1 := ((aux_sym_741 j.1).fun_div (aux_sym_741 j.2) (by simpa only [h_step_34083] using hj)).differentiableAt.hasFDerivAt
    have a2 := a1.comp_hasDerivAt_of_eq 0 hw aux_sym_2052.symm
    have a3 := a1.comp_hasDerivAt_of_eq 0 ln (by simp)
    have aux_sym_6438 : HasDerivAt (fun s => x s (some j)) (h_step_9706 m j) 0 := hasDerivAt_pi.1 aux_sym_9616 (some j)
    rw [← (a2.congr_of_eventuallyEq ?_).unique aux_sym_6438]
    · simp only [Function.comp_def, sl] at a3
      exact a3
    filter_upwards [aux_sym_4565, ne _ hj, aux_sym_3929 (X (some j) * X (some (j.2, (none, c₀))) - X (some (j.1, (none, c₀))))
      ((pm _ hj).mono fun m' hm' => by
        simp only [map_sub, map_mul, MvPolynomial.aeval_X, Option.elim, aux_sym_638]
        rw [div_mul_div_cancel₀ hm', sub_self])] with s s1 s2 aux_sym_7098
    simp only [map_sub, map_mul, MvPolynomial.aeval_X] at aux_sym_7098
    show _ = aux_sym_2832.co M (sym (ψ (y s))) j.1 / aux_sym_2832.co M (sym (ψ (y s))) j.2
    rw [congrFun s1.eq j.1, congrFun s1.eq j.2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ s1.2.1, eq_div_iff s2]
    exact sub_eq_zero.1 aux_sym_7098
  refine ⟨sym w, aux_lem_5282 w, ?_, main⟩
  have d0 := (aux_sym_741 (none, c₀)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ln (by simp)
  simp only [Function.comp_def, sl] at d0
  generalize fderiv ℂ (fun v => aux_sym_2832.co M (sym v) (none, c₀)) (aux_sym_1184 (T m)) w = D at d0
  refine aux_sym_1573.base.aux_sym_8220 (aux_sym_358 (T m)) (hT m).2 _ (D / aux_sym_2832.co M (T m) (none, c₀)) ((aux_lem_5282 w).submatrix _) fun i => ?_
  have a1 := (main ((none, i), (none, c₀)) n0).fun_mul d0
  rw [h2, zero_mul, zero_add, zero_smul, add_zero] at a1
  rw [← (((aux_sym_8407 g r).1 _ (hT m)).2.2.2 M (none, i)).2, div_mul_comm]
  refine HasDerivAt.deriv (a1.congr_of_eventuallyEq ?_)
  filter_upwards [ln.continuousAt.eventually_mem (U.op.mem_nhds (by simpa using v0)),
    d0.continuousAt.eventually_ne (by simpa using n0)] with s s1 s2
  have aux_sym_7098 : T m + s • sym w ∈ aux_sym_10858 g r := sl s ▸ s1
  rw [aux_sym_638, div_mul_cancel₀ _ s2, (((aux_sym_8407 g r).1 _ aux_sym_7098).2.2.2 M (none, i)).2]
  rfl

end aux_sym_2832.aux_sym_7288
