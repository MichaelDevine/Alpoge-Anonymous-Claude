import Proofs.MvPolynomial.MvpolyPolyMatrix21
import Proofs.NumberField.NumberFieldMvpolyMatrix119
set_option autoImplicit false
noncomputable section
namespace AuxNs893.AuxNs643
open aux_sym_9078 aux_sym_9078.aux_sym_3096 Filter Topology MvPolynomial
open aux_sym_3620 (aux_sym_6058 aux_sym_8248 Le)
open AuxNs893.H (aux_sym_135)
variable {ι σ : Type}

theorem aux_sym_61 [Fintype σ] (Q : Set (ℂ → ℂ)) (h : ∀ φ ∈ Q, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ ∃ a ψ : σ → ℂ → ℂ,
    (∀ s, AnalyticAt ℂ (a s) 0 ∧ ψ s ∈ Q) ∧ ∀ᶠ t in 𝓝 (0 : ℂ), deriv φ t = ∑ s, a s t * ψ s t) :
    ∀ φ ∈ Q, ∀ᶠ t in 𝓝 (0 : ℂ), φ t = 0 := by
  have key : ∀ n : ℕ, ∀ φ ∈ Q, (n : ℕ∞) ≤ analyticOrderAt φ 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ => bot_le
    | succ n ih =>
      intro φ hφ
      obtain ⟨h1, h2, a, ψ, h3, h4⟩ := h φ hφ
      have a1 := h1.analyticOrderAt_deriv_add_one
      simp only [h2, sub_zero] at a1
      rw [← a1, Nat.cast_succ]
      gcongr
      choose G g1 g2 using fun s => (natCast_le_analyticOrderAt (h _ (h3 s).2).1).1 (ih _ (h3 s).2)
      refine (natCast_le_analyticOrderAt h1.deriv).2 ⟨fun t => ∑ s, a s t * G s t,
        Finset.analyticAt_fun_sum _ fun s _ => (h3 s).1.mul (g1 s), ?_⟩
      filter_upwards [h4, eventually_all.2 g2] with t t1 t2
      simp only [t1, t2, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  exact fun φ hφ => analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun n => key n φ hφ)

theorem deriv_aeval_of_mvpoly_lem_3 [Fintype ι] {y : ℂ → ι → ℂ} {w : ι → ℂ} {t : ℂ} (h : HasDerivAt y w t) (f : MvPolynomial ι ℤ) :
    HasDerivAt (fun s => aeval (y s) f) (aux_sym_3308 (y t) w f) t := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, aux_lem_13682]; exact hasDerivAt_const _ _
  | add p q hp hq => simp only [map_add, aux_lem_16951]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, aux_lem_28156, aeval_X, aux_lem_24532]
    exact (hp.fun_mul (hasDerivAt_pi.1 h j)).congr_deriv (by ring)
theorem aux_sym_4205 [Fintype ι] {y : ℂ → ι → ℂ} (h : AnalyticAt ℂ y 0) (f : MvPolynomial ι ℤ) :
    AnalyticAt ℂ (fun s => aeval (y s) f) 0 := Complex.analyticAt_iff_eventually_differentiableAt.2
  ((Complex.analyticAt_iff_eventually_differentiableAt.1 h).mono fun _ a => (deriv_aeval_of_mvpoly_lem_3 a.hasDerivAt f).differentiableAt)
theorem aux_lem_30114 {F : Type} [Field F] {X X' Z : ℕ} {z : ι → F} {I : σ → ι} {P} (h : AuxStruct76 X Z z I P) (l : X ≤ X') : AuxStruct76 X' Z z I P :=
  ⟨h.ind, fun j => (h.sz j).mono l, h.root, h.sep, h.free⟩
theorem aux_le_lem_441 {X : ℕ} (h : aux_sym_6058 X) : X + X * X ≤ aux_sym_8248 4 X := ((Le.aux_decl_256 le_rfl).add ((Le.aux_decl_256 (j := 2) le_rfl).mul (Le.aux_decl_256 le_rfl))) h
theorem aux_sym_6305 [Fintype ι] {k : aux_sym_2832.aux_sym_7288.AuxStruct297} (z : ι → k) (f : MvPolynomial ι ℤ) : aeval (aux_sym_135 z) f = ((aeval z f : k) : ℂ) :=
  (aeval_eq_of_mvpoly_ring_hom_lem_30 (v := z) (algebraMap k ℂ) f).1.symm

theorem aux_lem_15847 (aux_sym_838 : aux_sym_7320) (gen : aux_sym_8992) : mvpolyComplexDerivDef_2 := by
  intro ι _ k X Y z 𝒟 c st sz tan y aux_sym_3129 hy f hf aux_sym_1305
  have aux_sym_797 : X ≤ Y := (aux_sym_3620.aux_le_lem_8309 4 X).trans st.le
  have aux_sym_4699 := st.aux_sym_7269.mono aux_sym_797
  obtain ⟨ρ, n, J, I, P, -, ch, -⟩ := aux_sym_10633 (γ := Empty) st.aux_sym_472 (le_trans (by norm_num) st.aux_sym_7269)
    (aux_sym_797.trans (aux_sym_3620.aux_le_lem_8309 40 Y)) Empty.elim
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257, -⟩ := gen _ _ k (aux_sym_8248 5 Y) _ z _ P (aux_lem_30114 ch ((aux_le_lem_441 st.aux_sym_7269).trans (st.le.trans (aux_sym_3620.aux_le_lem_8309 5 Y))))
    (aux_sym_4699.aux_sym_8248 5) (st.card.trans (aux_sym_797.trans (aux_sym_3620.aux_le_lem_8309 5 Y))) (by rw [aux_sym_3620.aux_eq_lem_8616]; exact aux_sym_3620.aux_le_lem_2757 (by norm_num) Y)
  replace aux_sym_4257 := aux_sym_4257 𝒟 fun j => aux_sym_1492 _ (fun t r r1 r2 => ?_) (by
    rw [aeval_eq_of_mvpoly_lem_152]; exact tan _ (of_mvpoly_lem_49 ((ch.sz j).mono (aux_le_lem_441 st.aux_sym_7269)) _) (by rw [aeval_rename, ch.root]))
  · have aux_sym_7712 : AnalyticAt ℂ y 0 := Complex.analyticAt_iff_eventually_differentiableAt.2 (hy.mono fun _ a => a.differentiableAt)
    refine aux_sym_61 (σ := Unit) ((fun f s => aeval (y s) f) '' q) ?_ _ ⟨f, aux_sym_1492 f (hf.mono (aux_sym_3620.aux_le_lem_8309 5 Y)) aux_sym_1305, rfl⟩
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨aux_sym_4205 aux_sym_7712 f, by simp only [aux_sym_3129, aux_sym_6305, aux_sym_1323 f hf, ZeroMemClass.coe_zero], fun _ _ => c, _,
      fun _ => ⟨analyticAt_const, _, aux_sym_4257 f hf, rfl⟩, hy.mono fun t ht => ?_⟩
    rw [(deriv_aeval_of_mvpoly_lem_3 ht f).deriv, Fintype.sum_unique]
    simp only [aeval_eq_of_mvpoly_lem_152]
    simp only [aux_sym_3308, Finset.mul_sum, mul_assoc]
  rw [mvpoly_sum_eq_lem_14, map_sum]
  refine (norm_sum_le_of_le _ fun l _ => aux_sym_4958.mul (sz l) ((aux_sym_838 _ _ _ _ l).1
    (of_mvpoly_lem_49 ((ch.sz j).mono ((aux_le_lem_441 st.aux_sym_7269).trans st.le)) _)) t r r1 r2).trans ?_
  have a : ∀ j, Le j Y Y := fun _ => Le.aux_decl_256 le_rfl
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul (le_trans ?_ (pow_le_pow_right₀ one_le_two (((a 4).add ((a 3).add ((a 2).add (a 2)))) aux_sym_4699)))
    (pow_le_pow_right₀ r1 (((a 4).add (a 4)) aux_sym_4699)) (pow_nonneg (zero_le_one.trans r1) _) (pow_nonneg zero_le_two _)
  rw [pow_add, pow_add, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (st.card.trans aux_sym_797).trans Nat.lt_two_pow_self.le)
    (by clear * -; positivity)

theorem aux_lem_28362 [Fintype σ] (c0 : aux_sym_5475.AuxNs195) (P : MvPolynomial (Option σ) ℤ) (x : Option σ → ℂ) (h0 : aeval x P = 0)
    (h1 : aeval x (pderiv none P) ≠ 0) : ∃ η : (σ → ℂ) → ℂ, AnalyticAt ℂ η (x ∘ some) ∧ η (x ∘ some) = x none ∧
      (∀ᶠ w in 𝓝 (x ∘ some), aeval (fun o : Option σ => o.elim (η w) w) P = 0) ∧
      ∀ᶠ p in 𝓝 (x ∘ some, x none), aeval (fun o : Option σ => o.elim p.2 p.1) P = 0 → p.2 = η p.1 := by
  have e : ∀ (f : MvPolynomial (Option σ) ℤ) (x : Option σ → ℂ),
      aux_sym_5475.aux_sym_7206 ((U f).map (MvPolynomial.map (Int.castRingHom ℂ))) (x ∘ some) (x none) = aeval x f := fun f x => by
    rw [aeval_eval_eq_of_mvpoly_lem_57, aux_sym_5475.aux_sym_7206, Polynomial.map_map, Polynomial.eval_map]
    congr 1
    exact ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [aeval_eq_of_mvpoly_lem_140]
  obtain ⟨η, a1, a2, a3, aux_sym_6438⟩ := c0 σ ((U P).map (MvPolynomial.map (Int.castRingHom ℂ))) (x ∘ some) (x none) (by rwa [e])
    (by rwa [Polynomial.derivative_map, ← mvpoly_poly_eq_of_option_lem_3, e])
  exact ⟨η, a1, a2, a3.mono fun w h => (e P _).symm.trans h, aux_sym_6438.mono fun p h h' => h ((e P _).trans h')⟩

theorem aux_sym_9548 (c0 : aux_sym_5475.AuxNs195) (gen : aux_sym_8992) : auxDef_8815 := by
  intro γ ν _ _ k X Y κ x st v aux_sym_6589
  have aux_sym_797 : X ≤ Y := (aux_sym_3620.aux_le_lem_8309 4 X).trans st.le
  have aux_sym_4960 := (aux_le_lem_441 st.aux_sym_7269).trans st.le
  obtain ⟨ρ, n, J, I₀, P, Q, ch, aux_sym_8218⟩ := aux_sym_10633 st.aux_sym_472 (le_trans (by norm_num) st.aux_sym_7269) (aux_sym_797.trans (aux_sym_3620.aux_le_lem_8309 40 Y))
    (Sum.inl : γ → γ ⊕ ν)
  obtain ⟨q, aux_sym_1323, aux_sym_1492, -, aux_sym_9620⟩ := gen _ _ k Y _ _ _ P (aux_lem_30114 ch aux_sym_4960) (st.aux_sym_7269.mono aux_sym_797) (st.card.trans aux_sym_797)
    (aux_sym_3620.aux_le_lem_2757 (by norm_num) Y)
  rw [aux_iff_lem_1940] at aux_sym_6589
  obtain ⟨z, hz⟩ : ∃ z, z = Sum.elim κ x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Sum.elim (0 : γ → k) v := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = Sum.elim J (Sum.inl ∘ I₀) := ⟨_, rfl⟩
  rw [← hz] at ch aux_sym_8218 aux_sym_1323 aux_sym_1492 aux_sym_6589
  rw [← hw] at aux_sym_6589
  rw [← hI] at ch aux_sym_9620
  have aux_sym_4572 : ∀ {a : k}, a ≠ 0 → (a : ℂ) ≠ 0 := fun h e => h (ZeroMemClass.coe_eq_zero.1 e)
  choose η e1 e2 aux_sym_7858 _ using fun j => aux_lem_28362 c0 (P j) (aux_sym_135 (z ∘ aux_sym_8995 I j)) (by rw [aux_sym_6305, ch.root, ZeroMemClass.coe_zero])
    (by rw [aux_sym_6305]; exact aux_sym_4572 (ch.sep j))
  let l : ℂ → Fin ρ ⊕ Fin n → ℂ := fun t s => z (I s) + t * w (I s)
  have aux_sym_7933 : l 0 = fun s => (z (I s) : ℂ) := funext fun s => by simp [l]
  have la : AnalyticAt ℂ l 0 := analyticAt_pi_iff.2 fun s => analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have lt : Tendsto l (𝓝 0) (𝓝 fun s => (z (I s) : ℂ)) := aux_sym_7933 ▸ la.continuousAt.tendsto
  obtain ⟨y, hy⟩ : ∃ y : ℂ → γ ⊕ ν → ℂ, ∀ t j, y t j = η j (l t) := ⟨_, fun _ _ => rfl⟩
  have aux_sym_7712 : AnalyticAt ℂ y 0 := analyticAt_pi_iff.2 fun j => by
    simp only [hy]; exact (e1 j).comp_of_eq la aux_sym_7933
  have aux_sym_3129 : y 0 = aux_sym_135 z := funext fun j => by rw [hy, aux_sym_7933]; exact e2 j
  have r1 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, aeval (fun o : Option (Fin ρ ⊕ Fin n) => o.elim (y t j) (l t)) (P j) = 0 :=
    eventually_all.2 fun j => by
      simp only [hy]; exact lt.eventually (aux_sym_7858 j)
  have r2 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ s, y t (I s) = l t s := r1.mono fun t h s => by
    simpa [ch.free, sub_eq_zero] using h (I s)
  have aux_sym_1252 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, aeval (y t) (rename (aux_sym_8995 I j) (P j)) = 0 := (r1.and r2).mono fun t h j => by
    rw [aeval_rename, ← h.1 j]
    congr 2
    funext o
    cases o
    exacts [rfl, h.2 _]
  have pa : ∀ j, AnalyticAt ℂ (fun t => aeval (y t ∘ aux_sym_8995 I j) (pderiv none (P j))) 0 := fun j => by
    simpa only [aeval_rename] using aux_sym_4205 aux_sym_7712 (rename (aux_sym_8995 I j) (pderiv none (P j)))
  have p0 : ∀ j, aeval (y 0 ∘ aux_sym_8995 I j) (pderiv none (P j)) ≠ 0 := fun j => by
    rw [aux_sym_3129]; exact (aux_sym_6305 (z ∘ aux_sym_8995 I j) _).trans_ne (aux_sym_4572 (ch.sep j))
  have aux_sym_8663 := eventually_all.2 fun j => (pa j).continuousAt.eventually_ne (p0 j)
  have aux_sym_3958 : ∀ (a u : γ ⊕ ν → ℂ) j, aeval (a ∘ aux_sym_8995 I j) (pderiv none (P j)) ≠ 0 → aux_sym_3308 a u (rename (aux_sym_8995 I j) (P j)) = 0 →
      u j = ∑ s, u (I s) * aux_decl_24 a I P s j := fun a u j h1 h2 => by
    rw [mvpoly_aeval_eq_of_option_lem_3] at h2
    simp only [aux_decl_24, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
    exact eq_div_of_mul_eq h1 (eq_neg_of_add_eq_zero_left h2)
  have aux_sym_1726 : ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt y (fun j => ∑ s, w (I s) * aux_decl_24 (y t) I P s j) t := by
    filter_upwards [Complex.analyticAt_iff_eventually_differentiableAt.1 aux_sym_7712, r2.eventually_nhds, aux_sym_1252.eventually_nhds, aux_sym_8663]
      with t t1 t2 aux_sym_9222 aux_sym_8421
    obtain ⟨u, hu⟩ : ∃ u, HasDerivAt y u t := ⟨_, t1.hasDerivAt⟩
    have a1 : ∀ s, u (I s) = w (I s) := fun s => by
      have a2 : HasDerivAt (fun t => l t s) (w (I s)) t := (hasDerivAt_mul_const (w (I s) : ℂ)).const_add (z (I s) : ℂ)
      have a3 : (fun t => y t (I s)) =ᶠ[𝓝 t] fun t => l t s := t2.mono fun _ h => h s
      exact (hasDerivAt_pi.1 hu (I s)).unique (a2.congr_of_eventuallyEq a3)
    refine hu.congr_deriv (funext fun j => ?_)
    have aux_sym_6438 : (fun t => aeval (y t) (rename (aux_sym_8995 I j) (P j))) =ᶠ[𝓝 t] fun _ => 0 := aux_sym_9222.mono fun _ h => h j
    simpa only [a1] using aux_sym_3958 _ u j (aux_sym_8421 j) ((deriv_aeval_of_mvpoly_lem_3 hu _).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq aux_sym_6438))
  have aux_sym_9842 : ∀ f, aux_sym_10453 Y f → aeval z f = 0 → ∀ᶠ t in 𝓝 (0 : ℂ), aeval (y t) f = 0 := fun f s aux_sym_1305 => by
    refine aux_sym_61 (σ := Fin ρ ⊕ Fin n) ((fun f s => aeval (y s) f) '' q) ?_ _ ⟨f, aux_sym_1492 f s aux_sym_1305, rfl⟩
    rintro _ ⟨f, hf, rfl⟩
    choose f' g1 g2 using fun s => aux_sym_9620 s f hf
    refine ⟨aux_sym_4205 aux_sym_7712 f, by simp only [aux_sym_3129, aux_sym_6305, aux_sym_1323 f hf, ZeroMemClass.coe_zero],
      fun s t => w (I s) * (∏ j, aeval (y t ∘ aux_sym_8995 I j) (pderiv none (P j)))⁻¹, _, fun s => ⟨analyticAt_const.mul
        ((Finset.analyticAt_fun_prod _ fun j _ => pa j).inv (Finset.prod_ne_zero_iff.2 fun j _ => p0 j)), _, g1 s, rfl⟩,
      (aux_sym_1726.and aux_sym_8663).mono fun t ht => ?_⟩
    simp only [(deriv_aeval_of_mvpoly_lem_3 ht.1 f).deriv, fun s => g2 s ℂ (y t) ht.2, mul_assoc,
      inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.2 fun j _ => ht.2 j)]
    simp only [aux_sym_3308, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have aux_sym_6830 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ c, y t (.inl c) = κ c := eventually_all.2 fun c => by
    obtain ⟨θ, -, a2, -, aux_sym_6438⟩ := aux_lem_28362 c0 (Q c) (aux_sym_135 ((z ∘ Sum.inl) ∘ aux_sym_8995 I₀ c))
      (by rw [aux_sym_6305, aux_sym_8218.root, ZeroMemClass.coe_zero]) (by rw [aux_sym_6305]; exact aux_sym_4572 (aux_sym_8218.sep c))
    have aux_sym_6135 : Tendsto (fun t => y t (.inl c)) (𝓝 0) (𝓝 (y 0 (.inl c))) :=
      (analyticAt_pi_iff.1 aux_sym_7712 (.inl c)).continuousAt.tendsto
    rw [aux_sym_3129] at aux_sym_6135
    filter_upwards [(tendsto_const_nhds.prodMk_nhds aux_sym_6135).eventually aux_sym_6438, r2, aux_sym_9842 (rename (Sum.inl ∘ aux_sym_8995 I₀ c) (Q c))
      (of_mvpoly_lem_49 ((aux_sym_8218.sz c).mono aux_sym_4960) _) (by rw [aeval_rename]; exact aux_sym_8218.root c)] with t t1 t2 aux_sym_9222
    refine (t1 ?_).trans (a2.trans (by rw [hz]; rfl))
    rw [← aux_sym_9222, aeval_rename]
    congr 2
    funext o
    cases o with
    | none => rfl
    | some s =>
      have := t2 (.inr s)
      simp only [l, hI, hw, Sum.elim_inr, Function.comp_apply, Sum.elim_inl, Pi.zero_apply, ZeroMemClass.coe_zero,
        mul_zero, add_zero] at this
      exact this.symm
  refine ⟨fun t i => y t (.inr i), analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 aux_sym_7712 _,
    funext fun i => by simp only [aux_sym_3129, hz]; rfl, hasDerivAt_pi.2 fun i => (hasDerivAt_pi.1 aux_sym_1726.self_of_nhds _).congr_deriv ?_,
    fun f s aux_sym_1305 => ?_⟩
  · refine (aux_sym_3958 (y 0) (aux_sym_135 w) _ (p0 _) ?_).symm.trans (by rw [hw]; rfl)
    rw [aux_sym_3129]
    refine (aeval_eq_of_mvpoly_ring_hom_lem_30 (algebraMap k ℂ) _).2.symm.trans ?_
    rw [aux_sym_6589 _ (of_mvpoly_lem_49 ((ch.sz _).mono (aux_le_lem_441 st.aux_sym_7269)) _) (by rw [aeval_rename, ch.root]), map_zero]
  · rw [show Sum.elim (aux_sym_135 κ) (aux_sym_135 x) = aux_sym_135 z from funext (by rw [hz]; rintro (_ | _) <;> rfl), aux_sym_6305] at aux_sym_1305
    filter_upwards [aux_sym_9842 f s (ZeroMemClass.coe_eq_zero.1 aux_sym_1305), aux_sym_6830] with t t1 t2
    rw [← t1]
    congr 2
    funext j
    rcases j with c | i
    exacts [(t2 c).symm, rfl]

end AuxNs893.AuxNs643
