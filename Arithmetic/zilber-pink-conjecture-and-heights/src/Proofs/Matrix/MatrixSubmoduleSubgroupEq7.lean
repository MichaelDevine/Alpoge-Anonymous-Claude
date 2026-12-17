import Proofs.Matrix.MatrixIdealRingHom11
import Proofs.Matrix.MatrixDetLocalization

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_3159
open Matrix MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv finrankDef_2 aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79 auxDef_501 auxDef_8790 AuxStruct76 aux_sym_5701 aux_sym_3254 AuxNs235 auxDef_9)
open Filter Topology
variable {D : AuxStruct54} {C : D.AuxNs171} {T T' : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {m' : T'.aux_sym_6412} {M r p : ℕ} {Δ : Subgroup T.G} {x : T.X} {y : T'.X} {t : ℂˣ}
  {V : ValuationSubring ℂ}

theorem eq_of_complex_lem_887 (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem aux_sym_8097 (aux_sym_9439 : auxDef_13342) (C : D.AuxNs171) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) : ∃ (T : aux_sym_6157) (o : AuxNs895 T D) (m : T.aux_sym_6412), Is o 1 C M m :=
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  let ⟨T, o, h⟩ := aux_sym_9439 D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => M) one_pos fun _ =>
    ⟨⟨1, one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by simp only [one_apply]; split_ifs <;> simp⟩, M0, aux_sym_7414⟩
  ⟨T, o, h 0⟩
theorem aux_sym_2097 (lv : F.aux_sym_3085) (is : Is o 1 C M m) (g : AuxStruct114 o (aux_sym_9512 D r M) Δ) : m.Γ ≤ Δ := fun a h => (g a).2 (by
  have e : ∀ a ∈ m.Γ, ∃ γ ∈ D.aux_sym_5807 M, o.mat a = aux_sym_3395 γ.1 := fun a h => by simpa using (is.aux_sym_5807 a).1 h
  obtain ⟨γ, k, e1⟩ := e a h
  obtain ⟨γ', -, e2⟩ := e _ (inv_mem h)
  obtain ⟨d, -, h1, β, h2, h3, h4, -⟩ := (o.inj.2 _).1 ⟨a, rfl⟩
  obtain rfl : β = o.mat a⁻¹ := left_inv_eq_right_inv h3 (by rw [← map_mul, mul_inv_cancel, map_one])
  choose A hA using (((lv D M).1 γ).1 k).2
  refine ⟨⟨0, one_pos, h1, _, h2, h3, h4, fun i j => by simp [e1, e2]⟩, 0, of A, Matrix.ext fun i j => ?_⟩
  simpa [e1, one_apply] using congrArg (Int.cast : ℤ → ℚ) (hA i j))
theorem mem_of_prime_lem_49 (aux_sym_5387 : coprimeDef_26) {S} (al : AuxNs6498.auxDef_8567 S) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (is : Is o 1 (S.C D) M m) (hr : r.Prime) :
    aux_sym_298 fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, aux_sym_10430 D D (r ^ j) (o.mat η)) → aux_sym_7328 m v.V Δ := by
  obtain ⟨N, aux_sym_3759, h⟩ := al D D
  refine of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 (aux_lem_27277 (aux_sym_5387 _ _ _ _ o m M0 aux_sym_7414 is)) (aux_mem_lem_733 D.n hr.pos)) (aux_lem_3875 aux_sym_3759)) fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a (h p hp c v).2.1 _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)
theorem aux_lem_19572 (M0 : 0 < M) (is : Is o 1 C M m) (i) : D.aux_sym_8435 fun y => T.ev (o.sec y) (m.z i) := ((o.aux_sym_4243 M 1 _ M0).2
  ⟨1, 1, fun _ => m.z i, fun _ => ⟨m.aux_sym_7014 i, fun a γ h e => m.aux_sym_961 i a ((is.aux_sym_5807 a).2 ⟨γ, h, by simpa using e⟩)⟩, by simp⟩).1.1
variable (L : aux_sym_8736 T T')
theorem aux_sym_363 (ry : m'.AuxNs243 aux_sym_4014 y) (aux_sym_10513 : m.AuxNs243 aux_sym_4014 x) (h : ∀ t : ℂˣ, ∃ u : ℂˣ, x = u • L.l (t • y)) :
    ∃ (s t : ℂˣ) (a : _), m'.AuxNs243 aux_sym_4014 (s • y) ∧ t.1 = L.s a (s • y) ∧ x = t • L.l (s • y) := by
  obtain ⟨a, a0⟩ := L.aux_sym_5928 y
  obtain ⟨i, i0⟩ := aux_sym_1398 m x
  have w := L.ev.2 a 1 _ (m.aux_sym_7014 i)
  have g : T'.ev y (L.lam a (m.z i)) ≠ 0 := by
    obtain ⟨u, rfl⟩ := h 1
    rw [aux_sym_4673, one_smul] at i0
    exact w.2 y ▸ mul_ne_zero (pow_ne_zero _ a0) (right_ne_zero_of_mul i0)
  have aux_sym_3389 := Nat.mul_pos L.ev.1 one_pos
  obtain ⟨s, e⟩ := IsAlgClosed.exists_pow_nat_eq (T.ev x (m.z i) / T'.ev y (L.lam a (m.z i))) aux_sym_3389
  have s1 : s ∈ aux_sym_4014 := mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 (e ▸ div_mem (aux_sym_10513 i) (aux_sym_138 ry _))).of_pow aux_sym_3389)
  lift s to ℂˣ using (ne_zero_pow aux_sym_3389.ne' (e ▸ div_ne_zero i0 g)).isUnit
  obtain ⟨u, rfl⟩ := h s
  refine ⟨s, u, a, fun k => aux_sym_4673 s y k ▸ mul_mem s1 (ry k), mul_right_cancel₀ (right_ne_zero_of_mul (aux_sym_4673 u _ i ▸ i0)) ?_, rfl⟩
  rw [← aux_sym_4673, ← pow_one (L.s a _), ← w.2, show T'.ev (s • y) _ = _ from w.1 s y, e, div_mul_cancel₀ _ g]
theorem aux_sym_197 (u0 : aux_sym_7338) (G : AuxStruct77 m' V p) {I₁ τ} (c : auxDef_1495 m' V y I₁ τ) {a} (e : t.1 = L.s a y) (I : aux_sym_6119 m) {κ : ℂˣ} (hx : t • L.l y = κ • x)
    {W : Submodule ℂ (Fin (T.n + 1) → ℂ)} (hW : ∀ k, (fun b => coeff (.single k 1) (τ (L.lam a (m.z (I b))))) ∈ W) :
    (fun b => T.ev x (m.z (I b))) ∈ W ∧ ∀ (γ : ℂ → T'.X) (β : ℂ → T.X), γ 0 = y → β 0 = x →
      (∀ j f, T'.aux_sym_235 j f → DifferentiableAt ℂ (fun s => T'.ev (γ s) f) 0) → (∀ i, DifferentiableAt ℂ (fun s => T.ev (β s) (m.z i)) 0) →
      (∀ᶠ s in 𝓝 0, ∃ u : ℂˣ, L.l (γ s) = u • β s) → (fun b => deriv (fun s => T.ev (β s) (m.z (I b))) 0) ∈ W := by
  have k : ∀ γ : ℂ → T'.X, γ 0 = y → (∀ j f, T'.aux_sym_235 j f → DifferentiableAt ℂ (fun s => T'.ev (γ s) f) 0) →
      (fun b => deriv (fun s => T'.ev (γ s) (L.lam a (m.z (I b)))) 0) ∈ W := fun γ g d => by
    convert W.sum_mem fun k (_ : k ∈ Finset.univ) => W.smul_mem (deriv (fun s => T'.ev (γ s) (m'.z (I₁ k))) 0) (hW k) using 2 with b
    simp only [aux_decl_266 u0 G c g d (L.lam a _), Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have w := fun i => L.ev.2 a 1 _ (m.aux_sym_7014 i)
  have v : ∀ i, T'.ev y (L.lam a (m.z i)) = κ * T.ev x (m.z i) := fun i => by rw [aux_eq_lem_8344 L e, hx, aux_sym_4673]
  have d : ∀ j f, T'.aux_sym_235 j f → HasDerivAt (fun s => T'.ev (Units.mk0 _ (Complex.exp_ne_zero s) • y) f) (j * T'.ev y f) 0 := fun j f h => by
    simpa [show ∀ s, T'.ev (s • y) f = _ from (h · y)] using ((Complex.hasDerivAt_exp 0).fun_pow j).mul_const (T'.ev y f)
  have r : (fun b => T.ev x (m.z (I b))) ∈ W := (W.smul_mem_iff (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.mul_pos L.ev.1 one_pos).ne') κ.ne_zero)).1 (by
    convert k _ (by simp) fun j f h => (d j f h).differentiableAt using 2 with b
    rw [(d _ _ (w _).1).deriv, v, ← mul_assoc]; rfl)
  refine ⟨r, fun γ β g g' d d' ev => ?_⟩
  obtain ⟨i, i0⟩ := aux_sym_1398 m x
  refine (W.smul_mem_iff (mul_ne_zero κ.ne_zero i0)).1 ?_
  convert W.add_mem (W.smul_mem (T.ev x (m.z i)) (k γ g d)) (W.smul_mem (κ * deriv (fun s => T.ev (β s) (m.z i)) 0 -
    deriv (fun s => T'.ev (γ s) (L.lam a (m.z i))) 0) r) using 1
  funext b
  have := EventuallyEq.deriv_eq (f := fun s => T'.ev (γ s) (L.lam a (m.z i)) * T.ev (β s) (m.z (I b)))
    (f₁ := fun s => T'.ev (γ s) (L.lam a (m.z (I b))) * T.ev (β s) (m.z i)) (ev.mono fun s ⟨u, h⟩ => by simp only [(w _).2, h, aux_sym_4673]; ring)
  rw [deriv_fun_mul (d _ _ (w _).1) (d' _), deriv_fun_mul (d _ _ (w _).1) (d' _), g, g', v, v] at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -this

theorem aux_sym_6972 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (aux_sym_6407 : N.auxDef_13518) (lv : F.aux_sym_3085) (tm : aux_sym_7922.auxDef_3080) (aux_sym_7513 : idealRingHomDef_3) : auxDef_2775 := by
  intro aux_sym_9439 aux_sym_3437 aux_sym_1704 _ u0 sub inj aux_sym_676 cp aux_sym_9438 aux_sym_5084 aux_sym_8217 aux_sym_9828 aux_sym_10823 aux_sym_5037 aux_sym_2103 aux_sym_1168 aux_sym_2311 aux_sym_5283 ext aux_sym_6455 aux_sym_5387 S al D c 𝔱 M T o m aux_sym_8675 M0 aux_sym_7414 is
  have := (aux_sym_1168 D c 𝔱 aux_sym_8675).2.1.to_subtype
  refine of_prime_lem_42 (aux_lem_25320 (R := fun (U : {U | finrankDef_2 c 𝔱 U}) r _ => submoduleComplexCoeffDef (S.C D) c o m M r U.1) fun ⟨U, rk⟩ => ?_) fun r _ _ a U k => a ⟨U, k⟩
  obtain ⟨D₁, h_step_7904, φ, z, l⟩ := aux_sym_5283 D c 𝔱 U aux_sym_8675 rk
  obtain ⟨T₁, o₁, m₁, h_step_39053⟩ := aux_sym_8097 aux_sym_9439 (S.C D₁) three_pos dvd_rfl
  obtain ⟨ρ⟩ := aux_sym_676 _ _ l.one.1
  obtain ⟨T', m', e, L, can, lp, aux_sym_5811⟩ := aux_sym_6455 _ _ _ _ o m M0 aux_sym_7414 is _ _ _ _ o₁ m₁ three_pos dvd_rfl h_step_39053 _ z l.aux_sym_4565.1
  refine of_prime_lem_42 (aux_lem_18178 (aux_sym_5037 _ _ ρ _ _ _ o₁ m₁ l.one.1 three_pos dvd_rfl h_step_39053) (aux_lem_3875 three_pos)) fun r _ hr ⟨den, aux_sym_1252⟩ x aux_sym_3843 aux_sym_10513 I => ?_
  have c1 : c = aux_sym_4062 (φ.map Int.cast) *ᵥ D₁.y₀ + z := aux_sym_6928 (φ := φ) ▸ l.pt.1
  obtain ⟨y, a, t₀, ry, aux_sym_10818, e1, e2⟩ : ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.AuxNs243 aux_sym_4014 y ∧ o₁.pr (e.x y) = D₁.y₀ ∧ t.1 = L.s a y ∧ x = t • L.l y := by
    obtain ⟨x₁, p1, r1⟩ := (aux_sym_2103 _ _ _ _ o₁ m₁ three_pos dvd_rfl h_step_39053).1 _ (aux_sym_1168 _ _ _ l.one.1.1).1
    obtain ⟨y, rfl⟩ := e.x.surjective x₁
    obtain ⟨s, t, a, h1, h2, h3⟩ := aux_sym_363 L (m' := m') (y := y) (fun i => by rw [e.aux_sym_5355.1, (e.act y).2.2]; exact r1 _) aux_sym_10513 fun t =>
      (o.im.2 _ _).1 (by rw [lp, (e.act y).1, eq_of_complex_lem_887, p1, aux_sym_3843, c1])
    exact ⟨_, a, t, h1, by rw [(e.act y).1, eq_of_complex_lem_887, p1], h2, h3⟩
  obtain ⟨p₀, V₀, G₀, P₀⟩ := exists_of_complex_lem_35 (aux_sym_3437 T' m' can) ((aux_sym_1704 T' m' m').2 y ry)
  obtain ⟨I₁, τ₁, c₀⟩ := (inj _ _ _ _ G₀ y).1 P₀
  refine ⟨Set.range fun k b => coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), Set.finite_range _,
    by rintro _ ⟨k, rfl⟩ b; exact (aux_sym_9438 _ _ _ _ G₀ y I₁ τ₁ c₀).1 ry _ _, ?_, ?_⟩
  · obtain ⟨κ, h⟩ := (o.im.2 _ _).1 ((o.sc c aux_sym_8675.1.1).1.trans aux_sym_3843.symm)
    obtain ⟨aux_sym_3055, aux_sym_2416⟩ := aux_sym_197 L u0 G₀ c₀ e1 I (e2.symm.trans h) fun k => Submodule.subset_span (Set.mem_range_self k)
    rintro _ (rfl | ⟨w, a, aux_sym_6643, k, rfl⟩)
    · exact aux_sym_3055
    obtain ⟨w₁, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := complex_deriv_eq_lem ch aux_sym_1524 aux_sym_6407 l a aux_sym_6643 k
    obtain ⟨κ', h'⟩ := (o₁.im.2 _ _).1 ((o₁.sc _ l.one.1.1.1.1).1.trans aux_sym_10818.symm)
    refine aux_sym_2416 (fun s => κ' • e.x.symm (o₁.sec (w₁ s))) (fun s => o.sec (w s)) (e.x.injective (by rw [(e.act _).1, e.x.apply_symm_apply, aux_sym_3389, h']))
      (congrArg _ aux_sym_6643) (fun j f d => ?_) (fun i => complex_deriv_of_dist_lem_3 (aux_lem_19572 M0 is i) a.2.1 (aux_lem_11520 a)) ?_
    · simp only [show ∀ y, T'.ev (κ' • y) f = _ from d κ']
      exact (aux_sym_6691 _ (aux_sym_5811 j f d)).const_mul _
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s u
      exact (o.im.2 _ _).1 (by rw [lp, (e.act _).1, eq_of_complex_lem_887, e.x.apply_symm_apply, (o₁.sc _ (aux_sym_8407 s u).1).1, (o.sc _ (a.2.1 s u)).1, aux_sym_6928, (aux_sym_8407 s u).2])
  obtain ⟨A, aux_sym_966, aux_sym_5055⟩ := m'.aux_lem_22754 fun q : Fin L.N × m.κ => L.lam q.1 (m.z q.2)
  obtain ⟨u, u1, aux_sym_8753⟩ := c₀.2.1
  obtain ⟨Δ₁, -, g₁, -⟩ := (aux_sym_2311 _ _ _ _ o₁ m₁ three_pos dvd_rfl h_step_39053).1 r 3 ⊤
  obtain ⟨𝒮, fin, ex⟩ := ext _ _ _ _ _ _ _ _ r M l hr (fun t => aux_sym_1252 t.dvd) M0
  refine of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 (aux_lem_18178 (aux_lem_27277 (aux_sym_2103 _ _ _ _ o m M0 aux_sym_7414 is).2) (aux_lem_18178 (aux_lem_13102 (aux_sym_3437 T₁ m₁ o₁.can.1)) (aux_lem_13102 (aux_sym_3437 T' m' can))))
    (aux_lem_18178 (aux_lem_13102 (aux_sym_9828 T T' m m' L).1) (aux_lem_18178 (aux_lem_13102 (cp _ _ ρ _ _ _ o₁ m₁ l.one.1 three_pos dvd_rfl h_step_39053)) (aux_lem_13102 ((aux_sym_1704 T m m).2 x aux_sym_10513)))))
    (aux_lem_18178 (aux_lem_18178 (aux_lem_13102 ((aux_sym_1704 T' m' m').2 y ry)) (aux_lem_18178 (aux_eq_lem_12777 (aux_sym_138 ry (aux_sym_260 m' u I₁)) fun t => by simp [t] at aux_sym_8753)
      (aux_lem_3875 (Nat.pos_of_ne_zero (m'.op.2 A aux_sym_966.op))))) (aux_lem_18178 (mem_of_prime_lem_49 aux_sym_5387 al M0 aux_sym_7414 is hr) (aux_lem_18178 (mem_of_prime_lem_49 aux_sym_5387 al three_pos dvd_rfl h_step_39053 hr) den))))
    fun p v hp ⟨⟨⟨⟨G, aux_sym_1028, _⟩, G₁, G'⟩, ⟨b, q⟩, cp, aux_sym_703⟩, ⟨aux_sym_3715, aux_sym_10939, n⟩, K, K₁, den⟩ => ?_
  have aux_sym_6690 : ∀ a i y I τ, auxDef_1495 m' v.V y I τ → aux_sym_4592 v.V (τ (L.lam a (m.z i))) := fun a i y I τ c =>
    (aux_sym_7513 T' m' _ p G' A aux_sym_966.op aux_sym_966.le (tm T' m' _ p G' A ⟨aux_sym_966.op, aux_sym_966.le, aux_sym_966.aux_sym_2804⟩ n)).1 y I τ c _
      (m'.aux_sym_7997.2 ⟨aux_sym_5055 (a, i), (m'.aux_sym_7997.1 (b a _ (m.aux_le_lem_1756 bot_le (m.aux_mem_lem_1810 _ i)))).2⟩)
  obtain ⟨f1, f2, aux_sym_2616⟩ := aux_sym_10823 _ _ m₁ m' e _ p G₁ G'
  have aux_sym_4565 : ∀ y' ∈ D.aux_sym_179 U c, ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.aux_sym_3628 v.V y ∧ t.1 = L.s a y ∧ m.aux_sym_3628 v.V (t • L.l y) ∧ o.pr (t • L.l y) = y' := fun y' k => by
    obtain ⟨y', k', rfl⟩ := l.pt.2.le k
    obtain ⟨s, h⟩ := aux_sym_1588 (f2 cp) (e.x.symm (o₁.sec y'))
    obtain ⟨a, t, h1, h2⟩ := q _ h
    exact ⟨_, a, t, h, h1, h2, by rw [eq_of_complex_lem_887, lp, (e.act _).1, eq_of_complex_lem_887, e.x.apply_symm_apply, (o₁.sc _ k').1, aux_sym_6928]⟩
  refine ⟨fun y' k => ?_, fun Δ j j' g f aux_sym_8407 f' aux_sym_6691 d d' h aux_sym_7754 => ?_⟩
  · obtain ⟨y, a, t, -, -, h, rfl⟩ := aux_sym_4565 y' k
    exact (aux_sym_1028 _).2 ⟨1, by rwa [one_smul]⟩
  have c₁ : auxDef_1495 m' v.V y I₁ τ₁ := ⟨aux_sym_3715, ⟨u, u1, aux_sym_10939⟩, c₀.2.2⟩
  have fn : ∀ j, ∀ f ∈ m.B v.V ⊥, T.aux_sym_235 j f → (∀ y I τ, auxDef_1495 m v.V y I τ → aux_sym_4592 v.V (τ f)) → (∀ a, auxDef_2385 m' v.V (L.lam a f)) →
      (∀ y, m.aux_sym_3628 v.V y → o.pr y ∈ D.aux_sym_179 U c → v.V.valuation (T.ev y f) < 1) ∧ ∀ τ, auxDef_1495 m v.V x I τ → ∀ ξ ∈ Set.range fun k b =>
        coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), v.V.valuation (∑ b, coeff (.single b 1) (τ f) * ξ b) < 1 := fun j f aux_sym_8407 d h aux_sym_1545 =>
    ⟨fun y' P k => by
      obtain ⟨y, a, t, h1, h2, h3, h4⟩ := aux_sym_4565 _ k
      obtain ⟨s, rfl⟩ := (o.im.2 _ _).1 h4
      rw [aux_eq_lem_9302 d (aux_lem_21797 h3 P), ← aux_eq_lem_8344 L h2]
      exact (aux_sym_8217 T' m' _ p G').1 _ (b a f aux_sym_8407) (aux_sym_1545 a) y h1, by
      rintro τ c _ ⟨k, rfl⟩
      obtain ⟨w, W⟩ := aux_sym_5084 T' m' _ p G' y I₁ τ₁ c₁
      rw [← (aux_sym_9828 T T' m m' L).2 _ p x I τ a y t₀ τ₁ G c e1 e2 c₀.2.2.1 f k]
      exact (W.2 _ (aux_lem_24426 L sub inj G q aux_sym_6690 d h a c₁)).2.1 (aux_sym_1545 a w W.1) _⟩
  let μ := o₁.mat.comp e.g.toMonoidHom
  refine (aux_sym_209 L sub inj G b q aux_sym_6690 aux_sym_8217 G' (Δ' := aux_sym_1951 o.mat μ (φ.map Int.cast) Δ) (K Δ fun η k => ((g η).1 k).1.1) aux_sym_703
    ((aux_sym_2616 Δ₁).1 (K₁ Δ₁ fun η k => ((g₁ η).1 k).1)) (fun a k => aux_sym_2097 lv h_step_39053 g₁ ((e.aux_sym_5355.2.1 a).1 k)) aux_sym_3715 ((aux_sym_2616 Δ₁).2 y (den Δ₁ _ g₁ aux_sym_10818 ((f1 y).1 aux_sym_3715)))
    (f2 cp) ry (aux_sym_204 (fin.preimage (f := μ) (o₁.inj.1.comp e.g.injective).injOn) fun η k => ?_) (fun η' ⟨η, k, w⟩ => ⟨η, k, fun t => (o.im.2 _ _).1 ?_⟩)
    aux_sym_8407 aux_sym_6691 d d' h aux_sym_7754).elim (fun n => ⟨f, .inl rfl, fn j f aux_sym_8407 d (fun y I τ c => (h y I τ c).1) n⟩)
    fun n => ⟨f', .inr rfl, fn j' f' aux_sym_6691 d' (fun y I τ c => (h y I τ c).2) n⟩
  · obtain ⟨t, t1, t2, α, a1, a2⟩ := ex _ ((g₁ _).1 k)
    obtain ⟨t, rfl⟩ := (o₁.inj.2 t).2 ⟨_, t2.1.choose_spec⟩
    obtain ⟨t, rfl⟩ := e.g.surjective t
    obtain ⟨α, rfl⟩ := (o.inj.2 α).2 ⟨_, a1.1.1.choose_spec⟩
    refine ⟨t, t1, (g₁ _).2 t2, α, (g _).2 a1, ?_⟩
    replace a2 : o.mat α * φ.map (Int.cast : ℤ → ℚ) * μ t = φ.map (Int.cast : ℤ → ℚ) * μ η := a2
    rw [map_mul, ← Matrix.mul_assoc, ← a2, Matrix.mul_assoc _ (μ t), ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  · rw [lp, (e.act _).1, eq_of_complex_lem_887, (e.act _).2.1, o.eqv, o₁.eqv, aux_sym_3843, aux_sym_10818, c1]
    show aux_sym_4062 _ *ᵥ _ = _ *ᵥ aux_sym_4062 (μ η') *ᵥ _ + _
    rw [mulVec_add, aux_eq_lem_15992 l ((g η).1 k).2.2, mulVec_mulVec, mulVec_mulVec, ← aux_sym_6671.L.aux_eq_lem_15563, ← aux_sym_6671.L.aux_eq_lem_15563, w]

end aux_sym_6671.aux_sym_3000.aux_sym_3159
