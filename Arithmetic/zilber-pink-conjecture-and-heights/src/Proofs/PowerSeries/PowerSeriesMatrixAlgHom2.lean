import Proofs.MvPolynomial.MvpolyPowerSeriesAlgHomIff
import Proofs.Matrix.MatrixDetFinrank26
import Proofs.MvPolynomial.MvpolyMatrixLinearMap18

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.Q
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.K Filter Topology
open aux_sym_7836 (AuxNs781 aux_sym_225 AuxNs34)
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ}

theorem of_complex_lem_828 {s : AuxStruct242} {E : aux_sym_2504 s D} {Z w} (h : aux_sym_5109 s E Z w) (c : ℂ) : aux_sym_5109 s E (c • Z) fun z => w (z * c) :=
  ⟨aux_sym_8712 h.1 c, (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually h.2).mono fun z a => by rwa [smul_smul]⟩
theorem exists_of_complex_lem_11 (ln : complexAnalyticNhdsDef_3) {s : AuxStruct242} {E : aux_sym_2504 s D} {Z y} (a : AuxNs30 s E 0 y) (h : ad s.H.L ℂ Z ^ 3 = 0) : ∃ w, aux_sym_5109 s E Z w :=
  ((ln D s E y a).2.2.2.2 Z h).1
theorem nhds_lem_7 (ln : complexAnalyticNhdsDef_3) {s : AuxStruct242} {E : aux_sym_2504 s D} {Z w y} (a : AuxNs30 s E 0 y) (h : aux_sym_5109 s E Z w) : (fun z => w z - y) =O[𝓝 0] fun z => z :=
  (((ln D s E y a).2.2.2.2 Z h.1).2 w h).2
theorem tendsto_nhds_lem_261 (ln : complexAnalyticNhdsDef_3) {s : AuxStruct242} {E : aux_sym_2504 s D} {Z w y} (a : AuxNs30 s E 0 y) (h : aux_sym_5109 s E Z w) : Tendsto w (𝓝 0) (𝓝[D.X] y) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_sub_nhds_zero_iff.1 ((nhds_lem_7 ln a h).trans_tendsto tendsto_id),
    h.2.mono fun _ => And.left⟩
theorem complex_eventually_eq_zero_lem_2 (ln : complexAnalyticNhdsDef_3) (ho : AuxStruct23.complexContinuousNormDef_2) {s : AuxStruct242} {E : aux_sym_2504 s D} {Z w y} (a : AuxNs30 s E 0 y) (h : aux_sym_5109 s E Z w) :
    ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ D.X ∧ ∀ f, D.aux_sym_8435 f → (∀ᶠ z in 𝓝 (0 : ℂ), f (w z) = 0) → f (w z) = 0 := by
  obtain ⟨r, aux_sym_6612, k⟩ := Metric.eventually_nhds_iff_ball.1
    ((((ln D s E y a).2.2.2.2 Z h.1).2 w h).1.eventually_analyticAt.and h.2)
  refine eventually_of_mem (Metric.ball_mem_nhds 0 aux_sym_6612) fun z m => ⟨(k z m).2.1, fun f o b => ?_⟩
  obtain ⟨φ, c, e⟩ := ((ho D).2.1 f o).2.1
  exact (AnalyticOnNhd.congr Metric.isOpen_ball (g := fun z => f (w z)) (fun z m => (c _ ⟨_, (k z m).2.1, rfl⟩).comp_of_eq (k z m).1 rfl)
    fun z m =>
    (e _ (k z m).2.1).symm).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
      (Metric.mem_ball_self aux_sym_6612) b m
variable [Fact p.Prime] {e : aux_sym_6649 D C p}
theorem aux_eq_lem_1879 {i κ f y} (c : AuxNs6498.AuxStruct76 e.w C i y) : aux_decl_53 C e.v κ f y = e.v.ν (f y / C.θ 3 y i ^ κ) := by
  obtain ⟨-, l, q⟩ := aux_lem_9971 (C := C) e.v c.1
  rw [aux_decl_53, map_div₀, map_pow, (q.trans_le ((div_le_one (e.v.ν.pos c.2.1)).1 ((map_div₀ e.v.ν _ _).symm.trans_le
    ((e.aux_sym_3482 _).1 (c.2.2.1 l))))).antisymm (aux_le_lem_2832 e.v y i)]
theorem aux_lem_3976 {B : ℕ} {Z} (h : aux_sym_10453 e B Z) (a : e.w.V) : aux_sym_10453 e B (a.1 • Z) := ⟨aux_sym_8712 (s := e.toAuxStruct242) h.1 _, fun i =>
  (map_mul _ _ _).trans_le ((mul_le_of_le_one_left (e.v.ν.nonneg _) (aux_lem_14459 a)).trans (h.2 i))⟩
theorem complex_eq_lem_348 {B j : ℕ} {Z} (h : aux_sym_10453 e (B + j) Z) : ∃ Z₀, aux_sym_10453 e B Z₀ ∧ Z = (p : ℂ) ^ j • Z₀ :=
  ⟨((p : ℂ) ^ j)⁻¹ • Z, ⟨aux_sym_8712 (s := e.toAuxStruct242) h.1 _, fun i => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_pow, e.v.hp.2, inv_mul_le_iff₀' (pow_pos (inv_pos.2
      (Nat.cast_pos.2 aux_decl_168.pos)) j), ← pow_add]
    exact h.2 i⟩, (smul_inv_smul₀ (pow_ne_zero j (Nat.cast_ne_zero.2 aux_decl_168.ne_zero)) Z).symm⟩

theorem aux_decl_120 (ho : AuxStruct23.complexContinuousNormDef_2) : auxDef_4444 := fun red ln aux_sym_10648 aux_sym_4186 pos aux_sym_5695 li nb D C g aux_sym_10991 => by
  obtain ⟨c₁, h, red⟩ := red D C g aux_sym_10991
  obtain ⟨c₂, -, pos⟩ := pos D C g aux_sym_10991
  obtain ⟨c₃, -, aux_sym_5695⟩ := aux_sym_5695 D C g aux_sym_10991
  obtain ⟨c₄, -, li⟩ := li D C g aux_sym_10991
  obtain ⟨h_step_17870, -, nb⟩ := nb D C g aux_sym_10991
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_17870, by omega, fun p _ e o c M k Λ P Δ ρ U ev g y E U' aux_sym_6025 g' y' E' m r u a u' a' => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M k
  replace nb := (nb p e o (by omega) Λ P Δ).2 ρ
  obtain ⟨-, P₀, n0, a0⟩ := Δ.aux_sym_3947
  obtain ⟨i, f₀, cd, -⟩ := e.fld_1150.fn 3 Δ.c a0.1
  replace aux_sym_5695 := aux_sym_5695 p e o (by omega) M k P₀ Δ.c _ _ ((MvPowerSeries.map e.ι).comp Δ.F) m a0 i f₀ cd
  obtain ⟨-, e2, aux_sym_7858⟩ := aux_sym_4186 p e.toLoc Δ.m
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 aux_decl_168.pos
  have aux_sym_6612 := (inv_pos.2 p0).trans_le r
  have aux_sym_1718 : ∀ (v : MvPowerSeries (Fin Δ.m) e.w.V →ₐ[e.w.V] e.w.V) i,
      v.toRingHom.comp (MvPowerSeries.map e.ι) (.X i) = v (.X i) := fun v i => congrArg v (MvPowerSeries.map_X _ _)
  have aux_sym_9222 : ∀ κ f, AuxNs781 C e.v M κ f → ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, AuxNs1402 e.H e.μ Λ Z → aux_sym_10453 e B Z → AuxNs11 U g Z Q →
      aux_sym_8586 M k Q x F → aux_decl_53 C e.v κ f x ≤ p ^ (-A)) → ∀ U' aux_sym_6025 g' y' E', Δ.aux_sym_7508 ρ U' aux_sym_6025 g' → aux_sym_8586 M k U' y' E' →
        aux_decl_53 C e.v κ f y' ≤ ρ ^ (A / B) := fun κ f b A B aux_sym_9577 h U' aux_sym_6025 g' y' E' u' a' => by
    obtain ⟨G, hG⟩ := aux_sym_5695 κ f b
    have v : ∀ (w : MvPowerSeries (Fin Δ.m) e.w.V →ₐ[e.w.V] e.w.V) Q g x F, Δ.aux_sym_7508 ρ Q (w.toRingHom.comp
        (MvPowerSeries.map e.ι)) g → aux_sym_8586 M k Q x F → aux_decl_53 C e.v κ f x = e.v.ν (w G).1 := fun w Q g x F u a => by
      have := hG w Q _ x F (((red _ _).2 ((red _ _).2 n0.1).1).2.1 Q (.inl u.1)) u.2.2.2.2.2 a
      rw [aux_eq_lem_1879 this.1, this.2]
    obtain ⟨w, rfl⟩ := e2 ev u.2.1
    obtain ⟨w', rfl⟩ := e2 aux_sym_6025 u'.2.1
    refine (v w' _ _ _ _ u' a').trans_le (aux_sym_7858 G w w' A ρ B aux_sym_9577 ((pow_le_of_le_one (inv_pos.2 p0).le (r.trans u.2.2.2.1.le)
      aux_sym_9577.ne').trans r) u.2.2.2.1 (fun i => ((congrArg e.v.ν (sub_eq_add_neg _ _)).trans_le (e.v.aux_sym_2268 _ _)).trans (max_le
        (aux_sym_1718 w' i ▸ u'.2.2.1 i) ((e.v.ν.map_neg _).trans_le (aux_sym_1718 w i ▸ u.2.2.1 i)))) fun w'' d => ?_)
    obtain ⟨Z, Q, g'', l, s, q, n⟩ := ((nb U _ g u).2 r).2 B (w''.toRingHom.comp (MvPowerSeries.map e.ι)) aux_sym_9577
      (fun x => (congrArg w'' (MvPowerSeries.map_C _ _)).trans (w''.commutes _)) fun i => by rw [aux_sym_1718, aux_sym_1718]; exact d i
    obtain ⟨x, F, b⟩ := (p1 M k U y E m a).2.1 Q q.1.1 n.2.2.2.2.2.2.1
    exact (v w'' _ _ _ _ n b).symm.trans_le (h Z Q x F l s q b)
  have aux_sym_6886 := (p2 U g (nb U ev g u).1).1 M k y E a
  have aux_sym_5344 := fun i => ((ho D).2.1 _ ((C.base 3 three_pos dvd_rfl).1.aux_sym_5811 i).1).1
  have t1 : ∀ κ f, AuxNs781 C e.v M κ f → ∀ n : ℕ, (∀ Z w, AuxNs1402 e.H e.μ Λ Z → aux_sym_5109 e.toAuxStruct242 (g⁻¹ * E) Z w →
      (fun z => f (w z)) =O[𝓝 0] fun z : ℂ => ‖z‖ ^ n) → ∀ U' aux_sym_6025 g' y' E', Δ.aux_sym_7508 ρ U' aux_sym_6025 g' → aux_sym_8586 M k U' y' E' →
        aux_decl_53 C e.v κ f y' ≤ ρ ^ n := fun κ f b n h U' aux_sym_6025 g' y' E' u' a' => by
    have l := (Real.continuousAt_const_rpow aux_sym_6612.ne').tendsto.comp
      (((tendsto_natCast_div_add_atTop (1 : ℝ)).mul_const (n : ℝ)).comp (tendsto_add_atTop_nat 1))
    rw [one_mul, Real.rpow_natCast] at l
    refine ge_of_tendsto' l fun B => (aux_sym_9222 κ f b ((B + 1) * n : ℕ) (1 + (B + 1)) (by positivity) (fun Z Q x F l s q d => ?_)
      U' aux_sym_6025 g' y' E' u' a').trans_eq (congrArg (ρ ^ ·) (by simp only [Function.comp]; push_cast; ring))
    obtain ⟨Z, s₀, rfl⟩ := complex_eq_lem_348 s
    obtain ⟨w, t⟩ := exists_of_complex_lem_11 ln aux_sym_6886 s₀.1
    obtain ⟨i, ch, hS⟩ := li U g y E Z w m (nb U ev g u).1 a s₀ t
    obtain ⟨S, s1, s2⟩ := hS κ f b
    obtain ⟨v, aux_sym_6589⟩ := power_series_alg_hom_eq_lem_3 aux_sym_4186 e.toLoc B
    obtain ⟨S, rfl⟩ := PowerSeries.X_pow_dvd_iff.2 fun j (q : j < n) => Subtype.ext (coeff_eq_zero_of_complex_nhds_lem s1 (by
      simpa only [div_eq_mul_inv, mul_one, Function.comp_apply] using (h Z w (fun i z => l i (mul_ne_zero (pow_ne_zero _
        (Nat.cast_ne_zero.2 aux_decl_168.ne_zero)) z)) t).mul (((((aux_sym_5344 i y ch.1).tendsto.comp (tendsto_nhds_lem_261 ln aux_sym_6886 t)).pow κ).inv₀
          (pow_ne_zero κ ch.2.1)).isBigO_one ℝ)) j q)
    have := s2 v Q x F (aux_sym_6589 ▸ q) d
    rw [aux_eq_lem_1879 this.1, this.2, map_mul, map_pow, Real.rpow_neg p0.le, Real.rpow_natCast, ← inv_pow, ← e.v.hp.2, pow_mul,
      ← map_pow e.v.ν, ← aux_sym_6589, ← map_pow e.v.ν]
    exact (map_mul _ _ _).trans_le (mul_le_of_le_one_right (e.v.ν.nonneg _) (aux_lem_14459 (v S)))
  refine ⟨fun S cl h Z w l t => ?_, fun κ f b => ⟨fun n o => t1 κ f b n (fun Z w _ t => (o.comp_tendsto
    (tendsto_nhds_lem_261 ln aux_sym_6886 t)).trans ((nhds_lem_7 ln aux_sym_6886 t).norm_norm.pow n)) U' aux_sym_6025 g' y' E' u' a',
      fun A B aux_sym_9577 h => aux_sym_9222 κ f b A B aux_sym_9577 h U' aux_sym_6025 g' y' E' u' a'⟩⟩
  have aux_sym_4565 := (nb U' aux_sym_6025 g' u').1
  have aux_sym_5314 := (p2 U' g' aux_sym_4565).1 M k y' E' a'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  refine (complex_eventually_eq_zero_lem_2 ln ho aux_sym_5314 t).mono fun z q => by_contra fun n => ?_
  obtain ⟨κ, f, b, aux_sym_1305, f1⟩ := (aux_sym_10648 D C p e.v k₀ M wt m.1 m.2.1).2.2.1 S cl _ q.1 n
  obtain ⟨j, hj⟩ := le_of_complex_lem_36 e.toLoc Z (pow_pos (inv_pos.2 p0) 1)
  have s : aux_sym_10453 e 1 ((p : ℂ) ^ j • Z) := ⟨aux_sym_8712 t.1 _, hj⟩
  obtain ⟨i, ch, hS⟩ := li U' g' y' E' _ _ m aux_sym_4565 a' s (of_complex_lem_828 t _)
  obtain ⟨T, s1, s2⟩ := hS κ f b
  obtain rfl : T = 0 := aux_lem_19101 aux_sym_4186 fun v _ => by
    obtain ⟨Q, q⟩ := ((p2 U' g' aux_sym_4565).2 _ (aux_lem_3976 s (v .X))).1
    obtain ⟨_, _, n⟩ := ((nb U' aux_sym_6025 g' u').2 r).1 _ Q (aux_lem_3976 s (v .X)) q fun i z => (of_complex_lem_916 (of_complex_lem_916 l _) _ i z).2
    obtain ⟨x, F, d⟩ := (p1 M k U' y' E' m a').2.1 Q q.1.1 n.2.2.2.2.2.2.1
    have := s2 v Q x F q d
    exact Subtype.ext (e.v.ν.eq_zero.1 ((ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one aux_sym_6612.le u.2.2.2.1) fun j =>
      ((aux_eq_lem_1879 this.1).trans (congrArg _ this.2)).symm.trans_le (t1 κ f b j (fun Z w l t => (Asymptotics.isBigO_zero _ _).congr'
        ((h Z w l t).mono fun z m => (f1 _ m).symm) .rfl) Q _ _ x F n d)).antisymm (e.v.ν.nonneg _)))
  have aux_sym_3336 : (p : ℂ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.2 aux_decl_168.ne_zero)
  exact aux_sym_1305 (q.2 f b.1.1 (((((continuous_id.div_const ((p : ℂ) ^ j)).tendsto' 0 0 (zero_div _)).eventually
    ((aux_lem_17232 s1).2 (map_zero _))).and (((aux_sym_5344 i y' ch.1).tendsto.comp (tendsto_nhds_lem_261 ln aux_sym_5314 t)).eventually_ne ch.2.1)).mono
      fun z d => (div_eq_zero_iff.1 (by simpa only [id, div_mul_cancel₀ z aux_sym_3336, Function.comp_apply] using d.1)).resolve_right (pow_ne_zero κ d.2)))

theorem of_complex_lem_190 {B j : ℕ} {Z} {q : aux_sym_5046 e.s.N ℂ} (h : aux_sym_10453 e (B + j) Z) (a : Lie.AuxNs120 e.H.L q) (b : ∀ i i', e.v.ν (q i i') ≤ p ^ j) :
    aux_sym_10453 e B (q *ᵥ Z) := by
  obtain ⟨q', u⟩ := a.1.exists_right_inv
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 aux_decl_168.pos
  refine ⟨a.1.mul_left_eq_zero.1 (((SemiconjBy.pow_right (a.2 Z) 3).eq.symm.trans (by rw [h.1, mul_zero]))), fun i => ?_⟩
  obtain ⟨l, -, k⟩ := e.v.aux_sym_2268.finset_image_add_of_nonempty (fun l => q i l * Z l) ⟨i, Finset.mem_univ i⟩
  refine k.trans ((map_mul _ _ _).trans_le ((mul_le_mul (b i l) (h.2 l) (e.v.ν.nonneg _) (by positivity)).trans_eq ?_))
  rw [pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ p0.ne', one_pow, mul_one]
theorem aux_lem_13917 {B j : ℕ} {Z} (h : aux_sym_10453 e (B + j) Z) : aux_sym_10453 e B Z := ⟨h.1, fun i => (h.2 i).trans (pow_le_pow_of_le_one (by positivity)
  (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 aux_decl_168.pos)) (B.le_add_right j))⟩
theorem aux_sym_9255 : auxDef_9240 := fun red _ pr pos nb aux_sym_9748 hk D C g aux_sym_10991 => by
  obtain ⟨c₁, h, red⟩ := red D C g aux_sym_10991
  obtain ⟨c₂, -, pos⟩ := pos D C g aux_sym_10991
  obtain ⟨c₃, -, nb⟩ := nb D C g aux_sym_10991
  obtain ⟨c₄, -, aux_sym_9748⟩ := aux_sym_9748 D C g aux_sym_10991
  obtain ⟨h_step_17870, -, hk⟩ := hk D C g aux_sym_10991
  refine ⟨2 * D.n ^ 2 + (c₁ + c₂ + c₃ + c₄ + h_step_17870), by omega, fun p _ e o c M k k' Λ P P' Δ Δ' r j a A U U' A' v₁ v₂ v₃ h_step_5194
    g₁ g₂ g₃ g₄ y E y' E' m aux_sym_6612 hb u₁ aux_sym_2424 u₃ u₄ mv b a₁ a₄ κ f n F or => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace nb := nb p e o (by omega) Λ
  replace aux_sym_9748 := aux_sym_9748 p e o (by omega) M
  have p1' : (1 : ℝ) < p := Nat.one_lt_cast.2 aux_decl_168.one_lt
  have p0 := one_pos.trans p1'
  have r1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 aux_sym_6612
  have ρ : (p : ℝ)⁻¹ ≤ p ^ (-1 / r : ℝ) := (Real.rpow_neg_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le p1'.le (by
    rw [neg_div, neg_le_neg_iff]; exact div_le_self zero_le_one r1))
  have rr : ∀ {P A U : aux_sym_3628 e}, aux_sym_22 P A → aux_sym_22 P U → aux_sym_22 A U := fun a b => ((red _ _).2 ((red _ _).2 a).1).2.1 _ (.inl b)
  obtain ⟨x, G, a₂⟩ := (p1 M k A y E m a₁).2.1 U (rr u₁.1 aux_sym_2424.1) aux_sym_2424.2.2.2.2.2.2.1
  obtain ⟨x', G', a₃⟩ := (p1 M k' A' y' E' m a₄).2.1 U' (rr u₄.1 u₃.1) u₃.2.2.2.2.2.2.1
  obtain ⟨α, h_step_17806, h_step_17987, h_step_33222⟩ := (p1 M k' U' x' G' m a₃).2.2 j U k x G mv a₂
  obtain ⟨N, Ψ, aux_sym_3759, aux_sym_10678, aux_sym_11010, aux_sym_7854⟩ := pr D C p e.v j a M κ f _ m hb F ⟨α, h_step_17806⟩
  have l₂ := ((nb P Δ).2 _ U v₂ g₂ aux_sym_2424).1
  have l₃ := ((nb P' Δ').2 _ U' v₃ g₃ u₃).1
  have q := aux_sym_6424.aux_lem_31527 (aux_sym_6424.aux_lem_28887 (of_subring_complex_lem_8 aux_sym_2424.2.2.2.2.1)) (of_subring_complex_lem_8 u₃.2.2.2.2.1)
  have aux_sym_4537 : ∀ {k Q h x G}, aux_sym_10258 Q h → aux_sym_8586 M k Q x G → x ∈ D.X := fun l a => ((p2 _ _ l).1 M _ _ _ a).1
  have s := ((aux_sym_9748 k' Λ P' Δ' _ U' v₃ g₃ x' G' A' h_step_5194 g₄ y' E' m ρ u₃ a₃ u₄ a₄).2 _ Ψ aux_sym_11010).2 (n / r) (2 + j) (by omega)
    fun Z Q' z' F' l s t' d' => by
      have s' := of_complex_lem_190 s q.1 b
      obtain ⟨Q, t⟩ := ((p2 U g₂ l₂).2 _ (aux_lem_13917 (j := 1) s')).1
      obtain ⟨_, _, w⟩ := (((nb P Δ).2 _ U v₂ g₂ aux_sym_2424).2 ρ).1 _ Q (aux_lem_13917 (j := 1) s') t (aux_mem_lem_201 q.2 fun i z => (l i z).2)
      obtain ⟨z, F₀, d⟩ := (p1 M k U x G m a₂).2.1 Q t.1.1 w.2.2.2.2.2.2.1
      obtain ⟨γ, h_step_37974, δ, h_step_52365, rfl⟩ := hk p e o (by omega) M k' k U' U Q' Q g₃ g₂ x' G' x G _ α Z z' F' z F₀ m l₃ l₂ a₃ a₂ h_step_17806.1
        h_step_17987 h_step_33222 (aux_lem_13917 s) s' t' t d' d
      have := ((aux_sym_9748 k Λ P Δ _ A v₁ g₁ y E Q _ _ _ F₀ m ρ u₁ a₁ w d).2 κ f F).1 n or
      rw [← aux_eq_lem_2869, ← aux_eq_lem_2869, ← aux_lem_12298, ← aux_lem_12298, ← Real.rpow_mul_natCast p0.le] at this
      exact (((aux_sym_7854 z' (aux_sym_4537 (((p2 U' g₃ l₃).2 Z (aux_lem_13917 (j := 1 + j) (add_assoc 1 1 j ▸ s))).2 Q' t').1 d')).1 _
        (aux_lem_21163 aux_decl_168 h_step_17806 h_step_52365 h_step_37974)).1.trans this).trans_eq (congrArg _ (by ring))
  obtain ⟨β, h_step_39726, h_step_6302⟩ := (aux_sym_7854 y' (aux_sym_4537 ((nb P' Δ').2 _ A' h_step_5194 g₄ u₄).1 a₄)).2
  refine ⟨β, h_step_39726, le_of_pow_le_pow_left₀ aux_sym_3759.ne' (by positivity) ((h_step_6302.trans (mul_le_mul_of_nonneg_left s
    (by positivity))).trans ?_)⟩
  rw [← Real.rpow_mul p0.le, ← Real.rpow_natCast, ← Real.rpow_add p0, ← Real.rpow_mul_natCast p0.le]
  refine Real.rpow_le_rpow_of_exponent_le p1'.le ?_
  have w : (N * (2 + j : ℕ) : ℝ) ≤ p ^ ((2 * D.n ^ 2 + (c₁ + c₂ + c₃ + c₄ + h_step_17870)) * (j + 1)) := by
    exact_mod_cast (Nat.mul_le_mul aux_sym_10678 ((add_comm 2 j).trans_le (Nat.lt_pow_self (n := j + 1) aux_decl_168.one_lt))).trans
      ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right aux_decl_168.pos (by
        nlinarith [Nat.mul_le_mul_right (j + 1) (show 1 ≤ c₁ + c₂ + c₃ + c₄ + h_step_17870 by omega)])))
  have N2 : (0 : ℝ) < N := Nat.cast_pos.2 aux_sym_3759
  have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left n.cast_nonneg (by positivity)
    (mul_le_mul_of_nonneg_left w (by positivity : (0 : ℝ) ≤ r ^ 2))) N2.le
  rw [show (n : ℝ) / (r ^ 2 * (N * (2 + j : ℕ))) * N = -(-1 / r * (n / r / (2 + j : ℕ))) by field_simp] at this
  push_cast at this ⊢
  linarith

end aux_sym_6671.aux_sym_5162.Q
