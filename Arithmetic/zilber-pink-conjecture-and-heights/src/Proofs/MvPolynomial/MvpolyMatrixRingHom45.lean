import Proofs.MvPolynomial.MvpolyMatrixRingHom41
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.MvPolynomial.MvpolyMatrixDet206
import Proofs.MvPolynomial.MvpolyComplexEval10
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix Filter Topology W.AuxNs3346 aux_sym_7188.A
open MvPolynomial (eval X aeval)
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5808 aux_sym_1179 aux_sym_2528 aux_lem_15994 aux_sym_9136 aux_sym_5591 aux_sym_6119)
open W (aux_sym_1372 aux_sym_4831 auxDef_194 Int aux_decl_190 aux_sym_8415)
open aux_sym_10665 (aux_decl_156 aux_sym_364)
open aux_sym_7188 (aux_sym_283 aux_sym_1797)
open aux_sym_7188.K (AuxStruct245)
open H (aux_lt_lem_1105)
open aux_sym_6529.AuxNs5161 (aux_iff_lem_1079 aux_decl_416)
theorem aux_lem_12917 (aux_sym_10261 : aux_sym_4729.aux_sym_10314.auxDef_369) (aux_sym_3555 : aux_sym_4729.aux_sym_10314.auxDef_12687) (lw : aux_sym_4729.aux_sym_10314.auxDef_1590) (fl : aux_sym_9078.mvpolyIdealComplexDef_48) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_1028 : aux_sym_7188.complexDef_243) (mu : AuxNs1692) (aux_sym_1952 : AuxNs5039) (aux_sym_8874 : AuxNs6007) (fg : aux_sym_6529.auxDef_7921)
    (aux_sym_9439 : AuxNs6295) (bp : AuxNs858) (pr : compactDef_4) : AuxNs2979 := fun g => by
  obtain ⟨M₀, m0, lv⟩ := lw g
  obtain ⟨M₁, m1, mu⟩ := mu g
  obtain ⟨M₂, aux_sym_1112, aux_sym_8874⟩ := aux_sym_8874 g
  refine ⟨M₀ * M₁ * M₂, by positivity, fun M M0 aux_sym_3308 D r τ B q p b 𝒥 Γ Y d aux_sym_3389 p0 s h aux_sym_5344 aux_sym_9404 L sp => ?_⟩
  have n0 : 0 < 3 * d := mul_pos three_pos sp.1
  have d0 := dvd_of_mul_right_dvd aux_sym_3308
  replace aux_sym_8874 := aux_sym_8874 M M0 (dvd_of_mul_left_dvd aux_sym_3308) D r τ B q
  obtain ⟨h_step_43110, L₀⟩ := lv M M0 (dvd_of_mul_right_dvd d0)
  obtain ⟨𝒯, L'⟩ := lv _ (mul_pos M0 n0) ((dvd_of_mul_right_dvd d0).mul_right _)
  obtain ⟨-, -, _, _, _, -, -, -, -, -, aux_sym_8407⟩ := id L₀
  obtain ⟨-, -, _, _, _, -, -, -, -, -, aux_sym_6691⟩ := id L'
  obtain ⟨β, hβ⟩ := (aux_sym_1028 D).1
  obtain ⟨cd, c⟩ := aux_sym_7188.K.ex aux_sym_1028 hβ
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := aux_eq_lem_13806 aux_sym_1952 s h (N := 3 * (2 * (M * (3 * d)) ^ 2)) (by positivity)
  have L₂ := of_subgroup_lem_25 L L₁
  have mv : ∀ γ ∈ Γ ⊓ Γ₁, aux_sym_8306 D p b τ 𝒥 (M * (3 * d)) γ := fun γ a => (u γ a.2).elim fun δ e => aux_lem_28199 h aux_sym_5344 L' n0 aux_sym_9404 (L.1 a.1)
    (((aux_sym_9078.aux_lem_5356 g _ 𝒯 L').1 δ).1 ((mu _ (mul_pos M0 n0) ((dvd_of_mul_left_dvd d0).mul_right _)).2 δ fun i j =>
      (Int.natCast_dvd_natCast.2 (Dvd.intro_left 3 rfl)).trans (e.1 i j)))
    (fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro _ rfl)).trans (e.1 i j)) fun y m => e.2 y m.1
  have sz := fun x y => aux_lem_23367 h aux_sym_5344 L' n0 aux_sym_9404 (x := x) (y := y) L.1 (mul_comm d 3).dvd sp
  have aux_sym_5404 := fun k f (a : D.AuxStruct153 3 (p * k) f) => (aux_sym_8874 p b 𝒥 s h aux_sym_5344).2 _ 1 k f ⟨le_rfl, by simp⟩ (aux_iff_lem_1079.2 a)
  have aux_sym_5035 := fun y => aux_sym_5035 h aux_sym_5344 (y := y)
  have fn := fun k f γ y (v : aux_sym_8306 D p b τ 𝒥 (M * (3 * d)) γ) => v.aux_sym_262 h aux_sym_5344 (k := k) (f := f) (y := y) L.1
  have aux_sym_5716 : ∀ T ∈ 𝒯, ∀ ε > 0, ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖aux_sym_9136 (M * (3 * d)) (τ y)‖ ^ 4 ^ g ≤
      ‖eval (aux_sym_9136 (M * (3 * d)) (τ y)) (∏ i ∈ T, X i)‖ → ∃ y' ∈ K, ∃ γ ∈ Γ ⊓ Γ₁, y = aux_sym_47 γ y' := fun T t ε e0 => by
    obtain ⟨K₀, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_sym_9078.aux_lem_2930 g _ 𝒯 L' ε e0
    obtain ⟨ρ, aux_sym_9236⟩ := aux_sym_5555.exists_bound_of_continuousOn (f := aux_sym_344 M) (((((continuousOn_pi.2 fun i => (aux_sym_8407.aux_sym_5811 i).continuousOn :
      ContinuousOn (aux_sym_9136 M) (aux_sym_5808 g)).norm.pow 2).pow 2).mul (continuous_id.matrix_map Complex.continuous_im).matrix_det.continuousOn).mono aux_sym_5336)
    refine (compact_le_of_norm_lem h aux_sym_5344 bp pr s c p0 L₂ aux_sym_5404 ρ).imp fun K => And.imp_right (And.imp_right fun a y m l => a y m ?_)
    obtain ⟨δ, -, σ, o, e⟩ := aux_sym_3657 T t _ (aux_sym_1584 h m) (by simpa only [map_prod, MvPolynomial.eval_X, aux_sym_9078.aux_sym_4076] using l)
    rw [e, aux_eq_lem_9802 L₀ δ (aux_sym_5336 o)]
    exact (le_abs_self _).trans (aux_sym_9236 σ o)
  have hz : ∀ i, D.aux_sym_8435 fun y => aux_sym_9136 (M * (3 * d)) (τ y) i := fun i => of_complex_lem_496 h aux_sym_5344 (u := (aux_sym_9136 _ · i)) (aux_sym_6691.aux_sym_5811 i)
  have nz : ∀ y ∈ D.X, aux_sym_9136 (M * (3 * d)) (τ y) ≠ 0 := fun y m => (aux_sym_9078.aux_lem_5356 g _ 𝒯 L').2.2.2.1 _ (aux_sym_1584 h m)
  have aux_sym_6817 : ∀ y ∈ D.X, ∃ T ∈ 𝒯, eval (aux_sym_9136 (M * (3 * d)) (τ y)) (∏ i ∈ T, X i) ≠ 0 := fun y m => by
    simpa only [map_prod, MvPolynomial.eval_X] using aux_sym_6691.aux_sym_4076 _ (aux_sym_1584 h m)
  have hh : ∀ T ∈ 𝒯, (∏ i ∈ T, X i : MvPolynomial _ ℂ).IsHomogeneous (4 ^ g) := fun T t => by
    simpa [aux_sym_6691.card T t] using MvPolynomial.IsHomogeneous.prod T X (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X ℂ i
  have im := fun y m => (aux_sym_9078.aux_lem_19792 g _ 𝒯 L' _ _ _ _ _ (by rintro _ ⟨v, a, rfl⟩; exact aux_sym_1584 h (c.mem _ a).1)
    (aux_lem_7318 h c (fun i j => of_complex_lem_496 h aux_sym_5344 (u := (· i j)) (by unfold aux_sym_9078.matrixComplexDerivDef_4; simp only [of_apply]; fun_prop)) (y := y) m)).2
  have aux_sym_3644 : ∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous (2 * b * j) → aux_sym_4509 D (Γ ⊓ Γ₁) 1 (p * j) fun y =>
      𝒥 y ^ j * eval (aux_sym_9136 (M * (3 * d)) (τ y)) P := fun j P a => aux_iff_lem_1079.2 ⟨(aux_sym_8874 _ _ _ s h (aux_sym_2858 aux_sym_5344 j)).1 _ n0 P (mul_assoc 2 b j ▸ a),
    fun γ o y m => by
      obtain ⟨t, -, t1, t2⟩ := mv γ o y m
      beta_reduce
      rw [t1, AuxNs3009.aux_eq_lem_10476 a, pow_mul, pow_mul _ p, ← mul_assoc, ← mul_pow, t2, mul_pow, mul_assoc]⟩
  have it : ∀ k f, aux_sym_4509 D Γ 1 (p * k) f → Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) fun y => aux_sym_9136 (M * (3 * d)) (τ y) :=
    fun k f a => aux_decl_478 (up n0) aux_sym_5035 (by
      simp only [aux_eq_lem_15544]
      exact (fg D _ _ p _ (aux_sym_5955 D τ M b 𝒥) s L₂ p0 (fun i => by
        simpa only [mul_one, pow_one, map_pow, MvPolynomial.eval_X, aux_eq_lem_15544, aux_sym_5955] using aux_sym_3644 1 (X (up n0 i) ^ (2 * b * 1))
          (MvPolynomial.isHomogeneous_X_pow _ _)) aux_sym_5404).2 Γ Y k f L a)
  have ir := aux_sym_6529.AuxNs5161.aux_sym_4779 aux_sym_10256 D
  obtain ⟨Δ, hd⟩ := exists_of_mvpoly_complex_lem_3 aux_sym_9439 s ir L₂ (mul_pos two_pos aux_sym_3389) p0 hz (nz _ aux_sym_10665.P.aux_sym_4150) aux_sym_5035 aux_sym_3644
  intro z
  have aux_sym_10007 : ∀ {σ : Type} [Fintype σ] (w : σ → ℕ) (u : aux_sym_3583 D.n ℝ → σ → ℂ) (ι : _ → σ), (∀ y, u y ∘ ι = z y) → (∀ o, D.aux_sym_8435 (u · o)) →
      IsDomain (aux_sym_7723 D.X w u) ∧ ContinuousOn u D.X ∧ ∀ y ∈ D.X, AuxStruct76 D.X u ι y fun v => aux_sym_283 D β (cd y + v) := fun w u ι e a =>
    ⟨aux_lem_17630 (fun _ _ P P' _ _ o => ir _ _ (aux_sym_7188.K.eval_of_mvpoly_complex_lem_15 (RingHom.id ℂ) a P) (aux_sym_7188.K.eval_of_mvpoly_complex_lem_15 (RingHom.id ℂ) a P') fun y m =>
      (map_mul (eval (u y)) P P').symm.trans (o y m)) ⟨_, aux_sym_10665.P.aux_sym_4150⟩, continuousOn_pi.2 fun o => c.aux_decl_22 (a o), fun y m =>
      have o : cd y + 0 ∈ aux_sym_1797 D β := by simpa using (c.inv y m).1
      ⟨by simpa using (c.inv y m).2, ((continuous_const_add _).continuousAt.eventually_mem (c.op.mem_nhds o)).mono fun v q => (c.mem _ q).1,
        fun i => AnalyticAt.comp (f := (cd y + ·)) (c.aux_sym_5420 (a i) _ o) (analyticAt_const.add analyticAt_id), by
          simp only [e]; exact im y m⟩⟩
  refine ⟨fun y m => ?_, fun k f a => ⟨it k f a, ?_⟩⟩
  · obtain ⟨T, t, h0⟩ := aux_sym_6817 y m
    obtain ⟨_, aux_sym_1945, ch⟩ := aux_sym_10007 1 z id (fun _ => rfl) hz
    have aux_sym_874 : aux_sym_7730 D.X 1 z id (4 ^ g) (∏ i ∈ T, X i) := fun ε e0 => (aux_sym_5716 T t ε e0).imp fun K k => ⟨k.1, k.2.1, fun y m l =>
      let ⟨y', o, γ, g1, g2⟩ := k.2.2 y m l
      let ⟨σ, _, aux_sym_8244, _⟩ := mv γ g1 y' (k.1 o)
      ⟨y', o, σ, g2 ▸ aux_sym_8244.trans (eq_of_complex_lem_727 (w := 1) (u := z) (ι := id) (fun _ => rfl) σ y').symm⟩⟩
    rw [← AuxNs3009.mvpoly_complex_eq_zero_lem_5]
    refine complex_analytic_ne_zero_of_tendsto_lem aux_sym_1945 nz (hh T t) aux_sym_874 (aux_sym_84 (ι := id) (fun _ => rfl) aux_sym_1945 nz (hh T t) aux_sym_874 fl (by positivity) hd (fun T _ => aux_sym_7188.A.gen T)
      fun y m => ⟨_, ch y m⟩) m h0 (ch y m) fun x o e => ?_
    obtain ⟨γ, g1, rfl, g2⟩ := sz x y o m e
    have aux_sym_8244 := fun y => aux_sym_10665.P.aux_sym_9938 (y := y) (aux_decl_416 (L.1 g1))
    refine ⟨fun v => cd (aux_sym_47 γ v) - cd (aux_sym_47 γ x), tendsto_sub_nhds_zero_iff.2 (c.cc.comp
      (continuous_const.matrix_mulVec continuous_id).continuousOn aux_sym_8244 x o), fun v a => ?_⟩
    rw [add_sub_cancel, (c.inv _ (aux_sym_8244 v a)).2]
    exact (g2 v a).imp fun _ b => ⟨b.1, b.2.1⟩
  obtain ⟨T, t, h0⟩ := aux_sym_6817 _ aux_sym_10665.P.aux_sym_4150
  obtain ⟨u, e1, e2⟩ : ∃ u : aux_sym_3583 D.n ℝ → Option _ → ℂ, (fun y => f y / 𝒥 y ^ k) = (u · none) ∧ z = (u · ∘ some) :=
    ⟨fun y o => o.elim (f y / 𝒥 y ^ k) (z y), rfl, rfl⟩
  have aux_sym_7858 := fun y => (congrFun e2 y).symm
  obtain ⟨_, aux_sym_1945, ch⟩ := aux_sym_10007 (aux_sym_8840 (2 * b * k)) u some aux_sym_7858 fun o => o.rec (e1 ▸ aux_sym_10665.P.aux_lem_2751 (aux_iff_lem_1079.1 a).1.1 aux_sym_5344.aux_sym_5811.1 aux_sym_5035 k) fun i =>
    (funext fun y => congrFun (aux_sym_7858 y) i : (u · (some i)) = _) ▸ hz i
  have pi := eq_of_complex_lem_727 (w := aux_sym_8840 (2 * b * k)) (u := u) (ι := some) fun _ => rfl
  have mu : ∀ γ ∈ Γ, aux_sym_8306 D p b τ 𝒥 (M * (3 * d)) γ → ∀ y ∈ D.X, ∃ σ, u (aux_sym_47 γ y) = AuxNs30 (aux_sym_8840 (2 * b * k)) u (σ, y) := fun γ o v y m =>
    (fn k f γ y v o a m).imp fun σ e => funext fun i => i.rec ((congrFun e1 _).symm.trans (e.2.2.trans (congrArg _ (congrFun e1 y))))
      (congrFun ((aux_sym_7858 _).trans (e.2.1.trans ((pi σ y).trans (congrArg _ (aux_sym_7858 y))).symm)))
  have all : ∀ T, W.AuxNs3346.aux_sym_995 T → (∀ i, aux_sym_3475 D.X (aux_sym_8840 (2 * b * k)) u (X (some i)) ∈ T) → ∀ x, x ∈ T := fun T t o => aux_sym_7188.A.gen T fun i =>
    i.rec (aux_lem_29077 (a := 1) (k := 2 * b * k) (fun i => MvPolynomial.isWeightedHomogeneous_X ℂ _ (some i))
      ((one_mul (2 * b * k)).symm ▸ MvPolynomial.isWeightedHomogeneous_X ℂ _ none) (by
        have : Int D.X Set.univ _ _ z := it k f a
        rw [e1, e2] at this
        simp only [MvPolynomial.eval_X]
        exact this) t o) o
  have nu : ∀ y ∈ D.X, u y ∘ some ≠ 0 := fun y m => (aux_sym_7858 y).trans_ne (nz y m)
  have aux_sym_4494 := aux_sym_84 (w := aux_sym_8840 (2 * b * k)) (ι := some) (fun _ => rfl) aux_sym_1945 nu (hh T t) (fun ε e0 => (aux_sym_5716 T t ε e0).imp fun K k =>
    ⟨k.1, k.2.1, fun y m l =>
      let ⟨y', o, γ, g1, g2⟩ := k.2.2 y m (by rwa [aux_sym_7858] at l)
      ⟨y', o, g2 ▸ mu γ g1.1 (mv γ g1) y' (k.1 o)⟩⟩) fl (by positivity) (e2.subst (motive := fun z => AuxNs6552 D.X 1 z (aux_decl_190 D) Δ) hd) all
      fun y m => ⟨_, ch y m⟩
  simp only [congrFun e1, ← aux_sym_7858]
  refine aux_sym_10745 all aux_sym_10665.P.aux_sym_4150 (by rwa [aux_sym_7858]) ?_
  rintro _ ⟨y, m, s, rfl⟩ x' o v e
  obtain ⟨y', m', s', rfl⟩ := aux_sym_4494 x' o (e ▸ v)
  replace e := (pi s' y').symm.trans (e.trans (pi s y))
  have s0 : s ≠ 0 := fun o => v ((congrArg (eval · _) (pi s y)).trans (by
    rw [AuxNs3009.aux_eq_lem_10476 (hh T t), o, zero_pow (by positivity), zero_mul]))
  have s1 : s' ≠ 0 := left_ne_zero_of_smul (e.trans_ne (smul_ne_zero s0 (nu y m)))
  obtain ⟨γ, g1, rfl, g2⟩ := sz y y' m m' ⟨s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, show z y' = _ • z y by
    rw [← aux_sym_7858, ← aux_sym_7858, mul_smul, ← e, inv_smul_smul₀ s1]⟩
  obtain ⟨σ, aux_sym_8244⟩ := mu γ g1 g2 y m
  rw [aux_sym_8244, pi, smul_smul] at e
  funext o
  rw [aux_sym_8244, AuxNs30, ← mul_assoc, ← mul_pow, smul_left_injective ℂ (nu y m) e]
end aux_sym_6671.aux_sym_10278.U
