import Proofs.Matrix.MatrixSubmoduleSubgroupSubset
import Proofs.MvPolynomial.MvpolyMatrixDet207
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.Complex.SubgroupComplexIUnion5

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_6671.AuxStruct23
open Matrix Complex Set Filter Topology aux_sym_2281.B aux_sym_2281.AuxNs2912
open aux_sym_6671.aux_sym_10665 (aux_sym_364 aux_sym_5701)
open AuxNs383.aux_sym_5238 (aux_sym_9434 AuxNs414 aux_eq_lem_2910)
open Metric MvPolynomial
variable {D : AuxStruct54} {Λ Γ : Subgroup (aux_sym_5527 D.n)}

def aux_sym_6522 (D : AuxStruct54) (G : Subgroup (aux_sym_5527 D.n)) (U : aux_sym_5898 D.n) (S : Set (aux_sym_3583 D.n ℝ)) : Prop := ∃ y, D.aux_sym_5787 U y ∧ S = aux_sym_1032 G (D.aux_sym_179 U y)
theorem aux_lem_3603 (lv : F.aux_sym_3085) (aux_sym_6849 : F.aux_sym_11004) {γ} (g : γ ∈ D.aux_sym_5807 1) {U y} (h : D.aux_sym_5787 U y) :
    D.aux_sym_5787 (U.map (aux_sym_5088 γ).mulVecLin) (aux_sym_47 γ y) ∧ aux_sym_47 γ '' D.aux_sym_179 U y = D.aux_sym_179 (U.map (aux_sym_5088 γ).mulVecLin) (aux_sym_47 γ y) := by
  obtain ⟨a, b, -⟩ := aux_sym_6849 D D _ U y ((lv D 1).2 γ (aux_decl_416 lv g)) h
  rw [show aux_sym_4062 (aux_sym_5088 γ) = aux_sym_7426 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at a b
  exact ⟨a, b⟩
theorem aux_eq_lem_15017 {U y x} (h : x ∈ D.aux_sym_179 U y) : D.aux_sym_179 U x = D.aux_sym_179 U y := Set.ext fun z => and_congr_right fun _ => by
  rw [← sub_add_sub_cancel z x y, (aux_sym_4713 U).add_mem_iff_left h.2]
theorem aux_iff_lem_446 (le : Λ ≤ Γ) (U S') : aux_sym_6522 D Γ U S' ↔ ∃ S, aux_sym_6522 D Λ U S ∧ S' = aux_sym_9078.F.aux_decl_279 (fun γ : Γ => aux_sym_47 γ.1) ⊤ S := by
  simp only [aux_sym_4919]
  exact ⟨fun ⟨y, a, e⟩ => ⟨_, ⟨y, a, rfl⟩, e.trans (aux_lem_19605 le _).symm⟩,
    fun ⟨_, ⟨y, a, e⟩, e'⟩ => ⟨y, a, (e'.trans (congrArg _ e)).trans (aux_lem_19605 le _)⟩⟩

theorem exists_of_complex_lem_22 (lv : F.aux_sym_3085) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_6849 : F.aux_sym_11004) {κ : Type} {θ : aux_sym_3583 D.n ℝ → κ → ℂ} (K : AuxStruct41 D θ Γ Λ) :
    aux_sym_9078.F.auxDef_10868 D.X (aux_sym_3597 D Λ) fun S => ∃ U, aux_sym_6522 D Λ U S := by
  obtain ⟨g1, -, le, -, -, -, -, -, n, gen, sp, -⟩ := K
  have s1 : ∀ S, (∃ U, aux_sym_6522 D Λ U S) → aux_sym_9078.F.auxDef_14139 D.X (aux_sym_3597 D Λ) S := fun S ⟨U, y, u, e⟩ => e ▸ sp U y u
  refine ⟨s1, fun W w => ?_⟩
  obtain ⟨_, ⟨⟨U, y, u, rfl⟩, l⟩, m⟩ := n.wf {S | (∃ U, aux_sym_6522 D Λ U S) ∧ W ⊆ S}
    ⟨_, ⟨⊤, D.y₀, ⟨aux_sym_363 D, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩, rfl⟩,
      fun x v => subset_of_subgroup_lem_4 _ _ ⟨(aux_sym_9434.1 w.1).1 v, L.aux_lem_29828⟩⟩ fun S v => (s1 S v.1).1
  refine ⟨_, ⟨⟨U, y, u, rfl⟩, l⟩, ?_⟩
  rintro _ ⟨⟨U', y', u', rfl⟩, l'⟩
  have : Countable (aux_sym_5046 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (aux_sym_5527 D.n) := Units.val_injective.countable
  have k : ∀ γ ∈ {γ ∈ Λ | (D.aux_sym_179 U y ∩ aux_sym_47 γ '' D.aux_sym_179 U' y').Nonempty},
      ∃ V, aux_sym_6522 D Λ V (aux_sym_1032 Λ (D.aux_sym_179 U y ∩ aux_sym_47 γ '' D.aux_sym_179 U' y')) := fun γ ⟨g, x, a, b⟩ => by
    obtain ⟨p, q⟩ := aux_lem_3603 lv aux_sym_6849 (g1 (le g)) u'
    rw [q] at b ⊢
    refine ⟨_, x, L.aux_lem_24833 ((aux_sym_5791 D U y u).1 x a).1 ((aux_sym_5791 D _ _ p).1 x b).1, congrArg _ ?_⟩
    rw [← aux_eq_lem_15017 a, ← aux_eq_lem_15017 b]
    exact Set.ext fun z => ⟨fun v => ⟨v.1.1, L.aux_eq_lem_7561.ge ⟨v.1.2, v.2.2⟩⟩,
      fun v => ⟨⟨v.1, (L.aux_eq_lem_7561.le v.2).1⟩, v.1, (L.aux_eq_lem_7561.le v.2).2⟩⟩
  obtain ⟨_, ⟨γ, g, rfl⟩, z⟩ := gen W w _ ((to_countable _).image fun γ => aux_sym_1032 Λ (D.aux_sym_179 U y ∩ aux_sym_47 γ '' D.aux_sym_179 U' y'))
    (forall_mem_image.2 fun γ g => (s1 _ (k γ g)).1) fun x v => by
      obtain ⟨α, a, p, hp, rfl⟩ := l v
      obtain ⟨β, b, q, hq, e⟩ := l' v
      have : p ∈ D.aux_sym_179 U y ∩ aux_sym_47 (α⁻¹ * β) '' D.aux_sym_179 U' y' := ⟨hp, q, hq, by rw [aux_sym_10662, ← e, aux_sym_3653]⟩
      exact ⟨_, ⟨_, ⟨mul_mem (inv_mem a) b, p, this⟩, rfl⟩, α, a, p, this, rfl⟩
  refine (m ⟨k γ g, z⟩ fun _ ⟨δ, d, x, v, e⟩ => ⟨δ, d, x, v.1, e⟩).trans ?_
  rintro _ ⟨δ, d, _, ⟨-, x, v, rfl⟩, rfl⟩
  exact ⟨δ * γ, mul_mem d g.1, x, v, (aux_sym_10662 _ _ x).symm⟩
theorem aux_lem_11520 (fr : auxDef_9268) {y : ℂ → aux_sym_3583 D.n ℝ} {F : ℂ → aux_sym_2504 D.L D.y₀} (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, AuxNs564 D.L D.y₀ (y t) (F t)) :
    DifferentiableOn ℂ (fun t => D.co D.y₀ (y t)) (ball 0 1) := by
  obtain ⟨_, T, d, _, -, aux_sym_5420, -, h⟩ := fr D
  have a1 : DifferentiableOn ℂ (fun t => D.co D.y₀ (y t)) (ball 0 1) := fun t u =>
    have k := fun t u => (h _ (f2 t u).1).2.2.2.2.2 _ (f2 t u)
    (((aux_sym_5420 _).2 ((k t u).2.elim fun _ w => w.2.2.trans_ne w.1)).differentiableAt.comp_differentiableWithinAt t
      (f1 t u)).congr (fun s v => (k s v).1.symm) (k t u).1.symm
  exact a1
theorem of_complex_deriv_lem_6 (hc : Lie.aux_sym_8163) (aux_sym_816 : G.complexDistDef) {y : ℂ → aux_sym_3583 D.n ℝ} {F : ℂ → aux_sym_2504 D.L D.y₀} (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, AuxNs564 D.L D.y₀ (y t) (F t)) (aux_sym_2616 : D.AuxNs4853 y) {a : ℕ}
    (tr : mvpolyComplexDistDef_13 a fun t (p : Fin D.n × Fin (aux_sym_3558 D.L D.y₀)) => F t p.1 p.2) : aux_sym_9078.mvpolyComplexDistDef_12 a fun t => D.co D.y₀ (y t) := by
  refine aux_sym_816 D y (fun t => of fun p q => if h : q.1 < aux_sym_3558 D.L D.y₀ then F t p ⟨q, h⟩ else 0) a aux_sym_2616 (fun p => ?_)
    (fun t u => ⟨?_, ?_⟩) fun j => ?_
  · simp only [aux_sym_9078.aux_sym_6188, of_apply]
    split_ifs
    exacts [differentiableOn_pi.1 (differentiableOn_pi.1 f1 _) _, differentiableOn_const _]
  · have : (1 - D.aux_sym_68 (y t)) * of (F t) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, aux_eq_lem_9843, ← aux_eq_lem_5369, aux_sym_2281.MatrixDetNs56.aux_eq_lem_1168 (D := aux_sym_2281.MatrixDetNs56.aux_sym_9701 _) (f2 t u).2.1, sub_self]
    ext p q
    simp only [Matrix.mul_apply, of_apply]
    split_ifs with h
    exacts [congrFun (congrFun this p) ⟨q, h⟩, by simp]
  · have le : aux_sym_3558 D.L D.y₀ ≤ D.n := (Nat.div_le_self _ _).trans (rank_le_width _)
    refine ⟨(1 : aux_sym_5046 D.n ℂ).submatrix id (Fin.castLE le) * _, Eq.trans ((Matrix.mul_assoc _ _ _).symm.trans
      (congrArg (· * _) ?_)) (complex_eq_of_matrix_lem_80 (aux_eq_lem_14501 hc (f2 t u).1) (aux_sym_283 (f2 t u).1) (f2 t u).2.1 (f2 t u).2.2).symm⟩
    ext p q
    simp [Matrix.mul_apply, one_apply]
  · by_cases z : ∀ i, (j i).2.1 < aux_sym_3558 D.L D.y₀
    · simpa only [aux_sym_9078.aux_sym_6188, of_apply, z, dif_pos] using tr fun i => ((j i).1, ⟨_, z i⟩)
    · obtain ⟨i, z⟩ := not_forall.1 z
      exact ⟨X i, X_ne_zero i, fun t _ => (eval_X i).trans (dif_neg z)⟩
theorem aux_sym_1818 (n1 : aux_sym_9078.F.aux_sym_10678) (aux_sym_5336 : aux_sym_9078.F.AuxNs249) (aux_sym_5555 : aux_sym_9078.F.AuxNs452) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (hc : Lie.aux_sym_8163) (fr : auxDef_9268) (ch : auxDef_11976) (as : aux_sym_5475)
    (aux_sym_816 : G.complexDistDef) {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (K : AuxStruct41 D θ Γ Λ)
    (aux_sym_1323 : aux_sym_9078.F.AuxStruct322 D.X (aux_sym_3597 D Γ)) (aux_sym_9620 : ∀ U y, D.aux_sym_5787 U y → aux_sym_9078.F.aux_sym_223 D.X (aux_sym_3597 D Γ) (aux_sym_1032 Γ (D.aux_sym_179 U y)))
    (d3 : ∀ Z, aux_sym_9078.F.auxDef_14139 D.X (aux_sym_3597 D Λ) Z →
      aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) (aux_sym_1032 Γ Z) = aux_sym_9078.F.dim D.X (aux_sym_9078.F.aux_sym_4243 θ) (aux_sym_1032 (D.aux_sym_5807 3) Z))
    (aux_sym_5663 : ∀ U y, D.aux_sym_5787 U y → aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) (aux_sym_1032 Γ (D.aux_sym_179 U y)) = D.aux_sym_5355 U y)
    (y : ℂ → aux_sym_3583 D.n ℝ) (F : ℂ → aux_sym_2504 D.L D.y₀) (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, AuxNs564 D.L D.y₀ (y t) (F t)) (aux_sym_2616 : ∃ t ∈ ball (0 : ℂ) 1, y t ≠ y 0) :
    ∃ S, (∃ U, aux_sym_6522 D Γ U S) ∧ y '' ball 0 1 ⊆ S ∧ ∀ V a, aux_sym_9078.F.auxDef_14139 D.X (aux_sym_3597 D Γ) V → y '' ball 0 1 ⊆ V →
      mvpolyComplexDistDef_13 a (fun t (p : Fin D.n × Fin (aux_sym_3558 D.L D.y₀)) => F t p.1 p.2) →
        aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) S < a + aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) V := by
  obtain ⟨-, -, -, -, -, c, c', -, n, -⟩ := K
  have a1 := aux_lem_11520 fr f1 f2
  have a0 := fun a => of_complex_deriv_lem_6 hc aux_sym_816 f1 f2 ⟨differentiableOn_pi.1 a1, fun t u => (f2 t u).1, aux_sym_2616⟩ (a := a)
  obtain ⟨t₀, h₀, aux_sym_2616⟩ := aux_sym_2616
  obtain ⟨-, -, -, -, ψ, -, aux_sym_10146⟩ := ch D
  have o := mem_ball_self (x := (0 : ℂ)) one_pos
  have a2 : ∀ f, D.aux_sym_8435 f → AnalyticOnNhd ℂ (fun t => f (y t)) (ball 0 1) := fun f ⟨φ, p, q⟩ =>
    ((p.comp a1 fun t u => ⟨_, (f2 t u).1, rfl⟩).congr fun t u => q _ (f2 t u).1).analyticOnNhd isOpen_ball
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 (B.model.ne _ (f2 0 o).1)
  obtain ⟨ρ, aux_sym_9724, hρ⟩ := Metric.eventually_nhds_iff_ball.1 (((a2 _ (B.aux_sym_5811 c₀).1 0 o).continuousAt.eventually_ne hc₀).and
    (ball_mem_nhds (0 : ℂ) one_pos))
  have m : ∀ t ∈ ball (0 : ℂ) 1, θ (y (ρ * t)) c₀ ≠ 0 ∧ ρ * t ∈ ball (0 : ℂ) 1 := fun t u => hρ _ (mem_ball_zero_iff.2 (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg aux_sym_9724.le]
    exact mul_lt_of_lt_one_right aux_sym_9724 (mem_ball_zero_iff.1 u)))
  have pc := (convex_ball (0 : ℂ) 1).isPreconnected
  have ext : ∀ f, D.aux_sym_8435 f → (∀ t ∈ ball (0 : ℂ) 1, f (y (ρ * t)) = 0) → ∀ t ∈ ball (0 : ℂ) 1, f (y t) = 0 := fun f p q =>
    (a2 f p).eqOn_zero_of_preconnected_of_eventuallyEq_zero pc o (mem_of_superset (ball_mem_nhds 0 aux_sym_9724) fun t u =>
      (congrArg (fun s => f (y s)) (mul_div_cancel₀ t (ofReal_ne_zero.2 aux_sym_9724.ne')).symm).trans (q _ (mem_ball_zero_iff.2 (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg aux_sym_9724.le, div_lt_one aux_sym_9724]
        exact mem_ball_zero_iff.1 u))))
  obtain ⟨U, u1, aux_sym_8753, aux_sym_10939⟩ := as D 3 _ θ 𝒯 three_pos dvd_rfl B (fun t => y (ρ * t)) c₀
    ⟨differentiableOn_pi.1 (a1.comp ((differentiable_id.const_mul _).differentiableOn) fun t u => (m t u).2),
      fun t u => (f2 _ (m t u).2).1, by_contra fun z => aux_sym_2616 ((aux_sym_10146 _ (f2 t₀ h₀).1).symm.trans ((congrArg ψ (funext fun i =>
        sub_eq_zero.1 (ext (fun x => D.co D.y₀ x i - D.co D.y₀ (y 0) i)
          ⟨_, ((differentiable_apply i).sub_const _).differentiableOn, fun _ _ => rfl⟩ (fun t u => by
            rw [show y (ρ * t) = y (ρ * 0) from by_contra fun w => z ⟨t, u, w⟩, mul_zero, sub_self]) t₀ h₀))).trans
        (aux_sym_10146 _ (f2 0 o).1)))⟩ fun t u => (m t u).1
  refine ⟨_, ⟨U, _, u1, rfl⟩, forall_mem_image.2 fun t u => by_contra fun z => ?_, fun V a v l tr => ?_⟩
  · obtain ⟨f, ⟨_, p, -⟩, aux_sym_8407, aux_sym_6691⟩ := (aux_sym_9434.1 (aux_sym_9620 U _ u1)).2 _ (f2 t u).1 z
    exact aux_sym_8407 (ext f p (fun s w => aux_sym_6691 _ (subset_of_subgroup_lem_4 _ _ (aux_sym_8753 s w))) t u)
  refine (aux_sym_5663 U _ u1).trans_lt (aux_sym_10939 a (aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) V)
    (fun j => (a0 a tr j).imp fun P b => ⟨b.1, fun t u => b.2 _ (m t u).2⟩) fun j => ?_)
  have hl : ∀ f ∈ aux_sym_9078.F.aux_sym_4243 θ, D.aux_sym_8435 f := fun f ⟨_, P, _, _, e⟩ => e ▸ (mvpoly_eval_mem_of_complex_lem_3 B.aux_sym_5811 P).1
  have z := (aux_sym_5555 _ _ _ θ 𝒯 B.model).1 (y '' ball 0 1) (forall_mem_image.2 fun t u => (f2 t u).1) ⟨_, 0, o, rfl⟩
    fun f p f' p' w => ((a2 f (hl f p)).eq_zero_or_eq_zero_of_mul_eq_zero (a2 f' (hl f' p')) (fun t u => w _ ⟨t, u, rfl⟩)
      pc).imp forall_mem_image.2 forall_mem_image.2
  have aux_sym_7014 : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ {x ∈ D.X | ∀ f ∈ aux_sym_9078.F.aux_sym_4243 θ, (∀ p ∈ y '' ball 0 1, f p = 0) → f x = 0} :=
    fun t u => ⟨(f2 t u).1, fun _ _ w => w _ ⟨t, u, rfl⟩⟩
  obtain ⟨v1, v2⟩ := (c'.cl V).1 v.1
  obtain ⟨Z, aux_sym_619, aux_sym_2634, aux_sym_6603⟩ := AuxNs383.aux_sym_5238.aux_eq_lem_383 c.cl n1 n c.act c.aux_sym_6762 z v1 fun x u => by_contra fun w =>
    let ⟨f, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := (aux_sym_9434.1 (c.aux_decl_279 v1)).2 x u.1 w
    aux_sym_6691 (u.2 f aux_sym_8407 fun p t => aux_sym_5404 p ((aux_sym_4919 _ V).ge (subset_of_subgroup_lem_4 _ _ (l t))))
  rw [← aux_sym_6603, aux_sym_4919] at z aux_sym_7014
  exact (rel aux_sym_5336 aux_sym_5555 aux_sym_6806 B.model z ⟨_, aux_sym_7014 0 o, hc₀⟩ ((d3 Z aux_sym_619).ge.trans ((n1 _ _ _ aux_sym_1323).2.2.2.1 _ _
    ((aux_sym_4919 Γ Z).ge.trans ((AuxNs383.aux_sym_5238.aux_lem_3310 aux_sym_2634).trans v2.le)))) j).imp fun R b => ⟨b.1, fun t s => b.2 _ (aux_sym_7014 _ (m t s).2) (m t s).1⟩

theorem aux_sym_249 (n1 : aux_sym_9078.F.aux_sym_10678) (aux_sym_7971 : aux_sym_9078.F.subgroupComplexDef_8) (aux_sym_5336 : aux_sym_9078.F.AuxNs249) (aux_sym_5555 : aux_sym_9078.F.AuxNs452) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (p2 : aux_sym_9078.F.aux_sym_3199) (hc : Lie.aux_sym_8163)
    (lv : F.aux_sym_3085) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_6849 : F.aux_sym_11004) (fr : auxDef_9268) (ch : auxDef_11976) (aux_sym_9982 : auxDef_13616) (ho : complexContinuousNormDef_2) (aux_sym_6886 : auxDef_11677) (aux_sym_4243 : auxDef_12162) (sp : auxDef_12418)
    (snd : auxDef_369 → auxDef_12220) : G.auxDef_12822 := fun aux_sym_10261 as al aux_sym_10622 aux_sym_816 _ ge => by
  suffices h : ∀ (D : AuxStruct54) Γ, AuxNs326 D.L D.y₀ Γ → finrankLinearMapDef D.L D.y₀ Γ ∧ complexDerivDistDef_20 D.L D.y₀ Γ ∧ submoduleDef_145 D.L D.y₀ Γ from
    fun n L J Γ m a => ⟨snd aux_sym_10261 n L J Γ m a, h ⟨n, L, J, m⟩ Γ a⟩
  intro D Γ ar
  obtain ⟨r, θ, 𝒯, B⟩ := aux_sym_10261 D 3 three_pos dvd_rfl
  obtain ⟨Λ, K⟩ := aux_sym_6199 n1 aux_sym_6806 p2 lv aux_sym_10622 aux_sym_9982 ho aux_sym_6886 aux_sym_4243 sp B ar
  have aux_sym_7098 := exists_of_complex_lem_22 lv aux_sym_5791 aux_sym_6849 K
  have aux_sym_3354 := aux_sym_1818 n1 aux_sym_5336 aux_sym_5555 aux_sym_6806 hc fr ch as aux_sym_816 B K
  obtain ⟨g1, aux_sym_2187, le, aux_sym_4912, nm, c, c', n0, n, gen, sp, e⟩ := K
  have t1 : ∀ {G}, G ≤ D.aux_sym_5807 1 → ∀ U (γ : G), ∃ U', ∀ S, aux_sym_6522 D Λ U S → aux_sym_6522 D Λ U' (aux_sym_47 γ.1 '' S) := fun a U γ =>
    ⟨_, fun S ⟨y, u, e⟩ => ⟨_, (aux_lem_3603 lv aux_sym_6849 (a γ.2) u).1, by rw [e, aux_eq_lem_16542 nm (a γ.2), (aux_lem_3603 lv aux_sym_6849 (a γ.2) u).2]⟩⟩
  obtain ⟨aux_sym_1323, -, -, aux_sym_9620, -⟩ := aux_sym_7971 _ _ (fun γ : Γ => aux_sym_47 γ.1) ⊤ D.X (aux_sym_3597 D Λ) (aux_sym_3597 D Γ) (fun S => ∃ U, aux_sym_6522 D Λ U S)
    (fun S => ∃ U, aux_sym_6522 D Γ U S) n c'.act c'.aux_sym_6762 c'.cl (fun S ⟨U, h⟩ γ _ => (t1 g1 U γ).imp fun _ u => u S h) (fun S' => ⟨fun ⟨U, h⟩ => ((aux_iff_lem_446 le U S').1 h).imp
      fun _ u => ⟨⟨U, u.1⟩, u.2⟩, fun ⟨S, ⟨U, h⟩, e⟩ => ⟨U, (aux_iff_lem_446 le U S').2 ⟨S, h, e⟩⟩⟩) aux_sym_7098
  have d3 : ∀ Z, aux_sym_9078.F.auxDef_14139 D.X (aux_sym_3597 D Λ) Z →
      aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) (aux_sym_1032 Γ Z) = aux_sym_9078.F.dim D.X (aux_sym_9078.F.aux_sym_4243 θ) (aux_sym_1032 (D.aux_sym_5807 3) Z) := fun Z z => by
    rw [← aux_sym_4919, ← aux_sym_4919, aux_eq_lem_2910 c.cl n1 n c.act c.aux_sym_6762 z, aux_eq_lem_2910 c'.cl n1 n c'.act c'.aux_sym_6762 z]
  have aux_sym_5663 : ∀ U y, D.aux_sym_5787 U y → aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) (aux_sym_1032 Γ (D.aux_sym_179 U y)) = D.aux_sym_5355 U y := fun U y u => by
    rw [← aux_lem_19605 le, d3 _ (sp U y u), aux_lem_19605 aux_sym_4912, (al D 3 _ θ 𝒯 three_pos dvd_rfl B U y u).2]
  have aux_sym_4565 : aux_decl_55 D.L D.y₀ Γ = fun U y => aux_sym_1032 Γ (D.aux_sym_179 U y) := funext fun U => funext fun y => Set.ext fun _ =>
    ⟨fun ⟨γ, g, x, a, b, e⟩ => ⟨γ, g, x, ⟨a, b⟩, e⟩, fun ⟨γ, g, x, a, e⟩ => ⟨γ, g, x, a.1, a.2, e⟩⟩
  have ty := c'.aux_lem_2662 n1 n (t1 g1) (aux_iff_lem_446 le) aux_sym_7098 (c.aux_lem_14998 n1 n (t1 aux_sym_2187) (aux_iff_lem_446 aux_sym_4912) aux_sym_7098 fun V v =>
    (ge D 3 _ θ 𝒯 three_pos dvd_rfl B V v).imp fun 𝒰 u => ⟨u.1, fun W w => (u.2 W w).imp fun U a =>
      ⟨a.1, a.2.elim fun y b => ⟨_, ⟨y, b.1, rfl⟩, b.2⟩⟩⟩)
  unfold finrankLinearMapDef complexDerivDistDef_20 submoduleDef_145 auxDef_8700 auxDef_11125 auxDef_9182 dim aux_decl_20 auxDef_14139
  rw [e, aux_sym_4565]
  exact ⟨⟨fun U y u => ⟨aux_sym_9620.1 _ ⟨U, y, u, rfl⟩, aux_sym_5663 U y u⟩, aux_sym_9620.2⟩, aux_sym_3354 aux_sym_1323 (fun U y u => (aux_sym_9620.1 _ ⟨U, y, u, rfl⟩).1) d3 aux_sym_5663, fun V v =>
    (ty V v).imp fun 𝒰 u => ⟨u.1, fun W w => (u.2 W w).imp fun U a => ⟨a.1, a.2.elim fun S b => b.1.elim fun y z =>
      ⟨y, z.1, (congrArg (IsLeast _) z.2).mp b.2⟩⟩⟩⟩

end aux_sym_6671.AuxStruct23
