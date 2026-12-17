import Proofs.MvPolynomial.MvpolyPolyMatrixEq66
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_6671.AuxStruct23
open Matrix Complex Set Filter Topology aux_sym_2281.B aux_sym_2281.AuxNs2912
open aux_sym_6671.aux_sym_10665 (aux_sym_364 aux_sym_5701)
open AuxNs383.aux_sym_5238 (aux_sym_9434 aux_sym_280)
variable {D : AuxStruct54} {Λ Γ : Subgroup (aux_sym_5527 D.n)} {W : Set (aux_sym_3583 D.n ℝ)}

theorem subset_of_subgroup_lem_4 {n : ℕ} (Γ : Subgroup (aux_sym_5527 n)) (W : Set (aux_sym_3583 n ℝ)) : W ⊆ aux_sym_1032 Γ W := fun x u =>
  ⟨1, one_mem _, x, u, (aux_sym_324 x).symm⟩
theorem aux_lem_19605 (le : Λ ≤ Γ) (W : Set (aux_sym_3583 D.n ℝ)) : aux_sym_1032 Γ (aux_sym_1032 Λ W) = aux_sym_1032 Γ W :=
  Subset.antisymm (fun _ ⟨γ, u, _, ⟨δ, v, x, w, e⟩, e'⟩ => ⟨γ * δ, mul_mem u (le v), x, w, by rw [aux_sym_10662, ← e, e']⟩)
    fun _ ⟨γ, u, x, w, e⟩ => ⟨γ, u, x, subset_of_subgroup_lem_4 _ _ w, e⟩

theorem aux_sym_6591 : auxDef_1638 := fun lv aux_sym_10256 nu aux_sym_6886 cn D M κ _ θ 𝒯 m0 aux_sym_9946 B Λ U y f N => by
  have le : Λ ≤ D.aux_sym_5807 1 := fun _ u => aux_mem_lem_1826 lv (aux_decl_416 lv (f.1 u))
  obtain ⟨s, c, sp⟩ := aux_sym_6886 D Λ le
  have K := (nu D).2 Λ le
  refine ⟨(c _).2 ⟨aux_sym_9434.2 ⟨fun _ ⟨γ, g, x, v, e⟩ => e ▸ aux_sym_9938 lv (le g) v.1, fun q hq n => by_contra fun z => n ?_⟩,
    aux_lem_19605 le_rfl _⟩, ⟨y, subset_of_subgroup_lem_4 _ _ (aux_mem_lem_1481 N)⟩, fun Y Z y' z' u => ?_⟩
  · have := f.2
    obtain ⟨k, w⟩ := B.full
    obtain ⟨g, g1, g2, aux_sym_8244⟩ := sp q hq ((range fun a : D.aux_sym_5807 M ⧸ Λ.subgroupOf (D.aux_sym_5807 M) => aux_sym_47 a.out⁻¹.1 q) ∩
      {t | q ∉ aux_sym_1032 Λ {t}}) (fun _ ⟨⟨a, e⟩, _⟩ => e ▸ aux_sym_9938 lv a.out⁻¹.2 hq) ((finite_range _).inter_of_left _)
      fun ⟨γ, a, t, v, e⟩ => v.2 ⟨γ, a, t, rfl, e⟩
    obtain ⟨j, -, l, -⟩ := id g1
    have aux_sym_2578 := (aux_sym_5355 D).pow_mem (s g1) k
    obtain ⟨r, aux_sym_6612, x, hx, e⟩ := cn D M κ θ 𝒯 m0 aux_sym_9946 B k j Λ U y _ aux_sym_2578 w f (aux_lem_18473 l k) N
      (Sum.elim (θ q) fun _ => (g ^ k) q) (fun R hR => by_contra fun ne => z ⟨_, mvpoly_eval_mem_of_complex_lem_3
        (θ := fun x => Sum.elim (θ x) fun _ : Unit => (g ^ k) x) (Sum.rec B.aux_sym_5811 fun _ => aux_sym_2578) R, ne,
        fun _ ⟨γ, a, t, v, e⟩ => hR _ ⟨_, pow_ne_zero k (K.aux_sym_9316 ⟨γ, a⟩ v.1), t, v,
          e ▸ eq_of_complex_lem_751 w f.1 (aux_lem_18473 l k) a v.1⟩⟩) (B.model.ne q hq) (B.model.aux_sym_4076 q hq)
    have aux_sym_10718 : g x ≠ 0 := fun v => pow_ne_zero k g2 ((e (.inr ())).trans (by simp [v, w.1.ne']))
    obtain ⟨γ, a, rfl⟩ := (B.sep x hx.1 q hq).1 ⟨r, aux_sym_6612, funext fun i => by simpa using e (.inl i)⟩
    obtain ⟨ρ, hρ⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.aux_sym_5807 M)) ⟨γ, a⟩
    have i : ρ.1.1⁻¹ ∈ Λ := Λ.inv_mem ρ.2
    by_contra n
    refine mul_ne_zero (pow_ne_zero j (K.aux_sym_9316 ⟨_, i⟩ hx.1)) aux_sym_10718 ((l _ i x hx.1).symm.trans (aux_sym_8244 _ ⟨⟨(⟨γ, a⟩ : D.aux_sym_5807 M), ?_⟩,
      fun ⟨δ, d, _, rfl, e⟩ => n ⟨_, mul_mem d i, x, hx, e.trans (aux_sym_10662 _ _ x).symm⟩⟩))
    simp only [hρ, _root_.mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv, aux_sym_10662, aux_sym_3653]
  · have k : ∀ Y, aux_sym_9078.F.aux_sym_223 D.X (aux_sym_3597 D Λ) Y → ¬ aux_sym_1032 Λ (D.aux_sym_179 U y) ⊆ Y → ∃ f, D.aux_sym_8435 f ∧
        (∃ x ∈ D.aux_sym_179 U y, f x ≠ 0) ∧ ∀ x ∈ Y, f x = 0 := fun Y a n => by
      obtain ⟨_, ⟨γ, v, x, t, rfl⟩, n⟩ := not_subset.1 n
      obtain ⟨f, ⟨_, f1⟩, f2, aux_sym_2616⟩ := (aux_sym_9434.1 a).2 x t.1 fun b => n (of_subgroup_lem_10.1 ((c Y).1 a).2 γ v x b)
      exact ⟨f, f1.1, ⟨x, t, f2⟩, aux_sym_2616⟩
    by_contra n
    obtain ⟨f, f1, ⟨x, t, f2⟩, aux_sym_2616⟩ := k Y y' fun c => n (.inl c)
    obtain ⟨f', h_step_34432, ⟨x', t', h_step_10618⟩, h_step_2436⟩ := k Z z' fun c => n (.inr c)
    exact ((aux_sym_10256 D U y N).2.2.2.2.2.2.2.1 f f' f1 h_step_34432 fun x v => mul_eq_zero.2
      ((u (subset_of_subgroup_lem_4 _ _ v)).imp (aux_sym_2616 _) (h_step_2436 _))).elim (fun v => f2 (v x t)) fun v => h_step_10618 (v x' t')

theorem aux_lem_31391 {a b : ℕ} {U : aux_sym_5898 a} {V : Submodule ℝ (aux_sym_3583 b ℝ)} (A : Matrix (Fin b) (Fin a) ℝ) (h : ∀ x ∈ U, A *ᵥ aux_sym_8218 x ∈ V)
    {y} (u : y ∈ aux_sym_4713 U) : A *ᵥ y ∈ V :=
  (Submodule.span_le (p := V.comap A.mulVecLin)).2 (forall_mem_image.2 h) u
theorem aux_lem_13982 {U y} (h : D.aux_sym_7570 U y) : D.aux_sym_5787 U y ∧ aux_sym_108 D.L D.y₀ U = D.aux_sym_179 U y :=
  ⟨L.aux_lem_4423 h, Set.ext fun _ => and_congr_right fun _ => ((aux_sym_4713 U).sub_mem_iff_left h.2.2).symm⟩
theorem aux_eq_lem_7843 (lv : F.aux_sym_3085) {γ} (g : γ ∈ D.aux_sym_5807 1) {U} (h : D.Sub U) :
    ∃ U', D.Sub U' ∧ aux_sym_47 γ '' aux_sym_108 D.L D.y₀ U = aux_sym_108 D.L D.y₀ U' := by
  have e : aux_sym_4062 (aux_sym_7426 ℚ γ) = aux_sym_7426 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, x ∈ aux_sym_4713 (U.map (aux_sym_7426 ℚ γ).mulVecLin) ↔ ∃ y ∈ aux_sym_4713 U, aux_sym_47 γ y = x := fun x => by
    rw [L.aux_lem_7492, e]
    rfl
  refine ⟨U.map (aux_sym_7426 ℚ γ).mulVecLin, ?_, Subset.antisymm (forall_mem_image.2 fun y u =>
    ⟨aux_sym_9938 lv g u.1, (k _).2 ⟨y, u.2, rfl⟩⟩) fun x u => ?_⟩
  · rintro _ ⟨x, u, rfl⟩ _ ⟨x', v, rfl⟩
    exact ⟨_, h x u x' v, by simp only [mulVecLin_apply, mulVec_mulVec, aux_eq_lem_13218 (aux_decl_416 lv g)]⟩
  · obtain ⟨y, v, rfl⟩ := (k x).1 u.2
    exact ⟨y, ⟨(congrArg (· ∈ D.X) (aux_sym_3653 γ y)).mp (aux_sym_9938 lv (inv_mem g) u.1), v⟩, rfl⟩
theorem aux_eq_lem_16542 {γ} (n : ∀ γ ∈ D.aux_sym_5807 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) (g : γ ∈ D.aux_sym_5807 1) (W : Set (aux_sym_3583 D.n ℝ)) :
    aux_sym_47 γ '' aux_sym_1032 Λ W = aux_sym_1032 Λ (aux_sym_47 γ '' W) := Subset.antisymm (by
  rintro _ ⟨_, ⟨s, u, x, v, rfl⟩, rfl⟩
  exact ⟨_, n γ g s u, _, ⟨x, v, rfl⟩, by rw [aux_sym_10662, aux_sym_10662, aux_sym_3653]⟩) (by
  rintro _ ⟨s, u, _, ⟨x, v, rfl⟩, rfl⟩
  exact ⟨_, ⟨_, n _ (inv_mem g) s u, x, v, rfl⟩, by rw [aux_sym_10662, aux_sym_10662, inv_inv]; exact aux_sym_3653 γ⁻¹ _⟩)
theorem aux_lem_31090 (le : Λ ≤ Γ) (S : Set (aux_sym_3583 D.n ℝ)) : AuxNs5216 D.L D.y₀ Γ S ↔ ∃ S', AuxNs5216 D.L D.y₀ Λ S' ∧ S = aux_sym_1032 Γ S' :=
  ⟨fun ⟨U, a, b, e⟩ => ⟨_, ⟨U, a, b, rfl⟩, e.trans (aux_lem_19605 le _).symm⟩,
    fun ⟨_, ⟨U, a, b, e⟩, e'⟩ => ⟨U, a, b, (e'.trans (congrArg _ e)).trans (aux_lem_19605 le _)⟩⟩

theorem aux_sym_4919 (G : Subgroup (aux_sym_5527 D.n)) (W : Set (aux_sym_3583 D.n ℝ)) : aux_sym_9078.F.aux_decl_279 (fun γ : G => aux_sym_47 γ.1) ⊤ W = aux_sym_1032 G W := Set.ext fun _ =>
  ⟨fun ⟨γ, _, u⟩ => ⟨γ.1, γ.2, u⟩, fun ⟨γ, g, u⟩ => ⟨⟨γ, g⟩, trivial, u⟩⟩
structure AuxStruct41 (D : AuxStruct54) {κ : Type} (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (Γ Λ : Subgroup (aux_sym_5527 D.n)) : Prop where
  g1 : Γ ≤ D.aux_sym_5807 1
  aux_sym_2187 : D.aux_sym_5807 3 ≤ D.aux_sym_5807 1
  le : Λ ≤ Γ
  aux_sym_4912 : Λ ≤ D.aux_sym_5807 3
  nm : ∀ γ ∈ D.aux_sym_5807 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
  c : aux_sym_280 (fun γ : D.aux_sym_5807 3 => aux_sym_47 γ.1) (Λ.subgroupOf _) D.X (aux_sym_3597 D Λ) (aux_sym_9078.F.aux_sym_4243 θ)
  c' : aux_sym_280 (fun γ : Γ => aux_sym_47 γ.1) (Λ.subgroupOf _) D.X (aux_sym_3597 D Λ) (aux_sym_3597 D Γ)
  n0 : aux_sym_9078.F.AuxStruct322 D.X (aux_sym_9078.F.aux_sym_4243 θ)
  n : aux_sym_9078.F.AuxStruct322 D.X (aux_sym_3597 D Λ)
  gen : AuxNs383.aux_sym_5238.AuxStruct27 D.X (aux_sym_3597 D Λ)
  sp : ∀ U y, D.aux_sym_5787 U y → aux_sym_9078.F.auxDef_14139 D.X (aux_sym_3597 D Λ) (aux_sym_1032 Λ (D.aux_sym_179 U y))
  e : aux_sym_223 D.L D.y₀ Γ = aux_sym_9078.F.aux_sym_223 D.X (aux_sym_3597 D Γ)
theorem aux_sym_6199 (n1 : aux_sym_9078.F.aux_sym_10678) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (p2 : aux_sym_9078.F.aux_sym_3199) (lv : F.aux_sym_3085) (aux_sym_10622 : auxDef_4396) (aux_sym_9982 : auxDef_13616) (ho : complexContinuousNormDef_2) (aux_sym_6886 : auxDef_11677) (aux_sym_4243 : auxDef_12162)
    (sp : auxDef_12418) {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (ar : AuxNs326 D.L D.y₀ Γ) :
    ∃ Λ, AuxStruct41 D θ Γ Λ := by
  obtain ⟨g1, Λ, le, f1, aux_sym_2616, nm⟩ := (aux_sym_9982 D).2 Γ ar
  have aux_sym_2187 := ((aux_sym_9982 D).1 3 three_pos).1
  have cl := (aux_sym_6886 D Λ f1.1).2.1
  have up : ∀ {G}, Λ ≤ G → ∀ W, aux_sym_9078.F.aux_sym_223 D.X D.aux_sym_4913 W ∧ aux_sym_1032 G W = W ↔
      aux_sym_9078.F.aux_sym_223 D.X (aux_sym_3597 D Λ) W ∧ aux_sym_9078.F.aux_decl_279 (fun γ : G => aux_sym_47 γ.1) ⊤ W = W := fun {G} l W => by
    rw [aux_sym_4919]
    exact and_congr_left fun e => ((cl W).trans (and_iff_left (of_subgroup_lem_10.2 fun γ u => of_subgroup_lem_10.1 e γ (l u)))).symm
  have aux_sym_3836 : ∀ {G 𝓕}, G ≤ D.aux_sym_5807 1 → Λ ≤ G → (∀ W, aux_sym_9078.F.aux_sym_223 D.X 𝓕 W ↔ aux_sym_9078.F.aux_sym_223 D.X D.aux_sym_4913 W ∧ aux_sym_1032 G W = W) →
      aux_sym_280 (fun γ : G => aux_sym_47 γ.1) (Λ.subgroupOf G) D.X (aux_sym_3597 D Λ) 𝓕 := fun {G 𝓕} a l e =>
    ⟨fun x u => ⟨aux_sym_324 x, fun γ _ => ⟨aux_sym_9938 lv (a γ.2) u, fun δ _ => aux_sym_10662 _ _ x⟩⟩,
      ⟨fun z => f1.2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right a z)⟩,
      aux_sym_9434.2 ⟨empty_subset _, fun _ _ _ => ⟨_, mem_of_complex_lem_167 1, one_ne_zero, nofun⟩⟩, fun Y Z y z =>
      aux_sym_9434.2 ⟨union_subset (aux_sym_9434.1 y).1 (aux_sym_9434.1 z).1, fun x u n =>
        let ⟨_, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := (aux_sym_9434.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, aux_sym_10146⟩ := (aux_sym_9434.1 z).2 x u fun v => n (.inr v)
        ⟨_, aux_mem_lem_1650 aux_sym_8407 c1, mul_ne_zero aux_sym_6691 c2, fun σ v => mul_eq_zero.2 (v.imp (aux_sym_5404 σ) (aux_sym_10146 σ))⟩⟩, fun W h γ => by
      obtain ⟨h1, h2⟩ := aux_sym_9434.1 ((cl W).1 h).1
      refine (cl _).2 ⟨aux_sym_9434.2 ⟨forall_mem_image.2 fun x u => aux_sym_9938 lv (a γ.2) (h1 u), fun x u n => ?_⟩,
        (aux_eq_lem_16542 nm (a γ.2) W).symm.trans (congrArg _ ((cl W).1 h).2)⟩
      obtain ⟨f, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h2 _ (aux_sym_9938 lv (a γ⁻¹.2) u) fun v => n ⟨_, v, aux_sym_3653 γ.1⁻¹ x⟩
      exact ⟨_, aux_mem_lem_359 ho (aux_decl_416 lv (a γ⁻¹.2)) aux_sym_8407, aux_sym_6691, forall_mem_image.2 fun y v =>
        (congrArg f (aux_sym_3653 γ.1 y)).trans (aux_sym_5404 y v)⟩,
      fun W h s u => of_subgroup_lem_10.1 ((cl W).1 h).2 s.1 u, fun W => (e W).trans (up l W)⟩
  have c := aux_sym_3836 aux_sym_2187 aux_sym_2616.1 (aux_sym_10622 D 3 _ θ 𝒯 three_pos dvd_rfl B)
  have n0 := (aux_sym_6806 _ _ _ θ 𝒯 B.model).1
  have n := c.aux_sym_3806 n0.wf n0.bdd
  exact ⟨Λ, g1, aux_sym_2187, le, aux_sym_2616.1, nm, c, aux_sym_3836 g1 le (aux_sym_6886 D Γ g1).2.1, n0, n, c.gen n1 n (AuxNs383.aux_sym_5238.of_complex_finset_lem_10 p2 B.model),
    fun U y => sp D 3 _ θ 𝒯 three_pos dvd_rfl B Λ U y aux_sym_2616, funext fun W => propext (aux_sym_4243 D Γ g1 W)⟩

theorem aux_sym_212 : auxDef_537 := fun n1 aux_sym_6544 aux_sym_7971 aux_sym_6806 p2 lv aux_sym_10256 _ al aux_sym_10622 aux_sym_9982 ho aux_sym_6886 aux_sym_4243 sp => by
  suffices h : ∀ (D : AuxStruct54) r (θ : aux_sym_3583 D.n ℝ → Fin r → ℂ) 𝒯 Γ, D.Base 3 θ 𝒯 → AuxNs326 D.L D.y₀ Γ → auxDef_3 D.L D.y₀ Γ ∧
      (aux_sym_9078.F.auxDef_7149 D.X (aux_sym_9078.F.aux_sym_4243 θ) D.aux_sym_1043 → (∀ V, auxDef_14139 D.L D.y₀ Γ V → {W | auxDef_1201 D.L D.y₀ Γ V W}.Finite) ∧
        auxDef_13087 D.L D.y₀ Γ) from
    ⟨fun b n L J Γ m a => let ⟨r, θ, 𝒯, B⟩ := b ⟨n, L, J, m⟩ 3 three_pos dvd_rfl; (h _ r θ 𝒯 Γ B a).1,
      fun b n L J Γ m a => let ⟨r, θ, 𝒯, B, o⟩ := b ⟨n, L, J, m⟩; (h _ r θ 𝒯 Γ B a).imp_right fun u => u o⟩
  intro D r θ 𝒯 Γ B ar
  obtain ⟨Λ, g1, aux_sym_2187, le, aux_sym_4912, nm, c, c', n0, n, gen, sp, e⟩ := aux_sym_6199 n1 aux_sym_6806 p2 lv aux_sym_10622 aux_sym_9982 ho aux_sym_6886 aux_sym_4243 sp B ar
  have mv : ∀ S, AuxNs5216 D.L D.y₀ Λ S → ∀ γ ∈ D.aux_sym_5807 1, AuxNs5216 D.L D.y₀ Λ (aux_sym_47 γ '' S) := by
    rintro _ ⟨U, a, b, rfl⟩ γ g
    obtain ⟨U', a', e⟩ := aux_eq_lem_7843 lv g a
    exact ⟨U', a', e ▸ b.image _, (aux_eq_lem_16542 nm g _).trans (congrArg _ e)⟩
  have nb : ∀ p ∈ D.X, D.aux_sym_5787 ⊥ p := fun p u => ⟨u, fun _ _ _ v => by rw [(Submodule.mem_bot ℚ).1 v, mulVec_zero]; rfl,
    fun x v => by
      rw [(Submodule.mem_bot ℚ).1 v, show aux_sym_8218 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
      exact zero_mem _⟩
  have : Countable (aux_sym_5898 D.n) := Function.Surjective.countable
    (f := fun s : Finset (aux_sym_3583 D.n ℚ) => Submodule.span ℚ (s : Set (aux_sym_3583 D.n ℚ))) fun U => IsNoetherian.noetherian U
  have aux_sym_7098 : aux_sym_9078.F.auxDef_10868 D.X (aux_sym_3597 D Λ) (AuxNs5216 D.L D.y₀ Λ) := AuxNs383.aux_sym_5238.aux_sym_218 gen
    ((countable_range fun U => aux_sym_1032 Λ (aux_sym_108 D.L D.y₀ U)).mono fun _ h => h.imp fun _ e => e.2.2.symm) (by
      rintro _ ⟨U, a, ⟨x, b⟩, rfl⟩
      obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_lem_13982 ⟨b.1, a, b.2⟩
      rw [aux_sym_5555]
      exact sp U x aux_sym_5336) fun p u => by
      obtain ⟨-, a, b⟩ := (aux_sym_10256 D ⊥ p (nb p u)).2.2.2.2.1
      refine ⟨aux_sym_1032 Λ (aux_sym_108 D.L D.y₀ (D.aux_decl_364 p)), ⟨⟨_, a, ⟨p, u, b⟩, rfl⟩, subset_of_subgroup_lem_4 _ _ ⟨u, b⟩⟩, ?_⟩
      rintro _ ⟨⟨U, a, -, rfl⟩, γ, v, x, t, e⟩ _ ⟨δ, v', y, t', rfl⟩
      obtain ⟨U', a', e'⟩ := aux_eq_lem_7843 lv (g1 (le v)) a
      obtain ⟨z, w, rfl⟩ := e'.ge ⟨t'.1, Submodule.span_mono (image_mono
        (show D.aux_decl_364 p ≤ U' from sInf_le ⟨a', (e'.le ⟨x, t, e.symm⟩).2⟩)) t'.2⟩
      exact ⟨δ * γ, mul_mem v' v, z, w, (aux_sym_10662 _ _ z).symm⟩
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065⟩ := aux_sym_7971 _ _ (fun γ : Γ => aux_sym_47 γ.1) ⊤ D.X (aux_sym_3597 D Λ) (aux_sym_3597 D Γ) _ (AuxNs5216 D.L D.y₀ Γ) n c'.act c'.aux_sym_6762
    c'.cl (fun S h γ _ => mv S h _ (g1 γ.2)) (fun S => by simpa only [aux_sym_4919] using aux_lem_31090 le S) aux_sym_7098
  have op := fun o => aux_sym_4065 (c.opt n1 n (fun S h γ _ => mv S h _ (aux_sym_2187 γ.2)) (fun S => by simpa only [aux_sym_4919] using aux_lem_31090 aux_sym_4912 S) aux_sym_7098 o)
  unfold auxDef_3 auxDef_13087 auxDef_552 auxDef_1201 aux_sym_3781 dim aux_decl_20 auxDef_14139
  rw [e]
  refine ⟨⟨fun y u => ?_, aux_sym_9620.1, ?_, aux_sym_9620.2⟩, fun o => ⟨op o, aux_sym_6544 _ _ _ _ aux_sym_1323 aux_sym_9620 (op o)⟩⟩
  · have := aux_sym_1492 _ (sp ⊥ y (nb y u))
    rw [aux_sym_4919, aux_lem_19605 le, show aux_sym_1032 Γ (D.aux_sym_179 ⊥ y) = {x | ∃ γ ∈ Γ, x = aux_sym_47 γ y} from Set.ext fun _ =>
      ⟨fun ⟨γ, g, x, v, w⟩ => ⟨γ, g, sub_eq_zero.1 ((one_mulVec _).symm.trans (aux_lem_31391 (V := ⊥) 1 (fun _ t => by
        rw [(Submodule.mem_bot ℚ).1 t, one_mulVec]; exact funext fun _ => Rat.cast_zero) v.2)) ▸ w⟩,
        fun ⟨γ, g, w⟩ => ⟨γ, g, y, aux_mem_lem_1481 (nb y u), w⟩⟩] at this
    exact this
  · have t : aux_sym_4713 (⊤ : aux_sym_5898 D.n) = ⊤ := eq_top_iff.2 ((Pi.basisFun ℝ _).span_eq.ge.trans (Submodule.span_mono
      (range_subset_iff.2 fun i => ⟨Pi.single i 1, trivial, funext fun j => by
        simp [aux_sym_8218, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)))
    obtain ⟨a, b⟩ := al D 3 _ θ 𝒯 three_pos dvd_rfl B ⊤ _ ⟨aux_sym_363 D, fun _ _ _ _ => trivial, fun _ _ => t.ge trivial⟩
    rw [show D.aux_sym_179 ⊤ D.y₀ = D.X from sep_eq_self_iff_mem_true.2 fun _ _ => t.ge trivial,
      of_subgroup_lem_10.2 fun γ g x => aux_sym_9938 lv g] at a b
    have := ((n1 _ _ _ n0).2.2.2.2 _ a).1
    rw [b, AuxStruct54.aux_sym_5355, t, top_inf_eq, AuxNs383.aux_sym_5238.aux_eq_lem_3999 c.cl n1 n c.act c.aux_sym_6762 (AuxNs383.aux_sym_5238.aux_subset_lem_46 c.act subset_rfl), ← aux_sym_4257] at this
    exact this

end aux_sym_6671.AuxStruct23
