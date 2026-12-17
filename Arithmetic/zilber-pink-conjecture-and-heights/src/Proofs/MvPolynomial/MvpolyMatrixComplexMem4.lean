import Proofs.IntermediateField.IntermediateFieldMvpolyPoly143

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem complex_dist_mem_of_finset_lem (G : AuxStruct184) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : F.AuxNs400 X θ 𝒯)
    {T : ℂ → A} (aux_sym_10146 : aux_sym_8435 fun t => θ (T t)) {i₀ : κ} (h1 : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ X ∧ θ (T t) i₀ ≠ 0) : ∃ W,
      F.auxDef_14139 X (F.aux_sym_4243 θ) W ∧ T 0 ∈ W ∧ (∀ V, F.aux_sym_223 X (F.aux_sym_4243 θ) V → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ V) → W ⊆ V) ∧
        mvpolyComplexDistDef_12 (F.dim X (F.aux_sym_4243 θ) W) fun t => F.aux_sym_138 θ i₀ (T t) := by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := G.f.fld_710 _ _ _ θ 𝒯 m
  have hW := aux_sym_5336 (T '' ball 0 1) (Set.image_subset_iff.2 fun t h => (h1 t h).1) ⟨_, 0, z0, rfl⟩ (by
    rintro _ ⟨_, P, -, -, rfl⟩ _ ⟨_, P', -, -, rfl⟩ h
    simp only [Set.forall_mem_image] at h ⊢
    exact (eval_of_mvpoly_complex_lem_15 aux_sym_10146 P).eq_zero_or_eq_zero_of_mul_eq_zero (eval_of_mvpoly_complex_lem_15 aux_sym_10146 P') h (convex_ball _ _).isPreconnected)
  have aux_sym_3055 : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ {τ ∈ X | ∀ f ∈ F.aux_sym_4243 θ, (∀ y ∈ T '' ball 0 1, f y = 0) → f τ = 0} :=
    fun t h => ⟨(h1 t h).1, fun f _ h' => h' _ ⟨t, h, rfl⟩⟩
  refine ⟨_, hW, aux_sym_3055 0 z0, ?_, fun j => ?_⟩
  · rintro _ ⟨𝓕, h1, rfl⟩ h τ hτ
    exact ⟨hτ.1, fun f hf => hτ.2 f (h1 hf) (Set.forall_mem_image.2 fun t ht => (h t ht).2 f hf)⟩
  by_contra h
  refine Nat.not_succ_le_self _ ((((G.f.fld_917 _ _ ((aux_sym_5555 i₀).1 _ hW ⟨_, aux_sym_3055 0 z0, (h1 0 z0).2⟩).1).1 _).2 ⟨j, fun R hR =>
    by_contra fun h0 => h ⟨R, h0, fun t ht => ?_⟩⟩).trans_eq ((G.f.fld_1818 _ _ _ θ 𝒯 m).2 _ i₀ hW ⟨_, aux_sym_3055 0 z0, (h1 0 z0).2⟩).symm)
  have := hR _ ⟨_, ⟨aux_sym_3055 t ht, (h1 t ht).2⟩, rfl⟩
  rwa [aeval_rename] at this
theorem aux_le_lem_9584 (l : aux_sym_3875) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {𝔩 : Lie (g + r)} {p : aux_sym_3628 (g + r)} (a1 : aux_sym_5787 𝔩 p) :
    ∃ 𝔥, aux_sym_7570 𝔥 p ∧ aux_decl_215 g 𝔲 ≤ 𝔥 ∧ 𝔩 ≤ 𝔥 ∧ aux_sym_5355 𝔥 p + aux_sym_5355 (𝔩 ⊓ aux_sym_2974 𝔲 p) p ≤ aux_sym_5355 𝔩 p + aux_sym_5355 (aux_sym_2974 𝔲 p) p := by
  obtain ⟨m1, aux_sym_1112, -⟩ := ((l.fld_1691 g r).2.2 _ a1.1).2.2.2.2.2 𝔲 hu
  have aux_sym_9946 := ((l.fld_256 g r _ _ a1).2.2.2.1 _ (m1.aux_sym_9307 l)).1
  have aux_sym_3185 := fun 𝔨 (h : aux_sym_5787 𝔨 p) => ((l.fld_256 g r _ _ aux_sym_1112).2.2.2.1 _ h).2.2.2.2 (aux_lem_6522 l 𝔲 h.2.1)
  obtain ⟨aux_sym_8362, aux_sym_4723⟩ := aux_sym_3185 _ a1
  obtain ⟨aux_sym_6905, aux_sym_9427⟩ := ((l.fld_256 g r _ _ aux_sym_8362).2.2.2.1 _ (m1.aux_sym_9307 l)).2.2.2.2 (sup_le
    ((((l.fld_1691 g r).2.2 _ a1.1).2.2.2.1 _ aux_sym_8362.2.1).1 aux_sym_8362) (le_sup_left.trans (LieSubalgebra.le_normalizer _)))
  have n1 := (aux_sym_3185 _ aux_sym_9946).2
  have aux_sym_6544 := aux_le_lem_2017 (inf_le_inf_left (aux_decl_215 g 𝔲) (inf_le_left (a := 𝔩) (b := aux_sym_2974 𝔲 p))) p
  have aux_sym_1186 := aux_le_lem_2017 (show aux_decl_215 g 𝔲 ⊔ 𝔩 ⊓ aux_sym_2974 𝔲 p ≤ (aux_decl_215 g 𝔲 ⊔ 𝔩) ⊓ aux_sym_2974 𝔲 p from
    le_inf (sup_le_sup_left inf_le_left _) (sup_le le_sup_right inf_le_right)) p
  exact ⟨_, m1.up le_sup_right aux_sym_6905.2.1, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, by omega⟩
theorem complex_dist_of_eventually_lem (l : aux_sym_3875) {T₁ : ℂ → aux_sym_3628 (g + r)} (h : complexDistDef_15 T₁) {P : aux_sym_3628 (g + r) → Prop} (hP : ∀ᶠ t in 𝓝 0, P (T₁ t))
    (hn : ∃ t ∈ ball (0 : ℂ) 1, T₁ t ≠ T₁ 0) : ∃ T : ℂ → aux_sym_3628 (g + r), complexDistDef_15 T ∧ T₁ 0 = T 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, P (T t)) ∧
      (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧ (∀ a, mvpolyComplexDistDef_12 a (aux_sym_6188 T₁) → mvpolyComplexDistDef_12 a (aux_sym_6188 T)) ∧ ∀ 𝔩 p, aux_sym_5787 𝔩 p →
        (∀ t ∈ ball (0 : ℂ) 1, T t ∈ aux_sym_179 𝔩 p) → ∀ t ∈ ball (0 : ℂ) 1, T₁ t ∈ aux_sym_179 𝔩 p := by
  obtain ⟨ρ, r1, r2⟩ := aux_sym_50 hP
  refine ⟨fun t => T₁ (ρ * t), ⟨of_complex_lem_867 h.1 fun t h => (r1 t h).2, fun t a => h.2 _ (r1 t a).2⟩, by simp, fun t a => (r1 t a).1,
    ?_, fun a b j => (b j).imp fun P c => ⟨c.1, fun t ht => c.2 _ (r1 t ht).2⟩, fun 𝔩 p a b =>
      complex_dist_mem_of_eventually_lem l h a (r2 (T₁ · ∈ aux_sym_179 𝔩 p) b)⟩
  by_contra! a
  obtain ⟨t, t1, t2⟩ := hn
  exact t2 ((complex_dist_lem_7 h).eqOn_of_preconnected_of_eventuallyEq (g := fun _ i j => T₁ 0 i j) analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self one_pos) (r2 (T₁ · = T₁ 0) (by simpa using a)) t1)
theorem aux_lem_19921 {κ : Type} {f : ℂ → κ → ℂ} (h : aux_sym_8435 f) {i : κ} (h0 : f 0 i ≠ 0) : ∀ᶠ t in 𝓝 0, f t i ≠ 0 :=
  (complex_lem_354 h i 0 (mem_ball_self one_pos)).continuousAt.eventually_ne h0
end N
open N

theorem aux_lem_27126 (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) (a : aux_sym_4146) : complexDistDef_21 := fun g =>
    AuxNs1460.mono (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (b.fld_134 g) (b.fld_2453 g)) (a.aux_sym_3832 g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ha⟩, as⟩ r 𝔲 D V Z T₁ hV hT₁ hO aux_sym_5944 hn hr => by
  obtain ⟨c₀, hc⟩ := ((b.aux_sym_9596 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.aux_sym_82 hO.1)
  have c1 := of_complex_lem_331 b hT₁ M
  obtain ⟨T, hT, e0, h1, h2, h3, h4⟩ := complex_dist_of_eventually_lem l hT₁ (P := fun p => (co M p (none, c₀) ≠ 0 ∧ aux_sym_176 D.α (co M p) i₀ ≠ 0) ∧
    (∀ i, aux_sym_176 Z.β (co M p) i ≠ 0 ∧ aux_sym_176 Z.β' (co M p) i ≠ 0) ∧ p ∈ V ∩ Z.Z) (((aux_lem_19921 c1 hc).and (aux_lem_19921 (of_complex_lem_780 c1 D.α) hi)).and
      ((eventually_all.2 fun i => (aux_lem_19921 (of_complex_lem_780 c1 Z.β) (hO.2 i).1).and (aux_lem_19921 (of_complex_lem_780 c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) aux_sym_5944))) hn
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT h2 fun t h => (h1 t h).1.1
  rw [e0] at hr ⊢
  have c2 := of_complex_lem_331 b hT M
  have aux_sym_10146 : aux_sym_8435 fun t => D.θ (T t) := of_complex_lem_780 c2 D.α
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩ := complex_dist_mem_of_finset_lem G (θ := D.θ) D.model aux_sym_10146 fun t h => ⟨hT.2 t h, (h1 t h).1.2⟩
  have aux_sym_10046 : aux_sym_8435 fun t => F.aux_sym_138 D.θ i₀ (T t) := fun i => (aux_sym_10146 i).fun_div (aux_sym_10146 i₀) fun t h => (h1 t h).1.2
  have aux_sym_4544 : aux_sym_8435 fun t => F.aux_sym_138 (co M) (none, c₀) (T t) := fun i => (c2 i).fun_div (c2 _) fun t h => (h1 t h).1.1
  have h_step_39768 := (G.f.fld_1842 _ _ _ _ _ aux_sym_10046 aux_sym_4544 aux_sym_4648).2 fun j => mvpoly_poly_ne_zero_lem_6 k aux_sym_10046 (f := fun t => F.aux_sym_138 (co M) (none, c₀) (T t) j)
    (fun _ => aux_sym_4544 j) fun t ht => of_complex_lem_278 (x := D.θ (T t)) (h1 t ht).1.2
      (((b.fld_1274 g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2 _ j)
  have aux_sym_6135 := a3 (0 + aux_sym_5355 𝔩 (T 0)) _ (finrank_complex_of_submodule_lem_2 G (w := fun _ => Empty.elim) (·.elim) hT.1 (fun j => (j 0).elim)
    fun Δ h => mem_of_complex_dist_lem_3 l h a1 a2) h_step_39768
  have aux_sym_6438 := a3 _ _ (h3 _ (hr 𝔩 a1 (h4 _ _ a1 a2))) h_step_39768
  obtain ⟨𝔥, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := aux_le_lem_9584 l D.symm a1
  have aux_sym_9878 := (ha r 𝔲 D).2 _ _ n1 aux_sym_6544
  have aux_sym_6223 := AuxNs462.finrank_eq_lem_9 l (ha r 𝔲 D) a1.1
  have aux_sym_9923 : D.aux_sym_1043 _ := ⟨_, _, n1, aux_sym_6544, rfl⟩
  refine ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490 V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => (D.aux_lem_17863 G (((ha r 𝔲 D).1.least τ
    (aux_sym_4359 aux_sym_3055.1 hτ)).2 ⟨aux_sym_9923, aux_sym_9490 _ ((ha r 𝔲 D).1.sub _ aux_sym_9923).1.1 (fun t h => aux_mem_lem_2483 _ (aux_subset_lem_45 aux_sym_1186 _ (a2 t h))) hτ⟩)).trans ?_⟩
  simp only [AuxNs462.aux_sym_3558, AuxNs462.aux_sym_4243] at aux_sym_9878 aux_sym_6223 ⊢
  omega
end aux_sym_2832
