import Proofs.MvPolynomial.MvpolyMatrixFinrankIff4

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open aux_sym_6671 aux_sym_6671.L AuxNs1671.L AuxNs6218 aux_sym_9078.F Module Matrix Metric Filter Topology
open aux_sym_2832 (AuxNs1460.mono AuxNs1460.aux_decl_400)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r}

open aux_sym_2832 aux_sym_9078 Complex in
theorem aux_mem_lem_654 (a : AuxStruct182) (hu : aux_sym_7288.aux_sym_9860 𝔲) {𝔥 : aux_sym_9078.Lie (g + r)} {T₀ : aux_sym_3628 (g + r)} (h : aux_sym_2832.aux_sym_5787 𝔥 T₀) : aux_sym_2832.aux_sym_5787 (aux_decl_215 g 𝔲 ⊔ 𝔥) T₀ ∧
    ∀ T ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲 ⊔ 𝔥) T₀, ∃ T' ∈ aux_sym_2832.aux_sym_179 𝔥 T₀, T ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T' := by
  have l := a.l
  obtain ⟨a1, -, a3, -⟩ := l.aux_sym_1008 g r
  have nm := aux_lem_6522 l 𝔲 h.2.1
  refine ⟨(((l.fld_256 g r _ _ (((l.fld_1691 g r).2.2 _ h.1).2.2.2.2.2 𝔲 hu).2.1).2.2.2.1 _ h).2.2.2.2 nm).1, fun T w => ?_⟩
  have hT := w.1
  obtain ⟨h_step_36266, e⟩ : ∃ h_step_36266 : aux_sym_9078.Lie (g + r), h_step_36266.toSubmodule = (aux_decl_215 g 𝔲).toSubmodule ⊔ 𝔥.toSubmodule :=
    ⟨⟨_, fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem (add_mem ((aux_decl_215 g 𝔲).lie_mem ha hc) ((LieSubalgebra.mem_normalizer_iff' _ _).1
        (nm hd) _ ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (nm hb) _ hc)) (𝔥.lie_mem hb hd)⟩, rfl⟩
  have l1 : aux_decl_215 g 𝔲 ⊔ 𝔥 ≤ h_step_36266 := sup_le (fun _ h => e.ge (Submodule.mem_sup_left h)) fun _ h => e.ge (Submodule.mem_sup_right h)
  obtain ⟨Y, aux_sym_2778, Y', y2, h_step_28263⟩ := Submodule.mem_sup.1 ((Submodule.span_le (p := aux_sym_2832.aux_sym_13 (aux_decl_215 g 𝔲) ⊔ aux_sym_2832.aux_sym_13 𝔥)).2 (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (e.le hA)
    rw [show aux_sym_2832.toC (a + b) = aux_sym_2832.toC a + aux_sym_2832.toC b from Matrix.ext fun i j => Rat.cast_add _ _]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)) (aux_lem_27600 l1 w.2))
  have z : ∀ t (S S' : AuxNs4330 r ℂ), aux_sym_241 0 0 (0 : aux_sym_8656 g r ℂ) S + t • aux_sym_241 0 0 (0 : aux_sym_8656 g r ℂ) S' = aux_sym_241 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : aux_sym_241 0 0 (0 : aux_sym_8656 g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, aux_sym_8407, rfl⟩ : ∃ S : AuxNs4330 r ℂ, S.IsSymm ∧ Y = aux_sym_241 0 0 0 S := by
    clear h_step_28263
    induction aux_sym_2778 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (hu S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (aux_sym_7858 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (aux_sym_7858 g r).surjective j <;>
        simp [aux_sym_2832.toC, aux_sym_241, aux_sym_7739]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, -⟩ := (l.fld_558 g r).2.1 _ hT.2 (aux_sym_4028 T) _ (((l.fld_558 g r).1 T hT).2.1.add (aux_sym_8407.smul (I / 2)))
  have aux_sym_4544 := (l.aux_sym_8447 g r _ c1).2.2.1
  rw [c2, aux_sym_10146, aux_sym_10046, smul_add, add_sub_right_comm, smul_smul, show 2 * I * (I / 2) = -1 by linear_combination I_mul_I] at aux_sym_4544
  have aux_sym_6327 := aux_sym_4544.trans (Eq.trans (by simp [aux_sym_358]) ((congrArg (· + (-1 : ℂ) • aux_sym_241 0 0 0 S) (l.aux_sym_8447 g r T hT).2.2.1).trans
    (a1 ℂ _ _ _ _ _ _ _ _ _).1).symm)
  exact ⟨_, ⟨c1, by rw [aux_sym_6327, add_sub_right_comm, ← h_step_28263]; simpa using y2⟩, hT, by rw [aux_sym_6327]; simpa using aux_sym_2778⟩

theorem aux_sym_4594 (x : B.P r) : B.aux_decl_311 x ∘ (B.e ∘ .inr) = x.2 := funext fun i => aux_eq_lem_11551 i
theorem aux_iff_lem_993 {𝔩 : aux_sym_9078.Lie (g + r)} {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ aux_sym_179 (𝔩, aux_sym_6869 (B.e ∘ .inr) ⊥) x ↔ z.1 ∈ aux_sym_2832.aux_sym_179 𝔩 x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  have e : (B.aux_decl_311 z - B.aux_decl_311 x) ∘ (B.e ∘ .inr) = z.2 - x.2 := by rw [← aux_sym_4594 z, ← aux_sym_4594 x]; rfl
  refine ⟨fun u => ?_, fun u => ⟨aux_lem_4089 ⟨w.1, u ▸ h.2⟩, aux_iff_lem_2020.2 (by rw [e, u, sub_self]; exact zero_mem _)⟩⟩
  have := aux_iff_lem_2020.1 u.2
  rw [e] at this
  exact sub_eq_zero.1 (aux_lem_2528.le this)

theorem aux_lem_11340 (a : AuxStruct182) (x₀ : AuxStruct44) (aux_sym_3798 : auxDef_4049) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (aux_sym_3490 : auxDef_4440) (aux_sym_10135 : finrankSubfieldComplexDef) (aux_sym_1403 : auxDef_4306) (al : auxDef_11638) : auxDef_13669 := by
  intro g
  refine AuxNs1460.mono (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (aux_sym_10135 g) (al g)) (AuxNs1460.aux_decl_400 (aux_sym_1403 g) (aux_sym_1285 a aux_sym_3798 aux_sym_10135 al g)))
    (AuxNs1460.aux_decl_400 (a.b.fld_134 g) (a.a.aux_sym_3832 g))) ?_
  rintro M M0 ⟨⟨⟨aux_sym_10135, al⟩, aux_sym_1403, a0⟩, ⟨c, h_step_53088, hg⟩, as⟩ r 𝔲 𝒟 h3 B κ _ θ 𝒯 b V hV ⟨_, y⟩ aux_sym_1632 aux_sym_9867 T₁ hT₁ rfl h1 h2 t₀ t1
  obtain ⟨⟨h_step_43110, m₀⟩, aux_sym_10135, -⟩ := aux_sym_10135 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  have sep := (aux_sym_1403 r 𝔲 𝒟 h3 B κ θ 𝒯 b).2
  replace al := al r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace a0 := a0 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  refine by_contra fun t2 => aux_sym_9867 ?_
  have hp := aux_sym_2832.N.aux_sym_4359 hV aux_sym_1632
  obtain ⟨c₀, hc⟩ := ((a.b.aux_sym_9596 g r M c h_step_53088 hg).off _ hp.1).2 none
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 (b.model.ne _ hp.2)
  replace hj : θ y j₀ ≠ 0 := hj
  obtain ⟨T, hT, e0, r1, r2, aux_sym_1252, aux_sym_8663⟩ := aux_sym_2832.N.complex_dist_of_eventually_lem a.l hT₁ (P := fun Z => aux_sym_2832.co M Z (none, c₀) ≠ 0 ∧ (Z, y) ∈ V)
    ((aux_sym_2832.N.aux_lem_19921 (aux_sym_2832.N.of_complex_lem_331 a.b hT₁ M) hc).and (eventually_of_mem (ball_mem_nhds _ one_pos) h1))
    ⟨t₀, t1, fun e => t2 (by rw [e]; exact aux_sym_2832.aux_mem_lem_1481 _ hp.1)⟩
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT r2 fun t h => (r1 t h).1
  obtain ⟨W, aux_sym_3055, -, aux_sym_9490, aux_sym_4648⟩ := aux_sym_2832.N.complex_dist_mem_of_finset_lem a.G m₀ (T := fun t => ((T t, y) : B.P r))
    (fun i => (aux_sym_2832.N.of_complex_lem_331 a.b hT M i.1).mul_const (θ y i.2)) (i₀ := ((none, c₀), j₀))
    fun t h => ⟨⟨hT.2 t h, hp.2⟩, mul_ne_zero (r1 t h).1 hj⟩
  have aux_sym_6438 := a3 1 _ (aux_sym_1252 _ h2) fun j => (aux_sym_4648 fun i => (j i, j₀)).imp fun P u => ⟨u.1, fun t ht => by
    simpa only [aux_sym_138, aux_sym_2838, mul_div_mul_right _ _ hj] using u.2 t ht⟩
  rw [← e0] at a1 a2 aux_sym_6438
  have aux_sym_6170 : B.E.aux_sym_5787 (aux_sym_6869 (B.e ∘ .inr) ⊥) (B.aux_decl_311 (T₁ 0, y)) := (aux_lem_3101 B.aux_sym_10405).aux_sym_9307 (aux_lem_4089 hp) (by rw [aux_sym_4594]; exact aux_lem_18342 hp.2)
  have n : aux_sym_5787 (B := B) (𝔩, aux_sym_6869 (B.e ∘ .inr) ⊥) (T₁ 0, y) := ⟨a1, aux_sym_6170⟩
  have aux_sym_6135 := (aux_sym_3490 g r B _ _ ⊥ n fun v => Iff.of_eq (congrArg (· ∈ (⊥ : aux_sym_5898 B.D.n)) (funext fun i => (aux_eq_lem_11551 i).symm))).2
  rw [aux_eq_zero_lem_1497] at aux_sym_6135
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := a0 _ _ n
  have h_step_35953 : W = aux_sym_1032 M (aux_sym_179 (B := B) (𝔩, aux_sym_6869 (B.e ∘ .inr) ⊥) (T₁ 0, y)) := by_contra fun ne => by
    have := ((a.G.f.fld_1254 _ _ _ (a.G.f.fld_1818 _ _ _ _ _ m₀).1).2.2.2.2 W aux_sym_3055).2 _ aux_sym_7014
      ((aux_sym_9490 _ aux_sym_7014.1 fun t h => aux_mem_lem_2483 ((aux_iff_lem_993 hp).2 ⟨a2 t h, rfl⟩)).ssubset_of_ne ne)
    dsimp only at aux_sym_6135
    omega
  have h_step_12309 := h_step_35953.ge.trans (aux_sym_9490 V (((aux_sym_10135 ⊤).1 V).1 hV).1 fun t h => (r1 t h).2)
  obtain ⟨s1, s2⟩ := aux_mem_lem_654 a 𝒟.symm a1
  have n' : aux_sym_5787 (B := B) (aux_sym_2832.aux_decl_215 g 𝔲 ⊔ 𝔩, aux_sym_6869 (B.e ∘ .inr) ⊥) (T₁ 0, y) := ⟨s1, aux_sym_6170⟩
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := al _ _ n' le_sup_left
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := ((l1 g r B).2 _ _).2 n'
  obtain ⟨u1, aux_sym_8753, aux_sym_10939, -⟩ := (l1 g r B).1 𝔲 𝒟.symm _ hp
  have nm := fun x hx => (((l1 g r B).2 _ x).1 ((l1 g r B).1 𝔲 𝒟.symm x hx).1).1
  refine ⟨_, aux_sym_1323, aux_mem_lem_2483 aux_sym_5336, fun z hz => ?_, not_lt.1 fun lt => t2 (aux_sym_8663 _ _ aux_sym_8753.1 (fun t h => ?_) t₀ t1), fun z hz => ?_⟩
  · have aux_sym_10236 := aux_sym_2832.N.aux_sym_4359 aux_sym_1323.1 hz
    obtain ⟨γ, i, δ, d, z₁, v, e⟩ := hz
    obtain ⟨v1, v2⟩ := (aux_iff_lem_993 hp).1 v
    obtain ⟨Z, v3, aux_sym_5719⟩ := s2 _ v1
    have aux_sym_5944 : (Z, y) ∈ B.X r := ⟨v3.1, hp.2⟩
    exact aux_sym_2832.N.aux_lem_14402 hV (h_step_12309 (aux_mem_lem_2483 ((aux_iff_lem_993 (z := (Z, y)) hp).2 ⟨v3, rfl⟩))) aux_sym_10236
      ((sep _ aux_sym_5944 z aux_sym_10236).2 ⟨γ, i, δ, d, z₁, (aux_lem_8873 a aux_sym_3798 𝒟.symm aux_sym_5944).2 ⟨aux_sym_5719, v2⟩, e⟩)
  · refine ((aux_sym_9236 _ aux_sym_8753).2.2.2.2 ?_ ((aux_iff_lem_993 (z := (T t, y)) hp).2 ⟨aux_sym_2832.aux_subset_lem_45 le_sup_right _ (a2 t h), rfl⟩)).1
    rw [inf_eq_right.2 (show ((aux_sym_2832.aux_decl_215 g 𝔲, ⊥) : B.L r) ≤ _ from ⟨le_sup_left, bot_le⟩), aux_sym_10939]
    omega
  · obtain ⟨γ, i, δ, d, z₁, v, rfl⟩ := hz
    obtain ⟨m1, -, aux_sym_1112⟩ := aux_eq_lem_825 aux_sym_8424 l1 𝒟.symm (aux_sym_2832.aux_sym_9218 a.l i) (aux_sym_10111 x₀.lv _ h3 d) (aux_sym_5555 v)
    have aux_sym_2778 := (al _ _ (nm _ m1) le_sup_right).2
    have y2 := (al _ _ (nm _ hp) le_sup_right).2
    have h_step_28263 := (aux_sym_3657 z₁ v).2.2.2 𝔲 le_sup_left
    have aux_sym_9215 := (((((l1 g r B).2 _ _).2 (aux_sym_9236 _ (nm _ hp)).1).2.2.2 _ aux_sym_8753).2.2.1)
    rw [inf_eq_right.2 (show ((aux_sym_2832.aux_decl_215 g 𝔲, ⊥) : B.L r) ≤ _ from ⟨le_inf le_sup_left le_sup_right, bot_le⟩), aux_sym_10939] at aux_sym_9215
    exact (by omega : ∀ s s' w u m m' m₁ k k', s + u = m → s' + u = m' → m = m₁ → m₁ + k ≤ m' + k' → u ≤ k → w + u = k' → s ≤ s' + w)
      _ _ _ _ _ _ _ _ _ aux_sym_2778 y2 aux_sym_1112 h_step_28263 aux_sym_9215 aux_sym_1492
end AuxNs1671
