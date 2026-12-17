import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq42

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.C
open Matrix Complex aux_sym_9078 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_lem_18736 (T : aux_sym_3628 (g + r)) : aux_sym_2974 ⊥ T = aux_decl_364 T :=
  sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h]))
theorem aux_eq_lem_15556 (τ : aux_sym_3628 g) (v : aux_sym_8656 g r ℝ) (s S : aux_sym_3628 r) : aux_sym_283 τ v (S + s) = aux_sym_283 τ v s + aux_sym_161 g S := by
  ext i j
  simp only [aux_sym_283, aux_sym_161, reindex_apply, submatrix_apply, Matrix.add_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;> simp
  ring
theorem aux_eq_lem_6941 (τ : aux_sym_3628 g) (v : aux_sym_8656 g r ℝ) (s : aux_sym_3628 r) : aux_sym_358 (aux_sym_283 τ v s) = τ := by ext i j; simp [aux_sym_358, aux_sym_283]
theorem aux_lem_6210 {U : Sub r} (h : ∀ S ∈ U, S.IsSymm) {S : aux_sym_3628 r} (m : S ∈ aux_sym_9204 ℂ U) : S.IsSymm := by
  induction m using Submodule.span_induction with
  | mem x hx => obtain ⟨A, a, rfl⟩ := hx; exact (h A a).map _
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem aux_sym_8210 : aux_sym_2941 (0 : AuxNs196 g ℚ) := by simp [aux_sym_2941]
def aux_sym_78 (S : aux_sym_3628 r) (o : aux_sym_6554 r) : ℂ := (fun j => (aux_sym_317 o j : ℂ)) ⬝ᵥ S *ᵥ (fun j => (aux_sym_317 o j : ℂ)) / 2
theorem aux_lem_29386 {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) :
    co M T ≠ 0 := fun e => let ⟨c, hc⟩ := (aux_sym_9404.off T h).2 none; hc (congrFun e _)
theorem aux_lem_11905 (aux_sym_8407 : aux_sym_10729) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Φ : E → aux_sym_3628 (g + r)} {w : E}
    (h : ∀ i j, AnalyticAt ℂ (fun w => Φ w i j) w) (m : Φ w ∈ aux_sym_10858 g r) (M : ℕ) (k : aux_sym_3063 g r M) :
    AnalyticAt ℂ (fun w => co M (Φ w) k) w :=
  AnalyticAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of T') k) (f := fun w i j => Φ w i j)
    (((aux_sym_8407 g r).1 _ m).2.2.1 _) (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j)
theorem aux_eq_lem_8891 (aux_sym_8407 : aux_sym_10729) {M : ℕ} {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) (c : aux_sym_6119 g M) :
    co M T (none, c) = aux_sym_9136 M (aux_sym_358 T) c := (((aux_sym_8407 g r).1 T h).2.2.2 M (none, c)).2

variable (G : AuxStruct184) (l : aux_sym_3875)
include l
theorem aux_eq_lem_15581 (aux_sym_8407 : aux_sym_10729) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) {S : aux_sym_3628 r} (hS : S.IsSymm) :
    T + aux_sym_161 g S ∈ aux_sym_10858 g r ∧ ∀ M k, co M (T + aux_sym_161 g S) k = ex (aux_sym_78 S k.1) * co M T k := by
  obtain ⟨-, a, -, e⟩ := (l.fld_558 g r).1 T h
  obtain ⟨m, e1, e2, aux_sym_7858, -⟩ := (l.fld_558 g r).2.1 (aux_sym_358 T) h.2 (aux_sym_4028 T) _ (a.add hS)
  rw [e]
  refine ⟨m, fun M k => ?_⟩
  rw [(((aux_sym_8407 g r).1 T h).2.2.2 M k).1, (((aux_sym_8407 g r).1 _ m).2.2.2 M k).1, e1, e2, aux_sym_7858,
    add_mulVec, dotProduct_add, add_div, aux_lem_32162, aux_sym_78]
  ring
theorem aux_iff_lem_698 {A : AuxNs196 (g + r) ℚ} : auxDef_2505 A ↔ ∃ c a v S, aux_sym_2941 a ∧ S.IsSymm ∧ A = aux_sym_241 c a v S :=
  ⟨fun ⟨a, c, h⟩ => ⟨-c, ((l.aux_sym_1008 g r).2.1 ℚ A (-c)).1 ⟨a, by rwa [neg_neg]⟩⟩,
    fun ⟨c, h⟩ => let ⟨a, b⟩ := ((l.aux_sym_1008 g r).2.1 ℚ A c).2 h; ⟨a, _, b⟩⟩
theorem aux_lem_23128 (b : aux_sym_8656 g r ℚ) {c : AuxNs4330 r ℚ} (h : c.IsSymm) : aux_decl_405 (aux_sym_175 1 b c) :=
  (((l.fld_164 g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, h, rfl⟩
theorem aux_eq_lem_4801 {α : AuxNs196 (g + r) ℚ} (h : aux_decl_405 α) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    aux_sym_5355 (aux_decl_364 (complexDef_601 α T)) (complexDef_601 α T) = aux_sym_5355 (aux_decl_364 T) T ∧ ∀ T', aux_sym_7570 (aux_decl_364 T) T' → aux_sym_7570 (aux_decl_364 (complexDef_601 α T)) (complexDef_601 α T') := by
  have := ((l.fld_664 g r α h).2.2.2 _ _ ((l.fld_664 g r α h).2.2.1 ⊥ T hT)).2.2
  rw [aux_lem_18736, aux_lem_18736] at this
  exact ⟨(this T hT).2.2.2, fun T' a => (this T' a.1).2.1 a⟩
include G
theorem aux_eq_lem_13894 (b : aux_sym_8656 g r ℚ) {c : AuxNs4330 r ℚ} (h : c.IsSymm) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (v : aux_sym_8656 g r ℝ) {s : aux_sym_3628 r}
    (hs : s.IsSymm) : complexDef_601 (aux_sym_175 1 b c) (aux_sym_283 τ v s) = aux_sym_283 τ (v + aux_sym_4062 b) (s + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) v)) := by
  rw [((l.fld_558 g r).2.1 τ hτ v s hs).2.2.2.2 1 (one_mem _) b c h, ((G.f.fld_1768 g).2.2.1 τ).1,
    show toR (1 : AuxNs196 g ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul]
theorem aux_sym_6549 : ∃ 𝔯 : Lie (g + r), ∀ T ∈ aux_sym_10858 g r, aux_sym_5787 𝔯 T ∧ (∀ T' ∈ aux_sym_10858 g r, aux_sym_358 T' = aux_sym_358 T → T' ∈ aux_sym_179 𝔯 T) ∧
    aux_sym_5355 (𝔯 ⊓ aux_decl_364 T) T + sd (aux_sym_358 T) ≤ aux_sym_5355 (aux_decl_364 T) T := by
  obtain ⟨𝔭, hp, h_step_13091⟩ := (l.fld_1691 g r).2.1
  refine ⟨mk true ⊥ (aux_decl_233 𝔭) (aux_decl_287 𝔭), fun T hT => ?_⟩
  have am := ((l.fld_1691 g r).2.2 T hT).1
  have h7 := (l.fld_2166 g r T hT).2.2.1
  obtain ⟨aux_sym_9805, -, -, a7⟩ := h7 𝔭 (fun A h => (hp A).1 h)
    (𝔭.le_normalizer ((hp _).2 ((aux_iff_lem_698 l).2 ⟨1, 0, 0, 0, aux_sym_8210, isSymm_zero, rfl⟩)))
  obtain ⟨mem, e0, e1, e2⟩ := (l.aux_sym_1008 g r).2.2.2 true ⊥ (aux_decl_233 𝔭) (aux_decl_287 𝔭)
    ⟨fun A h => (LieSubalgebra.mem_bot A).1 h ▸ aux_sym_8210, aux_sym_9805.2.1,
      fun a h v _ => by rw [(LieSubalgebra.mem_bot a).1 h, Matrix.zero_mul]; exact zero_mem _, aux_sym_9805.2.2.2⟩
  generalize mk true ⊥ (aux_decl_233 𝔭) (aux_decl_287 𝔭) = 𝔯 at *
  have par : ∀ A ∈ 𝔯, auxDef_2505 A := fun A h =>
    let ⟨c, _, a, ha, v, _, S, hS, e⟩ := (mem A).1 h
    (aux_iff_lem_698 l).2 ⟨c, a, v, S, (LieSubalgebra.mem_bot a).1 ha ▸ aux_sym_8210, aux_sym_9805.2.1 S hS, e⟩
  have aux_sym_9307 : aux_decl_364 T ≤ 𝔯.normalizer := fun A h => (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => by
    obtain ⟨c, a, v, S, ha, hS, rfl⟩ := (aux_iff_lem_698 l).1 (am.2.1 A h)
    obtain ⟨c', -, a', ha', v', -, S', hS', rfl⟩ := (mem B).1 hB
    obtain rfl := (LieSubalgebra.mem_bot a').1 ha'
    obtain ⟨-, -, -, aux_sym_4960, aux_sym_1028⟩ := (l.aux_sym_1008 g r).1 ℚ c c' 0 a 0 v v' S S'
    exact (mem _).2 ⟨0, fun _ => rfl, _, by simp, _,
      Submodule.subset_span ((hp _).2 ((aux_iff_lem_698 l).2 ⟨0, 0, _, 0, aux_sym_8210, isSymm_zero, rfl⟩)), _,
      Submodule.subset_span ((hp _).2 ((aux_iff_lem_698 l).2 ⟨0, 0, 0, _, aux_sym_8210,
        (aux_sym_4960.add (hS.smul _)).sub ((aux_sym_9805.2.1 S' hS').smul _), rfl⟩)), aux_sym_1028 ha aux_sym_8210⟩
  have N := (((l.fld_1691 g r).2.2 T hT).2.2.2.1 𝔯 par).2 aux_sym_9307
  have w : aux_sym_237 g r ∈ 𝔯 := (mem _).2 ⟨1, by simp, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩
  obtain ⟨-, aux_sym_8407, aux_sym_6691⟩ := (h7 𝔯 par (𝔯.le_normalizer w)).2.2.2 N
  obtain ⟨N', add⟩ := ((l.fld_256 g r 𝔯 T N).2.2.2.1 _ (am.aux_sym_9307 l)).2.2.2.2 aux_sym_9307
  have w' : aux_sym_237 g r ∈ 𝔯 ⊔ aux_decl_364 T := (le_sup_left : 𝔯 ≤ _) w
  obtain ⟨aux_sym_2646, -, aux_sym_7117, aux_sym_8253⟩ := h7 _ N'.2.1 (LieSubalgebra.le_normalizer _ w')
  refine ⟨N, fun T' h e => ?_, ?_⟩
  · have := (h_step_13091 T hT).2.1.ge h
    rw [(a7 ((h_step_13091 T hT).1.aux_sym_9307 l)).2.1] at this
    rw [aux_sym_8407, e1, e2]
    exact ⟨h, ⟨h.2, by rw [e, sub_self]; exact zero_mem _⟩, this.2.2⟩
  · have s := ((G.f.fld_2942 g _).2.1 _ (((l.fld_2166 g r T hT).2.1 _ _ _ aux_sym_2646).1.1
      (aux_sym_7117 w' ▸ am.up le_sup_right N'.2.1)).1).2.2.2.2.1
    have m1 : aux_decl_233 𝔯 ≤ aux_decl_233 (𝔯 ⊔ aux_decl_364 T) := Submodule.span_mono fun _ h => (le_sup_left : 𝔯 ≤ _) h
    have aux_sym_1112 : aux_decl_287 𝔯 ≤ aux_decl_287 (𝔯 ⊔ aux_decl_364 T) := Submodule.span_mono fun _ h => (le_sup_left : 𝔯 ≤ _) h
    have z : aux_sym_9078.aux_sym_5355 (⊥ : Lie g) (aux_sym_358 T) = 0 := by
      rw [aux_sym_9078.aux_sym_5355, show aux_sym_4713 (⊥ : Lie g) = ⊥ by simp [submoduleDef_92], bot_inf_eq, finrank_bot]
    have := Submodule.finrank_mono m1
    have := Submodule.finrank_mono aux_sym_1112
    have := (aux_sym_8253 N').2.2
    rw [e0, z] at aux_sym_6691
    omega

theorem aux_lem_2724 (k : aux_sym_6675) (aux_sym_8407 : aux_sym_10729) (aux_sym_9404 : aux_sym_7922) (aux_sym_4629 : auxDef_2911) (gc : aux_sym_5553) : aux_sym_2685 := by
  intro g r M c 𝒯 hg T hT
  obtain ⟨𝔯, h_step_2985⟩ := aux_sym_6549 G l (g := g) (r := r)
  have x0 := aux_lem_29386 (aux_sym_9404 g r M c 𝒯 hg) hT
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 x0
  have aux_sym_1123 := of_subfield_complex_lem_17 F.aux_sym_4014 (aux_sym_9136 M (aux_sym_358 T))
  obtain ⟨j, hj⟩ := ((k.hRK _ _ (aux_sym_4696 F.aux_sym_4014 (aux_sym_9136 M (aux_sym_358 T))) _ _ x0 x0).1 c₀ hc _).1 le_rfl
  have le := (h_step_2985 T hT).2.2
  let Y : Lie (g + r) × aux_sym_5458 g → Set (aux_sym_3628 (g + r)) := fun p =>
    {x | aux_sym_7570 p.1 x ∧ aux_sym_358 x = aux_sym_47 p.2.1 (aux_sym_358 T) ∧ co M x c₀ ≠ 0}
  refine (Nat.le_sub_iff_add_le (by omega)).1 (k.fld_1566 _ _ _ ((fun p => (fun x i => co M x (j i) / co M x c₀) '' Y p) ''
    {p | ∃ x ∈ Y p, aux_sym_5355 (𝔯 ⊓ p.1) x ≤ aux_sym_5355 (aux_decl_364 T) T - sd (aux_sym_358 T)}) aux_sym_1123 ((Set.to_countable _).image _) ?_ fun t ht => ?_)
  · rintro _ ⟨p, ⟨x, hx, d⟩, rfl⟩
    obtain ⟨n, s, -⟩ := h_step_2985 x hx.1.1
    obtain ⟨n', e, -⟩ := (l.fld_256 g r 𝔯 x n).2.2.2.1 _ (hx.1.aux_sym_9307 l)
    obtain ⟨D, Φ, Ξ, h⟩ := l.fld_1393 g r _ x n'
    refine ⟨_, d, {w ∈ D | Φ w ∈ Y p}, fun w i => co M (Φ w) (j i) / co M (Φ w) c₀, fun w hw =>
      analyticAt_pi_iff.2 fun i => (aux_lem_11905 aux_sym_8407 (fun a b => h.aux_sym_5420 a b w hw.1) hw.2.1.1 M _).div
        (aux_lem_11905 aux_sym_8407 (fun a b => h.aux_sym_5420 a b w hw.1) hw.2.1.1 M _) hw.2.2.2, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := h.op.2.2.2.2.ge (e.ge ⟨s y hy.1.1 (hy.2.1.trans hx.2.1.symm), hx.1.aux_lem_26489.2 hy.1⟩)
      exact ⟨w, ⟨hw, hy⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hw.2, rfl⟩
  · obtain ⟨σ, fx, hσ⟩ := (G.f.fld_2850 _ aux_sym_1123).1 _ _ t hj ht
    obtain ⟨x, u, mk, -, hx, par⟩ := gc g r M hg.aux_sym_5190.1 hg.aux_sym_7594 σ (fx _ ((le_sup_left : F.aux_sym_4014 ≤ _) (aux_mem_lem_50 hg.aux_sym_5190.1))) T hT
    obtain ⟨γ, -, hγ⟩ := hg.base.sep (aux_sym_358 T) hT.2 (aux_sym_358 x) hx.2 (aux_lem_29024
      (of_ring_hom_complex_lem_8 ((G.f.fld_1605 g M 𝒯 hg.aux_sym_5190).2.2.2.1 _ hT.2) fx) (par.imp fun s h => ⟨h.1, funext fun i => by
        rw [← aux_eq_lem_8891 aux_sym_8407 hx, h.2, Pi.smul_apply, Pi.smul_apply, aux_eq_lem_8891 aux_sym_8407 hT]; rfl⟩))
    have m : x ∈ Y (aux_decl_364 x, γ) := ⟨((l.fld_1691 g r).2.2 x hx).1, hγ, by
      obtain ⟨s, s0, e⟩ := par
      rw [e]; exact mul_ne_zero s0 ((map_ne_zero σ).2 hc)⟩
    have e1 := (aux_sym_4629 g r σ T x u ⊥ mk fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero).1
    have e2 := (G.conj g σ _ _ _ mk.pure).1
    have aux_sym_7858 := (h_step_2985 x hx).2.2
    rw [aux_lem_18736, aux_lem_18736] at e1
    exact ⟨_, ⟨_, ⟨x, m, by dsimp only; omega⟩, rfl⟩, x, m, funext fun i => by
      rw [← hσ, map_div₀]; exact aux_lem_30461 par _ _⟩

theorem aux_lem_17975 (k : aux_sym_6675) (aux_sym_8407 : aux_sym_10729) (aux_sym_9404 : aux_sym_7922) (aux_sym_7125 : aux_sym_2685) : auxDef_11148 := by
  intro g r M c 𝒯 hg 𝔥 T a
  obtain ⟨v₀, s₀, aux_sym_4960, hw⟩ := (l.fld_2166 g r T a.1).1
  obtain ⟨m₁, -, mul⟩ := (l.aux_sym_8447 g r T a.1).2.2.2 _ (aux_lem_23128 l v₀ aux_sym_4960)
  have pβ := aux_lem_23128 l (-v₀) aux_sym_4960.neg
  have e := mul _ pβ
  rw [(((l.fld_164 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, show aux_sym_175 (1 * 1) _ _ = aux_sym_175 1 (0 : aux_sym_8656 g r ℚ) 0 by simp [aux_sym_6869],
    ((l.fld_164 g r).1 ℚ).2.1, ((G.f.fld_1768 _).2.2.1 T).1] at e
  generalize complexDef_601 (aux_sym_175 1 v₀ s₀) T = T₁ at m₁ hw e
  have am := ((l.fld_1691 g r).2.2 T₁ m₁).1
  obtain ⟨aux_sym_9805, -, eq, -⟩ := (l.fld_2166 g r T₁ m₁).2.2.1 _ am.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨a0, a1, a2⟩ := ((l.fld_2166 g r T₁ m₁).2.1 _ _ _ aux_sym_9805).1.1 (eq hw ▸ am)
  have up := (aux_eq_lem_4801 l pβ m₁).2
  rw [← e] at up
  obtain ⟨e1, aux_sym_8929, -⟩ := (l.fld_558 g r).1 T₁ m₁
  rw [← e1, aux_eq_lem_13894 G l _ aux_sym_4960.neg (τ := aux_sym_358 T₁) m₁.2 _ aux_sym_8929] at e
  have := map_mem_closure (f := fun p : aux_sym_3628 g × aux_sym_8656 g r ℝ × aux_sym_3628 r =>
      aux_sym_283 p.1 (p.2.1 + aux_sym_4062 (-v₀)) (p.2.2 + aux_sym_267 (aux_sym_4062 (-s₀) + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 (-v₀)) p.2.1)))
    (t := {T' ∈ aux_sym_179 𝔥 T | ∀ c₀ k, co M T' k / co M T' c₀ ∈ F.aux_sym_4014}) (x := (aux_sym_358 T₁, aux_sym_4028 T₁, aux_sym_9323 T₁))
    (s := {x ∈ aux_sym_108 (aux_decl_421 (aux_decl_364 T₁)) | aux_sym_3590 x} ×ˢ (aux_sym_4062 '' aux_decl_233 (aux_decl_364 T₁)) ×ˢ {s ∈ aux_sym_9204 ℂ (aux_decl_287 (aux_decl_364 T₁)) | ∀ i j, s i j ∈ aux_sym_9478})
    ((l.fld_558 g r).2.2.2.2.2.1.comp (f := fun p : aux_sym_3628 g × aux_sym_8656 g r ℝ × aux_sym_3628 r => (_, _, _))
      (continuous_fst.prodMk (Continuous.prodMk (by fun_prop)
        (continuous_snd.snd.add (Continuous.matrix_map (by unfold aux_sym_6869; fun_prop) continuous_ofReal))))) ?_ ?_
  · rwa [← e] at this
  · rw [closure_prod_eq, closure_prod_eq]
    refine ⟨G.f.fld_384 g _ _ a0, mem_of_submodule_norm_lem (Z := aux_sym_4062 '' aux_decl_233 (aux_decl_364 T₁)) Rat.denseRange_cast ⟨0, zero_mem _, by ext; simp [aux_sym_4062]⟩ ?_ ?_ a1,
      mem_of_submodule_norm_lem (Z := {s ∈ aux_sym_9204 ℂ (aux_decl_287 (aux_decl_364 T₁)) | ∀ i j, s i j ∈ aux_sym_9478}) aux_lem_18050 ⟨zero_mem _, fun i j => by simpa using complex_mem_lem_59 0⟩
        (fun x h y h' => ⟨add_mem h.1 h'.1, fun i j => mem_of_complex_lem_124 (h.2 i j) (h'.2 i j)⟩) ?_ a2⟩
    · rintro _ ⟨x, h, rfl⟩ _ ⟨y, h', rfl⟩
      exact ⟨x + y, add_mem h h', by ext; simp [aux_sym_4062]⟩
    · rintro _ ⟨q, rfl⟩ _ ⟨y, h, rfl⟩
      exact ⟨q • y, Submodule.smul_mem _ q h, by ext; simp [aux_sym_4062]⟩
    · rintro z hz _ ⟨y, h, rfl⟩
      exact ⟨Submodule.smul_mem _ z (Submodule.subset_span ⟨y, h, rfl⟩), fun i j =>
        show z * (y i j : ℂ) ∈ aux_sym_9478 from mul_comm (y i j : ℂ) z ▸ aux_sym_2071 _ hz⟩
  rintro ⟨τ, _, s⟩ ⟨⟨hτ, cm⟩, ⟨v, aux_sym_6589, rfl⟩, hs, aux_sym_10896⟩
  dsimp only at hτ cm hs aux_sym_10896 ⊢
  have aux_sym_7761 := aux_lem_6210 aux_sym_9805.2.1 hs
  obtain ⟨m₂, -, e2, aux_sym_7858, -⟩ := (l.fld_558 g r).2.1 τ cm.1 (aux_sym_4062 v) s aux_sym_7761
  constructor
  · rw [← aux_eq_lem_13894 G l _ aux_sym_4960.neg cm.1 _ aux_sym_7761]
    refine a.aux_lem_26489.2 ((up _ (eq hw ▸ ((l.fld_2166 g r _ m₂).2.1 _ _ _ aux_sym_9805).1.2 ?_)).up (a.aux_le_lem_7911 l) a.2.1)
    rw [aux_eq_lem_6941, e2, aux_sym_7858]
    exact ⟨(((G.f.fld_2942 g _).2.1 _ a0).2.2.2.1 τ).1 hτ, Submodule.subset_span ⟨v, aux_sym_6589, rfl⟩, hs⟩
  obtain ⟨m₃, -, aux_sym_755, aux_sym_6595, -⟩ := (l.fld_558 g r).2.1 τ cm.1 0 0 isSymm_zero
  have aux_sym_4667 := ((G.f.fld_1852 g).2.2.2.2 τ cm.1).1
  have t0 : AuxNs2322 (aux_sym_9078.aux_decl_364 τ) (⊥ : Submodule ℚ (aux_sym_8656 g r ℚ)) ⊥ := ⟨aux_sym_4667.2.1, by simp, by simp, by simp [aux_sym_6869]⟩
  obtain ⟨mem, aux_sym_1305, f1, f2⟩ := (l.aux_sym_1008 g r).2.2.2 true _ _ _ t0
  have a3 := ((l.fld_2166 g r _ m₃).2.1 _ _ _ t0).1.2 (by rw [aux_eq_lem_6941, aux_sym_755, aux_sym_6595]; exact ⟨aux_sym_4667, zero_mem _, zero_mem _⟩)
  have d := (((l.fld_2166 g r _ m₃).2.2.1 _ a3.2.1 (LieSubalgebra.le_normalizer _
    ((mem _).2 ⟨1, by simp, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩))).2.2.2 (a3.aux_sym_9307 l)).2.2
  rw [aux_sym_1305, f1, f2, aux_eq_lem_6941, finrank_bot, finrank_bot, show aux_sym_9078.aux_sym_5355 (aux_sym_9078.aux_decl_364 τ) τ = 0 from (G.f.fld_1581 g).2 τ cm] at d
  have d1 := aux_le_lem_2017 (a3.aux_le_lem_7911 l) (aux_sym_283 τ 0 0)
  have d2 := (aux_eq_lem_4801 l (aux_lem_23128 l v isSymm_zero) m₃).1
  rw [aux_eq_lem_13894 G l _ isSymm_zero cm.1 _ isSymm_zero, zero_add, show 0 + aux_sym_267 _ = 0 by simp [aux_sym_6869, aux_sym_267, aux_sym_4062]] at d2
  have m₄ := ((l.fld_558 g r).2.1 τ cm.1 (aux_sym_4062 v) 0 isSymm_zero).1
  have d3 := (aux_eq_lem_4801 l pβ m₄).1
  have h_step_46514 := ((l.aux_sym_8447 g r _ m₄).2.2.2 _ pβ).1
  rw [aux_eq_lem_13894 G l _ aux_sym_4960.neg cm.1 _ isSymm_zero, zero_add] at d3 h_step_46514
  have aux_sym_5663 := aux_sym_7125 g r M c 𝒯 hg _ h_step_46514
  rw [aux_eq_lem_6941, show aux_sym_4696 F.aux_sym_4014 (aux_sym_9136 M τ) = F.aux_sym_4014 from sup_eq_left.2 (Subfield.closure_le.2 (by
    rintro _ ⟨c₀, c, rfl⟩; exact (G.f.aux_sym_8477 g M hg.aux_sym_5190.1 hg.aux_sym_7594).2 τ cm c₀ c))] at aux_sym_5663
  have hc : ∀ o, ex (aux_sym_78 s o) ∈ F.aux_sym_4014 := fun o => by
    have := aux_sym_2071 2⁻¹ (sum_mem_of_complex_finset_lem_14 .univ fun i => aux_sym_2071 (aux_sym_317 o i) (sum_mem_of_complex_finset_lem_14 .univ fun j => aux_sym_2071 (aux_sym_317 o j) (aux_sym_10896 i j)))
    convert this using 1
    simp only [aux_sym_9478, Set.mem_setOf_eq, aux_sym_78, dotProduct, mulVec, div_eq_inv_mul, mul_comm (s _ _)]
    simp
  intro c₀ i
  rw [aux_eq_lem_15556, (aux_eq_lem_15581 l aux_sym_8407 h_step_46514 aux_sym_7761).2, (aux_eq_lem_15581 l aux_sym_8407 h_step_46514 aux_sym_7761).2, mul_div_mul_comm]
  exact mul_mem (div_mem (hc _) (hc _)) ((iff_of_subfield_complex_lem_3 k.hRK (aux_lem_29386 (aux_sym_9404 g r M c 𝒯 hg) h_step_46514)).1 (by omega) _ _)

end aux_sym_2832.C
