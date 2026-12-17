import Proofs.MvPolynomial.MvpolyMatrixIdeal30

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxNs2628
open aux_sym_9078 aux_sym_2832 aux_sym_2832.C Filter Topology MvPolynomial
open aux_sym_9078.F (aux_sym_4243 mvpolyComplexCoeffDef_14 AuxNs400 aux_decl_367 aux_sym_138)
variable {A κ : Type} {X W : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}

def aux_sym_364 (X : Set A) (θ : A → κ → ℂ) (W : Set A) : Set A := {τ ∈ X | ∀ f ∈ aux_sym_4243 θ, (∀ y ∈ W, f y = 0) → f τ = 0}
theorem aux_sym_4293 {s : Set ℂ} (h : s.Countable) : Countable (Subfield.closure s) := Cardinal.mk_le_aleph0_iff.1
  ((Subfield.cardinalMk_closure_le_max s).trans (max_le (Cardinal.le_aleph0_iff_set_countable.2 h) le_rfl))
theorem aux_subset_lem_180 {Z : Set A} (h : F.aux_sym_223 X (aux_sym_4243 θ) Z) (s : W ⊆ Z) : aux_sym_364 X θ W ⊆ Z := by
  obtain ⟨T, t, rfl⟩ := h
  exact fun x u => ⟨u.1, fun f a => u.2 f (t a) fun y b => (s b).2 f a⟩
theorem aux_mem_lem_138 {x y : A} (h : x ∈ aux_sym_364 X θ W) (m : y ∈ X) (p : aux_sym_5591 (θ x) (θ y)) : y ∈ aux_sym_364 X θ W :=
  ⟨m, fun f a b => (aux_lem_28813 a p).2 (h.2 f a b)⟩
theorem aux_lem_7253 {x y : κ → ℂ} (h : aux_sym_5591 x y) : aux_sym_5591 y x := by
  obtain ⟨s, s0, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero s0, (inv_smul_smul₀ s0 _).symm⟩
theorem aux_lem_28682 {x y : κ → ℂ} (h : aux_sym_5591 x y) {c : κ} (n : y c ≠ 0) : x c ≠ 0 := by
  obtain ⟨s, -, rfl⟩ := h
  exact right_ne_zero_of_mul n
theorem aux_lem_28525 {x y : A} {c : κ} (a : θ x c ≠ 0) (b : θ y c ≠ 0) (e : aux_sym_138 θ c x = aux_sym_138 θ c y) : aux_sym_5591 (θ x) (θ y) :=
  ⟨θ y c / θ x c, div_ne_zero b a, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show θ x i / θ x c = θ y i / θ y c from congrFun e i, div_mul_cancel₀ _ b]⟩
theorem aux_sym_9213 {c : κ} {P : MvPolynomial κ ℂ} : P ∈ F.aux_sym_3151 θ c W ↔ ∀ y ∈ W, θ y c ≠ 0 → eval (aux_sym_138 θ c y) P = 0 :=
  ⟨fun h y a b => h _ ⟨y, ⟨a, b⟩, rfl⟩, fun h _ ⟨y, a, e⟩ => e ▸ h y a.1 a.2⟩
theorem aux_eq_lem_1896 (hW : W ⊆ X) (c : κ) : F.aux_sym_3151 θ c (aux_sym_364 X θ W) = F.aux_sym_3151 θ c W := Ideal.ext fun P => by
  obtain ⟨n, Q, aux_sym_1323, aux_sym_1492⟩ := mvpoly_complex_iff_lem_7 P c
  exact ⟨fun h => aux_sym_9213.2 fun y a => aux_sym_9213.1 h y ⟨hW a, fun _ _ u => u y a⟩, fun h => aux_sym_9213.2 fun y a =>
    (aux_sym_1492 _).1 (a.2 _ ⟨n, Q, aux_sym_1323, fun _ => trivial, rfl⟩ fun z b => (aux_sym_1492 _).2 (aux_sym_9213.1 h z b))⟩
theorem aux_lem_12151 {f f₀ : ℂ → ℂ} {a a₀ : ℂ} (h : HasDerivAt f a 0) (h₀ : HasDerivAt f₀ a₀ 0) (n : f₀ 0 ≠ 0)
    (d : HasDerivAt (fun t => f t / f₀ t) 0 0) : a = a₀ / f₀ 0 * f 0 := by
  have := (h.div h₀ n).unique d
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 n), sub_eq_zero] at this
  rw [div_mul_eq_mul_div, eq_div_iff n, this, mul_comm]
theorem aux_sym_205 [TopologicalSpace A] {K : Set A} (s : IsCompact K) (ne : ∀ x ∈ K, θ x ≠ 0) (aux_sym_1771 : ∀ c, ContinuousOn (θ · c) K)
    {y : κ → ℂ} {c : κ} (ev : ∀ᶠ u in 𝓝 y, ∀ z ∈ W, θ z c ≠ 0 → aux_sym_138 θ c z = u → ∃ p ∈ K, aux_sym_5591 (θ p) (θ z))
    (hy : y ∈ closure (aux_sym_138 θ c '' {z ∈ W | θ z c ≠ 0})) : ∃ q ∈ K, θ q c ≠ 0 ∧ aux_sym_138 θ c q = y := by
  have := isCompact_iff_compactSpace.1 s
  have k := fun c => (continuousOn_iff_continuous_restrict.1 (aux_sym_1771 c)).comp (continuous_snd (X := κ → ℂ))
  have cl := isClosedMap_fst_of_compactSpace {p : (κ → ℂ) × K | θ p.2 = fun i => p.1 i * θ p.2 c}
    (isClosed_eq (continuous_pi k) (continuous_pi fun i => ((continuous_apply i).comp continuous_fst).mul (k c)))
  obtain ⟨⟨_, q⟩, e, rfl⟩ := cl.closure_subset (mem_closure_iff_frequently.2
    (((mem_closure_iff_frequently.1 hy).and_eventually ev).mono (by
      rintro _ ⟨⟨z, hz, rfl⟩, h⟩
      obtain ⟨p, hp, u⟩ := h z hz.1 hz.2 rfl
      exact ⟨(_, ⟨p, hp⟩), funext fun i => (div_mul_cancel₀ _ (aux_lem_28682 u hz.2)).symm.trans
        (congrArg (· * θ p c) (aux_lem_30461 u c i).symm), rfl⟩)))
  have q0 : θ q c ≠ 0 := fun n => ne q q.2 (e.trans (funext fun i => mul_eq_zero_of_right _ n))
  exact ⟨q, q.2, q0, funext fun i => (div_eq_iff q0).2 (congrFun e i)⟩

variable [Fintype κ] (G : AuxStruct184) (k : aux_sym_6675) (aux_sym_1403 : AuxNs400 X θ 𝒯)
include G k aux_sym_1403
theorem aux_sym_8621 (hW : W ⊆ X) {m : ℕ} {ι : Type} [Countable ι] (P : ι → Set A)
    (hP : ∀ i, ∃ n ≤ m, ∃ (Ω : Set (Fin n → ℂ)) (Φ : (Fin n → ℂ) → A), P i ⊆ Φ '' Ω ∧
      ∀ w ∈ Ω, ∀ c, AnalyticAt ℂ (fun w => θ (Φ w) c) w)
    (aux_sym_5928 : ∀ z ∈ aux_sym_364 X θ W, ∃ i, ∃ z' ∈ P i, aux_sym_5591 (θ z') (θ z)) : ∃ K : Subfield ℂ, Countable K ∧ ∀ z ∈ W, aux_sym_332 K (θ z) ≤ m := by
  obtain ⟨s, T, hT, e⟩ := ((G.f.fld_560 (κ → ℂ) κ .univ id).1 (aux_sym_364 .univ id (θ '' W))
    ⟨{f ∈ aux_sym_4243 id | ∀ y ∈ θ '' W, f y = 0}, fun _ h => h.1, Set.ext fun _ => and_congr_right fun _ =>
      forall_congr' fun _ => and_imp.symm⟩).1
  have aux_sym_1123 := aux_sym_4293 s.countable_toSet
  choose n le Ω Φ sub aux_sym_5420 using hP
  refine ⟨_, aux_sym_1123, fun z hz => ?_⟩
  have n0 := aux_sym_1403.ne z (hW hz)
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n0
  obtain ⟨j, hj⟩ := ((k.hRK _ _ (Subfield.closure (s : Set ℂ)) _ _ n0 n0).1 c hc _).1 le_rfl
  refine k.fld_1566 _ _ m (Set.range fun i => (fun w a => θ (Φ i w) (j a) / θ (Φ i w) c) '' {w ∈ Ω i | θ (Φ i w) c ≠ 0}) aux_sym_1123
    (Set.countable_range _) ?_ fun t ht => ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨n i, le i, _, _, fun w h => analyticAt_pi_iff.2 fun a => (aux_sym_5420 i w h.1 _).div (aux_sym_5420 i w h.1 _) h.2, rfl⟩
  obtain ⟨σ, s1, s2⟩ := (G.f.fld_2850 _ aux_sym_1123).1 _ _ t hj ht
  have mem : (fun c => σ (θ z c)) ∈ aux_sym_364 .univ id (θ '' W) := e.ge ⟨trivial, fun f hf => by
    have u := (e.le (⟨trivial, fun f _ h => h _ ⟨z, hz, rfl⟩⟩ : θ z ∈ aux_sym_364 .univ id (θ '' W))).2 _ hf
    obtain ⟨n, Q, -, q, rfl⟩ := hT hf
    have v := congrArg σ u
    simpa only [id, eval_eq', map_sum, map_mul, map_prod, map_pow, map_zero, fun m => s1 _ (q m)] using v⟩
  have mem' : ∀ n (Q : MvPolynomial κ ℂ), Q.IsHomogeneous n → (∀ y ∈ W, eval (θ y) Q = 0) → eval (fun c => σ (θ z c)) Q = 0 :=
    fun n Q q h => mem.2 _ ⟨n, Q, q, fun _ => trivial, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)
  have c0 : σ (θ z c) ≠ 0 := (map_ne_zero σ).2 hc
  obtain ⟨z', hz', p⟩ := aux_sym_1403.image (fun c => σ (θ z c)) (fun e => c0 (congrFun e c))
    ((aux_sym_1403.aux_sym_4076 z (hW hz)).imp fun T h => ⟨h.1, by rw [← map_prod]; exact (map_ne_zero σ).2 h.2⟩)
    fun n Q q h => mem' n Q q fun y a => h y (hW a)
  obtain ⟨i, y, hy, p'⟩ := aux_sym_5928 z' ⟨hz', by
    rintro _ ⟨n, Q, q, -, rfl⟩ h
    obtain ⟨s, s0, u⟩ := p
    have := mem' n Q q h
    rw [u, aux_lem_5346 q] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ s0)⟩
  obtain ⟨w, hw, rfl⟩ := sub i hy
  exact ⟨_, ⟨i, rfl⟩, w, ⟨hw, aux_lem_28682 p' (aux_lem_28682 p c0)⟩, funext fun a =>
    (aux_lem_30461 p' _ _).symm.trans ((aux_lem_30461 p _ _).symm.trans ((map_div₀ σ _ _).symm.trans (s2 a)))⟩
theorem subfield_complex_eq_lem (o : F.auxDef_14139 X (aux_sym_4243 θ) W) : ∃ s : Set ℂ, s.Countable ∧
    ∀ K : Subfield ℂ, s ⊆ K → ∀ p ∈ W, W ⊆ aux_decl_367 X θ K p → F.dim X (aux_sym_4243 θ) W = aux_sym_332 K (θ p) := by
  have : ∀ q : Σ n : ℕ, κ × (Fin n → κ), ∃ R : MvPolynomial (Fin q.1) ℂ,
      ¬ F.AuxNs5689 (F.aux_sym_3151 θ q.2.1 W) q.2.2 → rename q.2.2 R ∈ F.aux_sym_3151 θ q.2.1 W ∧ R ≠ 0 := fun q => by
    by_cases h : F.AuxNs5689 (F.aux_sym_3151 θ q.2.1 W) q.2.2
    · exact ⟨0, fun n => (n h).elim⟩
    · obtain ⟨R, u⟩ := not_forall.1 h
      exact ⟨R, fun _ => Classical.not_imp.1 u⟩
  choose R hR using this
  refine ⟨⋃ q, Set.range fun m => (R q).coeff m, Set.countable_iUnion fun _ => Set.countable_range _, fun K s p hp sub => ?_⟩
  have n0 := aux_sym_1403.ne p (sub hp).1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n0
  rw [(G.f.fld_1818 _ _ _ _ _ aux_sym_1403).2 W c o ⟨p, hp, hc⟩]
  refine eq_of_forall_le_iff fun n => ((G.f.fld_917 _ _ (((G.f.fld_710 _ _ _ _ _ aux_sym_1403).2 c).1 W o ⟨p, hp, hc⟩).1).1 n).trans
    ((exists_congr fun j => ⟨fun h => aux_iff_lem_877.2 fun P o e => h P (aux_sym_9213.2 fun y a b =>
      (eval_rename j (aux_sym_138 θ c y) P).trans (eval_eq_zero_of_mvpoly_subfield_lem (sub a) b j o e)), fun h => by_contra fun u => ?_⟩).trans
      ((k.hRK _ _ K _ _ n0 n0).1 c hc n).symm)
  obtain ⟨u, v⟩ := hR ⟨n, c, j⟩ u
  exact v (aux_iff_lem_877.1 h _ (fun m => s (Set.mem_iUnion.2 ⟨⟨n, c, j⟩, m, rfl⟩))
    ((eval_rename j (aux_sym_138 θ c p) _).symm.trans (aux_sym_9213.1 u p hp hc)))
theorem aux_sym_84 (hW : W ⊆ X) {m : ℕ} {Ω : Set (Fin m → ℂ)} {Φ : (Fin m → ℂ) → A} (op : IsOpen Ω) (aux_sym_3836 : Convex ℝ Ω) (z : 0 ∈ Ω)
    (im : Φ '' Ω = W) (aux_sym_5420 : ∀ w ∈ Ω, ∀ c, AnalyticAt ℂ (fun w => θ (Φ w) c) w)
    (inj : ∀ w ∈ Ω, ∀ c, θ (Φ w) c ≠ 0 → Function.Injective (fderiv ℂ (fun w => aux_sym_138 θ c (Φ w)) w))
    (cl : ∀ x ∈ X, ∀ c, θ x c ≠ 0 → aux_sym_138 θ c x ∈ closure (aux_sym_138 θ c '' {y ∈ W | θ y c ≠ 0}) → ∃ y ∈ W, aux_sym_5591 (θ y) (θ x))
    (K : Subfield ℂ) (aux_sym_1123 : Countable K) (r1 : ∀ x ∈ W, aux_sym_332 K (θ x) ≤ m) : F.auxDef_14139 X (aux_sym_4243 θ) (aux_sym_364 X θ W) ∧
      (∀ x ∈ aux_sym_364 X θ W, ∃ y ∈ W, aux_sym_5591 (θ y) (θ x)) ∧ ∃ p ∈ W, W ⊆ aux_decl_367 X θ K p ∧ aux_sym_332 K (θ p) = m := by
  classical
  have aux_sym_10778 : ∀ y ∈ W, ∀ c, θ y c ≠ 0 → ∃ (Ψ : (Fin m → ℂ) → κ → ℂ) (ρ : ℝ), 0 < ρ ∧ Ψ 0 = aux_sym_138 θ c y ∧
      DifferentiableOn ℂ Ψ (Metric.ball 0 ρ) ∧ Function.Injective (fderiv ℂ Ψ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin m → ℂ) ρ, Ψ w ∈ aux_sym_138 θ c '' {x ∈ W | θ x c ≠ 0} := fun y hy c h0 => by
    obtain ⟨w, hw, rfl⟩ := im.ge hy
    obtain ⟨ρ, aux_sym_9724, hρ⟩ := Metric.eventually_nhds_iff_ball.1
      (Eventually.and (op.mem_nhds hw) ((aux_sym_5420 w hw c).continuousAt.eventually_ne h0))
    have b := fun u (h : u ∈ Metric.ball (0 : Fin m → ℂ) ρ) => hρ (w + u) (by simpa using h)
    refine ⟨fun u => aux_sym_138 θ c (Φ (w + u)), ρ, aux_sym_9724, by simp only [add_zero], fun u a => DifferentiableAt.differentiableWithinAt ?_, ?_,
      fun u a => ⟨_, ⟨im.le ⟨_, (b u a).1, rfl⟩, (b u a).2⟩, rfl⟩⟩
    · exact (differentiableAt_pi.2 fun i => ((aux_sym_5420 _ (b u a).1 i).div (aux_sym_5420 _ (b u a).1 c) (b u a).2).differentiableAt :
        DifferentiableAt ℂ (fun w => aux_sym_138 θ c (Φ w)) (w + u)).comp u (differentiableAt_id.const_add w)
    · rw [fderiv_comp_add_left (f := fun w => aux_sym_138 θ c (Φ w)), add_zero]
      exact inj w hw c h0
  have ae : ∀ P, AnalyticOnNhd ℂ (fun w => eval (θ (Φ w)) P) Ω := fun P w hw => complex_analytic_of_mvpoly_lem_9 (aux_sym_5420 w hw) P
  have m0 : Φ 0 ∈ W := im.le ⟨_, z, rfl⟩
  have aux_sym_8367 : F.auxDef_14139 X (aux_sym_4243 θ) (aux_sym_364 X θ W) := (G.f.fld_710 _ _ _ _ _ aux_sym_1403).1 W hW ⟨_, m0⟩ (by
    rintro _ ⟨n, Q, -, -, rfl⟩ _ ⟨n', Q', -, -, rfl⟩ h
    refine ((G.f.fld_1347 _ Ω _ op aux_sym_3836 (ae Q).differentiableOn).2 _ (ae Q').differentiableOn fun w hw => h _ (im.le ⟨w, hw, rfl⟩)).imp
      (fun e y a => ?_) fun e y a => ?_ <;> obtain ⟨w, hw, rfl⟩ := im.ge a <;> exact e w hw)
  have : Countable (MvPolynomial κ K) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨w₀, hw₀, gen⟩ := k.fld_2914 _ Ω (Set.range fun Q w => eval (θ (Φ w)) (map K.subtype Q)) op
    (aux_sym_3836.isConnected ⟨0, z⟩) (Set.countable_range _) (by rintro _ ⟨Q, rfl⟩; exact ae _)
  have m₀ : Φ w₀ ∈ W := im.le ⟨_, hw₀, rfl⟩
  have sub : W ⊆ aux_decl_367 X θ K (Φ w₀) := fun x hx => ⟨hW hx, by
    rintro _ ⟨n, P, -, o, rfl⟩ e
    obtain ⟨Q, rfl⟩ := aux_iff_lem_10.1 o
    obtain ⟨w, hw, rfl⟩ := im.ge hx
    exact gen _ ⟨Q, rfl⟩ e w hw⟩
  have x0 := aux_sym_1403.ne _ (hW m₀)
  refine ⟨aux_sym_8367, fun x hx => ?_, _, m₀, sub, (r1 _ m₀).antisymm ?_⟩
  swap
  · obtain ⟨c, hc⟩ := Function.ne_iff.1 x0
    obtain ⟨Ψ, ρ, aux_sym_9724, -, d, inj, mem⟩ := aux_sym_10778 _ m₀ c hc
    obtain ⟨j, hj⟩ := G.f.fld_1867 _ _ Ψ ρ aux_sym_9724 d inj
    refine ((k.hRK _ _ K _ _ x0 x0).1 c hc _).2 ⟨j, aux_iff_lem_877.2 fun P o e => hj P fun w hw => ?_⟩
    obtain ⟨y, hy, e'⟩ := mem w hw
    rw [← e']
    exact eval_eq_zero_of_mvpoly_subfield_lem (sub hy.1) hy.2 j o e
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (aux_sym_1403.ne x hx.1)
  obtain ⟨U, hU, xU⟩ := aux_sym_1403.aux_sym_4076 x hx.1
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := (G.f.fld_710 _ _ _ _ _ aux_sym_1403).2 c
  have pr := (aux_sym_5336 _ aux_sym_8367 ⟨x, hx, hc⟩).1
  rw [aux_eq_lem_1896 hW] at pr
  have hh : ∀ y : κ → ℂ, eval y (∏ i ∈ U, MvPolynomial.X i) = ∏ i ∈ U, y i := fun y => by simp only [map_prod, eval_X]
  obtain ⟨y, hy, e⟩ := G.f.fld_1734 _ _ (∏ i ∈ U, MvPolynomial.X i) m _ pr rfl
    (mvpoly_complex_ne_zero_of_ideal_lem pr fun j => by
      by_contra! n
      have c0 : θ (Φ w₀) c ≠ 0 := fun e => pr.1 ((Ideal.eq_top_iff_one _).2 (aux_sym_9213.2 fun y a b =>
        ((eval_ne_zero_of_subfield_complex_lem (sub a) b).1 e).elim))
      have := ((k.hRK _ _ K _ _ x0 x0).1 c c0 _).2 ⟨j, aux_iff_lem_877.2 fun P o e => by_contra fun p => n P p
        (aux_sym_9213.2 fun y a b => (eval_rename j (aux_sym_138 θ c y) P).trans (eval_eq_zero_of_mvpoly_subfield_lem (sub a) b j o e))⟩
      have := r1 _ m₀
      omega)
    (fun y hy h0 => by
      obtain ⟨τ, t1, t2, rfl⟩ := (aux_sym_5555 (F.aux_sym_3151 θ c W) fun P h => aux_sym_9213.2 fun y a => aux_sym_9213.1 h y (hW a)).1 y
        (fun P h => closure_minimal (t := {u | eval u P = 0}) (by rintro _ ⟨z, a, rfl⟩; exact aux_sym_9213.1 h z a.1 a.2)
          (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const) hy) ⟨U, hU, hh y ▸ h0⟩
      obtain ⟨y, a, p⟩ := cl τ t1.1 c t2 hy
      exact ⟨y, ⟨a, aux_lem_28682 p t2⟩, funext fun i => (aux_lem_30461 p c i).symm⟩)
    (by rintro _ ⟨y, hy, rfl⟩ -; exact aux_sym_10778 y hy.1 c hy.2)
    (aux_sym_138 θ c x) (fun P h => aux_sym_9213.1 ((aux_eq_lem_1896 hW c).ge h) x hx hc)
    (hh _ ▸ Finset.prod_ne_zero_iff.2 fun i h => div_ne_zero (Finset.prod_ne_zero_iff.1 xU i h) hc)
  exact ⟨y, hy.1, aux_lem_28525 hy.2 hc e⟩
end AuxNs1671.AuxNs2628
