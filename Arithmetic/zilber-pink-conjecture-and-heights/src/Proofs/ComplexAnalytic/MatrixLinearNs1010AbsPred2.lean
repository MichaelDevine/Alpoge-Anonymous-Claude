import Proofs.TensorLiouville.CMvpolyPolyEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixLinearNs1010
open MatrixLinearNs2372 OptimalSubvarieties OptimalSubvarieties.C Filter Topology MvPolynomial
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 IsMvpolyPolyCoeffExistsPred32 ArtinGaloisNs80 core_arithmetic_eq_lem_236 linear_recurrence_le_lem)
variable {A κ : Type} {X W : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}

def IsAbsPropPred2 (X : Set A) (θ : A → κ → ℂ) (W : Set A) : Set A := {τ ∈ X | ∀ f ∈ polynomial_rings_iff_lem_218 θ, (∀ y ∈ W, f y = 0) → f τ = 0}
theorem card_le_of_mvpoly_poly_lem_20 {s : Set ℂ} (h : s.Countable) : Countable (Subfield.closure s) := Cardinal.mk_le_aleph0_iff.1
  ((Subfield.cardinalMk_closure_le_max s).trans (max_le (Cardinal.le_aleph0_iff_set_countable.2 h) le_rfl))
theorem complex_analytic_subset_lem_6 {Z : Set A} (h : F.Closed2 X (polynomial_rings_iff_lem_218 θ) Z) (s : W ⊆ Z) : IsAbsPropPred2 X θ W ⊆ Z := by
  obtain ⟨T, t, rfl⟩ := h
  exact fun x u => ⟨u.1, fun f a => u.2 f (t a) fun y b => (s b).2 f a⟩
theorem complex_analytic_mem_lem_16 {x y : A} (h : x ∈ IsAbsPropPred2 X θ W) (m : y ∈ X) (p : ConvexMeasureNs1122 (θ x) (θ y)) : y ∈ IsAbsPropPred2 X θ W :=
  ⟨m, fun f a b => (convex_measure_eq_zero_lem_1000 a p).2 (h.2 f a b)⟩
theorem matrix_linear_eq_lem_3008 {x y : κ → ℂ} (h : ConvexMeasureNs1122 x y) : ConvexMeasureNs1122 y x := by
  obtain ⟨s, s0, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero s0, (inv_smul_smul₀ s0 _).symm⟩
theorem core_arithmetic_ne_zero_lem_678 {x y : κ → ℂ} (h : ConvexMeasureNs1122 x y) {c : κ} (n : y c ≠ 0) : x c ≠ 0 := by
  obtain ⟨s, -, rfl⟩ := h
  exact right_ne_zero_of_mul n
theorem mvpoly_poly_iff_lem_150 {x y : A} {c : κ} (a : θ x c ≠ 0) (b : θ y c ≠ 0) (e : linear_recurrence_le_lem θ c x = linear_recurrence_le_lem θ c y) : ConvexMeasureNs1122 (θ x) (θ y) :=
  ⟨θ y c / θ x c, div_ne_zero b a, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show θ x i / θ x c = θ y i / θ y c from congrFun e i, div_mul_cancel₀ _ b]⟩
theorem artin_galois_mem_of_mvpoly_poly_lem_104 {c : κ} {P : MvPolynomial κ ℂ} : P ∈ F.mvpolyPolyIdealDef_66 θ c W ↔ ∀ y ∈ W, θ y c ≠ 0 → eval (linear_recurrence_le_lem θ c y) P = 0 :=
  ⟨fun h y a b => h _ ⟨y, ⟨a, b⟩, rfl⟩, fun h _ ⟨y, a, e⟩ => e ▸ h y a.1 a.2⟩
theorem ideal_eq_lem_58 (hW : W ⊆ X) (c : κ) : F.mvpolyPolyIdealDef_66 θ c (IsAbsPropPred2 X θ W) = F.mvpolyPolyIdealDef_66 θ c W := Ideal.ext fun P => by
  obtain ⟨n, Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := tensor_liouville_iff_of_mvpoly_poly_lem_8 P c
  exact ⟨fun h => artin_galois_mem_of_mvpoly_poly_lem_104.2 fun y a => artin_galois_mem_of_mvpoly_poly_lem_104.1 h y ⟨hW a, fun _ _ u => u y a⟩, fun h => artin_galois_mem_of_mvpoly_poly_lem_104.2 fun y a =>
    (core_arithmetic_exists_lem_182 _).1 (a.2 _ ⟨n, Q, witt_subspace_eq_lem_336, fun _ => trivial, rfl⟩ fun z b => (core_arithmetic_exists_lem_182 _).2 (artin_galois_mem_of_mvpoly_poly_lem_104.1 h z b))⟩
theorem deriv_log_eq_lem_2 {f f₀ : ℂ → ℂ} {a a₀ : ℂ} (h : HasDerivAt f a 0) (h₀ : HasDerivAt f₀ a₀ 0) (n : f₀ 0 ≠ 0)
    (d : HasDerivAt (fun t => f t / f₀ t) 0 0) : a = a₀ / f₀ 0 * f 0 := by
  have := (h.div h₀ n).unique d
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 n), sub_eq_zero] at this
  rw [div_mul_eq_mul_div, eq_div_iff n, this, mul_comm]
theorem IsSubmoduleIffPred [TopologicalSpace A] {K : Set A} (s : IsCompact K) (ne : ∀ x ∈ K, θ x ≠ 0) (matrix_linear_le_lem_368 : ∀ c, ContinuousOn (θ · c) K)
    {y : κ → ℂ} {c : κ} (ev : ∀ᶠ u in 𝓝 y, ∀ z ∈ W, θ z c ≠ 0 → linear_recurrence_le_lem θ c z = u → ∃ p ∈ K, ConvexMeasureNs1122 (θ p) (θ z))
    (hy : y ∈ closure (linear_recurrence_le_lem θ c '' {z ∈ W | θ z c ≠ 0})) : ∃ q ∈ K, θ q c ≠ 0 ∧ linear_recurrence_le_lem θ c q = y := by
  have := isCompact_iff_compactSpace.1 s
  have k := fun c => (continuousOn_iff_continuous_restrict.1 (matrix_linear_le_lem_368 c)).comp (continuous_snd (X := κ → ℂ))
  have cl := isClosedMap_fst_of_compactSpace {p : (κ → ℂ) × K | θ p.2 = fun i => p.1 i * θ p.2 c}
    (isClosed_eq (continuous_pi k) (continuous_pi fun i => ((continuous_apply i).comp continuous_fst).mul (k c)))
  obtain ⟨⟨_, q⟩, e, rfl⟩ := cl.closure_subset (mem_closure_iff_frequently.2
    (((mem_closure_iff_frequently.1 hy).and_eventually ev).mono (by
      rintro _ ⟨⟨z, hz, rfl⟩, h⟩
      obtain ⟨p, hp, u⟩ := h z hz.1 hz.2 rfl
      exact ⟨(_, ⟨p, hp⟩), funext fun i => (div_mul_cancel₀ _ (core_arithmetic_ne_zero_lem_678 u hz.2)).symm.trans
        (congrArg (· * θ p c) (mvpoly_poly_iff_lem_160 u c i).symm), rfl⟩)))
  have q0 : θ q c ≠ 0 := fun n => ne q q.2 (e.trans (funext fun i => mul_eq_zero_of_right _ n))
  exact ⟨q, q.2, q0, funext fun i => (div_eq_iff q0).2 (congrFun e i)⟩

variable [Fintype κ] (G : PolynomialRingsStruct232) (k : CoreArithmeticStruct312) (mvpolyPolyDef_182 : ArtinGaloisNs80 X θ 𝒯)
include G k mvpolyPolyDef_182
theorem finrank_le_lem_280 (hW : W ⊆ X) {m : ℕ} {ι : Type} [Countable ι] (P : ι → Set A)
    (hP : ∀ i, ∃ n ≤ m, ∃ (Ω : Set (Fin n → ℂ)) (Φ : (Fin n → ℂ) → A), P i ⊆ Φ '' Ω ∧
      ∀ w ∈ Ω, ∀ c, AnalyticAt ℂ (fun w => θ (Φ w) c) w)
    (polynomial_rings_iff_lem_290 : ∀ z ∈ IsAbsPropPred2 X θ W, ∃ i, ∃ z' ∈ P i, ConvexMeasureNs1122 (θ z') (θ z)) : ∃ K : Subfield ℂ, Countable K ∧ ∀ z ∈ W, artinGaloisDef_56 K (θ z) ≤ m := by
  obtain ⟨s, T, hT, e⟩ := ((G.f.val_fld_1230 (κ → ℂ) κ .univ id).1 (IsAbsPropPred2 .univ id (θ '' W))
    ⟨{f ∈ polynomial_rings_iff_lem_218 id | ∀ y ∈ θ '' W, f y = 0}, fun _ h => h.1, Set.ext fun _ => and_congr_right fun _ =>
      forall_congr' fun _ => and_imp.symm⟩).1
  have IsTensorLiouvilleLePred := card_le_of_mvpoly_poly_lem_20 s.countable_toSet
  choose n le Ω Φ sub matrix_linear_eq_lem_6810 using hP
  refine ⟨_, IsTensorLiouvilleLePred, fun z hz => ?_⟩
  have n0 := mvpolyPolyDef_182.ne z (hW hz)
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n0
  obtain ⟨j, hj⟩ := ((k.hRK _ _ (Subfield.closure (s : Set ℂ)) _ _ n0 n0).1 c hc _).1 le_rfl
  refine k.val_fld_3522 _ _ m (Set.range fun i => (fun w a => θ (Φ i w) (j a) / θ (Φ i w) c) '' {w ∈ Ω i | θ (Φ i w) c ≠ 0}) IsTensorLiouvilleLePred
    (Set.countable_range _) ?_ fun t ht => ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨n i, le i, _, _, fun w h => analyticAt_pi_iff.2 fun a => (matrix_linear_eq_lem_6810 i w h.1 _).div (matrix_linear_eq_lem_6810 i w h.1 _) h.2, rfl⟩
  obtain ⟨σ, s1, s2⟩ := (G.f.val_fld_6430 _ IsTensorLiouvilleLePred).1 _ _ t hj ht
  have mem : (fun c => σ (θ z c)) ∈ IsAbsPropPred2 .univ id (θ '' W) := e.ge ⟨trivial, fun f hf => by
    have u := (e.le (⟨trivial, fun f _ h => h _ ⟨z, hz, rfl⟩⟩ : θ z ∈ IsAbsPropPred2 .univ id (θ '' W))).2 _ hf
    obtain ⟨n, Q, -, q, rfl⟩ := hT hf
    have v := congrArg σ u
    simpa only [id, eval_eq', map_sum, map_mul, map_prod, map_pow, map_zero, fun m => s1 _ (q m)] using v⟩
  have mem' : ∀ n (Q : MvPolynomial κ ℂ), Q.IsHomogeneous n → (∀ y ∈ W, eval (θ y) Q = 0) → eval (fun c => σ (θ z c)) Q = 0 :=
    fun n Q q h => mem.2 _ ⟨n, Q, q, fun _ => trivial, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)
  have c0 : σ (θ z c) ≠ 0 := (map_ne_zero σ).2 hc
  obtain ⟨z', hz', p⟩ := mvpolyPolyDef_182.image (fun c => σ (θ z c)) (fun e => c0 (congrFun e c))
    ((mvpolyPolyDef_182.polynomial_rings_prop_of_mvpoly_poly_lem_412 z (hW hz)).imp fun T h => ⟨h.1, by rw [← map_prod]; exact (map_ne_zero σ).2 h.2⟩)
    fun n Q q h => mem' n Q q fun y a => h y (hW a)
  obtain ⟨i, y, hy, p'⟩ := polynomial_rings_iff_lem_290 z' ⟨hz', by
    rintro _ ⟨n, Q, q, -, rfl⟩ h
    obtain ⟨s, s0, u⟩ := p
    have := mem' n Q q h
    rw [u, artin_galois_eq_zero_of_mvpoly_poly_lem_26 q] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ s0)⟩
  obtain ⟨w, hw, rfl⟩ := sub i hy
  exact ⟨_, ⟨i, rfl⟩, w, ⟨hw, core_arithmetic_ne_zero_lem_678 p' (core_arithmetic_ne_zero_lem_678 p c0)⟩, funext fun a =>
    (mvpoly_poly_iff_lem_160 p' _ _).symm.trans ((mvpoly_poly_iff_lem_160 p _ _).symm.trans ((map_div₀ σ _ _).symm.trans (s2 a)))⟩
theorem complex_analytic_mem_lem_112 (o : F.Subvariety X (polynomial_rings_iff_lem_218 θ) W) : ∃ s : Set ℂ, s.Countable ∧
    ∀ K : Subfield ℂ, s ⊆ K → ∀ p ∈ W, W ⊆ core_arithmetic_eq_lem_236 X θ K p → F.dim X (polynomial_rings_iff_lem_218 θ) W = artinGaloisDef_56 K (θ p) := by
  have : ∀ q : Σ n : ℕ, κ × (Fin n → κ), ∃ R : MvPolynomial (Fin q.1) ℂ,
      ¬ F.MatrixLinearNs2376 (F.mvpolyPolyIdealDef_66 θ q.2.1 W) q.2.2 → rename q.2.2 R ∈ F.mvpolyPolyIdealDef_66 θ q.2.1 W ∧ R ≠ 0 := fun q => by
    by_cases h : F.MatrixLinearNs2376 (F.mvpolyPolyIdealDef_66 θ q.2.1 W) q.2.2
    · exact ⟨0, fun n => (n h).elim⟩
    · obtain ⟨R, u⟩ := not_forall.1 h
      exact ⟨R, fun _ => Classical.not_imp.1 u⟩
  choose R hR using this
  refine ⟨⋃ q, Set.range fun m => (R q).coeff m, Set.countable_iUnion fun _ => Set.countable_range _, fun K s p hp sub => ?_⟩
  have n0 := mvpolyPolyDef_182.ne p (sub hp).1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n0
  rw [(G.f.val_fld_4112 _ _ _ _ _ mvpolyPolyDef_182).2 W c o ⟨p, hp, hc⟩]
  refine eq_of_forall_le_iff fun n => ((G.f.val_fld_2068 _ _ (((G.f.val_fld_1576 _ _ _ _ _ mvpolyPolyDef_182).2 c).1 W o ⟨p, hp, hc⟩).1).1 n).trans
    ((exists_congr fun j => ⟨fun h => ideal_iff_of_mvpoly_poly_lem_4.2 fun P o e => h P (artin_galois_mem_of_mvpoly_poly_lem_104.2 fun y a b =>
      (eval_rename j (linear_recurrence_le_lem θ c y) P).trans (tensor_liouville_eq_zero_of_mvpoly_poly_lem (sub a) b j o e)), fun h => by_contra fun u => ?_⟩).trans
      ((k.hRK _ _ K _ _ n0 n0).1 c hc n).symm)
  obtain ⟨u, v⟩ := hR ⟨n, c, j⟩ u
  exact v (ideal_iff_of_mvpoly_poly_lem_4.1 h _ (fun m => s (Set.mem_iUnion.2 ⟨⟨n, c, j⟩, m, rfl⟩))
    ((eval_rename j (linear_recurrence_le_lem θ c p) _).symm.trans (artin_galois_mem_of_mvpoly_poly_lem_104.1 u p hp hc)))
theorem artinGaloisDef_14 (hW : W ⊆ X) {m : ℕ} {Ω : Set (Fin m → ℂ)} {Φ : (Fin m → ℂ) → A} (op : IsOpen Ω) (IsNormLePred22 : Convex ℝ Ω) (z : 0 ∈ Ω)
    (im : Φ '' Ω = W) (matrix_linear_eq_lem_6810 : ∀ w ∈ Ω, ∀ c, AnalyticAt ℂ (fun w => θ (Φ w) c) w)
    (inj : ∀ w ∈ Ω, ∀ c, θ (Φ w) c ≠ 0 → Function.Injective (fderiv ℂ (fun w => linear_recurrence_le_lem θ c (Φ w)) w))
    (cl : ∀ x ∈ X, ∀ c, θ x c ≠ 0 → linear_recurrence_le_lem θ c x ∈ closure (linear_recurrence_le_lem θ c '' {y ∈ W | θ y c ≠ 0}) → ∃ y ∈ W, ConvexMeasureNs1122 (θ y) (θ x))
    (K : Subfield ℂ) (IsTensorLiouvilleLePred : Countable K) (r1 : ∀ x ∈ W, artinGaloisDef_56 K (θ x) ≤ m) : F.Subvariety X (polynomial_rings_iff_lem_218 θ) (IsAbsPropPred2 X θ W) ∧
      (∀ x ∈ IsAbsPropPred2 X θ W, ∃ y ∈ W, ConvexMeasureNs1122 (θ y) (θ x)) ∧ ∃ p ∈ W, W ⊆ core_arithmetic_eq_lem_236 X θ K p ∧ artinGaloisDef_56 K (θ p) = m := by
  classical
  have artinGaloisDef_1592 : ∀ y ∈ W, ∀ c, θ y c ≠ 0 → ∃ (Ψ : (Fin m → ℂ) → κ → ℂ) (ρ : ℝ), 0 < ρ ∧ Ψ 0 = linear_recurrence_le_lem θ c y ∧
      DifferentiableOn ℂ Ψ (Metric.ball 0 ρ) ∧ Function.Injective (fderiv ℂ Ψ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin m → ℂ) ρ, Ψ w ∈ linear_recurrence_le_lem θ c '' {x ∈ W | θ x c ≠ 0} := fun y hy c h0 => by
    obtain ⟨w, hw, rfl⟩ := im.ge hy
    obtain ⟨ρ, IsCoreArithmeticExistsPred468, hρ⟩ := Metric.eventually_nhds_iff_ball.1
      (Eventually.and (op.mem_nhds hw) ((matrix_linear_eq_lem_6810 w hw c).continuousAt.eventually_ne h0))
    have b := fun u (h : u ∈ Metric.ball (0 : Fin m → ℂ) ρ) => hρ (w + u) (by simpa using h)
    refine ⟨fun u => linear_recurrence_le_lem θ c (Φ (w + u)), ρ, IsCoreArithmeticExistsPred468, by simp only [add_zero], fun u a => DifferentiableAt.differentiableWithinAt ?_, ?_,
      fun u a => ⟨_, ⟨im.le ⟨_, (b u a).1, rfl⟩, (b u a).2⟩, rfl⟩⟩
    · exact (differentiableAt_pi.2 fun i => ((matrix_linear_eq_lem_6810 _ (b u a).1 i).div (matrix_linear_eq_lem_6810 _ (b u a).1 c) (b u a).2).differentiableAt :
        DifferentiableAt ℂ (fun w => linear_recurrence_le_lem θ c (Φ w)) (w + u)).comp u (differentiableAt_id.const_add w)
    · rw [fderiv_comp_add_left (f := fun w => linear_recurrence_le_lem θ c (Φ w)), add_zero]
      exact inj w hw c h0
  have ae : ∀ P, AnalyticOnNhd ℂ (fun w => eval (θ (Φ w)) P) Ω := fun P w hw => mvpoly_poly_eq_lem_680 (matrix_linear_eq_lem_6810 w hw) P
  have m0 : Φ 0 ∈ W := im.le ⟨_, z, rfl⟩
  have schemesCurvesDef_666 : F.Subvariety X (polynomial_rings_iff_lem_218 θ) (IsAbsPropPred2 X θ W) := (G.f.val_fld_1576 _ _ _ _ _ mvpolyPolyDef_182).1 W hW ⟨_, m0⟩ (by
    rintro _ ⟨n, Q, -, -, rfl⟩ _ ⟨n', Q', -, -, rfl⟩ h
    refine ((G.f.val_fld_3004 _ Ω _ op IsNormLePred22 (ae Q).differentiableOn).2 _ (ae Q').differentiableOn fun w hw => h _ (im.le ⟨w, hw, rfl⟩)).imp
      (fun e y a => ?_) fun e y a => ?_ <;> obtain ⟨w, hw, rfl⟩ := im.ge a <;> exact e w hw)
  have : Countable (MvPolynomial κ K) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨w₀, hw₀, gen⟩ := k.val_fld_6564 _ Ω (Set.range fun Q w => eval (θ (Φ w)) (map K.subtype Q)) op
    (IsNormLePred22.isConnected ⟨0, z⟩) (Set.countable_range _) (by rintro _ ⟨Q, rfl⟩; exact ae _)
  have m₀ : Φ w₀ ∈ W := im.le ⟨_, hw₀, rfl⟩
  have sub : W ⊆ core_arithmetic_eq_lem_236 X θ K (Φ w₀) := fun x hx => ⟨hW hx, by
    rintro _ ⟨n, P, -, o, rfl⟩ e
    obtain ⟨Q, rfl⟩ := schemes_curves_iff_lem.1 o
    obtain ⟨w, hw, rfl⟩ := im.ge hx
    exact gen _ ⟨Q, rfl⟩ e w hw⟩
  have x0 := mvpolyPolyDef_182.ne _ (hW m₀)
  refine ⟨schemesCurvesDef_666, fun x hx => ?_, _, m₀, sub, (r1 _ m₀).antisymm ?_⟩
  swap
  · obtain ⟨c, hc⟩ := Function.ne_iff.1 x0
    obtain ⟨Ψ, ρ, IsCoreArithmeticExistsPred468, -, d, inj, mem⟩ := artinGaloisDef_1592 _ m₀ c hc
    obtain ⟨j, hj⟩ := G.f.val_fld_4236 _ _ Ψ ρ IsCoreArithmeticExistsPred468 d inj
    refine ((k.hRK _ _ K _ _ x0 x0).1 c hc _).2 ⟨j, ideal_iff_of_mvpoly_poly_lem_4.2 fun P o e => hj P fun w hw => ?_⟩
    obtain ⟨y, hy, e'⟩ := mem w hw
    rw [← e']
    exact tensor_liouville_eq_zero_of_mvpoly_poly_lem (sub hy.1) hy.2 j o e
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (mvpolyPolyDef_182.ne x hx.1)
  obtain ⟨U, hU, xU⟩ := mvpolyPolyDef_182.polynomial_rings_prop_of_mvpoly_poly_lem_412 x hx.1
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (G.f.val_fld_1576 _ _ _ _ _ mvpolyPolyDef_182).2 c
  have pr := (linear_recurrence_eq_lem_486 _ schemesCurvesDef_666 ⟨x, hx, hc⟩).1
  rw [ideal_eq_lem_58 hW] at pr
  have hh : ∀ y : κ → ℂ, eval y (∏ i ∈ U, MvPolynomial.X i) = ∏ i ∈ U, y i := fun y => by simp only [map_prod, eval_X]
  obtain ⟨y, hy, e⟩ := G.f.val_fld_3952 _ _ (∏ i ∈ U, MvPolynomial.X i) m _ pr rfl
    (mvpoly_poly_ne_zero_lem_56 pr fun j => by
      by_contra! n
      have c0 : θ (Φ w₀) c ≠ 0 := fun e => pr.1 ((Ideal.eq_top_iff_one _).2 (artin_galois_mem_of_mvpoly_poly_lem_104.2 fun y a b =>
        ((tensor_liouville_ne_zero_lem_2 (sub a) b).1 e).elim))
      have := ((k.hRK _ _ K _ _ x0 x0).1 c c0 _).2 ⟨j, ideal_iff_of_mvpoly_poly_lem_4.2 fun P o e => by_contra fun p => n P p
        (artin_galois_mem_of_mvpoly_poly_lem_104.2 fun y a b => (eval_rename j (linear_recurrence_le_lem θ c y) P).trans (tensor_liouville_eq_zero_of_mvpoly_poly_lem (sub a) b j o e))⟩
      have := r1 _ m₀
      omega)
    (fun y hy h0 => by
      obtain ⟨τ, t1, t2, rfl⟩ := (linear_recurrence_eq_lem_500 (F.mvpolyPolyIdealDef_66 θ c W) fun P h => artin_galois_mem_of_mvpoly_poly_lem_104.2 fun y a => artin_galois_mem_of_mvpoly_poly_lem_104.1 h y (hW a)).1 y
        (fun P h => closure_minimal (t := {u | eval u P = 0}) (by rintro _ ⟨z, a, rfl⟩; exact artin_galois_mem_of_mvpoly_poly_lem_104.1 h z a.1 a.2)
          (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const) hy) ⟨U, hU, hh y ▸ h0⟩
      obtain ⟨y, a, p⟩ := cl τ t1.1 c t2 hy
      exact ⟨y, ⟨a, core_arithmetic_ne_zero_lem_678 p t2⟩, funext fun i => (mvpoly_poly_iff_lem_160 p c i).symm⟩)
    (by rintro _ ⟨y, hy, rfl⟩ -; exact artinGaloisDef_1592 y hy.1 c hy.2)
    (linear_recurrence_le_lem θ c x) (fun P h => artin_galois_mem_of_mvpoly_poly_lem_104.1 ((ideal_eq_lem_58 hW c).ge h) x hx hc)
    (hh _ ▸ Finset.prod_ne_zero_iff.2 fun i h => div_ne_zero (Finset.prod_ne_zero_iff.1 xU i h) hc)
  exact ⟨y, hy.1, mvpoly_poly_iff_lem_150 hy.2 hc e⟩
end MixedShimura.MatrixLinearNs1010
