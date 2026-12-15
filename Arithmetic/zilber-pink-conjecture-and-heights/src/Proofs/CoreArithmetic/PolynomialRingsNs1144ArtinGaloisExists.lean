import Proofs.MatrixLinear.MatrixLinearNs2598CardExists116
import Proofs.MatrixLinear.TopMatrixEq772
import Proofs.PolynomialRings.PolynomialRingsNs1144LinearRecurrenceIff
set_option autoImplicit false
namespace CoreArithmeticNs192.PolynomialRingsNs1144
open Matrix Complex Set CoreArithmeticNs192.ConvexMeasureNs1588 CoreArithmeticNs192.CoreArithmeticNs2082 CoreArithmeticNs192.MatrixLinearNs2598
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint Lie IsAbsExistsPred6)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w k l : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g} {j : G → ArtinGaloisNs1088 g → ℂ} {Λ Γ : Subgroup G}
  {f f' : ArtinGaloisNs1088 g → ℂ} {W : Set (ArtinGaloisNs1088 g)}

theorem artin_galois_exists_lem_6 {A : Type} {𝒱 : Set (A → ℂ)} (h0 : 𝒱.Nonempty) (h : ∀ f ∈ 𝒱, ∀ f' ∈ 𝒱, ∀ c : ℂ, (fun x => f x + c * f' x) ∈ 𝒱)
    {P : Set A} (hP : P.Finite) : (∀ p ∈ P, ∃ f ∈ 𝒱, f p ≠ 0) → ∃ f ∈ 𝒱, ∀ p ∈ P, f p ≠ 0 := by
  induction P, hP using Set.Finite.induction_on with
  | empty => exact fun _ => h0.imp fun _ u => ⟨u, nofun⟩
  | @insert p P _ hP ih =>
    intro u
    obtain ⟨⟨f', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩, u⟩ := forall_mem_insert.1 u
    obtain ⟨f, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := ih u
    obtain ⟨c, hc⟩ := ((hP.insert p).image fun x => -f x / f' x).exists_notMem
    refine ⟨_, h f polynomial_rings_eq_lem_3516 f' mvpoly_poly_eq_lem_1986 c, fun x hx e => ?_⟩
    by_cases z : f' x = 0
    · exact hx.elim (fun v => polynomial_rings_eq_lem_4406 (v ▸ z)) fun v => polynomial_rings_exists_lem_690 x v (by simpa [z] using e)
    · exact hc ⟨x, hx, (div_eq_iff z).2 (neg_eq_of_add_eq_zero_right e)⟩

theorem matrix_linear_eq_lem_13952 (c : ℂ) : IsForm 𝔥 a j w Λ 0 fun _ => c :=
  ⟨differentiableOn_const _, fun _ _ _ _ => by simp, ‖c‖ ^ 2, 0, fun _ _ _ _ => by simp⟩
theorem artin_galois_eq_lem_1156 (h : IsForm 𝔥 a j w Λ k f) (h' : IsForm 𝔥 a j w Λ l f') : IsForm 𝔥 a j w Λ (k + l) fun τ => f τ * f' τ := by
  obtain ⟨C, n, b⟩ := h.submodule_mem_lem_284
  obtain ⟨C', n', b'⟩ := h'.submodule_mem_lem_284
  refine ⟨h.holo.mul h'.holo, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C * C', n + n',
    fun τ t Y y => ?_⟩
  have := det_lt_lem t
  rw [norm_mul, mul_pow, mul_add, pow_add, pow_add, mul_mul_mul_comm, mul_mul_mul_comm C]
  exact mul_le_mul (b τ t Y y) (b' τ t Y y) (by positivity) (le_trans (by positivity) (b τ t Y y))
theorem zmod_eq_lem_1160 (h : IsForm 𝔥 a j w Λ k f) (h' : IsForm 𝔥 a j w Λ k f') : IsForm 𝔥 a j w Λ k fun τ => f τ + f' τ := by
  obtain ⟨C, n, b⟩ := h.submodule_mem_lem_284
  obtain ⟨C', n', b'⟩ := h'.submodule_mem_lem_284
  refine ⟨h.holo.add h'.holo, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, 2 * |C| + 2 * |C'|, n + n',
    fun τ t Y y => ?_⟩
  have p := (pow_pos (det_lt_lem t) (w * k)).le
  have q : 1 ≤ 1 + (Yᵀ * Y).trace := le_add_of_nonneg_right (matrix_linear_exists_lem_196 Y)
  have mvpoly_poly_eq_lem_1986 := (b τ t Y y).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ q (Nat.le_add_right n n'))
    (by positivity) (abs_nonneg _))
  have polynomial_rings_eq_lem_4406 := (b' τ t Y y).trans (mul_le_mul (le_abs_self C') (pow_le_pow_right₀ q (Nat.le_add_left n' n))
    (by positivity) (abs_nonneg _))
  have polynomial_rings_eq_lem_3516 : ‖f τ + f' τ‖ ^ 2 ≤ 2 * ‖f τ‖ ^ 2 + 2 * ‖f' τ‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by nlinarith [sq_nonneg (‖f τ‖ - ‖f' τ‖)])
  linarith [mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_3516 p]
theorem polynomial_rings_iff_lem_366 : Closed2 (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Λ) ∅ :=
  closed_iff_lem.2 ⟨empty_subset _, fun _ _ _ => ⟨_, ⟨0, matrix_linear_eq_lem_13952 1⟩, one_ne_zero, nofun⟩⟩
theorem core_arithmetic_prop_lem_1228 (Y Z : Set (ArtinGaloisNs1088 g)) (y : Closed2 (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Λ) Y) (z : Closed2 (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Λ) Z) :
    Closed2 (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Λ) (Y ∪ Z) :=
  closed_iff_lem.2 ⟨union_subset (closed_iff_lem.1 y).1 (closed_iff_lem.1 z).1, fun x u n =>
    let ⟨_, ⟨_, mvpoly_poly_eq_lem_1986⟩, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (closed_iff_lem.1 y).2 x u fun v => n (.inl v)
    let ⟨_, ⟨_, c1⟩, c2, matrix_linear_eq_lem_12938⟩ := (closed_iff_lem.1 z).2 x u fun v => n (.inr v)
    ⟨_, ⟨_, artin_galois_eq_lem_1156 mvpoly_poly_eq_lem_1986 c1⟩, mul_ne_zero polynomial_rings_eq_lem_4406 c2, fun σ v => mul_eq_zero.2 (v.imp (polynomial_rings_eq_lem_3516 σ) (matrix_linear_eq_lem_12938 σ))⟩⟩

variable (d : SchemesCurvesNs262 𝔥 a j w)
include d
theorem core_arithmetic_exists_lem_890 (h : Closed2 (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Λ) W) : ∀ s ∈ Λ, ∀ x ∈ W, a s x ∈ W := fun s u x v => by
  obtain ⟨T, t, rfl⟩ := h
  exact ⟨core_arithmetic_mem_lem_340 d s v.1, fun f b => (t b).elim fun k c => by rw [c.inv s u x v.1, v.2 f b, mul_zero]⟩
theorem core_arithmetic_eq_lem_18394 (n : Λ.Normal) (h : IsForm 𝔥 a j w Λ k f) (γ : G) : IsForm 𝔥 a j w Λ k (idealIdealDef a j k f γ) :=
  have b := matrix_linear_eq_lem_1580 d ⟨h.holo, h.submodule_mem_lem_284⟩ γ
  ⟨b.1, fun δ u τ t => by rw [matrix_linear_mem_lem_518 d γ δ t, matrix_linear_mem_lem_1726 d h (n.conj_mem δ u γ) t], b.2⟩
theorem matrix_iff_lem_28 (n : Λ.Normal) (h : Closed2 (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Λ) W) (γ : G) :
    Closed2 (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Λ) (a γ '' W) := by
  obtain ⟨h1, h2⟩ := closed_iff_lem.1 h
  refine closed_iff_lem.2 ⟨fun _ ⟨x, u, e⟩ => e ▸ core_arithmetic_mem_lem_340 d γ (h1 u), fun x u z => ?_⟩
  obtain ⟨f, ⟨k, f1⟩, f2, linear_recurrence_eq_lem_228⟩ := h2 _ (core_arithmetic_mem_lem_340 d γ⁻¹ u) fun v => z ⟨_, v, core_arithmetic_iff_lem_708 d γ u⟩
  refine ⟨_, ⟨k, core_arithmetic_eq_lem_18394 d n f1 γ⁻¹⟩, mt (artin_galois_eq_zero_lem_526 d _ u).1 f2, forall_mem_image.2 fun y v => ?_⟩
  rw [artin_galois_eq_zero_lem_526 d _ (core_arithmetic_mem_lem_340 d γ (h1 v)), det_eq_lem_222 d γ (h1 v)]
  exact linear_recurrence_eq_lem_228 y v
theorem combinatorics_graph_le_lem_2430 (n : Λ.Normal) (artin_galois_mem_lem_526 : Λ.FiniteIndex) (le : Λ ≤ Γ) (W : Set (ArtinGaloisNs1088 g)) :
    Closed2 (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Γ) W ↔ Closed2 (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Λ) W ∧ IsAbsExistsPred10 a Γ W = W := by
  refine ⟨fun h => ⟨h.imp fun T t => ⟨fun f u => (t.1 u).imp fun k c => ⟨c.holo, fun γ v => c.inv γ (le v), c.submodule_mem_lem_284⟩, t.2⟩,
    (matrix_le_lem_184 d (closed_iff_lem.1 h).1).2 (core_arithmetic_exists_lem_890 d h)⟩, fun ⟨h, e⟩ => ?_⟩
  obtain ⟨h1, h2⟩ := closed_iff_lem.1 h
  refine closed_iff_lem.2 ⟨h1, fun p u z => ?_⟩
  obtain ⟨f, ⟨k, f1⟩, f2, linear_recurrence_eq_lem_228⟩ := h2 p u z
  obtain ⟨F, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩, polynomial_rings_eq_lem_3516⟩ := artin_galois_exists_lem_6 (𝒱 := {f | IsForm 𝔥 a j w Λ k f ∧ ∀ x ∈ W, f x = 0}) ⟨f, f1, linear_recurrence_eq_lem_228⟩
    (fun f u f' v c => ⟨zmod_eq_lem_1160 u.1 (zero_add k ▸ artin_galois_eq_lem_1156 (matrix_linear_eq_lem_13952 c) v.1 :), fun x t => by simp [u.2 x t, v.2 x t]⟩)
    ((toFinite {c : G ⧸ Λ | c.out ∈ Γ}).image fun c => a c.out⁻¹ p) (forall_mem_image.2 fun c hc =>
      ⟨_, ⟨core_arithmetic_eq_lem_18394 d n f1 c.out, fun x t => (artin_galois_eq_zero_lem_526 d _ (h1 t)).2 (linear_recurrence_eq_lem_228 _ ((matrix_le_lem_184 d h1).1 e _ hc x t))⟩,
        fun v => f2 (core_arithmetic_iff_lem_708 d c.out u ▸ (artin_galois_eq_zero_lem_526 d _ (core_arithmetic_mem_lem_340 d _ u)).1 v)⟩)
  obtain ⟨F', c1, c2⟩ := (norm_integral_eq_of_measurable_lem g 𝔥 G a j w d Λ F ⟨k, mvpoly_poly_eq_lem_1986⟩).2 artin_galois_mem_lem_526 Γ
  refine ⟨F', c1, fun v => ?_, fun x t => (c2 x (h1 t)).2 ⟨1, one_mem _, (d.mul x (h1 t)).1.symm ▸ polynomial_rings_eq_lem_4406 x t⟩⟩
  obtain ⟨γ, v1, v2⟩ := (c2 p u).1 v
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ⁻¹
  refine polynomial_rings_eq_lem_3516 _ ⟨(γ⁻¹ : G), show _ ∈ Γ from hs ▸ mul_mem (inv_mem v1) (le s.2), rfl⟩ ?_
  simp only [hs]
  rw [_root_.mul_inv_rev, inv_inv, core_arithmetic_eq_lem_12912 d _ _ u, mvpoly_poly_eq_lem_1986.inv _ (inv_mem s.2) _ (core_arithmetic_mem_lem_340 d γ u), v2, mul_zero]
theorem core_arithmetic_eq_lem_18654 (Γ : Subgroup G) : IsCoreArithmeticMemPred40 a Γ (IsAbsExistsPred6 𝔥) := fun x u =>
  ⟨(d.mul x u).1, fun γ _ => ⟨core_arithmetic_mem_lem_340 d γ u, fun δ _ => core_arithmetic_eq_lem_12912 d δ γ u⟩⟩
theorem SchemesCurvesNs32 (n : Λ.Normal) (artin_galois_mem_lem_526 : Λ.FiniteIndex) : CombinatoricsGraphNs30 a Λ (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Λ) (forms 𝔥 a j w ⊤) :=
  ⟨core_arithmetic_eq_lem_18654 d ⊤, artin_galois_mem_lem_526, polynomial_rings_iff_lem_366, core_arithmetic_prop_lem_1228, fun _ h => matrix_iff_lem_28 d n h, fun _ h => core_arithmetic_exists_lem_890 d h, combinatorics_graph_le_lem_2430 d n artin_galois_mem_lem_526 le_top⟩
theorem convex_measure_le_lem_1360 (le : Λ ≤ Γ) (h : W ⊆ IsAbsExistsPred6 𝔥) : IsAbsExistsPred10 a Γ (IsAbsExistsPred10 a Λ W) = IsAbsExistsPred10 a Γ W :=
  Subset.antisymm (fun _ ⟨γ, v, _, ⟨δ, t, τ, u, e⟩, e'⟩ => ⟨γ * δ, mul_mem v (le t), τ, u, by
    rw [core_arithmetic_eq_lem_12912 d _ _ (h u), ← e, e']⟩) fun _ ⟨γ, v, τ, u, e⟩ => ⟨γ, v, τ, ⟨1, Λ.one_mem, τ, u, (d.mul τ (h u)).1.symm⟩, e⟩
theorem complex_analytic_prop_lem_118 (le : Λ ≤ Γ) (S' : Set (ArtinGaloisNs1088 g)) : WittSubspaceNs904 𝔥 a Γ S' ↔ ∃ S, WittSubspaceNs904 𝔥 a Λ S ∧ S' = IsAbsExistsPred10 a Γ S :=
  ⟨fun ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, e⟩ => ⟨_, ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, rfl⟩, e.trans (convex_measure_le_lem_1360 d le (Top.artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486)).symm⟩,
    fun ⟨_, ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, e⟩, e'⟩ => ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, by rw [e', e, convex_measure_le_lem_1360 d le (Top.artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486)]⟩⟩
theorem core_arithmetic_eq_lem_23084 (dom : MatrixLinearNs1186) (n : Λ.Normal) (h : WittSubspaceNs904 𝔥 a Λ W) (γ : G) : WittSubspaceNs904 𝔥 a Λ (a γ '' W) := by
  obtain ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, rfl⟩ := h
  obtain ⟨h_step_hyp_25170, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := dom g 𝔥 G a j w d γ 𝔨 linear_recurrence_eq_lem_486
  have m := Top.artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486
  refine ⟨h_step_hyp_25170, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406 ▸ linear_recurrence_eq_lem_500.image _, polynomial_rings_eq_lem_4406 ▸ Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
    exact ⟨_, n.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by rw [← core_arithmetic_eq_lem_12912 d _ _ (m u), ← core_arithmetic_eq_lem_12912 d _ _ (m u), inv_mul_cancel_right]⟩
  · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, n.conj_mem' s s1 γ, x, u, rfl⟩, by
      rw [← core_arithmetic_eq_lem_12912 d _ _ (m u), ← core_arithmetic_eq_lem_12912 d _ _ (m u), mul_assoc γ⁻¹, mul_inv_cancel_left]⟩

end CoreArithmeticNs192.PolynomialRingsNs1144
