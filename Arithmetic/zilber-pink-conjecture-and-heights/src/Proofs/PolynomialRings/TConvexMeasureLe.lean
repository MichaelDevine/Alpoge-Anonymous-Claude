import Proofs.PolynomialRings.MixedShimuraBoundsMatrixLinear486
import Proofs.ComplexAnalytic.MatrixLinearNs1010MatrixLinearEq
import Proofs.PolynomialRings.TLift
import Proofs.PolynomialRings.MPolynomialRingsIff
import Proofs.MatrixLinear.PolynomialRingsNs1360MatrixEq724

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.T
open MvPolynomial Filter Topology Set Function PureShimura PureShimura.MatrixLinearNs806.MatrixLinearNs1610 MixedShimura MixedShimura.CoreArithmeticNs3622 MixedShimura.T MixedShimura.M PureShimuraBounds.U
open MatrixLinearNs2372 (ConvexMeasureNs1122 ArtinGaloisNs1088)
open MatrixLinearNs2372.F (Closed2 polynomial_rings_iff_lem_218 CoreArithmeticNs262 linear_recurrence_le_lem)
open OptimalSubvarieties (co absDef_574 MatrixLinearNs1276 DetStruct)
open MixedShimura.MatrixLinearNs1010 (matrix_linear_eq_lem_3008 matrix_linear_eq_lem_12252 mvpoly_poly_iff_lem_150 core_arithmetic_ne_zero_lem_678)
variable {g r j M : ℕ}

theorem convex_measure_le_lem_18 (x : CoreArithmeticStruct38) {D : PolynomialRingsNs280} (abelian_heights_eq_lem_2914 : 3 ∣ M) (j : ℕ) : ∀ (E : PolynomialRingsNs280) (e : Fin j × Fin D.n ≃ Fin E.n), PolynomialRingsNs1360.PolynomialRingsNs922 e →
    (∀ w (f : Fin j → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (∀ i, D.ArtinGaloisNs1316 M w (f i)) → ∃ F, E.ArtinGaloisNs1316 M w F ∧ ∀ p, F (PolynomialRingsNs1360.matrixLinearDef_486 e p) = ∏ i, f i (p i)) ∧
    ∀ δ : Fin j → matrixLinearDef_768 D.n, (∀ i, δ i ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) → ∃ η ∈ E.core_arithmetic_eq_of_matrix_lem_476 M, ∀ p, arithmeticAction η (PolynomialRingsNs1360.matrixLinearDef_486 e p) = PolynomialRingsNs1360.matrixLinearDef_486 e fun i => arithmeticAction (δ i) (p i) := by
  induction j with
  | zero =>
    intro E e _
    have := e.symm.isEmpty
    exact ⟨fun w f _ => ⟨1, ⟨(CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 E).one_mem, fun γ _ y _ => by simp [PolynomialRingsNs280.detDef_26]⟩, fun _ => rfl⟩,
      fun _ _ => ⟨1, one_mem _, fun _ => Subsingleton.elim _ _⟩⟩
  | succ j ih =>
    intro E' e' h'
    obtain ⟨E, e, h⟩ := PolynomialRingsNs1360.tensorPower D j
    obtain ⟨a, b⟩ := ih E e h
    have h := h.card_prod_le_lem_40.2 h'
    refine ⟨fun w f u => ?_, fun δ u => ?_⟩
    · obtain ⟨F, v, q⟩ := a w (Fin.tail f) fun i => u _
      refine ⟨fun z => f 0 (fun i => z (((PolynomialRingsNs1360.core_arithmetic_le_lem e).trans e') (.inl i))) * F fun i => z (((PolynomialRingsNs1360.core_arithmetic_le_lem e).trans e') (.inr i)),
        ⟨CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_1202 ((CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 E').mul_mem (polynomial_rings_mem_lem_274 h x.ch (u 0).1) (polynomial_rings_mem_lem_628 h x.ch v.1)) fun _ _ => rfl, fun γ k z m => ?_⟩,
        fun p => ?_⟩
      · obtain ⟨α, s, β, t, rfl⟩ := (core_arithmetic_iff_lem_34 h x.lv abelian_heights_eq_lem_2914 γ).1 k
        obtain ⟨y, y', rfl⟩ := core_arithmetic_iff_lem_196 ((PolynomialRingsNs1360.core_arithmetic_le_lem e).trans e') z
        obtain ⟨c, c'⟩ := (core_arithmetic_iff_lem_788 h y y').1 m
        beta_reduce
        rw [core_arithmetic_iff_lem_100, core_arithmetic_eq_lem_6668, core_arithmetic_exists_lem_1236, core_arithmetic_eq_lem_6668, core_arithmetic_exists_lem_1236, mvpoly_poly_supp_eq_lem_38, core_arithmetic_eq_lem_17064 h x.ch c c', (u 0).2 α s y c, v.2 β t y' c']
        ring
      · beta_reduce
        rw [PolynomialRingsNs1360.matrix_linear_eq_lem_9378 e, core_arithmetic_eq_lem_6668, core_arithmetic_exists_lem_1236, q, Fin.prod_univ_succ]; rfl
    · obtain ⟨η, v, q⟩ := b (Fin.tail δ) fun i => u _
      exact ⟨_, (core_arithmetic_iff_lem_34 h x.lv abelian_heights_eq_lem_2914 _).2 ⟨_, u 0, η, v, rfl⟩, fun p => by rw [PolynomialRingsNs1360.matrix_linear_eq_lem_9378 e, PolynomialRingsNs1360.matrix_linear_eq_lem_9378 e, core_arithmetic_iff_lem_100, q]; rfl⟩

theorem polynomial_rings_mem_of_cont_abs_lem : ∀ j, Continuous (OptimalSubvarieties.MatrixLinearNs192.matrixLinearDef_486 (g := g) (r := r) j)
  | 0 => continuous_const
  | j + 1 => (((polynomial_rings_mem_of_cont_abs_lem j).comp (continuous_pi fun i => continuous_apply i.castSucc)).matrix_fromBlocks continuous_const continuous_const
      (continuous_apply (Fin.last j))).matrix_reindex (OptimalSubvarieties.convex_measure_eq_lem_4402 _ _ g r) (OptimalSubvarieties.convex_measure_eq_lem_4402 _ _ g r)
theorem matrix_linear_prop_of_matrix_abs_lem_6 (matrix_det_ne_zero_of_lin_indep_lem_4 : OptimalSubvarieties.MatrixLinearNs192.MatrixLinearStruct158) (j) (T : Fin j → ArtinGaloisNs1088 (g + r)) (h : ∀ i, T i ∈ absDef_574 g r) : OptimalSubvarieties.MatrixLinearNs192.matrixLinearDef_486 j T ∈ absDef_574 (g * j) (r * j) :=
  ((matrix_det_ne_zero_of_lin_indep_lem_4 g r j 0).1.choose_spec T h).1
variable (a : CoreArithmeticStruct268) (matrix_det_ne_zero_of_lin_indep_lem_4 : OptimalSubvarieties.MatrixLinearNs192.MatrixLinearStruct158)
include a
include matrix_det_ne_zero_of_lin_indep_lem_4 in
theorem matrix_abs_mem_lem : ∀ j (γ : Fin j → MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)), (∀ i, MatrixLinearNs1276 (γ i)) → ∃ β : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g * j + r * j), MatrixLinearNs1276 β ∧
    ∀ T, (∀ i, T i ∈ absDef_574 g r) → MatrixLinearNs2372.arithmeticAction β.1 (OptimalSubvarieties.MatrixLinearNs192.matrixLinearDef_486 j T) = OptimalSubvarieties.MatrixLinearNs192.matrixLinearDef_486 j fun i => MatrixLinearNs2372.arithmeticAction (γ i).1 (T i)
  | 0, _, _ => ⟨1, fun _ => Matrix.one_mulVec _, fun _ _ => Matrix.ext fun i => i.elim0⟩
  | j + 1, γ, u => by
    obtain ⟨β, v, q⟩ := matrix_abs_mem_lem j (Fin.init γ) fun _ => u _
    obtain ⟨δ, w, -, k⟩ := (a.l.val_fld_366 (g * j) (r * j) g r).2.1 β _ v (u (Fin.last j))
    exact ⟨δ, w, fun T m => (k _ (matrix_linear_prop_of_matrix_abs_lem_6 matrix_det_ne_zero_of_lin_indep_lem_4 j _ fun _ => m _) _ (m _)).trans (congrArg (OptimalSubvarieties.zmodDef_96 · _) (q _ fun _ => m _))⟩
variable (m0 : 0 < M) (log_sum_prod_exists_lem : 2 ∣ M)
include m0 log_sum_prod_exists_lem
theorem combinatorics_graph_exists_lem_356 {T : ArtinGaloisNs1088 (g + r)} (m : T ∈ absDef_574 g r) : ∃ c, co M T (none, c) ≠ 0 := by
  obtain ⟨c, u⟩ := ne_iff.1 ((a.b.val_fld_3134 g M m0 log_sum_prod_exists_lem (OptimalSubvarieties.tau_2 T) m.2).1 ((OptimalSubvarieties.polynomial_rings_eq_lem_2610 T).mulVec fun j => OptimalSubvarieties.suppCoeffDef none j))
  refine ⟨c, ?_⟩
  rw [(((a.b.hB1 g r).1 T m).2.2.2 M (none, c)).1, MatrixLinearNs2372.ex]
  exact mul_ne_zero u (Complex.exp_ne_zero _)
include matrix_det_ne_zero_of_lin_indep_lem_4 in
theorem abs_exists_lem_474 : ∀ j (T₀ : Fin j → ArtinGaloisNs1088 (g + r)), (∀ i, T₀ i ∈ absDef_574 g r) → ∀ i, ∃ μ : (Fin j → ArtinGaloisNs1088 (g + r)) → ℂ, μ T₀ ≠ 0 ∧
    ∀ k, ∃ k', ∀ T, (∀ i, T i ∈ absDef_574 g r) → co M (OptimalSubvarieties.MatrixLinearNs192.matrixLinearDef_486 j T) k' = μ T * co M (T i) k
  | 0, _, _, i => i.elim0
  | j + 1, T₀, u, i => by
    obtain ⟨π₁, π₂, h1, h2⟩ := (a.b.hB1 g r).2 (g * j) (r * j) M
    have h : ∀ T : Fin (j + 1) → ArtinGaloisNs1088 (g + r), (∀ i, T i ∈ absDef_574 g r) → ∀ k, co M (OptimalSubvarieties.MatrixLinearNs192.matrixLinearDef_486 (j + 1) T) k =
      co M (OptimalSubvarieties.MatrixLinearNs192.matrixLinearDef_486 j (Fin.init T)) (π₁ k) * co M (T (Fin.last j)) (π₂ k) := fun T m => h1 _ (matrix_linear_prop_of_matrix_abs_lem_6 matrix_det_ne_zero_of_lin_indep_lem_4 j _ fun _ => m _) _ (m _)
    cases i using Fin.lastCases with
    | last =>
      obtain ⟨c, v⟩ := combinatorics_graph_exists_lem_356 a m0 log_sum_prod_exists_lem (matrix_linear_prop_of_matrix_abs_lem_6 matrix_det_ne_zero_of_lin_indep_lem_4 j (Fin.init T₀) fun _ => u _)
      exact ⟨fun T => co M (OptimalSubvarieties.MatrixLinearNs192.matrixLinearDef_486 j (Fin.init T)) (none, c), v, fun k => (h2 (none, c) k (.inl rfl)).imp fun k' w T m => by
        rw [h T m, w.1, w.2]⟩
    | cast i =>
      obtain ⟨c, v⟩ := combinatorics_graph_exists_lem_356 a m0 log_sum_prod_exists_lem (u (Fin.last j))
      obtain ⟨μ, n, q⟩ := abs_exists_lem_474 j (Fin.init T₀) (fun _ => u _) i
      refine ⟨fun T => μ (Fin.init T) * co M (T (Fin.last j)) (none, c), mul_ne_zero n v, fun k => ?_⟩
      obtain ⟨k₁, q⟩ := q k
      exact (h2 k₁ (none, c) (.inr rfl)).imp fun k' w T m => by rw [h T m, w.1, w.2, q (Fin.init T) fun _ => m _, mul_right_comm]; rfl
omit log_sum_prod_exists_lem

variable (x : CoreArithmeticStruct38) {B : CoreArithmeticNs3622 g} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {𝒮 : Finset (Finset (MatrixLinearNs2372.MatrixLinearNs1568 g M))}
  (coreArithmeticDef_2492 : DetStruct g r M 𝒮) (b : B.D.Base M θ 𝒯)
include x
omit m0 in
theorem core_arithmetic_mem_lem_602 {N γ δ} (u : MatrixLinearNs1276 γ) (v : δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 N) {p} (h : p ∈ B.X r) : matrix_linear_eq_lem_120 γ δ p ∈ B.X r :=
  ⟨OptimalSubvarieties.polynomial_rings_mem_lem_578 a.G a.l u h.1, AbelianHeightsNs16.polynomial_rings_mem_lem_578 x.lv v h.2⟩
include coreArithmeticDef_2492 b
omit m0 in
theorem IsWittProdEqZeroPred {γ δ} (u : MatrixLinearNs1276 γ) (v : δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 1) : CoreArithmeticNs262 (B.X r) (polynomial_rings_iff_lem_218 (CoreArithmeticNs3622.artin_galois_exists_lem_240 (co M) θ)) fun p z => p ∈ B.X r ∧ z = matrix_linear_eq_lem_120 γ δ p := by
  have fwd : ∀ {γ δ}, MatrixLinearNs1276 γ → δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 1 → ∀ f ∈ polynomial_rings_iff_lem_218 (CoreArithmeticNs3622.artin_galois_exists_lem_240 (co M) θ), ∃ f' ∈ polynomial_rings_iff_lem_218 (CoreArithmeticNs3622.artin_galois_exists_lem_240 (co M) θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (matrix_linear_eq_lem_120 γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨e, e0, m⟩ := coreArithmeticDef_2492.mono
    obtain ⟨π, ζ, h1, -, h3⟩ := m γ u
    obtain ⟨G, g1, g2⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 x b v
    refine ⟨_, ⟨_, bind₁ (fun i => C (ζ i.1)⁻¹ * rename ((i.1.1, π i.1.1 i.1.2), ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    obtain ⟨s, -, hs⟩ := h3 _ w.1
    have h : ConvexMeasureNs1122 (co M p.1) fun i => (ζ i)⁻¹ * co M (MatrixLinearNs2372.arithmeticAction γ.1 p.1) (i.1, π i.1 i.2) :=
      ⟨s, fun z => OptimalSubvarieties.C.supp_abs_ne_lem coreArithmeticDef_2492 (OptimalSubvarieties.polynomial_rings_mem_lem_578 a.G a.l u w.1) (funext fun i => by simpa [z] using hs (i.1, (π i.1).symm i.2)),
        funext fun i => by
          rw [inv_mul_eq_iff_eq_mul₀ fun z => by simpa [z, e0.ne'] using h1 i, hs, Pi.smul_apply, smul_eq_mul]; ring⟩
    refine (polynomial_rings_prop_of_diff_lem hP (polynomial_rings_mem_lem_270 h (g2 _ w.2))).symm.trans (Eq.congr_left ((OptimalSubvarieties.matrix_linear_eq_lem_13820 _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, submoduleDef_184, mul_assoc]
    exact congrArg _ ((witt_subspace_eq_lem_2414 (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  have u' := OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l u
  exact ⟨fun p z h => ⟨h.1, h.2 ▸ core_arithmetic_mem_lem_602 a x u v h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, core_arithmetic_mem_lem_602 a x u' (inv_mem v) h, by
    simpa only [inv_inv] using (norm_exists_lem_180 a u' δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y => ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩,
    fun f h => (fwd u' (inv_mem v) f h).imp fun f' y => ⟨y.1, fun p z h => by rw [h.2, y.2 _ (core_arithmetic_mem_lem_602 a x u v h.1), norm_exists_lem_180 a u δ h.1]⟩⟩
theorem convex_measure_eq_lem_7216 {W : Set (B.P r)} (c : Closed2 (B.X r) (polynomial_rings_iff_lem_218 (CoreArithmeticNs3622.artin_galois_exists_lem_240 (co M) θ)) W) :
    {Y | ∃ γ, MatrixLinearNs1276 γ ∧ ∃ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 1, Y = matrix_linear_eq_lem_120 γ δ '' W}.Finite := by
  obtain ⟨G, hG⟩ := coreArithmeticDef_2492.fin
  have := ((x.idx B.D).1 M m0).2
  have s := (linear_recurrence_iff_lem_94.1 c).1
  have k : ∀ {γ γ' δ δ'}, MatrixLinearNs1276 γ' → γ'⁻¹ * γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M → δ'⁻¹ * δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M → matrix_linear_eq_lem_120 γ δ '' W ⊆ matrix_linear_eq_lem_120 γ' δ' '' W := by
    rintro γ γ' δ δ' u v w _ ⟨p, m, rfl⟩
    have o := core_arithmetic_mem_lem_602 a x (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l v) w (s m)
    exact ⟨_, polynomial_rings_mem_lem_384 c m o ((MixedShimura.MatrixLinearNs1010.sum_exists_lem_6 coreArithmeticDef_2492 b (s m) o).2 ⟨_, v, _, w, p, rfl, rfl⟩), by
      rw [← submodule_eq_lem_418 a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l v) u _ _ (s m), mul_inv_cancel_left, mul_inv_cancel_left]⟩
  refine ((G.finite_toSet.prod (finite_univ (α := B.D.core_arithmetic_eq_of_matrix_lem_476 1 ⧸ (B.D.core_arithmetic_eq_of_matrix_lem_476 M).subgroupOf (B.D.core_arithmetic_eq_of_matrix_lem_476 1)))).image
    fun t => matrix_linear_eq_lem_120 t.1 t.2.out.1 '' W).subset ?_
  rintro _ ⟨γ, u, δ, v, rfl⟩
  obtain ⟨γ', m, u', w⟩ := (hG γ u).2
  have w' := QuotientGroup.out_eq' (s := (B.D.core_arithmetic_eq_of_matrix_lem_476 M).subgroupOf (B.D.core_arithmetic_eq_of_matrix_lem_476 1)) (QuotientGroup.mk ⟨δ, v⟩)
  have abelianHeightsDef_260 := QuotientGroup.eq.1 w'
  have complexAnalyticDef_38 := QuotientGroup.eq.1 w'.symm
  exact ⟨(γ', QuotientGroup.mk ⟨δ, v⟩), ⟨m, trivial⟩, (k u (by simpa using inv_mem w) complexAnalyticDef_38).antisymm (k u' w abelianHeightsDef_260)⟩

omit m0 coreArithmeticDef_2492 b
omit a x in
theorem prod_eq_lem_164 {A ι : Type} {φ : A → ι → ℂ} {p : Fin j → A} {c : Fin j → ι} (h : ∏ i, φ (p i) (c i) ≠ 0) (i t) :
    linear_recurrence_le_lem (fun (p : Fin j → A) (c : Fin j → ι) => ∏ i, φ (p i) (c i)) c p (update c i t) = linear_recurrence_le_lem φ (c i) (p i) t := by
  have := PolynomialRingsNs1360.matrix_eq_lem_724 (fun i => φ (p i)) c i (c i)
  rw [update_eq_self] at this
  rw [linear_recurrence_le_lem, PolynomialRingsNs1360.matrix_eq_lem_724 fun i => φ (p i), this]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul (this ▸ h))

end MixedShimuraBounds.T
