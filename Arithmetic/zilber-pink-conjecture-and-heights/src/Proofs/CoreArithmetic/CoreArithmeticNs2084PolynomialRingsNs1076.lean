import Proofs.CoreArithmetic.MatrixLinearNs44CoreArithmeticLe
import Proofs.MatrixLinear.MatrixLinearNs44SubmoduleAbsExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44.CoreArithmeticNs2084
open Set PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610
open PureShimura.CombinatoricsGraphNs1064 (AbelianHeightsNs314)

variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {k l : ℕ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
variable (Γ k f) in
def PolynomialRingsNs1076 : Prop := f ∈ finrankDef_12 D ∧ CoreArithmeticNs1810 D Γ k f ∧ AbelianHeightsNs314 D k f
theorem PolynomialRingsNs1076.mul (a : PolynomialRingsNs1076 Γ k f) (b : PolynomialRingsNs1076 Γ l g) : PolynomialRingsNs1076 Γ (k + l) (f * g) := by
  obtain ⟨C, c⟩ := val_abs_le_lem_4.1 a.2.2
  obtain ⟨C', c'⟩ := val_abs_le_lem_4.1 b.2.2
  refine ⟨mul_mem a.1 b.1, fun γ u y v => ?_, val_abs_le_lem_4.2 ⟨C * C', fun y v => ?_⟩⟩
  · rw [Pi.mul_apply, a.2.1 γ u y v, b.2.1 γ u y v, Pi.mul_apply, pow_add, mul_mul_mul_comm]
  rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (c y v) (c' y v) (by positivity) (le_trans (by positivity) (c y v))
theorem PolynomialRingsNs1076.pow (a : PolynomialRingsNs1076 Γ k f) (n : ℕ) : PolynomialRingsNs1076 Γ (k * n) (f ^ n) := by
  induction n with
  | zero => exact ⟨pow_mem a.1 0, fun _ _ _ _ => by simp, 1, fun _ _ => by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul a
variable (Γ) in
structure ConvexMeasureNs1988 where
  k : ℕ
  ι : Type
  [fin : Finite ι]
  u : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ
  pos : 0 < k
  polynomial_rings_eq_lem_4466 : ∀ i, PolynomialRingsNs1076 Γ k (u i)
attribute [instance] ConvexMeasureNs1988.fin
def ConvexMeasureNs1988.IsCoreArithmeticExistsPred (F : ConvexMeasureNs1988 Γ) : Prop := ∀ y ∈ D.X, ∃ i, F.u i y ≠ 0
theorem ncard_supp_eq_zero_of_lin_indep_lem (v : ConvexMeasureNs1330) (s : IsMatrixLinearExistsPred626) (ar : SchemesCurvesGaloisNs D.L D.y₀ Γ) : ∃ F : ConvexMeasureNs1988 Γ, F.IsCoreArithmeticExistsPred := by
  have h := polynomial_rings_prop_lem_952 v ar
  obtain ⟨_, ⟨F, rfl⟩, m⟩ := h.n.wf (range fun F : ConvexMeasureNs1988 Γ => {x ∈ D.X | ∀ f ∈ range F.u, f x = 0})
    ⟨_, ⟨1, Empty, Empty.elim, one_pos, fun i => i.elim⟩, rfl⟩ (by
      rintro _ ⟨F, rfl⟩
      exact ⟨_, range_subset_iff.2 fun i => ⟨F.k, (F.polynomial_rings_eq_lem_4466 i).1.1, (F.polynomial_rings_eq_lem_4466 i).2⟩, rfl⟩)
  refine ⟨F, fun x u => by_contra fun n => ?_⟩
  obtain ⟨a, b⟩ := s D Γ h.g1
  obtain ⟨Q, -, e, e0, b⟩ := b x u
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := b _ (mvpoly_poly_mem_lem_186 1)
  obtain ⟨j, ideal_zmod_eventually_lem, c1, c2⟩ := ((Filter.eventually_gt_atTop 0).and ((polynomial_rings_eq_lem_4406 one_ne_zero).and
    ((Filter.tendsto_id.const_mul_atTop' e0).eventually (a _ mvpoly_poly_eq_lem_1986)))).exists
  have w := mul_pos e0 ideal_zmod_eventually_lem
  refine pow_ne_zero F.k c1 ((m ⟨⟨F.k * (e * j), Option F.ι, fun o => o.elim (_ ^ F.k) fun i => F.u i ^ (e * j), mul_pos F.pos w, fun o => ?_⟩, rfl⟩
    (fun y t => ⟨t.1, forall_mem_range.2 fun i => pow_eq_zero_iff w.ne' |>.1 (t.2 _ ⟨some i, rfl⟩)⟩)
    ⟨u, forall_mem_range.2 fun i => by_contra fun z => n ⟨i, z⟩⟩).2 _ ⟨none, rfl⟩)
  cases o
  exacts [mul_comm F.k _ ▸ PolynomialRingsNs1076.pow ⟨c2.1, c2.2.1, c2.2.2.1⟩ _, (F.polynomial_rings_eq_lem_4466 _).pow _]

theorem mvpolyPolySuppDef_10 : IsCoreArithmeticEqPred678 := fun v s D Γ ar => by
  obtain ⟨E, e, h⟩ := matrix_eq_lem_36 D D
  obtain ⟨Δ, g, h_eq_hyp_3750⟩ := matrix_linear_exists_lem_410 h v ar ar
  have b := polynomial_rings_prop_lem_952 v h_eq_hyp_3750
  have g1 := (polynomial_rings_prop_lem_952 v ar).g1
  let Z : ConvexMeasureNs1988 Γ → Set (IsPolynomialRingsEqPred490 E.n ℝ) := fun F => {z | ∃ x ∈ D.X, ∃ y ∈ D.X, z = tendstoDef_18 e x y ∧ ∀ i j, F.u i x * F.u j y = F.u j x * F.u i y}
  have mZ : ∀ F x y, tendstoDef_18 e x y ∈ Z F → ∀ i j, F.u i x * F.u j y = F.u j x * F.u i y := fun F x y ⟨x', _, y', _, q, r⟩ => by
    obtain ⟨rfl, rfl⟩ := (polynomial_rings_mem_lem_214 (Z := {x'}) (V := {y'})).1 ⟨x', rfl, y', rfl, q⟩
    exact r
  obtain ⟨_, ⟨F, ne, rfl⟩, m⟩ := b.n.wf (Z '' {F | F.IsCoreArithmeticExistsPred}) (Nonempty.image Z (ncard_supp_eq_zero_of_lin_indep_lem v s ar)) (by
    rintro _ ⟨F, -, rfl⟩
    refine (b.cl _).2 ⟨CoreArithmeticNs192.PolynomialRingsNs1144.linear_recurrence_iff_lem_94.2 ⟨fun _ ⟨x, s, y, t, k, _⟩ => k ▸ (core_arithmetic_iff_lem_788 h x y).2 ⟨s, t⟩, fun p t n => ?_⟩,
      artin_galois_eq_lem_3646.2 fun γ m _ ⟨x, s, y, t, k, r⟩ => ?_⟩
    · obtain ⟨x, y, rfl⟩ := core_arithmetic_iff_lem_196 e p
      obtain ⟨i, j, n⟩ : ∃ i j, F.u i x * F.u j y ≠ F.u j x * F.u i y := by
        by_contra! z
        exact n ⟨x, ((core_arithmetic_iff_lem_788 h x y).1 t).1, y, ((core_arithmetic_iff_lem_788 h x y).1 t).2, rfl, z⟩
      refine ⟨_, (finrankDef_12 E).sub_mem ((finrankDef_12 E).mul_mem (polynomial_rings_mem_lem_274 h v.ch (F.polynomial_rings_eq_lem_4466 i).1) (polynomial_rings_mem_lem_628 h v.ch (F.polynomial_rings_eq_lem_4466 j).1))
        ((finrankDef_12 E).mul_mem (polynomial_rings_mem_lem_274 h v.ch (F.polynomial_rings_eq_lem_4466 j).1) (polynomial_rings_mem_lem_628 h v.ch (F.polynomial_rings_eq_lem_4466 i).1)), ?_, fun _ ⟨x, _, y, _, k, r⟩ => ?_⟩
      · simpa only [Pi.sub_apply, Pi.mul_apply, core_arithmetic_eq_lem_6668, core_arithmetic_exists_lem_1236, sub_ne_zero] using n
      · simp only [k, Pi.sub_apply, Pi.mul_apply, core_arithmetic_eq_lem_6668, core_arithmetic_exists_lem_1236, r i j, sub_self]
    obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    refine ⟨_, polynomial_rings_mem_lem_578 v.lv (g1 i) s, _, polynomial_rings_mem_lem_578 v.lv (g1 j) t, k ▸ core_arithmetic_iff_lem_100 _ _ _ _, fun p q => ?_⟩
    rw [(F.polynomial_rings_eq_lem_4466 p).2.1 α i x s, (F.polynomial_rings_eq_lem_4466 q).2.1 α i x s, (F.polynomial_rings_eq_lem_4466 p).2.1 β j y t, (F.polynomial_rings_eq_lem_4466 q).2.1 β j y t, mul_mul_mul_comm, r, mul_mul_mul_comm])
  obtain ⟨r, ⟨q⟩⟩ := Finite.exists_equiv_fin F.ι
  refine ⟨r, F.k, fun y i => F.u (q.symm i) y, ⟨fun i => ⟨(F.polynomial_rings_eq_lem_4466 _).1, (F.polynomial_rings_eq_lem_4466 _).2.1⟩, fun y u z => (ne y u).elim fun i n => n (by
    simpa using congrFun z (q i)), fun x s y t ⟨c, _, p⟩ => by_contra fun n => ?_⟩, fun i => (F.polynomial_rings_eq_lem_4466 _).2.2⟩
  obtain ⟨f, linear_recurrence_eq_lem_96, f1, f2⟩ := (v.mvpolyPolyIdealDef_138 D Γ g1).2.2 y t {x} (singleton_subset_iff.2 s) (finite_singleton x) n
  obtain ⟨l, linear_recurrence_eq_lem_228⟩ := id linear_recurrence_eq_lem_96
  let G : ConvexMeasureNs1988 Γ := ⟨F.k * l + F.k, Option F.ι × F.ι, fun o => (o.1.elim (f ^ F.k) fun i => F.u i ^ l) * F.u o.2, Nat.add_pos_right _ F.pos,
    fun ⟨o, j⟩ => PolynomialRingsNs1076.mul (by
      cases o
      exacts [mul_comm F.k l ▸ PolynomialRingsNs1076.pow ⟨(v.mvpolyPolyIdealDef_138 D Γ g1).1 linear_recurrence_eq_lem_96, linear_recurrence_eq_lem_228.2⟩ _, (F.polynomial_rings_eq_lem_4466 _).pow _]) (F.polynomial_rings_eq_lem_4466 j)⟩
  have nz : ∀ {i y}, F.u i y ≠ 0 → F.u i y ^ l * F.u i y ≠ 0 := fun z => mul_ne_zero (pow_ne_zero _ z) z
  have key := mZ G x y (m ⟨G, fun y u => (ne y u).elim fun i z => ⟨(some i, i), nz z⟩, rfl⟩ (fun _ ⟨x, s, y, t, k, w⟩ => ⟨x, s, y, t, k, fun i j => by
    obtain ⟨a, a0⟩ := ne x s
    obtain ⟨b, matrix_linear_eq_lem_4104⟩ := ne y t
    have abelianHeightsDef_260 : F.u a x ^ l * F.u a x * (F.u b y ^ l * F.u b y) = _ * (F.u a y ^ l * F.u a y) := w (some a, a) (some b, b)
    have complexAnalyticDef_38 : F.u a x ^ l * F.u i x * (F.u a y ^ l * F.u j y) = F.u a x ^ l * F.u j x * (F.u a y ^ l * F.u i y) := w (some a, i) (some a, j)
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero l a0) (left_ne_zero_of_mul (right_ne_zero_of_mul (abelianHeightsDef_260 ▸ mul_ne_zero (nz a0) (nz matrix_linear_eq_lem_4104))))) ?_
    rw [mul_mul_mul_comm, complexAnalyticDef_38, mul_mul_mul_comm]⟩) ⟨x, s, y, t, rfl, fun i j => by
    have p : ∀ i, F.u i y = c * F.u i x := fun i => by simpa using congrFun p (q i)
    rw [p i, p j]; ring⟩)
  obtain ⟨a, a0⟩ := ne x s
  obtain ⟨j, ideal_zmod_eventually_lem⟩ := ne y t
  have w : F.u a x ^ l * F.u a x * (f y ^ F.k * F.u j y) = f x ^ F.k * F.u j x * _ := key (some a, a) (none, j)
  rw [f2 x rfl, zero_pow F.pos.ne', zero_mul, zero_mul] at w
  exact mul_ne_zero (nz a0) (mul_ne_zero (pow_ne_zero _ f1) ideal_zmod_eventually_lem) w

end PureShimura.MatrixLinearNs44.CoreArithmeticNs2084
