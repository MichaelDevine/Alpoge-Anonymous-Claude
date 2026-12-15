import Proofs.MatrixLinear.BMatrixLinearExpansion
import Proofs.MatrixLinear.AbelianHeightsNs16LogSuppCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.ArtinGaloisNs2082
open Matrix PureShimura MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs1136
open PureShimura.AbelianHeightsNs16 (polynomial_rings_eq_lem_90 polynomial_rings_mem_lem_578 core_arithmetic_eq_lem_24950 matrix_linear_eq_lem_4446)
open MatrixLinearNs642.MatrixLinearNs1470 (CombinatoricsGraphNs1064)
variable {D : PolynomialRingsNs280} {Γ Γ' : Subgroup (matrixLinearDef_768 D.n)} {k k' : ℕ} {f f' : MatrixLinearNs718 D.L D.y₀ → ℂ} {γ : matrixLinearDef_768 D.n}

def matrix_linear_eq_lem_120 (γ : matrixLinearDef_768 D.n) (F : MatrixLinearNs718 D.L D.y₀) : MatrixLinearNs718 D.L D.y₀ := (artinGaloisDef_1108 ℂ γ * of F :)
theorem submodule_eq_lem_418 (γ δ : matrixLinearDef_768 D.n) (F : MatrixLinearNs718 D.L D.y₀) : matrix_linear_eq_lem_120 (γ * δ) F = matrix_linear_eq_lem_120 γ (matrix_linear_eq_lem_120 δ F) := by
  rw [matrix_linear_eq_lem_120, matrix_eq_lem_940, Matrix.mul_assoc]; rfl
theorem submodule_eq_lem_66 (F : MatrixLinearNs718 D.L D.y₀) : matrix_linear_eq_lem_120 1 F = F := by rw [matrix_linear_eq_lem_120, matrix_eq_lem_1670, Matrix.one_mul]; rfl
theorem combinatorics_graph_eq_lem_3320 : IsForm D.L D.y₀ Γ 0 1 := ⟨analyticOn_const, fun _ _ _ _ _ => (one_mul _).trans (pow_zero _), fun _ _ _ _ _ => rfl, 1, fun _ _ _ => by simp⟩
theorem core_arithmetic_eq_zero_lem_604 : IsForm D.L D.y₀ Γ k 0 := ⟨analyticOn_const, fun _ _ _ _ _ => zero_mul _, fun _ _ _ _ _ => rfl, 0, fun _ _ _ => by simp⟩
theorem combinatorics_graph_eq_lem_1122 (a : IsForm D.L D.y₀ Γ k f) (b : IsForm D.L D.y₀ Γ k' f') : IsForm D.L D.y₀ Γ (k + k') (f * f') := by
  obtain ⟨C, c⟩ := a.bdd
  obtain ⟨C', c'⟩ := b.bdd
  refine ⟨a.holo.mul b.holo, fun J B u g d => ?_, fun γ v J B u => congrArg₂ (· * ·) (a.inv γ v J B u) (b.inv γ v J B u),
    |C| * C', fun J B u => ?_⟩
  · rw [pow_add]
    exact (mul_mul_mul_comm _ _ _ _).trans (congrArg₂ (· * ·) (a.wt J B u g d) (b.wt J B u g d))
  · rw [Pi.mul_apply, norm_mul, mul_pow, pow_add, mul_mul_mul_comm]
    exact mul_le_mul ((c J B u).trans (le_abs_self C)) (c' J B u) (by positivity) (abs_nonneg C)
theorem combinatorics_graph_eq_lem_4378 (a : IsForm D.L D.y₀ Γ k f) (b : IsForm D.L D.y₀ Γ k f') : IsForm D.L D.y₀ Γ k (f + f') := by
  obtain ⟨C, c⟩ := a.bdd
  obtain ⟨C', c'⟩ := b.bdd
  refine ⟨a.holo.add b.holo, fun J B u g d => ?_, fun γ v J B u => congrArg₂ (· + ·) (a.inv γ v J B u) (b.inv γ v J B u),
    2 * C + 2 * C', fun J B u => ?_⟩
  · exact (add_mul _ _ _).trans (congrArg₂ (· + ·) (a.wt J B u g d) (b.wt J B u g d))
  · refine (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f B) (f' B)) 2).trans add_sq_le)
      (by positivity)).trans ?_
    linarith [c J B u, c' J B u]
theorem abs_sum_prod_mem_lem_16 (a : IsForm D.L D.y₀ Γ k f) (j : ℕ) : IsForm D.L D.y₀ Γ (k * j) (f ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact combinatorics_graph_eq_lem_3320
  | succ j h => rw [pow_succ]; exact combinatorics_graph_eq_lem_1122 h a
theorem sum_prod_mem_lem_116 {ι : Type} (s : Finset ι) {k : ι → ℕ} {f : ι → MatrixLinearNs718 D.L D.y₀ → ℂ} (a : ∀ i, IsForm D.L D.y₀ Γ (k i) (f i)) :
    IsForm D.L D.y₀ Γ (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact combinatorics_graph_eq_lem_3320
  | cons i s n h => rw [Finset.sum_cons, Finset.prod_cons]; exact combinatorics_graph_eq_lem_1122 (a i) h
theorem matrix_det_eq_lem_308 (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (a : IsForm D.L D.y₀ Γ k f) (n : ∀ β ∈ Γ', γ * β * γ⁻¹ ∈ Γ) : IsForm D.L D.y₀ Γ' k (f ∘ matrix_linear_eq_lem_120 γ) :=
  ⟨a.holo.comp (fun F _ => ((CombinatoricsGraphNs1064.const (artinGaloisDef_1108 ℂ γ)).mul (CombinatoricsGraphNs1064.polynomial_rings_eq_lem_6 F)).coreArithmeticDef_34.analyticWithinAt) fun _ ⟨_, u⟩ => ⟨_, matrix_linear_prop_lem_1724 h u⟩,
    fun _ B u g d => (congrArg (fun F => f F * g.det ^ k) (Matrix.mul_assoc (artinGaloisDef_1108 ℂ γ) (of B) g).symm).trans (a.wt _ _ (matrix_linear_prop_lem_1724 h u) g d),
    fun β v _ B u => (congrArg f (show matrix_linear_eq_lem_120 γ (matrix_linear_eq_lem_120 β B) = matrix_linear_eq_lem_120 (γ * β * γ⁻¹) (matrix_linear_eq_lem_120 γ B) by
      rw [← submodule_eq_lem_418, ← submodule_eq_lem_418, inv_mul_cancel_right])).trans (a.inv _ (n β v) _ _ (matrix_linear_prop_lem_1724 h u)),
    a.bdd.imp fun _ c _ B u => (congrArg (fun A => ‖f (matrix_linear_eq_lem_120 γ B)‖ ^ 2 * ‖det A‖ ^ k) (matrix_linear_eq_of_matrix_lem_1312 h (of B)).symm).trans_le
      (c _ _ (matrix_linear_prop_lem_1724 h u))⟩
theorem combinatorics_graph_iff_lem_232 (lv : F.CanonicalHeights) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1) {x} : (∀ B, IsFrame D.L D.y₀ x B → f (matrix_linear_eq_lem_120 γ B) = 0) ↔
    ∀ B, IsFrame D.L D.y₀ (arithmeticAction γ x) B → f B = 0 :=
  ⟨fun z B u => by
    have := z (matrix_linear_eq_lem_120 γ⁻¹ B) ((congrArg (IsFrame D.L D.y₀ · _) (matrix_linear_eq_lem_4446 γ x)).mp (matrix_linear_prop_lem_1724 (polynomial_rings_eq_lem_90 lv (inv_mem h)) u))
    rwa [← submodule_eq_lem_418, mul_inv_cancel, submodule_eq_lem_66] at this, fun z _ u => z _ (matrix_linear_prop_lem_1724 (polynomial_rings_eq_lem_90 lv h) u)⟩
theorem tor (fr : AbelianHeightsNs16.IsMatrixLinearExistsPred404) {x} (u : x ∈ D.X) : ∃ B₀, IsFrame D.L D.y₀ x B₀ ∧ ∀ Γ k f, IsForm D.L D.y₀ Γ k f → f B₀ = 0 →
    ∀ B, IsFrame D.L D.y₀ x B → f B = 0 := by
  obtain ⟨B, T, d, _, -, -, -, h⟩ := fr D
  refine ⟨_, (h x u).1, fun Γ k f a z F b => ?_⟩
  obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, -⟩ := ((h x u).2.2.2.2.2 F b).2
  exact (congrArg f abelianHeightsDef_260).trans ((mul_eq_zero_iff_right (pow_ne_zero k polynomial_rings_lt_lem_158)).1 ((a.wt _ _ (h x u).1 w polynomial_rings_lt_lem_158).trans z))

open Polynomial in
theorem IsSumLePred {Q : Type} [Fintype Q] (x : Q → ℂ) (h : ∀ j < Fintype.card Q, ∑ q, x q ^ (j + 1) = 0) (q₀ : Q) : x q₀ = 0 := by
  classical
  obtain ⟨P, d, p⟩ : ∃ P : Polynomial ℂ, P.natDegree < Fintype.card Q ∧ ∀ q, P.eval (x q) = 0 ↔ x q ≠ x q₀ :=
    ⟨∏ q ∈ Finset.univ.filter fun q => x q ≠ x q₀, (X - C (x q)), (natDegree_prod_le _ _).trans_lt (by
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      exact Finset.card_lt_card ⟨Finset.subset_univ _, fun s => by simpa using s (Finset.mem_univ q₀)⟩), fun q => by
      simp only [eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero]
      exact ⟨fun ⟨_, a, b⟩ => b.trans_ne a, fun a => ⟨q, a, rfl⟩⟩⟩
  have e : ∑ q, P.eval (x q) * x q = 0 := by
    simp only [eval_eq_sum_range' d, Finset.sum_mul, mul_assoc, ← pow_succ]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j u => by rw [← Finset.mul_sum, h j (Finset.mem_range.1 u), mul_zero]
  rw [Finset.sum_congr rfl (g := fun q => if x q = x q₀ then P.eval (x q₀) * x q₀ else 0) fun q _ => by
    split_ifs with c
    exacts [by rw [c], by rw [(p q).2 c, zero_mul]], ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_eq_zero, mul_eq_zero] at e
  exact (e.resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨q₀, by simp⟩))).resolve_left fun z => (p q₀).1 z rfl
theorem abelian_heights_eq_lem_8 {G : Type} [Group G] {Γ₀ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ₀) :
    ∃ (Q : Type) (_ : Fintype Q) (o : Q → G), Fintype.card Q ≤ T.card ∧ (∀ q, o q ∈ Λ) ∧ ∀ μ ∈ Λ, (∃ q, o q * μ ∈ Γ₀) ∧
      ∃ π : Q ≃ Q, ∀ q, o (π q) * μ * (o q)⁻¹ ∈ Γ₀ := by
  choose t t1 t2 using fun q : Λ ⧸ Γ₀.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rwa [← show t q = t q' from congrArg Subtype.val e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this)).trans
      (QuotientGroup.out_eq' q'))
  let _ := Fintype.ofInjective _ i
  exact ⟨_, inferInstance, fun q : Λ ⧸ Γ₀.subgroupOf Λ => (q.out.1)⁻¹, (Fintype.card_le_of_injective _ i).trans_eq (Fintype.card_coe T),
    fun q => inv_mem q.out.2, fun μ u => ⟨⟨QuotientGroup.mk ⟨μ, u⟩, (QuotientGroup.eq.1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨μ, u⟩ : Λ ⧸ Γ₀.subgroupOf Λ)) :)⟩, MulAction.toPerm (⟨μ, u⟩ : Λ), fun q => by
        rw [inv_inv, mul_assoc]
        exact (QuotientGroup.eq.1 ((QuotientGroup.out_eq' _).trans (MulAction.Quotient.mk_smul_out _ (⟨μ, u⟩ : Λ) q).symm) :)⟩⟩

theorem combinatorics_graph_eq_lem_5646 (lv : F.CanonicalHeights) (fr : AbelianHeightsNs16.IsMatrixLinearExistsPred404) : IsMatrixLinearLePred98 := by
  rintro D Γ₀ Λ i δ V ⟨-, S, s1, s2⟩ - l1 n ⟨T, hT, hV⟩
  have artinGaloisDef_260 := fun γ (u : γ ∈ Λ) => polynomial_rings_eq_lem_90 lv (l1 u)
  refine ⟨fun γ u => ⟨(· ∘ matrix_linear_eq_lem_120 γ⁻¹) '' T, Set.forall_mem_image.2 fun f v => (hT f v).imp fun k a =>
    ⟨a.1, matrix_det_eq_lem_308 (artinGaloisDef_260 _ (inv_mem u)) a.2 (n _ (inv_mem u))⟩, Set.ext fun x => ⟨?_, fun v => ⟨arithmeticAction γ⁻¹ x, hV.ge ⟨polynomial_rings_mem_lem_578 lv (l1 (inv_mem u)) v.1,
      fun f w => (combinatorics_graph_iff_lem_232 lv (l1 (inv_mem u))).1 (v.2 _ ⟨f, w, rfl⟩)⟩, by simpa only [inv_inv] using matrix_linear_eq_lem_4446 γ⁻¹ x⟩⟩⟩,
    {p | (∃ k ≤ i ^ 2 * δ, IsForm D.L D.y₀ Λ k p) ∧ ∀ x ∈ abelian_heights_le_lem_94 Λ V, ∀ B, IsFrame D.L D.y₀ x B → p B = 0}, fun _ => And.left,
    Set.ext fun y => ⟨fun u => ⟨u.elim fun γ ⟨a, x, b, e⟩ => e.symm ▸ polynomial_rings_mem_lem_578 lv (l1 a) (hV.le b).1, fun p v => v.2 y u⟩,
      fun u => by_contra fun ny => ?_⟩⟩
  · rintro ⟨x, v, rfl⟩
    exact ⟨polynomial_rings_mem_lem_578 lv (l1 u) (hV.le v).1, Set.forall_mem_image.2 fun f w => (combinatorics_graph_iff_lem_232 lv (l1 (inv_mem u))).2
      (by rw [matrix_linear_eq_lem_4446]; exact (hV.le v).2 f w)⟩
  obtain ⟨Q, _, o, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := abelian_heights_eq_lem_8 fun γ u => s2 γ (artinGaloisDef_260 γ u)
  replace matrix_linear_le_lem_2040 := matrix_linear_le_lem_2040.trans s1
  obtain ⟨B₀, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := tor fr u.1
  have : ∀ q, ∃ f ∈ T, f (matrix_linear_eq_lem_120 (o q) B₀) ≠ 0 := fun q => by_contra fun z => ny ⟨_, inv_mem (polynomial_rings_le_lem_1078 q), _, hV.ge
    ⟨polynomial_rings_mem_lem_578 lv (l1 (polynomial_rings_le_lem_1078 q)) u.1, fun f w => (hT f w).elim fun k a => (combinatorics_graph_iff_lem_232 lv (l1 (polynomial_rings_le_lem_1078 q))).1 (polynomial_rings_eq_lem_4406 _ _ _ (matrix_det_eq_lem_308 (artinGaloisDef_260 _ (polynomial_rings_le_lem_1078 q)) a.2 (n _ (polynomial_rings_le_lem_1078 q)))
      (by_contra fun e => z ⟨f, w, e⟩))⟩, (matrix_linear_eq_lem_4446 _ y).symm⟩
  choose f f1 f2 using this
  choose k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun q => hT _ (f1 q)
  obtain ⟨K, h, K1, h1, h2, h3⟩ : ∃ K h, K ≤ i * δ ∧ IsForm D.L D.y₀ Γ₀ K h ∧ h B₀ ≠ 0 ∧
      ∀ x ∈ abelian_heights_le_lem_94 Λ V, ∀ B, IsFrame D.L D.y₀ x B → h B = 0 := by
    refine ⟨_, _, (Finset.sum_le_card_nsmul _ _ δ fun q _ => linear_recurrence_eq_lem_486 q).trans (Nat.mul_le_mul_right δ matrix_linear_le_lem_2040),
      sum_prod_mem_lem_116 Finset.univ fun q => matrix_det_eq_lem_308 (artinGaloisDef_260 _ (polynomial_rings_le_lem_1078 q)) (linear_recurrence_eq_lem_500 q) (n _ (polynomial_rings_le_lem_1078 q)), (Finset.prod_apply _ _ _).trans_ne
        (Finset.prod_ne_zero_iff.2 fun q _ => f2 q), ?_⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    obtain ⟨q, c⟩ := (core_arithmetic_le_lem_1400 γ a).1
    exact (combinatorics_graph_iff_lem_232 lv (l1 a)).1 fun B v => (Finset.prod_apply _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ q)
      ((congrArg (f q) (submodule_eq_lem_418 _ _ B).symm).trans (((linear_recurrence_eq_lem_500 q).inv _ c x B v).trans ((hV.le b).2 _ (f1 q) B v))))
  obtain ⟨q₀, c⟩ := (core_arithmetic_le_lem_1400 1 (one_mem _)).1
  rw [mul_one] at c
  refine h2 ((h1.inv _ c y B₀ mvpoly_poly_eq_lem_1986).symm.trans (IsSumLePred (fun q => h (matrix_linear_eq_lem_120 (o q) B₀)) (fun j hj => ?_) q₀))
  have a := Finset.sum_induction (s := Finset.univ) (fun q => (h ∘ matrix_linear_eq_lem_120 (o q)) ^ (j + 1)) (IsForm D.L D.y₀ Γ₀ (K * (j + 1)))
    (fun _ _ => combinatorics_graph_eq_lem_4378) core_arithmetic_eq_zero_lem_604 fun q _ => abs_sum_prod_mem_lem_16 (matrix_det_eq_lem_308 (artinGaloisDef_260 _ (polynomial_rings_le_lem_1078 q)) h1 (n _ (polynomial_rings_le_lem_1078 q))) _
  refine (Finset.sum_apply B₀ _ fun q => (h ∘ matrix_linear_eq_lem_120 (o q)) ^ (j + 1)).symm.trans (u.2 _ ⟨⟨_, (Nat.mul_le_mul K1 (hj.trans_le matrix_linear_le_lem_2040)).trans_eq
    (by ring), a.holo, a.wt, fun μ v x B w => ?_, a.bdd⟩, fun x ⟨γ, v, z, b, e⟩ B w => ?_⟩ B₀ mvpoly_poly_eq_lem_1986)
  · obtain ⟨π, p⟩ := (core_arithmetic_le_lem_1400 μ v).2
    have e : ∀ q, h (matrix_linear_eq_lem_120 (o (π q)) (matrix_linear_eq_lem_120 μ B)) = h (matrix_linear_eq_lem_120 (o q) B) := fun q => (congrArg h (show _ = matrix_linear_eq_lem_120 (o (π q) * μ * (o q)⁻¹) (matrix_linear_eq_lem_120 (o q) B) by
      rw [← submodule_eq_lem_418, ← submodule_eq_lem_418, inv_mul_cancel_right])).trans (h1.inv _ (p q) _ _ (matrix_linear_prop_lem_1724 (artinGaloisDef_260 _ (polynomial_rings_le_lem_1078 q)) w))
    exact (Finset.sum_apply (matrix_linear_eq_lem_120 μ B) _ _).trans (((π.sum_comp fun q => h (matrix_linear_eq_lem_120 (o q) (matrix_linear_eq_lem_120 μ B)) ^ (j + 1)).symm.trans
      (Finset.sum_congr rfl fun q _ => congrArg (· ^ (j + 1)) (e q))).trans (Finset.sum_apply B _ fun q => (h ∘ matrix_linear_eq_lem_120 (o q)) ^ (j + 1)).symm)
  · rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun q _ => (congrArg (· ^ (j + 1)) (h3 _ ⟨_, mul_mem (polynomial_rings_le_lem_1078 q) v, z, b, (congrArg (arithmeticAction (o q)) e).trans
      (core_arithmetic_eq_lem_24950 _ _ z).symm⟩ _ (matrix_linear_prop_lem_1724 (artinGaloisDef_260 _ (polynomial_rings_le_lem_1078 q)) w))).trans (zero_pow j.succ_ne_zero)
end PureShimuraBounds.B.ArtinGaloisNs2082
