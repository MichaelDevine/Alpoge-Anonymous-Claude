import Proofs.ArtinGalois.AbelianHeightsNs516MatrixLinearNs1204
import Proofs.ArtinGalois.ArtinGaloisNs1664ArtinGaloisExists
import Proofs.PolynomialRings.MatrixLinearNs972ConvexMeasureExists
import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsStruct336

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AbelianHeightsNs516.ArtinGaloisNs188
open PureShimura PureShimura.PolynomialRingsNs280 MvPolynomial PureShimuraBounds.MatrixLinearNs1644 TensorLiouvilleNs194 TensorLiouvilleNs194.ArtinGaloisNs1664
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open CoreArithmeticNs1418 (PolynomialRingsNs2300 PolynomialRingsNs232)
section
variable {B κ μ : Type} {X V : Set B} {θ : B → κ → ℂ}
theorem artin_galois_exists_lem_598 [Fintype κ] (dq : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct336) {K : Subfield ℂ} {δ : ℕ} (n : Countable K) (c : PolynomialRingsNs2300 X θ Set.univ δ V)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ V, ∃ y' ∈ V, ConvexMeasureNs1122 (σ ∘ θ y) (θ y')) : PolynomialRingsNs2300 X θ K δ V := by
  have d := dq B κ V θ K n fun σ s y m => (h σ s y m).imp fun _ u => ⟨m, u.1, u.2⟩
  obtain ⟨𝒢, g, e⟩ := c
  refine ⟨{Q | PolynomialRingsNs232 K δ Q ∧ ∀ y ∈ V, eval (θ y) Q = 0}, fun _ q => q.1, Set.ext fun y =>
    ⟨fun m => ⟨(e.le m).1, fun Q q => q.2 y m⟩, fun m => e.ge ⟨m.1, fun P p => ?_⟩⟩⟩
  obtain ⟨⟨k, l, v⟩, -⟩ := g P p
  refine Submodule.span_induction (p := fun Q _ => eval (θ y) Q = 0) (fun Q q => m.2 Q ⟨⟨⟨k, l, q.1⟩, q.2.1⟩, q.2.2⟩) (map_zero _)
    (fun _ _ _ _ a b => ?_) (fun _ _ _ a => ?_) (d k P v fun x u => (e.le u).2 P p)
  · rw [map_add, a, b, add_zero]
  · rw [smul_eval, a, mul_zero]
theorem artin_galois_eq_lem_532 {p : B → μ → ℂ} (h : MatrixLinearNs92 X θ p) {x y : B} (u : x ∈ X) (v : y ∈ X) {τ : ℂ} (e : p x = τ • p y) : ConvexMeasureNs1122 (θ x) (θ y) := by
  obtain ⟨-, t, n, P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h x u
  have a := (core_arithmetic_ne_zero_lem_70 x u).2 p2
  have b := (core_arithmetic_ne_zero_lem_70 x u).1
  simp only [e, fun i => OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (p1 i) τ (p y)] at p2 b
  refine ⟨θ y t / θ x t, div_ne_zero ((core_arithmetic_ne_zero_lem_70 y v).2 (right_ne_zero_of_mul p2)) a, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a]
  exact mul_right_cancel₀ p2 (by linear_combination τ ^ n * θ x t * (core_arithmetic_ne_zero_lem_70 y v).1 i - θ y t * b i)
theorem artin_galois_eventually_lem_22 (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : ∀ m, σ (P.coeff m) = P.coeff m) (x : κ → ℂ) : eval (σ ∘ x) P = σ (eval x P) := by
  have := map_eval σ.toRingHom x P
  rw [show map σ.toRingHom P = P from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans (h n)] at this
  exact this.symm
end
theorem artin_galois_eq_lem_1504 {d : ℕ} {K : IntermediateField ℚ ℂ} (h : FinitelyGeneratedOfDegree d K) : Countable K.toSubfield := by
  obtain ⟨m, t, L, -, h1, -, rfl⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max
    (IntermediateField.adjoin ℚ (Set.range t)) L).trans (max_le ((IntermediateField.cardinalMk_adjoin_le _ _).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact this
theorem val_exists_lem_92 {D : PolynomialRingsNs280} {κ : Type} {r k l : ℕ} {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {θ' : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ} {Θ a} (ch : ComplexAnalyticNs30 D θ θ' Θ k l a)
    {σ : ℂ ≃+* ℂ} (s : ∀ m i, σ ((a m).coeff i) = (a m).coeff i) {x y y'} (u : x ∈ D.X) (v : y ∈ D.X) (v' : y' ∈ D.X)
    (p : ConvexMeasureNs1122 (σ ∘ θ y) (θ x)) (e : (σ ∘ ·) '' cone_2 D.L D.y₀ θ' {y} = cone_2 D.L D.y₀ θ' {y'}) : ConvexMeasureNs1122 (σ ∘ θ y) (θ y') := by
  rw [ch.cone y v, ch.cone y' v'] at e
  obtain ⟨_, rfl, t, -, e : σ ∘ Θ y = _⟩ := e.le ⟨Θ y, ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩, rfl⟩
  obtain ⟨⟨c, c0, p⟩, ⟨s₁, -, e₁⟩, s₂, s0, e₂⟩ := And.intro p (And.intro (ch.par y v) (ch.par x u))
  obtain ⟨j, z : Θ x j ≠ 0⟩ := Function.ne_iff.1 (ch.inv x u).1
  obtain ⟨c', c1, p'⟩ := artin_galois_eq_lem_532 ch.inv u v' (τ := c ^ k * (σ s₁ * σ (Θ y j) ^ l) / (s₂ * Θ x j ^ l) * t) (by
    rw [mul_smul, ← e]
    refine funext fun i => ?_
    have a1 : eval (θ y) (a (i, j)) = s₁ * (Θ y i * Θ y j ^ l) := congrFun e₁ (i, j)
    have a2 : eval (θ x) (a (i, j)) = s₂ * (Θ x i * Θ x j ^ l) := congrFun e₂ (i, j)
    rw [p, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (ch.hom.2 _), artin_galois_eventually_lem_22 σ (s _), a1, map_mul, map_mul, map_pow] at a2
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero s0 (pow_ne_zero l z)), Function.comp_apply]
    linear_combination -a2)
  exact ⟨c' * c, mul_ne_zero c1 c0, by rw [p', p, smul_smul]⟩

theorem polynomial_rings_le_lem_176 (dq : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct336) (lv : PureShimura.F.CanonicalHeights) (fr : AbelianHeightsNs16.IsMatrixLinearExistsPred404) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (mvpolyPolyIdealDef_138 : AbelianHeightsNs16.IsComplexAnalyticIffPred14) (artin_galois_eq_lem_4524 : IsMvpolyPolyLinIndepExistsPred) (dim : IsCardExistsPred108) : IsSumLtPred2 :=
    fun D M κ _ θ 𝒯 _ _ B r θ' Θ k l a ζ b C inf_place_fld_8 ch mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 al co val_lt_lem_128 h Λ u g V δ d e K e0 f ⟨T, t1, t2⟩ st => by
  obtain ⟨-, h⟩ := h Λ u g V ⟨T, fun f m => (t1 f m).imp fun _ => And.right, t2⟩
  have valDef_38 : V ⊆ D.X := fun y m => (t2.le m).1
  obtain ⟨d0, K', f', z', IsCoreArithmeticLePred110, rk⟩ := artin_galois_exists_lem_980 f al
  have matrix_linear_eventually_lem_124 : ∀ m i, (a m).coeff i ∈ K' := fun m i => IntermediateField.adjoin_simple_le_iff.2 z' (co m i)
  have matrix_linear_eq_lem_4104 : 0 < b := by omega
  obtain ⟨artin_galois_mem_lem_526, ω, o, n, h⟩ := h δ _ (b * e) K' (Nat.mul_pos matrix_linear_eq_lem_4104 e0) f' z' (artin_galois_exists_lem_598 dq (K := K'.toSubfield) (artin_galois_eq_lem_1504 f') (F.polynomial_rings_le_lem_1864 lv fr ho mvpolyPolyIdealDef_138 B
    ⟨T, fun f m => (t1 f m).imp fun _ z => ⟨z.1, z.2.1, z.2.2, fun γ i => z.2.3 γ (u i), z.2.4⟩, t2⟩) fun σ s y m =>
      let ⟨y', m', q⟩ := st σ (fun z i => s z (IsCoreArithmeticLePred110 i)) y m
      let ⟨_, IsMatrixLinearLePred76, p⟩ := val_lt_lem_128 σ (s ζ z') y (valDef_38 m)
      ⟨y', m', val_exists_lem_92 ch (fun j i => s _ (matrix_linear_eventually_lem_124 j i)) IsMatrixLinearLePred76 (valDef_38 m) (valDef_38 m') p q⟩)
  have o' := abelian_heights_le_lem_14 (c' := absDef_436 3 b * (C δ (b * e) + C δ 1 + 1) ^ b) d0 matrix_linear_eq_lem_4104 e0 o (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) b))
  refine ⟨artin_galois_mem_lem_526, (Nat.cast_le.2 (n.trans ((ω.le_succ.trans (Nat.le_self_pow matrix_linear_eq_lem_4104.ne' _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))).trans o', fun W m => ?_⟩
  obtain ⟨⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩, S, s, A, s1, s2⟩ := h W m
  choose P p0 p1 p2 using fun c : Fin (w + 2) → Fin r => artin_galois_eq_lem_4524 _ κ (Fin r) θ K K' w ω k b W (fun j i => a (c i, j)) IsCoreArithmeticLePred110 rk polynomial_rings_eq_lem_4406
    ((Fintype.card_fin r).trans_le polynomial_rings_eq_lem_3516) (abelianHeightsDef_260.trans polynomial_rings_eq_lem_4406) polynomial_rings_exists_lem_690 mvpoly_poly_eq_lem_1986 complexAnalyticDef_128 fun j i => ⟨ch.hom.2 _, matrix_linear_eventually_lem_124 _⟩
  refine ⟨⟨_, artin_galois_eq_lem_4810 ch ⟨Set.range fun c => rename c (P c), Set.forall_mem_range.2 fun c => F.artin_galois_eq_of_mvpoly_poly_lem_328 (K := K.toSubfield) (p1 c) c, rfl⟩ o',
    complexAnalyticDef_66 _ (fun y m => ⟨complexAnalyticDef_38 m, Set.forall_mem_range.2 fun c => (eval_rename _ _ _).trans
      ((p1 c).1.elim fun n v => (matrix_linear_eq_lem_12938 ch (complexAnalyticDef_38 m) c v.2).1 (p2 c y m))⟩) fun Y core_arithmetic_le_lem_1694 y2 => dim D κ r θ θ' Θ k l a ch Y w _ y2 fun c =>
        ⟨P c, p0 c, ⟨(p1 c).1, fun _ => trivial⟩, fun y m => (eval_rename _ _ _).symm.trans ((core_arithmetic_le_lem_1694 m).2 _ ⟨c, rfl⟩)⟩⟩,
    S, s, A, fun x m i => (s1 x m i).trans ?_, s2⟩
  have : C δ 1 * (d * b) ≤ absDef_436 3 b * (C δ (b * 1) + C δ 1 + 1) ^ b * d := by
    rw [mul_comm d, ← mul_assoc, mul_comm _ b]
    exact Nat.mul_le_mul_right d (Nat.mul_le_mul ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (mvpolyPolyMvpolyDef_392 b))
      (le_trans (by omega) (Nat.le_self_pow matrix_linear_eq_lem_4104.ne' _)))
  exact_mod_cast Nat.pow_le_pow_left this inf_place_fld_8

end PureShimuraBounds.AbelianHeightsNs516.ArtinGaloisNs188
