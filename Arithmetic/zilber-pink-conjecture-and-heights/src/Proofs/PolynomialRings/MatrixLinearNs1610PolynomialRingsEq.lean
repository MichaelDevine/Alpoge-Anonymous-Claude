import Proofs.CoreArithmetic.MatrixLinearNs1610MatrixLinear962
import Proofs.MatrixLinear.MatrixLinearNs1232ArtinGaloisEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs1610
open Matrix PureShimura.L MvPolynomial
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
variable {D D' E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : MatrixLinearStruct24 e) (ch : N.PolynomialRingsMapsNs) {f : IsPolynomialRingsEqPred490 E.n ℝ → ℂ}
  {x : IsPolynomialRingsEqPred490 D.n ℝ} {x' : IsPolynomialRingsEqPred490 D'.n ℝ}

theorem polynomial_rings_eq_lem_5854 {κ κ' : Type} (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (θ' : IsPolynomialRingsEqPred490 D'.n ℝ → κ' → ℂ) (p : κ × κ') :
    artin_galois_exists_lem_240 e θ θ' (tendstoDef_18 e x x') p = θ x p.1 * θ' x' p.2 := by rw [artin_galois_exists_lem_240, core_arithmetic_eq_lem_6668, core_arithmetic_exists_lem_1236]
theorem matrix_linear_mem_lem_1800 {κ : Type} {s : IsPolynomialRingsEqPred490 E.n ℝ → κ → ℂ} (m : ∀ i, (fun z => s z i) ∈ E.IsNormAbsExistsPred8) (P : MvPolynomial κ ℂ) :
    (fun z => eval (s z) P) ∈ E.IsNormAbsExistsPred8 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact (CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 E).algebraMap_mem a
  | add p q a b => simp only [map_add]; exact (CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 E).add_mem a b
  | mul_X p i a => simp only [map_mul, eval_X]; exact (CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 E).mul_mem a (m i)
theorem pull {F : PolynomialRingsNs280} (j : Fin F.n → Fin E.n) (k : ∀ z ∈ E.X, (fun i => z (j i)) ∈ F.X ∧
    F.co F.y₀ (fun i => z (j i)) = fun i => E.co E.y₀ z (j i)) {g : IsPolynomialRingsEqPred490 F.n ℝ → ℂ} (m : g ∈ F.IsNormAbsExistsPred8) :
    (fun z : IsPolynomialRingsEqPred490 E.n ℝ => g fun i => z (j i)) ∈ E.IsNormAbsExistsPred8 := by
  obtain ⟨⟨φ, d, q⟩, C, w, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ i => ξ (j i), d.comp (differentiable_pi.2 fun i => differentiable_apply (j i)).differentiableOn ?_,
    fun z b => (q _ (k z b).1).trans (congrArg φ (k z b).2)⟩, |C|, w, fun z b => (c _ (k z b).1).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (add_le_add le_rfl
        ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => norm_le_pi_norm z (j i))) w)
      (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) w) (abs_nonneg C))⟩
  rintro _ ⟨z, b, rfl⟩
  exact ⟨_, (k z b).1, (k z b).2⟩
include h
theorem submodule_mem_lem_284 {C : ℝ} {k : ℕ} (c : ∀ y ∈ E.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k) (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    ‖f (tendstoDef_18 e x x')‖ ≤ |C| * ((1 + ‖x‖) * (1 + ‖x'‖)) ^ k :=
  (c _ ((core_arithmetic_iff_lem_788 h x x').2 ⟨b, b'⟩)).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (norm_le_lem_608 x x') k)
    (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) k) (abs_nonneg C))
include ch
theorem polynomial_rings_mem_lem_274 {g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (m : g ∈ D.IsNormAbsExistsPred8) : (fun z : IsPolynomialRingsEqPred490 E.n ℝ => g fun i => z (e (.inl i))) ∈ E.IsNormAbsExistsPred8 :=
  pull (fun i => e (.inl i)) (fun z b => by
    obtain ⟨u, v, rfl⟩ := core_arithmetic_iff_lem_196 e z
    have := (core_arithmetic_iff_lem_788 h u v).1 b
    rw [core_arithmetic_mem_lem_536 h ch this.1 this.2, core_arithmetic_eq_lem_6668, core_arithmetic_eq_lem_6668]
    exact ⟨this.1, rfl⟩) m
theorem polynomial_rings_mem_lem_628 {g : IsPolynomialRingsEqPred490 D'.n ℝ → ℂ} (m : g ∈ D'.IsNormAbsExistsPred8) : (fun z : IsPolynomialRingsEqPred490 E.n ℝ => g fun i => z (e (.inr i))) ∈ E.IsNormAbsExistsPred8 :=
  pull (fun i => e (.inr i)) (fun z b => by
    obtain ⟨u, v, rfl⟩ := core_arithmetic_iff_lem_196 e z
    have := (core_arithmetic_iff_lem_788 h u v).1 b
    rw [core_arithmetic_mem_lem_536 h ch this.1 this.2, core_arithmetic_exists_lem_1236, core_arithmetic_exists_lem_1236]
    exact ⟨this.2, rfl⟩) m
theorem polynomial_rings_mem_lem_112 (m : f ∈ E.IsNormAbsExistsPred8) (b' : x' ∈ D'.X) : (fun x => f (tendstoDef_18 e x x')) ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨⟨φ, d, q⟩, C, k, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ => tendstoDef_18 e ξ (D'.co D'.y₀ x'), d.comp (cont_matrix_eq_of_diff_lem.comp (differentiable_id.prodMk (differentiable_const _))).differentiableOn ?_,
    fun x b => (q _ ((core_arithmetic_iff_lem_788 h x x').2 ⟨b, b'⟩)).trans (congrArg φ (core_arithmetic_mem_lem_536 h ch b b'))⟩, |C| * (1 + ‖x'‖) ^ k, k, fun x b =>
      (submodule_mem_lem_284 h c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x, b, rfl⟩
  exact ⟨tendstoDef_18 e x x', (core_arithmetic_iff_lem_788 h x x').2 ⟨b, b'⟩, core_arithmetic_mem_lem_536 h ch b b'⟩
theorem polynomial_rings_mem_lem_244 (m : f ∈ E.IsNormAbsExistsPred8) (b : x ∈ D.X) : (fun x' => f (tendstoDef_18 e x x')) ∈ D'.IsNormAbsExistsPred8 := by
  obtain ⟨⟨φ, d, q⟩, C, k, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ => tendstoDef_18 e (D.co D.y₀ x) ξ, d.comp (cont_matrix_eq_of_diff_lem.comp ((differentiable_const _).prodMk differentiable_id)).differentiableOn ?_,
    fun x' b' => (q _ ((core_arithmetic_iff_lem_788 h x x').2 ⟨b, b'⟩)).trans (congrArg φ (core_arithmetic_mem_lem_536 h ch b b'))⟩, |C| * (1 + ‖x‖) ^ k, k, fun x' b' =>
      (submodule_mem_lem_284 h c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x', b', rfl⟩
  exact ⟨tendstoDef_18 e x x', (core_arithmetic_iff_lem_788 h x x').2 ⟨b, b'⟩, core_arithmetic_mem_lem_536 h ch b b'⟩
variable (lv : F.CanonicalHeights) {M k : ℕ} (h3 : 3 ∣ M) (m : E.ArtinGaloisNs1316 M k f)
include lv h3 m
theorem polynomial_rings_eq_lem_6084 {γ δ} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (g' : δ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M) (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    f (tendstoDef_18 e (arithmeticAction γ x) (arithmeticAction δ x')) = (D.detDef_26 (artinGaloisDef_1108 ℂ γ) x * D'.detDef_26 (artinGaloisDef_1108 ℂ δ) x') ^ k * f (tendstoDef_18 e x x') := by
  rw [← core_arithmetic_iff_lem_100, ← core_arithmetic_eq_lem_17064 h ch b b', ← mvpoly_poly_supp_eq_lem_38]
  exact m.2 _ ((core_arithmetic_iff_lem_34 h lv h3 _).2 ⟨γ, g, δ, g', rfl⟩) _ ((core_arithmetic_iff_lem_788 h x x').2 ⟨b, b'⟩)
theorem polynomial_rings_eq_lem_5438 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (b' : x' ∈ D'.X) : D.ArtinGaloisNs1316 M k fun x => f (tendstoDef_18 e x x') :=
  ⟨polynomial_rings_mem_lem_112 h ch m.1 b', fun γ g x b => by
    have := polynomial_rings_eq_lem_6084 h ch lv h3 m g (one_mem _) b b'
    rwa [WittSubspaceNs26.core_arithmetic_eq_lem_248, matrix_eq_lem_1670, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn b', mul_one] at this⟩
theorem polynomial_rings_eq_lem_162 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (b : x ∈ D.X) : D'.ArtinGaloisNs1316 M k fun x' => f (tendstoDef_18 e x x') :=
  ⟨polynomial_rings_mem_lem_244 h ch m.1 b, fun γ g x' b' => by
    have := polynomial_rings_eq_lem_6084 h ch lv h3 m (one_mem _) g b b'
    rwa [WittSubspaceNs26.core_arithmetic_eq_lem_248, matrix_eq_lem_1670, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn b, one_mul] at this⟩
omit h ch lv h3 m

theorem polynomial_rings_eq_lem_6206 (ch : N.PolynomialRingsMapsNs) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (lv : F.CanonicalHeights) (base : IsConvexMeasureEqPred2) (polynomial_rings_eq_lem_776 : MvpolyPolyCoeffStruct26) : IsMatrixLinearIffPred40 := by
  intro D D' E e h M κ κ' _ _ θ 𝒯 θ' h_step_hyp_59978 m0 abelian_heights_eq_lem_2914 B B' W
  refine ⟨fun cl => ?_, ?_⟩
  · obtain ⟨r, Θ, 𝒮, A⟩ := base E M m0 abelian_heights_eq_lem_2914
    obtain ⟨T, hT, rfl⟩ := (polynomial_rings_eq_lem_776 E M _ Θ 𝒮 m0 abelian_heights_eq_lem_2914 A W).2 cl
    obtain ⟨k, linear_recurrence_eq_lem_476, matrixLinearDef_580⟩ := B.full
    obtain ⟨k', h_step_hyp_51258, h_eq_hyp_2014⟩ := B'.full
    obtain ⟨l, -, artinGaloisDef_1418⟩ := A.full
    have key : ∀ F ∈ T, ∀ p : κ × κ', ∃ G ∈ polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 e θ θ'), ∀ x ∈ D.X, ∀ x' ∈ D'.X, (F (tendstoDef_18 e x x') = 0 → G (tendstoDef_18 e x x') = 0) ∧
        (θ x p.1 ≠ 0 → θ' x' p.2 ≠ 0 → G (tendstoDef_18 e x x') = 0 → F (tendstoDef_18 e x x') = 0) := fun F hF p => by
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      have polynomial_rings_iff_lem_218 : E.ArtinGaloisNs1316 M (l * (j * (k * k'))) fun u => eval (Θ u) (P ^ (k * k')) := (artinGaloisDef_1418 _ _).2 ⟨_, hP.pow _, fun _ _ => rfl⟩
      have f1 := polynomial_rings_iff_lem_218
      have f2 := polynomial_rings_iff_lem_218
      rw [show l * (j * (k * k')) = k * (l * j * k') by ring] at f1
      rw [show l * (j * (k * k')) = k' * (l * j * k) by ring] at f2
      obtain ⟨N, Q, R, ho, q⟩ := MatrixLinearNs1232.artin_galois_eq_lem_6386 D.X D'.X θ θ' (fun p q => eval (Θ (tendstoDef_18 e p q)) (P ^ (k * k'))) (l * j * k') (l * j * k)
        (fun q hq => (matrixLinearDef_580 _ _).1 (polynomial_rings_eq_lem_5438 h ch lv abelian_heights_eq_lem_2914 f1 cn hq))
        fun p hp => (h_eq_hyp_2014 _ _).1 (polynomial_rings_eq_lem_162 h ch lv abelian_heights_eq_lem_2914 f2 cn hp)
      refine ⟨_, ⟨l * j * k' + l * j * k, ∑ i, rename (fun a => (a, p.2)) (Q i) * rename (fun a => (p.1, a)) (R i),
        IsHomogeneous.sum _ _ _ fun i _ => (ho i).1.rename_isHomogeneous.mul (ho i).2.rename_isHomogeneous,
        fun _ => trivial, rfl⟩, fun x b x' b' => ?_⟩
      have : eval (artin_galois_exists_lem_240 e θ θ' (tendstoDef_18 e x x')) (∑ i, rename (fun a => (a, p.2)) (Q i) * rename (fun a => (p.1, a)) (R i)) =
          θ' x' p.2 ^ (l * j * k') * θ x p.1 ^ (l * j * k) * eval (Θ (tendstoDef_18 e x x')) P ^ (k * k') := by
        rw [← map_pow, show eval (Θ (tendstoDef_18 e x x')) (P ^ (k * k')) = _ from q x b x' b', map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, eval_rename, eval_rename, show (artin_galois_exists_lem_240 e θ θ' (tendstoDef_18 e x x') ∘ fun a => (a, p.2)) = θ' x' p.2 • θ x from
          funext fun a => (polynomial_rings_eq_lem_5854 θ θ' _).trans (mul_comm _ _), show (artin_galois_exists_lem_240 e θ θ' (tendstoDef_18 e x x') ∘ fun a => (p.1, a)) = θ x p.1 • θ' x' from
          funext fun a => polynomial_rings_eq_lem_5854 θ θ' _, MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (ho i).1, MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (ho i).2]
        ring
      simp only [this]
      exact ⟨fun z => by rw [z, zero_pow (mul_pos linear_recurrence_eq_lem_476 h_step_hyp_51258).ne', mul_zero], fun u v z =>
        eq_zero_of_pow_eq_zero ((mul_eq_zero.1 z).resolve_left (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)))⟩
    choose! G hG h_le_hyp_10430 using key
    refine ⟨{g | ∃ F ∈ T, ∃ p, g = G F p}, by rintro _ ⟨F, a, p, rfl⟩; exact hG F a p, Set.ext fun z => and_congr_right fun b => ?_⟩
    obtain ⟨x, x', rfl⟩ := core_arithmetic_iff_lem_196 e z
    obtain ⟨c, c'⟩ := (core_arithmetic_iff_lem_788 h x x').1 b
    refine ⟨by rintro t _ ⟨F, a, p, rfl⟩; exact (h_le_hyp_10430 F a p x c x' c').1 (t F a), fun t F a => ?_⟩
    obtain ⟨i, u⟩ := Function.ne_iff.1 (B.model.ne x c)
    obtain ⟨i', u'⟩ := Function.ne_iff.1 (B'.model.ne x' c')
    exact (h_le_hyp_10430 F a (i, i') x c x' c').2 u u' (t _ ⟨F, a, _, rfl⟩)
  · rintro ⟨T, hT, rfl⟩
    refine ⟨⟨T, fun F a => ?_, rfl⟩, Set.Subset.antisymm ?_ (WittSubspaceNs26.polynomial_rings_mem_lem_546 _ _)⟩
    · obtain ⟨j, P, -, -, rfl⟩ := hT a
      refine matrix_linear_mem_lem_1800 (s := artin_galois_exists_lem_240 e θ θ') (fun p => ?_) P
      have u := polynomial_rings_mem_lem_274 h ch (B.artin_galois_prop_lem_1672 p.1)
      have v := polynomial_rings_mem_lem_628 h ch (B'.artin_galois_prop_lem_1672 p.2)
      exact CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_1202 ((CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 E).mul_mem (x := fun z => θ (fun i => z (e (.inl i))) p.1)
        (y := fun z => θ' (fun i => z (e (.inr i))) p.2) u v) fun _ _ => rfl
    · rintro _ ⟨γ, g, z, ⟨b, t⟩, rfl⟩
      obtain ⟨α, a, β, a', rfl⟩ := (core_arithmetic_iff_lem_34 h lv abelian_heights_eq_lem_2914 γ).1 g
      obtain ⟨x, x', rfl⟩ := core_arithmetic_iff_lem_196 e z
      obtain ⟨c, c'⟩ := (core_arithmetic_iff_lem_788 h x x').1 b
      have d := WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 (((lv D M).1 α).1 a).1 c
      have d' := WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 (((lv D' M).1 β).1 a').1 c'
      obtain ⟨s, -, hs⟩ := (B.sep x c _ d).2 ⟨α, a, rfl⟩
      obtain ⟨s', -, hs'⟩ := (B'.sep x' c' _ d').2 ⟨β, a', rfl⟩
      rw [core_arithmetic_iff_lem_100]
      refine ⟨(core_arithmetic_iff_lem_788 h _ _).2 ⟨d, d'⟩, fun F hF => ?_⟩
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      have : artin_galois_exists_lem_240 e θ θ' (tendstoDef_18 e (arithmeticAction α x) (arithmeticAction β x')) = (s * s') • artin_galois_exists_lem_240 e θ θ' (tendstoDef_18 e x x') := funext fun p => by
        rw [Pi.smul_apply, polynomial_rings_eq_lem_5854, polynomial_rings_eq_lem_5854, hs, hs']
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      simp only [this, MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP]
      exact mul_eq_zero_of_right _ (t _ hF)

end PureShimura.MatrixLinearNs806.MatrixLinearNs1610
