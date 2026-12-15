import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.PolynomialRings.MatrixLinearNs1610PolynomialRingsEq
import Proofs.MatrixLinear.CWittSubspace50

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open MvPolynomial PureShimura PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610
open Finsupp (degree mapDomain)
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122)
open MatrixLinearNs2372.F (Closed2 polynomial_rings_iff_lem_218)
open OptimalSubvarieties.C (mvpolyPolyDef_182 deg_eq_lem_64 matrix_linear_eq_lem_2352 supp_iff_lem_56 IsSuppAbsLePred)
variable {A A' κ κ' ι : Type} {X W : Set A}

abbrev submoduleDef_184 (a : κ → ℂ) (b : ι → ℂ) (i : κ × ι) : ℂ := a i.1 * b i.2
theorem polynomial_rings_ne_zero_lem_20 {a : κ → ℂ} {b : ι → ℂ} (u : a ≠ 0) (v : b ≠ 0) : submoduleDef_184 a b ≠ 0 :=
  let ⟨i, u⟩ := Function.ne_iff.1 u
  let ⟨j, v⟩ := Function.ne_iff.1 v
  Function.ne_iff.2 ⟨(i, j), mul_ne_zero u v⟩
theorem polynomial_rings_mem_lem_270 {a a' : κ → ℂ} {b b' : ι → ℂ} : ConvexMeasureNs1122 a a' → ConvexMeasureNs1122 b b' → ConvexMeasureNs1122 (submoduleDef_184 a b) (submoduleDef_184 a' b') := by
  rintro ⟨s, u, rfl⟩ ⟨t, v, rfl⟩
  exact ⟨s * t, mul_ne_zero u v, funext fun _ => mul_mul_mul_comm _ _ _ _⟩
theorem polynomial_rings_mem_lem_10 {K : Subfield ℂ} {a : κ → ℂ} {b : ι → ℂ} (u : ∀ i j, a i / a j ∈ K) (v : ∀ i j, b i / b j ∈ K) (i j) :
    submoduleDef_184 a b i / submoduleDef_184 a b j ∈ K := by
  rw [submoduleDef_184, submoduleDef_184, mul_div_mul_comm]
  exact mul_mem (u _ _) (v _ _)
theorem polynomial_rings_eq_lem_2510 (a : κ → ℂ) (b : ι → ℂ) (d : κ × ι →₀ ℕ) :
    mvpolyPolyDef_182 (submoduleDef_184 a b) d = mvpolyPolyDef_182 a (mapDomain Prod.fst d) * mvpolyPolyDef_182 b (mapDomain Prod.snd d) := by rw [matrix_linear_eq_lem_2352, matrix_linear_eq_lem_2352, ← deg_eq_lem_64]
theorem mvpoly_poly_supp_mem_lem_66 (f : κ → ι) (d : κ →₀ ℕ) : degree (mapDomain f d) = degree d := by
  induction d using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, map_zero, map_zero]
  | add a b u v => rw [Finsupp.mapDomain_add, map_add, map_add, u, v]
  | single k e => simp
theorem mvpoly_poly_tot_deg_le_lem_192 {P : MvPolynomial κ ℂ} {n : ℕ} (h : P.IsHomogeneous n) {d} (a : d ∈ P.support) : degree d = n :=
  by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n)
theorem linear_recurrence_iff_lem_94 {θ : A → κ → ℂ} : Closed2 X (polynomial_rings_iff_lem_218 θ) W ↔ W ⊆ X ∧ ∀ p ∈ X, p ∉ W →
    ∃ (n : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous n ∧ (∀ q ∈ W, eval (θ q) P = 0) ∧ eval (θ p) P ≠ 0 := by
  refine ⟨?_, fun ⟨s, h⟩ => ⟨{f ∈ polynomial_rings_iff_lem_218 θ | ∀ q ∈ W, f q = 0}, fun _ h => h.1, subset_antisymm (fun q m => ⟨s m, fun f a => a.2 q m⟩)
    fun p m => by_contra fun n => let ⟨k, P, a, b, c⟩ := h p m.1 n; c (m.2 _ ⟨⟨k, P, a, fun _ => trivial, rfl⟩, b⟩)⟩⟩
  rintro ⟨T, s, rfl⟩
  refine ⟨fun _ h => h.1, fun p m n => by_contra fun c => n ⟨m, fun f a => by_contra fun z => c ?_⟩⟩
  obtain ⟨k, P, u, -, rfl⟩ := s a
  exact ⟨k, P, u, fun q h => h.2 _ a, z⟩
theorem core_arithmetic_eq_lem_22754 {X' S : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} (c : Closed2 X' (polynomial_rings_iff_lem_218 θ') S) (J : A → A') (f : κ' → κ) (s : W ⊆ X)
    (h : ∀ p ∈ X, J p ∈ X' ∧ (∀ i, θ p (f i) = θ' (J p) i) ∧ (p ∈ W ↔ J p ∈ S)) : Closed2 X (polynomial_rings_iff_lem_218 θ) W := linear_recurrence_iff_lem_94.2 ⟨s, fun p m n => by
  obtain ⟨k, P, u, v, w⟩ := (linear_recurrence_iff_lem_94.1 c).2 _ (h p m).1 (mt (h p m).2.2.2 n)
  have e : ∀ q ∈ X, eval (θ q) (rename f P) = eval (θ' (J q)) P := fun q a =>
    (eval_rename _ _ _).trans (congrArg (eval · P) (funext (h q a).2.1))
  exact ⟨k, _, u.rename_isHomogeneous, fun q a => (e q (s a)).trans (v _ ((h q (s a)).2.2.1 a)), (e p m).trans_ne w⟩⟩
theorem polynomial_rings_prop_lem_32 {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (c : Closed2 X (polynomial_rings_iff_lem_218 θ') W) (f : κ' → κ) (h : ∀ p i, θ p (f i) = θ' p i) :
    Closed2 X (polynomial_rings_iff_lem_218 θ) W := core_arithmetic_eq_lem_22754 c id f (linear_recurrence_iff_lem_94.1 c).1 fun p m => ⟨m, h p, Iff.rfl⟩
theorem IsWittSubspaceLtPred2 {τ : Type} (s : Finset τ) (Q : τ → MvPolynomial κ ℂ) (R : τ → MvPolynomial ι ℂ) {m n : ℕ}
    (h : ∀ t ∈ s, (Q t).IsHomogeneous m ∧ (R t).IsHomogeneous n) (i : κ) (j : ι) : ∃ G : MvPolynomial (κ × ι) ℂ,
    G.IsHomogeneous (m + n) ∧ ∀ a b, eval (submoduleDef_184 a b) G = b j ^ m * a i ^ n * ∑ t ∈ s, eval a (Q t) * eval b (R t) := by
  refine ⟨∑ t ∈ s, rename (·, j) (Q t) * rename (i, ·) (R t), IsHomogeneous.sum _ _ _ fun t a =>
    (h t a).1.rename_isHomogeneous.mul (h t a).2.rename_isHomogeneous, fun a b => ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t u => ?_
  rw [map_mul, eval_rename, eval_rename, show (submoduleDef_184 a b ∘ (·, j)) = b j • a from funext fun _ => mul_comm _ _,
    show (submoduleDef_184 a b ∘ (i, ·)) = a i • b from rfl, MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (h t u).1, MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (h t u).2]
  ring
theorem core_arithmetic_prop_lem_12 (φ : A → κ → ℂ) {φ' : A → κ' → ℂ} {ψ : A → ι → ℂ} (s : W ⊆ X) (h : ∀ p ∈ X, p ∉ W → φ' p ≠ 0 ∧ ψ p ≠ 0 ∧
    ∃ (t : Finset (κ × ι →₀ ℕ)) (c : (κ × ι →₀ ℕ) → ℂ) (n m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ (∀ d ∈ t, degree d = n ∧
      ∃ Q : MvPolynomial κ' ℂ, Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * mvpolyPolyDef_182 (φ q) (mapDomain Prod.fst d)) ∧
      (∀ q ∈ W, ∑ d ∈ t, c d * mvpolyPolyDef_182 (submoduleDef_184 (φ q) (ψ q)) d = 0) ∧ ∑ d ∈ t, c d * mvpolyPolyDef_182 (submoduleDef_184 (φ p) (ψ p)) d ≠ 0) :
    Closed2 X (polynomial_rings_iff_lem_218 fun p => submoduleDef_184 (φ' p) (ψ p)) W := linear_recurrence_iff_lem_94.2 ⟨s, fun p a b => by
  obtain ⟨u, v, t, c, n, m, μ, m0, k, z, z0⟩ := h p a b
  obtain ⟨i, u⟩ := Function.ne_iff.1 u
  obtain ⟨j, v⟩ := Function.ne_iff.1 v
  choose! k Q hQ coreArithmeticDef_482 using k
  obtain ⟨G, hG, e⟩ := IsWittSubspaceLtPred2 t Q (fun d => monomial (mapDomain Prod.snd d) (c d))
    (fun d a => ⟨hQ d a, isHomogeneous_monomial _ ((mvpoly_poly_supp_mem_lem_66 _ d).trans (k d a))⟩) i j
  have e' : ∀ q ∈ X, eval (submoduleDef_184 (φ' q) (ψ q)) G = ψ q j ^ m * φ' q i ^ n * (μ q * ∑ d ∈ t, c d * mvpolyPolyDef_182 (submoduleDef_184 (φ q) (ψ q)) d) := fun q a => by
    rw [e, Finset.mul_sum _ _ (μ q)]
    exact congrArg _ (Finset.sum_congr rfl fun d b => by rw [coreArithmeticDef_482 d b q a, supp_iff_lem_56, polynomial_rings_eq_lem_2510]; ring)
  exact ⟨_, G, hG, fun q w => by rw [e' q (s w), z q w, mul_zero, mul_zero],
    (e' p a).trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)) (mul_ne_zero m0 z0))⟩⟩
theorem prod_iff_lem_20 (y : κ → ℂ) (P : MvPolynomial κ ℂ) : eval y P = ∑ d ∈ P.support, P.coeff d * mvpolyPolyDef_182 y d := eval_eq _ _

theorem finrank_exists_of_card_abs_lem (l : OptimalSubvarieties.coreArithmeticDef_1042) (mvpoly_poly_eq_lem_1986 : OptimalSubvarieties.WittSubspaceNs1172) {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (t : A → ArtinGaloisNs1088 (g + r)) {ψ : A → ι → ℂ}
    (ht : ∀ p ∈ X, t p ∈ OptimalSubvarieties.absDef_574 g r ∧ ψ p ≠ 0) (st : ∀ p ∈ W, ∀ T ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) (t p), ∃ q ∈ W, t q = T ∧ ψ q = ψ p)
    (c : Closed2 X (polynomial_rings_iff_lem_218 fun p => submoduleDef_184 (OptimalSubvarieties.co M (t p)) (ψ p)) W) : Closed2 X (polynomial_rings_iff_lem_218 fun p => submoduleDef_184 (D.θ (t p)) (ψ p)) W := by
  classical
  obtain ⟨s, c⟩ := linear_recurrence_iff_lem_94.1 c
  refine core_arithmetic_prop_lem_12 (fun p => OptimalSubvarieties.co M (t p)) s fun p a b => ⟨D.model.ne _ (ht p a).1, (ht p a).2, ?_⟩
  obtain ⟨n, P, hP, z, z0⟩ := c p a b
  rw [prod_iff_lem_20, ← Finset.sum_fiberwise_of_maps_to fun d => Finset.mem_image_of_mem fun d => IsSuppAbsLePred 𝔲 (mapDomain Prod.fst d)] at z0
  obtain ⟨f, supp_coeff_eq_lem_2, z0⟩ := Finset.exists_ne_zero_of_sum_ne_zero z0
  obtain ⟨δ, m, n0, hj⟩ := D.gen _ (ht p a).1 ((P.support.filter fun d => IsSuppAbsLePred 𝔲 (mapDomain Prod.fst d) = f).image (mapDomain Prod.fst)) (by
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    exact fun d u d' u' => OptimalSubvarieties.C.matrix_linear_eq_of_deg_lem_4 (by rw [mvpoly_poly_supp_mem_lem_66, mvpoly_poly_supp_mem_lem_66, mvpoly_poly_tot_deg_le_lem_192 hP u.1, mvpoly_poly_tot_deg_le_lem_192 hP u'.1]) (u.2.trans u'.2.symm))
  refine ⟨_, _, n, m, fun q => mvpolyPolyDef_182 (OptimalSubvarieties.co M (t q)) δ, OptimalSubvarieties.C.supp_deg_iff_lem.2 n0, fun d u => ⟨mvpoly_poly_tot_deg_le_lem_192 hP (Finset.mem_filter.1 u).1, ?_⟩,
    fun q w => OptimalSubvarieties.C.mvpoly_poly_weighted_homog_eq_lem_6 _ _ _ (fun S => ?_) f supp_coeff_eq_lem_2, z0⟩
  · obtain ⟨j, hj⟩ := hj _ (Finset.mem_image_of_mem _ u)
    refine ⟨∏ i, .X (j i), by
      simpa using IsHomogeneous.prod Finset.univ (fun i => .X (j i)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _, fun q _ => ?_⟩
    rw [mul_comm, ← OptimalSubvarieties.C.matrix_linear_eq_lem_2014, hj, OptimalSubvarieties.C.abs_sum_prod_mem_lem_2, map_prod]
    simp only [eval_X]; rfl
  · have m := (ht q (s w)).1
    obtain ⟨q', w', e1, e2⟩ := st q w _ ((OptimalSubvarieties.C.abs_exists_lem_138 l D.symm m).ge ⟨_, S.toAdd.2, rfl⟩)
    rw [← z q' w', prod_iff_lem_20, e1, e2]
    exact Finset.sum_congr rfl fun d _ => by
      rw [polynomial_rings_eq_lem_2510, polynomial_rings_eq_lem_2510, OptimalSubvarieties.C.matrix_linear_eq_lem_7250 l mvpoly_poly_eq_lem_1986 m (OptimalSubvarieties.C.submodule_abs_eq_lem_4 D.symm S.toAdd.2), mul_assoc, mul_assoc (MatrixLinearNs2372.ex _), mul_comm (_ * _)]; rfl

theorem polynomial_rings_prop_lem_1522 (x : CoreArithmeticStruct38) {D D' E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : MatrixLinearStruct24 e) {M : ℕ} (abelian_heights_eq_lem_2914 : 3 ∣ M) {κ₂ : Type} [Fintype κ]
    [Fintype κ'] [Fintype κ₂] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {θ' : IsPolynomialRingsEqPred490 D'.n ℝ → κ' → ℂ} {Θ : IsPolynomialRingsEqPred490 E.n ℝ → κ₂ → ℂ} {𝒯 h_step_hyp_59978 𝒮} (B : D.Base M θ 𝒯)
    (B' : D'.Base M θ' h_step_hyp_59978) (B₂ : E.Base M Θ 𝒮) (y : A → IsPolynomialRingsEqPred490 D.n ℝ) (y' : A → IsPolynomialRingsEqPred490 D'.n ℝ) {ψ : A → ι → ℂ}
    (hy : ∀ p ∈ X, y p ∈ D.X ∧ y' p ∈ D'.X ∧ ψ p ≠ 0) (c : Closed2 X (polynomial_rings_iff_lem_218 fun p => submoduleDef_184 (Θ (tendstoDef_18 e (y p) (y' p))) (ψ p)) W) :
    Closed2 X (polynomial_rings_iff_lem_218 fun p => submoduleDef_184 (submoduleDef_184 (θ (y p)) (θ' (y' p))) (ψ p)) W := by
  obtain ⟨s, c⟩ := linear_recurrence_iff_lem_94.1 c
  obtain ⟨k, linear_recurrence_eq_lem_476, matrixLinearDef_580⟩ := B.full
  obtain ⟨k', h_step_hyp_51258, h_eq_hyp_2014⟩ := B'.full
  obtain ⟨l, -, artinGaloisDef_1418⟩ := B₂.full
  refine core_arithmetic_prop_lem_12 (fun p => Θ (tendstoDef_18 e (y p) (y' p))) s fun p a b => ?_
  have u := B.model.ne _ (hy p a).1
  have u' := B'.model.ne _ (hy p a).2.1
  obtain ⟨j, P, hP, z, z0⟩ := c p a b
  obtain ⟨i, v⟩ := Function.ne_iff.1 u
  obtain ⟨i', v'⟩ := Function.ne_iff.1 u'
  refine ⟨polynomial_rings_ne_zero_lem_20 u u', (hy p a).2.2, (P ^ (k * k')).support, fun d => (P ^ (k * k')).coeff d, j * (k * k'), l * j * k' + l * j * k,
    fun q => θ' (y' q) i' ^ (l * j * k') * θ (y q) i ^ (l * j * k), mul_ne_zero (pow_ne_zero _ v') (pow_ne_zero _ v),
    fun d w => ⟨mvpoly_poly_tot_deg_le_lem_192 (hP.pow _) w, ?_⟩, fun q w => by rw [← prod_iff_lem_20, map_pow, z q w, zero_pow (mul_pos linear_recurrence_eq_lem_476 h_step_hyp_51258).ne'],
    by rw [← prod_iff_lem_20, map_pow]; exact pow_ne_zero _ z0⟩
  have f1 : E.ArtinGaloisNs1316 M (l * (j * (k * k'))) fun u => mvpolyPolyDef_182 (Θ u) (mapDomain Prod.fst d) := (artinGaloisDef_1418 _ _).2 ⟨_, isHomogeneous_monomial 1
    ((mvpoly_poly_supp_mem_lem_66 _ d).trans (mvpoly_poly_tot_deg_le_lem_192 (hP.pow _) w)), fun _ _ => by rw [supp_iff_lem_56, one_mul]⟩
  have f2 := f1
  rw [show l * (j * (k * k')) = k * (l * j * k') by ring] at f1
  rw [show l * (j * (k * k')) = k' * (l * j * k) by ring] at f2
  obtain ⟨N, Q, R, ho, q⟩ := MatrixLinearNs1232.artin_galois_eq_lem_6386 D.X D'.X θ θ' (fun p q => mvpolyPolyDef_182 (Θ (tendstoDef_18 e p q)) (mapDomain Prod.fst d)) _ _
    (fun q hq => (matrixLinearDef_580 _ _).1 (polynomial_rings_eq_lem_5438 h x.ch x.lv abelian_heights_eq_lem_2914 f1 x.cone hq)) fun p hp => (h_eq_hyp_2014 _ _).1 (polynomial_rings_eq_lem_162 h x.ch x.lv abelian_heights_eq_lem_2914 f2 x.cone hp)
  obtain ⟨G, hG, h_le_hyp_10430⟩ := IsWittSubspaceLtPred2 Finset.univ Q R (fun t _ => ho t) i i'
  exact ⟨G, hG, fun t w => (h_le_hyp_10430 _ _).trans (congrArg _ (q _ (hy t w).1 _ (hy t w).2.1).symm)⟩
end MixedShimura.T
