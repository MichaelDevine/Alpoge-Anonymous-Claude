import Proofs.PolynomialRings.PolynomialRingsNs860ArtinGaloisEq

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.MatrixLinearNs806.PolynomialRingsNs860
open Matrix Complex Set Filter Topology MvPolynomial Metric PureShimura.AbelianHeightsNs16
open MatrixLinearNs2372 (ConvexMeasureNs1122)
variable {D D' E : PolynomialRingsNs280} {κ κ' : Type} {M k j : ℕ} {Λ : Subgroup (matrixLinearDef_768 D.n)} {Λ' : Subgroup (matrixLinearDef_768 D'.n)}

theorem sum_exists_of_lin_indep_lem [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ)
    (a : ι → Fin j → κ), ∀ x, eval x P = ∑ i, c i * ∏ l, x (a i l) := by
  have e : ∀ d : P.support, (Σ i, Fin (d.1 i)) ≃ Fin j := fun d => Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin, ← Finsupp.degree_eq_sum]
    exact by_contra fun z => (mem_support_iff.1 d.2) (h.coeff_eq_zero z))
  refine ⟨P.support, inferInstance, fun d => P.coeff d, fun d l => ((e d).symm l).1, fun x => ?_⟩
  rw [eval_eq', ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun d _ => congrArg _ (((e d).symm.prod_comp fun p => x p.1).trans ?_).symm
  simp [Fintype.prod_sigma]
theorem abs_eq_lem_1284 {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → Fin j → κ) : ∃ H : MvPolynomial κ ℂ, H.IsHomogeneous j ∧
    ∀ x, eval x H = ∑ i, c i * ∏ l, x (a i l) :=
  ⟨∑ i, C (c i) * ∏ l, X (a i l), IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ (fun l => X (a i l)) (fun _ => 1) fun l _ => isHomogeneous_X ℂ _) _,
    fun x => by simp⟩
theorem core_arithmetic_lt_lem_330 [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖eval x P‖ ≤ C * ‖x‖ ^ j := by
  obtain ⟨ι, _, c, a, e⟩ := sum_exists_of_lin_indep_lem h
  refine ⟨∑ i, ‖c i‖ + 1, by positivity, fun x => ?_⟩
  rw [e, add_mul, Finset.sum_mul]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans (le_add_of_nonneg_right (by positivity))
  rw [norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_left ((show ∏ l, ‖x (a i l)‖ ≤ ∏ _l : Fin j, ‖x‖ by
    gcongr with l; exact norm_le_pi_norm x _).trans_eq (by simp)) (norm_nonneg _)
theorem IsMatrixLinearLePred76 [Fintype κ] {x : κ → ℂ} (h : x ≠ 0) : ∃ c, x c ≠ 0 ∧ ‖x‖ ≤ ‖x c‖ := by
  have : Nonempty κ := (Function.ne_iff.1 h).nonempty
  obtain ⟨c, a⟩ := Finite.exists_max fun i => ‖x i‖
  have b := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 a
  exact ⟨c, norm_pos_iff.1 ((norm_pos_iff.2 h).trans_le b), b⟩
theorem IsMvpolyPolyCoeffNeZeroPred {ε a b : ℝ} {e : ℕ} (e0 : e ≠ 0) (ε0 : 0 < ε) (a0 : 0 ≤ a) (matrix_linear_eq_lem_4104 : 0 ≤ b) (h : ε * a ^ e ≤ b ^ e) :
    min ε 1 * a ≤ b := le_of_pow_le_pow_left₀ e0 matrix_linear_eq_lem_4104 (by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right ((pow_le_of_le_one (lt_min ε0 one_pos).le (min_le_right _ _) e0).trans
    (min_le_left _ _)) (by positivity)).trans h)
theorem val_iff_lem_160 {ε A B p q C : ℝ} (c0 : 0 < C) (matrix_linear_eq_lem_4104 : 0 < B) (p0 : 0 ≤ p) (h : ε * (A * B) ≤ p * q) (hq : q ≤ C * B) :
    ε / C * A ≤ p := by
  rw [div_mul_eq_mul_div, div_le_iff₀ c0]
  exact le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hq p0]) matrix_linear_eq_lem_4104
theorem matrix_linear_eq_of_matrix_lem_4 {x y : κ → ℂ} {g g' s : ℂ} (x0 : x ≠ 0) (matrixLinearDef_936 : g ≠ 0) (s0 : s ≠ 0) (h : ∀ i, y i * g' = s * (x i * g)) :
    ConvexMeasureNs1122 x y := by
  have : g' ≠ 0 := fun z => x0 (_root_.funext fun i => by simpa [z, s0, matrixLinearDef_936] using (h i).symm)
  refine ⟨s * g / g', div_ne_zero (mul_ne_zero s0 matrixLinearDef_936) this, _root_.funext fun i => ?_⟩
  show y i = s * g / g' * x i
  rw [div_mul_eq_mul_div, eq_div_iff this, h]
  ring
theorem mvpoly_poly_ne_zero_lem_320 {f : ℂ → κ → ℂ} (g : ℂ → ℂ) (hf : ∀ i, DifferentiableAt ℂ (fun t => f t i) 0) (hg : DifferentiableAt ℂ g 0)
    (matrixLinearDef_936 : g 0 ≠ 0) {s : ℂ} (h : ∀ i, deriv (fun t => f t i * g t) 0 = s * (f 0 i * g 0)) (i : κ) :
    deriv (fun t => f t i) 0 = (s - deriv g 0 / g 0) * f 0 i := by
  have : deriv (fun t => f t i) 0 * g 0 + f 0 i * deriv g 0 = s * (f 0 i * g 0) :=
    ((hf i).hasDerivAt.mul hg.hasDerivAt).deriv.symm.trans (h i)
  refine mul_right_cancel₀ matrixLinearDef_936 ?_
  linear_combination this + f 0 i * div_mul_cancel₀ (deriv g 0) matrixLinearDef_936
theorem diff_eq_lem_12 {y f} (a : D.ArtinGaloisNs2220 y) (h : D.ComplexAnalyticNs154 f) : DifferentiableAt ℂ (fun t => f (y t)) 0 :=
  let ⟨_, p, q⟩ := h
  ((p.comp (differentiableOn_pi.2 a.1) fun t u => ⟨_, a.2.1 t u, rfl⟩).congr fun t u =>
    q _ (a.2.1 t u)).differentiableAt (ball_mem_nhds 0 one_pos)
theorem IsNormLePred22 {e : ℕ} (x : κ → ℂ) (i c : κ) : ∏ l, x ((Fin.cons i fun _ => c : Fin (e + 1) → κ) l) = x i * x c ^ e := by
  simp [Fin.prod_univ_succ]

variable [Fintype κ] [Fintype κ'] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {θ' : IsPolynomialRingsEqPred490 D'.n ℝ → κ' → ℂ}
theorem prodDef_104 (B : MvpolyPolyDerivStruct34 D M Λ k θ) {e : ℕ} (e0 : 0 < e) : MvpolyPolyDerivStruct34 D M Λ (k * e) fun x (I : Fin e → κ) => ∏ l, θ x (I l) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one.2 e0
  obtain ⟨linear_recurrence_eq_lem_476, m0, abelian_heights_eq_lem_2914, mm, polynomial_rings_iff_lem_218⟩ := B.polynomial_rings_iff_lem_218
  refine ⟨⟨mul_pos linear_recurrence_eq_lem_476 e0, m0, abelian_heights_eq_lem_2914, mm, fun I => ⟨card_prod_ne_zero_lem_2 (R := finrankDef_12 D) fun l _ => (polynomial_rings_iff_lem_218 (I l)).1, fun γ g y v => ?_⟩⟩,
    fun y u y' v ⟨s, s0, h⟩ => ?_, fun y a s h => ?_, fun x u => ?_⟩
  · have l : ∀ i, θ (arithmeticAction γ y) i = _ * θ y i := fun i => (polynomial_rings_iff_lem_218 i).2 γ g y v
    simp only [l, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  · obtain ⟨c, c0, -⟩ := IsMatrixLinearLePred76 (artin_galois_exists_lem_382 B u)
    exact B.sep y u y' v (matrix_linear_eq_of_matrix_lem_4 (artin_galois_exists_lem_382 B u) (pow_ne_zero e c0) s0 fun i => (IsNormLePred22 _ i c).symm.trans
      ((congrFun h (Fin.cons i fun _ => c)).trans (congrArg (s * ·) (IsNormLePred22 _ i c))))
  · obtain ⟨c, c0, -⟩ := IsMatrixLinearLePred76 (artin_galois_exists_lem_382 B (a.2.1 0 (mem_ball_self one_pos)))
    exact B.core_arithmetic_eq_lem_19028 y a _ (mvpoly_poly_ne_zero_lem_320 (fun t => θ (y t) c ^ e) (fun i => diff_eq_lem_12 a (polynomial_rings_iff_lem_218 i).1.1) ((diff_eq_lem_12 a (polynomial_rings_iff_lem_218 c).1.1).pow e)
      (pow_ne_zero e c0) fun i => by simpa only [IsNormLePred22] using h (Fin.cons i fun _ => c))
  obtain ⟨j, h, ideal_zmod_eventually_lem, h1, h2, h3⟩ := B.matrix_linear_prop_lem_1924 x u
  obtain ⟨ι, _, c, a, n⟩ := sum_exists_of_lin_indep_lem h1
  obtain ⟨H, H1, H2⟩ := abs_eq_lem_1284 (fun I : Fin (e + 1) → ι => ∏ r, c (I r)) fun I l r => a (I r) l
  have MatrixLinearNs1458 : ∀ x : κ → ℂ, eval (fun I => ∏ l, x (I l)) H = eval x h ^ (e + 1) := fun x => by
    rw [H2, n, Fintype.sum_pow]
    exact Finset.sum_congr rfl fun I _ => by rw [Finset.prod_mul_distrib, Finset.prod_comm]
  refine ⟨j, H, ideal_zmod_eventually_lem, H1, (MatrixLinearNs1458 _).trans_ne (pow_ne_zero _ h2), fun ε ε0 => (h3 _ (lt_min ε0 one_pos)).imp fun K b =>
    ⟨b.1, b.2.1, fun y v w _ => b.2.2 y v (IsMvpolyPolyCoeffNeZeroPred e0.ne' ε0 (by positivity) (norm_nonneg _) ?_) (artin_galois_exists_lem_382 B v)⟩⟩
  obtain ⟨c, -, c1⟩ := IsMatrixLinearLePred76 (artin_galois_exists_lem_382 B v)
  rw [← norm_pow (eval _ _), ← MatrixLinearNs1458, pow_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ j) ε0.le) w
  exact (pow_le_pow_left₀ (norm_nonneg _) c1 _).trans (le_of_eq_of_le (by simp)
    (norm_le_pi_norm (fun I : Fin (e + 1) → κ => ∏ l, θ y (I l)) fun _ => c))
theorem tensorPower (B : MvpolyPolyDerivStruct34 D M Λ k θ) {x} (u : x ∈ D.X) : ∃ j, 0 < j ∧ ∀ n J, 0 < n → J = j * n → ∃ h : MvPolynomial κ ℂ,
    h.IsHomogeneous J ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X, ε * ‖θ y‖ ^ J ≤ ‖eval (θ y) h‖ → y ∈ abelian_heights_le_lem_94 Λ K := by
  obtain ⟨j, h, ideal_zmod_eventually_lem, h1, h2, h3⟩ := B.matrix_linear_prop_lem_1924 x u
  refine ⟨j, ideal_zmod_eventually_lem, ?_⟩
  rintro n _ n0 rfl
  exact ⟨h ^ n, h1.pow n, (map_pow _ h n).trans_ne (pow_ne_zero n h2), fun ε ε0 => (h3 _ (lt_min ε0 one_pos)).imp fun K b =>
    ⟨b.1, b.2.1, fun y v w => b.2.2 y v (IsMvpolyPolyCoeffNeZeroPred n0.ne' ε0 (by positivity) (norm_nonneg _)
      (by rwa [map_pow, norm_pow, pow_mul] at w)) (artin_galois_exists_lem_382 B v)⟩⟩

def MatrixLinearNs342 (E D : PolynomialRingsNs280) (p : Fin D.n → Fin E.n) : Prop :=
  ∀ z ∈ E.X, (fun i => z (p i)) ∈ D.X ∧ (fun i => E.co E.y₀ z (p i)) = D.co D.y₀ fun i => z (p i)
theorem MatrixLinearNs342.finrankDef_12 {p} (h : MatrixLinearNs342 E D p) {f} (a : f ∈ D.IsNormAbsExistsPred8) : (fun z => f fun i => z (p i)) ∈ finrankDef_12 E :=
  let ⟨⟨φ, a1, a2⟩, C, k, a3⟩ := a
  ⟨⟨fun ξ => φ fun i => ξ (p i), a1.comp (differentiable_pi.2 fun i => differentiable_apply (p i)).differentiableOn
    (forall_mem_image.2 fun z u => ⟨_, (h z u).1, (h z u).2.symm⟩), fun z u => (a2 _ (h z u).1).trans
      (congrArg φ (h z u).2.symm)⟩, |C|, k, fun z u => (a3 _ (h z u).1).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i =>
      norm_le_pi_norm z (p i))) k) (by positivity) (abs_nonneg C))⟩
theorem MatrixLinearNs342.core_arithmetic_eq_lem_19028 {p} (h : MatrixLinearNs342 E D p) (B : MvpolyPolyDerivStruct34 D M Λ k θ) {z} (a : E.ArtinGaloisNs2220 z) {s : ℂ} (hd : ∀ i,
    deriv (fun t => θ (fun i => z t (p i)) i) 0 = s * θ (fun i => z 0 (p i)) i) (i) :
    deriv (fun t => E.co E.y₀ (z t) (p i)) 0 = 0 := by
  have e := fun i t u => congrFun (h _ (a.2.1 t u)).2 i
  by_cases c : ∃ t ∈ ball (0 : ℂ) 1, (fun i => z t (p i)) ≠ fun i => z 0 (p i)
  · exact (EventuallyEq.deriv_eq (mem_of_superset (ball_mem_nhds 0 one_pos) (e i))).trans (B.core_arithmetic_eq_lem_19028 (fun t i => z t (p i))
      ⟨fun j => (a.1 (p j)).congr fun t u => (e j t u).symm, fun t u => (h _ (a.2.1 t u)).1, c⟩ s hd i)
  · exact (EventuallyEq.deriv_eq (mem_of_superset (ball_mem_nhds 0 one_pos) fun t u => (e i t u).trans
      (congrArg (D.co D.y₀ · i) (by_contra fun n => c ⟨t, u, n⟩)))).trans (deriv_const 0 (D.co D.y₀ (fun i => z 0 (p i)) i))

variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem matrix_linear_eq_lem_8066 {R : Type} (x : IsPolynomialRingsEqPred490 D.n R) (x' : IsPolynomialRingsEqPred490 D'.n R) : (fun i => card_abs_prod_le_lem e x x' (e (.inl i))) = x :=
  _root_.funext fun i => by simp [card_abs_prod_le_lem]
theorem matrix_linear_exists_lem_1056 {R : Type} (x : IsPolynomialRingsEqPred490 D.n R) (x' : IsPolynomialRingsEqPred490 D'.n R) : (fun i => card_abs_prod_le_lem e x x' (e (.inr i))) = x' :=
  _root_.funext fun i => by simp [card_abs_prod_le_lem]
theorem polynomial_rings_exists_lem_608 (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) (z : IsPolynomialRingsEqPred490 E.n ℝ) : ∃ x x', z = card_abs_prod_le_lem e x x' :=
  ⟨fun i => z (e (.inl i)), fun i => z (e (.inr i)), _root_.funext (e.surjective.forall.2 (Sum.rec (fun i => by simp [card_abs_prod_le_lem])
    fun i => by simp [card_abs_prod_le_lem]))⟩
omit [Fintype κ] [Fintype κ'] in
theorem polynomial_rings_eq_lem_6248 (x x') : artin_galois_exists_lem_240 e θ θ' (card_abs_prod_le_lem e x x') = fun p => θ x p.1 * θ' x' p.2 := _root_.funext fun p => by
  rw [artin_galois_exists_lem_240, matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056]
theorem matrix_eq_lem_2328 (R : Type) [CommRing R] (A : CoreArithmeticNs1920 D.n ℤ) (B : CoreArithmeticNs1920 D'.n ℤ) :
    (matrixLinearDef_486 e A B).map (Int.cast : ℤ → R) = matrixLinearDef_486 e (A.map Int.cast) (B.map Int.cast) := by
  simp [matrixLinearDef_486, submatrix_map, fromBlocks_map, ← submatrix_map, Matrix.map_zero _ Int.cast_zero]
theorem matrix_linear_eq_lem_1796 {γ : matrixLinearDef_768 E.n} {a : matrixLinearDef_768 D.n} {b : matrixLinearDef_768 D'.n} (h : γ.1 = matrixLinearDef_486 e a.1 b.1) (x x') :
    arithmeticAction γ (card_abs_prod_le_lem e x x') = card_abs_prod_le_lem e (arithmeticAction a x) (arithmeticAction b x') := by
  rw [arithmeticAction, h, matrix_eq_lem_2328, matrixLinearDef_486, reindex_apply, submatrix_mulVec_equiv, fromBlocks_mulVec]
  exact congrArg (· ∘ e.symm) (congrArg₂ Sum.elim
    ((congrArg₂ (· + ·) (congrArg _ (matrix_linear_eq_lem_8066 x x')) (zero_mulVec _)).trans (add_zero _))
    ((congrArg₂ (· + ·) (zero_mulVec _) (congrArg _ (matrix_linear_exists_lem_1056 x x'))).trans (zero_add _)))
theorem idealSumDef (lp : IsMatrixLinearIffPred88) (p : MatrixLinearStruct24 e) : (MatrixLinearNs342 E D fun i => e (.inl i)) ∧ MatrixLinearNs342 E D' fun i => e (.inr i) := by
  refine ⟨fun z u => ?_, fun z u => ?_⟩ <;> obtain ⟨x, x', rfl⟩ := polynomial_rings_exists_lem_608 e z <;> obtain ⟨a, b⟩ := (p.2.1 x x').1 u <;>
    simp only [((lp D D' E e p).2.2 x a x' b).1, matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056, a, b, and_self]
theorem combinatorics_graph_eq_lem_20 (lp : IsMatrixLinearIffPred88) (p : MatrixLinearStruct24 e) (abelian_heights_eq_lem_2914 : 3 ∣ M) (f : IsNcardAbsEqZeroPred D M Λ) (f' : IsNcardAbsEqZeroPred D' M Λ') : ∃ G, IsNcardAbsEqZeroPred E M G ∧
    ∀ γ, γ ∈ G ↔ ∃ a ∈ Λ, ∃ b ∈ Λ', γ.1 = matrixLinearDef_486 e a.1 b.1 := by
  obtain ⟨l, c, -⟩ := lp D D' E e p
  choose g hg using c
  let φ : D.core_arithmetic_eq_of_matrix_lem_476 M × D'.core_arithmetic_eq_of_matrix_lem_476 M →* E.core_arithmetic_eq_of_matrix_lem_476 M := MonoidHom.mk' (fun q => ⟨g q.1 q.2, (l M _ abelian_heights_eq_lem_2914).2 ⟨_, q.1.2, _, q.2.2, hg _ _⟩⟩)
    fun q q' => Subtype.ext (Units.ext (by simp [hg, matrixLinearDef_486, submatrix_mul_equiv, fromBlocks_multiply]))
  have s : Function.Surjective φ := fun γ => by
    obtain ⟨a, a1, b, mvpoly_poly_eq_lem_1986, h⟩ := (l M γ.1 abelian_heights_eq_lem_2914).1 γ.2
    exact ⟨(⟨a, a1⟩, ⟨b, mvpoly_poly_eq_lem_1986⟩), Subtype.ext (Units.ext ((hg a b).trans h.symm))⟩
  have : (((Λ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 M)).prod (Λ'.subgroupOf (D'.core_arithmetic_eq_of_matrix_lem_476 M))).map φ).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero (by
      rw [Subgroup.index_prod]
      exact mul_ne_zero f.2.index_ne_zero f'.2.index_ne_zero) (Subgroup.index_map_dvd _ s)⟩
  refine ⟨(((Λ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 M)).prod (Λ'.subgroupOf (D'.core_arithmetic_eq_of_matrix_lem_476 M))).map φ).map (E.core_arithmetic_eq_of_matrix_lem_476 M).subtype,
    ⟨Subgroup.map_subtype_le _, Subgroup.finiteIndex_of_le (Subgroup.le_comap_map _ _)⟩, fun γ => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨q, u, rfl⟩, rfl⟩
    exact ⟨_, u.1, _, u.2, hg _ _⟩
  · rintro ⟨a, a1, b, mvpoly_poly_eq_lem_1986, h⟩
    exact ⟨_, ⟨(⟨a, f.1 a1⟩, ⟨b, f'.1 mvpoly_poly_eq_lem_1986⟩), ⟨a1, mvpoly_poly_eq_lem_1986⟩, rfl⟩, Units.ext ((hg a b).trans h.symm)⟩
theorem polynomial_rings_mem_lem_326 (lp : IsMatrixLinearIffPred88) (p : MatrixLinearStruct24 e) {G} (l : ∀ γ, γ ∈ G ↔ ∃ a ∈ Λ, ∃ b ∈ Λ', γ.1 = matrixLinearDef_486 e a.1 b.1) {S S' T x x'}
    (a : x ∈ abelian_heights_le_lem_94 Λ S) (b : x' ∈ abelian_heights_le_lem_94 Λ' S') (h : ∀ y ∈ S, ∀ y' ∈ S', card_abs_prod_le_lem e y y' ∈ T) : card_abs_prod_le_lem e x x' ∈ abelian_heights_le_lem_94 G T := by
  obtain ⟨α, a1, y, a2, rfl⟩ := a
  obtain ⟨β, mvpoly_poly_eq_lem_1986, y', polynomial_rings_eq_lem_4406, rfl⟩ := b
  obtain ⟨γ, g⟩ := (lp D D' E e p).2.1 α β
  exact ⟨γ, (l γ).2 ⟨α, a1, β, mvpoly_poly_eq_lem_1986, g⟩, _, h y a2 y' polynomial_rings_eq_lem_4406, (matrix_linear_eq_lem_1796 g y y').symm⟩
theorem sumDef_8 (lp : IsMatrixLinearIffPred88) (p : MatrixLinearStruct24 e) (B : MvpolyPolyDerivStruct34 D M Λ k θ) (B' : MvpolyPolyDerivStruct34 D' M Λ' k θ') :
    ∃ G, MvpolyPolyDerivStruct34 E M G k (artin_galois_exists_lem_240 e θ θ') := by
  obtain ⟨linear_recurrence_eq_lem_476, m0, abelian_heights_eq_lem_2914, mm, polynomial_rings_iff_lem_218⟩ := B.polynomial_rings_iff_lem_218
  have h_step_hyp_38630 := B'.polynomial_rings_iff_lem_218.2.2.2.2
  obtain ⟨G, g1, g2⟩ := combinatorics_graph_eq_lem_20 lp p abelian_heights_eq_lem_2914 mm B'.polynomial_rings_iff_lem_218.2.2.2.1
  obtain ⟨p1, p2⟩ := idealSumDef lp p
  have all : ∀ {Q : IsPolynomialRingsEqPred490 E.n ℝ → Prop}, (∀ x ∈ D.X, ∀ x' ∈ D'.X, Q (card_abs_prod_le_lem e x x')) → ∀ z ∈ E.X, Q z := fun h z u => by
    obtain ⟨x, x', rfl⟩ := polynomial_rings_exists_lem_608 e z
    exact h x ((p.2.1 x x').1 u).1 x' ((p.2.1 x x').1 u).2
  refine ⟨G, ⟨linear_recurrence_eq_lem_476, m0, abelian_heights_eq_lem_2914, g1, fun I => ⟨mul_mem (p1.finrankDef_12 (polynomial_rings_iff_lem_218 I.1).1) (p2.finrankDef_12 (h_step_hyp_38630 I.2).1), fun γ g => all fun x u x' u' => ?_⟩⟩,
    all fun x u x' u' => all fun y v y' v' ⟨s, s0, h⟩ => ?_, fun z a s h => ?_, all fun x u x' u' => ?_⟩
  · obtain ⟨a, a1, b, mvpoly_poly_eq_lem_1986, g⟩ := (g2 γ).1 g
    have l : θ (arithmeticAction a x) I.1 = _ * θ x I.1 := (polynomial_rings_iff_lem_218 I.1).2 a a1 x u
    have l' : θ' (arithmeticAction b x') I.2 = _ * θ' x' I.2 := (h_step_hyp_38630 I.2).2 b mvpoly_poly_eq_lem_1986 x' u'
    simp only [matrix_linear_eq_lem_1796 g, polynomial_rings_eq_lem_6248, CombinatoricsGraphNs1064.IsAbsPropPred2, g, matrix_eq_lem_2328, ((lp D D' E e p).2.2 x u x' u').2, l, l']
    ring
  · rw [polynomial_rings_eq_lem_6248, polynomial_rings_eq_lem_6248] at h
    obtain ⟨c, c0, -⟩ := IsMatrixLinearLePred76 (artin_galois_exists_lem_382 B u)
    obtain ⟨c', h_ne_zero_hyp_170, -⟩ := IsMatrixLinearLePred76 (artin_galois_exists_lem_382 B' u')
    exact polynomial_rings_mem_lem_326 lp p (fun γ => (lp D D' E e p).1 M γ abelian_heights_eq_lem_2914) (B.sep x u y v (matrix_linear_eq_of_matrix_lem_4 (g' := θ' y' c') (artin_galois_exists_lem_382 B u) h_ne_zero_hyp_170 s0 fun i =>
      congrFun h (i, c'))) (B'.sep x' u' y' v'
      (matrix_linear_eq_of_matrix_lem_4 (artin_galois_exists_lem_382 B' u') c0 s0 fun i => (mul_comm _ (θ y c)).trans ((congrFun h (c, i)).trans (congrArg (s * ·) (mul_comm _ _)))))
      fun _ a _ b => congrArg₂ (card_abs_prod_le_lem e) a b
  · have o := a.2.1 0 (mem_ball_self one_pos)
    obtain ⟨c, c0, -⟩ := IsMatrixLinearLePred76 (artin_galois_exists_lem_382 B (p1 _ o).1)
    obtain ⟨c', h_ne_zero_hyp_170, -⟩ := IsMatrixLinearLePred76 (artin_galois_exists_lem_382 B' (p2 _ o).1)
    have d := fun i => diff_eq_lem_12 a (p1.finrankDef_12 (polynomial_rings_iff_lem_218 i).1).1
    have d' := fun i => diff_eq_lem_12 a (p2.finrankDef_12 (h_step_hyp_38630 i).1).1
    exact e.surjective.forall.2 (Sum.rec (p1.core_arithmetic_eq_lem_19028 B a (mvpoly_poly_ne_zero_lem_320 _ d (d' c') h_ne_zero_hyp_170 fun i => h (i, c')))
      (p2.core_arithmetic_eq_lem_19028 B' a (mvpoly_poly_ne_zero_lem_320 _ d' (d c) c0 fun i => by simpa only [artin_galois_exists_lem_240, mul_comm (θ _ c)] using h (c, i))))
  obtain ⟨j, ideal_zmod_eventually_lem, f⟩ := tensorPower B u
  obtain ⟨j', h_step_hyp_140, f'⟩ := tensorPower B' u'
  obtain ⟨h, h1, h2, h3⟩ := f j' _ h_step_hyp_140 rfl
  obtain ⟨h', h_eq_hyp_8490, h2', h_eq_hyp_9622⟩ := f' j _ ideal_zmod_eventually_lem (mul_comm j j')
  obtain ⟨ι, _, c, a, n⟩ := sum_exists_of_lin_indep_lem h1
  obtain ⟨ι', _, c', a', n'⟩ := sum_exists_of_lin_indep_lem h_eq_hyp_8490
  obtain ⟨H, H1, H2⟩ := abs_eq_lem_1284 (fun I : ι × ι' => c I.1 * c' I.2) fun I l => (a I.1 l, a' I.2 l)
  have MatrixLinearNs1458 : ∀ y y', eval (artin_galois_exists_lem_240 e θ θ' (card_abs_prod_le_lem e y y')) H = eval (θ y) h * eval (θ' y') h' := fun y y' => by
    rw [H2, n, n', Fintype.sum_mul_sum, Fintype.sum_prod_type, polynomial_rings_eq_lem_6248]
    simp only [Finset.prod_mul_distrib, mul_mul_mul_comm (c _)]
  obtain ⟨C, C0, hC⟩ := core_arithmetic_lt_lem_330 h1
  obtain ⟨C', C0', hC'⟩ := core_arithmetic_lt_lem_330 h_eq_hyp_8490
  refine ⟨_, H, mul_pos ideal_zmod_eventually_lem h_step_hyp_140, H1, (MatrixLinearNs1458 x x').trans_ne (mul_ne_zero h2 h2'), fun ε ε0 => ?_⟩
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := h3 _ (div_pos ε0 C0')
  obtain ⟨K', k1', matrix_linear_eq_lem_1882, h_step_hyp_49152⟩ := h_eq_hyp_9622 _ (div_pos ε0 C0)
  refine ⟨(fun q => card_abs_prod_le_lem e q.1 q.2) '' K ×ˢ K', forall_mem_image.2 fun q v => (p.2.1 _ _).2 ⟨linear_recurrence_eq_lem_486 v.1, k1' v.2⟩,
    (linear_recurrence_eq_lem_500.prod matrix_linear_eq_lem_1882).image (continuous_pi (e.surjective.forall.2 (Sum.rec (fun i => by simp only [congrFun (matrix_linear_eq_lem_8066 _ _)]; fun_prop)
      fun i => by simp only [congrFun (matrix_linear_exists_lem_1056 _ _)]; fun_prop))), all fun y v y' v' w _ => ?_⟩
  obtain ⟨i, -, core_arithmetic_le_lem_4728⟩ := IsMatrixLinearLePred76 (artin_galois_exists_lem_382 B v)
  obtain ⟨i', -, h_eq_hyp_3084⟩ := IsMatrixLinearLePred76 (artin_galois_exists_lem_382 B' v')
  have w' : ε * (‖θ y‖ ^ (j * j') * ‖θ' y'‖ ^ (j * j')) ≤ ‖eval (θ y) h‖ * ‖eval (θ' y') h'‖ := by
    rw [← norm_mul, ← MatrixLinearNs1458, ← mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) ε0.le) w
    rw [polynomial_rings_eq_lem_6248]
    exact (mul_le_mul core_arithmetic_le_lem_4728 h_eq_hyp_3084 (norm_nonneg _) (norm_nonneg _)).trans ((norm_mul _ _).ge.trans
      (norm_le_pi_norm (fun p : κ × κ' => θ y p.1 * θ' y' p.2) (i, i')))
  exact polynomial_rings_mem_lem_326 lp p g2 (linear_recurrence_eq_lem_320 y v (val_iff_lem_160 C0' (pow_pos (norm_pos_iff.2 (artin_galois_exists_lem_382 B' v')) _) (norm_nonneg _) w' (hC' _)))
    (h_step_hyp_49152 y' v' (val_iff_lem_160 C0 (pow_pos (norm_pos_iff.2 (artin_galois_exists_lem_382 B v)) _) (norm_nonneg _)
      (by rwa [mul_comm (_ ^ _), mul_comm ‖_‖] at w') (hC _))) fun a s b t => ⟨(a, b), ⟨s, t⟩, rfl⟩
theorem mvpolyPolySumDef_2 (lp : IsMatrixLinearIffPred88) : IsProdExistsPred6 := fun _ _ _ _ p _ _ _ k k' _ _ _ _ _ _ B B' =>
  sumDef_8 lp p (prodDef_104 B B'.polynomial_rings_iff_lem_218.1) (mul_comm k' k ▸ prodDef_104 B' B.polynomial_rings_iff_lem_218.1 :)

end PureShimura.MatrixLinearNs806.PolynomialRingsNs860
