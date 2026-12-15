import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K.P
open MvPolynomial Finset PolynomialRingsNs274 Complex
attribute [local irreducible] tensorPower

section
variable {K α β γ ι : Type} [Field K] [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] [MatrixLinearNs44 K γ] {R R' : ℕ} {f : α → β} {T : CoreArithmeticNs1748 K} {t : Finset ι}
theorem mono (h : MatrixLinearNs2040 K R f) (l : R ≤ R') : MatrixLinearNs2040 K R' f := fun j => (h j).imp fun _ k => ⟨polynomial_rings_eq_lem_1320 k.1 l, k.2⟩
theorem matrix_linear_eq_lem_4676 {w w'} {a a' : α} (h : Eqv T R' w a w' a') (l : R ≤ R') : Eqv T R w a w' a' :=
  fun P Q p q => h P Q (polynomial_rings_eq_lem_1320 p l) (polynomial_rings_eq_lem_1320 q l)
theorem matrix_linear_le_lem_556 {w w'} {a a' : α} (h : Eqv T R w a w' a') : Eqv T R w' a' w a := fun P Q p q => (h P Q p q).symm
theorem matrix_linear_eq_lem_5486 {S : T.W → α → Prop} (h : IsArtinGaloisEqPred256 T R S) (l : R ≤ R') : IsArtinGaloisEqPred256 T R' S := fun _ _ _ _ e => h _ _ _ _ (matrix_linear_eq_lem_4676 e l)
theorem co (h : MatrixLinearNs2040 K R f) (j) : MatrixLinearNs2040 K R fun a => MatrixLinearNs44.e (K := K) (f a) j := fun _ => h j
theorem matrix_linear_le_lem_2000 (h : ∀ j, MatrixLinearNs2040 K R fun a => MatrixLinearNs44.e (K := K) (f a) j) : MatrixLinearNs2040 K R f := fun j => h j ()
theorem matrix_linear_eq_lem_5714 (l : 1 ≤ R) : MatrixLinearNs2040 K R fun a : α => a := fun j => ⟨X j, mvpoly_poly_eq_lem_2430 l j, fun _ => (eval_X _).symm⟩
theorem IsAbelianHeightsLePred24 {b : β} (h : IsArtinGaloisEqPred1018 K R b) : MatrixLinearNs2040 K R fun _ : α => b := fun j => ⟨C _, mvpoly_poly_le_lem_318 (h j), fun _ => (eval_C _).symm⟩
theorem rel {f g : α → K} (h : MatrixLinearNs2040 K R f) (k : MatrixLinearNs2040 K R g) : IsArtinGaloisEqPred256 T R fun w a => T.r w (f a) (g a) := fun w a w' a' e r => by
  obtain ⟨⟨P, p, h⟩, Q, q, k⟩ := h (), k ()
  exact (congrArg₂ _ (h a') (k a')).mpr ((e P Q p q).1 ((congrArg₂ _ (h a) (k a)).mp r))
theorem core_arithmetic_prop_lem_8 {f : ι → α → K} (c : t.card ≤ R) (h : ∀ i ∈ t, MatrixLinearNs2040 K R (f i)) : MatrixLinearNs2040 K (tensorPower^[4] R) fun a => ∑ i ∈ t, f i a := fun _ => by
  choose! P p e using fun i m => h i m ()
  exact ⟨_, mvpoly_poly_card_le_lem_42 c p, fun a => (sum_congr rfl fun i m => e i m a).trans (map_sum (eval _) _ _).symm⟩
variable (n : diff_deriv_eq_lem K α ≤ R)
include n
theorem sum_prod_mem_of_mvpoly_poly_lem {f : ι → α → K} (c : t.card ≤ R) (h : ∀ i ∈ t, MatrixLinearNs2040 K R (f i)) : MatrixLinearNs2040 K (tensorPower^[8] R) fun a => ∏ i ∈ t, f i a := fun _ => by
  choose! P p e using fun i m => h i m ()
  exact ⟨_, card_prod_mem_lem_46 n c p, fun a => (prod_congr rfl fun i m => e i m a).trans (map_prod (eval _) _ _).symm⟩
variable (n' : diff_deriv_eq_lem K β ≤ R) (l : 2 ≤ R) (h : MatrixLinearNs2040 K R f)
include n' l h
theorem polynomial_rings_eq_lem_4 : ∃ φ : MvPolynomial (MatrixLinearNs44.ι K β) K → MvPolynomial (MatrixLinearNs44.ι K α) K, ∀ P, (PolynomialRingsNs8 R P → PolynomialRingsNs8 (tensorPower^[28] R) (φ P)) ∧
    ∀ a, ev (f a) P = ev a (φ P) := by
  choose P p e using h
  exact ⟨bind₁ P, fun Q => ⟨polynomial_rings_prop_of_mvpoly_poly_lem_34 n n' l p, fun a => (congrArg (eval · Q) (_root_.funext (e · a))).trans (eval₂Hom_bind₁ _ _ _ _).symm⟩⟩
theorem comp {g : β → γ} (k : MatrixLinearNs2040 K R g) : MatrixLinearNs2040 K (tensorPower^[28] R) fun a => g (f a) := fun j =>
  let ⟨_, u⟩ := polynomial_rings_eq_lem_4 n n' l h; let ⟨P, p, e⟩ := k j; ⟨_, (u P).1 p, fun a => (e _).trans ((u P).2 a)⟩
theorem matrix_linear_eq_lem_5214 {S : T.W → β → Prop} (k : IsArtinGaloisEqPred256 T R S) : IsArtinGaloisEqPred256 T (tensorPower^[28] R) fun w a => S w (f a) := fun w a w' a' e =>
  let ⟨_, u⟩ := polynomial_rings_eq_lem_4 n n' l h
  k _ _ _ _ fun P Q p q => by simpa only [(u _).2] using e _ _ ((u P).1 p) ((u Q).1 q)
end
theorem IsCoreArithmeticEqPred2 {R : ℕ} (b : ContainsSpecialLinear R) {k : ℕ} (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem matrix_linear_eq_of_mvpoly_poly_lem_274 (K : Type) [Field K] : IsMvpolyPolyDerivIffPred2 K := fun α β _ _ _ b n n' => ⟨matrix_linear_eq_lem_5714 (IsCoreArithmeticEqPred2 b), fun j => matrix_linear_eq_lem_5714 (K := K) (α := α × β) (IsCoreArithmeticEqPred2 b) (Sum.inl j),
  fun j => matrix_linear_eq_lem_5714 (K := K) (α := α × β) (IsCoreArithmeticEqPred2 b) (Sum.inr j),
  fun _ => IsAbelianHeightsLePred24, fun _ _ _ _ h k => mono (comp n n' (IsCoreArithmeticEqPred2 b) h k) (mvpoly_poly_le_lem_174 b), fun _ _ _ c h => ⟨mono (core_arithmetic_prop_lem_8 c h) (mvpoly_poly_le_lem_174 b),
    mono (sum_prod_mem_of_mvpoly_poly_lem n c h) (mvpoly_poly_le_lem_174 b)⟩, fun _ _ _ h k => matrix_linear_eq_lem_5486 (matrix_linear_eq_lem_5214 n n' (IsCoreArithmeticEqPred2 b) h k) (mvpoly_poly_le_lem_174 b)⟩

theorem coeff_ne_zero_lem_18 {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) {R : ℕ} {z : K} (h : PolynomialRingsNs410 R z) : PolynomialRingsNs410 R (φ z) :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).trans (by rw [k.2.2.2, map_zero])⟩
theorem polynomial_rings_eq_of_coeff_lem_18 {K L : Type} [Field K] [CommRing L] [Nontrivial L] (φ : K →+* L) {R : ℕ} {z : K} (h : PolynomialRingsNs410 R (φ z)) : PolynomialRingsNs410 R z :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (map_eq_zero φ).1 ((Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).symm.trans k.2.2.2)⟩
theorem poly_coeff_eq_zero_lem_24 {K : Type} [CommRing K] {R : ℕ} {z : K} (b : ContainsSpecialLinear R) (c : ℕ) (l : c ≤ 16) (h : c * z ^ 4 = 1) : PolynomialRingsNs410 R z := by
  have k : ∀ i, (Polynomial.monomial 4 (c : ℤ) - 1).coeff i = (if 4 = i then (c : ℤ) else 0) - if i = 0 then 1 else 0 := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_monomial, Polynomial.coeff_one]
  have := IsCoreArithmeticEqPred2 b (k := 20)
  refine ⟨Polynomial.monomial 4 (c : ℤ) - 1, fun e => by simpa [e] using k 0, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i u => by
    rw [k, if_neg (by omega), if_neg (by omega), sub_zero], fun i => ?_, by simp [Polynomial.aeval_monomial, h]⟩
  rw [k, abs_le]
  split_ifs <;> omega
section
variable {α ι : Type} [MatrixLinearNs44 ℝ α] {R : ℕ} (b : ContainsSpecialLinear R)
include b
theorem matrix_linear_eq_lem_12432 {z : ℂ} (h : PolynomialRingsNs410 R z) : IsArtinGaloisEqPred1018 ℝ (tensorPower^[8] R) z := fun j => by
  have k : ∀ c : ℂ, 16 * c ^ 4 = 1 → PolynomialRingsNs410 (tensorPower^[8] R) (z * c + starRingEnd ℂ (z * c)) := fun c u =>
    have := card_sum_le_lem_134 h (poly_coeff_eq_zero_lem_24 b 16 le_rfl u) (IsCoreArithmeticEqPred2 b)
    polynomial_rings_le_lem_932 this (coeff_ne_zero_lem_18 _ this) ((IsCoreArithmeticEqPred2 b).trans (polynomial_rings_le_lem_384 4 R))
  refine polynomial_rings_eq_of_coeff_lem_18 ofRealHom ?_
  fin_cases j
  · convert k (1 / 2) (by norm_num) using 1
    rw [add_conj]; exact congrArg ofReal (show z.re = _ by simp; ring)
  · convert k (-I / 2) (by rw [div_pow, neg_pow, I_pow_four]; norm_num) using 1
    rw [add_conj]; exact congrArg ofReal (show z.im = _ by simp; ring)
theorem supp_sum_mem_of_mvpoly_poly_lem_10 {P : MvPolynomial (MatrixLinearNs44.ι ℝ α) ℂ} (h : PolynomialRingsNs8 R P) : MatrixLinearNs2040 ℝ (tensorPower^[8] R) fun a : α => eval (fun i => (MatrixLinearNs44.e (K := ℝ) a i : ℂ)) P := fun j => by
  classical
  refine ⟨∑ m ∈ P.support, monomial m (MatrixLinearNs44.e (K := ℝ) (P.coeff m) j), ⟨(totalDegree_finsetSum_le fun m u => (totalDegree_monomial_le _ _).trans
    ((le_totalDegree u).trans h.1)).trans (polynomial_rings_le_lem_384 _ _), fun m => ?_⟩, fun a => ?_⟩
  · simp only [coeff_sum, coeff_monomial, sum_ite_eq']
    split_ifs
    exacts [matrix_linear_eq_lem_12432 b (h.2 m) j, polynomial_rings_le_lem_102 ((IsCoreArithmeticEqPred2 b).trans (polynomial_rings_le_lem_384 _ _))]
  · simp only [ev, map_sum, eval_monomial]
    rw [eval_eq]
    simp only [← ofReal_pow, ← ofReal_prod]
    fin_cases j
    exacts [(re_sum _ _).trans (sum_congr rfl fun _ _ => re_mul_ofReal _ _), (im_sum _ _).trans (sum_congr rfl fun _ _ => im_mul_ofReal _ _)]
variable (n : diff_deriv_eq_lem ℝ α ≤ R)
include n
theorem toC {f : α → ℂ} (h : MatrixLinearNs2040 ℝ R f) : ∃ P, PolynomialRingsNs8 (tensorPower^[12] R) P ∧ ∀ a, f a = eval (fun i => (MatrixLinearNs44.e (K := ℝ) a i : ℂ)) P := by
  choose P p e using h
  have k : ∀ j, PolynomialRingsNs8 R (map ofRealHom (P j)) := fun j => ⟨(Finset.sup_mono (support_map_subset _ _)).trans (p j).1, fun m =>
    (coeff_map ofRealHom _ m).symm ▸ coeff_ne_zero_lem_18 _ ((p j).2 m)⟩
  refine ⟨∑ j : Fin 2, map ofRealHom (P j) * C (I ^ j.1), mvpoly_poly_card_le_lem_42 (R := tensorPower^[8] R) ((IsCoreArithmeticEqPred2 b (k := 2)).trans (polynomial_rings_le_lem_384 8 R)) fun j _ => polynomial_rings_eq_lem_1784 n (k j)
    (mvpoly_poly_le_lem_318 (poly_coeff_eq_zero_lem_24 b 1 (by omega) (by rw [← pow_mul, mul_comm j.1, pow_mul]; simp))) (IsCoreArithmeticEqPred2 b), fun a => ?_⟩
  have u : ∀ j, eval (fun i => (MatrixLinearNs44.e (K := ℝ) a i : ℂ)) (map ofRealHom (P j)) = (MatrixLinearNs44.e (K := ℝ) (f a) j : ℂ) := fun j => by
    rw [e, eval_map]; exact (eval₂_comp ofRealHom _ _).symm
  rw [Fin.sum_univ_two, map_add, map_mul, map_mul, u, u, eval_C, eval_C]
  exact (re_add_im (f a)).symm.trans (congrArg₂ _ (mul_one _).symm (congrArg _ (pow_one _).symm))
theorem prod_mem_of_card_lem_14 {t : Finset ι} {f : ι → α → ℂ} (c : t.card ≤ R) (h : ∀ i ∈ t, MatrixLinearNs2040 ℝ R (f i)) :
    MatrixLinearNs2040 ℝ (tensorPower^[28] R) fun a => ∏ i ∈ t, f i a := by
  choose! P p e using fun i m => toC b n (h i m)
  simpa only [map_prod, ← Function.iterate_add_apply, fun a => prod_congr rfl fun i m => e i m a] using
    supp_sum_mem_of_mvpoly_poly_lem_10 (b.trans ((polynomial_rings_le_lem_384 12 R).trans (polynomial_rings_le_lem_384 8 _))) (card_prod_mem_lem_46 (n.trans (polynomial_rings_le_lem_384 12 R)) (c.trans (polynomial_rings_le_lem_384 12 R)) p)
end
class CoreArithmeticNs3844 (α : Type) [MatrixLinearNs44 ℂ α] [MatrixLinearNs44 ℝ α] : Prop where
  a : ∀ j b, ∃ j', ∀ x : α, MatrixLinearNs44.e (K := ℝ) (MatrixLinearNs44.e (K := ℂ) x j) b = MatrixLinearNs44.e (K := ℝ) x j'
  b : ∀ j', ∃ j b, ∀ x : α, MatrixLinearNs44.e (K := ℝ) (MatrixLinearNs44.e (K := ℂ) x j) b = MatrixLinearNs44.e (K := ℝ) x j'
section
variable {α β σ τ : Type} [MatrixLinearNs44 ℂ α] [MatrixLinearNs44 ℝ α] [u : CoreArithmeticNs3844 α] [Fintype σ] [Fintype τ] {R : ℕ}
instance : CoreArithmeticNs3844 ℂ := ⟨fun _ b => ⟨b, fun _ => rfl⟩, fun b => ⟨(), b, fun _ => rfl⟩⟩
instance : CoreArithmeticNs3844 Unit := ⟨(·.elim), (·.elim)⟩
instance [MatrixLinearNs44 ℂ β] [MatrixLinearNs44 ℝ β] [v : CoreArithmeticNs3844 β] : CoreArithmeticNs3844 (α × β) := ⟨Sum.rec (fun j b => (u.a j b).elim fun k e => ⟨.inl k, (e ·.1)⟩) fun j b => (v.a j b).elim fun k e => ⟨.inr k, (e ·.2)⟩,
  Sum.rec (fun k => let ⟨j, b, e⟩ := u.b k; ⟨.inl j, b, (e ·.1)⟩) fun k => let ⟨j, b, e⟩ := v.b k; ⟨.inr j, b, (e ·.2)⟩⟩
instance : CoreArithmeticNs3844 (σ → α) := ⟨fun j b => (u.a j.2 b).elim fun k e => ⟨(j.1, k), fun x => e (x j.1)⟩,
  fun k => let ⟨j, b, e⟩ := u.b k.2; ⟨(k.1, j), b, fun x => e (x k.1)⟩⟩
instance : CoreArithmeticNs3844 (Matrix σ τ α) := inferInstanceAs (CoreArithmeticNs3844 (σ → τ → α))
variable (b : ContainsSpecialLinear R) (n' : diff_deriv_eq_lem ℂ α ≤ R) (n : diff_deriv_eq_lem ℝ α ≤ R)
include b n n'
theorem matrix_linear_eq_of_mvpoly_poly_lem_588 {P : MvPolynomial (MatrixLinearNs44.ι ℂ α) ℂ} (h : PolynomialRingsNs8 R P) : MatrixLinearNs2040 ℝ (tensorPower^[48] R) fun a : α => ev a P := by
  choose Q q e using fun j => toC b n (f := fun a : α => MatrixLinearNs44.e (K := ℂ) a j) fun c => (u.a j c).elim fun k e =>
    ⟨X k, mvpoly_poly_eq_lem_2430 (IsCoreArithmeticEqPred2 b) k, fun a => (e a).trans (eval_X _).symm⟩
  have l := polynomial_rings_le_lem_384 12 R
  exact (congrArg _ (_root_.funext fun a => (congrArg (eval · P) (_root_.funext (e · a))).trans (eval₂Hom_bind₁ _ _ _ _).symm)).mpr
    (supp_sum_mem_of_mvpoly_poly_lem_10 (b.trans (l.trans (polynomial_rings_le_lem_384 28 _))) (polynomial_rings_prop_of_mvpoly_poly_lem_34 (n.trans l) (n'.trans l) ((IsCoreArithmeticEqPred2 b).trans l) q (polynomial_rings_eq_lem_1320 h l)))
theorem sumDef [MatrixLinearNs44 ℂ β] [MatrixLinearNs44 ℝ β] [v : CoreArithmeticNs3844 β] {f : α → β} (h : MatrixLinearNs2040 ℂ R f) : MatrixLinearNs2040 ℝ (tensorPower^[48] R) f := fun k =>
  let ⟨j, c, e⟩ := v.b k; let ⟨_, p, q⟩ := h j
  (matrix_linear_eq_of_mvpoly_poly_lem_588 b n' n p c).imp fun _ r => ⟨r.1, fun a => ((e _).symm.trans (congrArg (MatrixLinearNs44.e (K := ℝ) · c) (q a))).trans (r.2 a)⟩
theorem matrix_linear_eq_lem_6014 {S : α → Prop} (h : IsArtinGaloisEqPred1512 R S) : MatrixLinearNs1698 (tensorPower^[48] R) S := fun _ a _ a' e => h () a () a' fun P Q p q => by
  have k : ∀ {a a' : α}, Eqv IsArtinGaloisLePred46 (tensorPower^[48] R) () a () a' → ev a P = ev a Q → ev a' P = ev a' Q := fun e r => (MatrixLinearNs44.e (K := ℝ)).injective
    (_root_.funext fun c => le_antisymm (rel (T := IsArtinGaloisLePred46) (co (matrix_linear_eq_of_mvpoly_poly_lem_588 b n' n p) c) (co (matrix_linear_eq_of_mvpoly_poly_lem_588 b n' n q) c) _ _ _ _ e (congrArg (MatrixLinearNs44.e · c) r).le)
      (rel (T := IsArtinGaloisLePred46) (co (matrix_linear_eq_of_mvpoly_poly_lem_588 b n' n q) c) (co (matrix_linear_eq_of_mvpoly_poly_lem_588 b n' n p) c) _ _ _ _ e (congrArg (MatrixLinearNs44.e · c) r).ge))
  exact ⟨k e, k (matrix_linear_le_lem_556 e)⟩
end
theorem matrix_linear_eq_lem_8682 {α : Type} [MatrixLinearNs44 ℂ α] {R : ℕ} (b : ContainsSpecialLinear R) (n' : diff_deriv_eq_lem ℂ α ≤ R) {S : α → Prop} (h : IsArtinGaloisEqPred1512 R S) : IsArtinGaloisEqPred1122 (tensorPower^[12] R) fun _ => S := fun O a O' a' e => h () a () a' fun P Q p q => by
  have l := polynomial_rings_le_lem_384 8 R
  have k : PolynomialRingsNs8 (tensorPower^[4] (tensorPower^[8] R)) (∑ i, cond i P (C ((-1 : ℤ) : ℂ) * Q)) := mvpoly_poly_card_le_lem_42 ((IsCoreArithmeticEqPred2 b (k := 2)).trans l)
    fun | true, _ => polynomial_rings_eq_lem_1320 p l | false, _ => polynomial_rings_eq_lem_1784 n' (mvpoly_poly_le_lem_318 (polynomial_rings_le_of_abs_lem_8 (by simpa using IsCoreArithmeticEqPred2 b (k := 1)) (IsCoreArithmeticEqPred2 b))) q (IsCoreArithmeticEqPred2 b)
  have := e _ _ k (mvpoly_poly_le_lem_318 (polynomial_rings_le_lem_102 ((IsCoreArithmeticEqPred2 b).trans (polynomial_rings_le_lem_384 12 R))))
  simpa [IsMvpolyPolyValNePred, artinGaloisDef_1422, ev, add_neg_eq_zero] using this
theorem artin_galois_eq_lem_6632 : CoreArithmeticNs2176 := fun σ _ R S b n h => by
  have n' : diff_deriv_eq_lem ℂ (σ → ℂ) ≤ R := (Fintype.card_prod σ Unit).trans_le (by simpa using n)
  refine ⟨matrix_linear_eq_lem_5486 (matrix_linear_eq_lem_6014 (b.trans (matrix_linear_exists_lem_1464 R)) (n'.trans (matrix_linear_exists_lem_1464 R)) ((Fintype.card_prod σ (Fin 2)).trans_le (tensor_liouville_le_lem_8 n (IsCoreArithmeticEqPred2 b (k := 2))))
    (matrix_linear_eq_lem_5486 h (matrix_linear_exists_lem_1464 R))) (mvpoly_poly_le_lem_174 (k := 49) b), matrix_linear_eq_lem_5486 (matrix_linear_eq_lem_8682 b n' h) (mvpoly_poly_le_lem_174 b), fun τ f x => h () x () _ fun P Q p q => ?_⟩
  have k : ∀ P, PolynomialRingsNs8 R P → ev (τ ∘ x) P = τ (ev x P) := fun P p => by
    simp only [ev, eval_eq, map_sum, map_mul, map_prod, map_pow, f _ (p.2 _)]; rfl
  rw [k P p, k Q q]
  exact τ.injective.eq_iff.symm
theorem matrix_linear_le_lem_576 (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k R
theorem matrix_det_exists_of_lin_indep_lem_2 (coeff_nat_deg_sum_iff_lem : IsPolynomialRingsEqPred660) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsEqPred330) : SubmoduleCardAbsStruct6 := fun σ _ R U b n h => by
  classical
  have n' : diff_deriv_eq_lem ℂ (σ → ℂ) ≤ R := (Fintype.card_prod σ Unit).trans_le (by simpa using n)
  have linear_recurrence_exists_of_matrix_lem_4 : MatrixLinearNs2040 ℂ R (Prod.snd : Unit × (σ → ℂ) → _) := fun j => matrix_linear_eq_lem_5714 (K := ℂ) (α := Unit × (σ → ℂ)) (IsCoreArithmeticEqPred2 b) (Sum.inr j)
  have core_arithmetic_eq_lem_4396 : ∀ i (c : ℤ), |c| ≤ 1 → IsArtinGaloisEqPred1512 (A 1 R) fun p : Unit × (σ → ℂ) => p.2 i = c := fun i c u => matrix_linear_eq_lem_5486 (rel (T := artinGaloisDef_1422) (co linear_recurrence_exists_of_matrix_lem_4 (i, ()))
    (IsAbelianHeightsLePred24 fun _ => polynomial_rings_le_of_abs_lem_8 (u.trans (by exact_mod_cast IsCoreArithmeticEqPred2 b (k := 1))) (IsCoreArithmeticEqPred2 b))) (matrix_linear_le_lem_576 1 R)
  refine le_antisymm (fun x m => ?_) (Submodule.span_le.2 fun _ k => k.1)
  induction hs : (univ.filter (x · ≠ 0)) using Finset.strongInduction generalizing x with | _ s ih
  obtain rfl | z := em (x = 0)
  · exact zero_mem _
  obtain ⟨i, z⟩ := Function.ne_iff.1 z
  obtain ⟨y, ⟨u, v, w⟩, r⟩ := (coeff_nat_deg_sum_iff_lem Unit (σ → ℂ) _ (b.trans (matrix_linear_le_lem_576 1 R)) (Nat.zero_le _) (n'.trans (matrix_linear_le_lem_576 1 R))
    (fun _ p => p.2 ∈ U ∧ p.2 i = (1 : ℤ) ∧ ∀ j, x j = 0 → p.2 j = (0 : ℤ)) (fun _ _ _ _ e k => ⟨matrix_linear_eq_lem_5486 (matrix_linear_eq_lem_5214
      ((Fintype.card_sum (α := Empty)).trans_le ((zero_add _).trans_le n')) n' (IsCoreArithmeticEqPred2 b) linear_recurrence_exists_of_matrix_lem_4 h) (mvpoly_poly_le_lem_174 b) _ _ _ _ e k.1,
      core_arithmetic_eq_lem_4396 i 1 le_rfl _ _ _ _ e k.2.1, fun j o => core_arithmetic_eq_lem_4396 j 0 zero_le_one _ _ _ _ e (k.2.2 j o)⟩) () () ((x i)⁻¹ • x)
        ⟨U.smul_mem _ m, by simpa using inv_mul_cancel₀ z, fun j o => by simp [o]⟩).1
  have l := (matrix_linear_le_lem_576 1 R).trans (matrix_linear_le_lem_576 2 _)
  rw [← sub_add_cancel x (x i • y)]
  refine add_mem (ih _ (hs ▸ (ssubset_iff_of_subset fun j o => ?_).2 ⟨i, by simpa using z, by simp [show y i = _ from v]⟩) _
    (sub_mem m (U.smul_mem _ u)) rfl) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, fun j => polynomial_rings_le_lem_1476
      (IsMvpolyPolyCoeffNeZeroPred.1 Unit _ _ (b.trans l) (Nat.zero_le _) (n'.trans l) () y (·.elim) r j) (matrix_linear_le_lem_576 1 _)⟩))
  exact mem_filter.2 ⟨mem_univ j, fun k => (mem_filter.1 o).2 (by simp [k, show y j = _ from w j k])⟩

end PureShimuraBounds.K.P
