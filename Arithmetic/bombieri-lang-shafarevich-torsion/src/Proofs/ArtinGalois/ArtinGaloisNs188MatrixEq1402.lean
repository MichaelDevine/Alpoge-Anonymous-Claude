import Mathlib
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties.B.ArtinGaloisNs188
open MvPolynomial Set
open IntermediateField (adjoin)
open Filter hiding map map_map map_id

section
variable {σ k R S J : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
theorem matrix_eq_lem_1402 {f : MvPolynomial σ k} {m : ℕ} (h : f.IsHomogeneous m) (c : R) (y : σ → R) : aeval (c • y) f = c ^ m * aeval y f := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α u => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h.degree_eq_sum_deg_support u]
  ring

theorem mvpolyPolyIdealDef_66 {G : J → MvPolynomial σ k} {c : R} {y : σ → R} {l : σ} (h_step_hyp_43356 : y l = 1)
    (hx : ∀ (f : MvPolynomial σ k) m, f.IsHomogeneous m → aeval (c • y) f = 0 → ∃ e : ℕ, X l ^ e * f ∈ Ideal.span (range G))
    {w : σ → S} (hw : ∀ j, aeval w (G j) = 0) (wl : w l = 1) (f : MvPolynomial σ k) (z : aeval y f = 0) : aeval w f = 0 := by
  obtain ⟨h, e⟩ : ∃ h, h = ∑ m ∈ Finset.range (f.totalDegree + 1), X l ^ (f.totalDegree - m) * homogeneousComponent m f := ⟨_, rfl⟩
  have a : h.IsHomogeneous f.totalDegree := e ▸ .sum _ _ _ fun m u => by
    have := (isHomogeneous_X_pow l (f.totalDegree - m)).mul (homogeneousComponent_isHomogeneous m f)
    rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.1 u))] at this
  have b : ∀ (T : Type) [CommRing T] [Algebra k T] (v : σ → T), v l = 1 → aeval v h = aeval v f := fun T _ _ v u => by
    conv_rhs => rw [← f.sum_homogeneousComponent]
    simp only [e, map_sum, map_mul, map_pow, aeval_X, u, one_pow, one_mul]
  obtain ⟨n, m⟩ := hx h _ a (by rw [matrix_eq_lem_1402 a, b R y h_step_hyp_43356, z, mul_zero])
  have : aeval w (X l ^ n * h) = 0 := (Ideal.span_le.2 (range_subset_iff.2 hw) : _ ≤ RingHom.ker (aeval w : _ →ₐ[k] S)) m
  rwa [map_mul, map_pow, aeval_X, wl, one_pow, one_mul, b S w wl] at this

theorem core_arithmetic_eq_lem_236 (g : MvPolynomial σ k) {Y : Option σ → R} {Z : Option σ → S} (h : ∀ f : MvPolynomial σ k, aeval (Y ∘ some) f = 0 → aeval (Z ∘ some) f = 0)
    (hY : aeval (Y ∘ some) g * Y none = 1) (IsConvexMeasureExistsPred82 : aeval (Z ∘ some) g * Z none = 1) (F : MvPolynomial (Option σ) k) (z : aeval Y F = 0) :
    aeval Z F = 0 := by
  obtain ⟨n, f, e⟩ : ∃ (n : ℕ) (f : MvPolynomial σ k), ∀ (T : Type) [CommRing T] [Algebra k T] (V : Option σ → T),
      aeval (V ∘ some) g * V none = 1 → aeval (V ∘ some) g ^ n * aeval V F = aeval (V ∘ some) f := by
    clear z
    induction F using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, fun T _ _ V _ => by simp⟩
    | add p q a b =>
      obtain ⟨n, f, a⟩ := a
      obtain ⟨n', f', b⟩ := b
      exact ⟨n + n', g ^ n' * f + g ^ n * f', fun T _ _ V u => by
        simp only [map_add, map_mul, map_pow, ← a T V u, ← b T V u]; ring⟩
    | mul_X p o a =>
      obtain ⟨n, f, a⟩ := a
      cases o with
      | none => exact ⟨n + 1, f, fun T _ _ V u => by
          rw [map_mul, aeval_X, ← a T V u]; linear_combination aeval (V ∘ some) g ^ n * aeval V p * u⟩
      | some i => exact ⟨n, f * X i, fun T _ _ V u => by rw [map_mul, map_mul, aeval_X, aeval_X, ← a T V u, mul_assoc]; rfl⟩
  have := (e S Z IsConvexMeasureExistsPred82).trans (h f (by rw [← e R Y hY, z, mul_zero]))
  exact ((IsUnit.of_mul_eq_one _ IsConvexMeasureExistsPred82).pow n).mul_right_eq_zero.1 this

variable {τ : Type} (G : J → MvPolynomial σ k) (g c : MvPolynomial σ k) (l : σ) (a : τ → MvPolynomial σ k) (p : σ → MvPolynomial τ k)
  (q χ : MvPolynomial τ k)
def CoreArithmeticNs1650 : J ⊕ Bool → MvPolynomial (Option σ) k := Sum.elim (fun j => rename some (G j)) fun b => bif b then X (some l) - 1 else rename some g * X none - 1
def artin_galois_le_lem_2234 : τ → MvPolynomial (Option σ) k := fun i => rename some (a i) * X none
def mvpolyPolyDef_48 : σ ⊕ Bool → MvPolynomial (Option σ) k := Sum.elim (fun j => X (some j) * bind₁ (artin_galois_le_lem_2234 a) q - bind₁ (artin_galois_le_lem_2234 a) (p j))
  fun b => bif b then bind₁ (artin_galois_le_lem_2234 a) χ else bind₁ (artin_galois_le_lem_2234 a) q * (rename some c * X none) - 1
theorem abs_eq_lem_1396 {B : Type} [CommRing B] (φ : k →+* B) (i) : map φ (CoreArithmeticNs1650 G g l i) = CoreArithmeticNs1650 (fun j => map φ (G j)) (map φ g) l i := by
  obtain i | _ | _ := i <;> simp [CoreArithmeticNs1650, map_rename]
theorem artin_galois_eq_lem_9404 {B : Type} [CommRing B] (φ : k →+* B) (i) :
    map φ (mvpolyPolyDef_48 c a p q χ i) = mvpolyPolyDef_48 (map φ c) (fun j => map φ (a j)) (fun j => map φ (p j)) (map φ q) (map φ χ) i := by
  have : (fun j => map φ (artin_galois_le_lem_2234 a j)) = artin_galois_le_lem_2234 fun j => map φ (a j) := _root_.funext fun j => by simp [artin_galois_le_lem_2234, map_rename]
  obtain i | _ | _ := i <;> simp [mvpolyPolyDef_48, map_rename, map_bind₁, this]
theorem artin_galois_iff_lem_182 (Y : Option σ → R) : (∀ i, aeval Y (CoreArithmeticNs1650 G g l i) = 0) ↔
    (∀ j, aeval (Y ∘ some) (G j) = 0) ∧ aeval (Y ∘ some) g * Y none = 1 ∧ Y (some l) = 1 := by
  simp [CoreArithmeticNs1650, aeval_rename, sub_eq_zero]
theorem artin_galois_iff_lem_866 (Y : Option σ → R) {t : τ → R} (h : (fun i => aeval (Y ∘ some) (a i) * Y none) = t) : (∀ i, aeval Y (mvpolyPolyDef_48 c a p q χ i) = 0) ↔
    (∀ j, Y (some j) * aeval t q = aeval t (p j)) ∧ aeval t q * (aeval (Y ∘ some) c * Y none) = 1 ∧ aeval t χ = 0 := by
  have : (fun j => aeval Y (artin_galois_le_lem_2234 a j)) = t := h ▸ _root_.funext fun j => by simp [artin_galois_le_lem_2234, aeval_rename]
  simp [mvpolyPolyDef_48, aeval_rename, aeval_bind₁, sub_eq_zero, this]
end

variable {σ κ Ω : Type} [Field Ω]
theorem abelian_heights_eq_lem_14 (y : Ω) : ∀ᶠ T : Finset Ω in atTop, ∀ A : Subring Ω, ↑T ⊆ (A : Set Ω) → y ∈ A :=
  (eventually_ge_atTop {y}).mono fun _ h _ u => u (h (Finset.mem_singleton_self y))
theorem mvpoly_poly_le_of_submodule_lem (P : MvPolynomial σ Ω) : ∀ᶠ T : Finset Ω in atTop, ∀ A : Subring Ω, ↑T ⊆ (A : Set Ω) → ∃ P₀, map A.subtype P₀ = P := by
  refine ((eventually_all_finset P.support).2 fun α _ => abelian_heights_eq_lem_14 (P.coeff α)).mono fun T h A u => ?_
  rw [P.as_sum]
  exact (map A.subtype).range.sum_mem fun α m => ⟨monomial α ⟨_, h α m A u⟩, map_monomial _ _ _⟩
theorem mvpoly_poly_ideal_mem_lem_2 [Fintype κ] {H : κ → MvPolynomial σ Ω} {F : MvPolynomial σ Ω} (h : F ∈ Ideal.span (range H)) : ∀ᶠ T : Finset Ω in atTop,
    ∀ A : Subring Ω, ↑T ⊆ (A : Set Ω) → ∀ (H₀ : κ → MvPolynomial σ A) F₀, (∀ i, map A.subtype (H₀ i) = H i) → map A.subtype F₀ = F →
      F₀ ∈ Ideal.span (range H₀) := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  refine (eventually_all.2 fun i => mvpoly_poly_le_of_submodule_lem (c i)).mono fun T h A u H₀ F₀ a b => ?_
  choose c₀ hc using fun i => h i A u
  exact Ideal.mem_span_range_iff_exists_fun.2 ⟨c₀, map_injective A.subtype A.subtype_injective (by simp only [map_sum, map_mul, a, b, hc])⟩

variable {R : Type} [Field R] [Algebra Ω R]
theorem den [Fintype κ] {y : σ → R} (h : adjoin Ω (range y) = ⊤) (v : κ → R) :
    ∃ (g : MvPolynomial σ Ω) (a : κ → MvPolynomial σ Ω), aeval y g ≠ 0 ∧ ∀ i, v i * aeval y g = aeval y (a i) := by
  classical
  have : ∀ i, ∃ r s : MvPolynomial σ Ω, aeval y s ≠ 0 ∧ v i * aeval y s = aeval y r := fun i => by
    obtain ⟨r, s, e⟩ := (IntermediateField.mem_adjoin_range_iff Ω y (v i)).1 (h.ge trivial)
    by_cases z : aeval y s = 0
    · exact ⟨0, 1, by simp, by simp [e, z]⟩
    · exact ⟨r, s, z, by rw [e, div_mul_cancel₀ _ z]⟩
  choose r s h1 h2 using this
  refine ⟨∏ i, s i, fun i => r i * ∏ j ∈ Finset.univ.erase i, s j, by rw [_root_.map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => h1 i,
    fun i => by rw [← Finset.mul_prod_erase _ s (Finset.mem_univ i), map_mul, map_mul, ← mul_assoc, h2]⟩
theorem linear_recurrence_le_lem {x : σ → R} {l : σ} (n : x l ≠ 0) (h : adjoin Ω {w | ∃ i j, w = x i / x j} = ⊤) : adjoin Ω (range ((x l)⁻¹ • x)) = ⊤ := by
  refine top_unique (h.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
  rintro _ ⟨i, j, rfl⟩
  rw [← mul_div_mul_left _ _ (inv_ne_zero n)]
  exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

variable (Ω) in
def CoreArithmeticNs3620 {J : Type} (G : J → MvPolynomial σ Ω) (x : σ → R) : Prop := (x ≠ 0 ∧ ∀ (f : MvPolynomial σ Ω) (m : ℕ), f.IsHomogeneous m →
  ((∀ l, ∃ e : ℕ, X l ^ e * f ∈ Ideal.span (range G)) ↔ aeval x f = 0)) ∧ adjoin Ω {w | ∃ i j, w = x i / x j} = ⊤
theorem artin_galois_eq_lem_7100 {J : Type} {G : J → MvPolynomial σ Ω} {x : σ → R} {d : ℕ} (hom : ∀ j, (G j).IsHomogeneous d) (h : CoreArithmeticNs3620 Ω G x) {l : σ}
    (n : x l ≠ 0) : ∃ y : σ → R, y l = 1 ∧ adjoin Ω (range y) = ⊤ ∧ (∀ j, aeval y (G j) = 0) ∧ ∀ (S : Type) [CommRing S] [Algebra Ω S]
      (w : σ → S), (∀ j, aeval w (G j) = 0) → w l = 1 → ∀ f : MvPolynomial σ Ω, aeval y f = 0 → aeval w f = 0 :=
  ⟨(x l)⁻¹ • x, inv_mul_cancel₀ n, linear_recurrence_le_lem n h.2, fun j => by
    rw [matrix_eq_lem_1402 (hom j), (h.1.2 _ d (hom j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩, mul_zero],
    fun S _ _ w a b => mvpolyPolyIdealDef_66 (c := x l) (y := (x l)⁻¹ • x) (l := l) (inv_mul_cancel₀ n) (fun f m u z => (h.1.2 f m u).2 (by rwa [smul_inv_smul₀ n] at z) l) a b⟩

theorem ideal_exists_of_prime_lem {J τ : Type} [IsAlgClosed Ω] [Fintype J] [Fintype σ] [Fintype τ] {d : ℕ} {G : J → MvPolynomial σ Ω} {x : σ → R} {t : τ → R}
    {χ : MvPolynomial τ Ω} (hom : ∀ j, (G j).IsHomogeneous d) (h : CoreArithmeticNs3620 Ω G x) (ht : adjoin Ω (range t) = ⊤) (hχ : aeval t χ = 0) :
    ∃ T : Set Ω, T.Finite ∧ ∀ (A : Subring Ω) (G₀ : J → MvPolynomial σ A) (χ₀ : MvPolynomial τ A) (L R' : Type) [Field L] [Field R']
      [Algebra L R'] (ψ : A →+* L) (x' : σ → R'), T ⊆ A → (fun j => map A.subtype (G₀ j)) = G → map A.subtype χ₀ = χ →
        CoreArithmeticNs3620 L (fun j => map ψ (G₀ j)) x' → ∃ t' : τ → R', adjoin L (range t') = ⊤ ∧ aeval t' (map ψ χ₀) = 0 := by
  obtain ⟨l, n⟩ := Function.ne_iff.1 h.1.1
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ := artin_galois_eq_lem_7100 hom h n
  obtain ⟨q, p, q0, hp⟩ := den ht y
  obtain ⟨g, a, matrixLinearDef_936, ha⟩ := den y2 fun o : Option τ => o.elim (aeval t q)⁻¹ t
  obtain ⟨Y, IsPolynomialRingsExistsPred146, rfl⟩ : ∃ Y : Option σ → R, aeval y g * Y none = 1 ∧ Y ∘ some = y :=
    ⟨fun o => o.elim (aeval y g)⁻¹ y, mul_inv_cancel₀ matrixLinearDef_936, rfl⟩
  have mem : ∀ F, aeval Y F = 0 → F ∈ Ideal.span (range (CoreArithmeticNs1650 G g l)) := fun F z => by
    have e : ∀ F, aeval (fun o => Ideal.Quotient.mkₐ Ω (Ideal.span (range (CoreArithmeticNs1650 G g l))) (X o)) F = 0 ↔ F ∈ Ideal.span (range (CoreArithmeticNs1650 G g l)) :=
      fun F => by
        rw [← comp_aeval_apply, aeval_X_left_apply]
        exact Ideal.Quotient.eq_zero_iff_mem
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (artin_galois_iff_lem_182 G g l _).1 fun i => (e _).2 (Ideal.subset_span ⟨i, rfl⟩)
    exact (e F).1 (core_arithmetic_eq_lem_236 g (IsWittSubspaceLtPred50 _ _ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516) IsPolynomialRingsExistsPred146 polynomial_rings_eq_lem_4406 F z)
  have hF := (artin_galois_iff_lem_866 (a none) (fun i => a (some i)) p q χ Y (_root_.funext fun i => by
    rw [← ha (some i), mul_assoc, IsPolynomialRingsExistsPred146, mul_one]; rfl)).2 ⟨hp, by rw [← ha none, mul_assoc, IsPolynomialRingsExistsPred146, mul_one]; exact mul_inv_cancel₀ q0, hχ⟩
  obtain ⟨m, m1, log_sum_prod_exists_lem⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top (aeval Y : _ →ₐ[Ω] R))
  obtain ⟨Z, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 m1
  have IsConvexMeasureExistsPred82 : ∀ i, eval Z (CoreArithmeticNs1650 G g l i) = 0 := fun i =>
    (mem_vanishingIdeal_singleton_iff Z _).1 (log_sum_prod_exists_lem ((artin_galois_iff_lem_182 G g l Y).2 ⟨h_val_hyp_172, IsPolynomialRingsExistsPred146, core_arithmetic_le_lem_1694⟩ i))
  obtain ⟨T, ⟨⟨t1, t2⟩, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩, matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706⟩ := ((((mvpoly_poly_le_of_submodule_lem g).and (mvpoly_poly_le_of_submodule_lem q)).and ((eventually_all.2 fun o => mvpoly_poly_le_of_submodule_lem (a o)).and
    (eventually_all.2 fun j => mvpoly_poly_le_of_submodule_lem (p j)))).and ((eventually_all.2 fun o => abelian_heights_eq_lem_14 (Z o)).and (eventually_all.2 fun i => mvpoly_poly_ideal_mem_lem_2 (mem _ (hF i))))).exists
  refine ⟨T, T.finite_toSet, ?_⟩
  rintro A G χ L R' _ _ _ ψ x' u rfl rfl h'
  obtain ⟨g, rfl⟩ := t1 A u
  obtain ⟨q, rfl⟩ := t2 A u
  choose a' matrix_linear_eq_lem_13958 using fun o => matrix_linear_le_lem_2088 o A u
  choose p' tensor_liouville_eq_lem using fun j => matrix_linear_lt_lem_352 j A u
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := (artin_galois_iff_lem_182 (fun j => map ψ (G j)) (map ψ g) l (ψ ∘ fun o => ⟨Z o, matrix_linear_eq_lem_12402 o A u⟩)).1 fun i => by
    rw [← abs_eq_lem_1396, aeval_eq_eval, ← map_eval, A.subtype_injective (a₂ := 0) ((map_eval A.subtype _ _).trans (by
      rw [abs_eq_lem_1396]; exact IsConvexMeasureExistsPred82 i)), map_zero]
  generalize (ψ ∘ fun o => ⟨Z o, matrix_linear_eq_lem_12402 o A u⟩) = V at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616
  have n' : x' l ≠ 0 := fun z => by
    obtain ⟨e, w⟩ := (h'.1.2 (X l) 1 (isHomogeneous_X L l)).2 ((aeval_X x' l).trans z) l
    have : aeval (V ∘ some) (X l ^ e * X l : MvPolynomial σ L) = 0 :=
      (Ideal.span_le.2 (range_subset_iff.2 matrix_linear_mem_lem_1776) : _ ≤ RingHom.ker (aeval (V ∘ some) : _ →ₐ[L] L)) w
    simp [matrix_linear_mem_lem_616] at this
  obtain ⟨y', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := artin_galois_eq_lem_7100 (fun j => (IsHomogeneous.of_map A.subtype_injective (hom j)).map ψ) h' n'
  obtain ⟨Y', matrix_linear_eq_lem_4104, rfl⟩ : ∃ Y : Option σ → R', aeval y' (map ψ g) * Y none = 1 ∧ Y ∘ some = y' :=
    ⟨fun o => o.elim (aeval y' (map ψ g))⁻¹ y', mul_inv_cancel₀ fun z => left_ne_zero_of_mul_eq_one matrix_linear_ne_zero_lem_38 (polynomial_rings_exists_lem_690 L _ matrix_linear_mem_lem_1776 matrix_linear_mem_lem_616 _ z), rfl⟩
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := (artin_galois_iff_lem_866 (map ψ (a' none)) (fun i => map ψ (a' (some i))) (fun j => map ψ (p' j)) (map ψ q) (map ψ χ) Y' rfl).1
    fun i => by
      rw [← artin_galois_eq_lem_9404]
      exact (Ideal.span_le.2 (range_subset_iff.2 fun o => (congrArg (aeval Y') (abs_eq_lem_1396 G g l ψ o)).trans
        ((artin_galois_iff_lem_182 _ _ l Y').2 ⟨polynomial_rings_eq_lem_3516, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩ o)) : _ ≤ RingHom.ker ((aeval Y' : _ →ₐ[L] R').toRingHom.comp (map ψ)))
        (matrix_linear_prop_lem_1706 i A u (CoreArithmeticNs1650 G g l) _ (abs_eq_lem_1396 G g l _) (by simp only [artin_galois_eq_lem_9404, matrix_linear_eq_lem_13958, tensor_liouville_eq_lem]))
  refine ⟨_, top_unique (polynomial_rings_eq_lem_4406.ge.trans (IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun j => ?_))), linear_recurrence_eq_lem_228⟩
  exact (IntermediateField.mem_adjoin_range_iff L _ _).2 ⟨_, _, eq_div_of_mul_eq (left_ne_zero_of_mul_eq_one f2) (f1 j)⟩
end ProjectiveVarieties.B.ArtinGaloisNs188
