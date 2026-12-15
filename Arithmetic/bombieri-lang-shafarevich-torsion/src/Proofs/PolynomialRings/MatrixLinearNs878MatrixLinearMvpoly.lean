import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

noncomputable section
namespace ProjectiveVarieties.F.MatrixLinearNs878
open MvPolynomial
open Matrix hiding map
variable {N : ℕ}

section
variable {A B : Type} [CommRing A] [CommRing B]
def matrix_linear_prop_of_mvpoly_poly_lem_16 (a : Fin N → A) : CombinatoricsGraphNs8 N A := ∑ j, C (a j) * X j
theorem matrix_eq_lem_670 (i : Fin N) : (1 : Matrix (Fin N) (Fin N) A) i = Pi.single i 1 := _root_.funext fun j => by rw [one_apply, Pi.single_apply, if_congr eq_comm rfl rfl]
theorem polynomial_rings_iff_lem_338 (a : Fin N → A) : (matrix_linear_prop_of_mvpoly_poly_lem_16 a).IsHomogeneous 1 := .sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j
theorem polynomial_rings_eq_lem_3152 (a b : Fin N → A) : matrix_linear_prop_of_mvpoly_poly_lem_16 (a + b) = matrix_linear_prop_of_mvpoly_poly_lem_16 a + matrix_linear_prop_of_mvpoly_poly_lem_16 b := by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, add_mul, Finset.sum_add_distrib]
theorem matrix_linear_eq_lem_4900 (c : A) (a : Fin N → A) : matrix_linear_prop_of_mvpoly_poly_lem_16 (c • a) = C c * matrix_linear_prop_of_mvpoly_poly_lem_16 a := by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Finset.mul_sum, mul_assoc]
theorem polynomial_rings_eq_lem_2424 (l : Fin N) : matrix_linear_prop_of_mvpoly_poly_lem_16 (Pi.single l (1 : A)) = X l := by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Pi.single_apply, apply_ite C]
theorem polynomial_rings_eq_lem_5162 (φ : A →+* B) (a : Fin N → A) : map φ (matrix_linear_prop_of_mvpoly_poly_lem_16 a) = matrix_linear_prop_of_mvpoly_poly_lem_16 fun i => φ (a i) := by simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
theorem matrix_eq_lem_2104 (a : Fin N → A) (i : Fin N) : eval (Pi.single i 1) (matrix_linear_prop_of_mvpoly_poly_lem_16 a) = a i := by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Pi.single_apply]
theorem polynomial_rings_eq_of_matrix_lem_144 (H : Matrix (Fin N) (Fin N) A) (a : Fin N → A) : aeval (fun i => matrix_linear_prop_of_mvpoly_poly_lem_16 (H i)) (matrix_linear_prop_of_mvpoly_poly_lem_16 a) = matrix_linear_prop_of_mvpoly_poly_lem_16 (a ᵥ* H) := by
  simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, map_sum, map_mul, algHom_C, algebraMap_eq, aeval_X, vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem abs_eq_lem_1044 {a : CombinatoricsGraphNs8 N A} {e : ℕ} (h : a.IsHomogeneous e) (m : ℕ) (f : CombinatoricsGraphNs8 N A) : homogeneousComponent (e + m) (a * f) = a * homogeneousComponent m f := by
  induction f using induction_on' with
  | monomial d c =>
    rw [homogeneousComponent_of_mem (h.mul (isHomogeneous_monomial c rfl)), homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    simp only [add_right_inj, mul_ite, mul_zero]
  | add p q u v => rw [mul_add, map_add, map_add, mul_add, u, v]
theorem mvpoly_poly_coeff_eq_lem_106 (φ : A →+* B) (m : ℕ) (f : CombinatoricsGraphNs8 N A) : map φ (homogeneousComponent m f) = homogeneousComponent m (map φ f) := MvPolynomial.ext _ _ fun d => by
  simp only [coeff_map, coeff_homogeneousComponent, apply_ite φ, map_zero]
theorem ideal_mem_lem_130 {f : CombinatoricsGraphNs8 N A} {m : ℕ} (h : f.IsHomogeneous m) : homogeneousComponent m f = f := (homogeneousComponent_of_mem h).trans (if_pos rfl)
theorem abs_le_of_sum_lem (g : GL (Fin N) A) {I : Ideal (CombinatoricsGraphNs8 N A)} {f : CombinatoricsGraphNs8 N A} (h : f ∈ move g I) : aeval (fun i => matrix_linear_prop_of_mvpoly_poly_lem_16 ((g⁻¹).val i)) f ∈ I := by
  rw [move] at h
  refine Ideal.mem_comap.1 ((Ideal.span_le (I := I.comap (aeval fun i => matrix_linear_prop_of_mvpoly_poly_lem_16 ((g⁻¹).val i) : CombinatoricsGraphNs8 N A →ₐ[A] CombinatoricsGraphNs8 N A))).2 ?_ h)
  rintro _ ⟨p, m, rfl⟩
  have e : (aeval fun i => matrix_linear_prop_of_mvpoly_poly_lem_16 ((g⁻¹).val i) : CombinatoricsGraphNs8 N A →ₐ[A] CombinatoricsGraphNs8 N A).comp (aeval fun i => matrix_linear_prop_of_mvpoly_poly_lem_16 (g.val i)) = AlgHom.id A _ := algHom_ext fun i => by
    rw [AlgHom.comp_apply, aeval_X, polynomial_rings_eq_of_matrix_lem_144, show g.val i ᵥ* (g⁻¹).val = Pi.single i 1 from (congrFun g.mul_inv i).trans (matrix_eq_lem_670 i), polynomial_rings_eq_lem_2424, AlgHom.id_apply]
  have e2 := DFunLike.congr_fun e p
  rw [AlgHom.comp_apply, AlgHom.id_apply] at e2
  rw [SetLike.mem_coe, Ideal.mem_comap, show SmoothHypersurfaces.subst g.val p = aeval (fun i => matrix_linear_prop_of_mvpoly_poly_lem_16 (g.val i)) p by simp only [SmoothHypersurfaces.subst, matrix_linear_prop_of_mvpoly_poly_lem_16], e2]
  exact m
end

variable {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (CombinatoricsGraphNs8 N K))
def PolynomialRingsNs1660 (m : ℕ) (F : CombinatoricsGraphNs8 N K) : Prop := ∀ l, ∃ (e : ℕ) (f : CombinatoricsGraphNs8 N O), f.IsHomogeneous (e + m) ∧ X l ^ e * F - map O.subtype f ∈ I
variable {O I}
theorem PolynomialRingsNs1660.convexMeasureDef_16 {m : ℕ} {f : CombinatoricsGraphNs8 N O} (h : f.IsHomogeneous m) : PolynomialRingsNs1660 O I m (map O.subtype f) := fun _ => ⟨0, f, by rwa [zero_add], by simp⟩
theorem PolynomialRingsNs1660.add {m : ℕ} {F G : CombinatoricsGraphNs8 N K} (a : PolynomialRingsNs1660 O I m F) (b : PolynomialRingsNs1660 O I m G) : PolynomialRingsNs1660 O I m (F + G) := fun l => by
  obtain ⟨e, f, p, q⟩ := a l
  obtain ⟨e', f', p', q'⟩ := b l
  refine ⟨e + e', X l ^ e' * f + X l ^ e * f', .add (by convert (isHomogeneous_X_pow l e').mul p using 1; ring) (by convert (isHomogeneous_X_pow l e).mul p' using 1; ring), ?_⟩
  convert I.add_mem (I.mul_mem_left (X l ^ e') q) (I.mul_mem_left (X l ^ e) q') using 1
  simp only [map_add, map_mul, map_pow, map_X]
  ring
theorem PolynomialRingsNs1660.mul {m m' : ℕ} {F G : CombinatoricsGraphNs8 N K} (a : PolynomialRingsNs1660 O I m F) (b : PolynomialRingsNs1660 O I m' G) : PolynomialRingsNs1660 O I (m + m') (F * G) := fun l => by
  obtain ⟨e, f, p, q⟩ := a l
  obtain ⟨e', f', p', q'⟩ := b l
  refine ⟨e + e', f * f', by convert p.mul p' using 1; ring, ?_⟩
  convert I.add_mem (I.mul_mem_left (X l ^ e' * G) q) (I.mul_mem_left (map O.subtype f) q') using 1
  rw [map_mul]
  ring
theorem PolynomialRingsNs1660.C (c : O) : PolynomialRingsNs1660 O I 0 (C c.1) := (map_C O.subtype c : map O.subtype (MvPolynomial.C c : CombinatoricsGraphNs8 N O) = _) ▸ PolynomialRingsNs1660.convexMeasureDef_16 (isHomogeneous_C _ c)
theorem PolynomialRingsNs1660.mvpoly_poly_eq_lem_20 (m : ℕ) : PolynomialRingsNs1660 O I m 0 := by simpa using PolynomialRingsNs1660.convexMeasureDef_16 (I := I) (isHomogeneous_zero (Fin N) O m)
theorem PolynomialRingsNs1660.comp {y : Fin N → CombinatoricsGraphNs8 N K} (h : ∀ i, (y i).IsHomogeneous 1 ∧ PolynomialRingsNs1660 O I 1 (y i)) (m : ℕ) (f : CombinatoricsGraphNs8 N O) : PolynomialRingsNs1660 O I m (homogeneousComponent m (aeval y (map O.subtype f))) := by
  let S : Submonoid (CombinatoricsGraphNs8 N K) := ⟨⟨{F | ∃ m, F.IsHomogeneous m ∧ PolynomialRingsNs1660 O I m F}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul c, b.mul d⟩⟩, 0, isHomogeneous_one _ _, PolynomialRingsNs1660.C 1⟩
  induction f using induction_on' with
  | monomial d c =>
    obtain ⟨k, a, b⟩ : aeval y (map O.subtype (monomial d c)) ∈ S := by
      rw [map_monomial, aeval_monomial]
      exact S.mul_mem ⟨0, isHomogeneous_C _ _, PolynomialRingsNs1660.C c⟩ (S.prod_mem fun i _ => S.pow_mem ⟨1, h i⟩ _)
    rw [homogeneousComponent_of_mem a]
    split_ifs with z
    exacts [z ▸ b, .mvpoly_poly_eq_lem_20 m]
  | add p q u v => rw [map_add, map_add, map_add]; exact u.add v

theorem poly_tot_deg_mem_of_mvpoly_lem {π : O} (hom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) {f : CombinatoricsGraphNs8 N O} (h : f ∈ I.comap (map O.subtype) ⊔ Ideal.span {C π}) (m : ℕ) :
    ∃ j c, map O.subtype j ∈ I ∧ j.IsHomogeneous m ∧ homogeneousComponent m f = j + C π * c := by
  obtain ⟨j, a, _, b, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 b
  exact ⟨_, _, by rw [mvpoly_poly_coeff_eq_lem_106]; exact hom _ a m, homogeneousComponent_isHomogeneous m j, by rw [map_add, homogeneousComponent_C_mul]⟩

theorem bound [IsDiscreteValuationRing O] {π : O} (pi : Irreducible π) (hom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) (matrixLinearDef_216 : ∀ f ∈ I, f.IsHomogeneous 1 → f = 0) {l : Fin N} {j₀ : ℕ}
    (IsPolynomialRingsIffPred36 : ∀ (f : CombinatoricsGraphNs8 N O) (e j : ℕ), f.IsHomogeneous 1 → f ∉ I.comap (map O.subtype) ⊔ Ideal.span {C π} → X l ^ e * f ∈ I.comap (map O.subtype) ⊔ Ideal.span {C π ^ j} → j ≤ j₀)
    {a : Fin N → K} (h : PolynomialRingsNs1660 O I 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 a)) (i : Fin N) : π.1 ^ j₀ * a i ∈ O := by
  haveI : Nonempty (Fin N) := ⟨i⟩
  obtain ⟨k, IsMatrixLinearLePred76⟩ := Finite.exists_max fun i => O.valuation (a i)
  choose b hb using fun i => (O.valuation_le_iff _ _).1 (IsMatrixLinearLePred76 i)
  by_cases z : a k ∈ O
  · exact mul_mem (pow_mem π.2 _) (hb i ▸ mul_mem (b i).2 z)
  have a0 : a k ≠ 0 := fun q => z (q ▸ zero_mem O)
  obtain ⟨c, mvpoly_poly_eq_lem_1066⟩ : ∃ c : O, c.1 * a k = 1 := ⟨⟨_, (O.mem_or_inv_mem _).resolve_left z⟩, inv_mul_cancel₀ a0⟩
  obtain ⟨j, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := c) (fun q => by simp [q] at mvpoly_poly_eq_lem_1066) pi
  obtain ⟨e, f, -, q⟩ := h l
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (IsPolynomialRingsIffPred36 (matrix_linear_prop_of_mvpoly_poly_lem_16 b) e j (polynomial_rings_iff_lem_338 b) (fun m => by
    obtain ⟨t, s, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := poly_tot_deg_mem_of_mvpoly_lem hom m 1
    rw [ideal_mem_lem_130 (polynomial_rings_iff_lem_338 b), map_injective _ O.subtype_injective ((matrixLinearDef_216 _ p1 (p2.map _)).trans (map_zero _).symm), zero_add] at core_arithmetic_ne_zero_lem_70
    have := congrArg (eval (Pi.single k 1)) core_arithmetic_ne_zero_lem_70
    rw [matrix_eq_lem_2104, map_mul, eval_C, show b k = 1 from Subtype.ext ((mul_eq_right₀ a0).1 (hb k))] at this
    exact pi.not_isUnit (IsUnit.of_mul_eq_one _ this.symm))
    (Submodule.mem_sup.2 ⟨X l ^ e * matrix_linear_prop_of_mvpoly_poly_lem_16 b - C (u.1 * π ^ j) * f, by
      rw [Ideal.mem_comap, map_sub, map_mul, map_mul, map_pow, map_X, map_C, polynomial_rings_eq_lem_5162, show (fun i => O.subtype (b i)) = (u.1 * π ^ j).1 • a from _root_.funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hb i, mul_left_comm, mvpoly_poly_eq_lem_1066, mul_one]; rfl, matrix_linear_eq_lem_4900, mul_left_comm]
      exact (mul_sub _ _ _ : C (u.1 * π ^ j).1 * (_ - _) = _) ▸ I.mul_mem_left _ q,
      _, Ideal.mul_mem_right f _ (Ideal.mem_span_singleton'.2 ⟨C u.1, by rw [map_mul, map_pow]⟩), sub_add_cancel _ _⟩))
  have w : (u⁻¹.1.1 : K) * u.1.1 = 1 := congrArg Subtype.val u.inv_mul
  rw [show π.1 ^ (j + r) * a i = π.1 ^ r * (b i * u⁻¹.1.1) by
    push_cast at mvpoly_poly_eq_lem_1066
    rw [← hb i]
    linear_combination (π.1 ^ r * b i * u⁻¹.1.1) * mvpoly_poly_eq_lem_1066 - (π.1 ^ (j + r) * b i * a k) * w]
  exact mul_mem (pow_mem π.2 _) (mul_mem (b i).2 u⁻¹.1.2)

theorem MatrixLinearStruct10 [IsDiscreteValuationRing O] {t : K} (t0 : t ≠ 0) (h : ∀ a, PolynomialRingsNs1660 O I 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 a) → ∀ i, t * a i ∈ O) : ∃ g : GL (Fin N) K, (∀ i j, g.val i j ∈ O) ∧ (∀ i, PolynomialRingsNs1660 O I 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 ((g⁻¹).val i))) ∧
    ∀ a, PolynomialRingsNs1660 O I 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 (a ᵥ* (g⁻¹).val)) → ∀ i, a i ∈ O := by
  let Λ : Submodule O (Fin N → K) := ⟨⟨⟨{a | PolynomialRingsNs1660 O I 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 a)}, fun {x y} a b => (congrArg (PolynomialRingsNs1660 O I 1) (polynomial_rings_eq_lem_3152 x y)).mpr (PolynomialRingsNs1660.add a b)⟩, by simpa [matrix_linear_prop_of_mvpoly_poly_lem_16] using PolynomialRingsNs1660.mvpoly_poly_eq_lem_20 1⟩,
    fun c a p => (congrArg (PolynomialRingsNs1660 O I 1) (matrix_linear_eq_lem_4900 c.1 a)).mpr ((PolynomialRingsNs1660.C c).mul p)⟩
  have e : ∀ i, Pi.single i 1 ∈ Λ := fun i => (congrArg (PolynomialRingsNs1660 O I 1) ((polynomial_rings_eq_lem_2424 i).trans (map_X O.subtype i).symm)).mpr (.convexMeasureDef_16 (isHomogeneous_X _ i))
  haveI : Submodule.IsLattice K Λ := ⟨(Submodule.fg_span (Set.finite_range fun i => (Pi.single i t⁻¹ : Fin N → K))).of_le fun a p =>
      (Submodule.mem_span_range_iff_exists_fun O).2 ⟨fun i => ⟨_, h a p i⟩, _root_.funext fun j => by
        simpa [Finset.sum_apply, Pi.single_apply, Algebra.smul_def] using (mul_right_comm t (a j) t⁻¹).trans (by rw [mul_inv_cancel₀ t0, one_mul])⟩,
    top_unique ((Pi.basisFun K _).span_eq.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun i => (Pi.basisFun_apply K _ i).symm ▸ e i)))⟩
  let b := Module.finBasisOfFinrankEq O Λ ((Submodule.IsLattice.finrank_of_pi K Λ).trans (Fintype.card_fin N))
  have r : ∀ a : Λ, (fun i => (b.repr a i).1) ᵥ* (of fun i => (b i).1) = a.1 := fun a => by
    rw [vecMul_eq_sum, ← congrArg Subtype.val (b.sum_repr a), Submodule.coe_sum]
    rfl
  have o : (of fun i j => (b.repr ⟨_, e i⟩ j).1) * (of fun i => (b i).1) = 1 := _root_.funext fun i => (r ⟨_, e i⟩).trans (matrix_eq_lem_670 i).symm
  refine ⟨⟨_, _, o, mul_eq_one_comm.1 o⟩, fun i j => Subtype.prop _, fun i => (b i).2, fun a p i => ?_⟩
  have := congrArg (· ᵥ* of fun i j => (b.repr ⟨_, e i⟩ j).1) (r ⟨a ᵥ* of fun i => (b i).1, p⟩)
  simp only [vecMul_vecMul, mul_eq_one_comm.1 o, vecMul_one] at this
  exact congrFun this i ▸ Subtype.prop _

theorem ideal_prime_eq_zero_lem {π : O} (h_eq_hyp_8246 : π.1 ≠ 0) (hom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) {g : GL (Fin N) K} (gi : ∀ i j, g.val i j ∈ O) (matrixLinearDef_1292 : ∀ i, PolynomialRingsNs1660 O I 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 ((g⁻¹).val i)))
    {a : Fin N → O} (h : IsSaturated ((move g I).comap (map O.subtype) ⊔ Ideal.span {C π}) (matrix_linear_prop_of_mvpoly_poly_lem_16 a)) : PolynomialRingsNs1660 O I 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 ((π.1⁻¹ • fun i => (a i).1) ᵥ* (g⁻¹).val)) := fun l => by
  obtain ⟨r, m⟩ : matrix_linear_prop_of_mvpoly_poly_lem_16 (fun j => (⟨_, gi l j⟩ : O)) ∈ (((move g I).comap (map O.subtype) ⊔ Ideal.span {C π}).colon {matrix_linear_prop_of_mvpoly_poly_lem_16 a}).radical :=
    sum_mem fun j _ => Ideal.mul_mem_left _ _ ((h j).imp fun e q => Submodule.mem_colon_singleton.2 q)
  obtain ⟨j, p, _, q, s⟩ := Submodule.mem_sup.1 (Submodule.mem_colon_singleton.1 m)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 q
  have k := hom _ (abs_le_of_sum_lem g p) (r + 1)
  rw [eq_sub_of_add_eq s, smul_eq_mul] at k
  simp only [map_sub, map_mul, map_pow, polynomial_rings_eq_lem_5162, polynomial_rings_eq_of_matrix_lem_144, map_C, algHom_C, algebraMap_eq, homogeneousComponent_C_mul] at k
  rw [show (fun j => O.subtype ⟨_, gi l j⟩) ᵥ* (g⁻¹).val = Pi.single l 1 from (congrFun g.mul_inv l).trans (matrix_eq_lem_670 l), polynomial_rings_eq_lem_2424, ideal_mem_lem_130 ((isHomogeneous_X_pow l r).mul (polynomial_rings_iff_lem_338 _))] at k
  obtain ⟨e, f, u, v⟩ := PolynomialRingsNs1660.comp (fun i => ⟨polynomial_rings_iff_lem_338 _, matrixLinearDef_1292 i⟩) (r + 1) c l
  refine ⟨e + r, f, u, ?_⟩
  have w : (C π.1⁻¹ : CombinatoricsGraphNs8 N K) * C (O.subtype π) = 1 := by rw [← map_mul]; exact (congrArg C (inv_mul_cancel₀ h_eq_hyp_8246)).trans C_1
  convert I.add_mem (I.mul_mem_left (C π.1⁻¹ * X l ^ e) k) v using 1
  rw [smul_vecMul, matrix_linear_eq_lem_4900, show (fun i => O.subtype (a i)) = fun i => (a i).1 from rfl]
  linear_combination (X l ^ e * homogeneousComponent (r + 1) (aeval (fun i => matrix_linear_prop_of_mvpoly_poly_lem_16 ((g⁻¹).val i)) (map O.subtype c))) * w

end ProjectiveVarieties.F.MatrixLinearNs878
