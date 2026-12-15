import Proofs.MatrixLinear.MatrixLinearNs2412PolynomialRingsNs1660
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs534
open MatrixLinearNs2160.MatrixLinearNs718 hiding PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 ArtinGaloisStruct8 IsArtinGaloisEqPred2076 IsSubmoduleIffPred48 IsFinrankEventuallyPred2 IsMatrixLinearEventuallyPred32 CoreArithmeticNs3170 CoreArithmeticNs1746 IsPolynomialRingsEqPred1216 IsNcardExistsPred28 IsFinrankLogAbsExistsPred PolynomialRingsNs1500 MatrixLinearNs84 IsMatrixLinearExistsPred196 IsMatrixLinearEqPred730 IsMatrixLinearEqPred1170
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter
noncomputable section
variable {K K' ι : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'} {a b : K}

def ρ (W : ValuationSubring K) : W →+* PolynomialRingsNs1156 W := IsLocalRing.residue W
theorem artin_galois_mem_lem_1260 (h : a ∈ W) : matrixLinearDef_666 W a = ρ W ⟨a, h⟩ := dif_pos h
theorem matrix_linear_eq_zero_lem_462 (h : a ∉ W) : matrixLinearDef_666 W a = 0 := dif_neg h
theorem matrix_linear_eq_zero_lem_638 : matrixLinearDef_666 W 0 = 0 := (artin_galois_mem_lem_1260 (zero_mem W)).trans (map_zero (ρ W))
theorem matrix_linear_mem_lem_1402 : matrixLinearDef_666 W 1 = 1 := (artin_galois_mem_lem_1260 (one_mem W)).trans (map_one (ρ W))
theorem matrix_linear_mem_lem_1624 (ha : a ∈ W) (hb : b ∈ W) : matrixLinearDef_666 W (a + b) = matrixLinearDef_666 W a + matrixLinearDef_666 W b := by
  rw [artin_galois_mem_lem_1260 ha, artin_galois_mem_lem_1260 hb, artin_galois_mem_lem_1260 (add_mem ha hb), ← map_add]; rfl
theorem matrix_linear_mem_lem_964 (ha : a ∈ W) (hb : b ∈ W) : matrixLinearDef_666 W (a - b) = matrixLinearDef_666 W a - matrixLinearDef_666 W b := by
  rw [artin_galois_mem_lem_1260 ha, artin_galois_mem_lem_1260 hb, artin_galois_mem_lem_1260 (sub_mem ha hb), ← map_sub]; rfl
theorem matrix_linear_mem_lem_1366 (ha : a ∈ W) (hb : b ∈ W) : matrixLinearDef_666 W (a * b) = matrixLinearDef_666 W a * matrixLinearDef_666 W b := by
  rw [artin_galois_mem_lem_1260 ha, artin_galois_mem_lem_1260 hb, artin_galois_mem_lem_1260 (mul_mem ha hb), ← map_mul]; rfl
theorem sum_mem_lem_1288 (ha : a ∈ W) (n : ℕ) : matrixLinearDef_666 W (a ^ n) = matrixLinearDef_666 W a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, matrix_linear_mem_lem_1402]
  | succ n ih => rw [pow_succ, pow_succ, matrix_linear_mem_lem_1366 (pow_mem ha n) ha, ih]
theorem abs_sum_mem_lem_40 (n : ℕ) : matrixLinearDef_666 W n = n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, matrix_linear_eq_zero_lem_638]
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, matrix_linear_mem_lem_1624 (natCast_mem W n) (one_mem W), ih, matrix_linear_mem_lem_1402]
theorem abs_sum_prod_mem_lem_14 (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ W) : matrixLinearDef_666 W (∑ i ∈ s, f i) = ∑ i ∈ s, matrixLinearDef_666 W (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact matrix_linear_eq_zero_lem_638
  | cons i s n ih =>
    have k := fun j m => h j (Finset.mem_cons_of_mem m)
    rw [Finset.sum_cons, Finset.sum_cons, matrix_linear_mem_lem_1624 (h i (Finset.mem_cons_self _ _)) (sum_mem k), ih k]
theorem abs_prod_exists_lem (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ W) : matrixLinearDef_666 W (∏ i ∈ s, f i) = ∏ i ∈ s, matrixLinearDef_666 W (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact matrix_linear_mem_lem_1402
  | cons i s n ih =>
    have k := fun j m => h j (Finset.mem_cons_of_mem m)
    rw [Finset.prod_cons, Finset.prod_cons, matrix_linear_mem_lem_1366 (h i (Finset.mem_cons_self _ _)) (prod_mem k), ih k]
theorem val_iff_lem_400 (x : PolynomialRingsNs1156 W) : ∃ a ∈ W, matrixLinearDef_666 W a = x :=
  let ⟨y, e⟩ := IsLocalRing.residue_surjective (R := W) x; ⟨y, y.2, (artin_galois_mem_lem_1260 y.2).trans e⟩
theorem val_iff_lem_322 (h : a ∈ W) : matrixLinearDef_666 W a = 0 ↔ W.valuation a < 1 := by
  rw [artin_galois_mem_lem_1260 h]; exact (IsLocalRing.residue_eq_zero_iff _).trans (W.valuation_lt_one_iff ⟨a, h⟩)
theorem val_ne_zero_lem_68 (h : matrixLinearDef_666 W a ≠ 0) : a ∈ W := by_contra fun n => h (matrix_linear_eq_zero_lem_462 n)
theorem val_ne_zero_lem_30 (h : matrixLinearDef_666 W a ≠ 0) : W.valuation a = 1 :=
  ((W.valuation_le_one_iff a).2 (val_ne_zero_lem_68 h)).eq_of_not_lt (mt (val_iff_lem_322 (val_ne_zero_lem_68 h)).2 h)
theorem matrix_linear_ne_zero_lem_280 (h : matrixLinearDef_666 W a ≠ 0) : a ≠ 0 := fun z => h (z ▸ matrix_linear_eq_zero_lem_638)
theorem val_ne_zero_lem_26 (h : matrixLinearDef_666 W a ≠ 0) : a⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, val_ne_zero_lem_30 h, inv_one])
theorem tensor_liouville_prop_lem_2 (z : a ≠ 0) (h : a ∈ W) (i : a⁻¹ ∈ W) : matrixLinearDef_666 W a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := matrixLinearDef_666 W a⁻¹) (by rw [← matrix_linear_mem_lem_1366 h i, mul_inv_cancel₀ z, matrix_linear_mem_lem_1402])
theorem matrix_linear_exists_lem_1198 (h : matrixLinearDef_666 W a ≠ 0) : matrixLinearDef_666 W a⁻¹ = (matrixLinearDef_666 W a)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← matrix_linear_mem_lem_1366 (val_ne_zero_lem_68 h) (val_ne_zero_lem_26 h), mul_inv_cancel₀ (matrix_linear_ne_zero_lem_280 h), matrix_linear_mem_lem_1402])
theorem matrix_det_eq_lem_374 [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (h : ∀ i j, M i j ∈ W) : matrixLinearDef_666 W M.det = (M.map (matrixLinearDef_666 W)).det := by
  let M' : Matrix ι ι W := Matrix.of fun i j => ⟨_, h i j⟩
  have e : M.det = (M'.det : K) := (W.subtype.map_det M').symm
  rw [e, artin_galois_mem_lem_1260 M'.det.2]
  exact ((ρ W).map_det M').trans (congrArg Matrix.det (Matrix.ext fun i j => (artin_galois_mem_lem_1260 (h i j)).symm))
theorem finrank_exists_of_card_abs_lem (T : K →+ K') (h : ∀ a ∈ W, T a ∈ W') (z : ∀ a ∈ W, matrixLinearDef_666 W a = 0 → matrixLinearDef_666 W' (T a) = 0) :
    ∃ T' : PolynomialRingsNs1156 W →+ PolynomialRingsNs1156 W', ∀ a ∈ W, T' (matrixLinearDef_666 W a) = matrixLinearDef_666 W' (T a) := by
  choose s s1 s2 using val_iff_lem_400 (W := W)
  have k : ∀ a ∈ W, matrixLinearDef_666 W' (T (s (matrixLinearDef_666 W a))) = matrixLinearDef_666 W' (T a) := fun a m => by
    rw [← sub_eq_zero, ← matrix_linear_mem_lem_964 (h _ (s1 _)) (h a m), ← map_sub]
    exact z _ (sub_mem (s1 _) m) (by rw [matrix_linear_mem_lem_964 (s1 _) m, s2, sub_self])
  refine ⟨AddMonoidHom.mk' (fun x => matrixLinearDef_666 W' (T (s x))) fun x y => ?_, k⟩
  have := k _ (add_mem (s1 x) (s1 y))
  rwa [matrix_linear_mem_lem_1624 (s1 x) (s1 y), s2, s2, map_add, matrix_linear_mem_lem_1624 (h _ (s1 x)) (h _ (s1 y))] at this
theorem matrix_linear_iff_lem_806 (α : K →+* K') (h : W'.comap α = W) : ∃ β, MatrixLinearNs540 W W' α β := by
  have m : ∀ a, α a ∈ W' ↔ a ∈ W := fun a => SetLike.ext_iff.1 h a
  obtain ⟨T, k⟩ := finrank_exists_of_card_abs_lem (W := W) (W' := W') α.toAddMonoidHom (fun a => (m a).2) fun a ha z => by_contra fun n =>
    tensor_liouville_prop_lem_2 (fun y => matrix_linear_ne_zero_lem_280 n (by rw [y]; exact map_zero α)) ha ((m _).1 (by rw [map_inv₀]; exact val_ne_zero_lem_26 n)) z
  replace k : ∀ a ∈ W, T (matrixLinearDef_666 W a) = matrixLinearDef_666 W' (α a) := k
  have linear_recurrence_eq_lem_486 : T 1 = 1 := by rw [← matrix_linear_mem_lem_1402, k _ (one_mem W), map_one, matrix_linear_mem_lem_1402]
  have linear_recurrence_eq_lem_500 : ∀ x y, T (x * y) = T x * T y := fun x y => by
    obtain ⟨x, hx, rfl⟩ := val_iff_lem_400 x
    obtain ⟨y, hy, rfl⟩ := val_iff_lem_400 y
    rw [← matrix_linear_mem_lem_1366 hx hy, k _ (mul_mem hx hy), k _ hx, k _ hy, map_mul, matrix_linear_mem_lem_1366 ((m _).2 hx) ((m _).2 hy)]
  refine ⟨⟨⟨⟨T, linear_recurrence_eq_lem_486⟩, linear_recurrence_eq_lem_500⟩, map_zero T, map_add T⟩, h, fun a => ?_⟩
  by_cases ha : a ∈ W
  · exact k a ha
  · rw [matrix_linear_eq_zero_lem_462 ha, matrix_linear_eq_zero_lem_462 (mt (m a).1 ha), map_zero]

section
variable [Algebra K K'] [o : ArtinGaloisNs2824 W W'] {g : K'}
theorem submodule_prod_eventually_lem (a : K) : algebraMap (PolynomialRingsNs1156 W) (PolynomialRingsNs1156 W') (matrixLinearDef_666 W a) = matrixLinearDef_666 W' (algebraMap K K' a) := o.mvpoly_poly_le_lem_86.2 a
theorem polynomial_rings_iff_lem_504 : algebraMap K K' a ∈ W' ↔ a ∈ W := SetLike.ext_iff.1 o.mvpoly_poly_le_lem_86.1 a
theorem smul_mem' (h : a ∈ W) (k : g ∈ W') : a • g ∈ W' := by rw [Algebra.smul_def]; exact mul_mem (polynomial_rings_iff_lem_504.2 h) k
theorem matrix_linear_eq_lem_12660 (h : a ∈ W) (k : g ∈ W') : matrixLinearDef_666 W' (a • g) = matrixLinearDef_666 W a • matrixLinearDef_666 W' g := by
  rw [Algebra.smul_def, Algebra.smul_def, submodule_prod_eventually_lem, matrix_linear_mem_lem_1366 (polynomial_rings_iff_lem_504.2 h) k]
theorem submodule_le_lem_6 {U : Submodule K K'} (h : g ∈ U) : matrixLinearDef_666 W' g ∈ IsPolynomialRingsExistsPred102 W W' U := Submodule.subset_span ⟨g, h, rfl⟩
theorem submodule_le_lem_54 {U U' : Submodule K K'} (h : U ≤ U') : IsPolynomialRingsExistsPred102 W W' U ≤ IsPolynomialRingsExistsPred102 W W' U' := Submodule.span_mono (Set.image_mono h)
theorem core_arithmetic_eq_lem_14748 : IsPolynomialRingsExistsPred102 W W' ⊤ = ⊤ := top_unique fun x _ => let ⟨_, _, e⟩ := val_iff_lem_400 x; e ▸ submodule_le_lem_6 trivial
variable (g : ι → K') (li : LinearIndependent (PolynomialRingsNs1156 W) (matrixLinearDef_666 W' ∘ g)) (s : Finset ι) (c : ι → K)
include li
theorem sum_mem_lem_1018 (i : ι) : g i ∈ W' := val_ne_zero_lem_68 (li.ne_zero i)
theorem sum_exists_lem_212 (h : ∀ i ∈ s, c i ∈ W) : matrixLinearDef_666 W' (∑ i ∈ s, c i • g i) = ∑ i ∈ s, matrixLinearDef_666 W (c i) • matrixLinearDef_666 W' (g i) := by
  rw [abs_sum_prod_mem_lem_14 _ _ fun i m => smul_mem' (h i m) (sum_mem_lem_1018 g li i)]
  exact Finset.sum_congr rfl fun i m => matrix_linear_eq_lem_12660 (h i m) (sum_mem_lem_1018 g li i)
theorem deriv_val_exists_of_mvpoly_poly_lem : ∃ (q : K) (c' : ι → K), (∀ i ∈ s, c' i ∈ W ∧ c i = q * c' i) ∧
    ∑ i ∈ s, c i • g i = algebraMap K K' q * ∑ i ∈ s, c' i • g i ∧ (q = 0 ∨ matrixLinearDef_666 W' (∑ i ∈ s, c' i • g i) ≠ 0) := by
  suffices H : ∃ (q : K) (c' : ι → K), (∀ i ∈ s, c' i ∈ W ∧ c i = q * c' i) ∧ (q = 0 ∨ matrixLinearDef_666 W' (∑ i ∈ s, c' i • g i) ≠ 0) by
    obtain ⟨q, c', h, k⟩ := H
    refine ⟨q, c', h, ?_, k⟩
    rw [← Algebra.smul_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i m => by rw [(h i m).2, mul_smul]
  by_cases h : ∀ i ∈ s, c i = 0
  · exact ⟨0, 0, fun i m => ⟨zero_mem W, by rw [h i m, zero_mul]⟩, .inl rfl⟩
  obtain ⟨i₀, h⟩ := not_forall.1 h
  obtain ⟨m₀, h⟩ := Classical.not_imp.1 h
  obtain ⟨j, m, k⟩ := s.exists_max_image (fun i => W.valuation (c i)) ⟨i₀, m₀⟩
  have z : c j ≠ 0 := fun z => h (by simpa [z] using k i₀ m₀)
  have l : ∀ i ∈ s, c i / c j ∈ W := fun i x => (W.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact div_le_one_of_le₀ (k i x) zero_le)
  refine ⟨c j, fun i => c i / c j, fun i x => ⟨l i x, (mul_div_cancel₀ _ z).symm⟩, .inr fun e => ?_⟩
  rw [sum_exists_lem_212 g li s _ l] at e
  have := linearIndependent_iff'.1 li s (fun i => matrixLinearDef_666 W (c i / c j)) e j m
  rw [div_self z, matrix_linear_mem_lem_1402] at this
  exact one_ne_zero this
theorem artinGaloisDef_50 (h : ∑ i ∈ s, c i • g i ∈ W') : ∀ i ∈ s, c i ∈ W := fun i m => by
  obtain ⟨q, c', k, e, u⟩ := deriv_val_exists_of_mvpoly_poly_lem g li s c
  rw [(k i m).2]
  refine mul_mem ?_ (k i m).1
  rcases u with rfl | u
  · exact zero_mem W
  · have := mul_mem h (val_ne_zero_lem_26 u)
    rw [e, mul_inv_cancel_right₀ (matrix_linear_ne_zero_lem_280 u)] at this
    exact polynomial_rings_iff_lem_504.1 this
end
theorem tower {K'' : Type} [Field K''] {W'' : ValuationSubring K''} [Algebra K K'] [Algebra K' K''] [Algebra K K''] [ArtinGaloisNs2824 W W'] [ArtinGaloisNs2824 W' W'']
    [ArtinGaloisNs2824 W W''] (h : IsScalarTower K K' K'') : IsScalarTower (PolynomialRingsNs1156 W) (PolynomialRingsNs1156 W') (PolynomialRingsNs1156 W'') := IsScalarTower.of_algebraMap_eq fun x => by
  obtain ⟨a, -, rfl⟩ := val_iff_lem_400 x
  rw [submodule_prod_eventually_lem, submodule_prod_eventually_lem, submodule_prod_eventually_lem, ← IsScalarTower.algebraMap_apply]
theorem matrix_linear_eventually_lem_170 {𝒲 : CoreArithmeticNs2910 𝕜} (r : PolynomialRingsNs6 𝒲) [Algebra 𝕜 K] [PolynomialRingsNs1660 𝕜 K] (z : a ≠ 0) : ∀ᶠ p in CombinatoricsGraphNs812, matrixLinearDef_666 (𝒲 K p) a ≠ 0 :=
  ((r.mem K a).and (r.mem K a⁻¹)).mono fun _ h => tensor_liouville_prop_lem_2 z h.1 h.2
theorem polynomial_rings_mem_lem_342 : PolynomialRingsNs1660 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩

end
end MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs534
