import Proofs.ArtinGalois.MatrixLinearNs192SumEq12
import Proofs.CombinatoricsGraph.AInjSurjStruct
import Proofs.CoreArithmetic.OptimalSubvarietiesCardExistsPred64
import Proofs.CoreArithmetic.CoreArithmeticGenNsGenArtinGaloisSubset
import Proofs.PolynomialRings.CArtinGaloisEqPart2

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs192
open MatrixLinearNs2372 Matrix MvPolynomial ArtinGaloisNs298
open CoreArithmeticNs1418 (ContainsSpecialLinear E PolynomialRingsNs2300 PolynomialRingsNs232 Le matrix_linear_eq_lem_192 matrix_linear_prop_of_surj_lem_4 core_arithmetic_le_lem_4468 core_arithmetic_le_lem_5820 abs_le_lem_1444)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

variable {M : ℕ}
theorem submodule_le_lem_46 (l : coreArithmeticDef_1042) (𝔥 : Lie (g + r)) : subsetEqualIndicator g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, h, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 h]; simp)
theorem matrix_linear_le_lem_542 (l : coreArithmeticDef_1042) (L : MatrixLinearNs2280 g M) {𝔥 : Lie (g + r)} {T} (a : ConvexMeasureNs1540 𝔥 T) {W} (h : W ⊆ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T)) :
    polynomial_rings_prop_lem_664 M W + matrixLinearDef_510 M W ≤ finrankDef_12 𝔥 T := by
  have := Nat.sInf_le (s := {n | ∃ S, TensorLiouvilleNs24 M S ∧ W ⊆ S ∧ matrixLinearDef_510 M S = n}) ⟨_, ⟨𝔥, T, a, submodule_le_lem_46 l 𝔥, rfl⟩, h, (L.polynomial_rings_eq_lem_4332 r 𝔥 T a).2.1⟩
  simp only [F.defect, sub_add_cancel]
  exact_mod_cast this
theorem matrix_linear_le_lem_1994 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (L : MatrixLinearNs2280 g M) {W : Set (ArtinGaloisNs1088 (g + r))} (s : W ⊆ absDef_574 g r) {x} (h : x ∈ W) :
    (sd x : ℤ) ≤ polynomial_rings_prop_lem_664 M W + matrixLinearDef_510 M W := by
  obtain ⟨𝔭, -, hp⟩ := (l.val_fld_3830 g r).2.1
  obtain ⟨_, ⟨𝔥, T, a, -, rfl⟩, u, e⟩ := Nat.sInf_mem (s := {n | ∃ S, TensorLiouvilleNs24 M S ∧ W ⊆ S ∧ matrixLinearDef_510 M S = n})
    ⟨_, _, ⟨𝔭, x, (hp x (s h)).1, submodule_le_lem_46 l 𝔭, rfl⟩, fun y hy => artin_galois_mem_lem_1248 _ ((hp x (s h)).2.1.ge (s hy)), rfl⟩
  obtain ⟨γ, hγ, y, hy, rfl⟩ := u h
  obtain ⟨𝔨, c⟩ := matrix_linear_exists_lem_996 G γ 𝔥
  obtain ⟨-, t1, -, t2⟩ := (matrix_linear_dvd_lem_14 G l (tensor_liouville_eq_lem_816 l hγ) c).2.2 y hy.1
  have m := finrank_submodule_le_lem_6 ((t1 (a.artin_galois_iff_lem_678.1 hy)).matrix_linear_le_lem_1848 l) (arithmeticAction γ.1 y)
  rw [t2, a.submodule_mem_lem_382 l (a.artin_galois_iff_lem_678.1 hy), ← (L.polynomial_rings_eq_lem_4332 r 𝔥 T a).2.1, e] at m
  simp only [F.defect, sub_add_cancel]
  exact_mod_cast m
theorem artinGaloisDef_450 (l : coreArithmeticDef_1042) (L : MatrixLinearNs2280 g M) {𝔩 : Lie (g + r)} {τ₀ q} (n : ArtinGaloisNs1668 𝔩 τ₀) {V} (h : V ⊆ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔩 τ₀))
    (hq : q ∈ submoduleAbsDef 𝔩 τ₀) : polynomial_rings_prop_lem_664 M V + matrixLinearDef_510 M V + finrankDef_12 (𝔩 ⊓ submoduleDef_14 q) q ≤ finrankDef_12 𝔩 τ₀ + sd q := by
  obtain ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := (l.val_fld_546 g r 𝔩 τ₀ n).2.1 q hq
  have a := ((l.val_fld_3830 g r).2.2 q hq.1).1
  obtain ⟨s1, s2⟩ := ((l.val_fld_546 g r 𝔩 q x1).2.2.2.1 _ (a.matrix_linear_prop_lem_2132 l)).2.2.2.2 ((((l.val_fld_3830 g r).2.2 q hq.1).2.2.2.1 𝔩 x1.2.1).1 x1)
  have := matrix_linear_le_lem_542 l L (a.up le_sup_right s1.2.1) (h.trans (matrix_linear_subset_lem_24 _ (core_arithmetic_le_lem_5742.ge.trans (submodule_exists_lem_20 le_sup_left q))))
  unfold sd
  omega
theorem matrix_linear_le_lem_1320 (k : CoreArithmeticStruct312) {w Z : ℕ} {x : ArtinGaloisNs1088 (g + r)} (h : x ∈ matrixDef_674 g r M w Z) (x0 : co M x ≠ 0) : artinGaloisDef_56 F.AlgebraicNumbers (co M x) ≤ w := by
  obtain ⟨c₀, h₀⟩ := Function.ne_iff.1 x0
  by_contra hn
  obtain ⟨j, hj⟩ := ((k.hRK _ _ F.AlgebraicNumbers _ _ x0 x0).1 c₀ h₀ (w + 1)).1 (by omega)
  obtain ⟨f, linear_recurrence_eq_lem_96, -, ⟨e, f1⟩, f2⟩ := h.2 (Fin.cons c₀ j)
  refine linear_recurrence_eq_lem_96 (map_injective (algebraMap ℤ F.AlgebraicNumbers) (algebraMap ℤ F.AlgebraicNumbers).injective_int
    ((ArtinGaloisNs298.A.polynomial_rings_eq_of_mvpoly_poly_lem_1040 hj (f1.map _) ?_).trans (map_zero _).symm))
  have : (Fin.cons 1 fun i => co M x (j i) / co M x c₀ : Fin (w + 1 + 1) → ℂ) = (co M x c₀)⁻¹ • (co M x ∘ Fin.cons c₀ j) :=
    funext fun i => Fin.cases (inv_mul_cancel₀ h₀).symm (fun i => div_eq_inv_mul _ _) i
  rw [aeval_map_algebraMap, this, ← sum_prod_le_of_norm_lem, artin_galois_eq_zero_of_mvpoly_poly_lem_26 (f1.map _), sum_prod_le_of_norm_lem, f2, mul_zero]
theorem InjSurjStruct (G : PolynomialRingsStruct232) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) (L : MatrixLinearNs2280 g M) {w Z : ℕ} (K : Subfield ℂ) [IsAlgClosed K]
    (c : F.Closed2 (absDef_574 g r) (F.IsMvpolyPolyCoeffExistsPred32 (co M) F.AlgebraicNumbers) (matrixDef_674 g r M w Z)) {x} (h : x ∈ matrixDef_674 g r M w Z) :
    ∃ W, OptimalWithin M (matrixDef_674 g r M w Z) W ∧ x ∈ W ∧ polynomial_rings_prop_lem_664 M W + matrixLinearDef_510 M W + artinGaloisDef_56 K (co M x) ≤ sd x + w := by
  obtain ⟨⟨𝒯, mvpolyPolyDef_182⟩, -⟩ := b.val_fld_2890 g r M _ _ L.good
  have no := (G.f.val_fld_4112 _ _ _ _ _ mvpolyPolyDef_182).1
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := L.gen r K inferInstance x h.1
  have artin_galois_eq_lem_10278 := coreArithmeticDef_2204 (artin_galois_eq_lem_88 M K x) (artin_galois_mem_lem_1320 _ _ h.1) subset_rfl
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := core_arithmetic_exists_lem_172 (PolynomialRingsNs272 := TensorLiouvilleNs24 M) (⟨Nat.sSup_mem ⟨0, OptimalSubvarieties.K.CoreArithmeticGenNs.core_arithmetic_le_lem_1262 (OptimalSubvarieties.PolynomialRingsNs58.computable_eq_lem_108 g1.1)
    (OptimalSubvarieties.K.CoreArithmeticGenNs.abs_mem_lem_8 g1)⟩ no.bdd, fun _ => le_csSup no.bdd⟩ : IsGreatest (F.chains_2 (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) (absDef_574 g r)) _)
    g1 (abs_eq_lem_836 (polynomial_rings_prop_lem_1004 (artin_galois_le_lem_1376 K) c) h)
  have complexAnalyticDef_66 : polynomial_rings_prop_lem_664 M W ≤ polynomial_rings_prop_lem_664 M (artin_galois_eq_lem_88 M K x) := complexAnalyticDef_128
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := (G.f.val_fld_3504 _ _ _ _ _ mvpolyPolyDef_182).1 W F.AlgebraicNumbers abelianHeightsDef_260.1 (Algebraic.countable ℚ ℂ |>.mono fun _ h => mem_algebraicClosure_iff.1 h)
  have h_val_hyp_172 : matrixLinearDef_510 M W ≤ matrixLinearDef_510 M (artin_galois_eq_lem_88 M F.AlgebraicNumbers y) := (G.f.val_fld_2810 _ _ _ no).2.2.2.1 _ _ y2
  have IsWittSubspaceLtPred50 := (L.gen r F.AlgebraicNumbers inferInstance y (abelianHeightsDef_260.2.1 core_arithmetic_le_lem_1694).1).2.1
  have h_eventually_hyp_96 := matrix_linear_le_lem_1320 k (abelianHeightsDef_260.2.1 core_arithmetic_le_lem_1694) (mvpolyPolyDef_182.ne _ (abelianHeightsDef_260.2.1 core_arithmetic_le_lem_1694).1)
  exact ⟨W, abelianHeightsDef_260, complexAnalyticDef_38 (artin_galois_mem_lem_1320 _ _ h.1), by omega⟩
def linear_recurrence_exists_of_matrix_lem_4 {m v : ℕ} (y : Fin m × Fin v → ℂ) (u : Fin v → ℂ) (x : Fin (m + 1) × Fin v) : ℂ :=
  Fin.lastCases (u x.2) (fun i => y (i, x.2)) x.1
theorem matrix_linear_eq_lem_3294 {m v D : ℕ} {Φ : (Fin (m + 1) × Fin v → ℂ) → ℂ} (h : ArtinGaloisNs40 D Φ) :
    (∀ u, ArtinGaloisNs40 D fun y => Φ (linear_recurrence_exists_of_matrix_lem_4 y u)) ∧ ∀ y, ArtinGaloisNs40 D fun u => Φ (linear_recurrence_exists_of_matrix_lem_4 y u) := by
  refine ⟨fun u => ?_, fun y => ?_⟩
  · convert h.core_arithmetic_prop_lem_12 fun x => Fin.lastCases (.inl (u x.2)) (fun i => .inr (i, x.2)) x.1 using 3
    ext ⟨i, x⟩
    induction i using Fin.lastCases <;> simp [linear_recurrence_exists_of_matrix_lem_4]
  · convert h.core_arithmetic_prop_lem_12 fun x => Fin.lastCases (.inr x.2) (fun i => .inl (y (i, x.2))) x.1 using 3
    ext ⟨i, x⟩
    induction i using Fin.lastCases <;> simp [linear_recurrence_exists_of_matrix_lem_4]
theorem matrix_linear_le_lem_340 {m v : ℕ} (y : Fin (m + 1) × Fin v → ℂ) : linear_recurrence_exists_of_matrix_lem_4 (fun x => y (x.1.castSucc, x.2)) (fun i => y (Fin.last m, i)) = y := by
  ext ⟨i, x⟩
  induction i using Fin.lastCases <;> simp [linear_recurrence_exists_of_matrix_lem_4]
theorem ArtinGaloisNs40.mono {σ : Type} {d d' : ℕ} {f : (σ → ℂ) → ℂ} (h : ArtinGaloisNs40 d f) (l : d ≤ d') : ArtinGaloisNs40 d' f :=
  let ⟨P, a, b⟩ := h; ⟨P, a.trans l, b⟩
theorem MatrixLinearNs2038.mono {R R' : ℕ} (h : MatrixLinearNs2038 g r M R) (l : R ≤ R') : MatrixLinearNs2038 g r M R' := fun c =>
  let ⟨𝓔, a, b⟩ := h c
  ⟨𝓔, fun f x => ⟨(a f x).1.mono l (pow_le_pow_right₀ one_le_two l), (a f x).2⟩, b⟩

theorem norm_le_lem {R μ j v n e M : ℕ} (b : CoreArithmeticNs1418.ContainsSpecialLinear R) (h1 : μ ≤ R) (h2 : j ≤ R) (h3 : v ≤ R) (h4 : n ≤ R) (h5 : e ≤ R) (core_arithmetic_eq_lem_23628 : M ≤ R) :
    8 * M ^ 2 ≤ E 1 R ∧ μ + j * v + 2 + j * n ≤ E 1 R ∧ (e + 1) ^ (v + 1) ≤ E 1 R ∧ 1 + (v + 1) * e ≤ E 1 R ∧ 1 + j ≤ E 1 R :=
  ⟨matrix_linear_prop_of_surj_lem_4 b (Le.mul Le.abelian_heights_le_lem_14 (Le.pow (Le.coreArithmeticDef_56 core_arithmetic_eq_lem_23628) Le.abelian_heights_le_lem_14)), matrix_linear_prop_of_surj_lem_4 b (Le.add (Le.add (Le.add (Le.coreArithmeticDef_56 h1)
    (Le.mul (Le.coreArithmeticDef_56 h2) (Le.coreArithmeticDef_56 h3))) Le.abelian_heights_le_lem_14) (Le.mul (Le.coreArithmeticDef_56 h2) (Le.coreArithmeticDef_56 h4))),
    matrix_linear_prop_of_surj_lem_4 b (Le.pow (Le.add (Le.coreArithmeticDef_56 h5) Le.abelian_heights_le_lem_14) (Le.add (Le.coreArithmeticDef_56 h3) Le.abelian_heights_le_lem_14)),
    matrix_linear_prop_of_surj_lem_4 b (Le.add Le.abelian_heights_le_lem_14 (Le.mul (Le.add (Le.coreArithmeticDef_56 h3) Le.abelian_heights_le_lem_14) (Le.coreArithmeticDef_56 h5))), matrix_linear_prop_of_surj_lem_4 b (Le.add Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 h2))⟩
theorem matrix_linear_le_lem_1332 {R n : ℕ} (b : CoreArithmeticNs1418.ContainsSpecialLinear R) (h : n ≤ R) : (R + 2) ^ ArtinGaloisNs298.A.IsCoreArithmeticLePred110 n ≤ E 1 R ∧ R + 1 ≤ E 1 R ∧ (R + 1) ^ n ≤ E 1 R :=
  ⟨matrix_linear_prop_of_surj_lem_4 b (Le.pow (Le.add (Le.coreArithmeticDef_56 le_rfl) Le.abelian_heights_le_lem_14) (Le.mul (Le.pow Le.abelian_heights_le_lem_14 (Le.mul (Le.add (Le.coreArithmeticDef_56 h) Le.abelian_heights_le_lem_14)
    (Le.add (Le.coreArithmeticDef_56 h) Le.abelian_heights_le_lem_14))) (Le.pow (Le.add (Le.coreArithmeticDef_56 h) Le.abelian_heights_le_lem_14) Le.abelian_heights_le_lem_14))), matrix_linear_prop_of_surj_lem_4 b (Le.add (Le.coreArithmeticDef_56 le_rfl) Le.abelian_heights_le_lem_14),
    matrix_linear_prop_of_surj_lem_4 b (Le.pow (Le.add (Le.coreArithmeticDef_56 le_rfl) Le.abelian_heights_le_lem_14) (Le.coreArithmeticDef_56 h))⟩
theorem matrix_linear_le_lem_2276 {R j v n : ℕ} (b : CoreArithmeticNs1418.ContainsSpecialLinear R) (h2 : j ≤ R) (h3 : v ≤ R) (h4 : n ≤ R) :
    R * R + R * R + j * v ≤ E 1 R ∧ j * n + 1 ≤ E 1 R ∧ (j + 1) * R ≤ E 1 R :=
  ⟨matrix_linear_prop_of_surj_lem_4 b (Le.add (Le.add (Le.mul (Le.coreArithmeticDef_56 le_rfl) (Le.coreArithmeticDef_56 le_rfl)) (Le.mul (Le.coreArithmeticDef_56 le_rfl) (Le.coreArithmeticDef_56 le_rfl)))
    (Le.mul (Le.coreArithmeticDef_56 h2) (Le.coreArithmeticDef_56 h3))), matrix_linear_prop_of_surj_lem_4 b (Le.add (Le.mul (Le.coreArithmeticDef_56 h2) (Le.coreArithmeticDef_56 h4)) Le.abelian_heights_le_lem_14),
    matrix_linear_prop_of_surj_lem_4 b (Le.mul (Le.add (Le.coreArithmeticDef_56 h2) Le.abelian_heights_le_lem_14) (Le.coreArithmeticDef_56 le_rfl))⟩
theorem polynomialRingsDef_480 {Z R c n e : ℕ} (b : CoreArithmeticNs1418.ContainsSpecialLinear Z) (h1 : R ≤ Z) (h2 : c ≤ Z) (h3 : n ≤ Z) (h4 : e ≤ Z) :
    2 * (n * e + c * ((2 ^ Z + 2 ^ Z + 1) ^ (Z + 1) ^ R * Z)) + 1 ≤ E 1 Z :=
  matrix_linear_prop_of_surj_lem_4 b (Le.add (Le.mul Le.abelian_heights_le_lem_14 (Le.add (Le.mul (Le.coreArithmeticDef_56 h3) (Le.coreArithmeticDef_56 h4)) (Le.mul (Le.coreArithmeticDef_56 h2) (Le.mul (Le.pow
    (Le.add (Le.add (Le.pow Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 le_rfl)) (Le.pow Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 le_rfl))) Le.abelian_heights_le_lem_14)
    (Le.pow (Le.add (Le.coreArithmeticDef_56 le_rfl) Le.abelian_heights_le_lem_14) (Le.coreArithmeticDef_56 h1))) (Le.coreArithmeticDef_56 le_rfl))))) Le.abelian_heights_le_lem_14)
end OptimalSubvarieties.MatrixLinearNs192
