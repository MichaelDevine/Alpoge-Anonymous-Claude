import Proofs.ArtinGalois.AbMatrixEq1050

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.Ab
open Matrix PureShimura.L PureShimura.MatrixLinearNs1270 PadicInt PureShimura.ArtinGaloisNs880.M
open MatrixLinearNs2372 (AbelianHeightsNs14 toR combinatoricsGraphDef_32 artinGaloisDef_132 artinGaloisDef_1040)
open E (AlgClosureLoc10)
open ArtinGaloisNs880 (LinearRecurrenceNs94 MatrixLinearNs2044 matrix_linear_prop_lem_28)
open MatrixLinearNs806.MatrixLinearNs812 (core_arithmetic_le_lem_14 matrix_eq_lem_768 witt_subspace_eq_lem_3044)
variable {n g l : ℕ} [hl : Fact l.Prime] {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U V : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g}
  {σ σ' : LinearRecurrenceNs94} {a : CoreArithmeticNs1920 D.n ℤ_[l]} {b b' : AbelianHeightsNs14 g ℤ_[l]} {k k' : AlgClosureLoc10} (P : CoreArithmeticNs226 l)

def polynomial_rings_eq_lem_3886 (j : ℕ) : AbelianHeightsNs14 g ℤ_[l] →+* AbelianHeightsNs14 g (ZMod (l ^ j)) := (toZModPow j).mapMatrix
lemma matrix_zmod_exists_lem_10 (h : ∀ j, polynomial_rings_eq_lem_3886 j b = polynomial_rings_eq_lem_3886 j b') : b = b' := Matrix.ext fun k k' => ext_of_toZModPow.1 fun j => congrFun (congrFun (h j) k) k'
lemma ideal_matrix_zmod_exists_lem {j : ℕ} (h : polynomial_rings_eq_lem_3886 j b = polynomial_rings_eq_lem_3886 j b') : ∃ c, b - b' = (l : ℤ_[l]) ^ j • c := by
  choose c e using fun i i' => Ideal.mem_span_singleton.1 ((ker_toZModPow j).le
    ((map_sub _ _ _).trans (sub_eq_zero.2 (congrFun (congrFun h i) i')) : toZModPow j (b i i' - b' i i') = 0))
  exact ⟨of c, Matrix.ext e⟩
def IsMatrixLinearExistsPred296 (σ : LinearRecurrenceNs94) (τ : MatrixLinearNs2372.ArtinGaloisNs1088 g) (b : AbelianHeightsNs14 g ℤ_[l]) : Prop :=
  ∃ v, MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ v ∧ MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1 ∧ ∀ j, polynomial_rings_eq_lem_3886 j b = MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_exists_lem_470 _ (v (l ^ j))
lemma poly_supp_coeff_exists_lem {v} (m : MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ v) : ∃ b : AbelianHeightsNs14 g ℤ_[l], ∀ j, polynomial_rings_eq_lem_3886 j b = MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_exists_lem_470 _ (v (l ^ j)) := by
  have h : ∀ k k' i, (l : ℤ) ^ i ∣ v (l ^ (i + 1)) k k' - v (l ^ i) k k' := fun k k' i => dvd_sub_comm.1 (by
    exact_mod_cast m.core_arithmetic_ne_zero_lem_468 _ _ idealSumDef (pow_dvd_pow l i.le_succ) k k')
  exact ⟨fun k k' => ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub _ l (h k k')), fun j => Matrix.ext fun k k' =>
    toZModPow_ofIntSeq_of_pow_dvd_sub _ l (h k k') j⟩
section
variable (l1 : MatrixLinearNs2372.coefficientNorm) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94)
include l1 sqrtNormIntegralDef
lemma witt_subspace_exists_lem_34 (h : IsMatrixLinearExistsPred296 σ τ b) {v} (m : MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ v) (c : MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1) (j : ℕ) : polynomial_rings_eq_lem_3886 j b = MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_exists_lem_470 _ (v (l ^ j)) :=
  h.elim fun _ h => (h.2.2 j).trans (artin_galois_eq_lem_7760 l1 sqrtNormIntegralDef m h.1 c h.2.1 idealSumDef)
lemma hom (i : C.ArtinGaloisNs846 k y) (le : k ≤ k') (h : ∀ σ ∈ IsPolynomialRingsEqPred380 k', ∃ v, MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ v ∧ MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1) :
    ∃ (a : IsPolynomialRingsEqPred380 k' →* CoreArithmeticNs1920 D.n ℤ_[l]) (b : IsPolynomialRingsEqPred380 k' →* AbelianHeightsNs14 g ℤ_[l]), ∀ σ, MatrixLinearNs2044 C σ.1 y y (a σ) ∧ IsMatrixLinearExistsPred296 σ.1 τ (b σ) := by
  choose a ha using fun σ : IsPolynomialRingsEqPred380 k' => witt_subspace_eq_lem_3200 (p := l) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z m => σ.2 z (le m)
  choose v v1 v2 using fun σ : IsPolynomialRingsEqPred380 k' => h σ σ.2
  choose b hb using fun σ => poly_supp_coeff_exists_lem (l := l) (v1 σ)
  have o := (MatrixLinearNs2372.CoreArithmeticNs4000.core_arithmetic_eq_lem_4188 l1 sqrtNormIntegralDef g).2 1 τ (v1 1).src (.inl (MatrixLinearNs2372.MatrixLinearNs1854.matrix_zmod_iff_lem_8.2 rfl))
  rw [(sqrtNormIntegralDef g).1, show combinatoricsGraphDef_32 (1 : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g).1 = 1 from Matrix.map_one _ rfl rfl, ((sqrtNormIntegralDef g).2.2.1 τ).1] at o
  exact ⟨⟨⟨a, witt_subspace_eq_lem_3436 (ha 1) (by simpa [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248] using mk_one (C := C) (p := l) i.1 (one_mem _))⟩, fun σ σ' =>
    witt_subspace_eq_lem_3436 (ha _) (artin_galois_eq_lem_122 (ha σ') (ha σ))⟩, ⟨⟨b, matrix_zmod_exists_lem_10 fun j => (witt_subspace_exists_lem_34 l1 sqrtNormIntegralDef ⟨_, v1 1, v2 1, hb 1⟩ o (MatrixLinearNs2372.MatrixLinearNs1854.matrix_zmod_iff_lem_8.2 rfl) j).trans
      ((map_one _).trans (map_one _).symm)⟩, fun σ σ' => matrix_zmod_exists_lem_10 fun j => (witt_subspace_exists_lem_34 l1 sqrtNormIntegralDef ⟨_, v1 _, v2 _, hb _⟩
        ((MatrixLinearNs2372.CoreArithmeticNs4000.core_arithmetic_eq_lem_4188 l1 sqrtNormIntegralDef g).1 _ _ _ _ _ _ _ (v1 σ') (v1 σ)) (MatrixLinearNs2372.MatrixLinearNs1854.matrix_zmod_iff_lem_8.2 (by
          rw [map_mul, MatrixLinearNs2372.MatrixLinearNs1854.matrix_zmod_iff_lem_8.1 (v2 σ), MatrixLinearNs2372.MatrixLinearNs1854.matrix_zmod_iff_lem_8.1 (v2 σ'), ← map_mul, mul_one])) j).trans (by
            simp only [map_mul, hb])⟩, fun σ => ⟨ha σ, _, v1 σ, v2 σ, hb σ⟩⟩
end
def matrixDetDef_42 : ℤ_[l] →+* ℂ := P.j.comp Coe.ringHom
lemma witt_subspace_exists_lem_104 (a : ℤ_[l]) : matrixDetDef_42 P a ∈ P.O := (P.int a).2 a.2
lemma finrankSubmoduleDef_8 (z : ℂ) : ∃ j, (l : ℂ) ^ j * z ∈ P.O := by
  have m : ∀ j, (l : ℂ) ^ j ∈ P.O := fun j => pow_mem (natCast_mem _ l) j
  let V := P.O.ofLE ⟨⟨⟨⟨{z | ∃ j, (l : ℂ) ^ j * z ∈ P.O}, fun ⟨i, p⟩ ⟨j, q⟩ => ⟨i + j, by
    rw [pow_add, mul_mul_mul_comm]; exact mul_mem p q⟩⟩, 0, by simp⟩, fun ⟨i, p⟩ ⟨j, q⟩ => ⟨i + j, by
      convert add_mem (mul_mem (m j) p) (mul_mem (m i) q) using 1; ring⟩, 0, by simp⟩, fun ⟨i, p⟩ => ⟨i, by
        rw [mul_neg]; exact neg_mem p⟩⟩ fun z h => ⟨0, by rwa [pow_zero, one_mul]⟩
  have f : ∀ x : P.j.fieldRange, x.1 ∈ V := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨j, h⟩ := pow_unbounded_of_one_lt ‖x‖ (Nat.one_lt_cast.2 hl.out.one_lt)
    refine ⟨j, ?_⟩
    rw [← map_natCast P.j, ← map_pow, ← map_mul, P.int, norm_mul, norm_pow, Padic.norm_p, inv_pow]
    exact inv_mul_le_one_of_le₀ h.le (by positivity)
  exact (IsIntegrallyClosed.isIntegral_iff.1 ((P.alg z).isIntegral.map_of_comp_eq (T := V) (P.j.fieldRange.subtype.codRestrict V f)
    (RingHom.id ℂ) rfl)).elim fun b e => (show b.1 = z from e) ▸ b.2
omit hl in
lemma zmod_iff_lem_94 {N : ℕ} {x z : IsPolynomialRingsEqPred490 n ℤ} : (∀ i, (N : ℤ) ∣ (x - z) i) ↔ matrix_linear_eq_of_matrix_lem_1332 (ZMod N) x = matrix_linear_eq_of_matrix_lem_1332 (ZMod N) z := MatrixLinearNs806.MatrixLinearNs1940.zmod_iff_lem_90
omit hl in
lemma zmod_eq_lem_1138 (R : Type) [CommRing R] (A : CoreArithmeticNs1920 n ℤ) (x : IsPolynomialRingsEqPred490 n ℤ) : matrix_linear_eq_of_matrix_lem_1332 R (A *ᵥ x) = A.map (Int.castRingHom R) *ᵥ matrix_linear_eq_of_matrix_lem_1332 R x := sum_eq_lem_322 _ A x
lemma zmodZmodDef {j : ℕ} {w : CoreArithmeticNs1920 D.n ℤ} (h : matrix_linear_exists_lem_470 j a = separable_eq_lem_16 _ w) (x : IsPolynomialRingsEqPred490 D.n ℤ) : toZModPow j ∘ (a *ᵥ matrix_linear_eq_of_matrix_lem_1332 ℤ_[l] x) = matrix_linear_eq_of_matrix_lem_1332 _ (w *ᵥ x) := by
  rw [sum_eq_lem_322, artin_galois_eq_lem_1086, zmod_eq_lem_1138]
  exact congrArg (· *ᵥ _) h
lemma core_arithmetic_eq_lem_24842 {x z : IsPolynomialRingsEqPred490 n ℤ_[l]} (h : ∀ j, toZModPow j ∘ x = toZModPow j ∘ z) : x = z :=
  funext fun i => ext_of_toZModPow.1 fun j => congrFun (h j) i
lemma witt_subspace_le_lem_330 (a : CoreArithmeticNs1920 n ℤ_[l]) (x : IsPolynomialRingsEqPred490 n ℤ) : a.map (matrixDetDef_42 P) *ᵥ matrix_linear_eq_of_matrix_lem_1332 ℂ x = matrixDetDef_42 P ∘ (a *ᵥ matrix_linear_eq_of_matrix_lem_1332 _ x) := by rw [sum_eq_lem_322, artin_galois_eq_lem_1086]; rfl
lemma core_arithmetic_prop_of_tendsto_lem_2 (core_arithmetic_eq_lem_19620 : MatrixLinearNs806.IsMatrixLinearEqPred1416) (t : D.CoreArithmeticNs236 U y) (m : MatrixLinearNs2044 C σ y y a) : core_arithmetic_le_lem U ≤ (core_arithmetic_le_lem U).comap (a.map (matrixDetDef_42 P)).mulVecLin := by
  obtain ⟨w, m, r⟩ := mk_iff.1 m
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := IsAbsExistsPred10 U
  refine submodule_iff_lem_14.2 fun x hx => ?_
  have e : deriv_coeff_abs_mem_lem Q *ᵥ a *ᵥ matrix_linear_eq_of_matrix_lem_1332 ℤ_[l] x = a *ᵥ matrix_linear_eq_of_matrix_lem_1332 ℤ_[l] x := core_arithmetic_eq_lem_24842 fun j => by
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := core_arithmetic_eq_lem_19620 D C σ y w U m t _ (idealSumDef (p := l) (j := j)) x hx
    rw [sum_eq_lem_322, zmodZmodDef (r j), zmod_iff_lem_94.1 matrix_linear_ne_zero_lem_38, ← matrix_linear_exists_lem_470, matrix_zmod_iff_lem_10]
    exact (zmod_eq_lem_1138 _ Q z).symm.trans (congrArg _ (core_arithmetic_exists_lem_182 z matrix_linear_mem_lem_1776))
  change a.map (matrixDetDef_42 P) *ᵥ matrix_linear_eq_of_matrix_lem_1332 ℂ x ∈ core_arithmetic_le_lem U
  rw [witt_subspace_le_lem_330, ← e, sum_eq_lem_322, pi_eq_sum_univ' (matrixDetDef_42 P ∘ _), mulVec_sum]
  refine sum_mem fun i _ => ?_
  rw [mulVec_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [← sum_prod_eq_lem_184 (Int.castRingHom ℂ), show (matrixDetDef_42 P).mapMatrix (deriv_coeff_abs_mem_lem Q) = (Int.castRingHom ℂ).mapMatrix Q from
    Matrix.ext fun _ _ => map_intCast (matrixDetDef_42 P) _, ← sum_eq_lem_322]
  exact submodule_iff_lem_14.1 le_rfl _ (witt_subspace_eq_lem_336 _)
lemma witt_subspace_le_lem_102 (t1 : IsMatrixLinearEqPred1402) (m : MatrixLinearNs2044 C σ y y a) : core_arithmetic_le_lem (submoduleDef_176 y) ≤ (core_arithmetic_le_lem (submoduleDef_176 y)).comap (a.map (matrixDetDef_42 P)).mulVecLin := by
  obtain ⟨w, m', r⟩ := mk_iff.1 m
  refine submodule_iff_lem_14.2 fun x hx => ?_
  change a.map (matrixDetDef_42 P) *ᵥ matrix_linear_eq_of_matrix_lem_1332 ℂ x ∈ core_arithmetic_le_lem (submoduleDef_176 y)
  rw [witt_subspace_le_lem_330, show a *ᵥ matrix_linear_eq_of_matrix_lem_1332 ℤ_[l] x = matrix_linear_eq_of_matrix_lem_1332 ℤ_[l] x from core_arithmetic_eq_lem_24842 fun j => by
    rw [zmodZmodDef (r j), artin_galois_eq_lem_1086]
    exact zmod_iff_lem_94.1 fun i => t1 D C σ y w m' x (matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 hx.2) y (matrix_linear_eq_lem_13516 (matrix_linear_mem_lem_710 m).1).2.2) _ i idealSumDef, artin_galois_eq_lem_1086]
  exact submodule_iff_lem_14.1 le_rfl _ hx
lemma norm_iff_lem_30 {j : ℕ} {a b : CoreArithmeticNs1920 n ℤ_[l]} : (∀ i i', ‖matrix_linear_prop_lem_28 a i i' - matrix_linear_prop_lem_28 b i i'‖ ≤ ((l : ℝ) ^ j)⁻¹) ↔ matrix_linear_exists_lem_470 j a = matrix_linear_exists_lem_470 j b := by
  rw [ideal_matrix_norm_iff_lem, _root_.zpow_neg, zpow_natCast]; rfl
lemma submodule_exists_lem_90 (s : σ ∈ IsPolynomialRingsEqPred380 k) (m : MatrixLinearNs2044 C σ y y a) : tensorLiouvilleDef_12 C k y P ≤ (tensorLiouvilleDef_12 C k y P).comap (a.map (matrixDetDef_42 P)).mulVecLin := Submodule.span_le.2 (by
  rintro _ ⟨u, G, x, ⟨σ', s', m'⟩, t, ⟨g1, g2⟩, rfl⟩
  obtain ⟨G, rfl⟩ : ∃ G₀, G = matrix_linear_prop_lem_28 G₀ := ⟨fun i i' => ⟨G i i', sub_add_cancel (G i i') (u (l ^ 0) i i') ▸
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa using t 0 i i') (Padic.norm_int_le_one _))⟩, rfl⟩
  obtain ⟨a', m₁, e⟩ := artin_galois_ne_zero_lem_100 m
  replace e := mul_eq_one_comm.1 e
  obtain ⟨w, m₂, r⟩ := mk_iff.1 (artin_galois_eq_lem_122 (artin_galois_eq_lem_122 m₁ (mk_iff.2 ⟨u, m', fun j => ((norm_iff_lem_30 (b := deriv_coeff_abs_mem_lem _)).1 (t j)).trans (matrix_zmod_iff_lem_10 _)⟩)) m)
  have q : ∀ a b : CoreArithmeticNs1920 D.n ℤ_[l], matrix_linear_prop_lem_28 (a * b) = matrix_linear_prop_lem_28 a * matrix_linear_prop_lem_28 b := fun a b => Matrix.map_mul (f := Coe.ringHom)
  have witt_subspace_eq_lem_336 : matrix_linear_prop_lem_28 (1 : CoreArithmeticNs1920 D.n ℤ_[l]) = 1 := Matrix.map_one _ rfl rfl
  have e' : matrix_linear_prop_lem_28 a * matrix_linear_prop_lem_28 a' = 1 := by rw [← q, e, witt_subspace_eq_lem_336]
  refine Submodule.subset_span ⟨w, _, matrix_linear_prop_lem_28 a *ᵥ x, ⟨_, mul_mem s (mul_mem (show σ' ∈ IsPolynomialRingsEqPred380 k from s') (inv_mem s)), m₂⟩,
    fun j => (norm_iff_lem_30 (b := deriv_coeff_abs_mem_lem _)).2 ((r j).trans (matrix_zmod_iff_lem_10 _).symm), ⟨?_, ?_⟩, (sum_eq_lem_322 P.j (matrix_linear_prop_lem_28 a) x).symm⟩
  · rw [← witt_subspace_eq_lem_336] at g1 ⊢
    exact norm_iff_lem_30.2 (by rw [map_mul, map_mul, norm_iff_lem_30.1 g1, map_one, one_mul, ← map_mul, e, map_one])
  rw [show ad D.L ℚ_[l] (matrix_linear_prop_lem_28 a *ᵥ x) = matrix_linear_prop_lem_28 a * ad D.L ℚ_[l] x * matrix_linear_prop_lem_28 a' from (artin_galois_eq_lem_9362 Coe.ringHom (witt_subspace_eq_lem_380 m).2).matrix_linear_eq_lem_11628 e' x]
  convert (g2.mul_left (matrix_linear_prop_lem_28 a)).mul_right (matrix_linear_prop_lem_28 a') using 2 with i
  rw [mul_smul_comm, smul_mul_assoc, show matrix_linear_prop_lem_28 (a * (G * a')) - 1 = matrix_linear_prop_lem_28 a * (matrix_linear_prop_lem_28 G - 1) * matrix_linear_prop_lem_28 a' by
    rw [q, q, mul_sub, sub_mul, mul_one, e', mul_assoc]]
  exact congrArg _ (Units.conj_pow ⟨_, _, e', mul_eq_one_comm.1 e'⟩ _ _))
omit hl in
lemma witt_subspace_eq_lem_3280 : core_arithmetic_le_lem (U ⊔ V) = core_arithmetic_le_lem U ⊔ core_arithmetic_le_lem V := le_antisymm (submodule_le_lem_38 fun x m => by
  obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 m
  rw [matrix_linear_eq_lem_13676, matrix_linear_eq_lem_11858, map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨u, p, rfl⟩) (Submodule.subset_span ⟨v, q, rfl⟩))
  (sup_le (Submodule.span_mono (Set.image_mono fun _ => Submodule.mem_sup_left))
    (Submodule.span_mono (Set.image_mono fun _ => Submodule.mem_sup_right)))
lemma polynomial_rings_prop_lem_2038 (core_arithmetic_eq_lem_19620 : MatrixLinearNs806.IsMatrixLinearEqPred1416) (t1 : IsMatrixLinearEqPred1402) (d : CoreArithmeticNs518 y U V) (s : σ ∈ IsPolynomialRingsEqPred380 k) (m : MatrixLinearNs2044 C σ y y a) :
    matrixLinearDef_1370 C k y P ⊔ core_arithmetic_le_lem V ≤ (matrixLinearDef_1370 C k y P ⊔ core_arithmetic_le_lem V).comap (a.map (matrixDetDef_42 P)).mulVecLin := by
  have mvpoly_poly_ideal_mem_lem_34 : ∀ {A B : CoreArithmeticNs3798 D.n ℂ}, A ≤ A.comap (a.map (matrixDetDef_42 P)).mulVecLin → B ≤ B.comap (a.map (matrixDetDef_42 P)).mulVecLin →
      A ⊔ B ≤ (A ⊔ B).comap (a.map (matrixDetDef_42 P)).mulVecLin := fun p q =>
    sup_le (p.trans (Submodule.comap_mono le_sup_left)) (q.trans (Submodule.comap_mono le_sup_right))
  refine mvpoly_poly_ideal_mem_lem_34 ?_ (core_arithmetic_prop_of_tendsto_lem_2 P core_arithmetic_eq_lem_19620 d.1.1 m)
  rw [matrixLinearDef_1370, ← d.2.2.1, witt_subspace_eq_lem_3280]
  exact inf_le_inf (mvpoly_poly_ideal_mem_lem_34 (core_arithmetic_prop_of_tendsto_lem_2 P core_arithmetic_eq_lem_19620 d.1.1 m) (core_arithmetic_prop_of_tendsto_lem_2 P core_arithmetic_eq_lem_19620 d.2.1 m)) (mvpoly_poly_ideal_mem_lem_34 (submodule_exists_lem_90 P s m) (witt_subspace_le_lem_102 P t1 m))
omit hl in
lemma polynomial_rings_ne_zero_of_matrix_abs_lem {m : ℕ} (h : ∀ a, submoduleDef_248 a ∈ U → ∃ A, combinatoricsGraphDef_32 A = (m : ℚ) • ρ (submoduleDef_248 a)) : ∃ B : Fin D.n → AbelianHeightsNs14 g ℤ,
    (∀ a, submoduleDef_248 a ∈ U → combinatoricsGraphDef_32 (core_arithmetic_le_lem_14 ℤ B a) = (m : ℚ) • ρ (submoduleDef_248 a)) ∧ ∀ x ∈ core_arithmetic_le_lem U, core_arithmetic_le_lem_14 ℂ B x = (m : ℂ) • coreArithmeticDef_1672 ρ ℂ x := by
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := IsAbsExistsPred10 U
  choose B hB using fun i => h _ (witt_subspace_eq_lem_336 (Pi.single i 1))
  have e : ∀ a, submoduleDef_248 a ∈ U → combinatoricsGraphDef_32 (core_arithmetic_le_lem_14 ℤ B a) = (m : ℚ) • ρ (submoduleDef_248 a) := fun a p => by
    rw [MatrixLinearNs806.MatrixLinearNs812.matrix_linear_eq_lem_8846, ← congrArg (fun a => ρ (submoduleDef_248 a)) (core_arithmetic_exists_lem_182 a p), MatrixLinearNs806.matrix_linear_eq_of_matrix_lem_974]
    exact LinearMap.congr_fun (g := (m : ℚ) • ρ ∘ₗ (MatrixLinearNs806.matrixMatrixDef_106 Q).mulVecLin) ((Pi.basisFun ℚ _).ext fun i => by
      rw [Pi.basisFun_apply, MatrixLinearNs806.MatrixLinearNs812.matrix_linear_eq_lem_12418, hB, MatrixLinearNs806.matrix_linear_eq_of_matrix_lem_974, show submoduleDef_248 (Pi.single i 1) = _ from sum_prod_eq_lem_184 (Int.castRingHom ℚ) i]; rfl) _
  refine ⟨B, e, (submodule_iff_lem_14 (W := LinearMap.eqLocus (core_arithmetic_le_lem_14 ℂ B) ((m : ℂ) • coreArithmeticDef_1672 ρ ℂ))).2 fun a p => ?_⟩
  change core_arithmetic_le_lem_14 ℂ B _ = (m : ℂ) • coreArithmeticDef_1672 ρ ℂ _
  rw [matrix_linear_eq_of_matrix_lem_1332, ← matrix_eq_lem_768, ← matrix_linear_eq_of_matrix_lem_1332, ← submodule_iff_lem_12, matrix_eq_lem_1794, matrix_eq_lem_1150]
  ext i j
  simpa [combinatoricsGraphDef_32] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun (e a p) i) j)
lemma matrix_linear_eq_lem_6714 (core_arithmetic_eq_lem_19620 : MatrixLinearNs806.IsMatrixLinearEqPred1416) (t : D.CoreArithmeticNs236 U y) {m : ℕ} (m0 : m ≠ 0) (h : ∀ a, submoduleDef_248 a ∈ U → ∃ A, combinatoricsGraphDef_32 A = (m : ℚ) • ρ (submoduleDef_248 a))
    (matrix_eq_lem_2602 : MatrixLinearNs2044 C σ y y a) {u v} (mu : C.SchemesCurvesNs244 σ y y u) (hb : ∀ j, polynomial_rings_eq_lem_3886 j b = MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_exists_lem_470 _ (v (l ^ j))) (complex_analytic_eq_lem_432 : WittSubspaceMainNs U ρ u v) :
    ∀ x ∈ core_arithmetic_le_lem U, b.map (matrixDetDef_42 P) * coreArithmeticDef_1672 ρ ℂ x = coreArithmeticDef_1672 ρ ℂ (a.map (matrixDetDef_42 P) *ᵥ x) * b.map (matrixDetDef_42 P) := fun x hx => by
  obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem h
  obtain ⟨d, d0, complex_analytic_eq_lem_432⟩ := complex_analytic_eq_lem_432
  refine smul_right_injective _ ((Nat.cast_ne_zero (R := ℂ)).2 m0) (show (m : ℂ) • _ = (m : ℂ) • _ from ?_)
  rw [← mul_smul_comm, ← polynomial_rings_eq_lem_4406 x hx, ← smul_mul_assoc, ← polynomial_rings_eq_lem_4406 (a.map (matrixDetDef_42 P) *ᵥ x) (core_arithmetic_prop_of_tendsto_lem_2 P core_arithmetic_eq_lem_19620 t matrix_eq_lem_2602 hx)]
  refine (submodule_iff_lem_14 (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (b.map (matrixDetDef_42 P)) ∘ₗ core_arithmetic_le_lem_14 ℂ B) (LinearMap.mulRight ℂ (b.map (matrixDetDef_42 P)) ∘ₗ
    core_arithmetic_le_lem_14 ℂ B ∘ₗ (a.map (matrixDetDef_42 P)).mulVecLin))).2 (fun x hx => ?_) hx
  have e : d • (b * core_arithmetic_le_lem_14 _ B (matrix_linear_eq_of_matrix_lem_1332 _ x)) = d • (core_arithmetic_le_lem_14 _ B (a *ᵥ matrix_linear_eq_of_matrix_lem_1332 _ x) * b) := (matrix_zmod_exists_lem_10 fun j => by
    have MatrixLinearNs996 := Nat.mul_pos d0 (idealSumDef (p := l) (j := j))
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := core_arithmetic_eq_lem_19620 D C σ y u U mu t _ MatrixLinearNs996 x hx
    have c : ∀ x, submoduleDef_248 x ∈ U → submoduleDef_248 (m • x) ∈ U ∧ combinatoricsGraphDef_32 (d • core_arithmetic_le_lem_14 ℤ B x) = (d : ℚ) • ρ (submoduleDef_248 (m • x)) := fun x p => by
      rw [show submoduleDef_248 (m • x) = (m : ℚ) • submoduleDef_248 x from funext fun i => by simp [submoduleDef_248], map_smul, ← mvpoly_poly_eq_lem_1986 x p]
      exact ⟨U.smul_mem _ p, MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_1510 d _⟩
    have := MatrixLinearNs2372.MatrixLinearNs1854.matrix_zmod_iff_lem_8.1 (complex_analytic_eq_lem_432 _ idealSumDef _ _ _ _ (c x hx).1 (c z matrix_linear_mem_lem_1776).1 (fun i => by
      rw [mulVec_smul, ← smul_sub]; exact (matrix_linear_ne_zero_lem_38 i).mul_left m) (c x hx).2 (c z matrix_linear_mem_lem_1776).2)
    have r : ∀ x, polynomial_rings_eq_lem_3886 j (core_arithmetic_le_lem_14 _ B x) = core_arithmetic_le_lem_14 _ B (toZModPow (p := l) j ∘ x) := fun x => matrix_eq_lem_768 _ x
    have r' : ∀ x, MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_exists_lem_470 (l ^ j) (core_arithmetic_le_lem_14 _ B x) = core_arithmetic_le_lem_14 _ B (matrix_linear_eq_of_matrix_lem_1332 _ x) := fun x => matrix_eq_lem_768 _ x
    simp only [map_mul, map_nsmul, mul_smul_comm, smul_mul_assoc, r, r', hb, artin_galois_eq_lem_1086] at this ⊢
    rwa [zmodZmodDef (core_arithmetic_eq_lem_17568 matrix_eq_lem_2602 mu MatrixLinearNs996 (dvd_mul_left _ _) MatrixLinearNs806.artin_galois_eq_lem_6518), zmod_iff_lem_94.1 fun i => (Int.natCast_dvd_natCast.2 (dvd_mul_left _ d)).trans (matrix_linear_ne_zero_lem_38 i)])
  replace e : b * core_arithmetic_le_lem_14 _ B (matrix_linear_eq_of_matrix_lem_1332 _ x) = core_arithmetic_le_lem_14 _ B (a *ᵥ matrix_linear_eq_of_matrix_lem_1332 _ x) * b :=
    Matrix.ext fun p q => smul_right_injective ℤ_[l] d0.ne' (congrFun (congrFun e p) q)
  change b.map (matrixDetDef_42 P) * core_arithmetic_le_lem_14 ℂ B (matrix_linear_eq_of_matrix_lem_1332 ℂ x) = core_arithmetic_le_lem_14 ℂ B (a.map (matrixDetDef_42 P) *ᵥ matrix_linear_eq_of_matrix_lem_1332 ℂ x) * b.map (matrixDetDef_42 P)
  rw [witt_subspace_le_lem_330, ← artin_galois_eq_lem_1086 (matrixDetDef_42 P), ← matrix_eq_lem_768, ← matrix_eq_lem_768, ← Matrix.map_mul, ← Matrix.map_mul, e]
lemma tac_step_34 {M : Submodule ℤ_[l] (AbelianHeightsNs14 g ℤ_[l])} (h : ∀ j, ∃ B ∈ M, polynomial_rings_eq_lem_3886 j b = polynomial_rings_eq_lem_3886 j B) : b ∈ M :=
  (Submodule.Quotient.mk_eq_zero M).1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := AbelianHeightsNs14 g ℤ_[l] ⧸ M) (Ideal.span {(l : ℤ_[l])})
    (Ideal.span_singleton_ne_top p_nonunit)).le ((Submodule.mem_iInf _).2 fun j => by
      obtain ⟨B, m, e⟩ := h j
      obtain ⟨c, e⟩ := ideal_matrix_zmod_exists_lem e
      rw [eq_add_of_sub_eq e, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero M).2 m, add_zero, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) j) trivial))
variable (U ρ τ k) in
def IsMultiplicativeSpectrumPoint (t : ℕ) : Prop := MatrixLinearNs2372.SchemesCurvesNs30 (ρ '' U) t ∧ ∀ A, combinatoricsGraphDef_32 A ∈ ρ '' U → ∀ N, 0 < N → ∃ B ∈ AddSubgroup.closure
  {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ v ∧ MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1 ∧ w = v N}, MatrixLinearNs2372.TensorLiouvilleNs68 N (t • A) B
lemma artin_galois_le_of_submodule_sum_lem (l1 : MatrixLinearNs2372.coefficientNorm) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) {t : ℕ} (h : IsMultiplicativeSpectrumPoint U ρ τ k t) {W : Submodule P.O (AbelianHeightsNs14 g ℂ)}
    (w : ∀ σ ∈ IsPolynomialRingsEqPred380 k, ∀ v, MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ v → ∃ b, IsMatrixLinearExistsPred296 σ τ b ∧ b.map (matrixDetDef_42 P) ∈ W) :
    ∀ x ∈ core_arithmetic_le_lem U, IsMatrixMemPred10 P.O (coreArithmeticDef_1672 ρ ℂ x) → (t : ℂ) • coreArithmeticDef_1672 ρ ℂ x ∈ W := fun x hx o => by
  let φ : AbelianHeightsNs14 g ℚ →ₗ[ℚ] artinGaloisDef_1040 g × artinGaloisDef_1040 g → ℚ := ⟨⟨fun A p => A p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := IsAbsExistsPred10 (U.map (φ ∘ₗ ρ))
  let M : Submodule ℤ_[l] (AbelianHeightsNs14 g ℤ_[l]) := ⟨W.toAddSubmonoid.comap (matrixDetDef_42 P).mapMatrix, fun c b m => show (c • b).map (matrixDetDef_42 P) ∈ W from Set.mem_of_eq_of_mem
    (Matrix.map_smul' (matrixDetDef_42 P) c b (map_mul (matrixDetDef_42 P))) (W.smul_mem ⟨_, witt_subspace_exists_lem_104 P c⟩ m)⟩
  have r : ∀ j A, polynomial_rings_eq_lem_3886 j ((Int.castRingHom ℤ_[l]).mapMatrix A) = MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_exists_lem_470 (g := g) _ A := fun j A => Matrix.ext fun _ _ => map_intCast (toZModPow j) _
  have k : ∀ A, combinatoricsGraphDef_32 A ∈ ρ '' U → (t : ℂ) • A.map (Int.cast : ℤ → ℂ) ∈ W := fun A m => by
    have : (Int.castRingHom ℤ_[l]).mapMatrix (t • A) ∈ M := tac_step_34 fun j => by
      obtain ⟨B, m, e⟩ := h.2 A m _ (idealSumDef (p := l) (j := j))
      obtain ⟨b, p, q⟩ := (AddSubgroup.closure_le ((M.toAddSubgroup.map (polynomial_rings_eq_lem_3886 j).toAddMonoidHom).comap
        (MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_exists_lem_470 (l ^ j)).toAddMonoidHom)).2 (by
          rintro _ ⟨σ, v, s, m, c, rfl⟩
          exact (w σ s v m).imp fun b p => ⟨p.2, witt_subspace_exists_lem_34 l1 sqrtNormIntegralDef p.1 m c j⟩) m
      exact ⟨b, p, (r j _).trans ((MatrixLinearNs2372.MatrixLinearNs1854.matrix_zmod_iff_lem_8.1 e).trans q.symm)⟩
    exact Set.mem_of_eq_of_mem (y := (matrixDetDef_42 P).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (t • A))) (Matrix.ext fun i j =>
      ((map_intCast (matrixDetDef_42 P) (t * A i j)).trans ((Int.cast_mul _ _).trans (congrArg (· * _) (Int.cast_natCast t)))).symm) this
  have e : coreArithmeticDef_1672 ρ ℂ x = ∑ q : artinGaloisDef_1040 g × artinGaloisDef_1040 g, coreArithmeticDef_1672 ρ ℂ x q.1 q.2 • (of fun i j => Q (i, j) q).map (Int.cast : ℤ → ℂ) := by
    clear o
    induction hx using Submodule.span_induction with
    | mem x m =>
      obtain ⟨x, m, rfl⟩ := m
      obtain ⟨d, A, d0, e⟩ := MatrixLinearNs2372.CoreArithmeticNs4000.core_arithmetic_exists_lem_770 (ρ x)
      have e' : ∀ i j, (A i j : ℂ) = d * ρ x i j := fun i j => by
        simpa [combinatoricsGraphDef_32] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun e i) j)
      ext i j
      have := congrArg (Int.cast : ℤ → ℂ) (congrFun (core_arithmetic_exists_lem_182 (fun p => A p.1 p.2) ⟨(d : ℚ) • x, U.smul_mem _ m,
        congrArg φ ((map_smul _ _ _).trans e.symm)⟩) (i, j))
      simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, e', mul_left_comm _ (d : ℂ), ← Finset.mul_sum] at this
      simpa only [matrix_eq_lem_1794, matrix_eq_lem_1150, Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul, mul_comm] using
        (mul_left_cancel₀ (Nat.cast_ne_zero.2 d0.ne') this).symm
    | zero => simp
    | add x z _ _ p q => simpa only [map_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib] using congrArg₂ (· + ·) p q
    | smul c x _ p => simpa only [map_smul, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] using congrArg (c • ·) p
  rw [e, Finset.smul_sum]
  refine sum_mem fun q _ => ?_
  rw [smul_comm]
  obtain ⟨u, m, e⟩ := witt_subspace_eq_lem_336 (Pi.single q 1)
  exact W.smul_mem ⟨_, o q.1 q.2⟩ (k _ ⟨u, m, Matrix.ext fun i j => (congrFun e (i, j)).trans (by simp [combinatoricsGraphDef_32])⟩)

end PureShimura.BinaryPolynomial.Ab
