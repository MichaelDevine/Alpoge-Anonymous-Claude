import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticEqPart3
import Proofs.CombinatoricsGraph.CoreArithmeticNs1874MatrixLinearNs44
import Proofs.CoreArithmetic.CoreArithmeticNs3912Mul
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
variable {i j i' j' : Fin n} {m m' : ℤ} {ν ν' : Fin l → ℤ} {Λ : ArtinGaloisFramesNs l}

theorem MatrixLinearNs510.matrix_linear_eq_zero_lem_894 (c : MatrixLinearNs510 H i j m ν) (c' : MatrixLinearNs510 H i' j' m' ν') (h : H.wt i' ⬝ᵥ ν = 0) : H.wt i ⬝ᵥ ν' = 0 := by
  have a := c.sum_eq_lem_1672 ν'
  rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, c'.sum_eq_lem_1672, h, mul_zero] at a
  exact (mul_eq_zero.1 a.symm).resolve_left c.nat_deg_exists_lem_2.ne'
theorem Std.matrix_linear_eq_of_matrix_lem_4 (σ : Std H) (c : MatrixLinearNs510 H i j m ν) (c' : MatrixLinearNs510 H i' j' m' ν') (h : H.wt i' ⬝ᵥ ν = 2) (h' : H.wt i ⬝ᵥ ν' = 2) : i' = i := by
  obtain ⟨a, e⟩ := (σ.sum_eq_of_mvpoly_poly_lem c ⟨i', rfl⟩ (by omega)).1
  refine H.one _ _ (sub_eq_zero.1 (e ▸ by_contra fun z => ?_)) c'.polynomial_rings_prop_lem_12
  obtain ⟨_, _, η, d⟩ := σ.matrix_linear_exists_lem_1036 z
  have := d.two
  rw [e, sub_dotProduct, c.matrix_linear_eq_zero_lem_894 d (by rw [e, sub_dotProduct, h, c.two, sub_self]),
    c'.matrix_linear_eq_zero_lem_894 d (by rw [e, sub_dotProduct, h', c'.two, sub_self])] at this
  omega
theorem Std.deriv_val_exists_of_mvpoly_poly_lem (σ : Std H) (hi : H.wt i ≠ 0) : ∃ η, H.wt i ⬝ᵥ η = 1 := by
  have r := MatrixLinearNs2.core_arithmetic_eq_lem_14434 (Λ := ⊤) σ
  have nn : ∀ {a}, MatrixLinearProductsNs H 1 ⊤ (H.wt a) → 0 ≤ H.wt a := fun {a} h =>
    (σ.base.2 a).resolve_right fun c => h.2.2.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
  have k := fun v => σ.core_arithmetic_prop_lem_2778 r (v := v) (p := fun v => ∃ η, v ⬝ᵥ η = 1) (fun v s => by
    obtain ⟨a, rfl⟩ := s.1.1
    obtain ⟨_, _, η, d⟩ := σ.matrix_linear_exists_lem_1036 s.1.matrix_linear_ne_zero_of_matrix_lem_2
    obtain ⟨t, -, ht⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => 0) (g := fun t => H.wt a t * η t) (s := Finset.univ)
      (by rw [Finset.sum_const_zero]; exact two_pos.trans_eq d.two.symm)
    have h1 := pos_of_mul_pos_left ht
    have h2 := pos_of_mul_pos_right ht (nn s.1 t)
    refine ⟨Pi.single t 1, by_contra fun z => s.2 (Pi.single t 1) (-(Pi.single t 1 - H.wt a)) ⟨σ.base.1 t, trivial, by simp⟩
      ⟨σ.core_arithmetic_mem_lem_964 (σ.sum_eq_of_mvpoly_poly_lem d (σ.base.1 t) (by simpa using h2)).1, trivial, MatrixLinearNs2.val_le_lem_114 (fun u => ?_) fun e => z (by
        simp [← sub_eq_zero.1 (neg_eq_zero.1 e)])⟩ (by abel)⟩
    by_cases f : u = t
    · simpa [f] using Int.add_one_le_of_lt (h1 h2.le)
    · simpa [f] using nn s.1 u) fun i j m ν c _ v _ ⟨η, h⟩ => (polynomial_rings_eq_lem_2386 (norm_le_lem_972 (H.wt i) ν) η).imp fun _ e => by rw [← e, c.core_arithmetic_le_lem_14, h]
  exact (σ.det_eq_lem_342 r ⟨i, rfl⟩ trivial hi).elim (k _) fun a => let ⟨η, h⟩ := k _ a; ⟨-η, by simpa using h⟩
theorem core_arithmetic_mem_lem_298 (i) (a : R) : x H i a *ᵥ Pi.single i 1 = Pi.single i 1 := by
  simp only [x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, matrix_linear_eq_zero_lem_576, mulVec_zero, smul_zero, add_zero, one_mulVec]
theorem core_arithmetic_mem_lem_56 {M : Type} [Monoid M] [Finite M] {S : Submonoid M} {a b : M} (h : a ∈ S) (e : a * b = 1) (e' : b * a = 1) : b ∈ S :=
  (Submonoid.powers_le (P := S.comap (Units.coeHom M)) (n := ⟨a, b, e, e'⟩)).2 h
    (mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers _)))
variable (i j) in
def matrixLinearDef_28 (r : R) (h : IsPolynomialRingsEqPred490 n R) (M : CoreArithmeticNs1920 2 R) : IsPolynomialRingsEqPred490 n R := M 0 1 • Pi.single i 1 + (M 1 0 * r) • Pi.single j 1 + (M 0 0 - M 1 1) • h
variable (i j) in
def PolynomialRingsNs756 (r : R) (h : IsPolynomialRingsEqPred490 n R) : Submonoid (GL (Fin 2) R × CoreArithmeticNs1920 n R) where
  carrier := {a | ∀ M, a.2 *ᵥ matrixLinearDef_28 i j r h M = matrixLinearDef_28 i j r h (a.1.1 * M * a.1⁻¹.1)}
  one_mem' := fun M => by simp
  mul_mem' := fun a b M => by simp [← mulVec_mulVec, a _, b _, mul_assoc]
variable {F k : Type} [Field F] [Field k] {g : CoreArithmeticNs1920 n F} (γ : MatrixLinearNs2206 H F) (δ : CoreArithmeticNs654 H F) (c : MatrixLinearNs510 H i j m ν)
  (hΛ : ∀ a, H.wt a ≠ 0 → (H.wt a ∈ Λ ↔ a = i ∨ a = j))
include γ δ c hΛ
theorem MatrixLinearNs2206.sum_exists_of_lin_indep_lem (hg : g ∈ G H Λ ⊤) (e : ∀ a, a ≠ i → g a i = 0) : ∃ t ∈ T H ⊤, ∃ a, g = t * x H i a := by
  have mvpolyPolyIdealDef_138 : ∀ {a}, H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → a = i := fun {a} p q =>
    ((hΛ a (MatrixLinearNs2.matrix_linear_exists_lem_420 q.ne')).1 p).resolve_right fun f => by rw [f, c.core_arithmetic_eq_lem_9840] at q; omega
  have r : PolynomialRingsNs1660 H Λ ν := fun a p q => ((hΛ a p).1 q).elim (fun f => by rw [f, c.two]; omega) fun f => by rw [f, c.core_arithmetic_eq_lem_9840]; omega
  have up : ∀ {u : CoreArithmeticNs1920 n F}, u ∈ CoreArithmeticNs3786 H Λ ⊤ ν → ∃ a, u = x H i a := MatrixLinearNs2.matrix_linear_prop_lem_938 (P := fun u => ∃ a, u = x H i a) ⟨0, (matrix_linear_ne_zero_lem_14 i).symm⟩
    (fun a _ p b _ => ⟨b, by rw [mvpolyPolyIdealDef_138 p.1 p.2]⟩) (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, γ.coeff_abs_exists_lem_6 c.polynomial_rings_prop_lem_12 a b⟩)
  obtain ⟨u, u1, s, ⟨s1, w, s2, witt_subspace_eq_lem_2272⟩, v, v1, f⟩ := γ.core_arithmetic_exists_lem_752 r r hg
  obtain ⟨a, rfl⟩ := up u1
  obtain ⟨b, rfl⟩ := up v1
  obtain ⟨s', -, witt_subspace_eq_lem_3180, -⟩ := γ.matrix_linear_exists_lem_162 s1
  have h1 := congrArg (x H i (-a) *ᵥ ·) (MatrixLinearNs2.suppSumDef e)
  simp only [mulVec_smul, core_arithmetic_mem_lem_298] at h1
  rw [mulVec_mulVec, show x H i (-a) * g = s * x H i b by
    rw [f, ← mul_assoc, ← mul_assoc, γ.coeff_abs_exists_lem_6 c.polynomial_rings_prop_lem_12, neg_add_cancel, matrix_linear_ne_zero_lem_14, one_mul], ← mulVec_mulVec, core_arithmetic_mem_lem_298] at h1
  obtain ⟨z, hz⟩ := MatrixLinearNs2.matrix_exists_lem_158 witt_subspace_eq_lem_3180 i
  obtain rfl : z = i := by_contra fun q => hz (by simpa [q] using congrFun h1 z)
  have abelianHeightsDef_260 := γ.submodule_eq_lem_354.core_arithmetic_eq_lem_12296 r witt_subspace_eq_lem_2272 fun v p => by
    obtain ⟨y, rfl⟩ := p.1
    obtain rfl := mvpolyPolyIdealDef_138 p.2.1 p.2.2
    exact (not_not.1 (mt (s2 y y) hz) : _ = matrix_linear_eq_lem_166 w _) ▸ p
  obtain ⟨y, -, rfl⟩ := MatrixLinearNs2.coeff_iff_lem_50.1 (δ.tor (A := ⊤) (γ.matrix_linear_le_lem_1216 s1).1 witt_subspace_eq_lem_3180
    (fun p q t => s2 p q fun o => t (sub_eq_zero.2 (o.trans (LinearMap.congr_fun abelianHeightsDef_260 _)))) fun _ => trivial)
  exact ⟨_, MatrixLinearNs2.matrix_linear_mem_lem_2716 y, _, by rw [f, MatrixLinearNs2.matrix_linear_eq_lem_8562, mul_assoc, γ.coeff_abs_exists_lem_6 c.polynomial_rings_prop_lem_12]⟩
theorem MatrixLinearNs2206.ev (χ : F →+* k) (hg : g ∈ G H Λ ⊤) (e : ∀ a, a ≠ i → g a i = 0) {v : IsPolynomialRingsEqPred490 n k} {z : k} (v0 : v ≠ 0) (h : χ.mapMatrix g *ᵥ v = z • v) :
    ∃ y : Fˣ, χ y = z := by
  obtain ⟨_, t, a, rfl⟩ := γ.sum_exists_of_lin_indep_lem δ c hΛ hg e
  obtain ⟨y, -, rfl⟩ := MatrixLinearNs2.coeff_iff_lem_50.1 t
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := Set.exists_min_image {b | v b ≠ 0} (fun b => H.wt b ⬝ᵥ ν) (Set.toFinite _) (Function.ne_iff.1 v0)
  have := matrix_linear_exists_lem_472 (S'' := {u | H.wt b ⬝ᵥ ν < u ⬝ᵥ ν}) (S' := {u | H.wt b ⬝ᵥ ν ≤ u ⬝ᵥ ν}) (y := v) (submodule_mem_lem_108 (S := IsAbsLtPred38 ν) (i := i) (by simp [IsAbsLtPred38, c.two])
    (by simp [IsAbsLtPred38, c.two]) (χ a)) (fun p q => by_contra fun f => q (polynomial_rings_eq_lem_4406 p f))
    (fun p s q f => (lt_add_of_pos_of_le s f).trans_eq (add_dotProduct p q ν).symm) b (lt_irrefl (H.wt b ⬝ᵥ ν))
  rw [sub_mulVec, one_mulVec, Pi.sub_apply, sub_eq_zero] at this
  rw [map_mul, matrix_eq_lem_446 _ γ.two, ← mulVec_mulVec, MatrixLinearNs2.artin_galois_eq_lem_1714, RingHom.mapMatrix_apply, diagonal_map (map_zero χ)] at h
  have h' := congrFun h b
  rw [mulVec_diagonal, this] at h'
  exact ⟨_, mul_right_cancel₀ mvpoly_poly_eq_lem_1986 h'⟩
omit δ hΛ in
theorem MatrixLinearNs2206.matrix_linear_iff_lem_120 : ∃ (r : F) (h : IsPolynomialRingsEqPred490 n F), r ≠ 0 ∧ h i = 0 ∧ (∀ a, ∃ A : GL (Fin 2) F, A.1 = !![1, a; 0, 1] ∧ (A, x H i a) ∈ PolynomialRingsNs756 i j r h) ∧
    (∀ a, ∃ A : GL (Fin 2) F, A.1 = !![1, 0; a, 1] ∧ A⁻¹.1 = !![1, 0; -a, 1] ∧ (A, x H j (a * r)) ∈ PolynomialRingsNs756 i j r h) ∧
    ∀ (u : Fin l → Fˣ) (A : GL (Fin 2) F), A.1.IsDiag → A.1 0 0 = MatrixLinearNs2.complex_analytic_eq_lem_4 u (H.wt i) * A.1 1 1 → (A, MatrixLinearNs2.artin_galois_eq_lem_1714 H u) ∈ PolynomialRingsNs756 i j r h := by
  obtain ⟨p, hp, up⟩ := γ.coreArithmeticDef_20 (γ.artin_galois_exists_lem_268 c)
  have p0 := up.ne_zero
  have t0 := γ.two.ne_zero
  have q : ∀ s, ad H.L F (Pi.single s 1) *ᵥ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 = -((((H.wt s ⬝ᵥ ν : ℤ) : F) * p) • (Pi.single s 1 : IsPolynomialRingsEqPred490 n F)) := fun s => by
    rw [matrix_eq_lem_1910, MatrixLinearNs2.matrix_eq_lem_1490 c γ.two hp, MatrixLinearNs2.matrix_linear_eq_lem_9580]
  have witt_subspace_eq_lem_336 := q i
  have core_arithmetic_exists_lem_182 := q j
  have matrix_linear_ne_zero_lem_334 := matrix_eq_lem_1910 (L := H.L) (R := F) (Pi.single j 1) (Pi.single i 1)
  have core_arithmetic_exists_lem_1208 : ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 ∈ submoduleDef_222 H F {0} := matrix_linear_exists_lem_472 (matrix_linear_eq_zero_lem_1540 (S := {H.wt i}) rfl) (matrix_linear_eq_zero_lem_206 (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; exact c.matrix_linear_eq_lem_3368)
  rw [c.two] at witt_subspace_eq_lem_336
  rw [c.core_arithmetic_eq_lem_9840] at core_arithmetic_exists_lem_182
  refine ⟨p⁻¹, (2 * p)⁻¹ • ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1, inv_ne_zero p0, by rw [Pi.smul_apply, core_arithmetic_exists_lem_1208 i c.polynomial_rings_prop_lem_12, smul_zero],
    fun a => ⟨⟨!![1, a; 0, 1], !![1, -a; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩, rfl, fun M => ?_⟩,
    fun a => ⟨⟨!![1, 0; a, 1], !![1, 0; -a, 1], by simp [one_fin_two], by simp [one_fin_two]⟩, rfl, rfl, fun M => ?_⟩, fun u A d e M => ?_⟩
  iterate 2
    simp only [matrixLinearDef_28, x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_neg, matrix_linear_eq_zero_lem_576, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334,
      mulVec_zero, Units.inv_mk, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Ring.inverse_eq_inv']
    match_scalars <;> field_simp <;> ring
  have a1 := d (show (0 : Fin 2) ≠ 1 by decide)
  have a2 := d (show (1 : Fin 2) ≠ 0 by decide)
  have a3 := A.det_ne_zero
  have polynomial_rings_le_lem_1128 : MatrixLinearNs2.complex_analytic_eq_lem_4 u (H.wt j) = (MatrixLinearNs2.complex_analytic_eq_lem_4 u (H.wt i))⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← MatrixLinearNs2.matrix_linear_eq_lem_9764, c.matrix_linear_eq_lem_3368, MatrixLinearNs2.matrix_linear_eq_lem_5506])
  have polynomial_rings_le_lem_1056 := (MatrixLinearNs2.complex_analytic_eq_lem_4 u (H.wt i)).ne_zero
  rw [det_fin_two, a1, zero_mul, sub_zero] at a3
  have polynomial_rings_exists_lem_148 := right_ne_zero_of_mul a3
  simp only [matrixLinearDef_28, mulVec_add, mulVec_smul, show MatrixLinearNs2.artin_galois_eq_lem_1714 H u *ᵥ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 = ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 from funext fun a => by
    by_cases f : H.wt a = 0 <;> simp [MatrixLinearNs2.artin_galois_eq_lem_1714, mulVec_diagonal, f, MatrixLinearNs2.matrix_linear_eq_lem_5506, core_arithmetic_exists_lem_1208 a, -mulVec_single, -mulVec_mulVec]]
  simp only [MatrixLinearNs2.artin_galois_eq_lem_1714, MatrixLinearNs2.matrix_linear_eq_lem_9580, coe_units_inv, inv_def, adjugate_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, a1, a2, e, polynomial_rings_le_lem_1128, Units.val_inv_eq_inv_val, Ring.inverse_eq_inv', smul_eq_mul, mul_zero, sub_zero]
  match_scalars <;> field_simp <;> ring
omit γ δ c hΛ
variable {r : F} {h : IsPolynomialRingsEqPred490 n F} {A : GL (Fin 2) F}
theorem core_arithmetic_eq_lem_18448 (b : (A, g) ∈ PolynomialRingsNs756 i j r h) (e : A.1 1 0 = 0) (a) (f : a ≠ i) : g a i = 0 := by
  simpa [matrixLinearDef_28, Matrix.mul_apply, Fin.sum_univ_two, inv_def, adjugate_fin_two, e, f] using congrFun (b !![0, 1; 0, 0]) a
theorem IsAbsExistsPred342 (abelianHeightsDef_526 : r ≠ 0) (b : (A, g) ∈ PolynomialRingsNs756 i j r h) (e : A.1 0 1 = 0) (a) (f : a ≠ j) : g a j = 0 := by
  simpa [matrixLinearDef_28, Matrix.mul_apply, Fin.sum_univ_two, inv_def, adjugate_fin_two, e, f, abelianHeightsDef_526, mulVec_smul] using congrFun (b !![0, 0; 1, 0]) a
theorem polynomial_rings_dvd_of_mvpoly_poly_lem (mvpolyPolyAbsDef_78 : i ≠ j) (h0 : h i = 0) (b : (A, g) ∈ PolynomialRingsNs756 i j r h) (e : A.1 = !![1, 1; 0, 1]) (f : g i j = 0) : r = 0 := by
  simpa [matrixLinearDef_28, e, inv_def, adjugate_fin_two, det_fin_two, mulVec_smul, mvpolyPolyAbsDef_78, h0, f] using congrFun (b !![0, 0; 1, 0]) i
theorem core_arithmetic_eq_zero_of_det_lem {M : CoreArithmeticNs1920 2 F} {s : F} (e : (M - s • (1 : CoreArithmeticNs1920 2 F)).det = 0) (f : M 0 1 ≠ 0) :
    (!![1, 0; -((s - M 0 0) / M 0 1), 1] * M * !![1, 0; (s - M 0 0) / M 0 1, 1]) 1 0 = 0 := by
  simp only [det_fin_two, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at e
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  norm_num at e
  field_simp
  linear_combination -e
variable (F) in
def IsMatrixDetExistsPred12 : Prop := ∀ G : Subgroup (GL (Fin 2) F), (∀ g : GL (Fin 2) F, g.1.IsDiag → g ∈ G) →
  (∃ h ∈ G, h.1.trace ≠ 0 ∧ ∀ a : F, (h.1 - a • (1 : CoreArithmeticNs1920 2 F)).det ≠ 0) → G = ⊤
include γ δ c hΛ
theorem finrankSubmoduleDef_8 [Finite F] (convexMeasureDef_662 : IsMatrixDetExistsPred12 F) {S : Submonoid (CoreArithmeticNs1920 n F)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (χ : F →+* k) (hg : g ∈ S) {v : IsPolynomialRingsEqPred490 n k} {z : k}
    (v0 : v ≠ 0) (core_arithmetic_eq_lem_15176 : χ.mapMatrix g *ᵥ v = z • v) (no : ¬∃ y : Fˣ, χ y = z ^ 2) (a) : x H i a ∈ S := by
  obtain ⟨r, h, abelianHeightsDef_526, h0, a1, a2, a3⟩ := γ.matrix_linear_iff_lem_120 c
  obtain ⟨η, hη⟩ := γ.submodule_eq_lem_354.deriv_val_exists_of_mvpoly_poly_lem c.polynomial_rings_prop_lem_12
  have mvpolyPolyAbsDef_78 : i ≠ j := fun e => by have := c.core_arithmetic_eq_lem_9840; rw [← e, c.two] at this; omega
  have h_exists_hyp_242 : ¬∃ y : Fˣ, χ y = z := fun ⟨y, e⟩ => no ⟨y ^ 2, by simp [e]⟩
  have artin_galois_le_lem_818 : ∀ {A B g g'}, (A, g) ∈ PolynomialRingsNs756 i j r h → (B, g') ∈ PolynomialRingsNs756 i j r h → (A * B, g * g') ∈ PolynomialRingsNs756 i j r h := fun a b => mul_mem a b
  obtain ⟨A, hA⟩ := MatrixLinearNs2.matrix_linear_prop_lem_2156 (P := fun g => ∃ A, (A, g) ∈ PolynomialRingsNs756 i j r h)
    (fun u _ => ((isUnit_iff_isUnit_det (diagonal ![(MatrixLinearNs2.complex_analytic_eq_lem_4 u (H.wt i)).1, 1])).2 (by simp)).imp fun A e =>
      a3 u A (by rw [e]; exact isDiag_diagonal _) (by simp [e]))
    (fun b p q s _ => ((hΛ b p).1 q).elim (fun e => by rw [e]; exact (a1 s).imp fun _ f => f.2) fun e => by
      rw [e, ← div_mul_cancel₀ s abelianHeightsDef_526]; exact (a2 (s / r)).imp fun _ f => f.2.2)
    (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, artin_galois_le_lem_818 p q⟩) (h1 hg)
  obtain ⟨S', hS⟩ : ∃ S' : Subgroup (GL (Fin 2) F), ∀ B, B ∈ S' ↔ ∃ y ∈ S, (B, y) ∈ PolynomialRingsNs756 i j r h :=
    ⟨⟨⟨⟨{B | ∃ y ∈ S, (B, y) ∈ PolynomialRingsNs756 i j r h}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, artin_galois_le_lem_818 b d⟩⟩, 1, one_mem _, one_mem _⟩,
      fun {B} b => core_arithmetic_mem_lem_56 b (mul_inv_cancel B) (inv_mul_cancel B)⟩, fun _ => .rfl⟩
  have g1 : ∀ B : GL (Fin 2) F, B.1.IsDiag → B ∈ S' := fun B d => by
    have polynomial_rings_le_lem_1128 := B.det_ne_zero
    rw [det_fin_two, d (show (0 : Fin 2) ≠ 1 by decide), zero_mul, sub_zero] at polynomial_rings_le_lem_1128
    exact (hS B).2 ⟨_, h2 (MatrixLinearNs2.matrix_linear_mem_lem_2716 _), a3 (fun s => Units.mk0 _ (div_ne_zero (left_ne_zero_of_mul polynomial_rings_le_lem_1128) (right_ne_zero_of_mul polynomial_rings_le_lem_1128)) ^ η s) B d
      (by rw [MatrixLinearNs2.sum_prod_mem_lem_58, hη, _root_.zpow_one, Units.val_mk0, div_mul_cancel₀ _ (right_ne_zero_of_mul polynomial_rings_le_lem_1128)])⟩
  have g2 : A.1.trace ≠ 0 := fun e => no (γ.ev δ c hΛ χ (h1 (mul_mem hg hg)) (core_arithmetic_eq_lem_18448 (artin_galois_le_lem_818 hA hA) (by
      rw [trace_fin_two] at e
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination A.1 1 0 * e)) v0 (by rw [map_mul, ← mulVec_mulVec, core_arithmetic_eq_lem_15176, mulVec_smul, core_arithmetic_eq_lem_15176, smul_smul, pow_two]))
  have coreArithmeticDef_2204 : ∀ s : F, (A.1 - s • (1 : CoreArithmeticNs1920 2 F)).det ≠ 0 := fun s e => h_exists_hyp_242 (by
    by_cases f : A.1 0 1 = 0
    · exact γ.ev δ c.symm (fun a b => (hΛ a b).trans or_comm) χ (h1 hg) (IsAbsExistsPred342 abelianHeightsDef_526 hA f) v0 core_arithmetic_eq_lem_15176
    have t := core_arithmetic_eq_zero_of_det_lem e f
    generalize (s - A.1 0 0) / A.1 0 1 = s at t
    obtain ⟨C, c1, -, c2⟩ := a2 s
    obtain ⟨D, d1, -, d2⟩ := a2 (-s)
    have k := (hΛ j c.matrix_linear_ne_zero_lem_6).2 (Or.inr rfl)
    have e1 := MatrixLinearNs2.matrix_linear_eq_lem_7682 γ.toArtinGaloisNs636 c.matrix_linear_ne_zero_lem_6 (s * r)
    rw [← neg_mul] at e1
    exact γ.ev δ c hΛ χ (mul_mem (mul_mem (matrix_linear_le_lem_2054 c.matrix_linear_ne_zero_lem_6 k trivial) (h1 hg)) (matrix_linear_le_lem_2054 c.matrix_linear_ne_zero_lem_6 k trivial))
      (core_arithmetic_eq_lem_18448 (artin_galois_le_lem_818 (artin_galois_le_lem_818 d2 hA) c2) (by rwa [Units.val_mul, Units.val_mul, c1, d1])) (v := χ.mapMatrix (x H j (-s * r)) *ᵥ v)
      (fun o => v0 (by rw [← one_mulVec v, ← map_one χ.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, o, mulVec_zero]))
      (by rw [mulVec_mulVec, ← map_mul, mul_assoc, e1, mul_one, map_mul, ← mulVec_mulVec, core_arithmetic_eq_lem_15176, mulVec_smul]))
  obtain ⟨B, mvpoly_poly_eq_lem_1986, -⟩ := a1 1
  obtain ⟨y, y2, core_arithmetic_le_lem_1694⟩ := (hS B).1 ((convexMeasureDef_662 S' g1 ⟨A, (hS A).2 ⟨g, hg, hA⟩, g2, coreArithmeticDef_2204⟩).ge (Subgroup.mem_top B))
  obtain ⟨t, t1, b, rfl⟩ := γ.sum_exists_of_lin_indep_lem δ c hΛ (h1 y2) (core_arithmetic_eq_lem_18448 core_arithmetic_le_lem_1694 (by simp [mvpoly_poly_eq_lem_1986]))
  obtain ⟨t', t2, -, matrix_linear_le_lem_2088⟩ := matrix_linear_exists_lem_478 t1
  have polynomial_rings_eq_lem_4406 := mul_mem (h2 t2) y2
  have matrix_linear_eq_lem_4104 : b ≠ 0 := fun e => by
    obtain ⟨d, rfl⟩ := matrix_linear_exists_lem_568 t1
    exact abelianHeightsDef_526 (polynomial_rings_dvd_of_mvpoly_poly_lem mvpolyPolyAbsDef_78 h0 core_arithmetic_le_lem_1694 mvpoly_poly_eq_lem_1986 (by rw [e, matrix_linear_ne_zero_lem_14, mul_one, diagonal_apply_ne _ mvpolyPolyAbsDef_78]))
  rw [← mul_assoc, matrix_linear_le_lem_2088, one_mul] at polynomial_rings_eq_lem_4406
  by_cases a0 : a = 0
  · rw [a0, matrix_linear_ne_zero_lem_14]; exact one_mem _
  have := mul_mem (mul_mem (h2 (MatrixLinearNs2.core_arithmetic_mem_lem_1110 η (Units.mk0 _ (div_ne_zero a0 matrix_linear_eq_lem_4104)))) polynomial_rings_eq_lem_4406) (h2 (MatrixLinearNs2.core_arithmetic_mem_lem_1110 (-η) (Units.mk0 _ (div_ne_zero a0 matrix_linear_eq_lem_4104))))
  rwa [matrix_linear_eq_zero_lem_672, mul_assoc, MatrixLinearNs2.combinatorics_graph_eq_lem_540, mul_one, hη, _root_.zpow_one, Units.val_mk0, div_mul_cancel₀ _ matrix_linear_eq_lem_4104] at this

end PureShimura.MatrixLinearNs1452
