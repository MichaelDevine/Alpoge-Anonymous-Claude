import Proofs.PolynomialRings.NPolynomialRings1302

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.N
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs1734.K CoreArithmeticNs1734.A
open PolynomialRingsNs280 hiding mk
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over)
open MvPolynomial (eval₂Hom)
open Ideal.Quotient (mk)

section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U : SchemesCurvesNs794 p W m} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {g g' G G' : CoreArithmeticNs1920 n A}
theorem polynomial_rings_exists_of_abs_lem_4 {ι : Type} [Fintype ι] (d : U.AbelianHeightsNs490) {𝒪 : ι → Set (U.S →+* W)} (h : U.CoreArithmeticNs3878 {z | ∃ i, z ∈ 𝒪 i}) : ∃ i, U.CoreArithmeticNs3878 (𝒪 i) := by
  by_contra! k
  simp only [SchemesCurvesNs794.CoreArithmeticNs3878, not_forall] at k
  choose f a b using k
  obtain ⟨i, -, t⟩ := Ideal.IsPrime.prod_mem_iff.1 (Ideal.mem_span_singleton.2 (h (∏ i, f i) fun z s ⟨i, o⟩ =>
    (a i z s o).trans (map_dvd z (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))))
  exact b i (Ideal.mem_span_singleton.1 t)
def linear_recurrence_eq_of_computable_lem (U : SchemesCurvesNs794 p W m) {τ : Fin m → U.S} (h : SchemesCurvesNs418 p (eval₂Hom U.j τ)) : SchemesCurvesNs794 p W m := ⟨U.S, U.j, τ, U.pad, h⟩
theorem has_sum_eq_lem_32 (h : ∀ k j, H.wt k ⬝ᵥ μ ≠ 1 → H.wt j ⬝ᵥ μ = 1 → g' k j = 0) : artin_galois_exists_of_poly_lem H μ (g * g') = artin_galois_exists_of_poly_lem H μ g * artin_galois_exists_of_poly_lem H μ g' := by
  refine (congrArg det (Matrix.ext fun i j => ?_)).trans (det_mul _ _)
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun i => H.wt i ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := Finset.univ) fun (k : {i // ¬ _}) _ => by rw [h k j k.2 j.2, mul_zero], add_zero]
  rfl
theorem polynomial_rings_iff_of_det_abs_lem (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (o : (p : A) = 0) (n : coreArithmeticDef_382 p H μ ⊤ G) (f : CoreArithmeticNs3732 H μ g) (u : IsUnit g.det) (f' : CoreArithmeticNs3732 H μ g')
    (u' : IsUnit g'.det) (h : G' * g = g' * G) : IsUnit (artin_galois_exists_of_poly_lem H μ G) ↔ IsUnit (artin_galois_exists_of_poly_lem H μ G') := by
  have k : ∀ {g g' : CoreArithmeticNs1920 _ A}, CoreArithmeticNs3732 H μ g' → artin_galois_exists_of_poly_lem H μ (g * g') = _ := fun f =>
    has_sum_eq_lem_32 fun k j a b => f k j (b ▸ (abs_le.1 (w k)).2.lt_of_ne a)
  have v : ∀ {g : CoreArithmeticNs1920 _ A}, CoreArithmeticNs3732 H μ g → IsUnit g.det → IsUnit (artin_galois_exists_of_poly_lem H μ g) := fun f u => .of_mul_eq_one_right _ (by
    rw [← k f, nonsing_inv_mul _ u, artin_galois_exists_of_poly_lem, submatrix_one _ Subtype.val_injective, det_one])
  obtain ⟨t, -, rfl⟩ := n
  have s := (k f).symm.trans ((congrArg _ h).trans (has_sum_eq_lem_32 fun k j a _ => by
    have := (abs_le.1 (w k)).2
    rw [coeffDef_30, diagonal_mul, o, zero_pow (by omega), zero_mul]))
  exact ⟨fun a => isUnit_of_mul_isUnit_left (s ▸ (v f' u').mul a :), fun a => isUnit_of_mul_isUnit_right (s ▸ a.mul (v f u) :)⟩
end

variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L L' L'' d j N : ℕ} {a a' : CoreArithmeticNs3552 e L} {b b' : CoreArithmeticNs3552 e L'} {c : CoreArithmeticNs3552 e L''}
  {α α' β β' : CoreArithmeticNs1920 D.n ℚ} {U : mvpolyPolySuppDef_14 e} {A : Type} [CommRing A] {y y' y'' : IsPolynomialRingsEqPred490 D.n ℝ} {k k' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {E E' : ArtinGaloisNs1316 e}
  {ξ : a.R →+* e.w.V} {val_fld_48 : a'.R →+* e.w.V} {Γ : CoreArithmeticNs1920 e.s.N e.w.V} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} 
  {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
theorem schemes_curves_eq_of_matrix_lem_26 {x : a.R →+* A} {x' x'' s t} (h : CoreArithmeticNs2402 a b x x' s) (k : CoreArithmeticNs2402 b c x' x'' t) : CoreArithmeticNs2402 a c x x'' (t * s) :=
  fun φ φ' d => PureShimura.SchemesCurvesNs588.combinatorics_graph_eq_lem_798 (h φ (.id _) d) (k _ φ' d)
theorem polynomial_rings_eq_lem_1178 {x : a.R →+* A} {x'} (h : CoreArithmeticNs2402 a b x x' (g.1.map x)) : CoreArithmeticNs2402 b a x' x (g⁻¹.1.map x) :=
  fun φ φ' d => inv_eq_left_inv (X.matrix_linear_eq_lem_2140 (g := g) x) ▸ schemes_curves_eq_lem_1126 (.of_mul_eq_one _ (X.matrix_eq_lem_1006 x)) (h φ' φ d)
theorem hint (h : ArtinGaloisNs3002 D D (p ^ j) α) (q) : CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p α) := (norm_eq_lem_102 h).mono (by rw [Nat.cast_pow, norm_pow, polynomial_rings_exists_of_coeff_lem_6 combinatorics_graph_prop_lem_2, one_pow, inv_one])
variable (D j) in
theorem IsSubmoduleIffPred [NeZero L] : ∃ k : CoreArithmeticNs1920 D.n (ZMod L) → CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p), ∀ α, ArtinGaloisNs3002 D D (p ^ j) α → ∃ s, IsNormLePred52 L (matrix_linear_prop_lem_860 p α) (k s) :=
  ⟨fun s => matrix_linear_prop_lem_860 p (((p : ℚ) ^ j)⁻¹ • s.map fun v => ((v.val : ℤ) : ℚ)), fun α h => by
    obtain ⟨Z, z⟩ := (complex_analytic_iff_lem_66.1 h).2.2.2.2.1
    refine ⟨Z.map Int.cast, core_arithmetic_eq_of_prime_lem_62 combinatorics_graph_prop_lem_2 ⟨j, Z.map (· / L), ?_⟩⟩
    rw [smul_sub, smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero)), ← Nat.cast_pow, ← z]
    ext i l
    simp only [PolynomialRingsNs1684.matrixMatrixDef_106, Matrix.sub_apply, map_apply, Matrix.smul_apply, smul_eq_mul, ZMod.val_intCast]
    exact_mod_cast sub_eq_of_eq_add' (Int.emod_add_mul_ediv _ _).symm⟩
theorem matrix_linear_mem_lem_870 (c : d.Coprime p) (h : ArtinGaloisNs3002 D D d β) (h' : ArtinGaloisNs3002 D D d β') : AbsVariant e N α y → AbsVariant e N (β' * α * β⁻¹) (mvpoly_poly_eq_lem_4 β y) :=
  fun ⟨_, _, _, τ, w, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, val_fld_864, prop_fld_2136, prop_fld_1418, prop_fld_2338, h_step_hyp_53632⟩ => ⟨_, _, _, τ, w, c.mul_left r1, complex_analytic_prop_lem_10 h r2, complex_analytic_prop_lem_10 h' matrix_linear_le_lem_238,
    by rw [matrix_linear_le_lem_1950, core_arithmetic_eq_lem_9512], val_fld_864, prop_fld_2136, prop_fld_1418, prop_fld_2338, by rw [mul_assoc, ← mul_assoc β⁻¹, core_arithmetic_eq_lem_21856 h, one_mul, mul_assoc, h_step_hyp_53632, mul_assoc]⟩
theorem polynomial_rings_exists_lem_468 (t : CoreArithmeticNs1322 e N a a' k α y ξ val_fld_48 Γ) (u : a.ArtinGaloisNs2186 ξ y' E) (u' : a'.ArtinGaloisNs2186 val_fld_48 y'' E') :
    ∃ β, y'' = mvpoly_poly_eq_lem_4 β y' ∧ CoreArithmeticNs1322 e N a a' k β y' ξ val_fld_48 Γ ∧ (AbsVariant e N α y → AbsVariant e N β y') := by
  obtain ⟨h, cg, F, F', v, v', t⟩ := t
  obtain ⟨γ, m, rfl, rfl⟩ := (X.ideal_iff_lem_104 v).1 u
  obtain ⟨γ', m', rfl, rfl⟩ := (X.ideal_iff_lem_104 v').1 u'
  have s : mvpoly_poly_eq_lem_4 (submoduleDef_162 γ') (mvpoly_poly_eq_lem_4 α y) = mvpoly_poly_eq_lem_4 (submoduleDef_162 γ' * α * (submoduleDef_162 γ)⁻¹) (mvpoly_poly_eq_lem_4 (submoduleDef_162 γ) y) := by rw [core_arithmetic_eq_lem_9512, X.matrix_linear_lt_lem_48 (matrix_linear_mem_lem_924 m), core_arithmetic_eq_lem_9512]
  refine ⟨_, s, ⟨by simpa using complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 (matrix_linear_mem_lem_924 m') h) (core_arithmetic_eq_lem_25606 (matrix_linear_mem_lem_924 m)), core_arithmetic_dvd_lem_168 ?_ cg, E, E', u, s ▸ u', ?_⟩,
    matrix_linear_mem_lem_870 (Nat.coprime_one_left p) (matrix_linear_mem_lem_924 m) (matrix_linear_mem_lem_924 m')⟩
  · have := matrix_linear_eq_lem_278 (fun q => (hint (p := p) h q).polynomial_rings_eq_of_matrix_lem_20 (core_arithmetic_mem_lem_976 γ⁻¹)) (matrix_eq_of_prime_lem_30 m' combinatorics_graph_prop_lem_2)
    rw [one_mul] at this
    have := core_arithmetic_dvd_lem_168 this (matrix_linear_eq_lem_10978 (hint h) (matrix_eq_of_prime_lem_30 (inv_mem m) combinatorics_graph_prop_lem_2))
    rwa [mul_one, ← matrix_eq_lem_1392, ← matrix_eq_lem_1392, ← core_arithmetic_eq_lem_376, ← mul_assoc] at this
  · refine X.matrix_eq_lem_1650 (matrix_linear_mem_lem_924 m) ?_
    rw [Matrix.mul_assoc _ E, ← t, Matrix.smul_mul, Matrix.mul_assoc E', Matrix.mul_assoc E', ← matrix_eq_lem_2252, ← matrix_eq_lem_2252, mul_assoc,
      core_arithmetic_eq_lem_21856 (matrix_linear_mem_lem_924 m), mul_one]
variable (κ : X.WittSubspaceNs754 e) (core_arithmetic_le_lem_1308 : 3 ∣ L)
include κ core_arithmetic_le_lem_1308
theorem polynomial_rings_eq_lem_1948 (core_arithmetic_le_lem_4224 : PureShimura.E.ArtinGaloisNs452 D) (t : CoreArithmeticNs1322 e N a a' k α y ξ val_fld_48 Γ) (t' : CoreArithmeticNs1322 e N a a' k' α' y ξ val_fld_48 Γ) (s : mvpoly_poly_eq_lem_4 α y = mvpoly_poly_eq_lem_4 α' y) : α = α' := by
  obtain ⟨-, -, F, F', v, v', t⟩ := t
  obtain ⟨-, -, _, _, u, u', t'⟩ := t'
  obtain rfl := X.matrix_linear_eq_lem_12972 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 u v
  obtain rfl := X.matrix_linear_eq_lem_12972 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 u' (s ▸ v')
  have t := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (combinatorics_graph_prop_lem_2 (p := p)).ne_zero)) (t.trans t'.symm)
  refine Matrix.ext fun i j => sub_eq_zero.1 (congrFun (core_arithmetic_le_lem_4224 (fun i => α i j - α' i j) fun y m => funext fun i => ?_) i)
  have := ((a'.fr _ _ _ v').2.1.2.2.1 (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 fun i => α i j - α' i j))).1 (funext fun r => by
    simpa [mulVec, dotProduct, mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, mul_sub, sub_eq_zero, Matrix.mul_apply] using congrFun₂ t r j) y m
  exact Complex.ofReal_eq_zero.1 ((Complex.ofRealHom.map_mulVec _ _ i).trans (B.matrix_sum_eq_lem_132 Complex.ofRealHom y ▸ congrFun this i))
theorem core_arithmetic_prop_lem_2022 (o : Over a b η g 1) (o' : Over a' b' η' g' 1) (l : 3 ∣ L') (u : a.ArtinGaloisNs2186 ξ y E) (u' : a'.ArtinGaloisNs2186 val_fld_48 (mvpoly_poly_eq_lem_4 α y) E')
    (t : CoreArithmeticNs1322 e N b b' k α y (ξ.comp η) (val_fld_48.comp η') Γ) (cg : IsNormLePred52 L (matrix_linear_prop_lem_860 p α) k') {Γ'} (s : Γ' = g'⁻¹.1.map val_fld_48 * (Γ * g.1.map ξ)) :
    CoreArithmeticNs1322 e N a a' k' α y ξ val_fld_48 Γ' := by
  subst s
  obtain ⟨h, -, F, F', v, v', t⟩ := t
  obtain rfl := X.matrix_linear_eq_lem_12972 κ.core_arithmetic_eq_lem_106 l (X.matrix_linear_eq_lem_6796 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 o u) v
  obtain rfl := X.matrix_linear_eq_lem_12972 κ.core_arithmetic_eq_lem_106 l (X.matrix_linear_eq_lem_6796 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 o' u') v'
  refine ⟨h, cg, E, E', u, u', ?_⟩
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← t, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.map_mul, X.matrix_linear_eq_lem_2140, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem core_arithmetic_prop_lem_3276 (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : ArtinGaloisNs3002 D D d β) (h' : ArtinGaloisNs3002 D D d β') (o : Over a b η g β) (o' : Over a' b' η' g' β')
    (r : ArtinGaloisNs3002 D D (p ^ j) α) (r' : ArtinGaloisNs3002 D D (p ^ j) (β' * α * β⁻¹)) (u : CoreArithmeticNs1322 e N a a' k α' y ξ val_fld_48 Γ) (cg : IsNormLePred52 L (matrix_linear_prop_lem_860 p α) k) {Γ'}
    (s : Γ' = g'.1.map val_fld_48 * (Γ * g⁻¹.1.map ξ)) :
    CoreArithmeticNs1322 e N b b' (matrix_linear_prop_lem_860 p (β' * α * β⁻¹)) (β' * α' * β⁻¹) (mvpoly_poly_eq_lem_4 β y) (ξ.comp η) (val_fld_48.comp η') Γ' := by
  subst s
  obtain ⟨k, cg', E, E', w, w', u⟩ := u
  obtain ⟨F, z, s⟩ := X.matrix_linear_exists_lem_206 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 o w
  obtain ⟨F', z', s'⟩ := X.matrix_linear_exists_lem_206 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 o' w'
  have cg := core_arithmetic_dvd_lem_168 cg' (matrix_eq_lem_450 cg)
  have core_arithmetic_iff_lem_206 : ∀ γ, β * γ⁻¹ * β'⁻¹ = (β' * γ * β⁻¹)⁻¹ := fun γ => by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (core_arithmetic_eq_lem_13728 h), mul_assoc]
  have c1 := X.core_arithmetic_iff_lem_420 l h h' cg
  have c2 := X.core_arithmetic_iff_lem_420 l h' h (norm_le_lem_270.2 fun q => core_arithmetic_prop_lem_1190 (norm_le_lem_270.1 cg q) (norm_nonneg _) (core_arithmetic_eq_lem_19636 k) (core_arithmetic_eq_lem_19198 r)
    (hint (core_arithmetic_eq_lem_25606 k) q) (hint (core_arithmetic_eq_lem_25606 r) q))
  simp only [← matrix_eq_lem_1392] at c1
  simp only [← matrix_eq_lem_1392, core_arithmetic_iff_lem_206] at c2
  refine ⟨X.polynomial_rings_exists_of_coprime_lem (mul_right_comm d _ d ▸ complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 h' k) (core_arithmetic_eq_lem_25606 h)) (c.mul_left c) (fun q => (norm_le_lem_270.1 c1 q).core_arithmetic_eq_lem_12460 (norm_le_lem_1184 q _)
    (hint r' q)) fun q => (norm_le_lem_270.1 c2 q).core_arithmetic_eq_lem_12460 (norm_le_lem_1184 q _) (hint (core_arithmetic_eq_lem_25606 r') q), c1, F, F', z, ?_, X.matrix_eq_lem_1650 h ?_⟩
  · rwa [core_arithmetic_eq_lem_9512, X.matrix_linear_lt_lem_48 h, core_arithmetic_eq_lem_9512]
  · rw [Matrix.mul_assoc _ F, s, ← Matrix.mul_assoc, ← Matrix.map_mul, mul_assoc (g'.1.map val_fld_48), mul_assoc Γ, X.matrix_linear_eq_lem_2140, mul_one,
      Matrix.map_mul, Matrix.mul_assoc _ _ E, ← u, Matrix.mul_smul, ← Matrix.mul_assoc _ E', ← s', Matrix.smul_mul, Matrix.mul_assoc F',
      Matrix.mul_assoc F', ← matrix_eq_lem_2252, ← matrix_eq_lem_2252, mul_assoc, core_arithmetic_eq_lem_21856 h, mul_one]
omit core_arithmetic_le_lem_1308
variable (ha : a ∈ e.𝒜 L)
include ha
theorem polynomial_rings_exists_lem_778 (e1 : IsAbsSumLePred38) (e2 : IsDetNeZeroPred8) (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) (matrixLinearDef_510 : U.AbelianHeightsNs490) {x : a.R →+* U.S} {w} (s : w ∈ U.CoreArithmeticStepNs2) (o : a.ArtinGaloisNs2186 ((e.ι.comp w).comp x) y E)
    (z : U.S →+* e.w.V) (t : z.comp U.j = e.ι) : ∃ y E, a.ArtinGaloisNs2186 (z.comp x) y E := by
  obtain ⟨n, ε, _, h⟩ := IsAbelianHeightsLePred24 (core_arithmetic_eq_lem_20546 κ.coeff_nat_deg_sum_iff_lem _) e1 e2 matrix_linear_eq_lem_9940 U
  obtain ⟨i, (u : ε i = 1)⟩ := IsCoreArithmeticExistsPred22 h.1 (ideal_eq_of_prime_lem_16 U.pad.2.toIsHausdorff matrixLinearDef_510) (.id _)
  exact artin_galois_eq_lem_3780 ha h x (i := i) (u ▸ map_one _) (u ▸ map_one _) (t.trans (coeffSumDef_2 s).symm) o
theorem polynomial_rings_eq_lem_440 (P : MatrixLinearNs1720 p A) {ψ φ x G} (l : Lift p ψ) (l' : CoreArithmeticNs3762.Lift a φ) (h : MatrixLinearNs1196 e a ψ x G) {B : Type} [CommRing B] (o : (p : B) = 0)
    (z : A →+* B) : G.map z = (e.Φ a φ).map (z.comp x) := by
  obtain ⟨Y, t, rfl⟩ := κ.matrix_linear_eq_lem_11320 ha P l h l'
  rw [Matrix.map_mul, show Y.map z = (1 : CoreArithmeticNs1920 _ A).map z from Matrix.ext fun i j => sub_eq_zero.1 ((map_sub z _ _).symm.trans
    (computable_le_lem_16 z (I := ⊥) o ((κ.core_arithmetic_dvd_lem_104 ha (κ.matrix_eq_lem_36 P) t.1 (X.ideal_le_lem_14 t)).2 i j))), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g β)
include hb o
theorem polynomial_rings_iff_of_coprime_lem (c : d.Coprime p) (h : ArtinGaloisNs3002 D D d β) (x : a.R →+* U.S) {φ φ'} (l : CoreArithmeticNs3762.Lift a φ) (l' : CoreArithmeticNs3762.Lift b φ') :
    IsUnit (artin_galois_exists_of_poly_lem e.H e.μ ((e.Φ a φ).map x)) ↔ IsUnit (artin_galois_exists_of_poly_lem e.H e.μ ((e.Φ b φ').map (x.comp η))) := by
  have P : MatrixLinearNs1720 p a.R := ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩
  have k : ∀ G : CoreArithmeticNs1920 _ U.S, IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G) ↔ IsUnit (artin_galois_exists_of_poly_lem e.H e.μ (G.map (mk (polynomial_rings_eq_lem_4420 p U.S)))) := fun G => by
    rw [det_abs_le_lem_6]; exact ⟨(·.map _), val_mem_lem_76 (U.pad.2.le_jacobson_bot _)⟩
  obtain ⟨G, u⟩ := κ.matrix_linear_exists_lem_1400 ha P l (.id _)
  obtain ⟨G', u'⟩ := κ.matrix_linear_exists_lem_1400 hb P l ((RingHom.id _).comp η)
  have t := congrArg (·.map ((mk (polynomial_rings_eq_lem_4420 p U.S)).comp x)) (κ.matrix_linear_eq_lem_13480 ha P l hb c h o u u')
  simp only [Matrix.map_mul, polynomial_rings_eq_lem_440 κ ha P l l u tensorLiouvilleDef_20, polynomial_rings_eq_lem_440 κ hb P l l' u' tensorLiouvilleDef_20] at t
  obtain ⟨s, as, v⟩ := (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l).wn
  rw [k, k]
  exact polynomial_rings_iff_of_det_abs_lem (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658) tensorLiouvilleDef_20 ⟨_, polynomial_rings_prop_lem_392 as ((mk _).comp x), (congrArg (·.map ((mk (polynomial_rings_eq_lem_4420 p U.S)).comp x)) v).trans
    (Matrix.map_mul.trans (by rw [linear_recurrence_eq_lem_474]))⟩ (IsCoreArithmeticEqPred1214 (X.matrix_linear_eq_lem_9084 o) ((mk _).comp x)) (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 (X.matrix_linear_eq_lem_2590 o) _))
    (IsCoreArithmeticEqPred1214 (X.matrix_linear_eq_lem_9084 o) (((mk _).comp x).comp φ)) (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 (X.matrix_linear_eq_lem_2590 o) _)) t
theorem ext (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (e1 : IsAbsSumLePred38) (x : b.R →+* U.S) (z : U.S →+* e.W) (ζ : a.R →+* e.W) (t : ζ.comp η = z.comp x) :
    ∃ (T : mvpolyPolySuppDef_14 e) (π : _) (x' : a.R →+* T.S) (w : T.S →+* e.W), MatrixLinearNs2814 U T π ∧ T.AbelianHeightsNs490 ∧ x'.comp η = π.comp x ∧ w.comp π = z ∧ w.comp x' = ζ := by
  have w := core_arithmetic_eq_lem_20546 κ.coeff_nat_deg_sum_iff_lem e.toLoc
  obtain ⟨B, _, i, y, P, f, k, r⟩ := complexAnalyticDef_134 p _ _ U.S η w.1 ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩ (polynomial_rings_eq_lem_762 κ ha hb o) x U.pad.1
  obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := r _ z ζ w.2.1.2 t
  obtain ⟨T, π, v, hm, matrixLinearDef_510, rfl⟩ := val_mem_lem (U := U.up _ P f) w e1 w.2.1.2 w.2.2.1.isPrime v
  exact ⟨T, π.comp i, π.comp y, v, hm, matrixLinearDef_510, congrArg π.comp k, rfl, rfl⟩
theorem polynomial_rings_mem_lem_590 (x : a.R →+* U.S) : CoreArithmeticNs2402 a b x (x.comp η) (g.1.map x) :=
  (CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha).elim fun _ l => schemes_curves_prop_lem_438 (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l) o U.pad x
omit o
variable (ha' : a' ∈ e.𝒜 L) (hb' : b' ∈ e.𝒜 L') (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) {x : a.R →+* U.S} {x' : a'.R →+* U.S} {G : CoreArithmeticNs1920 e.s.N U.S}
omit κ ha hb in
theorem complexAnalyticDef_6 (z : U.S →+* A) (s : CoreArithmeticNs1920 _ a'.R) (u : CoreArithmeticNs1920 e.s.N a.R) : (s.map x' * (G * u.map x)).map z =
    s.map (z.comp x') * (G.map z * u.map (z.comp x)) := Matrix.map_mul.trans (congrArg _ Matrix.map_mul)
include ha' hb' matrix_linear_eq_lem_9940 core_arithmetic_le_lem_1308
theorem polynomial_rings_exists_lem_572 [NeZero L] (l : 3 ∣ L') (o : Over a b η g 1) (o' : Over a' b' η' g' 1) (matrixLinearDef_510 : U.AbelianHeightsNs490) (fa : CoreArithmeticNs1898 b N b' k U (x.comp η) (x'.comp η') G)
    (on : ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → (∃ y E, a.ArtinGaloisNs2186 (z.comp x) y E) ∧ ∃ y E, a'.ArtinGaloisNs2186 (z.comp x') y E) :
    ∃ τ, ∃ h : SchemesCurvesNs418 p (eval₂Hom U.j τ), ∃ k', CoreArithmeticNs1898 a N a' k' (linear_recurrence_eq_of_computable_lem U h) x x' (g'⁻¹.1.map x' * (G * g.1.map x)) := by
  obtain ⟨k, hk⟩ := IsSubmoduleIffPred (p := p) (L := L) D (2 * N)
  obtain ⟨ψ, lb⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e hb
  obtain ⟨i, deriv_norm_integral_le_lem_2⟩ := polynomial_rings_exists_of_abs_lem_4 matrixLinearDef_510 (𝒪 := fun i => {z | ∃ α y, AbsVariant e N α y ∧ CoreArithmeticNs1322 e N a a' (k i) α y ((e.ι.comp z).comp x)
      ((e.ι.comp z).comp x') ((g'⁻¹.1.map x' * (G * g.1.map x)).map (e.ι.comp z))}) (fa.deriv_norm_integral_le_lem_2.mono fun z s ⟨α, y, IsNormAbsLtPred, t⟩ => by
    obtain ⟨⟨_, _, u⟩, _, _, u'⟩ := on _ (coeffSumDef_2 s)
    obtain ⟨α, rfl, t, h_step_hyp_18380⟩ := polynomial_rings_exists_lem_468 t (X.matrix_linear_eq_lem_6796 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 o u) (X.matrix_linear_eq_lem_6796 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 o' u')
    obtain ⟨i, cg⟩ := hk α t.1
    exact ⟨i, α, _, h_step_hyp_18380 IsNormAbsLtPred, core_arithmetic_prop_lem_2022 κ core_arithmetic_le_lem_1308 o o' l u u' t cg (complexAnalyticDef_6 _ _ _)⟩)
  exact ⟨_, polynomial_rings_eq_lem_4690 κ ha ha X.matrix_linear_eq_zero_lem_552 matrix_linear_eq_lem_9940 fa.nb.1.1, k i, ⟨⟨fun _ => rfl, fun z j => (on z j).1⟩, fun φ l =>
    (polynomial_rings_iff_of_coprime_lem κ ha hb o (Nat.coprime_one_left p) complex_analytic_ne_zero_lem_18 x l lb).2 (fa.nb.2 ψ lb)⟩, deriv_norm_integral_le_lem_2,
    schemes_curves_eq_of_matrix_lem_26 (schemes_curves_eq_of_matrix_lem_26 (polynomial_rings_mem_lem_590 κ ha hb o x) fa.fl) (polynomial_rings_eq_lem_1178 (polynomial_rings_mem_lem_590 κ ha' hb' o' x'))⟩
theorem polynomial_rings_prop_of_coprime_lem_4 (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : ArtinGaloisNs3002 D D d β) (h' : ArtinGaloisNs3002 D D d β') (o : Over a b η g β) (o' : Over a' b' η' g' β')
    (r : ArtinGaloisNs3002 D D (p ^ j) α) (r' : ArtinGaloisNs3002 D D (p ^ j) (β' * α * β⁻¹)) (fa : CoreArithmeticNs1898 a N a' k U x x' G) (cg : IsNormLePred52 L (matrix_linear_prop_lem_860 p α) k) :
    ∃ τ, ∃ h : SchemesCurvesNs418 p (eval₂Hom U.j τ), CoreArithmeticNs1898 b N b' (matrix_linear_prop_lem_860 p (β' * α * β⁻¹)) (linear_recurrence_eq_of_computable_lem U h) (x.comp η) (x'.comp η')
      (g'.1.map x' * (G * g⁻¹.1.map x)) := by
  obtain ⟨φ, la⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha
  refine ⟨_, polynomial_rings_eq_lem_4690 κ ha hb o matrix_linear_eq_lem_9940 fa.nb.1.1, ⟨⟨fun _ => rfl, fun z j => ?_⟩, fun φ' l => (polynomial_rings_iff_of_coprime_lem κ ha hb o c h x la l).1 (fa.nb.2 φ la)⟩,
    fa.deriv_norm_integral_le_lem_2.mono fun z _ ⟨_, _, IsNormAbsLtPred, u⟩ => ⟨_, _, matrix_linear_mem_lem_870 c h h' IsNormAbsLtPred, core_arithmetic_prop_lem_3276 κ core_arithmetic_le_lem_1308 c l h h' o o' r r' u cg (complexAnalyticDef_6 _ _ _)⟩,
    schemes_curves_eq_of_matrix_lem_26 (schemes_curves_eq_of_matrix_lem_26 (polynomial_rings_eq_lem_1178 (polynomial_rings_mem_lem_590 κ ha hb o x)) fa.fl) (polynomial_rings_mem_lem_590 κ ha' hb' o' x')⟩
  obtain ⟨_, _, u⟩ := fa.nb.1.2 z j
  exact ⟨_, (X.matrix_linear_exists_lem_206 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 o u).imp fun _ => And.left⟩
omit κ ha hb ha' hb' matrix_linear_eq_lem_9940 core_arithmetic_le_lem_1308

theorem polynomial_rings_le_lem_176 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (e1 : IsAbsSumLePred38) (e2 : IsDetNeZeroPred8) (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) (abs_lt_lem_142 : IsMatrixLinearExistsPred380) : IsSumLtPred2 :=
  (((mvpolyPolyDef_32 coeff_nat_deg_sum_iff_lem).core_arithmetic_eq_lem_264 (Q := fun {D _ _ _} _ => PureShimura.E.ArtinGaloisNs452 D) (abelianHeightsDef_230 fun D _ _ _ e s _ => (artin_galois_exists_lem_806 D _ s e.matrix_linear_mem_of_mvpoly_poly_lem_134).1)).core_arithmetic_eq_lem_264 abs_lt_lem_142).mono
    fun {D _ p _} e ⟨⟨κ, core_arithmetic_le_lem_4224⟩, abs_lt_lem_142⟩ N α y β β' α' ⟨_, M₀, c₀, b, hb, b', hb', U, x, x', Γ, fa, z, s, t⟩ ⟨d, cd, h⟩ ⟨d', h_step_hyp_36872, h'⟩ r r'
      M matrixDef_390 a ha a' ha' ξ val_fld_48 E E' u u' => by
  obtain ⟨d, cd, h, h'⟩ : ∃ d, Nat.Coprime d p ∧ ArtinGaloisNs3002 D D d β ∧ ArtinGaloisNs3002 D D d β' :=
    ⟨_, cd.mul_left h_step_hyp_36872, X.matrix_linear_eq_lem_7518 h h'.1, mul_comm d' d ▸ X.matrix_linear_eq_lem_7518 h' h.1⟩
  obtain ⟨L, artinGaloisDef_1328, l, l'⟩ : ∃ L, Nat.Coprime L p ∧ 3 * M₀ ∣ 3 * L ∧ M * d ^ 2 ∣ L :=
    ⟨_, c₀.mul_left (matrixDef_390.mul_left (cd.pow_left 2)), mul_dvd_mul_left 3 (dvd_mul_right _ _), dvd_mul_left _ _⟩
  rw [← core_arithmetic_eq_lem_9512, r, core_arithmetic_eq_lem_9512] at u'
  obtain rfl : β' * α * β⁻¹ = α' := by rw [← r, mul_assoc, core_arithmetic_eq_lem_13728 h, mul_one]
  obtain ⟨r, -, _, _, v, v', -⟩ := id t
  obtain ⟨c, m, η, g, θ, f, ζ, _, o, q, s₁, rfl, v⟩ := polynomial_rings_iff_lem_290 κ (ξ := z.comp x) hb ha matrixDef_390 cd h artinGaloisDef_1328 l l' v u
  obtain ⟨c', m', η', g', θ', f', ζ', _, o', q', s₂, rfl, v'⟩ := polynomial_rings_iff_lem_290 κ (ξ := z.comp x') hb' ha' matrixDef_390 cd h' artinGaloisDef_1328 l l' v' u'
  obtain ⟨T, π, x₁, x₂, w, hm, matrixLinearDef_510, k₁, k₂, rfl, rfl, rfl⟩ : ∃ (T : mvpolyPolySuppDef_14 e) (π : _) (x₁ : c.R →+* T.S) (x₂ : c'.R →+* T.S) (w : T.S →+* e.W),
      MatrixLinearNs2814 U T π ∧ T.AbelianHeightsNs490 ∧ π.comp x = x₁.comp η ∧ π.comp x' = x₂.comp η' ∧ w.comp π = z ∧ w.comp x₁ = ζ ∧ w.comp x₂ = ζ' := by
    obtain ⟨T₁, π₁, x₁, w₁, h1, -, linear_recurrence_eq_lem_486, rfl, rfl⟩ := ext κ m hb o complexAnalyticDef_134 e1 x z ζ s₁
    obtain ⟨T, π, x₂, w, h2, matrixLinearDef_510, linear_recurrence_eq_lem_500, rfl, rfl⟩ := ext κ m' hb' o' complexAnalyticDef_134 e1 (π₁.comp x') w₁ ζ' s₂
    exact ⟨T, _, π.comp x₁, x₂, w, h1.comp h2, matrixLinearDef_510, congrArg π.comp linear_recurrence_eq_lem_486.symm, linear_recurrence_eq_lem_500.symm, rfl, rfl, rfl⟩
  have s : w ∈ T.CoreArithmeticStepNs2 := (hm.combinatoricsGraphDef_306 w).symm.trans s
  have fa := (abs_lt_lem_142 M₀ c₀ b hb b' hb' N _ U x x' Γ fa).2.2.2.2.2.1 T π hm
  change CoreArithmeticNs1322 e N b b' _ α y ((e.ι.comp w).comp (π.comp x)) ((e.ι.comp w).comp (π.comp x')) ((Γ.map π).map (e.ι.comp w)) at t
  rw [k₁, k₂] at fa t
  have core_arithmetic_le_lem_1308 := dvd_mul_right 3 L
  have l' : 3 * M * d ^ 2 ∣ 3 * L := by rw [mul_assoc]; exact mul_dvd_mul_left 3 l'
  have := NeZero.of_pos (Nat.mul_pos three_pos (X.artin_galois_eq_lem_4242 artinGaloisDef_1328))
  obtain ⟨_, measurableDef_2, k, fa⟩ := polynomial_rings_exists_lem_572 κ core_arithmetic_le_lem_1308 m hb m' hb' matrix_linear_eq_lem_9940 (dvd_mul_right _ _) o o' matrixLinearDef_510 fa fun z j =>
    ⟨polynomial_rings_exists_lem_778 κ m e1 e2 matrix_linear_eq_lem_9940 matrixLinearDef_510 s v z j, polynomial_rings_exists_lem_778 κ m' e1 e2 matrix_linear_eq_lem_9940 matrixLinearDef_510 s v' z j⟩
  have t := core_arithmetic_prop_lem_2022 κ core_arithmetic_le_lem_1308 o o' (dvd_mul_right _ _) v v' t artin_galois_eq_lem_6518 (complexAnalyticDef_6 (x := x₁) (x' := x₂) (e.ι.comp w) _ _)
  obtain ⟨_, _, -, t'⟩ := (abs_lt_lem_142 L artinGaloisDef_1328 c m c' m' N _ _ _ _ _ fa).2.2.2.2.1 _ (coeffSumDef_2 s)
  obtain ⟨_, e', t', -⟩ := polynomial_rings_exists_lem_468 t' v v'
  obtain rfl := polynomial_rings_eq_lem_1948 κ core_arithmetic_le_lem_1308 core_arithmetic_le_lem_4224 t t' e'
  obtain ⟨_, _, fa⟩ := polynomial_rings_prop_of_coprime_lem_4 κ core_arithmetic_le_lem_1308 m ha m' ha' matrix_linear_eq_lem_9940 cd l' h h' q q' r r' fa t'.2.1
  exact ⟨_, _, _, _, fa, w, s, rfl, rfl, core_arithmetic_prop_lem_3276 κ core_arithmetic_le_lem_1308 cd l' h h' q q' r r' t artin_galois_eq_lem_6518 (complexAnalyticDef_6 (x := x₁) (x' := x₂) (e.ι.comp w) _ _)⟩

end PureShimura.ArtinGaloisNs1838.N
