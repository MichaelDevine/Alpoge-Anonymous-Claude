import Proofs.CoreArithmetic.ArtinGaloisNs2186ArtinGaloisNs846
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.ArtinGaloisNs2186
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280
open MatrixLinearNs1452.MatrixLinearNs2 (artin_galois_eq_lem_1714 complex_analytic_eq_lem_4)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over IsDisjointExistsPred12 matrixMatrixDef_106)
variable {p : ℕ} (v : CoreArithmeticNs3762.CoreArithmeticNs226 p)
theorem core_arithmetic_exists_of_coprime_lem_14 {z : ℤ} (c : IsCoprime z p) : ∃ w ∈ v.V, w * z = 1 := by
  obtain ⟨r, s, t⟩ := c.map (Int.castRingHom v.V)
  obtain ⟨w, q⟩ := (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one t).resolve_right fun q =>
    v.lt.ne (by simpa using (v.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right q)))).exists_left_inv
  exact ⟨w, w.2, by simpa using congrArg v.V.subtype q⟩
theorem nu_2 {w : ℂ} (h : w ∈ v.V) : w * p ≠ 1 := fun q => by
  have := congrArg v.V.valuation q
  rw [map_mul, map_one] at this
  exact ((mul_le_of_le_one_left' ((v.V.valuation_le_one_iff w).2 h)).trans_lt v.lt).ne this
theorem prime_le_lem_88 {x : ℚ} (h : (x : ℂ) ∈ v.V) : ¬ p ∣ x.den := fun ⟨r, e⟩ => by
  obtain ⟨w, m, q⟩ := core_arithmetic_exists_of_coprime_lem_14 v (z := x.num) (Int.isCoprime_iff_gcd_eq_one.2 (Nat.Coprime.coprime_dvd_right ⟨r, e⟩ x.reduced))
  have : (x.num : ℂ) = x * (p * r) := by
    have := x.mul_den_eq_num
    rw [e] at this
    exact_mod_cast this.symm
  exact nu_2 v (mul_mem (mul_mem m h) (natCast_mem _ r)) (by rw [← q, this]; ring)
theorem matrix_linear_eq_lem_2250 {F : Type} [Field F] (f : F →+* ℂ) (d : ℕ) (c : d.Coprime p) : IsUnit (d : (v.V.comap f).toSubring) := by
  obtain ⟨w, m, q⟩ := core_arithmetic_exists_of_coprime_lem_14 v (Nat.isCoprime_iff_coprime.2 c)
  rw [Int.cast_natCast, ← map_natCast f] at q
  exact IsUnit.of_mul_eq_one ⟨(d : F)⁻¹, show f _ ∈ v.V by rwa [map_inv₀, inv_eq_of_mul_eq_one_left q]⟩
    (Subtype.ext (by simpa using mul_inv_cancel₀ (a := (d : F)) fun z => by simp [z] at q))
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {α α' β : CoreArithmeticNs1920 D.n ℚ} {d j N : ℕ}
theorem core_arithmetic_eq_lem_12254 (h : ArtinGaloisNs3002 D D d α) : ArtinGaloisNs846 v.V ((d : ℂ) • coeff_deg_sum_mem_lem α) := fun a b => by
  obtain ⟨Z, z⟩ := (complex_analytic_iff_lem_66.1 h).2.2.2.2.1
  have z' : (Z a b : ℂ) = d * α a b := by exact_mod_cast (congrFun₂ z a b : (Z a b : ℚ) = d * α a b)
  exact (z' ▸ intCast_mem v.V (Z a b) : (d : ℂ) * α a b ∈ v.V)
theorem core_arithmetic_eq_lem_21140 : CoreArithmeticNs170 D p α → ArtinGaloisNs846 v.V (coeff_deg_sum_mem_lem α) := fun ⟨d, c, h⟩ => by
  obtain ⟨w, m, q⟩ := core_arithmetic_exists_of_coprime_lem_14 v (Nat.isCoprime_iff_coprime.2 c)
  have := (core_arithmetic_eq_lem_12254 v h).smul m
  rwa [smul_smul, ← Int.cast_natCast, q, one_smul] at this
theorem core_arithmetic_eq_lem_3408 : CoreArithmeticNs170 D p α → CoreArithmeticNs170 D p α⁻¹ := fun ⟨d, c, h⟩ => ⟨d, c, core_arithmetic_eq_lem_25606 h⟩
theorem core_arithmetic_mem_lem_1090 : CoreArithmeticNs170 D p α → CoreArithmeticNs170 D p β → CoreArithmeticNs170 D p (α * β) := fun ⟨_, c, h⟩ ⟨_, c', h'⟩ => ⟨_, c.mul_left c', complex_analytic_prop_lem_10 h h'⟩
theorem prime_ne_zero_lem_36 {γ} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N) : CoreArithmeticNs170 D p (submoduleDef_162 γ) := ⟨1, Nat.coprime_one_left p, matrix_linear_mem_lem_924 h⟩
variable [Fact p.Prime]
theorem tensorLiouvilleDef_20 (j : ℕ) : (p : ℂ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero)
theorem polynomial_rings_exists_of_coprime_lem (h : ArtinGaloisNs3002 D D d α) (k : matrix_linear_prop_lem_860 p α ∈ matrix_linear_exists_lem_1216 D p 3) (u : ArtinGaloisNs846 v.V (((p ^ j : ℕ) : ℂ) • coeff_deg_sum_mem_lem α)) (u' : ArtinGaloisNs846 v.V (((p ^ j : ℕ) : ℂ) • coeff_deg_sum_mem_lem α⁻¹)) :
    ArtinGaloisNs3002 D D (p ^ j) α := by
  have t : ∀ α : CoreArithmeticNs1920 D.n ℚ, (∀ q, CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p α)) → ArtinGaloisNs846 v.V (((p ^ j : ℕ) : ℂ) • coeff_deg_sum_mem_lem α) → ∃ A, matrixMatrixDef_106 A = ((p ^ j : ℕ) : ℚ) • α := fun α i u =>
    artin_galois_iff_lem_806.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
      by_cases z : l = p
      · exact prime_le_lem_88 v (by simpa using u a b) (z ▸ ld)
      · refine norm_lt_lem_68 (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
        rw [Rat.cast_mul, Rat.cast_natCast, norm_mul]
        exact mul_le_one₀ (norm_le_lem_1184 _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, a, b, c, -⟩ := complex_analytic_iff_lem_66.1 h
  exact complex_analytic_iff_lem_66.2 ⟨pow_pos combinatorics_graph_prop_lem_2.pos _, a, b, c, t _ (fun _ => core_arithmetic_mem_lem_518 k) u, t _ (fun q => norm_lt_lem_98 (p := p) h ▸ core_arithmetic_iff_lem_468.1 k.2.2 q) u'⟩

variable (e : ConvexMeasureNs1330 D 𝒞 p)
abbrev IsSumEqZeroPred24 : e.W →+* ℂ := e.w.V.subtype.comp e.ι
def artinGaloisDef_144 : Subfield ℂ := e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)
variable {e} {g g' : CoreArithmeticNs1920 e.s.N ℂ} {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {S : Matrix (Fin D.n) (Fin e.s.N) e.W}
theorem witt_subspace_prop_lem_976 (h : ArtinGaloisNs3002 D D d α) (o : IsDisjointExistsPred12 e.w D α) : IsDisjointExistsPred12 e.w D α⁻¹ := fun x c => by
  have := o _ (schemes_curves_eq_zero_lem_78 (core_arithmetic_eq_lem_25606 h) c)
  rwa [mulVec_mulVec, matrix_linear_eq_lem_3484 h, one_mulVec, Iff.comm] at this
theorem matrix_eq_lem_1656 {a b : Type} (x : Matrix a b e.W) : ArtinGaloisNs846 e.w.V (mvpolyPolyDef_574 e x) := fun _ _ => (e.ι _).2
theorem matrix_mem_lem_186 {a b : Type} {x y : Matrix a b e.W} (h : mvpolyPolyDef_574 e x = mvpolyPolyDef_574 e y) : x = y :=
  Matrix.ext fun i j => inj_eq_lem_368 _ (Subtype.ext (congrFun₂ h i j))
theorem matrix_eq_lem_820 : mvpolyPolyDef_574 e (1 : ArtinGaloisNs1350 e) = 1 := map_one (IsSumEqZeroPred24 e).mapMatrix
theorem matrix_eq_lem_2456 (x : ArtinGaloisNs1350 e) (j : ℕ) : mvpolyPolyDef_574 e (x ^ j) = mvpolyPolyDef_574 e x ^ j := map_pow (IsSumEqZeroPred24 e).mapMatrix x j
theorem matrix_eq_lem_1474 (x : Fin e.s.N → e.W) : mvpolyPolyDef_574 e (diagonal x) = diagonal fun i => IsSumEqZeroPred24 e (x i) := diagonal_map (map_zero (IsSumEqZeroPred24 e))
theorem matrix_eq_lem_2218 {a b : Type} (x : Matrix a b e.W) (j : ℕ) : mvpolyPolyDef_574 e ((p : e.W) ^ j • x) = (p : ℂ) ^ j • mvpolyPolyDef_574 e x := Matrix.ext fun _ _ =>
  (map_mul (IsSumEqZeroPred24 e) _ _).trans (by rw [map_pow, map_natCast]; rfl)
theorem core_arithmetic_exists_of_matrix_lem_4 {b : Type} {E : Matrix _ b ℂ} {k : ArtinGaloisNs1350 e} (u : IsUnit k) : PolynomialRingsNs756 e.w.V E (mvpolyPolyDef_574 e k * E) := core_arithmetic_eq_lem_13306 (f := IsSumEqZeroPred24 e) (fun _ => (e.ι _).2) u
theorem toW (h : ∀ i j, g i j ∈ artinGaloisDef_144 e) (u : ArtinGaloisNs846 e.w.V g) : ∃ G : ArtinGaloisNs1350 e, mvpolyPolyDef_574 e G = g ∧ G.map e.artinGaloisDef_1360 = G :=
  ⟨of fun i j => ⟨⟨g i j, (h i j).1⟩, u i j⟩, rfl, Matrix.ext fun i j => Subtype.ext (Subtype.ext ((e.hK.1 _).trans (h i j).2))⟩
theorem witt_subspace_prop_lem_944 {Γ Γ' : ArtinGaloisNs1350 e} (h : L.MatrixLinearNs2814 e.H.L g) (i : g * g' = 1) (s : g ∈ MatrixLinearNs1452.PolynomialRingsNs1658 e.H ℂ (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ e.μ)) (a : mvpolyPolyDef_574 e Γ = (p : ℂ) ^ N • g)
    (b : mvpolyPolyDef_574 e Γ' = (p : ℂ) ^ N • g') : CoreArithmeticNs3786 p e.H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ e.μ) N Γ := by
  refine ⟨fun x => matrix_mem_lem_186 ?_, ⟨Γ', matrix_mem_lem_186 ?_⟩, fun i j z => by_contra fun c => z (inj_eq_lem_368 _ (Subtype.ext ?_))⟩
  · have k : ∀ x, mvpolyPolyDef_574 e (ad e.H.L _ x) = _ := fun x => (matrix_sum_eq_lem_132 (IsSumEqZeroPred24 e) x).symm
    rw [matrix_eq_lem_2218, matrix_eq_lem_114, matrix_eq_lem_114, k, k, ← linear_recurrence_eq_lem_50, show Γ.map (IsSumEqZeroPred24 e) = _ from a, a, smul_mulVec, L.matrix_linear_eq_zero_lem_1314, smul_mul_assoc, h,
      smul_mul_assoc, mul_smul_comm]
  · rw [matrix_eq_lem_114, a, b, matrix_eq_lem_2218, matrix_eq_lem_820, smul_mul_smul_comm, i, ← pow_add, two_mul]
  · exact (congrFun₂ a i j).trans (by rw [Matrix.smul_apply, s i j c, smul_zero, map_zero]; rfl)
theorem witt_subspace_le_of_fin_place_ideal_lem_2 {u u'} {a b : Fin e.s.N → ℕ} (h : ArtinGaloisNs846 e.w.V ((p : ℂ) • g))
    (k : g * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H u * diagonal fun i => (p : e.W) ^ a i) = mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H u' * diagonal fun i => (p : e.W) ^ b i)) (i) :
    a i ≤ b i + 1 := not_lt.1 fun l => by
  obtain ⟨r, q⟩ := Nat.exists_eq_add_of_lt l
  have := congrFun₂ k i i
  simp only [artin_galois_eq_lem_1714, diagonal_mul_diagonal, matrix_eq_lem_1474, mul_diagonal, diagonal_apply_eq, map_mul, map_pow, map_natCast, q] at this
  have z := congrArg (IsSumEqZeroPred24 e) (complex_analytic_eq_lem_4 u' (e.H.wt i)).mul_inv
  rw [map_mul, map_one] at z
  refine nu_2 e.w (mul_mem (mul_mem (h i i) (e.ι (complex_analytic_eq_lem_4 u (e.H.wt i) * (complex_analytic_eq_lem_4 u' (e.H.wt i))⁻¹.1)).2) (pow_mem (natCast_mem _ p) r))
    (mul_left_cancel₀ (tensorLiouvilleDef_20 (p := p) (b i)) ?_)
  change _ * (p * g i i * IsSumEqZeroPred24 e _ * _ * _) = _
  rw [map_mul]
  linear_combination IsSumEqZeroPred24 e (complex_analytic_eq_lem_4 u' (e.H.wt i))⁻¹.1 * this + p ^ b i * z
theorem core_arithmetic_prop_of_abs_lem_26 (w : MatrixLinearNs1720 p e.W) (ideal_zmod_eventually_lem : 0 < j) (i : g' * g = 1) {ν} (b : ∀ i, |e.H.wt i ⬝ᵥ ν| ≤ 1) (u)
    (h : ArtinGaloisNs846 e.w.V (g * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H u * coeffDef_30 p e.H ν e.W) ^ j * g')) : ArtinGaloisNs846 e.w.V (g * MatrixLinearNs342 ℂ e.H ν 1 * g') := by
  rw [← matrix_eq_lem_2456, artin_galois_eq_lem_1714, coeffDef_30, diagonal_mul_diagonal, diagonal_pow, matrix_eq_lem_1474] at h
  refine proj (u := h) i (fun _ => (e.ι _).2) _ fun i k a a' => ?_
  have := abs_le.1 (b k)
  obtain ⟨c, q⟩ := (schemes_curves_eq_lem_1380 w.2 ((complex_analytic_eq_lem_4 u (e.H.wt i)).isUnit.pow j).neg (b := (complex_analytic_eq_lem_4 u (e.H.wt k) * p ^ (1 - e.H.wt k ⬝ᵥ ν).toNat) ^ j -
    complex_analytic_eq_lem_4 u (e.H.wt i) ^ j) (by
      rw [sub_neg_eq_add, sub_add_cancel]
      exact dvd_pow ((dvd_pow_self _ (by omega)).mul_left _) ideal_zmod_eventually_lem.ne')).exists_left_inv
  exact ⟨IsSumEqZeroPred24 e c, (e.ι c).2, by
    change _ * (IsSumEqZeroPred24 e _ - IsSumEqZeroPred24 e _) = 1
    rw [← map_sub, ← map_mul, ← map_one (IsSumEqZeroPred24 e), ← q]; simp [a]⟩

variable (F S) in
def polynomial_rings_eq_lem_24 (α : CoreArithmeticNs1920 D.n ℚ) : CoreArithmeticNs1920 e.s.N ℂ := mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem α * mvpolyPolyDef_574 e S
theorem matrix_eq_lem_424 (h : ArtinGaloisNs3002 D D d α) : ArtinGaloisNs846 e.w.V ((d : ℂ) • polynomial_rings_eq_lem_24 F S α) := by
  rw [polynomial_rings_eq_lem_24, ← Matrix.smul_mul, ← Matrix.mul_smul]; exact ((matrix_eq_lem_1656 F).mul (core_arithmetic_eq_lem_12254 _ h)).mul (matrix_eq_lem_1656 S)
variable (hS : F * S = 1 ∧ ∀ d α, ArtinGaloisNs3002 D D d α → Commute (coeff_deg_sum_mem_lem α) (mvpolyPolyDef_574 e (S * F)))
include hS
theorem norm_ne_zero_of_deriv_inj_lem : mvpolyPolyDef_574 e F * mvpolyPolyDef_574 e S = 1 := by rw [← matrix_eq_lem_114, hS.1, matrix_eq_lem_820]
theorem matrix_eq_lem_524 (h : g * mvpolyPolyDef_574 e F = g' * mvpolyPolyDef_574 e F) : g = g' := by
  simpa only [Matrix.mul_assoc, norm_ne_zero_of_deriv_inj_lem hS, mul_one] using congrArg (· * mvpolyPolyDef_574 e S) h
theorem abelian_heights_eq_lem_3062 (h : ArtinGaloisNs3002 D D d α) : polynomial_rings_eq_lem_24 F S α * mvpolyPolyDef_574 e F = mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem α := by
  rw [polynomial_rings_eq_lem_24, Matrix.mul_assoc, Matrix.mul_assoc, ← matrix_eq_lem_114, hS.2 d α h, matrix_eq_lem_114, ← Matrix.mul_assoc, ← Matrix.mul_assoc, norm_ne_zero_of_deriv_inj_lem hS, Matrix.one_mul]
theorem matrix_eq_lem_1892 (h : ArtinGaloisNs3002 D D d α) : polynomial_rings_eq_lem_24 F S α * polynomial_rings_eq_lem_24 F S β = polynomial_rings_eq_lem_24 F S (α * β) := by
  rw [polynomial_rings_eq_lem_24.eq_1 F S β, ← Matrix.mul_assoc, ← Matrix.mul_assoc, abelian_heights_eq_lem_3062 hS h, polynomial_rings_eq_lem_24, matrix_eq_lem_2252, Matrix.mul_assoc _ (coeff_deg_sum_mem_lem α)]
theorem matrix_eq_lem_1368 (h : ArtinGaloisNs3002 D D d α) : polynomial_rings_eq_lem_24 F S α * polynomial_rings_eq_lem_24 F S α⁻¹ = 1 := by rw [matrix_eq_lem_1892 hS h, core_arithmetic_eq_lem_13728 h, polynomial_rings_eq_lem_24, matrix_mem_lem_142, Matrix.mul_one, norm_ne_zero_of_deriv_inj_lem hS]
variable (f : SchemesCurvesNs856 e F)
include f
theorem core_arithmetic_eq_lem_17142 (h : ArtinGaloisNs3002 D D d α) : L.MatrixLinearNs2814 e.H.L (polynomial_rings_eq_lem_24 F S α) := fun x => matrix_eq_lem_524 hS (by
  have k : ∀ z, coeff_deg_sum_mem_lem α * ad D.L ℂ z = ad D.L ℂ (coeff_deg_sum_mem_lem α *ᵥ z) * coeff_deg_sum_mem_lem α := B.artin_galois_eq_lem_9362 (Rat.castHom ℂ) h.2.1.1
  have r := f.fr.1.2.1
  rw [← e.hH.2.1] at r
  rw [← one_mulVec x, ← norm_ne_zero_of_deriv_inj_lem hS, ← mulVec_mulVec, mulVec_mulVec _ (polynomial_rings_eq_lem_24 F S α), Matrix.mul_assoc, ← r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (polynomial_rings_eq_lem_24 F S α),
    abelian_heights_eq_lem_3062 hS h, Matrix.mul_assoc, k, ← Matrix.mul_assoc, r, mulVec_mulVec _ (mvpolyPolyDef_574 e F), Matrix.mul_assoc])
theorem core_arithmetic_mem_lem_194 (h : ArtinGaloisNs3002 D D d α) (i j) : polynomial_rings_eq_lem_24 F S α i j ∈ artinGaloisDef_144 e := by
  have a : (mvpolyPolyDef_574 e F).map e.v.σ.toRingHom = mvpolyPolyDef_574 e F := by
    conv_rhs => rw [← f.fr.2.1]
    exact Matrix.ext fun i j => (e.hK.1 (F i j).1).symm
  have b : (coeff_deg_sum_mem_lem α).map e.v.σ.toRingHom = coeff_deg_sum_mem_lem α := Matrix.ext fun _ _ => map_ratCast e.v.σ.toRingHom _
  refine ⟨show _ ∈ e.K from ?_, congrFun₂ (matrix_eq_lem_524 (g := (polynomial_rings_eq_lem_24 F S α).map e.v.σ.toRingHom) (g' := polynomial_rings_eq_lem_24 F S α) hS ?_) i j⟩
  · simp only [polynomial_rings_eq_lem_24, Matrix.mul_apply]
    exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem (F i l).1.2 (SubfieldClass.ratCast_mem _ (α l k))) (S k j).1.2
  conv_lhs => rw [← a, ← Matrix.map_mul, abelian_heights_eq_lem_3062 hS h, Matrix.map_mul, a, b, ← abelian_heights_eq_lem_3062 hS h]
theorem matrixDef_2 : ∃ u, (artin_galois_eq_lem_1714 e.H u).map e.artinGaloisDef_1360 = artin_galois_eq_lem_1714 e.H u ∧ (p : ℂ) • (mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem e.δ) = mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H u * coeffDef_30 p e.H e.μ e.W) * mvpolyPolyDef_574 e F := by
  obtain ⟨-, ν, t, ⟨ht, st⟩, l, v⟩ := f.ty1 1 1 ⟨0, ⟨⟨0, complex_analytic_ne_zero_lem_18⟩, fun a _ => one_mulVec a, ⟨0, 0, by simp⟩, fun x i l n u v => by
    rw [L.sum_eq_zero_lem_176, zero_mulVec, eq_comm, smul_eq_zero_iff_left n, Int.cast_eq_zero] at u
    rw [matrix_mem_lem_142, one_mulVec] at v
    rw [u, ← smul_left_injective ℂ n ((one_smul ℂ x).trans v), map_one, zpow_zero]⟩, matrix_iff_lem_14 (pow_pos combinatorics_graph_prop_lem_2.pos _), zero_mem _,
    fun x _ => by rw [L.sum_eq_zero_lem_176, zero_mulVec]⟩
  obtain ⟨τ, t', ⟨ht', -⟩, ⟨-, -, k, -⟩, v'⟩ := f.ty2 1 (-ν) fun i => by rw [dotProduct_neg, abs_neg]; exact l i
  obtain ⟨u, -, rfl⟩ := MatrixLinearNs1452.MatrixLinearNs2.coeff_iff_lem_50.1 ht
  obtain ⟨u', -, rfl⟩ := MatrixLinearNs1452.MatrixLinearNs2.coeff_iff_lem_50.1 ht'
  rw [pow_one] at k
  rw [one_mul, matrix_eq_lem_114] at v
  rw [matrix_eq_lem_2252, ← Matrix.mul_assoc, ← abelian_heights_eq_lem_3062 hS k, Matrix.mul_assoc, ← Matrix.mul_smul, v, ← Matrix.mul_assoc, matrix_eq_lem_114 _ F] at v'
  have e1 := matrix_eq_lem_524 hS v'
  have e2 := congrArg (polynomial_rings_eq_lem_24 F S τ⁻¹ * ·) e1.symm
  simp only [← mul_assoc, mul_eq_one_comm.1 (matrix_eq_lem_1368 hS k), one_mul] at e2
  have : cont_eq_lem_108 p e.H e.μ 1 ν e.W = (p : e.W) ^ 1 • coeffDef_30 p e.H e.μ e.W := by
    rw [coeffDef_30, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => (congrArg _ ?_).trans (pow_add _ _ _))
    have a := witt_subspace_le_of_fin_place_ideal_lem_2 (matrix_eq_lem_424 k) e1 i
    have b := witt_subspace_le_of_fin_place_ideal_lem_2 (matrix_eq_lem_424 (core_arithmetic_eq_lem_25606 k)) e2 i
    have := abs_le.1 (l i)
    have := abs_le.1 (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658 i)
    simp only [dotProduct_add, dotProduct_neg, Nat.cast_one, one_smul] at a b ⊢
    omega
  rw [this, mul_smul_comm, matrix_eq_lem_2218, Matrix.smul_mul, two_mul, pow_add, mul_smul, pow_one, pow_one] at v
  exact ⟨u, st, smul_right_injective _ (Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero) v⟩
theorem core_arithmetic_prop_lem_2356 {d'} (h : ArtinGaloisNs3002 D D d α) (h' : ArtinGaloisNs3002 D D d' α') (o : IsDisjointExistsPred12 e.w D α) (o' : IsDisjointExistsPred12 e.w D α')
    (r : PolynomialRingsNs756 e.w.V (mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem α) (mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem α')) : ArtinGaloisNs846 e.w.V (coeff_deg_sum_mem_lem (α' * α⁻¹)) := by
  obtain ⟨k, -, u, -, -, r⟩ := r.mul (coeff_deg_sum_mem_lem α⁻¹)
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← matrix_eq_lem_2252, matrix_linear_eq_lem_3484 h, Matrix.mul_one] at r
  rw [← mul_one (coeff_deg_sum_mem_lem _), ← add_sub_cancel (mvpolyPolyDef_574 e (S * F)) 1, mul_add, hS.2 _ _ (complex_analytic_prop_lem_10 h' (core_arithmetic_eq_lem_25606 h))]
  refine .add ?_ fun a b => (schemes_curves_eq_lem_2610 (core_arithmetic_eq_lem_25606 h) o' (witt_subspace_prop_lem_976 h o) (fun i => (1 - mvpolyPolyDef_574 e (S * F)) i b) ((f.fr.1.2.2.1 _).1
    (funext fun i => ?_))).1 (fun i => matrix_linear_le_lem_66.core_arithmetic_prop_lem_12 (matrix_eq_lem_1656 _) i b) a
  · rw [matrix_eq_lem_114, Matrix.mul_assoc, r]; exact (matrix_eq_lem_1656 S).mul (u.mul (matrix_eq_lem_1656 F))
  · change (mvpolyPolyDef_574 e F * (1 - mvpolyPolyDef_574 e (S * F) : CoreArithmeticNs1920 D.n ℂ) : ArtinGaloisNs1316 e) i b = 0
    rw [Matrix.mul_sub, matrix_eq_lem_114, ← Matrix.mul_assoc, norm_ne_zero_of_deriv_inj_lem hS, Matrix.one_mul, Matrix.mul_one, sub_self]; rfl
theorem inj {d'} (h3 : 3 < p) (h : ArtinGaloisNs3002 D D d α) (h' : ArtinGaloisNs3002 D D d' α') (o : IsDisjointExistsPred12 e.w D α) (o' : IsDisjointExistsPred12 e.w D α') (k : matrix_linear_prop_lem_860 p α ∈ matrix_linear_exists_lem_1216 D p 3)
    (k' : matrix_linear_prop_lem_860 p α' ∈ matrix_linear_exists_lem_1216 D p 3) (r : PolynomialRingsNs756 e.w.V (mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem α) (mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem α')) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α' = submoduleDef_162 γ * α := by
  have q : matrix_linear_prop_lem_860 p (α' * α⁻¹) ∈ matrix_linear_exists_lem_1216 D p 3 := by rw [matrix_eq_lem_1392, ← norm_lt_lem_98 h]; exact matrix_mem_lem_130 k' (coprime_exists_lem_14 h3 k)
  obtain ⟨γ, m, z⟩ := artin_galois_le_lem_2804 (polynomial_rings_exists_of_coprime_lem e.w (j := 0) (complex_analytic_prop_lem_10 h' (core_arithmetic_eq_lem_25606 h)) q (by simpa using core_arithmetic_prop_lem_2356 hS f h h' o o' r) (by
    rw [inv_eq_right_inv (MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_exists_lem_1462 (core_arithmetic_eq_lem_13728 h') (core_arithmetic_eq_lem_21856 h))]
    simpa using core_arithmetic_prop_lem_2356 hS f h' h o' o r.symm)) (by simp) three_pos (matrix_linear_eq_lem_12938 h3) q
  exact ⟨γ, m, by rw [← z, mul_assoc, core_arithmetic_eq_lem_21856 h, mul_one]⟩
theorem core_arithmetic_eq_lem_236 (w : MatrixLinearNs1720 p e.W) (K : ∀ A A' : CoreArithmeticNs1920 e.s.N (artinGaloisDef_144 e), L.MatrixLinearNs2814 e.H.L A → A * A' = 1 →
      ArtinGaloisNs846 (e.w.V.comap (artinGaloisDef_144 e).subtype) (A * MatrixLinearNs342 _ e.H e.μ 1 * A') → ArtinGaloisNs846 (e.w.V.comap (artinGaloisDef_144 e).subtype) (A * MatrixLinearNs342 _ e.H (-e.μ) 1 * A') →
      ∃ m m', L.MatrixLinearNs2814 e.H.L m' ∧ m' * m = 1 ∧ m' ∈ MatrixLinearNs1452.PolynomialRingsNs1658 e.H _ (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ e.μ) ∧ ArtinGaloisNs846 (e.w.V.comap (artinGaloisDef_144 e).subtype) (A * m) ∧
        ArtinGaloisNs846 (e.w.V.comap (artinGaloisDef_144 e).subtype) (m' * A')) (h : ArtinGaloisNs3002 D D d α) (h1 : ArtinGaloisNs3002 D D (p ^ N) (α * (e.δ ^ N)⁻¹)) (ideal_zmod_eventually_lem : 0 < j)
    (h2 : ArtinGaloisNs3002 D D (p ^ j) (α * e.δ ^ j * α⁻¹)) : ∃ Γ, CoreArithmeticNs3786 p e.H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ e.μ) N Γ ∧ Γ.map e.artinGaloisDef_1360 = Γ ∧
      PolynomialRingsNs756 e.w.V (mvpolyPolyDef_574 e (Γ * coeffDef_30 p e.H e.μ e.W ^ N) * mvpolyPolyDef_574 e F) ((p : ℂ) ^ (2 * N) • (mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem α)) := by
  obtain ⟨u, mvpoly_poly_ideal_mem_lem_34, dl⟩ := matrixDef_2 hS f
  have tensorPower : ∀ j, (p : ℂ) ^ j • (mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem (e.δ ^ j)) = mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H u * coeffDef_30 p e.H e.μ e.W) ^ j * mvpolyPolyDef_574 e F := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_smul, pow_succ e.δ, matrix_eq_lem_2252, ← Matrix.mul_assoc, ← Matrix.smul_mul, ih, Matrix.mul_assoc,
        ← Matrix.mul_smul, dl, pow_succ, Matrix.mul_assoc]
  have h_step_hyp_47786 := (abs_eq_lem_482 f.del.1 f.del.2 N).1
  have matrixDef_400 : mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H u⁻¹ * coeffDef_30 p e.H (-e.μ) e.W) ^ j * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H u * coeffDef_30 p e.H e.μ e.W) ^ j = (p : ℂ) ^ (j + j) • 1 := by
    rw [← matrix_eq_lem_2456, ← matrix_eq_lem_2456, ← matrix_eq_lem_114, ← matrix_eq_lem_820, ← matrix_eq_lem_2218, smul_one_eq_diagonal]
    simp only [artin_galois_eq_lem_1714, coeffDef_30, diagonal_mul_diagonal, diagonal_pow]
    refine congrArg (mvpolyPolyDef_574 e ∘ diagonal) (funext fun i => ?_)
    have := abs_le.1 (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658 i)
    rw [Pi.pow_apply, Pi.pow_apply, ← mul_pow, mul_mul_mul_comm, ← Units.val_mul, ← MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_eq_lem_3816, inv_mul_cancel, ← pow_add, dotProduct_neg,
      show (1 - -(e.H.wt i ⬝ᵥ e.μ)).toNat + (1 - e.H.wt i ⬝ᵥ e.μ).toNat = 2 by omega, ← two_mul, pow_mul]
    simp [complex_analytic_eq_lem_4]
  obtain ⟨β, rfl⟩ : ∃ β, α = β * e.δ ^ N := ⟨_, by rw [mul_assoc α, core_arithmetic_eq_lem_21856 h_step_hyp_47786, mul_one]⟩
  rw [mul_assoc, core_arithmetic_eq_lem_13728 h_step_hyp_47786, mul_one] at h1
  have r := matrix_eq_lem_1368 hS h1
  have l := mul_eq_one_comm.1 r
  have core_arithmetic_le_lem_1694 : polynomial_rings_eq_lem_24 F S β * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H u * coeffDef_30 p e.H e.μ e.W) ^ j * polynomial_rings_eq_lem_24 F S β⁻¹ = (p : ℂ) ^ j • polynomial_rings_eq_lem_24 F S (β * e.δ ^ N * e.δ ^ j * (β * e.δ ^ N)⁻¹) := by
    rw [polynomial_rings_eq_lem_24.eq_1 F S β⁻¹, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (mvpolyPolyDef_574 e F), ← tensorPower, Matrix.mul_smul, ← Matrix.mul_assoc,
      abelian_heights_eq_lem_3062 hS h1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_inv_rev, mul_assoc β, pow_mul_comm, ← mul_assoc, mul_assoc β, mul_assoc (e.δ ^ j),
      core_arithmetic_eq_lem_13728 h_step_hyp_47786, mul_one, polynomial_rings_eq_lem_24, matrix_eq_lem_2252, matrix_eq_lem_2252, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have y2 : polynomial_rings_eq_lem_24 F S β * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H u⁻¹ * coeffDef_30 p e.H (-e.μ) e.W) ^ j * polynomial_rings_eq_lem_24 F S β⁻¹ = (p : ℂ) ^ j • polynomial_rings_eq_lem_24 F S (β * e.δ ^ N * e.δ ^ j * (β * e.δ ^ N)⁻¹)⁻¹ :=
    smul_right_injective _ (tensorLiouvilleDef_20 (p := p) j) (by
      dsimp only
      rw [← mul_one (_ * _ * _), ← matrix_eq_lem_1368 hS h2, ← mul_smul_comm, ← smul_mul_assoc, ← core_arithmetic_le_lem_1694, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (polynomial_rings_eq_lem_24 F S β),
        l, mul_one, mul_assoc (polynomial_rings_eq_lem_24 F S β), matrixDef_400, mul_smul_comm, mul_one, smul_mul_assoc, r, smul_mul_assoc, one_mul, pow_add, mul_smul])
  have core_arithmetic_le_lem_4728 := core_arithmetic_prop_of_abs_lem_26 w ideal_zmod_eventually_lem l (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658) u (core_arithmetic_le_lem_1694 ▸ Nat.cast_pow (α := ℂ) p j ▸ matrix_eq_lem_424 h2)
  have core_arithmetic_le_lem_2850 := core_arithmetic_prop_of_abs_lem_26 w ideal_zmod_eventually_lem l (fun i => by rw [dotProduct_neg, abs_neg]; exact core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658 i) u⁻¹ (y2 ▸ Nat.cast_pow (α := ℂ) p j ▸ matrix_eq_lem_424 (core_arithmetic_eq_lem_25606 h2))
  have a1 := Nat.cast_pow (α := ℂ) p N ▸ matrix_eq_lem_424 (F := F) (S := S) h1
  have a2 := Nat.cast_pow (α := ℂ) p N ▸ matrix_eq_lem_424 (F := F) (S := S) (core_arithmetic_eq_lem_25606 h1)
  have hm := core_arithmetic_eq_lem_17142 hS f h1
  rw [matrix_eq_lem_2252, ← Matrix.mul_assoc, ← abelian_heights_eq_lem_3062 hS h1, Matrix.mul_assoc, two_mul, pow_add, mul_smul, ← Matrix.mul_smul, tensorPower]
  let s := (artinGaloisDef_144 e).subtype.mapMatrix (m := Fin e.s.N)
  obtain ⟨A, a⟩ : ∃ A, s A = polynomial_rings_eq_lem_24 F S β := ⟨of fun i j => ⟨_, core_arithmetic_mem_lem_194 hS f h1 i j⟩, rfl⟩
  obtain ⟨A', a'⟩ : ∃ A, s A = polynomial_rings_eq_lem_24 F S β⁻¹ := ⟨of fun i j => ⟨_, core_arithmetic_mem_lem_194 hS f (core_arithmetic_eq_lem_25606 h1) i j⟩, rfl⟩
  have pm : ∀ ν, MatrixLinearNs342 ℂ e.H ν 1 = s (MatrixLinearNs342 _ e.H ν 1) := fun ν => ((diagonal_map (map_zero _)).trans (by simp [MatrixLinearNs342, apply_ite])).symm
  rw [← a] at r l core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 a1 hm ⊢
  rw [← a'] at r l core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 a2
  rw [pm, ← map_mul, ← map_mul] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
  obtain ⟨m, m', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := K A A' (core_arithmetic_prop_of_matrix_inj_lem (artinGaloisDef_144 e).subtype.injective hm)
    (Matrix.map_injective (artinGaloisDef_144 e).subtype.injective (show s _ = s _ by rw [map_mul, r, map_one])) core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
  replace polynomial_rings_eq_lem_4406 : s m' * s m = 1 := by rw [← map_mul, polynomial_rings_eq_lem_4406, map_one]
  replace polynomial_rings_exists_lem_690 : ArtinGaloisNs846 e.w.V (s A * s m) := map_mul s A m ▸ polynomial_rings_exists_lem_690
  replace core_arithmetic_le_lem_4402 : ArtinGaloisNs846 e.w.V (s m' * s A') := map_mul s m' A' ▸ core_arithmetic_le_lem_4402
  have fx : ∀ m i j, ((p : ℂ) ^ N • s m) i j ∈ artinGaloisDef_144 e := fun m i j => mul_mem (pow_mem (natCast_mem _ p) N) (m i j).2
  obtain ⟨Γ, c1, c2⟩ := toW (fx m') (by have := core_arithmetic_le_lem_4402.mul a1; rwa [mul_smul_comm, mul_assoc, l, mul_one] at this)
  obtain ⟨Γ', matrix_linear_eq_lem_12938, -⟩ := toW (fx m) (by have := a2.mul polynomial_rings_exists_lem_690; rwa [smul_mul_assoc, ← mul_assoc, l, one_mul] at this)
  have submoduleDef_184 : artin_galois_eq_lem_1714 e.H u ^ N = artin_galois_eq_lem_1714 e.H (u ^ N) := N.rec (by simp [MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_eq_lem_3598]) fun N ih => by rw [pow_succ, pow_succ, ih, MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_eq_lem_1886]
  refine ⟨Γ * artin_galois_eq_lem_1714 e.H (u ^ N), witt_subspace_prop_lem_944 (Γ' := artin_galois_eq_lem_1714 e.H (u ^ N)⁻¹ * Γ') ((MatrixLinearNs1452.matrix_eq_lem_2416 _ mvpoly_poly_eq_lem_1986).mul (MatrixLinearNs1452.matrix_eq_lem_2416 (IsSumEqZeroPred24 e) (MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_ne_zero_lem_616 (u ^ N))))
    (MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_exists_lem_1462 polynomial_rings_eq_lem_4406 ((matrix_eq_lem_114 _ _).symm.trans (by rw [MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_eq_lem_11394, matrix_eq_lem_820]))) (MatrixLinearNs1452.matrix_abs_lt_lem_56 (fun i j c => ?_) (fun i j c => ?_) (MatrixLinearNs1452.MatrixLinearNs2.core_arithmetic_iff_lem_22 _))
    (by rw [matrix_eq_lem_114, c1, smul_mul_assoc]; rfl) (by rw [matrix_eq_lem_114, matrix_linear_eq_lem_12938, mul_smul_comm]), ?_, _, _, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, ?_, ?_⟩
  · exact (congrArg (artinGaloisDef_144 e).subtype (polynomial_rings_eq_lem_3516 i j c)).trans (map_zero _)
  · exact (congrArg (IsSumEqZeroPred24 e) (MatrixLinearNs1452.matrix_linear_mem_lem_910 (zero_mem _) _ i j c)).trans (map_zero _)
  · rw [Matrix.map_mul, c2, ← submoduleDef_184, Matrix.map_pow, mvpoly_poly_ideal_mem_lem_34]
  · exact MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_exists_lem_1462 polynomial_rings_eq_lem_4406 l
  · rw [← submoduleDef_184, mul_assoc Γ, ← Commute.mul_pow (commute_diagonal _ _), matrix_eq_lem_114 Γ, c1, matrix_eq_lem_2456, smul_mul_assoc, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc (s m'), ← Matrix.mul_assoc (_ * s m), mul_assoc, mul_eq_one_comm.1 polynomial_rings_eq_lem_4406, mul_one]

end PureShimura.ArtinGaloisNs1838.ArtinGaloisNs2186
