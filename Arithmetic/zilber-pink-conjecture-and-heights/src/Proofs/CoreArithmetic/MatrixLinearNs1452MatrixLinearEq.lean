import Proofs.CoreArithmetic.MatrixLinearNs1452InjTypeclass
import Proofs.MatrixLinear.MatrixLinearNs1452Submodule222
import Proofs.CombinatoricsGraph.MatrixLinearNs2CombinatoricsGraphNs1052
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
variable {i j : Fin n} {m : ℤ} {ν μ ρ : Fin l → ℤ} {Λ Λ' : ArtinGaloisFramesNs l} {Ψ : Set (Fin l → ℤ)} {g g' u : CoreArithmeticNs1920 n R}

def matrix_linear_eq_lem_166 (w : coreArithmeticDef_664 l) : InjTypeclass l := w.toAddMonoidHom.toIntLinearMap
variable (H R Λ) in
def IsZmodLePred2 : Submonoid (CoreArithmeticNs1920 n R) where
  carrier := {g | g ∈ G H Λ ⊤ ∧ ∃ w, CombinatoricsGraphNs4 H w g ∧ matrix_linear_eq_lem_166 w ∈ coreArithmeticDef_392 H Λ}
  one_mem' := ⟨one_mem _, _, MatrixLinearNs2.core_arithmetic_eq_lem_3398 (one_mem (T H ⊤)), one_mem (coreArithmeticDef_392 H Λ)⟩
  mul_mem' := fun ⟨a, _, b, c⟩ ⟨d, _, e, f⟩ => ⟨mul_mem a d, _, b.mul e, mul_mem c f⟩
theorem core_arithmetic_le_lem_6536 : T H ⊤ ≤ IsZmodLePred2 H R Λ := fun _ h => ⟨matrix_linear_ne_zero_lem_222 h, _, MatrixLinearNs2.core_arithmetic_eq_lem_3398 h, one_mem (coreArithmeticDef_392 H Λ)⟩
theorem core_arithmetic_exists_lem_1256 (c : MatrixLinearNs510 H i j m ν) (h : H.wt i ∈ Λ) (a b : R) : x H i a * x H j b * x H i a ∈ G H Λ ⊤ :=
  mul_mem (mul_mem (matrix_linear_le_lem_2054 c.polynomial_rings_prop_lem_12 h trivial) (matrix_linear_le_lem_2054 c.matrix_linear_ne_zero_lem_6 (c.mvpoly_poly_eq_lem_14 ▸ neg_mem h) trivial)) (matrix_linear_le_lem_2054 c.polynomial_rings_prop_lem_12 h trivial)
theorem MatrixLinearNs2206.abs_exists_lem_236 (γ : MatrixLinearNs2206 H R) {ω} (h : ω ∈ coreArithmeticDef_392 H Λ) : ∃ s ∈ G H Λ (⊤ : Subring R), ∃ w, CombinatoricsGraphNs4 H w s ∧ matrix_linear_eq_lem_166 w = ω := by
  induction h using Submonoid.closure_induction with
  | one => exact ⟨1, one_mem _, _, MatrixLinearNs2.core_arithmetic_eq_lem_3398 (one_mem (T H ⊤)), rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨s, s1, w, s2, rfl⟩ := ha
    obtain ⟨t, t1, v, t2, rfl⟩ := hb
    exact ⟨_, mul_mem s1 t1, _, s2.mul t2, rfl⟩
  | mem a h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    obtain ⟨p, hp, up⟩ := γ.coreArithmeticDef_20 (γ.artin_galois_exists_lem_268 c)
    obtain ⟨q, hq⟩ := up.exists_right_inv
    exact ⟨_, core_arithmetic_exists_lem_1256 c h q (-1), _, MatrixLinearNs2.core_arithmetic_prop_lem_1438 γ.toArtinGaloisNs636 c hp (by rw [hq, one_mul]), rfl⟩
theorem MatrixLinearNs2206.core_arithmetic_exists_lem_752 {k : Type} [Field k] {g : CoreArithmeticNs1920 n k} (γ : MatrixLinearNs2206 H k) (hμ : PolynomialRingsNs1660 H Λ μ) (hν : PolynomialRingsNs1660 H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ μ, ∃ s ∈ IsZmodLePred2 H k Λ, ∃ u' ∈ CoreArithmeticNs3786 H Λ ⊤ ν, g = u * s * u' := by
  have := MatrixLinearNs2.SchemesCurvesNs32 γ.toArtinGaloisNs636 γ.submodule_eq_lem_354 (Z := {z | ∃ s ∈ IsZmodLePred2 H k Λ, ∃ u' ∈ CoreArithmeticNs3786 H Λ ⊤ ν, z = s * u'}) ?_ hμ
    ⟨1, one_mem _, 1, one_mem _, (one_mul _).symm⟩
    (by rintro t _ ⟨s, a, u, b, rfl⟩; exact ⟨_, mul_mem (core_arithmetic_le_lem_6536 (MatrixLinearNs2.matrix_linear_mem_lem_2716 t)) a, u, b, (mul_assoc _ _ _).symm⟩) hg
  · obtain ⟨u, a, _, ⟨s, b, u', c, rfl⟩, e⟩ := this
    exact ⟨u, a, s, b, u', c, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi linear_recurrence_eq_lem_486 e a _ ⟨s, s0, u, hu, rfl⟩
  obtain ⟨s1, w, s2, -⟩ := id s0
  obtain ⟨i', c, e1, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := s2.pass γ.toArtinGaloisNs636 s1 hi linear_recurrence_eq_lem_486
  obtain ⟨j', d, e2, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := s2.pass γ.toArtinGaloisNs636 s1 (MatrixLinearNs2.matrix_linear_ne_zero_lem_768 e hi) (MatrixLinearNs2.artin_galois_mem_lem_760 e linear_recurrence_eq_lem_486)
  have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
  by_cases f : 0 < H.wt i' ⬝ᵥ ν
  · exact ⟨0, _, ⟨s, s0, _, mul_mem (MatrixLinearNs2.matrix_linear_mem_lem_2126 p2 f (a := c * a) trivial) hu, rfl⟩, by rw [matrix_linear_ne_zero_lem_14, one_mul, ← mul_assoc, core_arithmetic_ne_zero_lem_70, mul_assoc]⟩
  by_cases a0 : a = 0
  · exact ⟨0, _, ⟨s, s0, u, hu, rfl⟩, by rw [a0, matrix_linear_ne_zero_lem_14, matrix_linear_ne_zero_lem_14]⟩
  obtain ⟨m, η, o⟩ := γ.submodule_eq_lem_354.artin_galois_exists_lem_268 (MatrixLinearNs2.matrix_linear_ne_zero_lem_768 e hi) ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := γ.coreArithmeticDef_20 (γ.artin_galois_exists_lem_268 o)
  refine ⟨(p * a)⁻¹, _, ⟨_, mul_mem (⟨core_arithmetic_exists_lem_1256 o (MatrixLinearNs2.artin_galois_mem_lem_760 e linear_recurrence_eq_lem_486) (-(p * a)⁻¹) a, _, MatrixLinearNs2.core_arithmetic_prop_lem_1438 γ.toArtinGaloisNs636 o hp
    (by have := up.ne_zero; field_simp), core_arithmetic_le_lem_3198 o (MatrixLinearNs2.artin_galois_mem_lem_760 e linear_recurrence_eq_lem_486)⟩ : _ ∈ IsZmodLePred2 H k Λ) s0, _, mul_mem (MatrixLinearNs2.matrix_linear_mem_lem_2126 core_arithmetic_exists_lem_182
      (by have := hν i' p1 p2; rw [MatrixLinearNs2.matrix_linear_eq_zero_lem_1654 e']; omega) (a := d * (p * a)⁻¹) trivial) hu, rfl⟩, ?_⟩
  rw [mul_assoc _ s, ← mul_assoc s (x H j' _), ← matrix_linear_ne_zero_lem_334]
  simp only [← mul_assoc, γ.coeff_abs_exists_lem_6 o.polynomial_rings_prop_lem_12, add_neg_cancel, matrix_linear_ne_zero_lem_14, one_mul]
  rw [mul_assoc (x H i a) (x H j _), γ.coeff_abs_exists_lem_6 o.polynomial_rings_prop_lem_12, neg_add_cancel, matrix_linear_ne_zero_lem_14, mul_one]

section
variable {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R))
include h2
theorem matrix_surj_le_lem (h : g ∈ G H Λ ⊤) : φ.mapMatrix g ∈ G H Λ ⊤ :=
  (sup_le (polynomial_rings_le_lem_1844 fun ν u _ _ => Submonoid.mem_comap.2 (convex_measure_eq_of_matrix_lem_154 φ ν u ▸ matrix_linear_ne_zero_lem_222 (matrix_linear_ne_zero_lem_494 ν trivial trivial)))
    (core_arithmetic_le_lem_1444 fun i a b c _ => Submonoid.mem_comap.2 (matrix_eq_lem_446 φ h2 i c ▸ matrix_linear_le_lem_2054 a b trivial)) : _ ≤ (G H Λ ⊤).comap φ.mapMatrix) h
variable (s : Function.Surjective φ)
include s
theorem matrix_le_lem_194 : U H ⊤ Ψ ≤ (U H ⊤ Ψ).map φ.mapMatrix := core_arithmetic_le_lem_1444 fun i a b c _ => by
  obtain ⟨c, rfl⟩ := s c; exact ⟨_, matrix_linear_ne_zero_lem_592 a b trivial, matrix_eq_lem_446 φ h2 i c⟩
omit h2 in
theorem matrix_le_lem_58 [IsLocalHom φ] : T H ⊤ ≤ (T H ⊤).map φ.mapMatrix := polynomial_rings_le_lem_1844 fun ν u _ _ => by
  obtain ⟨a, ha⟩ := s u
  obtain ⟨v, rfl⟩ := isUnit_of_map_unit φ a (ha ▸ u.isUnit)
  exact ⟨_, matrix_linear_ne_zero_lem_494 ν (u := v) trivial trivial, (convex_measure_eq_of_matrix_lem_154 φ ν v).trans (congrArg _ (Units.ext ha))⟩
theorem matrix_exists_lem_8 [IsLocalHom φ] : G H Λ ⊤ ≤ (G H Λ ⊤).map φ.mapMatrix :=
  sup_le ((matrix_le_lem_58 φ s).trans (Submonoid.monotone_map matrix_linear_ne_zero_lem_222)) ((matrix_le_lem_194 φ h2 s).trans (Submonoid.monotone_map matrix_linear_le_lem_1520))
end
theorem Std.refine (σ : Std H) (ν) : ∃ ρ, (∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0) ∧ (∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ ν) ∧
    ∀ a, 0 < H.wt a ⬝ᵥ -ρ → 0 ≤ H.wt a ⬝ᵥ -ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun a => |H.wt a ⬝ᵥ 1|
  have k : ∀ a, (H.wt a ⬝ᵥ ν < 0 → H.wt a ⬝ᵥ ((M + 1) • ν + 1) < 0) ∧ (0 < H.wt a ⬝ᵥ ν → 0 < H.wt a ⬝ᵥ ((M + 1) • ν + 1)) := fun a => by
    have := abs_le.1 (hM a)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩
  refine ⟨(M + 1) • ν + 1, fun a b c => ?_, fun a b => by have := k a; omega, fun a => by
    have := k a; rw [dotProduct_neg, dotProduct_neg]; omega⟩
  have z : H.wt a ⬝ᵥ ν = 0 := by have := k a; omega
  rw [dotProduct_add, dotProduct_smul, z, smul_zero, zero_add] at c
  exact MatrixLinearNs2.core_arithmetic_eq_lem_14434 (Λ := ⊤) σ a b trivial c
section
variable (γ : ArtinGaloisNs636 H R) (z : ∀ v ∈ Λ', v ∈ Λ ∧ v ⬝ᵥ μ = 0)
include γ z
theorem ArtinGaloisNs636.norm_integral_eq_of_measurable_lem (h : g ∈ G H Λ' ⊤) (h' : g' ∈ G H Λ' ⊤) (e : g * g' = 1) (hu : u ∈ CoreArithmeticNs3786 H Λ ⊤ μ) : g * u * g' ∈ CoreArithmeticNs3786 H Λ ⊤ μ := by
  have k : ∀ v ∈ Λ', ∀ w ∈ convex_measure_le_lem_54 Λ μ 0, v + w ∈ convex_measure_le_lem_54 Λ μ 0 := fun v a w b =>
    ⟨add_mem (z v a).1 b.1, by rw [add_dotProduct, (z v a).2, zero_add]; exact b.2⟩
  refine γ.matrix_linear_iff_lem_258.2 ⟨((γ.matrix_linear_le_lem_1216 h).1.mul (γ.matrix_linear_iff_lem_258.1 hu).1).mul (γ.matrix_linear_le_lem_1216 h').1, ?_⟩
  rw [← e, ← sub_mul, ← mul_sub_one]
  exact matrix_abs_lt_lem_56 (matrix_abs_lt_lem_56 (γ.matrix_linear_le_lem_1216 h).2 (γ.matrix_linear_iff_lem_258.1 hu).2 k) (γ.matrix_linear_le_lem_1216 h').2 fun v a w b => add_comm w v ▸ k w b v a
def ArtinGaloisNs636.PolynomialRingsRingNs : Submonoid (CoreArithmeticNs1920 n R) where
  carrier := {g | ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ μ, ∃ m ∈ G H Λ' ⊤, g = u * m}
  one_mem' := ⟨1, one_mem _, 1, one_mem _, (one_mul _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨u, a, m, b, rfl⟩ ⟨v, c, t, d, rfl⟩
    obtain ⟨m', m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := γ.matrix_linear_exists_lem_162 b
    exact ⟨_, mul_mem a (γ.norm_integral_eq_of_measurable_lem z b m1 log_sum_prod_exists_lem c), _, mul_mem b d, by simp only [mul_assoc, ← mul_assoc m', abelian_heights_eq_lem_2914, one_mul]⟩
theorem ArtinGaloisNs636.core_arithmetic_exists_lem_480 (h : g ∈ γ.PolynomialRingsRingNs z) : ∃ m ∈ G H Λ' ⊤, ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ μ, g = m * u := by
  obtain ⟨u, a, m, b, rfl⟩ := h
  obtain ⟨m', m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := γ.matrix_linear_exists_lem_162 b
  exact ⟨m, b, _, γ.norm_integral_eq_of_measurable_lem z m1 b abelian_heights_eq_lem_2914 a, by rw [← mul_assoc, ← mul_assoc, log_sum_prod_exists_lem, one_mul]⟩
theorem ArtinGaloisNs636.core_arithmetic_eq_zero_lem_90 (h : g ∈ G H Λ' ⊤) : g ∈ γ.PolynomialRingsRingNs z := ⟨1, one_mem _, g, h, (one_mul _).symm⟩
theorem ArtinGaloisNs636.core_arithmetic_ne_zero_lem_360 (z' : ∀ v ∈ Λ, v ⬝ᵥ μ = 0 → v ∈ Λ') (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ μ) : CoreArithmeticNs3786 H Λ ⊤ ρ ≤ γ.PolynomialRingsRingNs z :=
  core_arithmetic_le_lem_1444 fun i a b _ _ => (r i b.2).eq_or_lt.elim (fun e => γ.core_arithmetic_eq_zero_lem_90 z (matrix_linear_le_lem_2054 a (z' _ b.1 e.symm) trivial))
    fun e => ⟨_, MatrixLinearNs2.matrix_linear_mem_lem_2126 b.1 e trivial, 1, one_mem _, (mul_one _).symm⟩
end

variable (γ : MatrixLinearNs2206 H R) (δ : CoreArithmeticNs654 H R)
include γ δ
theorem MatrixLinearNs2206.abelianHeightsDef_4 {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (r : ∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0)
    (hm : MatrixLinearNs2814 H.L g) (e : g * g' = 1) (hs : g ∈ PolynomialRingsNs1658 H R Λ) (hs' : g' ∈ PolynomialRingsNs1658 H R Λ) (h1 : φ.mapMatrix g = 1) :
    ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ (-ρ), ∃ t ∈ T H ⊤, ∃ u' ∈ CoreArithmeticNs3786 H Λ ⊤ ρ, g = u * t * u' :=
  let ⟨u, a, u', b, m, c, d, f⟩ := γ.polynomial_rings_prop_of_mvpoly_poly_lem_702 φ r hm e hs hs' h1
  ⟨u, a, m, δ.tor c.2 c.1.exists_right_inv.choose_spec f fun _ => trivial, u', b, d⟩
theorem MatrixLinearNs2206.lift {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (s : Function.Surjective φ)
    (hm : MatrixLinearNs2814 H.L g) (e : g * g' = 1) (hs : g ∈ PolynomialRingsNs1658 H R Λ) (hs' : g' ∈ PolynomialRingsNs1658 H R Λ) (h1 : φ.mapMatrix g ∈ G H Λ ⊤) : g ∈ G H Λ ⊤ := by
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_exists_lem_8 φ γ.two s h1
  obtain ⟨k', linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ := γ.matrix_linear_exists_lem_162 linear_recurrence_eq_lem_486
  obtain ⟨u, a, t, b, u', c, d⟩ := γ.abelianHeightsDef_4 δ φ (fun a b => MatrixLinearNs2.core_arithmetic_eq_lem_14434 (Λ := ⊤) γ.submodule_eq_lem_354 a b trivial) (hm.mul (γ.matrix_linear_le_lem_1216 linear_recurrence_eq_lem_320).1) (MatrixLinearNs2.matrix_linear_exists_lem_1462 e linear_recurrence_eq_lem_372)
    (matrix_abs_lt_lem_56 hs (γ.matrix_linear_le_lem_1216 linear_recurrence_eq_lem_320).2 (MatrixLinearNs2.core_arithmetic_iff_lem_22 Λ)) (matrix_abs_lt_lem_56 (γ.matrix_linear_le_lem_1216 linear_recurrence_eq_lem_486).2 hs' (MatrixLinearNs2.core_arithmetic_iff_lem_22 Λ)) (by rw [map_mul, ← linear_recurrence_eq_lem_500, ← map_mul, linear_recurrence_eq_lem_844, map_one])
  rw [← mul_one g, ← linear_recurrence_eq_lem_372, ← mul_assoc, d]
  exact mul_mem (mul_mem (mul_mem (matrix_linear_le_lem_2096 a) (matrix_linear_ne_zero_lem_222 b)) (matrix_linear_le_lem_2096 c)) linear_recurrence_eq_lem_486
theorem MatrixLinearNs2206.core_arithmetic_le_of_norm_lem_20 {w} (hg : g ∈ G H Λ ⊤) (h : CombinatoricsGraphNs4 H w g) (hw : matrix_linear_eq_lem_166 w ∈ coreArithmeticDef_392 H Λ') : g ∈ G H Λ' ⊤ := by
  obtain ⟨s, s1, w', s2, witt_subspace_eq_lem_2272⟩ := γ.abs_exists_lem_236 hw
  obtain rfl : w' = w := AddEquiv.ext (LinearMap.congr_fun witt_subspace_eq_lem_2272)
  obtain ⟨t, ht, rfl⟩ := δ.coreArithmeticDef_68 (γ.map (Subring.topEquiv (R := R)).symm.toRingHom).two (matrix_linear_le_lem_906 le_top hg) (matrix_linear_le_lem_906 le_top s1) h s2
  exact mul_mem s1 (matrix_linear_ne_zero_lem_222 ht)
theorem MatrixLinearNs2206.core_arithmetic_exists_lem_710 [IsLocalRing R] (hg : g ∈ G H Λ ⊤) (hl : IsUnit (lead H ν g)) :
    ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ (-ν), ∃ u' ∈ CoreArithmeticNs3786 H Λ ⊤ ν, ∃ m ∈ G H (polynomial_rings_eq_lem_776 Λ ν) ⊤, g = u * m * u' := by
  obtain ⟨ρ, r1, r2, matrix_linear_le_lem_238⟩ := γ.submodule_eq_lem_354.refine ν
  have r : PolynomialRingsNs1660 H Λ ρ := fun a b _ => r1 a b
  let φ := IsLocalRing.residue R
  have sj : Function.Surjective φ := IsLocalRing.residue_surjective
  have γ' := γ.map φ
  obtain ⟨u, u1, s, ⟨s1, w, s2, witt_subspace_eq_lem_2272⟩, v, v1, e⟩ := γ'.core_arithmetic_exists_lem_752 r.mvpoly_poly_eq_lem_14 r (matrix_surj_le_lem φ γ.two hg)
  have l := hl.map φ
  rw [polynomial_rings_prop_of_mvpoly_poly_lem_858, e, coeff_eq_zero_lem_26 (Or.inr (matrix_linear_le_lem_1716 (γ'.matrix_linear_le_lem_968 (fun a _ b => r2 a b.2) v1).2).2),
    coeff_eq_zero_lem_26 (Or.inl (matrix_linear_le_lem_1716 (γ'.matrix_linear_le_lem_968 (fun a _ b => matrix_linear_le_lem_238 a b.2) u1).2).1)] at l
  have d : ∀ v, MatrixLinearProductsNs H ρ Λ v → 0 ≤ v ⬝ᵥ ν := by rintro _ ⟨⟨a, rfl⟩, -, b⟩; exact r2 a b
  obtain ⟨s, witt_subspace_eq_lem_3180, rfl⟩ := matrix_exists_lem_8 φ γ.two sj (γ'.core_arithmetic_le_of_norm_lem_20 (δ.map φ) s1 s2 (γ.submodule_eq_lem_354.core_arithmetic_le_lem_3140 r d witt_subspace_eq_lem_2272 (by
    rintro _ ⟨⟨b, rfl⟩, -, f⟩
    exact by_contra fun t => (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left l)).ne_zero
      (det_eq_zero_of_column_eq_zero ⟨b, r2 b f⟩ fun a => s2 a b fun q => t (a.2.trans_eq (congrArg (· ⬝ᵥ ν) q))))))
  replace u1 := matrix_le_lem_194 φ γ.two sj u1
  replace v1 := matrix_le_lem_194 φ γ.two sj v1
  obtain ⟨u, u1, rfl⟩ := u1
  obtain ⟨v, v1, rfl⟩ := v1
  obtain ⟨u', core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := γ.matrix_linear_exists_lem_162 (matrix_linear_le_lem_2096 u1)
  obtain ⟨t, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := γ.matrix_linear_exists_lem_162 (mul_mem (matrix_linear_le_lem_906 inf_le_left witt_subspace_eq_lem_3180) (matrix_linear_le_lem_2096 v1))
  have g1 := mul_mem (mul_mem core_arithmetic_eq_lem_20322 hg) t2
  obtain ⟨g', g2, coreArithmeticDef_2204, -⟩ := γ.matrix_linear_exists_lem_162 g1
  obtain ⟨a, a1, b, mvpoly_poly_eq_lem_1986, c, c1, f⟩ := γ.abelianHeightsDef_4 δ φ r1 (γ.matrix_linear_le_lem_1216 g1).1 coreArithmeticDef_2204 (γ.matrix_linear_le_lem_1216 g1).2 (γ.matrix_linear_le_lem_1216 g2).2 (by
    rw [map_mul, map_mul, e]; simp only [← map_mul]; rw [mul_assoc u, ← mul_assoc u', u4, one_mul, matrix_linear_le_lem_2088, map_one])
  have z : ∀ v ∈ polynomial_rings_eq_lem_776 Λ ν, v ∈ Λ ∧ v ⬝ᵥ ν = 0 := fun _ a => a
  have z' : ∀ v ∈ polynomial_rings_eq_lem_776 Λ ν, v ∈ Λ ∧ v ⬝ᵥ -ν = 0 := fun v a => by simpa using z v a
  have p := γ.core_arithmetic_ne_zero_lem_360 z (fun _ a b => ⟨a, b⟩) r2
  obtain ⟨y, core_arithmetic_le_lem_1694, m, m1, y2⟩ := γ.core_arithmetic_ne_zero_lem_360 z' (fun _ a b => ⟨a, neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans b)⟩) matrix_linear_le_lem_238 (mul_mem u1 a1)
  obtain ⟨m', log_sum_prod_exists_lem, y', h_val_hyp_172, IsWittSubspaceLtPred50⟩ := γ.core_arithmetic_exists_lem_480 z (mul_mem (mul_mem (γ.core_arithmetic_eq_zero_lem_90 z (mul_mem m1 (matrix_linear_ne_zero_lem_222 mvpoly_poly_eq_lem_1986))) (p c1)) (mul_mem (γ.core_arithmetic_eq_zero_lem_90 z witt_subspace_eq_lem_3180) (p v1)))
  refine ⟨y, core_arithmetic_le_lem_1694, y', h_val_hyp_172, m', log_sum_prod_exists_lem, ?_⟩
  rw [mul_assoc, ← IsWittSubspaceLtPred50, ← mul_assoc, ← mul_assoc y, ← mul_assoc y, ← y2, mul_assoc u, mul_assoc u, ← f, mul_assoc, mul_assoc, matrix_linear_lt_lem_352, mul_one,
    ← mul_assoc, wittMvpolyPolyDef_84, one_mul]
omit γ δ
theorem Std.submoduleZmodDef_2 (σ : Std H) : ∃ c, 0 < c ∧ ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → MatrixLinearNs2206 H R ∧ CoreArithmeticNs654 H R :=
  let ⟨c, a, _, b⟩ := σ.convexMeasureDef_464; let ⟨d, e⟩ := MatrixLinearNs2.MatrixLinearStruct130 σ
  ⟨c + d, by omega, fun c' f R _ u => ⟨b c' (by omega) R u, e c' (by omega) R u⟩⟩
theorem MatrixLinearNs208 : IsFinrankExistsPred134 := fun n l H σ => by
  obtain ⟨c, c0, c1⟩ := σ.submoduleZmodDef_2
  refine ⟨c, c0, fun Λ R _ ok ν g h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  exact ⟨⟨γ.matrix_linear_mem_of_mvpoly_poly_lem_134 h.2 h.1.exists_right_inv.choose_spec (fun _ _ a => (a trivial).elim) fun _ _ a => (a trivial).elim,
    fun ⟨u, a, u', b, m, c, d, e⟩ => d ▸ γ.matrix_linear_prop_lem_1956 a b c.1 e⟩, fun _ => γ.core_arithmetic_exists_lem_710 δ⟩

end PureShimura.MatrixLinearNs1452
