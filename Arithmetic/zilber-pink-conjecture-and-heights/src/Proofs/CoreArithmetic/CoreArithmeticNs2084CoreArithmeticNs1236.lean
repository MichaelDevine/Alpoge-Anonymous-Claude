import Proofs.CombinatoricsGraph.CoreArithmeticNs2084CoreArithmeticLe
import Proofs.MatrixLinear.XMatrixLinearExistsPart2
import Proofs.MatrixLinear.ArtinGaloisNs1838MvpolyPolySupp
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82
import Proofs.CoreArithmetic.SchemesCurvesNs588CoreArithmeticNs2678

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2084
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs1734.K CoreArithmeticNs1734.X SchemesCurvesNs592 IsLocalRing
open Lie (MatrixLinearNs34)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over)
open MatrixLinearNs1452 (G T)
open MatrixLinearNs1452.CoreArithmeticNs1874 (combinatorics_graph_mem_lem_60)

variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {A : Type} [CommRing A] {L L' L'' M : ℕ} {a : CoreArithmeticNs3552 e L} {b : CoreArithmeticNs3552 e L'}
  {c : CoreArithmeticNs3552 e L''} {α β θ : CoreArithmeticNs1920 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {E E' : ArtinGaloisNs1316 e} {ξ : a.R →+* e.w.V}
variable (e) in
structure CoreArithmeticNs1236 : Prop extends WittSubspaceNs754 e where
  core_arithmetic_ne_zero_lem_632 : ∃ c, IsUnit (c.factorial : e.W) ∧ CoreArithmeticNs1482 e.H c
theorem matrix_le_lem_204 (k : PolynomialRingsNs1928 WittSubspaceNs754) (aut : MatrixLinearNs1452.IsArtinGaloisExistsPred448) : PolynomialRingsNs1928 CoreArithmeticNs1236 := (k.core_arithmetic_eq_lem_264 (matrix_linear_exists_lem_1078 (Q := fun H c _ => CoreArithmeticNs1482 H c) fun _ _ _ σ =>
  (core_arithmetic_ne_zero_lem_632 aut σ).imp fun _ h => ⟨h.1, fun _ => h.2⟩)).mono fun _ ⟨κ, c, l, u⟩ => ⟨κ, c, core_arithmetic_eq_of_prime_lem_112 combinatorics_graph_prop_lem_2 l (SchemesCurvesNs592.matrix_linear_eq_lem_128 κ.matrix_linear_eq_lem_7568), u⟩
variable (e) in
abbrev IsDerivExistsPred14 : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem matrix_inj_eq_lem_10 : Function.Injective (IsDerivExistsPred14 e) := e.w.V.subtype_injective.comp (inj_eq_lem_352 e.toLoc)
theorem matrix_eq_lem_114 {r s t : Type} [Fintype s] (g : Matrix r s e.W) (h : Matrix s t e.W) : mvpolyPolyDef_574 e (g * h) = mvpolyPolyDef_574 e g * mvpolyPolyDef_574 e h :=
  Matrix.map_mul (f := IsDerivExistsPred14 e)
theorem matrix_eq_lem_820 : mvpolyPolyDef_574 e (1 : ArtinGaloisNs1350 e) = 1 := matrix_prime_eq_lem_4 (IsDerivExistsPred14 e)
theorem core_arithmetic_dvd_lem_90 {R : Type} [CommRing R] {x x' : R →+* e.W} (h : e.ι.comp x = e.ι.comp x') : x = x' :=
  RingHom.ext fun r => inj_eq_lem_352 e.toLoc (DFunLike.congr_fun h r)
theorem core_arithmetic_le_lem_1308 : 3 ∣ 3 * M := dvd_mul_right 3 M
namespace CoreArithmeticNs1236
variable (κ : CoreArithmeticNs1236 e)
include κ
theorem convexMeasureDef_464 (j : e.W →+* A) : MatrixLinearNs1452.MatrixLinearNs2206 e.H A ∧ MatrixLinearNs1452.MatrixLinearNs2.CoreArithmeticNs654 e.H A := let ⟨_, u, k⟩ := κ.core_arithmetic_ne_zero_lem_632; k.submoduleZmodDef_2 A (core_arithmetic_eq_lem_15074 u j)
theorem convexMeasureDef_860 : MatrixLinearNs1452.ArtinGaloisNs636 e.H e.W := (κ.convexMeasureDef_464 (.id _)).1.toArtinGaloisNs636
theorem poly_analytic_eq_lem : MatrixLinearNs1452.ArtinGaloisNs636 e.H ℂ := (κ.convexMeasureDef_464 (IsDerivExistsPred14 e)).1.toArtinGaloisNs636
theorem polynomial_rings_le_lem_456 {g : ArtinGaloisNs1350 e} (h : g ∈ G e.H ⊤ ⊤) : IsSchemesCurvesMemPred4 e.H g := ⟨κ.convexMeasureDef_860.matrix_linear_prop_lem_1686 h, fun _ _ f => combinatorics_graph_mem_lem_60 f κ.convexMeasureDef_860.two (fun _ _ => trivial) h⟩
theorem core_arithmetic_eq_lem_236 {g : ArtinGaloisNs1350 e} (a : MatrixLinearNs34 e.H.L g) (h : mvpolyPolyDef_574 e g ∈ G e.H ⊤ ⊤) : g ∈ G e.H ⊤ ⊤ := let ⟨_, u, k⟩ := κ.core_arithmetic_ne_zero_lem_632; k.loc _ u g a ℂ (IsDerivExistsPred14 e) h
theorem IsMatrixLinearLePred76 : (polynomial_rings_eq_lem_4420 p e.W).IsMaximal := show (Ideal.span _).IsMaximal from κ.ideal_eq_lem_440 ▸ maximalIdeal.isMaximal e.W
theorem rho : ∃ ρ : e.w.V →+* e.W ⧸ polynomial_rings_eq_lem_4420 p e.W, ρ.comp e.ι = Ideal.Quotient.mk _ := by
  let ε := RingEquiv.ofBijective (Ideal.quotientMap (maximalIdeal e.w.V) e.ι κ.val_mem_lem.ge) ⟨Ideal.quotientMap_injective' κ.val_mem_lem.le, fun v => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨w, t⟩ := (κ.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.2.2.2.2.2.1 v
    exact ⟨Ideal.Quotient.mk _ w, (Ideal.Quotient.eq.2 ((X.IsMatrixLinearLePred76 _ _).2 t)).symm⟩⟩
  exact ⟨ε.symm.toRingHom.comp (Ideal.Quotient.mk _), RingHom.ext fun w => ε.symm_apply_apply (Ideal.Quotient.mk _ w)⟩
theorem comp (l : 3 ∣ L) (l' : 3 ∣ L') (hb : b ∈ e.𝒜 L') {η g η' g'} (o : Over a b η g α) (o' : Over b c η' g' β) :
    Over a c (η.comp η') (Units.map η.mapMatrix.toMonoidHom g' * g) (β * α) := by
  obtain ⟨φ, f⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e hb
  have := a.tendsto_eq_lem_400
  refine ⟨fun i => ?_, (matrix_linear_iff_lem_1058 e.toPolynomialRingsNs1658).2 (matrix_linear_le_lem_816 (IsCoreArithmeticEqPred1214 (matrix_linear_eq_lem_9084 o') η) (matrix_linear_eq_lem_9084 o)), fun v => (one_smul _ _).trans
    (e.hH.2.1 ▸ (linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 (matrix_linear_eq_lem_2590 o') η) (matrix_linear_eq_lem_2590 o)).1.2 v), fun x y E h => ?_⟩
  · have h := PureShimura.SchemesCurvesNs588.combinatorics_graph_eq_lem_798 (matrix_linear_eq_lem_12010 o (.id _) φ i) ((PureShimura.SchemesCurvesNs588.matrix_linear_eq_lem_3778 (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e hb f)).matrix_linear_eq_of_matrix_lem_1364 (x := η)
      (Ideal.mem_span_singleton_self (p : a.R)) (matrix_linear_eq_lem_12010 o' φ (.id _)) (a.d i))
    rw [IsSumEqPred30, e.hH.2.1] at h
    simp only [ConvexMeasureNs1330.complex_analytic_eq_lem_4, RingHom.id_apply, artin_galois_eq_lem_88] at h
    exact h
  obtain ⟨E₁, u, v⟩ := matrix_linear_exists_lem_206 κ.core_arithmetic_eq_lem_106 l o h
  obtain ⟨E₂, u', v'⟩ := matrix_linear_exists_lem_206 κ.core_arithmetic_eq_lem_106 l' o' u
  refine ⟨E, E₂, h, core_arithmetic_eq_lem_9512 β α y ▸ u', ?_⟩
  rw [Nat.cast_one, one_smul, matrix_eq_lem_2252, ← Matrix.mul_assoc, v', Matrix.mul_assoc, v, ← Matrix.mul_assoc]
  exact congrArg (· * E) (Matrix.map_mul (f := e.w.V.subtype.comp x) (L := g'.1.map η)).symm
theorem submodule_abs_le_of_matrix_lem {a : CoreArithmeticNs3552 e (3 * M)} {ξ} (matrixDef_390 : M.Coprime p) (ha : a ∈ e.𝒜 _) (o : a.ArtinGaloisNs2186 ξ y E) (h : CoreArithmeticNs170 D p θ) (f : mvpoly_poly_eq_lem_4 θ y = y) :
    ∃ M', M'.Coprime p ∧ ∃ c ∈ e.𝒜 (3 * M'), ∃ η g η' g' ζ E', Over c a η g 1 ∧ Over c a η' g' θ ∧ RingHom.comp ζ η = ξ ∧
      RingHom.comp ζ η' = ξ ∧ c.ArtinGaloisNs2186 ζ y E' := by
  obtain ⟨d, cd, h⟩ := h
  obtain ⟨a₁, m₁, x₁, η₁, g₁, E₁, u₁, v₁, o₁⟩ := matrix_linear_exists_of_coprime_lem_4 ha (mul_assoc 3 M _).symm matrixDef_390 cd (matrix_iff_lem_14 h.1) (matrix_linear_mem_lem_128 o) ((matrix_linear_ne_zero_lem_240 y).symm ▸ o)
  obtain ⟨a₂, m₂, x₂, η₂, g₂, E₂, tensorLiouvilleDef_56, v₂, o₂⟩ := matrix_linear_exists_of_coprime_lem_4 ha (mul_assoc 3 M _).symm matrixDef_390 cd h (matrix_linear_mem_lem_128 o) (f.symm ▸ o)
  obtain ⟨c, m, η, η', g, g', ζ, w₁, w₂, rfl, rfl, E', w⟩ := e.val_fld_2590.meet _ _ m₁ _ m₂ _ _ _ _ _ u₁ tensorLiouvilleDef_56
  exact ⟨_, matrixDef_390.mul_left (cd.pow_left 2), c, m, _, _, _, _, ζ, E', mul_one (1 : CoreArithmeticNs1920 D.n ℚ) ▸ κ.comp core_arithmetic_le_lem_1308 core_arithmetic_le_lem_1308 m₁ w₁ o₁,
    mul_one θ ▸ κ.comp core_arithmetic_le_lem_1308 core_arithmetic_le_lem_1308 m₂ w₂ o₂, v₁, v₂, w⟩
theorem matrixDef (l : 3 ∣ L) (l' : 3 ∣ L') {η g η' g'} (o : Over a b η g 1) (o' : Over a b η' g' θ) (u : a.ArtinGaloisNs2186 ξ y E) (f : mvpoly_poly_eq_lem_4 θ y = y)
    (h : ξ.comp η' = ξ.comp η) (v : b.ArtinGaloisNs2186 (ξ.comp η) y E') : E' * coeff_deg_sum_mem_lem θ = ((g'.1 * g⁻¹.1).map ξ).map e.w.V.subtype * E' := by
  obtain ⟨E₂, s, t⟩ := matrix_linear_exists_lem_206 κ.core_arithmetic_eq_lem_106 l o' u
  rw [f, h] at s
  rw [← matrix_linear_eq_lem_12972 κ.core_arithmetic_eq_lem_106 l' v s, t, matrix_linear_eq_lem_12972 κ.core_arithmetic_eq_lem_106 l' (matrix_linear_eq_lem_6796 κ.core_arithmetic_eq_lem_106 l o u) s, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul,
    Units.inv_mul_cancel_right]
omit κ in
theorem convexMeasureDef_42 (i) : i ∈ Set.range (fun j => (e.s.low j).1) ↔ e.H.wt i ⬝ᵥ e.μ = -1 := by
  have := e.hH.2.2 i
  refine ⟨fun ⟨j, h⟩ => ?_, fun h => ⟨e.s.low.symm ⟨i, Fin.ext (by show _ = 0; omega)⟩, by simp⟩⟩
  rw [show e.s.w i = 0 from h ▸ (e.s.low j).2] at this
  exact eq_neg_of_add_eq_zero_left this
omit κ in
theorem lin_indep_eq_of_matrix_lem : Function.Injective fun j => (e.s.low j).1 := Subtype.val_injective.comp e.s.low.injective
theorem det_deriv_eq_lem_6 {η g} (o : Over a b η g α) : (of fun i j => a.d i (η (b.t j))) * (of fun i j => b.A i (e.s.low j).1).map η =
    (of fun i j => a.A i (e.s.low j).1) * (g.1.submatrix (fun j => (e.s.low j).1) fun j => (e.s.low j).1)ᵀ := Matrix.ext fun i j => by
  have : (∑ r, a.d i (η (b.t r)) • fun c => η (b.A r c)) _ = (g.1 *ᵥ ∑ r, a.d i (a.t r) • fun c => a.A r c) _ :=
    sumDef_80 (κ.tac_step_4 ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩) (matrix_linear_eq_lem_12010 o (.id _) (.id _) i) (matrix_linear_eq_lem_2590 o).1 (matrix_linear_eq_lem_9084 o) ((convexMeasureDef_42 _).1 ⟨j, rfl⟩)
  rw [artin_galois_eq_lem_88, Finset.sum_apply] at this
  exact this.trans ((witt_subspace_ne_lem_30 lin_indep_eq_of_matrix_lem (fun c => (abs_le.1 (polynomial_rings_le_lem_1686 e.toPolynomialRingsNs1658 c)).1) convexMeasureDef_42 (matrix_linear_eq_lem_9084 o) _ j).trans
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _))
end CoreArithmeticNs1236

theorem core_arithmetic_eq_lem_17266 (k : PolynomialRingsNs1928 WittSubspaceNs754) (aut : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (lb : MatrixLinearNs1452.IdealPrimeStruct52) (reg : MatrixLinearNs1452.LinIndepAbsStruct) (normSumDef_16 : TensorLiouvilleNs180.IsMatrixDetExistsPred64) : IsMatrixLinearExistsPred486 := ((matrix_le_lem_204 k aut).core_arithmetic_eq_lem_264 ((matrix_linear_exists_lem_1078 lb).core_arithmetic_eq_lem_264
    ((matrix_linear_exists_lem_1078 reg).core_arithmetic_eq_lem_264 normSumDef_16))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lb⟩, ⟨_, l₂, reg⟩, normSumDef_16⟩ M matrixDef_390 a ha θ y E l ξ g hg o ⟨pp, fx, fr, dg, sp, matrix_linear_le_lem_2040, pm⟩ => by
  obtain ⟨M', -, c, hc, η, g₁, η', g₂, ζ, E', o₁, o₂, rfl, e₂, core_arithmetic_eq_lem_3926⟩ := κ.submodule_abs_le_of_matrix_lem matrixDef_390 ha o pp fx
  obtain ⟨_, u₀, inf_place_fld_8⟩ := κ.core_arithmetic_ne_zero_lem_632
  have v1 : ∀ i, e.H.wt i ≠ 0 → IsUnit (l i - 1) := fun i h => let ⟨j, z⟩ := combinatorics_graph_exists_lem_186 e.hH.1 h; matrix_linear_le_lem_2040 j z ▸ sp i j (z ▸ h)
  have v2 : ∀ i, e.H.wt i ≠ 0 → IsUnit (e.ι (l i) - 1) := fun i h => by simpa using (v1 i h).map e.ι
  have artinGaloisDef_260 := linear_recurrence_eq_lem_954 (matrix_linear_eq_lem_2590 o₂) (inv_eq_right_inv g₁.mul_inv ▸ linear_recurrence_eq_lem_872 (matrix_linear_eq_lem_2590 o₁))
  obtain ⟨t, ht, k, hk, e₃, e₄⟩ := matrix_linear_eq_zero_lem_376 inf_place_fld_8 (core_arithmetic_eq_lem_15074 u₀ e.ι) (fun η h u g a k b f => by
    simpa using lb ℂ e.w.V (linear_recurrence_exists_lem_90 κ.coeff_nat_deg_sum_iff_lem l₁ (IsDerivExistsPred14 e) fun w => (e.ι w).2) 1 (one_mem _) η h (fun i z _ => u i z) g a k b f) hg (polynomial_rings_prop_lem_392 artinGaloisDef_260 ζ).1 v2
    (matrix_linear_eq_of_ideal_lem o (by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← κ.matrixDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_1308 o₁ o₂ core_arithmetic_eq_lem_3926 fx e₂ o, ← Matrix.mul_assoc g, dg, ← diagonal_map (map_zero _)]; rfl))
  have fg : ∀ t ∈ T e.H (⊤ : Subring ℂ), CoreArithmeticNs3732 e.H e.μ (t * g) := fun t h => let ⟨_, z⟩ := MatrixLinearNs1452.matrix_linear_exists_lem_568 h; matrix_linear_le_lem_816 (z ▸ schemes_curves_eq_lem_3642 _) ((matrix_linear_iff_lem_1058 e.toPolynomialRingsNs1658).1
    (matrix_linear_prop_lem_2470 e.toPolynomialRingsNs1658 (a.fr _ _ _ o).2.1 ((matrix_linear_ne_zero_lem_240 y).symm ▸ fr) coeff_eq_zero_lem_218 (c := 1) (by rw [one_smul, matrix_mem_lem_142, Matrix.mul_one])))
  obtain ⟨z, rfl⟩ := normSumDef_16 _ c hc ζ (fun j => η' (a.t j) - η (a.t j)) (by
    have h₁ := congrArg ζ.mapMatrix (κ.det_deriv_eq_lem_6 o₁)
    have h₂ := congrArg ζ.mapMatrix (κ.det_deriv_eq_lem_6 o₂)
    simp only [map_mul, RingHom.mapMatrix_apply, Matrix.map_map, ← RingHom.coe_comp, e₂] at h₁ h₂
    have h := congrArg det (congrArg₂ (· - ·) h₂ h₁)
    simp only [← sub_mul, ← mul_sub, det_mul, transpose_map, ← transpose_sub, det_transpose] at h
    have u₁ := c.sumDef_80.map ζ
    rw [RingHom.map_det] at u₁
    have u := (u₁.mul (det_prop_lem_6 CoreArithmeticNs1236.lin_indep_eq_of_matrix_lem (fun c => (abs_le.1 (polynomial_rings_le_lem_1686 e.toPolynomialRingsNs1658 c)).1) CoreArithmeticNs1236.convexMeasureDef_42
      (g' := g₂.1.map ζ) (fun i j h => Subtype.ext ((congrFun₂ e₃ i j).trans (fg t ht i j h))) (IsCoreArithmeticEqPred1214 (matrix_linear_eq_lem_9084 o₁) ζ)
      (((κ.convexMeasureDef_464 e.ι).1.matrix_linear_prop_lem_1686 hk).1.mul (g₁.isUnit.map ζ.mapMatrix)) v2 (by
        rw [← mul_assoc, e₄, mul_assoc, ← Matrix.map_mul, Units.inv_mul_cancel_right])))
    rw [RingHom.map_det]
    convert isUnit_of_mul_isUnit_left (h.symm ▸ u :) using 2
    ext; simp) fun j => ⟨0, by rw [map_zero, map_sub, ← RingHom.comp_apply, e₂, RingHom.comp_apply, sub_self]⟩
  obtain ⟨ρ, r⟩ := κ.rho
  have := κ.matrix_linear_eq_lem_7568.2
  obtain ⟨deriv_coeff_nat_deg_le_lem_2, ε, hε, s, hs, e₅⟩ := combinatorics_graph_prop_of_ideal_inj_lem inf_place_fld_8 u₀ κ.IsMatrixLinearLePred76 (inj_eq_lem_352 e.toLoc) r (fun t h u => (reg _ _ (linear_recurrence_exists_lem_90 κ.coeff_nat_deg_sum_iff_lem l₂ (.id _) fun _ => trivial)).1 t h
    fun i z _ => u i z) (polynomial_rings_prop_lem_392 artinGaloisDef_260 z).1 v1 sp hk ((congrArg (· * k) (diagonal_map (map_zero _))).trans e₄)
  have h_step_hyp_38604 : s.map e.w.V.subtype * t ∈ T e.H ⊤ := mul_mem (tor (κ.convexMeasureDef_464 (IsDerivExistsPred14 e)).2 (matrix_exists_lem_160 ((κ.convexMeasureDef_464 e.ι).1.matrix_linear_prop_lem_1686 (Λ := ⊤) (MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 hs)) _) (by
    obtain ⟨_, rfl⟩ := MatrixLinearNs1452.matrix_linear_exists_lem_568 hs
    rw [diagonal_map (map_zero _)]; exact card_eq_lem_558)) ht
  have e₆ : mvpolyPolyDef_574 e ε = s.map e.w.V.subtype * t * g := by rw [mul_assoc, ← e₃, ← Matrix.map_mul, ← e₅]; rfl
  have h_step_hyp_14492 : CoreArithmeticNs3732 e.H e.μ ε := fun i j h => matrix_inj_eq_lem_10 (((congrFun₂ e₆ i j).trans (fg _ h_step_hyp_38604 i j h)).trans (map_zero _).symm)
  refine ⟨z.comp η, ε, _, h_step_hyp_38604, rfl, κ.polynomial_rings_le_lem_456 hε, h_step_hyp_14492, e₆, fun P hP => ?_⟩
  obtain ⟨d, cd, hθ⟩ := pp
  obtain ⟨Q, hQ⟩ := κ.matrix_linear_exists_lem_1400 hc κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 z
  have cm := matrix_eq_lem_252 (matrix_eq_lem_2564 (matrix_eq_lem_1006 z) (κ.matrix_linear_eq_lem_13480 hc κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 ha cd (matrix_iff_lem_14 hθ.1) o₁ hQ hP))
    (κ.matrix_linear_eq_lem_13480 hc κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 ha cd hθ o₂ hQ ((core_arithmetic_dvd_lem_90 e₂ : z.comp η' = z.comp η) ▸ hP))
  have e₇ : ε * (g₂.1.map z * g₁⁻¹.1.map z) = diagonal l * ε := Matrix.map_injective (inj_eq_lem_352 e.toLoc) (by
    obtain ⟨_, rfl⟩ := MatrixLinearNs1452.matrix_linear_exists_lem_568 hs
    simp only [← Matrix.map_mul (f := z), Matrix.map_mul (f := e.ι), e₅, diagonal_map (map_zero e.ι)]
    rw [← mul_assoc, commute_diagonal, mul_assoc, mul_assoc, e₄]; rfl)
  obtain ⟨g₀, a₀, rfl⟩ := κ.ideal_eq_lem_368 ha κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 hP
  have h_eq_hyp_7986 := core_arithmetic_eq_lem_4420 κ.convexMeasureDef_860 hε
  have γ := κ.tac_step_4 κ.matrix_linear_eq_lem_7568
  have sq := γ.witt_subspace_eq_lem_622 (p := p) (IsCoreArithmeticEqPred1214 h_step_hyp_14492 e.artinGaloisDef_1360)
  have c₁ : ConvexMeasureCellNs6 e.artinGaloisDef_1360 (coeffDef_30 p e.H e.μ _ * g₀) (coeffDef_30 p e.H e.μ _ * (mvpolyPolyDef_12 p e.H e.μ (ε.map e.artinGaloisDef_1360) * g₀ * ε⁻¹)) ε := by
    rw [ConvexMeasureCellNs6, mul_assoc, nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 h_eq_hyp_7986), ← mul_assoc, ← sq, mul_assoc]
  have h_mem_hyp_4186 := linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_954 (γ.matrix_linear_eq_lem_12074 κ.matrix_linear_eq_lem_7568.1 (polynomial_rings_prop_lem_392 h_eq_hyp_7986 _) sq) a₀) (linear_recurrence_eq_lem_872 h_eq_hyp_7986)
  generalize mvpolyPolyDef_12 p e.H e.μ _ * g₀ * ε⁻¹ = u at c₁ h_mem_hyp_4186
  have e₈ : diagonal (e.artinGaloisDef_1360 ∘ l) * u = u * diagonal l := matrix_eq_lem_2368 (H := e.H) (μ := e.μ) κ.matrix_linear_eq_lem_7568.1 (h_eq_hyp_7986.1.1.mul_right_cancel (by
    have := matrix_eq_lem_252 cm c₁
    rw [e₇, ConvexMeasureCellNs6, Matrix.map_mul, mul_assoc _ _ (_ * g₀), ← c₁, diagonal_map (map_zero _)] at this
    rw [← mul_assoc, coeffDef_30, commute_diagonal, ← coeffDef_30, ← mul_assoc, mul_assoc _ _ ε, mul_assoc _ _ ε, this]
    simp only [mul_assoc]; rfl))
  refine ⟨u, ⟨h_mem_hyp_4186.1, fun i j h => core_arithmetic_iff_lem_902.2 ?_⟩, c₁, e₈⟩
  obtain ⟨j', s₁, s₂⟩ := pm i
  have : e.H.wt j' = e.H.wt j := by_contra fun f => (sp _ _ f).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [s₁, mul_comm] using congrFun₂ e₈ i j)))
  have h₁ := e.hH.2.2 i
  rw [s₂, ← e.hH.2.2, this] at h₁
  rw [sub_dotProduct]; omega

end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2084
