import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsEventually
import Proofs.MatrixLinear.CoreArithmeticNs2522ContMatrixExists
import Proofs.SchemesCurves.CoreArithmeticNs2522AbelianHeightsEq
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart14
import Proofs.PolynomialRings.CoreArithmeticNs2522Symm
import Proofs.PolynomialRings.CoreArithmeticNs2522SumEq276

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix SchemesCurvesGaloisNs4

theorem ArtinGaloisNs2698.ArtinGaloisNs138.schemes_curves_prop_lem_950 {K : AlgClosureLoc10} {g k m : ℕ} {c : ArtinGaloisNs2698 g k m} {A B : SchemesCurvesNs602 K}
    (h : c.ArtinGaloisNs138 A) (h' : c.ArtinGaloisNs138 B) : Isomorphic A B :=
  have ⟨a, a₀, ha⟩ := h
  have ⟨b, b₀, hb⟩ := h'
  schemes_curves_prop_lem_506 a b (fun y => (ha y).trans (hb y).symm) a₀ b₀

theorem core_arithmetic_eq_lem_6802 : IsPolynomialRingsEqPred1208 := by
  rintro K _ n n' g k m m' q d ζ c c' A B v v' coreArithmeticDef_826 h_step_hyp_47612 a b ⟨S, link⟩
  obtain ⟨e, -, -, he, -⟩ := coreArithmeticDef_826.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.combinatorics_graph_eq_lem_1180 coreArithmeticDef_826 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.combinatorics_graph_eq_lem_1180 h_step_hyp_47612 he
  obtain ⟨U, u, u'⟩ := (link.polynomial_rings_eq_lem_3546 v coreArithmeticDef_826.dvd t t').polynomial_rings_prop_lem_1754 (by
    convert link.symm.polynomial_rings_eq_lem_3546 v' coreArithmeticDef_826.dvd t' t using 1
    ext ⟨P, Q⟩
    exact ⟨fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩, fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩⟩)
  exact ((b₀.schemes_curves_prop_lem_350 (s.schemes_curves_prop_lem_950 s' u u')).schemes_curves_prop_lem_350 (a.schemes_curves_prop_lem_950 a₀)).schemes_curves_prop_lem_950 b

theorem CoreArithmeticNs1606.core_arithmetic_eq_lem_15152 {β : ℕ → ℕ} {H : ℕ → ℕ → ℕ} (h : CoreArithmeticNs1606 β H) :
    IsDiscrFinrankLePred2 β fun n q => 4 ^ H n (q * q) := by
  intro K _ n r r' g k m m' q R ζ c c' A B deg matrix_linear_eq_lem_10600 hg good v v' coreArithmeticDef_826 h_step_hyp_47612 a b iso
  obtain ⟨e, -, -, he, -⟩ := coreArithmeticDef_826.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.combinatorics_graph_eq_lem_1180 coreArithmeticDef_826 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.combinatorics_graph_eq_lem_1180 h_step_hyp_47612 he
  obtain ⟨χ, hχ⟩ := matrix_linear_eq_lem_14072 K
  obtain ⟨N, hN, map⟩ := s.1
  obtain ⟨N', hN', map'⟩ := s'.1
  obtain ⟨T, E, form, hE⟩ := F.matrix_linear_exists_of_matrix_det_lem_14 Y.cover hN map
  obtain ⟨T', E', sum_eq_lem_1672, h_exp_le_hyp_114⟩ := F'.matrix_linear_exists_of_matrix_det_lem_14 Y'.cover hN' map'
  obtain ⟨_, ⟨x, rfl⟩, linear, conjugate, small, artin_galois_le_of_matrix_prime_lem⟩ := h n (q * q) K A₀ e g F (deg.trans (min_le_left _ _)) hg
    ⟨deg.trans (min_le_right _ _), matrix_linear_eq_lem_10600⟩ (fun w D lt => (a₀.schemes_curves_prop_lem_950 a).matrix_linear_eq_lem_12950 (good.2 w D lt)) B₀ F' χ E E' hχ hE h_exp_le_hyp_114
    (s.matrix_linear_prop_lem_928 map form hχ) (s'.matrix_linear_prop_lem_928 map' sum_eq_lem_1672 hχ)
    (((b.schemes_curves_prop_lem_350 iso).schemes_curves_prop_lem_350 (a₀.schemes_curves_prop_lem_950 a)).schemes_curves_prop_lem_950 b₀)
  have mul (S : Type) [CommRing S] (y z : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) :
      (y * z).map ((↑) : ℤ → S) = y.map (↑) * z.map (↑) := Matrix.map_mul (f := Int.castRingHom S)
  have one (S : Type) [CommRing S] (y : (Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ)ˣ) :
      y.1.map ((↑) : ℤ → S) * y⁻¹.1.map (↑) = 1 := by
    rw [← mul, Units.mul_inv, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have swap {S : Type} [CommRing S] {y z : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) S} (p : x.1.map (↑) * y = z * x.1.map (↑)) :
      x⁻¹.1.map (↑) * z = y * x⁻¹.1.map (↑) := by
    rw [← Matrix.mul_one (_ * z), ← one S x, ← Matrix.mul_assoc, Matrix.mul_assoc _ z, ← p, ← Matrix.mul_assoc,
      show _ * x.1.map _ = 1 from one S x⁻¹, Matrix.one_mul]
  let U := T.symm ≪≫ₗ toLin'OfInv (one ℝ x⁻¹) (one ℝ x) ≪≫ₗ T'
  have hU (y) : U.toLinearMap (T y) = T' (x.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T' (x.1.map (↑) *ᵥ z)) (T.symm_apply_apply y)
  have hU' (y) : U.symm.toLinearMap (T' y) = T (x⁻¹.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T (x⁻¹.1.map (↑) *ᵥ z)) (T'.symm_apply_apply y)
  have u := s.schemes_curves_prop_of_det_lem s' hN hN' map map' form sum_eq_lem_1672 linear conjugate hU
  have u' := s'.schemes_curves_prop_of_det_lem s hN' hN map' map sum_eq_lem_1672 form (swap linear) (fun γ => (swap (conjugate γ).symm).symm) hU'
  refine ArtinGaloisNs2698.polynomial_rings_prop_lem_212 v v' (((dvd_mul_right q q).mul_right _).trans coreArithmeticDef_826.dvd) t t' u u'
    (u.schemes_curves_exists_of_det_lem hN map form sum_eq_lem_1672 hE h_exp_le_hyp_114.alternating hU small)
    (u'.schemes_curves_exists_of_det_lem hN' map' sum_eq_lem_1672 form h_exp_le_hyp_114 hE.alternating hU' ?_)
  convert artin_galois_le_of_matrix_prime_lem.conjTranspose_mul_mul_same (x⁻¹.1.map (↑)) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← transpose_mul, ← swap linear, transpose_mul,
    ← transpose_map, Matrix.mul_assoc F'.complexᵀ, Matrix.mul_assoc F'.complexᵀ, ← mul, ← mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
    Matrix.mul_assoc _ x.1, Units.mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]

end CoreArithmeticNs2522
