import Proofs.MvPolynomial.MvpolyMatrixLinearMapNeZero
import Proofs.NumberField.NumberFieldMatrixSubmoduleEqZero2
import Proofs.Scheme.SchemeNumberFieldMatrixEq4
import Proofs.NumberField.NumberFieldMatrixSubmoduleEq5
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq16
import Proofs.MvPolynomial.MvpolyMatrixLinearMapNeZero2

namespace AuxNs4304

open AuxNs2092.K Matrix SchemeGaloisNs

theorem AuxNs5881.AuxNs566.aux_lem_19266 {K : AuxStruct297} {g k m : ℕ} {c : AuxNs5881 g k m} {A B : AuxNs4256 K}
    (h : c.AuxNs566 A) (h' : c.AuxNs566 B) : AuxNs6453 A B :=
  have ⟨a, a₀, ha⟩ := h
  have ⟨b, b₀, hb⟩ := h'
  aux_lem_10412 a b (fun y => (ha y).trans (hb y).symm) a₀ b₀

theorem aux_lem_8728 : numberFieldDef_168 := by
  rintro K _ n n' g k m m' q d ζ c c' A B v v' aux_sym_3124 h_step_42098 a b ⟨S, link⟩
  obtain ⟨e, -, -, he, -⟩ := aux_sym_3124.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.aux_lem_6967 aux_sym_3124 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.aux_lem_6967 h_step_42098 he
  obtain ⟨U, u, u'⟩ := (link.aux_lem_15993 v aux_sym_3124.dvd t t').aux_lem_29120 (by
    convert link.symm.aux_lem_15993 v' aux_sym_3124.dvd t' t using 1
    ext ⟨P, Q⟩
    exact ⟨fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩, fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩⟩)
  exact ((b₀.aux_lem_7345 (s.aux_lem_19266 s' u u')).aux_lem_7345 (a.aux_lem_19266 a₀)).aux_lem_19266 b

theorem AuxNs2785.aux_lem_19559 {β : ℕ → ℕ} {H : ℕ → ℕ → ℕ} (h : AuxNs2785 β H) :
    numberFieldFinrankDef_7 β fun n q => 4 ^ H n (q * q) := by
  intro K _ n r r' g k m m' q R ζ c c' A B deg aux_sym_8326 hg good v v' aux_sym_3124 h_step_42098 a b iso
  obtain ⟨e, -, -, he, -⟩ := aux_sym_3124.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.aux_lem_6967 aux_sym_3124 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.aux_lem_6967 h_step_42098 he
  obtain ⟨χ, hχ⟩ := aux_exists_lem_585 K
  obtain ⟨N, hN, map⟩ := s.1
  obtain ⟨N', hN', map'⟩ := s'.1
  obtain ⟨T, E, form, hE⟩ := F.aux_lem_26653 Y.cover hN map
  obtain ⟨T', E', aux_sym_7140, h_step_42058⟩ := F'.aux_lem_26653 Y'.cover hN' map'
  obtain ⟨_, ⟨x, rfl⟩, linear, conjugate, small, aux_sym_6681⟩ := h n (q * q) K A₀ e g F (deg.trans (min_le_left _ _)) hg
    ⟨deg.trans (min_le_right _ _), aux_sym_8326⟩ (fun w D lt => (a₀.aux_lem_19266 a).aux_lem_30702 (good.2 w D lt)) B₀ F' χ E E' hχ hE h_step_42058
    (s.of_exp_lem_10 map form hχ) (s'.of_exp_lem_10 map' aux_sym_7140 hχ)
    (((b.aux_lem_7345 iso).aux_lem_7345 (a₀.aux_lem_19266 a)).aux_lem_19266 b₀)
  have mul (S : Type) [CommRing S] (y z : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) :
      (y * z).map ((↑) : ℤ → S) = y.map (↑) * z.map (↑) := Matrix.map_mul (f := Int.castRingHom S)
  have one (S : Type) [CommRing S] (y : (Matrix (AuxNs257 g) (AuxNs257 g) ℤ)ˣ) :
      y.1.map ((↑) : ℤ → S) * y⁻¹.1.map (↑) = 1 := by
    rw [← mul, Units.mul_inv, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have swap {S : Type} [CommRing S] {y z : Matrix (AuxNs257 g) (AuxNs257 g) S} (p : x.1.map (↑) * y = z * x.1.map (↑)) :
      x⁻¹.1.map (↑) * z = y * x⁻¹.1.map (↑) := by
    rw [← Matrix.mul_one (_ * z), ← one S x, ← Matrix.mul_assoc, Matrix.mul_assoc _ z, ← p, ← Matrix.mul_assoc,
      show _ * x.1.map _ = 1 from one S x⁻¹, Matrix.one_mul]
  let U := T.symm ≪≫ₗ toLin'OfInv (one ℝ x⁻¹) (one ℝ x) ≪≫ₗ T'
  have hU (y) : U.toLinearMap (T y) = T' (x.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T' (x.1.map (↑) *ᵥ z)) (T.symm_apply_apply y)
  have hU' (y) : U.symm.toLinearMap (T' y) = T (x⁻¹.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T (x⁻¹.1.map (↑) *ᵥ z)) (T'.symm_apply_apply y)
  have u := s.of_det_exp_lem s' hN hN' map map' form aux_sym_7140 linear conjugate hU
  have u' := s'.of_det_exp_lem s hN' hN map' map aux_sym_7140 form (swap linear) (fun γ => (swap (conjugate γ).symm).symm) hU'
  refine AuxNs5881.of_linear_map_lem_5 v v' (((dvd_mul_right q q).mul_right _).trans aux_sym_3124.dvd) t t' u u'
    (u.exists_of_det_exp_lem hN map form aux_sym_7140 hE h_step_42058.alternating hU small)
    (u'.exists_of_det_exp_lem hN' map' aux_sym_7140 form h_step_42058 hE.alternating hU' ?_)
  convert aux_sym_6681.conjTranspose_mul_mul_same (x⁻¹.1.map (↑)) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← transpose_mul, ← swap linear, transpose_mul,
    ← transpose_map, Matrix.mul_assoc F'.complexᵀ, Matrix.mul_assoc F'.complexᵀ, ← mul, ← mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
    Matrix.mul_assoc _ x.1, Units.mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]

end AuxNs4304
