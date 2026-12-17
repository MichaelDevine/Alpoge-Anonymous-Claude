module
public import Proofs.Measure.MeasureIntegrableIntegralEq45
public import Proofs.Ideal.IdealRingHom2
public import Proofs.Measure.MeasurePolyMatrixEq18

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem le_of_matrix_det_lem_46 (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (aux_sym_7243 P)} (hgx : g.map ι = aux_sym_439 x) {y : M.F} {n : ℕ} (hy : AuxNs2652 y n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.matrixDef_241 (toF g) y n ≤ aux_sym_6129 (Z.auxDef_6224 y) (Z.aux_sym_6016 c (aux_sym_1536 (aux_sym_439 x))) + Z.aux_sym_83 c x q := by
  have hG := Z.le_of_matrix_det_lem_28 c hg hgx hy hq
  have hd : (aux_sym_439 x).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
  have hyR := Z.aux_lem_19919 hy
  rw [← AuxStruct209.aux_eq_lem_10030 hd (Z.auxDef_5548 c) hyR] at hG
  have hf := AuxStruct209.aux_le_lem_9326 hd (Z.auxDef_5548 c) (Z.auxDef_6224 y)
  have he : Z.aux_sym_6016 c (aux_sym_1536 (aux_sym_439 x)) = (Z.auxDef_5548 c).aux_sym_347 (aux_sym_1536 (aux_sym_439 x)) := rfl
  rw [he]
  linarith

end aux_sym_5890

end aux_sym_9833.Field
