module
public import Proofs.Ideal.IdealRingHomPrime
public import Proofs.Measure.MeasureIntegrableIntegral85
public import Proofs.Ideal.IdealRingHom2
public import Proofs.Measure.MeasureIntegralPolyEq5

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem le_of_matrix_det_lem_48 (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (aux_sym_7243 P)} (hgx : g.map ι = aux_sym_439 x) {y : M.F} {n : ℕ} (hy : AuxNs2652 y n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.matrixDef_241 (toF g) y n ≤ AuxNs4528.aux_sym_281 x (Z.auxDef_6224 y) (Z.auxDef_9229 c) + Z.aux_sym_83 c x q := by
  have hd : (aux_sym_439 x).det ≠ 0 := by cases x <;> simp [aux_sym_439, Matrix.det_fin_two]
  rw [Z.aux_eq_lem_3942, AuxStruct209.aux_eq_lem_10030 hd (Z.auxDef_5548 c) (Z.aux_lem_19919 hy)]
  exact Z.le_of_matrix_det_lem_28 c hg hgx hy hq

theorem le_of_matrix_det_lem_3 (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (aux_sym_7243 P)} (hgx : g.map ι = aux_sym_439 x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * (n + 2) ≤ q) :
    c.aux_sym_281 (toF g) z ≤ AuxNs4528.aux_sym_281 x (Z.auxDef_6224 z) (Z.auxDef_9229 c) + Z.aux_sym_83 c x q := by
  rw [Z.aux_eq_lem_3942]
  exact Z.le_of_matrix_det_lem_13 c hg hgx hlo hhi hq

end aux_sym_5890
end aux_sym_9833.Field
