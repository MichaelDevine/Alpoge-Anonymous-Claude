module
public import Proofs.Measure.MeasurableMeasureIntegrableNe2
public import Proofs.Measure.MeasureIntegrableIntegralEq45
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Ideal.IdealRingHom2
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasureIntegrableIntegralEq64
public import Proofs.Measure.MeasureIntegrableIntegralLe73
public import Proofs.Measure.MeasurableMeasureIntegrable89

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem sum_le_lem_59 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) {y : M.F} {n : ℕ} (hy : AuxNs2652 y n) (V : Finset (OnePoint (aux_sym_7243 P)))
    (hV : OnePoint.infty ∉ V) (q : ℕ) {p : aux_sym_7243 P × aux_sym_7243 P} (hp : p ≠ 0) :
    𝔟.matrixDef_241 (aux_sym_439 OnePoint.infty) y n - 𝔟.aux_sym_92 + ∑ x ∈ V, Z.aux_sym_61 𝔟 x q ≤
      aux_sym_6129 (aux_sym_6440.aux_sym_294 ((Z.auxDef_10034 𝔟).aux_sym_347 p)) (Z.auxDef_6224 y) := by
  obtain ⟨hfd, -, -, -⟩ := Z.aux_le_lem_5633 h
  set g : Matrix (Fin 2) (Fin 2) O := !![0, 1; -1, 0] with h_step_45057
  have hg : g.det = 1 := by simp [h_step_45057, Matrix.det_fin_two]
  have hgx : g.map ι = aux_sym_439 OnePoint.infty := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h_step_45057, aux_sym_439]
  have aux_sym_3576 : toF g = aux_sym_439 (OnePoint.infty : OnePoint 𝔽) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h_step_45057, aux_sym_439, toF]
  set q' := max q (2 * n) with hq'
  have hG := Z.le_of_matrix_det_lem_36 h hg hgx hy (q := q') (le_max_right _ _)
  rw [aux_sym_3576] at hG
  classical
  have hB := Z.aux_sym_3816 h (insert OnePoint.infty V) q'
  rw [Finset.sum_insert hV] at hB
  have hO : ∑ x ∈ V, Z.aux_sym_61 𝔟 x q ≤ ∑ x ∈ V, Z.aux_sym_61 𝔟 x q' :=
    Finset.sum_le_sum fun x _ => Z.aux_mono_lem_2 h x (le_max_left _ _)
  have h_step_22608 : (aux_sym_439 (OnePoint.infty : OnePoint (aux_sym_7243 P))).det ≠ 0 := by
    rw [det_eq_lem_43]; exact one_ne_zero
  let D : AuxStruct29 R 1 :=
    { g := fun _ => aux_sym_439 OnePoint.infty
      det := fun _ => h_step_22608
      aux_sym_6434 := fun v w hvw => absurd (Subsingleton.elim v w) hvw
      z := fun _ => Z.auxDef_6224 y
      R := fun _ => n
      int := fun _ => Z.aux_lem_19919 hy }
  have hD := D.aux_le_lem_6499 hfd hp
  rw [aux_eq_lem_13103 D p hp] at hD
  have aux_sym_8921 : D.sumDef_209 (Z.auxDef_10034 𝔟) =
      (Z.auxDef_10034 𝔟).matrixDef_241 (aux_sym_439 OnePoint.infty) (Z.auxDef_6224 y) n - (Z.auxDef_10034 𝔟).aux_sym_92 := by
    simp [AuxStruct29.sumDef_209, D]
  rw [aux_sym_8921] at hD
  linarith

theorem sum_le_of_finset_lem_60 (c : AuxStruct209 M) {y : M.F} {n : ℕ} (hy : AuxNs2652 y n) (V : Finset (OnePoint (aux_sym_7243 P)))
    (hV : OnePoint.infty ∉ V) (q : ℕ) {p : aux_sym_7243 P × aux_sym_7243 P} (hp : p ≠ 0) :
    c.matrixDef_241 (aux_sym_439 OnePoint.infty) y n - c.aux_sym_92 + ∑ x ∈ V, Z.aux_sym_83 c x q ≤ aux_sym_6129 (Z.auxDef_6224 y) (Z.aux_sym_6016 c p) := by
  have hg : (aux_sym_439 (OnePoint.infty : OnePoint 𝔽)).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).matrixDef_241 (aux_sym_439 OnePoint.infty) y n - if a < 0 then y.aux_sym_181 else 0 :=
    AuxNs784.integrable_lem_91 c (fun 𝔟 => 𝔟.matrixDef_241 (aux_sym_439 OnePoint.infty) y n)
      (by rw [AuxNs784.eq_of_matrix_det_lem_94 hg hy, AuxNs6445.aux_eq_zero_lem_1174])
      (by rw [AuxNs784.eq_of_matrix_det_lem_94 hg hy, aux_sym_6440.aux_eq_lem_4633])
  have hD : MeasureTheory.Integrable fun a => (c.step a).aux_sym_92 := AuxNs6356.integrable_lem_10 c
  have hO : ∀ x ∈ V, MeasureTheory.Integrable fun a => Z.aux_sym_61 (c.step a) x q :=
    fun x _ => Z.measure_integrable_lem_4 c x q
  obtain ⟨hG, hip⟩ := AuxNs784.integral_lem_11 (Z.aux_sym_6016 c p) (Z.auxDef_6224 y)
  have hm : (Z.auxDef_6224 y).aux_sym_181 = y.aux_sym_181 := (Z.aux_eq_lem_3563 y).1
  have aux_sym_5024 : ∀ a, (Z.aux_sym_6016 c p).step a = (Z.auxDef_10034 (c.step a)).aux_sym_347 p := fun a => by
    simp only [aux_sym_6016, AuxStruct209.aux_sym_347, AuxNs639.aux_sym_1662, auxDef_5548]
  have aux_sym_2202 : ∀ a, ((c.step a).matrixDef_241 (aux_sym_439 OnePoint.infty) y n - if a < 0 then y.aux_sym_181 else 0) -
      (c.step a).aux_sym_92 + ∑ x ∈ V, Z.aux_sym_61 (c.step a) x q ≤
      aux_sym_6129 (aux_sym_6440.aux_sym_294 ((Z.aux_sym_6016 c p).step a)) (Z.auxDef_6224 y) - if a < 0 then (Z.auxDef_6224 y).aux_sym_181 else 0 := by
    intro a
    have h := Z.sum_le_lem_59 (c.deg a) hy V hV q hp
    rw [aux_sym_5024 a, hm]
    split_ifs <;> linarith
  have hsum : ∫ a, ∑ x ∈ V, Z.aux_sym_61 (c.step a) x q = ∑ x ∈ V, Z.aux_sym_83 c x q :=
    MeasureTheory.integral_finsetSum _ hO
  rw [aux_sym_876]
  calc c.matrixDef_241 (aux_sym_439 OnePoint.infty) y n - c.aux_sym_92 + ∑ x ∈ V, Z.aux_sym_83 c x q
      = ∫ a, (((c.step a).matrixDef_241 (aux_sym_439 OnePoint.infty) y n - if a < 0 then y.aux_sym_181 else 0) -
          (c.step a).aux_sym_92 + ∑ x ∈ V, Z.aux_sym_61 (c.step a) x q) := by
        have e1 := MeasureTheory.integral_add (hF.sub hD) (MeasureTheory.integrable_finsetSum V hO)
        have e2 := MeasureTheory.integral_sub hF hD
        simp only [Pi.sub_apply] at e1
        have aux_sym_7858 : c.matrixDef_241 (aux_sym_439 OnePoint.infty) y n =
            ∫ a, ((c.step a).matrixDef_241 (aux_sym_439 OnePoint.infty) y n - if a < 0 then y.aux_sym_181 else 0) := rfl
        have aux_sym_755 : c.aux_sym_92 = ∫ a, (c.step a).aux_sym_92 := rfl
        rw [e1, e2, hsum, aux_sym_7858, aux_sym_755]
    _ ≤ ∫ a, (aux_sym_6129 (aux_sym_6440.aux_sym_294 ((Z.aux_sym_6016 c p).step a)) (Z.auxDef_6224 y) - if a < 0 then (Z.auxDef_6224 y).aux_sym_181 else 0) :=
        MeasureTheory.integral_mono ((hF.sub hD).add (MeasureTheory.integrable_finsetSum V hO)) hG aux_sym_2202
    _ = aux_sym_6129 (Z.aux_sym_6016 c p) (Z.auxDef_6224 y) := hip.symm

end aux_sym_5890

end aux_sym_9833.Field
