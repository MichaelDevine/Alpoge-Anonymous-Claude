module
public import Proofs.NumberField.NumberFieldPolyAlgHom
public import Proofs.Polynomial.PolyAlgHomFinsetEq2
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq24
public import Proofs.Derivation.DerivationPolyRingHomEq

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 NumberField Polynomial
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {E : F[X][Y]}
  (hE : AuxNs2547 x y E) (h_step_47734 : (auxDef_6454 F J).aux_sym_3472.size E ≤ G^[i] b)
include hG hE h_step_47734

omit hG hE h_step_47734 in
private theorem of_derivation_lem_102 (d : Derivation F K K) (n : ℕ) :
    AuxNs4991 F J x y n (d x / d x) := by
  by_cases h0 : d x = 0
  · rw [h0, div_zero]
    exact AuxNs4991.aux_sym_256
  · rw [div_self h0]
    exact AuxNs4991.aux_sym_62

omit hG hE h_step_47734 [NumberField F] in
private theorem of_derivation_poly_lem (d : Derivation F K K) (R : F[X][Y]) :
    d (aevalAeval x y R) / d x =
      aevalAeval x y (aux_decl_624 R) * (d x / d x) + aevalAeval x y (derivative R) * (d y / d x) := by
  rw [eq_of_derivation_poly_lem_4, add_div, mul_div_assoc, mul_div_assoc]

omit hE h_step_47734 in
private theorem of_derivation_poly_lem_2 (d : Derivation F K K) {j : ℕ} {R : F[X][Y]}
    (hR : (auxDef_6454 F J).aux_sym_3472.size R ≤ G^[j] b) (hy : AuxNs4991 F J x y (G^[j + 18] b) (d y / d x)) :
    AuxNs4991 F J x y (G^[j + 20] b) (d (aevalAeval x y R) / d x) := by
  rw [of_derivation_poly_lem]
  have h_step_20630 : AuxNs4991 F J x y (G^[j + 18] b) (aevalAeval x y (aux_decl_624 R)) :=
    AuxNs4991.eval (hG.up ((auxDef_6454 F J).aux_le_lem_1209 hG hR) (by omega))
  have h_step_3819 : AuxNs4991 F J x y (G^[j + 18] b) (aevalAeval x y (derivative R)) :=
    AuxNs4991.eval (hG.up ((auxDef_6454 F J).aux_decl_80.aux_sym_3250 hG hR) (by omega))
  exact AuxNs4991.add hG (AuxNs4991.mul hG h_step_20630 (of_derivation_lem_102 d _))
    (AuxNs4991.mul hG h_step_3819 hy)

theorem AuxNs2547.of_derivation_lem_121 (d : Derivation F K K) {w : K}
    (hw : AuxNs4991 F J x y (G^[i] b) w) : AuxNs4991 F J x y (G^[i + 26] b) (d w / d x) := by
  have h_step_38122 : aevalAeval x y (derivative E) ≠ 0 := fun h0 => by
    have hd := hE.eq_zero_of_poly_lem_7 (by
      rw [← degree_eq_natDegree hE.monic.ne_zero]
      exact degree_derivative_lt hE.monic.ne_zero) h0
    exact hE.poly_lt_lem.ne' (derivative_eq_zero.1 hd)
  have hdy : d y / d x = -(aevalAeval x y (aux_decl_624 E) / aevalAeval x y (derivative E)) * (d x / d x) := by
    have hc := eq_of_derivation_poly_lem_4 d x y E
    rw [hE.aeval_eq_zero, map_zero] at hc
    have h2 : aevalAeval x y (derivative E) * (aevalAeval x y (aux_decl_624 E) / aevalAeval x y (derivative E)) =
        aevalAeval x y (aux_decl_624 E) := mul_div_cancel₀ _ h_step_38122
    have h3 : d y = -(aevalAeval x y (aux_decl_624 E) / aevalAeval x y (derivative E)) * d x := by
      apply mul_left_cancel₀ h_step_38122
      linear_combination (-1 : K) * hc + d x * h2
    rw [h3, mul_div_assoc]
  have h_step_37732 : AuxNs4991 F J x y (G^[i + 16] b) (aevalAeval x y (aux_decl_624 E)) :=
    AuxNs4991.eval ((auxDef_6454 F J).aux_le_lem_1209 hG h_step_47734)
  have h_step_24433 : AuxNs4991 F J x y (G^[i + 16] b) (aevalAeval x y (derivative E)) :=
    AuxNs4991.eval (hG.up ((auxDef_6454 F J).aux_decl_80.aux_sym_3250 hG h_step_47734) (by omega))
  have hy : AuxNs4991 F J x y (G^[i + 18] b) (d y / d x) := by
    rw [hdy]
    exact AuxNs4991.mul hG (AuxNs4991.aux_sym_191 (AuxNs4991.aux_decl_448 hG h_step_37732 h_step_24433))
      (of_derivation_lem_102 d _)
  obtain ⟨P, Q, hP, hQ, h_step_17208, h_step_26364⟩ := hw
  have hw' : AuxNs4991 F J x y (G^[i] b) w := ⟨P, Q, hP, hQ, h_step_17208, h_step_26364⟩
  have hdP := of_derivation_poly_lem_2 hG d hP hy
  have h_step_2756 := of_derivation_poly_lem_2 hG d hQ hy
  have h_step_2030 : d w / d x = (d (aevalAeval x y P) / d x - w * (d (aevalAeval x y Q) / d x)) / aevalAeval x y Q := by
    rw [eq_div_iff h_step_17208, ← h_step_26364, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [h_step_2030]
  have hsub := AuxNs4991.aux_sym_60 hG (hdP.up hG (j := i + 21) (by omega)) (AuxNs4991.mul hG (hw'.up hG (j := i + 20) (by omega)) h_step_2756)
  have hQs : AuxNs4991 F J x y (G^[i] b) (aevalAeval x y Q) := AuxNs4991.eval hQ
  exact (AuxNs4991.aux_decl_448 hG (hsub.up hG (j := i + 22) (by omega)) (hQs.up hG (by omega))).up hG (by omega)

end aux_sym_5167.aux_sym_3096
