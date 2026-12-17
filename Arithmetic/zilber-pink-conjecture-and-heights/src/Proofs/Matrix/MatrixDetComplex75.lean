import Proofs.Scheme.SchemeMvpolyMatrix5
import Proofs.MvPolynomial.MvpolyMatrixDet216

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165.AuxNs3579
open Matrix Complex Set aux_sym_2281.B aux_sym_2281.AuxNs2912 aux_sym_6671.AuxStruct23
open aux_sym_6671.aux_sym_10665 (aux_sym_364)

theorem aux_sym_3798 : auxDef_7821 := fun lv fr ho D => by
  obtain ⟨B, T, d, c, c0, aux_sym_5420, ⟨E, e⟩, h⟩ := fr D
  have aux_sym_3558 : ∀ (F : Matrix (Fin D.n) (Fin (aux_sym_6671.aux_sym_3558 D.L D.y₀)) ℂ) (u : aux_sym_5046 (aux_sym_6671.aux_sym_3558 D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  refine ⟨fun y => aux_sym_304 D B y, fun y u => (h y u).1, fun y F b => ?_, fun Γ le k => ⟨fun f a => ?_, fun f a l ⟨C, hC⟩ => ?_⟩⟩
  · obtain ⟨w, aux_sym_6643, aux_sym_3055, -⟩ := ((h y b.1).2.2.2.2.2 F b).2
    refine ⟨w.det⁻¹, inv_ne_zero aux_sym_6643, fun Γ k f a => (congrArg f aux_sym_3055).trans ?_⟩
    rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero k aux_sym_6643), mul_comm]
    exact a.wt _ _ (h y b.1).1 w aux_sym_6643
  · obtain ⟨C, hC⟩ := a.bdd
    refine ⟨⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((of_complex_lem_518 ξ).mul (aux_sym_2281.AuxNs3645.aux_sym_10665.const _)).aux_decl_151.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩
    · have u' := aux_sym_9938 lv (le v) u
      obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := ((h _ u').2.2.2.2.2 _ (complex_lem_254 (aux_decl_416 lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w aux_sym_6643).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (aux_sym_2416.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f aux_sym_3055.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
  · obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
    have v : ∀ y F, AuxNs564 D.L D.y₀ y F → φ (T F) = f y ∧ d F ≠ 0 := fun y F b =>
      have := (h y b.1).2.2.2.2.2 F b
      ⟨(congrArg φ this.1).trans (p2 y b.1).symm, this.2.elim fun _ w => w.2.2.trans_ne w.1⟩
    refine ⟨fun F => φ (T F) / d F ^ k, ⟨fun F ⟨y, b⟩ => (((p1 _ ⟨y, b.1, ((h y b.1).2.2.2.2.2 F b).1.symm⟩).comp
      ((aux_sym_5420 F).2 (v y F b).2)).div ((aux_sym_5420 F).1.pow k) (pow_ne_zero _ (v y F b).2)).analyticWithinAt, fun y F b u u0 => ?_,
      fun γ t y F b => ?_, C * c ^ k, fun y F b => ?_⟩, fun y u => ?_⟩
    · rw [(v y _ (of_matrix_det_lem_8 b u0)).1, (v y F b).1, aux_sym_3558, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ u0)]
      rfl
    · obtain ⟨w, -, aux_sym_3055, aux_sym_2416⟩ := ((h y b.1).2.2.2.2.2 F b).2
      obtain ⟨a1, a2⟩ := v _ _ (complex_lem_254 (aux_decl_416 lv (le t)) b)
      have a3 : d (aux_sym_7426 ℂ γ * of F :) = D.aux_sym_9256 (aux_sym_364 D γ) y * d F :=
        (congrArg d ((congrArg (aux_sym_7426 ℂ γ * ·) aux_sym_3055).trans (Matrix.mul_assoc _ _ w).symm)).trans
          ((aux_sym_3558 _ w).trans (congrArg₂ (· * ·) ((h y b.1).2.2.2.2.1 _) aux_sym_2416.symm))
      rw [a3] at a2
      rw [a1, a3, (v y F b).1, l γ t y b.1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (left_ne_zero_of_mul a2))]
    · obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := ((h y b.1).2.2.2.2.2 F b).2
      have := norm_pos_iff.2 aux_sym_6643
      have g : ‖((of F)ᴴ * aux_sym_9261 D.L ℂ * of F).det‖ = ‖w.det‖ ^ 2 * (c * aux_sym_10665.aux_decl_156 D y) :=
        (congrArg (fun G : Matrix (Fin D.n) (Fin (aux_sym_6671.aux_sym_3558 D.L D.y₀)) ℂ => ‖(Gᴴ * aux_sym_9261 D.L ℂ * G).det‖) aux_sym_3055).trans
          ((aux_sym_2281.AuxNs2912.aux_decl_156 (aux_sym_304 D B y) w).trans (congrArg (‖w.det‖ ^ 2 * ·) (h y b.1).2.2.2.1))
      have e2 : (‖w.det‖ ^ 2) ^ k = (‖w.det‖ ^ k) ^ 2 := pow_right_comm _ _ _
      show ‖φ (T F) / d F ^ k‖ ^ 2 * ‖((of F)ᴴ * aux_sym_9261 D.L ℂ * of F).det‖ ^ k ≤ _
      rw [(v y F b).1, g, aux_sym_2416, norm_div, norm_pow]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hC y b.1) (by positivity))
      rw [mul_pow, mul_pow, div_pow, e2, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    · obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := ((h y u).2.2.2.2.2 _ (h y u).1).2
      have o := mul_left_cancel₀ (v y _ (h y u).1).2 (((aux_sym_3558 _ w).symm.trans (congrArg d aux_sym_3055.symm)).trans (mul_one _).symm)
      show φ (T (aux_sym_304 D B y)) / d (aux_sym_304 D B y) ^ k = _
      rw [(v y _ (h y u).1).1, aux_sym_2416.trans o, one_pow, div_one]

end aux_sym_6671.AuxNs165.AuxNs3579
