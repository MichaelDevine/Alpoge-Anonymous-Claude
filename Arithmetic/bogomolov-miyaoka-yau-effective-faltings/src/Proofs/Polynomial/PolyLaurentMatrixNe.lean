import Proofs.Polynomial.PolyLaurentMatrixEq3

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : AuxNs1909 k d}

theorem AuxNs146.det_complex_ne_of_poly_lem_2 (hb : AuxNs146 φ b) {h : Fin k → A} (hh : AuxNs146 φ h) {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') : ∃ c ≠ (0 : ℂ), M.det = C c := by
  obtain ⟨M', hM'⟩ := hh.matrix_lem_41 b
  have h1 : M' * M = 1 := by
    ext1 a a'
    refine congrFun (hb.aux_eq_lem_1891 (q := (M' * M) a) (q' := (1 : Matrix (Fin k) (Fin k) ℂ[X]) a) ?_) a'
    have h2 : ∑ l, aeval φ ((1 : Matrix (Fin k) (Fin k) ℂ[X]) a l) * b l = b a := by
      simp [Matrix.one_apply, apply_ite (aeval φ)]
    rw [h2, hM' a]
    simp only [hM, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  obtain ⟨c, hc, e⟩ := Polynomial.isUnit_iff.1 (Matrix.isUnit_det_of_left_inverse h1)
  exact ⟨c, hc.ne_zero, e.symm⟩

theorem AuxNs1743.aux_lem_5700 (hF : polyLaurentSubalgebraDef_2) (hA : AuxNs923 A γ) (hk : 0 < k) (hφ : AuxNs2916 k φ.1)
    (hf : AuxNs2916 (k + 1) f.1) {D : ℂ[X]} (hD : AuxNs1743 k φ D) (hb : AuxNs146 φ b) :
    ∃ c ≠ (0 : ℂ), ∀ T, (aux_sym_8060 φ T).ncard = k → aux_decl_156 φ b T = c * D.eval T := by
  obtain ⟨b₀, c, hb₀, hc, aux_sym_398⟩ := hD
  obtain ⟨M, hM⟩ := hb₀.matrix_lem_41 b
  obtain ⟨c', hc', aux_sym_6395⟩ := hb₀.det_complex_ne_of_poly_lem_2 hb hM
  obtain ⟨G, hG⟩ := hb₀.poly_complex_eq_lem_21 hk
  obtain rfl : G = C c * D := eq_of_poly_complex_lem_13 <| by
    filter_upwards [aux_sym_398, eventually_eq_lem_7 hF hA hk hφ hf] with T h₁ h₂
    rw [← hG T h₂, h₁, eval_C_mul]
  refine ⟨c' ^ 2 * c, mul_ne_zero (pow_ne_zero _ hc') hc, fun T hT => ?_⟩
  rw [det_eval_eq_of_poly_lem (finite_of_ncard_ne_zero (by omega)) hM, hG T hT, aux_sym_6395, eval_C, eval_C_mul, mul_assoc]

theorem poly_complex_exists_lem_2 (hF : polyLaurentSubalgebraDef_2) (hA : AuxNs923 A γ) (hk : 0 < k) (hφ : AuxNs2916 k φ.1)
    (hf : AuxNs2916 (k + 1) f.1) : ∃! D : ℂ[X], D.Monic ∧ AuxNs1743 k φ D := by
  obtain ⟨b, hb⟩ := (hF A γ k φ f hA hk hφ hf).1
  have aux_sym_398 := eventually_eq_lem_7 hF hA hk hφ hf
  refine existsUnique_of_exists_of_unique ?_ fun D D' ⟨hm, hD⟩ ⟨hm', hD'⟩ => ?_
  · obtain ⟨G, hG⟩ := hb.poly_complex_eq_lem_21 hk
    obtain ⟨T, hT⟩ := aux_sym_398.exists
    have h_step_41509 : G ≠ 0 := fun e => hb.ne_zero_of_complex_lem_9 hk hT (by rw [hG T hT, e, eval_zero])
    have hc := leadingCoeff_ne_zero.2 h_step_41509
    refine ⟨_, monic_mul_leadingCoeff_inv h_step_41509, b, G.leadingCoeff, hb, hc, aux_sym_398.mono fun T hT => ?_⟩
    rw [hG T hT, eval_mul, eval_C, mul_left_comm, mul_inv_cancel₀ hc, mul_one]
  · obtain ⟨c, hc, h⟩ := hD.aux_lem_5700 hF hA hk hφ hf hb
    obtain ⟨c', -, h'⟩ := hD'.aux_lem_5700 hF hA hk hφ hf hb
    have e : C c * D = C c' * D' := eq_of_poly_complex_lem_13 <| aux_sym_398.mono fun T hT => by
      rw [eval_C_mul, eval_C_mul, ← h T hT, h' T hT]
    obtain rfl : c = c' := by simpa [hm.leadingCoeff, hm'.leadingCoeff] using congrArg leadingCoeff e
    exact mul_left_cancel₀ (C_ne_zero.2 hc) e

end aux_sym_5167.aux_sym_7962.AuxNs5282
