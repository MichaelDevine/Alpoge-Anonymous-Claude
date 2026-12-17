import Proofs.Polynomial.PolyLaurentMatrixLe
import Proofs.Polynomial.PolyLaurentSubalgebraEq3
import Proofs.Polynomial.PolyLaurentMatrixEq3

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

section
variable {R : Type} [CommRing R] {k m e : ℕ} {φ y : R⸨X⸩} {n : Fin k → ℕ} {b : Fin k → R⸨X⸩}
  {N : Matrix (Fin k) (Fin k) R[X]}

theorem AuxNs4188.trace_coeff_eq_zero_of_aeval_lem (hb : AuxNs4188 n b) (hφ : AuxNs2916 k φ) (hy : AuxNs3860 m y)
    (hN : ∀ l, y * b l = ∑ l', aeval φ (N l l') * b l') (he : m < e * k) : N.trace.coeff e = 0 := by
  rw [Matrix.trace, finsetSum_coeff]
  refine Finset.sum_eq_zero fun l _ => hb.aux_eq_zero_lem_20 (q := N l) (m := m + n l) hφ ?_ (by push_cast; omega)
  exact hN l ▸ hy.mul (hb.monic l).aux_lem_18922

theorem AuxNs4188.trace_coeff_eq_of_aeval_lem (hb : AuxNs4188 n b) (hφ : AuxNs2916 k φ) (hy : AuxNs2916 (e * k) y)
    (hN : ∀ l, y * b l = ∑ l', aeval φ (N l l') * b l') : N.trace.coeff e = k := by
  have h : ∀ l, (N l l).coeff e = 1 := fun l => by
    have hm := hy.mul (hb.monic l)
    rw [hN l] at hm
    exact (hb.coeff_sum_lem (q := N l) hφ hm.aux_lem_18922).symm.trans hm.1
  simp [Matrix.trace, h]

end

theorem aux_lem_29039 : auxDef_4923 := by
  intro _ _ k m hk
  obtain ⟨c, hc, aux_sym_6395⟩ := poly_matrix_eq_zero_lem k m hk
  refine ⟨c, hc, fun A γ φ f h hA hφ hf hh => ?_⟩
  obtain ⟨n, b, hn, hb⟩ := aux_exists_lem_175 hA hk hφ hf
  choose N hN using fun a a' => hb.matrix_lem_41 fun l => h a * h a' * b l
  have hN' : ∀ a a' l, ((h a).1 * (h a').1) * (b l).1 = ∑ l', aeval φ.1 (N a a' l l') * (b l').1 := fun a a' l => by
    simpa only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, aeval_eq_lem_38] using congrArg Subtype.val (hN a a' l)
  have hm : ∀ a a' : Fin k, AuxNs2916 (2 * m + a + a') ((h a).1 * (h a').1) := fun a a' => by
    rw [show 2 * m + a + a' = m + a + (m + a') by omega]
    exact (hh a).mul (hh a')
  obtain ⟨D, hD, hd, hG⟩ := aux_sym_6395 (Matrix.of fun a a' => (N a a').trace)
    (fun a a' e he => hn.trace_coeff_eq_zero_of_aeval_lem hφ (hm a a').aux_lem_18922 (hN' a a') he)
    fun a a' e he => hn.trace_coeff_eq_of_aeval_lem hφ (he ▸ hm a a') (hN' a a')
  refine ⟨D, hD, hd, fun T hT => ?_⟩
  rw [← eval_C_mul, ← hG, ← coe_evalRingHom, RingHom.map_det, aux_decl_156]
  congr 1
  ext a a'
  simpa using trace_eval_eq_of_poly_lem hk hT (hb.ne_zero_of_complex_lem_9 hk hT) (hN a a')

end aux_sym_5167.aux_sym_7962.AuxNs5282
