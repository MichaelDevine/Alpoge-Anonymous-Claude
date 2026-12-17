import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe8
import Proofs.Derivation.DerivationMvpolyPolyEq23
noncomputable section
namespace aux_sym_5167.aux_sym_7037
open MvPolynomial AuxNs6291 AuxNs2059

theorem aux_sym_10010 : auxDef_11641 := by
  intro hC h_step_28935 hP K _ _ _ u v D hu aux_sym_6589
  refine ⟨⟨fun ⟨P, h1, h2⟩ y hy => eq_zero_of_complex_aeval_lem hC P h1 h2 D y hy,
    fun H => complex_exists_of_aeval_lem hC h_step_28935 hP u v D hu aux_sym_6589 H⟩, ?_⟩
  intro Φ ψ hx
  have h_step_32482 : Φ.D u = 1 := hx ▸ Φ.hD
  have fwd : ∀ y, aeval ![u, v] (aux_sym_5331 D y) = 0 →
      aeval ![u, v] (aux_sym_5331 D fun m => if m.1 < D then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
        aeval ![u, v] (aux_sym_5331 D fun m => if m.2 < D then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * Φ.D v = 0 := by
    intro y hy
    have := aux_decl_49 Φ.D ![u, v] (aux_sym_5331 D y)
    rw [hy, map_zero] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h_step_32482, mul_one] at this
    rw [mvpoly_lt_of_complex_lem, mvpoly_lt_of_complex_lem_4]
    exact this.symm
  constructor
  · rintro rfl; exact fwd
  · intro H
    have hu' : ∀ c : ℂ, u ≠ algebraMap ℂ K c := fun c h => by
      rw [h, Derivation.map_algebraMap] at h_step_32482; exact zero_ne_one h_step_32482
    obtain ⟨G, hG, aux_sym_5181, aux_sym_1538, aux_sym_6653⟩ := mvpoly_complex_iff_of_alg_hom_lem hC h_step_28935 hP u v (Or.inl hu')
    let aux_sym_3129 := fun m : ℕ × ℕ => G.coeff (Finsupp.equivFunOnFinite.symm ![m.1, m.2])
    have he : aux_sym_5331 D aux_sym_3129 = G := hP.aux_sym_1139 G D (fun j => by
      fin_cases j
      · exact aux_sym_6653.trans aux_sym_6589.le
      · exact aux_sym_1538.trans hu.le)
    have h0 : aeval ![u, v] (aux_sym_5331 D aux_sym_3129) = 0 := by rw [he]; exact (aux_sym_5181 G).2 dvd_rfl
    have h1 := H aux_sym_3129 h0
    have h2 := fwd aux_sym_3129 h0
    rw [mvpoly_lt_of_complex_lem_4, he] at h1 h2
    have aux_sym_8036 := mvpoly_aeval_ne_zero_of_complex_lem u v (of_alg_hom_lem_166 hu') hG aux_sym_5181
    apply mul_left_cancel₀ aux_sym_8036
    linear_combination h1 - h2

end aux_sym_5167.aux_sym_7037
