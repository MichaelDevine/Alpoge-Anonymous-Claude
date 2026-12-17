module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Matrix.MatrixMod23
import all Proofs.Matrix.MatrixDetZmodEq11

@[expose] public section

namespace AuxNs3019.AuxNs273

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : matrixZmodDef_42 p → matrixZmodDef_42 p → ℍ → ℂ} {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p}
  {m : matrixZmodDef_42 p → Fin r → Fin r → aux_sym_540 p} {R : matrixZmodDef_42 p → ℍ → ℍ → ℂ}

theorem aux_eq_lem_1872 (H : AuxNs5506 t N₀ m₀ c F) (ht : t ≠ 0) {ψ ψ' : matrixZmodDef_42 p} (hψ : ψ.det = t)
    (hψ' : ψ'.det = t) (k : ℤ) : c ψ' k 0 = c ψ k 0 := by
  have hu : IsUnit ψ.det := (hψ ▸ ht).isUnit
  have hg : (ψ' * ψ⁻¹).det = 1 := by
    rw [det_mul, hψ', ← hψ, mul_comm, det_nonsing_inv_mul_det _ hu]
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1 ⟨ψ' * ψ⁻¹, hg⟩ 1 k 0
  simpa [Matrix.mul_assoc, nonsing_inv_mul _ hu] using h

theorem aux_lem_9723 (hF : matrixZmodPrimeDef_12) (aux_sym_5952 : complexDef_569) (hO : complexDef_539) (hS : cardDef_88)
    (H : AuxNs5506 t N₀ m₀ c F) (ht : t ≠ 0) (h : AuxNs4997 c m₀ N₀ t A r b β n m R) :
    matrixDetZmodDef_6 t R := by
  intro ψ ψ' τ₁ τ₂ hψ hψ' hX
  obtain ⟨s, hs, hsum⟩ := matrix_complex_eq_lem_32 aux_sym_5952 hS H τ₁ τ₂
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have aux_sym_8200 := sum_prod_eq_of_complex_lem_2 (Finset.univ.filter fun ψ : matrixZmodDef_42 p => ψ.det = t)
    (fun ψ (z : ℂ) => R ψ τ₁ (ofComplex z)) τ₂
    fun ψ hψ => h.complex_analytic_of_det_lem_2 (Finset.mem_filter.mp hψ).2 τ₁ τ₂
  simp only [h.prod_eq aux_sym_5952 H ht τ₁] at aux_sym_8200
  rw [complex_finset_eq_lem_6 hO τ₁ τ₂ (pow_ne_zero _ hp0), hsum] at aux_sym_8200
  have hle := fun (φ : matrixZmodDef_42 p) (hφ : φ.det = t) =>
    le_of_finset_sum_lem_6 _ _ (fun ψ => (24 * ∑ X ∈ s, auxDef_5051 c ψ X).toNat)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, hφ⟩)
      (fun ψ' hψ' => h.complex_sum_le_of_matrix_lem_7 hF H (Finset.mem_filter.mp hψ').2 τ₁ τ₂ s hs) aux_sym_8200.ge
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hle ψ' hψ'), (hle ψ hψ).trans
    (le_trans ?_ (h.complex_sum_le_of_matrix_lem_7 hF H hψ' τ₁ τ₂ s hs))⟩
  refine Nat.cast_le.2 (Int.toNat_le_toNat (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun X hXs => ?_) (by norm_num)))
  by_cases hM : AuxNs3584 ψ X
  · unfold auxDef_5051
    rw [hX X (hs X hXs).1 hM, aux_eq_lem_1872 H ht hψ hψ']
  · rw [(eq_zero_of_matrix_det_lem_6 H hψ (hs X hXs).1.1).2 hM]
    exact (eq_zero_of_matrix_det_lem_6 H hψ' (hs X hXs).1.1).1

theorem aux_lem_4188 (hE : AuxNs6365) (hF : matrixZmodPrimeDef_12) (aux_sym_5952 : complexDef_569) (hO : complexDef_539)
    (hSt : cardDef_88) (hI : complexDistExpDef) (hL : matrixZmodPrimeDef_15) (hH : complexLogSumDef_2)
    (hD : expLogFinsetDef_3) (hS : normLogDef_3) : zmodPrimeDef_16 := by
  intro p _ t hp ht
  obtain ⟨N₀, m₀, c, F, H⟩ := hE p t hp ht
  obtain ⟨A, r, b, β, n, m, R, h⟩ := H.aux_exists_lem_550 hF hp ht
  exact ⟨N₀ / 50, A, r, b, β, n, m, R,
    { pos := h.pos
      pole := h.pole
      expansion := h.expansion
      fld_647 := h.fld_647
      level := h.level
      tensor := h.tensor
      twist := h.twist
      aux_sym_7223 := h.aux_sym_7223
      aux_sym_554 := h.aux_sym_554
      order := fun ψ τ₁ τ₂ s hψ hs => h.order ψ τ₁ τ₂ s hψ hs
      ne_zero := fun ψ τ₁ τ₂ hψ hX => h.aux_sym_356 hF aux_sym_5952 hO hSt H ht ψ τ₁ τ₂ hψ hX
      size := fun ψ τ₁ τ₂ hψ => h.size aux_sym_5952 hI hL hH hD hS H hp ht ψ τ₁ τ₂ hψ },
    aux_lem_9723 hF aux_sym_5952 hO hSt H ht h⟩

end AuxNs3019.AuxNs273
