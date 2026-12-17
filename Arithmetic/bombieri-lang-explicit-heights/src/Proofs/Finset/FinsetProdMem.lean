import Proofs.MvPolynomial.MvpolyISupProd

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

namespace AuxNs3999

open Classical in
theorem aux_lem_30938 {F τ : Type} [Field F] (Λ : Set τ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F) (b : τ)
    (I : Fin (q + 1) → τ) :
    matrixDef_211 Λ z (Fin.cons z y) I (fun _ => b) =
      AuxNs3151.matrixDetDef_6 z y I * ∏ t, if I t ∈ Λ then z b / z (I t) else 1 := rfl

open Classical in
theorem prod_mem_lem_7 {F τ : Type} [Field F] (v : AbsoluteValue F ℝ) (Λ : Set τ) (z : τ → F) {q : ℕ}
    (y : Fin q → τ → F) (b : τ) (hb : z b ≠ 0) (I : Fin (q + 1) → τ) :
    v (AuxNs3151.matrixDetDef_6 z y I) / (∏ t, v (if I t ∈ Λ then z (I t) else z b)) * v (z b) ^ (q + 1) =
      v (matrixDef_211 Λ z (Fin.cons z y) I fun _ => b) := by
  have hvb : v (z b) ≠ 0 := (v.pos hb).ne'
  rw [aux_lem_30938, map_mul, map_prod, div_mul_eq_mul_div, mul_div_assoc]
  congr 1
  rw [show v (z b) ^ (q + 1) = ∏ _t : Fin (q + 1), v (z b) by simp, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs
  · rw [map_div₀]
  · rw [map_one, div_self hvb]

end AuxNs3999

open Classical in
theorem aux_decl_894 : AuxNs3999 := by
  intro F _ v τ _ Λ z q y b _ _ I
  have hle : v (AuxNs3151.matrixDetDef_6 z y I) / (∏ t, v (if I t ∈ Λ then z (I t) else z b)) * v (z b) ^ (q + 1) ≤
      v (matrixDef_211 Λ z (Fin.cons z y) I fun _ => b) := by
    by_cases hb : z b = 0
    · rw [hb, map_zero, zero_pow (Nat.succ_ne_zero q), mul_zero]
      exact v.nonneg _
    · exact (AuxNs3999.prod_mem_lem_7 v Λ z y b hb I).le
  exact hle.trans (le_ciSup (f := fun p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ) =>
    v (matrixDef_211 Λ z (Fin.cons z y) p.1 p.2)) (Set.finite_range _).bddAbove (I, fun _ => b))

end aux_sym_5167.AuxNs409.AuxNs952
