module
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq3
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq9

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k K : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K] [aux_sym_6047 k K]

omit [IsAlgClosed k] [CharZero k] in
private theorem coeff_sum_eq_lem_13 {n : ℕ} (t : Fin (n + 1) × Fin (n - 1) → k) (a : Fin (n + 1) × Fin (n - 1)) :
    ((∑ b, t b • aux_decl_703 k n b).coeff a.2.val).coeff a.1.val = t a := by
  simp only [finsetSum_coeff, coeff_smul, aux_decl_703, coeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    by_cases h2 : b.2.val = a.2.val
    · have h1 : b.1.val ≠ a.1.val := fun h1 => hb (Prod.ext (Fin.ext h1) (Fin.ext h2))
      simp only [h2, ↓reduceIte, coeff_monomial, h1, mul_zero]
    · simp [h2]
  · simp

omit [IsAlgClosed k] [CharZero k] in
private theorem coeff_sum_eq_zero_lem {n : ℕ} (t : Fin (n + 1) × Fin (n - 1) → k) {m : ℕ}
    (hm : n - 1 ≤ m) : (∑ b, t b • aux_decl_703 k n b).coeff m = 0 := by
  simp only [finsetSum_coeff, coeff_smul, aux_decl_703, coeff_monomial]
  refine Finset.sum_eq_zero fun b _ => ?_
  have : b.2.val ≠ m := by have := b.2.2; omega
  simp [this]

theorem AuxNs2547.eq_zero_of_poly_sum_lem {x y : K} {G : k[X][Y]} {n : ℕ} (h : AuxNs2547 x y G)
    (hn : G.natDegree = n) (t : Fin (n + 1) × Fin (n - 1) → k)
    (ht : G ∣ ∑ a, t a • aux_decl_533 G (derivative G) (aux_decl_703 k n a)) : t = 0 := by
  set u := ∑ a, t a • aux_decl_703 k n a with hu
  have hpos : 0 < n := hn ▸ h.poly_lt_lem
  have hsep : auxDef_12956 k x := of_finrank_lem_13 h.transcendental h.aux_sym_5582
    (by rw [← h.natDegree_eq, hn]; exact Nat.cast_ne_zero.2 hpos.ne')
  have hgy : aevalAeval x y (derivative G) ≠ 0 := h.aux_iff_lem_940.2 hsep
  set d := aux_sym_1376 k x
  have aux_sym_1538 : d x = 1 := aux_eq_lem_14274 hsep
  have aux_sym_6653 : d ≠ 0 := fun e => by simp [e] at aux_sym_1538
  have hD : ∀ v, aevalAeval x y (aux_decl_499 G v) = aevalAeval x y (derivative G) * d (aevalAeval x y v) :=
    fun v => by
      have := eq_of_derivation_poly_lem_8 d h.aeval_eq_zero v
      rwa [aux_sym_1538, mul_one] at this
  rw [← sum_eq_of_poly_finset_lem_15] at ht
  have hw := h.aux_iff_lem_739.2 ht
  simp only [aux_decl_533, map_sub, map_mul, hD] at hw
  set gy := aevalAeval x y (derivative G)
  set e := aevalAeval x y u
  set f := e / gy
  have hef : e = f * gy := (div_mul_cancel₀ e hgy).symm
  have aux_sym_7270 : d f = 0 := by
    have hl : d e = d f * gy + f * d gy := by
      rw [hef, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have h3 : gy ^ 3 * d f = 0 := by
      rw [hl] at hw
      rw [hef] at hw
      linear_combination hw
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hgy)
  obtain ⟨l, hl⟩ : f ∈ Set.range (algebraMap k K) := by
    by_contra hf
    exact aux_ne_zero_lem_975 aux_sym_6653 (alg_hom_iff_lem_7.2 hf) aux_sym_7270
  have hz : u - C (C l) * derivative G = 0 := by
    refine h.eq_zero_of_poly_lem_7 ?_ ?_
    · rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, coeff_C_mul, coeff_derivative, hu, coeff_sum_eq_zero_lem t (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
    · rw [map_sub, map_mul, aevalAeval_C, aeval_C, hl]
      exact sub_eq_zero.2 hef
  have h_step_17229 : l = 0 := by
    have := congrArg (fun p => (p.coeff (n - 1)).coeff 0) hz
    simp only [coeff_sub, coeff_C_mul, coeff_derivative, hu, coeff_sum_eq_zero_lem t le_rfl,
      Nat.sub_add_cancel hpos] at this
    have hc : G.coeff n = 1 := hn ▸ h.monic.coeff_natDegree
    simpa [hc, Nat.cast_pred hpos, hpos.ne'] using this
  have hu0 : u = 0 := by simpa [h_step_17229] using hz
  funext a
  rw [← coeff_sum_eq_lem_13 t a, ← hu, hu0]
  simp

end aux_sym_5167.aux_sym_3096
