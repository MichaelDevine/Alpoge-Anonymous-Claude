import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly77

set_option autoImplicit false
namespace aux_sym_4729.K.AuxNs4807
open Polynomial Module IntermediateField

theorem aux_lem_11460 {R : ℕ} {a b : ℤ} {q : ℚ} (aux_sym_6736 : 1 ≤ R) (a0 : a ≠ 0) (ha : |a| ≤ R) (hb : |b| ≤ R) (e : a * q = b) : aux_sym_1701 R q := by
  refine ⟨C a * X + C (-b), fun z => a0 ((leadingCoeff_linear a0).symm.trans (leadingCoeff_eq_zero.2 z)), natDegree_linear_le.trans aux_sym_6736,
    fun i => ?_, by simp [e]⟩
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
  split_ifs with h h'
  · omega
  · simpa using ha
  · simpa using hb
  · simp

theorem aux_lem_8175 (R : ℕ) : {z : ℂ | aux_sym_1701 R z}.Finite :=
  (aux_sym_4293 R).elim fun s h => s.finite_toSet.subset fun z m => m.elim fun P k => h.2 P z k.1 k.2.1 k.2.2.1 k.2.2.2

theorem aux_sym_216 (aux_sym_1298 : ringHomComplexNormDef) {R : ℕ} (aux_sym_7269 : 4 ≤ R) (s : Finset ℂ) (hS : ∀ z ∈ s, aux_sym_1701 R z) : AuxNs34 R 5 s.card ∧
    AuxNs34 R 6 (finrank ℚ (adjoin ℚ (s : Set ℂ))) ∧ ∃ (_ : NumberField (adjoin ℚ (s : Set ℂ))) (ζ : adjoin ℚ (s : Set ℂ)) (M : ℕ) (Δ : ℤ),
      AuxNs34 R 143 M ∧ IsIntegral ℤ ζ ∧ ℚ⟮ζ⟯ = ⊤ ∧ (minpoly ℤ ζ).natDegree ≤ finrank ℚ (adjoin ℚ (s : Set ℂ)) ∧
      (∀ j, |(minpoly ℤ ζ).coeff j| ≤ M * M) ∧ Δ ≠ 0 ∧ |Δ| ≤ M ∧ |NumberField.discr (adjoin ℚ (s : Set ℂ))| ≤ M ∧ ∀ z ∈ s, ∃ q : ℚ[X],
        q.degree < finrank ℚ (adjoin ℚ (s : Set ℂ)) ∧ aeval (ζ : ℂ) q = R.factorial * z ∧ ∀ m, ∃ n : ℤ, |n| ≤ M ∧ Δ * q.coeff m = n := by
  obtain ⟨s₀, c₀, h₀⟩ := aux_sym_4293 R
  have sub : s ⊆ s₀ := fun z m => (hS z m).elim fun P k => h₀ P z k.1 k.2.1 k.2.2.1 k.2.2.2
  have aux_sym_7502 : ∀ z ∈ s, IsIntegral ℚ z ∧ (minpoly ℚ z).natDegree ≤ R := fun z m => by
    obtain ⟨P, a, b, -, c⟩ := hS z m
    have a := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 a
    rw [← aeval_map_algebraMap ℚ] at c
    exact ⟨IsAlgebraic.isIntegral ⟨_, a, c⟩, (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ z a c)).trans (natDegree_map_le.trans b)⟩
  have r : AuxNs34 R 0 R := ⟨by omega, le_rfl⟩
  have o : AuxNs34 R 0 1 := r.aux_decl_157 (by omega)
  have n := ((((r.add r).add o).pow (r.add o)).mul r).aux_decl_157 ((Finset.card_le_card sub).trans c₀)
  have d := (r.pow n).aux_decl_157 (aux_sym_332 R s aux_sym_7502)
  have : FiniteDimensional ℚ (adjoin ℚ (s : Set ℂ)) := finiteDimensional_adjoin fun z m => (aux_sym_7502 z m).1
  have : NumberField (adjoin ℚ (s : Set ℂ)) := {}
  have aux_sym_1305 : (R.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  let x : s → adjoin ℚ (s : Set ℂ) := fun z => ⟨z, subset_adjoin _ _ z.2⟩
  let ι := (adjoin ℚ (s : Set ℂ)).val
  obtain ⟨ζ, M, Δ, m, aux_sym_2279, top, m1, aux_sym_1112, aux_sym_1531, D1, D2, co⟩ := aux_sym_4696 (h := R.factorial * (R + 1)) (k := 6)
    (fun j => R.factorial * x (s.equivFin.symm j))
    (fun j => (isIntegral_algHom_iff (ι.restrictScalars ℤ) Subtype.val_injective).1 (aux_sym_1298 R _ (hS _ (s.equivFin.symm j).2)).2.2.2.2.1)
    (fun φ ψ h => adjoin_algHom_ext ℚ fun z k => mul_left_cancel₀ aux_sym_1305 (by
      simpa only [map_mul, map_natCast, Equiv.symm_apply_apply] using h (s.equivFin ⟨z, k⟩)))
    (fun φ j => by
      obtain ⟨P, a, b, c, e⟩ := hS _ (s.equivFin.symm j).2
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul, Nat.cast_succ]
      refine mul_le_mul_of_nonneg_left (aux_sym_1298 R _ ⟨P, a, b, c, (aeval_algHom_apply φ.toIntAlgHom _ P).trans ?_⟩).1 (Nat.cast_nonneg _)
      rw [show aeval (x (s.equivFin.symm j)) P = 0 from Subtype.ext ((aeval_algHom_apply (ι.restrictScalars ℤ) _ P).symm.trans e), map_zero])
    (n.mono (by omega)) ((r.aux_sym_111.mul (r.add o)).mono (by omega)) (d.mono (by omega))
  refine ⟨n, d, this, ζ, M, Δ, m, aux_sym_2279, top, m1, aux_sym_1112, aux_sym_1531, D1, D2, fun z k => (co (s.equivFin ⟨z, k⟩)).imp fun q h => ⟨h.1, ?_, h.2.2⟩⟩
  rw [Equiv.symm_apply_apply] at h
  exact (aeval_algHom_apply ι ζ q).trans (congrArg ι h.2.1)

theorem aux_lem_2981 (aux_sym_1298 : ringHomComplexNormDef) : auxDef_9620 := by
  intro R S aux_sym_7269 hS
  have aux_sym_7269 : 65536 ≤ R := aux_sym_7269
  obtain ⟨s, rfl⟩ := ((aux_lem_8175 R).subset hS).exists_finset_coe
  obtain ⟨n, d, _, ζ, M, Δ, m, aux_sym_2279, top, m1, aux_sym_1112, aux_sym_1531, D1, D2, co⟩ := aux_sym_216 aux_sym_1298 (by omega) s hS
  have r : AuxNs34 R 0 R := ⟨by omega, le_rfl⟩
  have o : AuxNs34 R 0 1 := r.aux_decl_157 (by omega)
  let ι := (adjoin ℚ (s : Set ℂ)).val
  have dA := d.fin (by omega)
  have aux_sym_7235 := Int.ofNat_le.2 (m.fin (by omega))
  refine ⟨s.finite_toSet, (Set.ncard_coe_finset s).trans_le (n.fin (by omega)), ζ, ⟨minpoly ℤ ζ, minpoly.ne_zero aux_sym_2279, m1.trans dA,
    fun j => (aux_sym_1112 j).trans ((Nat.cast_mul M M).ge.trans (Int.ofNat_le.2 ((m.mul m).fin (by omega)))),
    (aeval_algHom_apply (ι.restrictScalars ℤ) ζ _).trans (by rw [minpoly.aeval, map_zero])⟩, aux_sym_2279.map (ι.restrictScalars ℤ),
    (lift_adjoin_simple ℚ _ ζ).symm.trans ((congrArg lift top).trans (lift_top ℚ _)), fun z k => ?_, dA, D2.trans aux_sym_7235⟩
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := co z k
  refine ⟨C (R.factorial : ℚ)⁻¹ * q, (natDegree_C_mul_le _ _).trans ((natDegree_le_iff_degree_le.2 aux_sym_1323.le).trans dA), fun j => ?_, ?_⟩
  · obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_4257 j
    refine aux_lem_11460 (a := Δ * R.factorial) (o.fin (by omega)) (mul_ne_zero aux_sym_1531 (Int.natCast_ne_zero.2 R.factorial_ne_zero)) ?_ (aux_sym_8407.trans aux_sym_7235) ?_
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul_of_nonneg_right D1 (Int.natCast_nonneg _)).trans ((Nat.cast_mul M _).ge.trans (Int.ofNat_le.2 ((m.mul r.aux_sym_111).fin (by omega))))
    · rw [coeff_C_mul, Int.cast_mul, Int.cast_natCast, mul_assoc, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 R.factorial_ne_zero), aux_sym_6691]
  · rw [map_mul, aeval_C, aux_sym_1492, map_inv₀, map_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 R.factorial_ne_zero)]

end aux_sym_4729.K.AuxNs4807
