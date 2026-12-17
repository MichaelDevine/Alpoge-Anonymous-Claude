import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.NumberField.NumberFieldPlacePadicLe
import Proofs.NumberField.NumberFieldPlaceFinrankEq8

namespace AuxNs4304.AuxNs98

namespace AuxNs6857

open AuxNs2092.K NumberField Height Module IntermediateField

variable {L : Type} [Field L] [NumberField L]

theorem aux_eq_lem_10644 : ex (1 / 64) ^ 64 = -1 := by
  rw [ex, ← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

theorem aux_lem_5424 : IsIntegral ℚ (ex (1 / 64)) :=
  ⟨Polynomial.X ^ 64 + Polynomial.C 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, map_one, Polynomial.eval₂_one, aux_eq_lem_10644,
      neg_add_cancel]⟩

theorem finrank_le_lem_13 : finrank ℚ ℚ⟮ex (1 / 64)⟯ ≤ 64 := by
  rw [IntermediateField.adjoin.finrank aux_lem_5424]
  have h := minpoly.min ℚ (ex (1 / 64)) (Polynomial.monic_X_pow_add_C (1 : ℚ) (n := 64) (by norm_num))
    (by rw [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, aux_eq_lem_10644, neg_add_cancel])
  rw [Polynomial.degree_X_pow_add_C (by norm_num)] at h
  exact Polynomial.natDegree_le_of_degree_le h

theorem number_field_lem_4 (i : L →+* ℂ) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ)
    (f : L →+* K) (ζ : K), (∀ a, j (f a) = i a) ∧ j ζ = ex (1 / 64) ∧ finrank ℚ K ≤ 64 * finrank ℚ L := by
  let R := i.toRatAlgHom.fieldRange
  have aux_sym_3783 : L ≃ₗ[ℚ] R := (AlgEquiv.ofInjectiveField i.toRatAlgHom).toLinearEquiv
  have := aux_sym_3783.finiteDimensional
  have := IntermediateField.adjoin.finiteDimensional aux_lem_5424
  let E := R ⊔ ℚ⟮ex (1 / 64)⟯
  have aux_sym_9634 : finrank ℚ E ≤ 64 * finrank ℚ L := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    rw [← aux_sym_3783.finrank_eq, mul_comm]
    exact Nat.mul_le_mul_right _ finrank_le_lem_13
  refine ⟨E, inferInstance, .of_module_finite ℚ _, E.val.toRingHom,
    i.codRestrict E fun a => (le_sup_left : R ≤ E) ⟨a, rfl⟩,
    ⟨ex (1 / 64), (le_sup_right : ℚ⟮ex (1 / 64)⟯ ≤ E) (IntermediateField.mem_adjoin_simple_self ℚ _)⟩,
    fun _ => rfl, rfl, aux_sym_9634⟩

theorem eq_of_number_field_alg_hom_lem_4 {K F ι : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Fintype ι]
    (e : K ≃ₐ[ℚ] F) (y : ι → K) : logHeight (fun c => e (y c)) = logHeight y := by
  have k := aux_sym_9224.aux_sym_4554.finrank_of_ring_hom_lem e.toRingEquiv.toRingHom y
  rw [← e.toLinearEquiv.finrank_eq] at k
  have : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  exact (div_left_inj' this).1 k

theorem le_of_number_field_finrank_lem_10 {K ι : Type} [Field K] [NumberField K] [Fintype ι] (f : L →+* K) (y : ι → L)
    (hK : finrank ℚ K ≤ 64 * finrank ℚ L) : logHeight (fun c => f (y c)) ≤ 64 * logHeight y := by
  have k := aux_sym_9224.aux_sym_4554.finrank_of_ring_hom_lem f y
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have d₁ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have h₀ : 0 ≤ logHeight y := Real.log_nonneg (one_le_mulHeight y)
  rw [div_eq_div_iff d₁.ne' d₀.ne'] at k
  have hK' : (finrank ℚ K : ℝ) ≤ 64 * finrank ℚ L := by exact_mod_cast hK
  refine le_of_mul_le_mul_right ?_ d₀
  rw [k]
  have := mul_le_mul_of_nonneg_right hK' h₀
  linarith

end AuxNs6857

open AuxNs6857 Module Height

theorem aux_sym_4854 : AuxNs6857 := by
  intro g Ω L _ _ i y hy
  obtain ⟨K, _, _, j, f, ζ, hf, hζ, hK⟩ := number_field_lem_4 i
  obtain ⟨κ, aux_sym_6518, e⟩ := hy
  let z : AuxNs4635 g 8 K := ⟨Ω.1, j, fun c => f (y c), Ω.2, ⟨ζ, by rw [hζ]; norm_num⟩,
    ⟨κ, aux_sym_6518, by rw [e]; ext c; simp [hf]⟩⟩
  obtain ⟨y', κ', e', hy'⟩ := z.complex_le_lem_6 (by norm_num) dvd_rfl
  let φ : K →ₐ[ℚ] AuxNs4536.aux_sym_335 := IsAlgClosed.lift
  let F : AuxNs4536.aux_decl_563 := φ.fieldRange
  let aux_sym_8653 : K ≃ₐ[ℚ] F := AlgEquiv.ofInjectiveField φ
  have := aux_sym_8653.toLinearEquiv.finiteDimensional
  have : NumberField F := { }
  refine ⟨F, this, j.comp aux_sym_8653.symm.toRingEquiv.toRingHom, fun c => aux_sym_8653 (y' c), κ', ?_, ?_, ?_⟩
  · change AuxNs4304.aux_sym_3115 Ω.1 = _
    rw [e']
    ext c
    simp [z]
  · rw [← aux_sym_8653.toLinearEquiv.finrank_eq]
    omega
  · rw [eq_of_number_field_alg_hom_lem_4]
    refine hy'.trans ((le_of_number_field_finrank_lem_10 f y hK).trans ?_)
    have : 0 ≤ logHeight y := Real.log_nonneg (one_le_mulHeight y)
    linarith

end AuxNs4304.AuxNs98
