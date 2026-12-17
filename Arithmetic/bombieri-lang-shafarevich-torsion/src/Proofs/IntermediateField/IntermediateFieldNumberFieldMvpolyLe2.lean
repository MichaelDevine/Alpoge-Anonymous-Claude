import Proofs.NumberField.NumberFieldMvpolyPolyEq3
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe7
import Proofs.Matrix.MatrixComplexDeriv

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953 NumberField Module MvPolynomial

variable {g M k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem number_field_matrix_le_lem_9 (hL : aux_sym_5756 g ≤ M) (h₄ : 4 ∣ M) (hk : k ≠ 0) : ∃ m : ℕ,
    ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 Ω → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
      (y : aux_sym_10374 g M → L), ringHomComplexDef_4 i (matrixComplexDef_138 M Ω) y →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (z : AuxNs4635 g (M * k) L'),
        z.Ω = Ω ∧ z.i.comp (algebraMap L L') = i ∧ finrank L L' ≤ m := by
  have M₀ : M ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hL).ne'
  have N₀ : M * k ≠ 0 := mul_ne_zero M₀ hk
  have even : Even M := even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)
  choose q monic root using fun r => matrix_complex_lem_6 hL h₄ hk r
  refine ⟨(2 * (M * k) ^ 2) ^ Fintype.card (Option (aux_sym_6119 (Fin g) M)) *
    (Finset.univ.sup fun r => (q r).natDegree) ^ Fintype.card (aux_sym_6119 (Fin g) (M * k)), ?_⟩
  rintro Ω h L _ _ i y ⟨κ, hκ⟩
  have value : ∀ b, complexDef_561 b * aux_sym_1156 M Ω b = κ * i (y b) := fun b =>
    (aux_eq_lem_6215 h.1 b).symm.trans (congrFun hκ b)
  have phase : ∀ b : aux_sym_6119 (Fin g) M, complexDef_561 b ≠ 0 := fun b => exp_ne_zero _
  have aux_sym_6518 : κ ≠ 0 := by
    rintro rfl
    refine aux_sym_4990.aux_ne_zero_lem_1108 (Ω := Ω) h even M₀ 0 (funext fun b => ?_)
    have e : aux_sym_4578 Ω (aux_sym_283 b) = 0 := (mul_eq_zero.1 ((value b).trans (zero_mul _))).resolve_left (phase b)
    rw [AuxNs2092.K.aux_sym_317, aux_sym_79, smul_zero, zero_add, e, mul_zero, Pi.zero_apply]
  let := i.toAlgebra
  let u : Option (aux_sym_6119 (Fin g) M) → ℂ := fun o => o.elim (ex (1 / (M * k : ℕ) ^ 2)) complexDef_561
  have unit : ∀ o, u o ^ (2 * (M * k) ^ 2) = 1 := by
    rintro (_ | b)
    · have : ((M * k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
      change ex _ ^ _ = 1
      rw [ex, ← exp_nat_mul, Nat.cast_mul 2, Nat.cast_pow]
      refine (congrArg exp ?_).trans exp_two_pi_mul_I
      field_simp
      norm_num
    · change complexDef_561 b ^ _ = 1
      rw [mul_pow, ← mul_assoc, pow_mul, aux_eq_lem_14490, one_pow]
  obtain ⟨aux_sym_4056, le₁⟩ := finrank_le_lem_46 (E := L) (D := 2 * (M * k) ^ 2) (x := u) fun o =>
    ⟨Polynomial.X ^ (2 * (M * k) ^ 2) - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by positivity) _,
      Polynomial.natDegree_X_pow_sub_C.le, by simp [unit]⟩
  set E := IntermediateField.adjoin L (Set.range u)
  have mem : ∀ o, u o ∈ E := fun o => IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩
  let s : aux_sym_6119 (Fin g) M → E := fun b => algebraMap L E (y b) / ⟨_, mem (some b)⟩
  have hs : ∀ b, algebraMap E ℂ (s b) = κ⁻¹ * aux_sym_1156 M Ω b := fun b => by
    have := phase b
    rw [map_div₀]
    change i (y b) / complexDef_561 b = _
    field_simp
    linear_combination -value b
  let x : aux_sym_6119 (Fin g) (M * k) → ℂ := fun r => κ⁻¹ * aux_sym_1156 (M * k) Ω r
  obtain ⟨aux_sym_2722, le₂⟩ := finrank_le_lem_46 (E := E) (D := Finset.univ.sup fun r => (q r).natDegree) (x := x)
    fun r => ⟨(q r).map (eval₂Hom (algebraMap ℚ E) s), ((monic r).map _).ne_zero,
      Polynomial.natDegree_map_le.trans (Finset.le_sup (f := fun r => (q r).natDegree) (Finset.mem_univ r)), by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← root r (Ω, (Units.mk0 κ aux_sym_6518)⁻¹) h]
        congr 1
        refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun b => ?_
        simpa using hs b⟩
  set F := IntermediateField.adjoin E (Set.range x)
  have : FiniteDimensional L F := FiniteDimensional.trans L E F
  refine ⟨F, inferInstance, NumberField.of_module_finite L F, inferInstance,
    ⟨Ω, algebraMap F ℂ, fun r => ⟨x r, IntermediateField.subset_adjoin _ _ ⟨r, rfl⟩⟩, h,
      ⟨algebraMap E F ⟨_, mem none⟩, ?_⟩, κ, aux_sym_6518, funext fun r => (mul_inv_cancel_left₀ aux_sym_6518 _).symm⟩, rfl, rfl, ?_⟩
  · rfl
  · have := Module.Free.of_divisionRing E F
    rw [← finrank_mul_finrank L E F]
    exact Nat.mul_le_mul le₁ le₂

end AuxNs4304
