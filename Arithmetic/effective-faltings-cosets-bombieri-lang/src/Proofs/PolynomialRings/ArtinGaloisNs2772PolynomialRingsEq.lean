module
public import Proofs.PolynomialRings.ArtinGaloisNs2772EquivMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues.ArtinGaloisNs2772
open MvPolynomial Arithmetic2.V.SchemeSetting

theorem polynomial_rings_eq_lem_6764 {L K : Type} [Field L] {_ : Algebra ℚ L} [Field K] [CharZero K] (P : Plane K)
    (e : L ≃+* K) (t : Fin 2 → L) (het : ∀ l, e (t l) = ![P.x, P.y] l) (m : ℕ) (φ : Fin 3 → K)
    (hind : AlgebraicIndependent ℚ ![φ 1 / φ 0, φ 2 / φ 0])
    (hreg : ∀ i (O : ValuationSubring K), DivisorialModels O → P.ArtinGaloisRegularNs O m (φ i)) :
    BigDivisorial ℚ m t fun i => e.symm (φ i) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have ht : t = ![t 0, t 1] := funext fun l => by fin_cases l <;> rfl
  have h_eq_hyp_550 : IsTranscendenceBasis ℚ t := by
    have := polynomial_rings_prop_lem_26 e.symm (polynomial_rings_prop_lem_1636 P)
    convert this using 1
    funext l
    simp [← het l]
  have h_step_hyp_57724 : ∀ z : L, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range ![t 0, t 1])) z := fun z => by
    rw [← ht]
    exact h_eq_hyp_550.isAlgebraic_field.isAlgebraic z
  let D₁ := artinGaloisDef_1308 e P.D₁
  let D₂ := artinGaloisDef_1308 e P.D₂
  have hd : D₁ (t 0) = 1 ∧ D₁ (t 1) = 0 ∧ D₂ (t 0) = 0 ∧ D₂ (t 1) = 1 := by
    simp only [D₁, D₂, artin_galois_eq_lem_7388, het, Matrix.cons_val_zero, Matrix.cons_val_one, P.dual.1, P.dual.2.1,
      P.dual.2.2.1, P.dual.2.2.2, map_one, map_zero, and_self]
  set f : Fin 3 → L := fun i => e.symm (φ i) with hf
  have h_ne_zero_hyp_34 : φ 0 ≠ 0 := fun h => by
    have := hind.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    simp [h] at this
  have core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0 := by simpa [f] using h_ne_zero_hyp_34
  have hW : wedgeD ℚ 2 t = wedgeD ℚ 2 ![t 0, t 1] := congrArg _ ht
  refine ⟨⟨?_, fun i => f i.succ / f 0, ?_, fun i => ?_⟩, fun i O hO => ?_⟩
  · beta_reduce
    rw [hW]
    exact schemes_curves_ne_zero_lem_30 (t 0) (t 1) D₁ D₂ hd m (f 0) core_arithmetic_eq_zero_lem_46
  · refine polynomial_rings_prop_lem_256 e ?_
    convert hind using 1
    funext i
    fin_cases i <;> simp [f, map_div₀]
  · beta_reduce
    rw [smul_smul, div_mul_cancel₀ _ core_arithmetic_eq_zero_lem_46]
  · obtain ⟨-, coeff_ne_zero_of_val_lem, z, -, hz⟩ := hO
    have log_height_le_lem_26 : DivisorialModels (O.comap (e.symm : K →+* L)) := by
      refine ⟨fun h_mem_hyp_2526 => coeff_ne_zero_of_val_lem (ValuationSubring.ext O ⊤ fun l => ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩),
        e (z 0), fun p hp => ?_⟩
      · have : e l ∈ O.comap (e.symm : K →+* L) := h_mem_hyp_2526 ▸ ValuationSubring.mem_top _
        simpa using ValuationSubring.mem_comap.1 this
      · rw [val_iff_lem_116]
        have hP : p.toMvPolynomial (0 : Fin (2 - 1)) ≠ 0 := fun h =>
          hp (Polynomial.toMvPolynomial_injective _ (h.trans (map_zero _).symm))
        convert hz _ hP using 2
        rw [poly_eq_lem_208, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, Polynomial.toMvPolynomial,
          ← Polynomial.aeval_algHom_apply, aeval_X]
    obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, c, hc, hφc⟩ := hreg i _ log_height_le_lem_26
    rw [ValuationSubring.mem_comap] at hu core_arithmetic_eq_lem_15176 hc
    refine ⟨1, fun _ => e.symm c, fun _ _ => ![e.symm u, e.symm v], fun _ => hc, fun _ _ j => ?_, ?_⟩
    · fin_cases j
      exacts [hu, core_arithmetic_eq_lem_15176]
    · rw [Fin.sum_univ_one]
      beta_reduce
      rw [artin_galois_eq_lem_8764 (t 0) (t 1) D₁ D₂ hd h_step_hyp_57724 (e.symm u) (e.symm v), artin_galois_eq_lem_1244, hW, smul_smul]
      congr 1
      simp only [f, hφc, map_mul, map_pow, Plane.matrix_linear_eq_lem_128, map_sub, D₁, D₂, artin_galois_eq_lem_7388, RingEquiv.apply_symm_apply]

end Arithmetic2.Deduction.RationalValues.ArtinGaloisNs2772
