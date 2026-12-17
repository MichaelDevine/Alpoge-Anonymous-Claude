module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly124

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543.AuxNs6012
open MvPolynomial aux_sym_5167.V.aux_sym_956

theorem of_ring_hom_lem_205 {L K : Type} [Field L] {_ : Algebra ℚ L} [Field K] [CharZero K] (P : AuxNs1909 K)
    (e : L ≃+* K) (t : Fin 2 → L) (het : ∀ l, e (t l) = ![P.x, P.y] l) (m : ℕ) (φ : Fin 3 → K)
    (hind : AlgebraicIndependent ℚ ![φ 1 / φ 0, φ 2 / φ 0])
    (hreg : ∀ i (O : ValuationSubring K), aux_sym_6159 O → P.AuxNs2595 O m (φ i)) :
    BigDivisorialInternal ℚ m t fun i => e.symm (φ i) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have ht : t = ![t 0, t 1] := funext fun l => by fin_cases l <;> rfl
  have h_step_3370 : IsTranscendenceBasis ℚ t := by
    have := of_ring_hom_lem_4 e.symm (aux_lem_27005 P)
    convert this using 1
    funext l
    simp [← het l]
  have h_step_51089 : ∀ z : L, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range ![t 0, t 1])) z := fun z => by
    rw [← ht]
    exact h_step_3370.isAlgebraic_field.isAlgebraic z
  let D₁ := derivationRingHomDef_7 e P.D₁
  let D₂ := derivationRingHomDef_7 e P.D₂
  have hd : D₁ (t 0) = 1 ∧ D₁ (t 1) = 0 ∧ D₂ (t 0) = 0 ∧ D₂ (t 1) = 1 := by
    simp only [D₁, D₂, eq_of_derivation_lem_531, het, Matrix.cons_val_zero, Matrix.cons_val_one, P.dual.1, P.dual.2.1,
      P.dual.2.2.1, P.dual.2.2.2, map_one, map_zero, and_self]
  set f : Fin 3 → L := fun i => e.symm (φ i) with hf
  have h_step_1004 : φ 0 ≠ 0 := fun h => by
    have := hind.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    simp [h] at this
  have aux_sym_706 : f 0 ≠ 0 := by simpa [f] using h_step_1004
  have hW : wedgeD_2 ℚ 2 t = wedgeD_2 ℚ 2 ![t 0, t 1] := congrArg _ ht
  refine ⟨⟨?_, fun i => f i.succ / f 0, ?_, fun i => ?_⟩, fun i O hO => ?_⟩
  · beta_reduce
    rw [hW]
    exact aux_ne_zero_lem_177 (t 0) (t 1) D₁ D₂ hd m (f 0) aux_sym_706
  · refine of_ring_hom_lem_34 e ?_
    convert hind using 1
    funext i
    fin_cases i <;> simp [f, map_div₀]
  · beta_reduce
    rw [smul_smul, div_mul_cancel₀ _ aux_sym_706]
  · obtain ⟨-, aux_sym_8036, z, -, hz⟩ := hO
    have aux_sym_2075 : aux_sym_6159 (O.comap (e.symm : K →+* L)) := by
      refine ⟨fun h_step_32622 => aux_sym_8036 (ValuationSubring.ext O ⊤ fun l => ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩),
        e (z 0), fun p hp => ?_⟩
      · have : e l ∈ O.comap (e.symm : K →+* L) := h_step_32622 ▸ ValuationSubring.mem_top _
        simpa using ValuationSubring.mem_comap.1 this
      · rw [comap_iff_of_ring_hom_lem_6]
        have hP : p.toMvPolynomial (0 : Fin (2 - 1)) ≠ 0 := fun h =>
          hp (Polynomial.toMvPolynomial_injective _ (h.trans (map_zero _).symm))
        convert hz _ hP using 2
        rw [poly_aeval_eq_of_ring_hom_lem_3, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, Polynomial.toMvPolynomial,
          ← Polynomial.aeval_algHom_apply, aeval_X]
    obtain ⟨u, hu, v, aux_sym_6589, c, hc, hφc⟩ := hreg i _ aux_sym_2075
    rw [ValuationSubring.mem_comap] at hu aux_sym_6589 hc
    refine ⟨1, fun _ => e.symm c, fun _ _ => ![e.symm u, e.symm v], fun _ => hc, fun _ _ j => ?_, ?_⟩
    · fin_cases j
      exacts [hu, aux_sym_6589]
    · rw [Fin.sum_univ_one]
      beta_reduce
      rw [eq_of_intermediate_field_derivation_lem_10 (t 0) (t 1) D₁ D₂ hd h_step_51089 (e.symm u) (e.symm v), aux_eq_lem_2146, hW, smul_smul]
      congr 1
      simp only [f, hφc, map_mul, map_pow, AuxNs1909.aux_sym_211, map_sub, D₁, D₂, eq_of_derivation_lem_531, RingEquiv.apply_symm_apply]

end aux_sym_5167.AuxNs288.AuxNs2543.AuxNs6012
