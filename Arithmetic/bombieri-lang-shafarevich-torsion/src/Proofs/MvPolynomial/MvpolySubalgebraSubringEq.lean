module
public import Proofs.Derivation.DerivationMvpolyPoly27

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs6472

private theorem eq_of_mvpoly_lem_198 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (rename f P) = mvpolyCoeffSumDef_18 P := by
  classical
  unfold mvpolyCoeffSumDef_18
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

private theorem aux_lem_31693 {F₀ F : Type} [Field F₀] [Field F] [Algebra F₀ F] {𝒢 : Germ F₀} {𝒢' : Germ F}
    (ε : 𝒢.AuxNs447 𝒢') {X L : ℕ} {f : 𝒢.K} (h : 𝒢.aux_sym_8954 X L f) : 𝒢'.aux_sym_8954 X L (ε.j f) := by
  obtain ⟨hA, P, hP, hS, hP0⟩ := h
  have hinj : Function.Injective (Option.map ε.e) := Option.map_injective ε.e.injective
  refine ⟨(ε.val f hA).1, rename (Option.map ε.e) P, fun h0 => hP (rename_injective _ hinj ?_), ?_, ?_⟩
  · rw [h0, map_zero]
  · exact ⟨(totalDegree_rename_le _ _).trans hS.1, (eq_of_mvpoly_lem_198 hinj P).le.trans hS.2⟩
  · have hcomp : (fun o : Option (Fin 𝒢'.s) => o.elim (ε.j f) 𝒢'.T) ∘ Option.map ε.e =
        fun o : Option (Fin 𝒢.s) => ε.j.toIntAlgHom (o.elim f 𝒢.T) := by
      funext o
      cases o <;> simp [ε.coord]
    rw [aeval_rename, hcomp, ← comp_aeval_apply, hP0, map_zero]

private def subringDef_14 : aux_sym_5167.V.AuxStruct13 ℚ ℚ := ⟨⊤, (⊤ : Subring ℚ).subtype⟩

private theorem aux_lem_14482 :
    IsTranscendenceBasis ℚ (Fin.elim0 : Fin 0 → ℚ) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨algebraicIndependent_empty_type, ⟨fun y => ?_⟩⟩
  exact isAlgebraic_algebraMap (⟨y, Subalgebra.algebraMap_mem _ y⟩ : Algebra.adjoin ℚ (Set.range Fin.elim0))

private def subringSubfieldDef_2 : Germ ℚ where
  K := ℚ
  s := 0
  T := Fin.elim0
  basis := aux_lem_14482
  D := Fin.elim0
  dual i := Fin.elim0 i
  z := subringDef_14
  isLocal _ _ _ := Subring.mem_top _
  aux_sym_4111 := by simp [subringDef_14, Subfield.closure_univ]
  mem i := Fin.elim0 i

private theorem aeval_ne_zero_of_mvpoly_lem_18 {K : Type} [Field K] [CharZero K] (x : Fin 0 → K)
    {H : MvPolynomial (Fin 0) ℤ} (hH : H ≠ 0) : aeval x H ≠ 0 := by
  have hc : H.coeff 0 ≠ 0 := fun h0 => hH (by rw [eq_C_of_isEmpty H, h0, map_zero])
  rw [eq_C_of_isEmpty H, aeval_C, algebraMap_int_eq, eq_intCast]
  exact Int.cast_ne_zero.mpr hc

theorem aux_sym_985 : auxDef_10347 := by
  refine ⟨fun F₀ F _ _ _ 𝒢 𝒢' ε X L f h => aux_lem_31693 ε h, subringSubfieldDef_2, rfl, fun a L L' J ha hL aux_sym_5952 => ?_⟩
  refine ⟨Nat.zero_le a, ha, hL, le_rfl, 0, ?_, fun H hH _ => aeval_ne_zero_of_mvpoly_lem_18 _ hH⟩
  have aux_sym_5417 : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have hpos : (0 : ℝ) ≤ ((2 ^ size L' : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [zero_add]
  calc ((2 ^ size L' : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤ ((2 ^ size L' : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left aux_sym_5417 hpos
    _ ≤ J := by rw [mul_one]; exact aux_sym_5952

end aux_sym_5167.V.AuxNs1303
