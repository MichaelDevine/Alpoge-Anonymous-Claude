module
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe
public import Proofs.MatrixLinear.MatrixLinearNs2526FieldMatrixLinearIff

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open AbcStatement MvPolynomial Module

private theorem matrix_linear_prop_lem_2014 {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (h : IsWittSubspaceLePred70 g P T) : IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := h
  set s := Set.range (P.x ∘ T)
  have hx : ∀ b, IsAlgebraic (IntermediateField.adjoin ℚ s) (P.x b) := fun b => by
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_contra hb
    obtain ⟨H, hH, -, h_step_hyp_45232⟩ := halg b
    have hi := ((hind.option_iff_transcendental (P.x b)).2 hb).restrictScalars
      (R := ℤ) (algebraMap ℤ ℚ).injective_int
    exact hH (hi.eq_zero_of_aeval_eq_zero H h_step_hyp_45232)
  refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set E := IntermediateField.adjoin ℚ s
  have htop : ∀ a : P.K, a ∈ IntermediateField.adjoin E (Set.range P.x) := by
    intro a
    have h : IntermediateField.adjoin ℚ (Set.range P.x) ≤
        (IntermediateField.adjoin E (Set.range P.x)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨b, rfl⟩
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact IntermediateField.subset_adjoin E _ ⟨b, rfl⟩)
    rw [← IntermediateField.mem_restrictScalars ℚ]
    exact h (by rw [P.adjoin_x]; exact IntermediateField.mem_top)
  have hE : Algebra.IsAlgebraic E (IntermediateField.adjoin E (Set.range P.x)) :=
    (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic E P.K).2 fun _ ⟨b, hb⟩ => hb ▸ hx b
  exact ⟨fun a => IntermediateField.isAlgebraic_iff.1 (hE.isAlgebraic ⟨a, htop a⟩)⟩

private theorem matrix_linear_eq_lem_10608 (h_sum_hyp_218 : AbelianHeightsStruct214) (schemes_curves_eq_lem_3492 : MatrixLinearNs2526.PolynomialRingsStruct226) {K : Type}
    [Field K] [CharZero K] {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) :
    ∃ b : Basis (Fin n) K (Derivation ℚ K K), ∀ i j, b j (t i) = if i = j then 1 else 0 := by
  have ht' := (MatrixLinearNs2526.MatrixLinearFieldNs2.matrix_linear_iff_lem_1084 t).2 ht
  obtain ⟨D, -, hD⟩ := h_sum_hyp_218 K ⊥ n t ht'
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    simpa [MatrixLinearNs2526.MatrixLinearFieldNs2.sum_mem_lem_590, hD] using congrArg (fun d => d (t i)) hw
  refine ⟨Basis.mk hli fun d _ => ?_, fun i j => by simp [hD, eq_comm]⟩
  have hd : d - ∑ l, d (t l) • D l = 0 := by
    refine schemes_curves_eq_lem_3492 K ⊥ K (Fin n) t ht' _ (fun x hx => ?_) fun i => ?_
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ r
    · simp [hD]
  rw [sub_eq_zero.1 hd]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem matrix_linear_eq_lem_3964 (P : Pair) (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K))
    (u : Fin P.n → P.K) :
    P.matrixDetDef_90 u = { P with deriv_sum_eq_of_coeff_lem := b }.matrixDetDef_90 u * (b.toMatrix P.deriv_sum_eq_of_coeff_lem).det := by
  rw [Pair.matrixDetDef_90, Pair.matrixDetDef_90, ← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  conv_lhs => rw [← b.sum_toMatrix_smul_self P.deriv_sum_eq_of_coeff_lem j]
  rw [MatrixLinearNs2526.MatrixLinearFieldNs2.sum_mem_lem_590, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem polynomial_rings_eq_lem_3940 : IsWittSubspaceEqPred1370 := by
  intro h_sum_hyp_218 schemes_curves_eq_lem_3492 G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hb⟩ := matrix_linear_eq_lem_10608 h_sum_hyp_218 schemes_curves_eq_lem_3492 (matrix_linear_prop_lem_2014 hP)
  set c := (b.toMatrix P.deriv_sum_eq_of_coeff_lem).det with hc
  have hc0 : c ≠ 0 := by
    rw [hc, ← b.det_apply]
    exact (b.isUnit_det P.deriv_sum_eq_of_coeff_lem).ne_zero
  have matrix_linear_eq_lem_5150 : ∀ t i, WittSubspaceNs1084.mvpolyPolyDef_1186 P (𝒞.artin_galois_eq_lem_7100 t) (𝒞.s t) * (f i / c ^ m / P.x (𝒞.artin_galois_eq_lem_7100 t) ^ k) =
      ∑ a, WittSubspaceNs1084.mvpolyPolyDef_1186 P (𝒞.artin_galois_eq_lem_7100 t) (𝒞.c t i a) *
        ∏ l, ({ P with deriv_sum_eq_of_coeff_lem := b } : Pair).matrixDetDef_90 (𝒞.u t a l) := by
    intro t i
    have h := 𝒞.expand t i
    simp only [matrix_linear_eq_lem_3964 P b, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← hc, ← mul_assoc] at h
    rw [div_right_comm, ← mul_div_assoc, h, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => mul_div_cancel_right₀ _ (pow_ne_zero m hc0)
  let 𝒞' : WittSubspaceNs1084.CombinatoricsGraphNs30 { P with deriv_sum_eq_of_coeff_lem := b } m k fun i => f i / c ^ m := { 𝒞 with expand := matrix_linear_eq_lem_5150 }
  have hq' : ∀ i, q * c ^ m * (f i / c ^ m) = aeval P.x (p i) := fun i => by
    rw [← hq i]
    field_simp
  exact hV g { P with deriv_sum_eq_of_coeff_lem := b } T m k N _ 𝒞' p (q * c ^ m) hb hP h𝒞 hp hq' F y hy

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
