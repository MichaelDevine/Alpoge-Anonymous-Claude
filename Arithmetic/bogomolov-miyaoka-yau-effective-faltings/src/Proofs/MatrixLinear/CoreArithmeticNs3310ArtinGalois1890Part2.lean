module

public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open AbcStatement MvPolynomial Module

namespace MatrixLinearNs1126

variable {K : Type} [Field K] [CharZero K]

theorem artin_galois_prop_lem_1890 {ι : Type} {g : ℕ} {y : ι → K} (hy : AlgebraicIndependent ℚ y) {a : K}
    (ha : AlgOfSize g y a) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, h_ne_zero_hyp_280, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have mvpoly_poly_coeff_eq_lem_106 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact h_ne_zero_hyp_280 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using mvpoly_poly_coeff_eq_lem_106))

theorem artin_galois_prop_lem_30 {g : ℕ} (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (hP : IsWittSubspaceLePred70 g P T) :
    IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := hP
  refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set L := IntermediateField.adjoin ℚ (Set.range (P.x ∘ T))
  set E := IntermediateField.adjoin L (Set.range P.x)
  have hE : Algebra.IsAlgebraic L E := by
    refine (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic L P.K).2 ?_
    rintro _ ⟨b, rfl⟩
    exact IntermediateField.isAlgebraic_adjoin_iff.2 (artin_galois_prop_lem_1890 hind (halg b))
  have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤ E.restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin L _)
  refine ⟨fun z => ?_⟩
  have hz : z ∈ E := (IntermediateField.mem_restrictScalars ℚ).1 (hle (P.adjoin_x ▸ IntermediateField.mem_top))
  exact (hE.isAlgebraic ⟨z, hz⟩).algHom E.val

theorem sum_mem_lem_590 {n : ℕ} (c : Fin n → K) (D : Fin n → Derivation ℚ K K) (z : K) :
    (∑ l, c l • D l) z = ∑ l, c l * D l z := by
  simp

theorem sum_eq_lem_2288 (hD : AbelianHeightsStruct214) (hE : MatrixLinearNs2526.PolynomialRingsStruct226) {n : ℕ} {t : Fin n → K}
    (ht : IsTranscendenceBasis ℚ t) : ∃ b : Basis (Fin n) K (Derivation ℚ K K),
      (∀ i j, b i (t j) = if i = j then 1 else 0) ∧ ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l := by
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 ht
  obtain ⟨D, -, h_step_hyp_24056⟩ := hD K ⊥ n t hbot
  have hsum : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • D l := by
    intro d
    refine (sub_eq_zero.1 (hE K ⊥ K (Fin n) t hbot _ (fun z hz => ?_) fun j => ?_))
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hz
      rw [Derivation.sub_apply, sum_mem_lem_590]
      simp only [Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, sub_zero]
    · simp [h_step_hyp_24056]
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simpa [sum_mem_lem_590, h_step_hyp_24056] using congrArg (fun d : Derivation ℚ K K => d (t i)) hc
  have mvpoly_poly_submodule_exists_lem_6 : ⊤ ≤ Submodule.span K (Set.range D) := fun d _ => by
    rw [hsum d]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  refine ⟨Basis.mk hli mvpoly_poly_submodule_exists_lem_6, fun i j => by rw [Basis.mk_apply]; exact h_step_hyp_24056 i j, fun d => ?_⟩
  simp only [Basis.mk_apply]
  exact hsum d

theorem det_ne_zero_of_fin_place_matrix_lem {n : ℕ} {t : Fin n → K} (deriv_sum_eq_of_coeff_lem b : Basis (Fin n) K (Derivation ℚ K K))
    (hbt : ∀ i j, b i (t j) = if i = j then 1 else 0) : (Matrix.of fun l j => deriv_sum_eq_of_coeff_lem j (t l)).det ≠ 0 := by
  intro h0
  have hmul : (Matrix.of fun l j => deriv_sum_eq_of_coeff_lem.repr (b l) j) * Matrix.transpose (Matrix.of fun l j => deriv_sum_eq_of_coeff_lem j (t l)) = 1 := by
    ext l i
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    rw [← hbt l i, ← sum_mem_lem_590, deriv_sum_eq_of_coeff_lem.sum_repr]
  have := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

theorem matrix_det_eq_of_sum_lem_16 {n : ℕ} {t : Fin n → K} (deriv_sum_eq_of_coeff_lem b : Basis (Fin n) K (Derivation ℚ K K))
    (hb : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l) (u : Fin n → K) :
    (Matrix.of fun i j => deriv_sum_eq_of_coeff_lem j (u i) / u i).det =
      (Matrix.of fun i j => b j (u i) / u i).det * (Matrix.of fun l j => deriv_sum_eq_of_coeff_lem j (t l)).det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [DFunLike.congr_fun (hb (deriv_sum_eq_of_coeff_lem j)) (u i), sum_mem_lem_590, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

end MatrixLinearNs1126

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
