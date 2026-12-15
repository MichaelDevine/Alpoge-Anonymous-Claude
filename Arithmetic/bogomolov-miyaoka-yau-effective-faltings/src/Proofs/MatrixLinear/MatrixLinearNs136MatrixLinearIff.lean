import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50
import Proofs.AbelianHeights.CoreArithmeticNs1714LogHeightLe
import Proofs.PolynomialRings.PolynomialRingsNs44WittSubspaceMvpoly

noncomputable section

namespace Arithmetic2.MatrixLinearNs136

open AbcStatement NumberField Height MvPolynomial Module Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664
open Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs Arithmetic2.V.MatrixLinearNs768
open Fintype (card)

namespace MatrixLinearNs2630

open Arithmetic2.Variants.PolynomialRingsNs966.Field.PolynomialRingsNs44.PolynomialRingsNs956 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 polynomial_rings_prop_lem_50)

theorem matrix_linear_iff_lem_1226 {σ σ' F : Type} [CommRing F] {e : ℕ} (t : σ → F) (π : σ' ≃ σ) :
    Exceptional e (t ∘ π) ↔ Exceptional e t := by
  constructor
  · rintro ⟨H, hH, hb, hz⟩
    refine ⟨rename π H, fun h => hH (rename_injective _ π.injective (by rw [h, map_zero])),
      polynomial_rings_prop_of_mvpoly_poly_lem_1020 π.injective hb, ?_⟩
    rw [aeval_rename]
    exact hz
  · rintro ⟨H, hH, hb, hz⟩
    refine ⟨rename π.symm H, fun h => hH (rename_injective _ π.symm.injective (by rw [h, map_zero])),
      polynomial_rings_prop_of_mvpoly_poly_lem_1020 π.symm.injective hb, ?_⟩
    have hc : (t ∘ π) ∘ π.symm = t := by
      funext p
      simp
    rw [aeval_rename, hc]
    exact hz

theorem matrix_linear_iff_lem_602 {σ σ' F : Type} [CommRing F] {e : ℕ} (t : σ → F) (π : σ' ≃ σ) (x : F) :
    AlgOfSize e (t ∘ π) x ↔ AlgOfSize e t x :=
  ⟨polynomial_rings_prop_lem_50 π.symm (fun p => by simp), polynomial_rings_prop_lem_50 π fun _ => rfl⟩

theorem artin_galois_prop_lem_1890 {K τ : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {g : ℕ} {x : K} (h : AlgOfSize g y x) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, hz⟩ := h
  have hn : ¬ AlgebraicIndependent ℚ fun o : Option τ => o.elim x y := by
    intro hi
    apply hH
    have h1 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
      apply algebraicIndependent_iff.1 hi
      rw [MvPolynomial.aeval_map_algebraMap]
      exact hz
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h1.trans (map_zero _).symm)
  rw [AlgebraicIndependent.option_iff] at hn
  by_contra hx
  exact hn ⟨hy, hx⟩

theorem artin_galois_prop_lem_708 {K : Type} [Field K] [CharZero K] {S : Set K} {a : K}
    (ha : a ∈ IntermediateField.adjoin ℚ S) : IsAlgebraic (Algebra.adjoin ℚ S) a := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
  by_cases h0 : s = 0
  · rw [h0, div_zero]
    exact isAlgebraic_zero
  · refine IsAlgebraic.of_mul (y := s) (mem_nonZeroDivisors_of_ne_zero h0)
      (isAlgebraic_algebraMap (⟨s, hs⟩ : Algebra.adjoin ℚ S)) ?_
    rw [show s * (r / s) = r by field_simp]
    exact isAlgebraic_algebraMap (⟨r, hr⟩ : Algebra.adjoin ℚ S)

variable (X : ComplexAnalyticNs64) {g : ℕ}

theorem matrix_linear_mem_lem_476 (hS : X.PolynomialRingsNs10 g) : IsTranscendenceBasis ℚ X.y := by
  refine hS.indep.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => ?_⟩
  have hgen : ∀ x ∈ Set.range (Sum.elim X.c X.w) \ Set.range X.y,
      IsAlgebraic (Algebra.adjoin ℚ (Set.range X.y)) x := by
    rintro _ ⟨⟨l, rfl⟩, -⟩
    cases l with
    | inl k => exact artin_galois_prop_lem_1890 hS.indep (hS.size.1 k)
    | inr l => exact artin_galois_prop_lem_1890 hS.indep (hS.size.2.1 l)
  have ha : a ∈ gen (Sum.elim X.c X.w) := by
    rw [hS.top]
    exact IntermediateField.mem_top
  exact IsAlgebraic.adjoin_of_forall_isAlgebraic hgen (artin_galois_prop_lem_708 ha)

theorem matrix_linear_prop_lem_838 (hT : IsTranscendenceBasis ℚ X.y) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (artinGaloisDef_50 X) := by
  have h2 : IsTranscendenceBasis ℚ (artinGaloisDef_50 X) := by
    show IsTranscendenceBasis ℚ (X.y ∘ finSumFinEquiv.symm)
    exact (isTranscendenceBasis_equiv _).2 hT
  haveI : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ X.K) := Algebra.IsIntegral.of_finite ℚ _
  exact (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ X.K)).1 h2

theorem matrix_linear_eq_lem_5990 (hS : X.PolynomialRingsNs10 g) : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG := by
  rw [IntermediateField.fg_def]
  refine ⟨Set.range (Sum.elim X.c X.w), Set.finite_range _, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top, eq_top_iff, ← hS.top]
  exact IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin _ _ (Set.mem_union_right _ hx)

theorem inf_place_fin_place_eq_zero_lem (hS : X.PolynomialRingsNs10 g) : (⊤ : IntermediateField ℚ X.K).FG := by
  rw [IntermediateField.fg_def]
  exact ⟨_, Set.finite_range (Sum.elim X.c X.w), hS.top⟩

theorem matrix_linear_eq_zero_lem_1520 (E : Derivation ℚ X.K X.K) {x : X.K} (hx : x ∈ (⊥ : IntermediateField ℚ X.K)) : E x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact E.map_algebraMap q

theorem sum_apply' {ι : Type} (t : Finset ι) (f : ι → Derivation ℚ X.K X.K) (x : X.K) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem lin_indep_prop_lem_78 {n : ℕ} {T : Fin n → X.K} {D : Fin n → Derivation ℚ X.K X.K}
    (h_sum_hyp_218 : ∀ i j, D i (T j) = if i = j then 1 else 0) : LinearIndependent X.K D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have := congrArg (fun d : Derivation ℚ X.K X.K => d (T i)) hc
  simpa [sum_apply', h_sum_hyp_218] using this

theorem matrix_linear_mem_lem_1642 (hS : X.PolynomialRingsNs10 g) (k : Fin X.m) : X.c (X.j k) ∈ X.κ := by
  rw [hS.base]
  exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩

theorem matrix_linear_eq_lem_2876 (hS : X.PolynomialRingsNs10 g) (a : Fin X.s) (j : Fin (X.m + X.s)) :
    X.D a (artinGaloisDef_50 X j) = if Fin.natAdd X.m a = j then 1 else 0 := by
  obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective j
  rcases p with k | b
  · have hc : artinGaloisDef_50 X (finSumFinEquiv (Sum.inl k)) = X.c (X.j k) := by simp [artinGaloisDef_50, ComplexAnalyticNs64.y]
    rw [hc, X.vertical a _ (matrix_linear_mem_lem_1642 X hS k), if_neg]
    intro h
    have h1 := congrArg Fin.val h
    have h2 := k.isLt
    simp at h1
    omega
  · have hc : artinGaloisDef_50 X (finSumFinEquiv (Sum.inr b)) = X.T b := by simp [artinGaloisDef_50, ComplexAnalyticNs64.y]
    rw [hc, X.dual]
    rcases eq_or_ne a b with rfl | hab
    · simp
    · rw [if_neg hab, if_neg]
      intro h
      apply hab
      have h1 := congrArg Fin.val h
      simp at h1
      exact Fin.ext (by simpa using h1)

def matrixLinearDef_1266 : Fin 0 ⊕ Fin (X.m + X.s) ≃ Fin X.m ⊕ Fin X.s :=
  (Equiv.emptySum (Fin 0) (Fin (X.m + X.s))).trans finSumFinEquiv.symm

theorem abs_eq_lem_1084 (A : PolynomialRingsNs1428 X) : A.artin_galois_eq_lem_7100.y = X.y ∘ matrixLinearDef_1266 X := by
  funext p
  rcases p with i | i
  · exact i.elim0
  · first | rfl | simp [matrixLinearDef_1266, coord, ComplexAnalyticNs64.y]

theorem abs_eq_lem_74 (hS : X.PolynomialRingsNs10 g) (p : Fin X.m ⊕ Fin X.s) : AlgOfSize g X.y (X.y p) := by
  rcases p with k | a
  · exact hS.size.1 (X.j k)
  · exact hS.size.2.2 a

theorem matrix_linear_eq_lem_13736 (A : PolynomialRingsNs1428 X) (hS : X.PolynomialRingsNs10 g) : A.artin_galois_eq_lem_7100.PolynomialRingsNs10 (2 * g) := by
  have hy : ∀ p, A.artin_galois_eq_lem_7100.y p = X.y (matrixLinearDef_1266 X p) := fun p => congrFun (abs_eq_lem_1084 X A) p
  have hle : g ≤ 2 * g := by omega
  refine ⟨?_, ?_, ?_, ?_, ⟨fun j => j.elim, fun l => ?_, fun i => ?_⟩⟩
  · rw [abs_eq_lem_1084 X A]
    exact (algebraicIndependent_equiv _).2 hS.indep
  · show (⊥ : IntermediateField ℚ X.K) = IntermediateField.adjoin ℚ (Set.range (Empty.elim : Empty → X.K))
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  · show IntermediateField.adjoin ℚ (Set.range (Sum.elim (Empty.elim : Empty → X.K) (Sum.elim X.c X.w))) = ⊤
    rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
    exact hS.top
  · have := hS.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    show Fintype.card (Fin 0 ⊕ Fin (X.m + X.s)) + Fintype.card Empty + Fintype.card (X.γ ⊕ X.ι) + (X.m + X.s) ≤ 2 * g
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]
    omega
  · rcases l with k | l
    · exact polynomial_rings_prop_lem_50 _ hy (Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.artin_galois_prop_lem_3028 (hS.size.1 k) hle)
    · exact polynomial_rings_prop_lem_50 _ hy (Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.artin_galois_prop_lem_3028 (hS.size.2.1 l) hle)
  · exact polynomial_rings_prop_lem_50 _ hy
      (Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.artin_galois_prop_lem_3028 (abs_eq_lem_74 X hS (finSumFinEquiv.symm i)) hle)

end MatrixLinearNs2630

open MatrixLinearNs2630 in
theorem matrix_linear_eq_lem_12998 : IsPolynomialRingsEqPred1348 := by
  intro h_step_hyp_32692 _ vert X g hS
  have hT := matrix_linear_mem_lem_476 X hS
  have hB := matrix_linear_prop_lem_838 X hT
  obtain ⟨D, h_step_hyp_14332, h_sum_hyp_218⟩ := h_step_hyp_32692 X.K ⊥ (X.m + X.s) (artinGaloisDef_50 X) hB
  have h_step_hyp_23954 : MatrixLinearNs2526.TorusFourierNs6 ⊥ D (artinGaloisDef_50 X) := ⟨fun i => h_step_hyp_14332 i, h_sum_hyp_218⟩
  have matrix_linear_eq_lem_5150 : ∀ E : Derivation ℚ X.K X.K, E = ∑ j, E (artinGaloisDef_50 X j) • D j :=
    fun E => vert X.K ⊥ _ (artinGaloisDef_50 X) D hB h_step_hyp_23954 E fun x hx => matrix_linear_eq_zero_lem_1520 X E hx
  let deriv_sum_eq_of_coeff_lem : Basis (Fin (X.m + X.s)) X.K (Derivation ℚ X.K X.K) :=
    Basis.mk (lin_indep_prop_lem_78 X h_sum_hyp_218) fun E _ => by
      rw [matrix_linear_eq_lem_5150 E]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have diff_deriv_eq_lem_12 : ∀ i, deriv_sum_eq_of_coeff_lem i = D i := fun i => Basis.mk_apply _ _ _
  have h_step_hyp_23160 : ∀ a, D (Fin.natAdd X.m a) = X.D a := by
    intro a
    rw [matrix_linear_eq_lem_5150 (X.D a)]
    simp only [matrix_linear_eq_lem_2876 X hS, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let A : PolynomialRingsNs1428 X := ⟨deriv_sum_eq_of_coeff_lem, hB, matrix_linear_eq_lem_5990 X hS, inf_place_fin_place_eq_zero_lem X hS, fun i j => by rw [diff_deriv_eq_lem_12]; exact h_sum_hyp_218 i j,
    fun a => by rw [diff_deriv_eq_lem_12]; exact h_step_hyp_23160 a⟩
  refine ⟨A, matrix_linear_eq_lem_13736 X A hS, hT, fun R _ φ e => ?_⟩
  have hc : φ ∘ A.artin_galois_eq_lem_7100.y = (φ ∘ X.y) ∘ matrixLinearDef_1266 X := by rw [abs_eq_lem_1084 X A]; rfl
  rw [hc]
  exact ⟨matrix_linear_iff_lem_1226 _ _, matrix_linear_iff_lem_602 _ _⟩

end Arithmetic2.MatrixLinearNs136
