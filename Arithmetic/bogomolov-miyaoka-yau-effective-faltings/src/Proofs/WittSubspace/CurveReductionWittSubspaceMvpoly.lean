module
public import Proofs.WittSubspace.CurveReductionWittSubspaceNs182
public import Proofs.CoreArithmetic.CurveReductionCombinatoricsGraphValues
public import Proofs.CoreArithmetic.CurveReductionPointCoreArithmeticLt
import Proofs.CoreArithmetic.CoreArithmeticNs3170CoreArithmeticLe

@[expose] public section

noncomputable section

open PlacedTensorLiouville NumberField Module AbcStatement Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceNs70 (discrLogAbsDef_6)

namespace Arithmetic2.CurveReduction

variable {Γ : ℕ → ℕ} {F φ : Type} [Field F] [NumberField F] [Finite φ] {J : ℝ}

theorem witt_subspace_prop_of_mvpoly_poly_lem_294 (hΓ : IsMvpolyPolyInfPlaceLePred4 Γ) {ι : Type} [Finite ι] {x : ι → F} {i b : ℕ}
    (hd : finrank ℚ F ≤ Γ^[i] b) (matrix_eq_zero_lem_168 : 1 ≤ J) (hι : Nat.card ι ≤ Γ^[i] b) (hφ : Nat.card φ ≤ Γ^[i] b)
    (h₀ : 0 ∈ Set.range x) {Z : φ → Set (MvPolynomial ι ℤ)} {β : φ → MvPolynomial ι ℤ}
    (IsConvexMeasureExistsPred82 : ∀ f, ∀ r ∈ Z f, (mvpolyPolyDef_364 ι).size r ≤ Γ^[i] b ∧ MvPolynomial.aeval x r ∈ Set.range x ∧
      (coreArithmeticDef_1356 F J).size (MvPolynomial.aeval x r) ≤ Γ^[i] b)
    (hβ : ∀ f, (mvpolyPolyDef_364 ι).size (β f) ≤ Γ^[i] b ∧ MvPolynomial.aeval x (β f) ∈ Set.range x ∧
      (coreArithmeticDef_1356 F J).size (MvPolynomial.aeval x (β f)) ≤ Γ^[i] b ∧ MvPolynomial.aeval x (β f) ≠ 0)
    (h_step_hyp_44314 : WittSubspaceNs182 (Γ^[i] b)
      (fun f => Ideal.Quotient.mk (Ideal.span (IsMvpolyPolyIdealEqZeroPred14 x (Γ^[i + 2] b))) '' Z f)
      fun f => Ideal.Quotient.mk (Ideal.span (IsMvpolyPolyIdealEqZeroPred14 x (Γ^[i + 2] b))) (β f))
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : discrLogAbsDef_6 F ≤ J / (Γ^[i + 3] b : ℕ))
    (hw : ∀ l, ∀ r ∈ Z (w l), l (MvPolynomial.aeval x r) ≤ 1)
    (hu : ∀ v, ∀ r ∈ Z (u v), v (MvPolynomial.aeval x r) ≤ Real.exp (J / (Γ^[i + 3] b : ℕ))) :
    infPlaceFinPlaceDef_2 (fun f => MvPolynomial.aeval x (β f)) u w < J / (Γ^[i + 2] b : ℕ) := by
  classical
  have hG := hΓ.1
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype φ := Fintype.ofFinite φ
  set I := Ideal.span (IsMvpolyPolyIdealEqZeroPred14 x (Γ^[i + 2] b))
  have hX : ∀ l r, (mvpolyPolyDef_364 ι).size r ≤ Γ^[i] b → MvPolynomial.aeval x r = x l →
      Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r :=
    fun l r hr h_sum_eq_hyp_28 => (mvpoly_poly_ideal_prop_lem x (Γ^[i + 2] b)).eq hG (i := i + 1) ((supp_tot_deg_le_lem_4 l).trans hG.matrix_linear_le_lem_14)
      (hG.up hr (by omega)) (by simp [h_sum_eq_hyp_28])
  have h_step_hyp_16948 : ∀ l r, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r →
      x l = MvPolynomial.aeval x r := fun l r h => by
    have h' := mvpoly_poly_ideal_eq_zero_lem_8 x (Γ^[i + 2] b) _ (Ideal.Quotient.eq.1 h)
    rwa [map_sub, MvPolynomial.aeval_X, sub_eq_zero] at h'
  choose β' hβ' using fun f => (hβ f).2.1
  obtain ⟨o, ho⟩ := h₀
  let z : φ → ι → ι := fun f l =>
    if ∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r then l else o
  have h_log_height_finrank_le_hyp : ∀ f l, (∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r) → z f l = l :=
    fun f l h => by simp only [z, h, ↓reduceIte]
  have hz : ∀ f l, x (z f l) = 0 ∨ ∃ r ∈ Z f, x (z f l) = MvPolynomial.aeval x r := fun f l => by
    by_cases h : ∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r
    · obtain ⟨r, hr, hlr⟩ := h
      exact Or.inr ⟨r, hr, by rw [h_log_height_finrank_le_hyp f l ⟨r, hr, hlr⟩]; exact h_step_hyp_16948 l r hlr⟩
    · exact Or.inl (by simp only [z, h, ↓reduceIte, ho])
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := by linarith
  have h_eq_hyp_7622 : ∀ y : F, (coreArithmeticDef_1356 F J).size y ≤ Γ^[i] b → ht y ≤ ((Γ^[i + 2] b : ℕ) : ℝ) * J := fun y hy => by
    rw [core_arithmetic_iff_lem_228, max_eq_right matrix_eq_zero_lem_168] at hy
    exact hy.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)) h_lt_hyp_1466)
  have hs : Γ (Γ^[i + 2] b) = Γ^[i + 3] b := (Function.iterate_succ_apply' Γ (i + 2) b).symm
  have hpf : IsPrimeCoeffMvpolyExistsPred I z β' (Γ^[i + 2] b) := by
    refine WittSubspaceNs182.witt_subspace_prop_of_mvpoly_poly_lem_298 (Z := fun f => Ideal.Quotient.mk I '' Z f) ?_ ?_
    · intro p _ hp x₀
      obtain ⟨Φ, h_step_hyp_7622, hΦ⟩ := h_step_hyp_44314.mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl) p hp x₀
      exact ⟨Φ, h_step_hyp_7622, fun f => by dsimp only; rw [hX (β' f) (β f) (hβ f).1 (hβ' f).symm]; exact hΦ f⟩
    · rintro f _ ⟨r, hr, rfl⟩
      obtain ⟨l, hl⟩ := (IsConvexMeasureExistsPred82 f r hr).2.1
      have hlr := hX l r (IsConvexMeasureExistsPred82 f r hr).1 hl.symm
      exact ⟨l, by dsimp only; rw [h_log_height_finrank_le_hyp f l ⟨r, hr, hlr⟩]; exact hlr⟩
  have key := hΓ.2 ι ι φ (IsMvpolyPolyIdealEqZeroPred14 x (Γ^[i + 2] b)) z β' (Γ^[i + 2] b)
    (lt_of_lt_of_le Nat.one_pos hG.matrix_linear_le_lem_14) (by rw [← Nat.card_eq_fintype_card]; exact hG.up hι (by omega))
    (by rw [← Nat.card_eq_fintype_card]; exact hG.up hι (by omega))
    (by rw [← Nat.card_eq_fintype_card]; exact hG.up hφ (by omega)) (fun q hq => hq.1) hpf F
    (hG.up hd (by omega)) J x u w (by rw [hs]; exact hD) (mvpoly_poly_ideal_eq_zero_lem_8 x _)
    (fun f l => (hz f l).elim (fun h => h_eq_hyp_7622 _ (by rw [h]; simp))
      fun ⟨r, hr, h⟩ => h_eq_hyp_7622 _ (by rw [h]; exact (IsConvexMeasureExistsPred82 f r hr).2.2))
    (fun f => h_eq_hyp_7622 _ (by rw [hβ' f]; exact (hβ f).2.2.1)) (fun f => by rw [hβ' f]; exact (hβ f).2.2.2)
    (fun l k => (hz (w l) k).elim (fun h => by rw [h]; simp) fun ⟨r, hr, h⟩ => by rw [h]; exact hw l r hr)
    (fun v k => (hz (u v) k).elim (fun h => by rw [h]; simpa using (Real.exp_pos _).le)
      fun ⟨r, hr, h⟩ => by rw [h, hs]; exact hu v r hr)
  have e : (fun f => MvPolynomial.aeval x (β f)) = fun f => x (β' f) := funext fun f => (hβ' f).symm
  rw [e]
  exact key

theorem witt_subspace_prop_of_finrank_card_lem (hΓ : IsMvpolyPolyInfPlaceLePred4 Γ) {i b : ℕ} (hb : 0 < b) (hd : finrank ℚ F ≤ Γ^[i] b)
    (matrix_eq_zero_lem_168 : 1 ≤ J) (hφ : Nat.card φ ≤ Γ^[i] b) {Z : φ → Set F} {β : φ → F} {W : Set F}
    (hW : W.encard ≤ (Γ^[i] b : ℕ)) (hcard : ∀ f, (Z f).encard ≤ (Γ^[i] b : ℕ))
    (IsConvexMeasureExistsPred82 : ∀ f, ∀ z ∈ Z f, (coreArithmeticDef_1356 F J).size z ≤ Γ^[i] b) (hβ : ∀ f, (coreArithmeticDef_1356 F J).size (β f) ≤ Γ^[i] b)
    (hβ₀ : ∀ f, β f ≠ 0)
    (hlift : ∀ (R : Type) [CommRing R] (ν : IsSubadditiveTensorNorm R) (ρ : R →+* F), ν.CombinatoricsGraphValuesNs ρ W →
      ∃ (Z₀ : φ → Set R) (β₀ : φ → R), (∀ f, ρ '' Z₀ f = Z f) ∧ (∀ f, ρ (β₀ f) = β f) ∧
        (∀ f, ∀ r ∈ Z₀ f, ν.size r ≤ Γ^[i] b) ∧ (∀ f, ν.size (β₀ f) ≤ Γ^[i] b) ∧
        ∀ (A : Type) [CommRing A] (π : R →+* A), WittSubspaceNs516 ν (Γ^[i] b) π ρ →
          WittSubspaceNs182 (Γ^[i] b) (fun f => π '' Z₀ f) fun f => π (β₀ f))
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : discrLogAbsDef_6 F ≤ J / jump Γ b) (hi : i ≤ 1000)
    (hw : ∀ l, ∀ z ∈ Z (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ Z (u v), v z ≤ Real.exp (J / jump Γ b)) :
    infPlaceFinPlaceDef_2 β u w < J / b := by
  classical
  have hG := hΓ.1
  let L : Set F := insert 0 (W ∪ (⋃ f, Z f) ∪ Set.range β)
  have hL : L.encard ≤ (Γ^[i + 4] b : ℕ) :=
    hG.ncard_le_lem 0 (hG.ncard_le_lem_2 (hG.ncard_le_lem_2 (hG.ncard_le_lem_58 hW (by omega))
      (hG.ncard_le_of_card_lem_10 hφ hcard)) (hG.ncard_le_lem_58 (hG.ncard_le_lem_76 hφ β) (by omega)))
  have : Finite L := (Set.finite_of_encard_le_coe hL).to_subtype
  have h_mem_hyp_2698 : Nat.card L ≤ Γ^[i + 4] b := by
    rw [Nat.card_coe_set_eq]
    exact (Set.encard_le_coe_iff_finite_ncard_le.1 hL).2
  have h_mem_hyp_660 : ∀ z ∈ W, z ∈ L := fun z hz => by simp [L, hz]
  have h_mem_hyp_2318 : ∀ f, ∀ z ∈ Z f, z ∈ L := fun f z hz => by
    simp only [L, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion]
    exact Or.inr (Or.inl (Or.inr ⟨f, hz⟩))
  have h_step_hyp_54732 : ∀ f, β f ∈ L := fun f => by simp [L]
  have hreach : (mvpolyPolyDef_364 L).CombinatoricsGraphValuesNs
      (MvPolynomial.aeval (Subtype.val : L → F) : MvPolynomial L ℤ →ₐ[ℤ] F).toRingHom W :=
    fun z hz => ⟨MvPolynomial.X ⟨z, h_mem_hyp_660 z hz⟩, supp_tot_deg_le_lem_4 _, by simp⟩
  obtain ⟨Z₀, β₀, h_step_hyp_16056, h_step_hyp_52610, h_le_hyp_12500, h_step_hyp_48522, h_step_hyp_44314⟩ := hlift (MvPolynomial L ℤ) (mvpolyPolyDef_364 L) _ hreach
  have hmem : ∀ f, ∀ r ∈ Z₀ f, MvPolynomial.aeval (Subtype.val : L → F) r ∈ Z f := fun f r hr => by
    rw [← h_step_hyp_16056 f]
    exact Set.mem_image_of_mem _ hr
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := by linarith
  have h_step_hyp_46212 : Γ^[i + 7] b ≤ jump Γ b := hG.core_arithmetic_le_lem_386 (le_trans (by omega : i + 7 ≤ 1007) (by norm_num)) le_rfl
  have hpos : (0 : ℝ) < (Γ^[i + 7] b : ℕ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.one_pos hG.matrix_linear_le_lem_14)
  have log_height_le_lem_26 : J / (jump Γ b : ℕ) ≤ J / (Γ^[i + 7] b : ℕ) :=
    div_le_div_of_nonneg_left h_lt_hyp_1466 hpos (Nat.cast_le.2 h_step_hyp_46212)
  have key := witt_subspace_prop_of_mvpoly_poly_lem_294 (i := i + 4) hΓ (x := (Subtype.val : L → F)) (Z := Z₀) (β := β₀)
    (hG.up hd (by omega)) matrix_eq_zero_lem_168 h_mem_hyp_2698 (hG.up hφ (by omega)) ⟨⟨0, Set.mem_insert _ _⟩, rfl⟩
    (fun f r hr => ⟨hG.up (h_le_hyp_12500 f r hr) (by omega), ⟨⟨_, h_mem_hyp_2318 f _ (hmem f r hr)⟩, rfl⟩,
      hG.up (IsConvexMeasureExistsPred82 f _ (hmem f r hr)) (by omega)⟩)
    (fun f => by
      have e : MvPolynomial.aeval (Subtype.val : L → F) (β₀ f) = β f := h_step_hyp_52610 f
      rw [e]
      exact ⟨hG.up (h_step_hyp_48522 f) (by omega), ⟨⟨β f, h_step_hyp_54732 f⟩, rfl⟩, hG.up (hβ f) (by omega), hβ₀ f⟩)
    ((h_step_hyp_44314 _ (Ideal.Quotient.mk _) ((mvpoly_poly_ideal_prop_lem _ _).mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl))).mono
      (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl))
    u w (hD.trans log_height_le_lem_26) (fun l r hr => hw l _ (hmem _ r hr))
    fun v r hr => (hu v _ (hmem _ r hr)).trans (Real.exp_le_exp.2 log_height_le_lem_26)
  have e : (fun f => MvPolynomial.aeval (Subtype.val : L → F) (β₀ f)) = β := funext h_step_hyp_52610
  rw [e] at key
  exact key.trans_le (div_le_div_of_nonneg_left h_lt_hyp_1466 (Nat.cast_pos.2 hb) (Nat.cast_le.2 (hG.core_arithmetic_le_lem_262 _ b)))

end Arithmetic2.CurveReduction
