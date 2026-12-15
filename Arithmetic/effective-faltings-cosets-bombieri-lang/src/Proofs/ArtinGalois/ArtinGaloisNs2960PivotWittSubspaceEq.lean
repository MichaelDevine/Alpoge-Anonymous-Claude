module
public import Proofs.ArtinGalois.ArtinGaloisNs2960ArtinGaloisNs2150

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open MvPolynomial IntermediateField Equiv

section Pivot
open scoped Matrix
variable {K : Type} [Field K] {s : ℕ}

def witt_subspace_eq_lem_694 (r : Fin s → Fin s → K) (π : Perm (Fin s)) (k : ℕ) : Matrix (Fin s) (Fin s) K :=
  Matrix.of fun b => if b.val < k then r (π b) else Pi.single b 1

theorem det_ne_zero_of_matrix_lem {M : Matrix (Fin s) (Fin s) K} (σ : Perm (Fin s)) (h : M.det ≠ 0) :
    (M.submatrix σ id).det ≠ 0 := by
  rw [Matrix.det_permute]
  rcases Int.units_eq_one_or (Perm.sign σ) with hσ | hσ <;> simp [hσ, h]

theorem det_ne_zero_lem_8 (r : Fin s → Fin s → K) (π : Perm (Fin s)) {k : ℕ} (hk : k < s)
    (h : ∀ k', k + 1 ≤ k' → (witt_subspace_eq_lem_694 r π k').det ≠ 0) :
    ∃ π' : Perm (Fin s), ∀ k', k ≤ k' → (witt_subspace_eq_lem_694 r π' k').det ≠ 0 := by
  classical
  obtain ⟨IsCoreArithmeticLePred110, h_le_hyp_916⟩ : ∃ IsCoreArithmeticLePred110 : Fin s, IsCoreArithmeticLePred110.val = k := ⟨⟨k, hk⟩, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin s) (Fin s) K, M = witt_subspace_eq_lem_694 r π (k + 1) := ⟨_, rfl⟩
  have prop_fld_1538 : M.det ≠ 0 := hM ▸ h (k + 1) le_rfl
  obtain ⟨x, hx⟩ : ∃ x : Fin s → K, x = Pi.single IsCoreArithmeticLePred110 1 := ⟨_, rfl⟩
  have hsum : ∑ b, (x ᵥ* M⁻¹) b • M b = x := by
    have h1 : (x ᵥ* M⁻¹) ᵥ* M = x := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 prop_fld_1538), Matrix.vecMul_one]
    conv_rhs => rw [← h1]
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  obtain ⟨a, hak, hca⟩ : ∃ a : Fin s, a.val < k + 1 ∧ (x ᵥ* M⁻¹) a ≠ 0 := by
    by_contra hno
    push Not at hno
    have h1 := congrFun hsum IsCoreArithmeticLePred110
    rw [Finset.sum_apply] at h1
    have h0 : ∑ b, ((x ᵥ* M⁻¹) b • M b) IsCoreArithmeticLePred110 = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b.val < k + 1
      · simp [hno b hb]
      · have h_le_hyp_774 : IsCoreArithmeticLePred110 ≠ b := by rintro rfl; omega
        have hMb : M b IsCoreArithmeticLePred110 = 0 :=     by
          rw [hM, witt_subspace_eq_lem_694, Matrix.of_apply, ite_eq_right hb, Pi.single_apply, ite_eq_right h_le_hyp_774]
        rw [Pi.smul_apply, hMb, smul_zero]
    rw [h0, hx, Pi.single_eq_same] at h1
    exact zero_ne_one h1
  have diff_det_eq_of_matrix_lem_6 : (M.updateRow a x).det = (x ᵥ* M⁻¹) a * M.det := by
    conv_lhs => rw [← hsum]
    rw [Matrix.det_updateRow_sum, smul_eq_mul]
  have hswap : ∀ k', k + 1 ≤ k' →
      witt_subspace_eq_lem_694 r (π * swap a IsCoreArithmeticLePred110) k' = (witt_subspace_eq_lem_694 r π k').submatrix (swap a IsCoreArithmeticLePred110) id := by
    intro k' hk'
    ext b j
    simp only [witt_subspace_eq_lem_694, Matrix.submatrix_apply, Matrix.of_apply, Perm.mul_apply, id]
    by_cases hb : b.val < k'
    · have finrank_le_lem_260 : (swap a IsCoreArithmeticLePred110 b).val < k' := by
        rcases eq_or_ne b a with h1 | h1
        · rw [h1, swap_apply_left]; omega
        rcases eq_or_ne b IsCoreArithmeticLePred110 with h2 | h2
        · rw [h2, swap_apply_right]; omega
        · rw [swap_apply_of_ne_of_ne h1 h2]; exact hb
      simp [hb, finrank_le_lem_260]
    · have h1 : b ≠ a := by rintro rfl; omega
      have h2 : b ≠ IsCoreArithmeticLePred110 := by rintro rfl; omega
      rw [swap_apply_of_ne_of_ne h1 h2]
  have hsub : witt_subspace_eq_lem_694 r (π * swap a IsCoreArithmeticLePred110) k = (M.updateRow a x).submatrix (swap a IsCoreArithmeticLePred110) id := by
    ext b j
    simp only [witt_subspace_eq_lem_694, Matrix.submatrix_apply, Matrix.of_apply, Perm.mul_apply, id, Matrix.updateRow_apply]
    rcases eq_or_ne b IsCoreArithmeticLePred110 with rfl | h_le_hyp_774
    · simp [h_le_hyp_916, hx]
    rcases eq_or_ne b a with rfl | hba
    · have hbv : b.val < k := by
        have : b.val ≠ k := fun e => h_le_hyp_774 (Fin.ext (e.trans h_le_hyp_916.symm))
        omega
      simp [hbv, hM, witt_subspace_eq_lem_694, Ne.symm h_le_hyp_774, h_le_hyp_916]
    · have hbv : b.val ≠ k := fun e => h_le_hyp_774 (Fin.ext (e.trans h_le_hyp_916.symm))
      rw [swap_apply_of_ne_of_ne hba h_le_hyp_774]
      simp only [hba, ite_false, hM, witt_subspace_eq_lem_694, Matrix.of_apply]
      by_cases hb : b.val < k
      · simp [hb, show b.val < k + 1 by omega]
      · simp [hb, show ¬ b.val < k + 1 by omega]
  refine ⟨π * swap a IsCoreArithmeticLePred110, fun k' hk' => ?_⟩
  rcases eq_or_lt_of_le hk' with rfl | hlt
  · rw [hsub]
    exact det_ne_zero_of_matrix_lem _ (by rw [diff_det_eq_of_matrix_lem_6]; exact mul_ne_zero hca prop_fld_1538)
  · rw [hswap k' hlt]
    exact det_ne_zero_of_matrix_lem _ (h k' hlt)

theorem det_ne_zero_of_matrix_lem_42 (r : Fin s → Fin s → K) (hr : (Matrix.of r).det ≠ 0) :
    ∃ π : Perm (Fin s), ∀ k, (witt_subspace_eq_lem_694 r π k).det ≠ 0 := by
  have key : ∀ m ≤ s, ∃ π : Perm (Fin s), ∀ k', s - m ≤ k' → (witt_subspace_eq_lem_694 r π k').det ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, fun k' hk' => ?_⟩
      have hr' : witt_subspace_eq_lem_694 r 1 k' = Matrix.of r := by
        ext b j
        have := b.isLt
        simp [witt_subspace_eq_lem_694, show b.val < k' by omega]
      rw [hr']
      exact hr
    | succ m ih =>
      intro hm
      obtain ⟨π, hπ⟩ := ih (by omega)
      exact det_ne_zero_lem_8 r π (k := s - (m + 1)) (by omega) fun k' hk' => hπ k' (by omega)
  obtain ⟨π, hπ⟩ := key s le_rfl
  exact ⟨π, fun k => hπ k (by omega)⟩

end Pivot

section Frames
variable {s : ℕ} {MatrixLinearNs1282 : Type}

def IsArtinGaloisLtPred74 (k : ℕ) (β : Fin s → Option MatrixLinearNs1282) : Fin s → Option MatrixLinearNs1282 := fun i => if i.val < k then β i else none

def IsArtinGaloisLtPred16 (β : Fin s → Option MatrixLinearNs1282) : ℕ :=
  (Finset.univ.filter fun i => (β i).isSome).sup fun i => i.val + 1

def IsArtinGaloisLePred126 (hs : 0 < s) (β : Fin s → Option MatrixLinearNs1282) : Fin s :=
  ⟨IsArtinGaloisLtPred16 β - 1, by
    have : IsArtinGaloisLtPred16 β ≤ s := Finset.sup_le fun i _ => i.isLt
    omega⟩

theorem artin_galois_le_lem_3002 {β : Fin s → Option MatrixLinearNs1282} {i : Fin s} (h : IsArtinGaloisLtPred16 β ≤ i.val) : β i = none := by
  by_contra coeff_ne_zero_of_val_lem
  have : i.val + 1 ≤ IsArtinGaloisLtPred16 β :=
    Finset.le_sup (f := fun i : Fin s => i.val + 1)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 coeff_ne_zero_of_val_lem⟩)
  omega

theorem artin_galois_ne_lem_4 (hs : 0 < s) {β : Fin s → Option MatrixLinearNs1282} (h : ∃ i, β i ≠ none) :
    β (IsArtinGaloisLePred126 hs β) ≠ none := by
  obtain ⟨i, hi⟩ := h
  have coeff_ne_zero_of_val_lem : (Finset.univ.filter fun i => (β i).isSome).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 hi⟩⟩
  obtain ⟨j, hj, hjs⟩ := Finset.exists_mem_eq_sup _ coeff_ne_zero_of_val_lem fun i : Fin s => i.val + 1
  have hlj : IsArtinGaloisLePred126 hs β = j := Fin.ext (by simp [IsArtinGaloisLePred126, IsArtinGaloisLtPred16, hjs])
  rw [hlj]
  exact Option.isSome_iff_ne_none.1 (Finset.mem_filter.1 hj).2

theorem artin_galois_eq_lem_5264 (hs : 0 < s) (β : Fin s → Option MatrixLinearNs1282) (k : ℕ) :
    IsArtinGaloisLtPred74 k (Function.update β (IsArtinGaloisLePred126 hs β) none) = IsArtinGaloisLtPred74 (min k (IsArtinGaloisLePred126 hs β).val) β := by
  funext i
  simp only [IsArtinGaloisLtPred74]
  by_cases hi : i = IsArtinGaloisLePred126 hs β
  · subst hi
    simp
  rw [Function.update_of_ne hi]
  have core_arithmetic_eq_lem_15176 : i.val ≠ (IsArtinGaloisLePred126 hs β).val := fun e => hi (Fin.ext e)
  have hp : (IsArtinGaloisLePred126 hs β).val = IsArtinGaloisLtPred16 β - 1 := rfl
  by_cases hlt : i.val < (IsArtinGaloisLePred126 hs β).val
  · by_cases hk : i.val < k
    · simp [hk, show i.val < min k (IsArtinGaloisLePred126 hs β).val by omega]
    · simp [hk, show ¬ i.val < min k (IsArtinGaloisLePred126 hs β).val by omega]
  · have hnone : β i = none := artin_galois_le_lem_3002 (by omega)
    simp [hnone, show ¬ i.val < min k (IsArtinGaloisLePred126 hs β).val by omega]

theorem artin_galois_lt_lem_472 {k : ℕ} (hk : s ≤ k) (β : Fin s → Option MatrixLinearNs1282) : IsArtinGaloisLtPred74 k β = β := by
  funext i
  simp [IsArtinGaloisLtPred74, show i.val < k by have := i.isLt; omega]

variable {K : artinGaloisDef_462 s}

theorem artin_galois_eq_lem_4422 (v : MatrixLinearNs1282 → K) (β : Fin s → Option MatrixLinearNs1282) (p : Fin s) :
    artinGaloisDef_262 v (Function.update β p none) = Function.update (artinGaloisDef_262 v β) p (mvpolyPolyDef_882 K p) := by
  funext i
  by_cases hi : i = p
  · subst hi
    simp [artinGaloisDef_262]
  · simp [artinGaloisDef_262, Function.update_of_ne hi]

theorem matrix_det_eq_lem_298 (𝒟 : ArtinGaloisNs1078 K) (v : MatrixLinearNs1282 → K) : 𝒟.det (artinGaloisDef_262 v fun _ => none) = 1 := by
  have h : (Matrix.of fun a i => 𝒟.D i (artinGaloisDef_262 v (fun _ : Fin s => (none : Option MatrixLinearNs1282)) a)) = 1 := by
    ext a i
    simp [artinGaloisDef_262, 𝒟.coord, Matrix.one_apply, eq_comm]
  unfold ArtinGaloisNs1078.det
  rw [h, Matrix.det_one]

theorem artin_galois_le_lem_1240 {X b : ℕ} (hX : 2 ≤ X) (hb : 1 ≤ b) (i : Fin s) : ArtinGaloisClosureNs X b (mvpolyPolyDef_882 K i) := by
  have h_step_hyp_62182 : ∀ r : ℝ, 1 ≤ r → (1 : ℝ) ≤ X * r := fun r hr => by
    have : (2 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hcoe : ((artinGaloisDef_46 (MvPolynomial.X i) : artinGaloisDef_1112 s) : artinGaloisDef_666 s) =
      algebraMap (artinGaloisDef_1536 s) (artinGaloisDef_666 s) (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) (MvPolynomial.X i)) := by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  refine ⟨artinGaloisDef_46 (MvPolynomial.X i), 1, ?_, ?_, ?_, ?_, one_ne_zero, ?_⟩
  · rw [hcoe]
    exact K.algebraMap_mem _
  · simp
  · intro χ r hr hχ
    calc ‖χ (artinGaloisDef_46 (MvPolynomial.X i))‖ ≤ r := hχ i
      _ ≤ X * r := by
        have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
        nlinarith [mul_nonneg (sub_nonneg.2 hX2) (sub_nonneg.2 hr)]
      _ ≤ (X * r) ^ b := le_self_pow₀ (h_step_hyp_62182 r hr) (by omega)
  · intro χ r hr _
    rw [map_one, norm_one]
    exact one_le_pow₀ (h_step_hyp_62182 r hr)
  · rw [hcoe, OneMemClass.coe_one, mul_one]
    rfl

end Frames

theorem matrix_det_eq_of_mvpoly_poly_lem_24 (hC : CoreArithmeticRingNs) {F : Type} [Field F] {s : ℕ} (D : Fin s → Derivation ℤ F F)
    (u : Fin s → F) (t : F) (p : Fin s) (P : MvPolynomial (Option (Fin s)) ℤ)
    (hP : aeval (fun o => o.elim t u) P = 0) :
    (Matrix.of fun a i => D i (Function.update u p t a)).det * aeval (fun o => o.elim t u) (pderiv none P) =
      -(aeval (fun o => o.elim t u) (pderiv (some p) P) * (Matrix.of fun a i => D i (u a)).det) := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin s) (Fin s) F, M = Matrix.of fun a i => D i (u a) := ⟨_, rfl⟩
  have artin_galois_le_lem_3434 : aeval (fun o => o.elim t u) (pderiv none P) • (fun i => D i t) =
      ∑ a, (-aeval (fun o => o.elim t u) (pderiv (some a) P)) • M a := by
    funext i
    have h := hC F (Option (Fin s)) (D i) (fun o => o.elim t u) P
    rw [hP, map_zero, Fintype.sum_option] at h
    simp only [Option.elim_none, Option.elim_some] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hM, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    linear_combination -h
  have h_det_eq_hyp_6 : (Matrix.of fun a i => D i (Function.update u p t a)) = M.updateRow p (fun i => D i t) := by
    ext a i
    by_cases ha : a = p
    · subst ha
      simp [Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply, ha, hM]
  have hsum := Matrix.det_updateRow_sum M p fun a => -aeval (fun o => o.elim t u) (pderiv (some a) P)
  rw [h_det_eq_hyp_6, ← hM, mul_comm (Matrix.det _), ← Matrix.det_updateRow_smul, artin_galois_le_lem_3434, hsum, smul_eq_mul]
  ring

theorem artin_galois_le_lem_2706 (G : ℕ → ℕ) (hC : CoreArithmeticRingNs) (hE : IsDetDerivNatDegExistsPred G) : WittSubspaceNs724 G := by
  classical
  intro X b s MatrixLinearNs1282 _ _ Θ 𝒟 v hX hs finrank_le_lem_260 hΘ IsPolyCoeffNatDegLePred6 core_arithmetic_eq_lem_15176
  have hb1 : 1 ≤ b := by omega
  set S : Finset (Fin s → Option MatrixLinearNs1282) :=
    Finset.univ.filter fun β => ∀ k, 𝒟.det (artinGaloisDef_262 v (IsArtinGaloisLtPred74 k β)) ≠ 0 with hS
  have hmem : ∀ β, β ∈ S ↔ ∀ k, 𝒟.det (artinGaloisDef_262 v (IsArtinGaloisLtPred74 k β)) ≠ 0 := fun β => by simp [hS]
  have h_mem_hyp_3986 : (fun _ => none) ∈ S := (hmem _).2 fun k => by
    have h0 : IsArtinGaloisLtPred74 k (fun _ : Fin s => (none : Option MatrixLinearNs1282)) = fun _ => none := by
      funext i
      simp [IsArtinGaloisLtPred74]
    rw [h0, matrix_det_eq_lem_298]
    exact one_ne_zero
  have h_mem_hyp_4356 : ∀ β ∈ S, Function.update β (IsArtinGaloisLePred126 hs β) none ∈ S := fun β hβ => (hmem _).2 fun k => by
    rw [artin_galois_eq_lem_5264]
    exact (hmem β).1 hβ _
  have h_det_ne_zero_hyp_22 : ∀ β ∈ S, 𝒟.det (artinGaloisDef_262 v β) ≠ 0 := fun β hβ => by
    have h := (hmem β).1 hβ s
    rwa [artin_galois_lt_lem_472 le_rfl] at h
  let root : S := ⟨fun _ => none, h_mem_hyp_3986⟩
  let pos : S → Fin s := fun β => IsArtinGaloisLePred126 hs β.1
  let par : S → S := fun β => ⟨Function.update β.1 (IsArtinGaloisLePred126 hs β.1) none, h_mem_hyp_4356 β.1 β.2⟩
  have h_eq_hyp_7502 : ∀ (β : S) (o : Option (Fin s)), ArtinGaloisClosureNs X b (o.elim (mvpolyPolyDef_882 _ (pos β)) (artinGaloisDef_262 v β.1)) := by
    intro β o
    rcases o with _ | i
    · exact artin_galois_le_lem_1240 hX hb1 _
    · show ArtinGaloisClosureNs X b (artinGaloisDef_262 v β.1 i)
      unfold artinGaloisDef_262
      rcases β.1 i with _ | σ
      · exact artin_galois_le_lem_1240 hX hb1 _
      · exact core_arithmetic_eq_lem_15176 σ
  have hrel : ∀ β : S, ∃ P : MvPolynomial (Option (Fin s)) ℤ, ConvexMeasurePermNs X (G b) P ∧ (β ≠ root →
      aeval (fun o => o.elim (mvpolyPolyDef_882 _ (pos β)) (artinGaloisDef_262 v β.1)) P = 0 ∧
      aeval (fun o => o.elim (mvpolyPolyDef_882 _ (pos β)) (artinGaloisDef_262 v β.1)) (pderiv none P) ≠ 0 ∧
      aeval (fun o => o.elim (mvpolyPolyDef_882 _ (pos β)) (artinGaloisDef_262 v β.1)) (pderiv (some (pos β)) P) ≠ 0) := by
    intro β
    by_cases hβ : β = root
    · exact ⟨0, by simp [ConvexMeasurePermNs, mvpolyPolySuppDef_48], fun h => absurd hβ h⟩
    · have mvpoly_poly_ideal_exists_lem_42 : 𝒟.det (Function.update (artinGaloisDef_262 v β.1) (pos β) (mvpolyPolyDef_882 _ (pos β))) ≠ 0 := by
        rw [← artin_galois_eq_lem_4422]
        exact h_det_ne_zero_hyp_22 _ (par β).2
      obtain ⟨P, hPs, hP0, h_mem_hyp_3346, hPp⟩ := hE X b s Θ 𝒟 (fun o => o.elim (mvpolyPolyDef_882 _ (pos β)) (artinGaloisDef_262 v β.1))
        (pos β) hX finrank_le_lem_260 hΘ IsPolyCoeffNatDegLePred6 (h_eq_hyp_7502 β) (h_det_ne_zero_hyp_22 _ β.2) mvpoly_poly_ideal_exists_lem_42
      exact ⟨P, hPs, fun _ => ⟨hP0, h_mem_hyp_3346, hPp⟩⟩
  choose P hPs h_step_hyp_39192 using hrel
  refine ⟨S, root, par, pos, P, rfl, fun β => ⟨h_det_ne_zero_hyp_22 _ β.2, hPs β⟩, fun β hβ => ?_, fun H hH => ?_⟩
  · obtain ⟨hP0, h_mem_hyp_3346, hPp⟩ := h_step_hyp_39192 β hβ
    have coeff_ne_zero_of_val_lem : ∃ i, β.1 i ≠ none := by
      by_contra core_arithmetic_eq_lem_7230
      push Not at core_arithmetic_eq_lem_7230
      exact hβ (Subtype.ext (funext core_arithmetic_eq_lem_7230))
    refine ⟨artin_galois_ne_lem_4 hs coeff_ne_zero_of_val_lem, rfl, hP0, h_mem_hyp_3346, hPp, ?_⟩
    have h := matrix_det_eq_of_mvpoly_poly_lem_24 hC 𝒟.D (artinGaloisDef_262 v β.1) (mvpolyPolyDef_882 _ (pos β)) (pos β) (P β) hP0
    rw [← artin_galois_eq_lem_4422] at h
    exact h
  · obtain ⟨π, hπ⟩ := det_ne_zero_of_matrix_lem_42 (fun a i => 𝒟.D i (v (H a))) hH
    refine ⟨π, (hmem _).2 fun k => ?_⟩
    have hm : (Matrix.of fun a i => 𝒟.D i (artinGaloisDef_262 v (IsArtinGaloisLtPred74 k fun a => some (H (π a))) a)) =
        witt_subspace_eq_lem_694 (fun a i => 𝒟.D i (v (H a))) π k := by
      ext a i
      by_cases ha : a.val < k
      · simp [witt_subspace_eq_lem_694, IsArtinGaloisLtPred74, artinGaloisDef_262, ha]
      · simp [witt_subspace_eq_lem_694, IsArtinGaloisLtPred74, artinGaloisDef_262, ha, 𝒟.coord, Pi.single_apply]
    unfold ArtinGaloisNs1078.det
    rw [hm]
    exact hπ k

theorem matrix_linear_ne_zero_lem_828 : IsArtinGaloisEqPred68 := by
  rintro hC ⟨G₀, hG₀⟩
  exact ⟨G₀, fun G hG hle => artin_galois_le_lem_2706 G hC (hG₀ G hG hle)⟩

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
