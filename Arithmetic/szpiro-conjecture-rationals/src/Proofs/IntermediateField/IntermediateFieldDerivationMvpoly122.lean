module
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open MvPolynomial IntermediateField Equiv

section Pivot
open scoped Matrix
variable {K : Type} [Field K] {s : ℕ}

def aux_decl_564 (r : Fin s → Fin s → K) (π : Perm (Fin s)) (k : ℕ) : Matrix (Fin s) (Fin s) K :=
  Matrix.of fun b => if b.val < k then r (π b) else Pi.single b 1

theorem det_ne_zero_of_matrix_lem {M : Matrix (Fin s) (Fin s) K} (σ : Perm (Fin s)) (h : M.det ≠ 0) :
    (M.submatrix σ id).det ≠ 0 := by
  rw [Matrix.det_permute]
  rcases Int.units_eq_one_or (Perm.sign σ) with hσ | hσ <;> simp [hσ, h]

theorem det_ne_zero_lem_4 (r : Fin s → Fin s → K) (π : Perm (Fin s)) {k : ℕ} (hk : k < s)
    (h : ∀ k', k + 1 ≤ k' → (aux_decl_564 r π k').det ≠ 0) :
    ∃ π' : Perm (Fin s), ∀ k', k ≤ k' → (aux_decl_564 r π' k').det ≠ 0 := by
  classical
  obtain ⟨aux_sym_2730, h_step_3248⟩ : ∃ aux_sym_2730 : Fin s, aux_sym_2730.val = k := ⟨⟨k, hk⟩, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin s) (Fin s) K, M = aux_decl_564 r π (k + 1) := ⟨_, rfl⟩
  have aux_sym_7333 : M.det ≠ 0 := hM ▸ h (k + 1) le_rfl
  obtain ⟨x, hx⟩ : ∃ x : Fin s → K, x = Pi.single aux_sym_2730 1 := ⟨_, rfl⟩
  have hsum : ∑ b, (x ᵥ* M⁻¹) b • M b = x := by
    have h1 : (x ᵥ* M⁻¹) ᵥ* M = x := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 aux_sym_7333), Matrix.vecMul_one]
    conv_rhs => rw [← h1]
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  obtain ⟨a, hak, hca⟩ : ∃ a : Fin s, a.val < k + 1 ∧ (x ᵥ* M⁻¹) a ≠ 0 := by
    by_contra hno
    push Not at hno
    have h1 := congrFun hsum aux_sym_2730
    rw [Finset.sum_apply] at h1
    have h0 : ∑ b, ((x ᵥ* M⁻¹) b • M b) aux_sym_2730 = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b.val < k + 1
      · simp [hno b hb]
      · have h_step_2843 : aux_sym_2730 ≠ b := by rintro rfl; omega
        have hMb : M b aux_sym_2730 = 0 :=     by
          rw [hM, aux_decl_564, Matrix.of_apply, ite_eq_right hb, Pi.single_apply, ite_eq_right h_step_2843]
        rw [Pi.smul_apply, hMb, smul_zero]
    rw [h0, hx, Pi.single_eq_same] at h1
    exact zero_ne_one h1
  have aux_sym_6395 : (M.updateRow a x).det = (x ᵥ* M⁻¹) a * M.det := by
    conv_lhs => rw [← hsum]
    rw [Matrix.det_updateRow_sum, smul_eq_mul]
  have hswap : ∀ k', k + 1 ≤ k' →
      aux_decl_564 r (π * swap a aux_sym_2730) k' = (aux_decl_564 r π k').submatrix (swap a aux_sym_2730) id := by
    intro k' hk'
    ext b j
    simp only [aux_decl_564, Matrix.submatrix_apply, Matrix.of_apply, Perm.mul_apply, id]
    by_cases hb : b.val < k'
    · have aux_sym_8090 : (swap a aux_sym_2730 b).val < k' := by
        rcases eq_or_ne b a with h1 | h1
        · rw [h1, swap_apply_left]; omega
        rcases eq_or_ne b aux_sym_2730 with h2 | h2
        · rw [h2, swap_apply_right]; omega
        · rw [swap_apply_of_ne_of_ne h1 h2]; exact hb
      simp [hb, aux_sym_8090]
    · have h1 : b ≠ a := by rintro rfl; omega
      have h2 : b ≠ aux_sym_2730 := by rintro rfl; omega
      rw [swap_apply_of_ne_of_ne h1 h2]
  have hsub : aux_decl_564 r (π * swap a aux_sym_2730) k = (M.updateRow a x).submatrix (swap a aux_sym_2730) id := by
    ext b j
    simp only [aux_decl_564, Matrix.submatrix_apply, Matrix.of_apply, Perm.mul_apply, id, Matrix.updateRow_apply]
    rcases eq_or_ne b aux_sym_2730 with rfl | h_step_2843
    · simp [h_step_3248, hx]
    rcases eq_or_ne b a with rfl | hba
    · have hbv : b.val < k := by
        have : b.val ≠ k := fun e => h_step_2843 (Fin.ext (e.trans h_step_3248.symm))
        omega
      simp [hbv, hM, aux_decl_564, Ne.symm h_step_2843, h_step_3248]
    · have hbv : b.val ≠ k := fun e => h_step_2843 (Fin.ext (e.trans h_step_3248.symm))
      rw [swap_apply_of_ne_of_ne hba h_step_2843]
      simp only [hba, ite_false, hM, aux_decl_564, Matrix.of_apply]
      by_cases hb : b.val < k
      · simp [hb, show b.val < k + 1 by omega]
      · simp [hb, show ¬ b.val < k + 1 by omega]
  refine ⟨π * swap a aux_sym_2730, fun k' hk' => ?_⟩
  rcases eq_or_lt_of_le hk' with rfl | hlt
  · rw [hsub]
    exact det_ne_zero_of_matrix_lem _ (by rw [aux_sym_6395]; exact mul_ne_zero hca aux_sym_7333)
  · rw [hswap k' hlt]
    exact det_ne_zero_of_matrix_lem _ (h k' hlt)

theorem det_ne_zero_of_matrix_lem_19 (r : Fin s → Fin s → K) (hr : (Matrix.of r).det ≠ 0) :
    ∃ π : Perm (Fin s), ∀ k, (aux_decl_564 r π k).det ≠ 0 := by
  have key : ∀ m ≤ s, ∃ π : Perm (Fin s), ∀ k', s - m ≤ k' → (aux_decl_564 r π k').det ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, fun k' hk' => ?_⟩
      have hr' : aux_decl_564 r 1 k' = Matrix.of r := by
        ext b j
        have := b.isLt
        simp [aux_decl_564, show b.val < k' by omega]
      rw [hr']
      exact hr
    | succ m ih =>
      intro hm
      obtain ⟨π, hπ⟩ := ih (by omega)
      exact det_ne_zero_lem_4 r π (k := s - (m + 1)) (by omega) fun k' hk' => hπ k' (by omega)
  obtain ⟨π, hπ⟩ := key s le_rfl
  exact ⟨π, fun k => hπ k (by omega)⟩

end Pivot

section Frames
variable {s : ℕ} {aux_sym_4990 : Type}

def optionDef_109 (k : ℕ) (β : Fin s → Option aux_sym_4990) : Fin s → Option aux_sym_4990 := fun i => if i.val < k then β i else none

def finsetOptionDef_4 (β : Fin s → Option aux_sym_4990) : ℕ :=
  (Finset.univ.filter fun i => (β i).isSome).sup fun i => i.val + 1

def finsetOptionDef_9 (hs : 0 < s) (β : Fin s → Option aux_sym_4990) : Fin s :=
  ⟨finsetOptionDef_4 β - 1, by
    have : finsetOptionDef_4 β ≤ s := Finset.sup_le fun i _ => i.isLt
    omega⟩

theorem eq_of_option_lem_76 {β : Fin s → Option aux_sym_4990} {i : Fin s} (h : finsetOptionDef_4 β ≤ i.val) : β i = none := by
  by_contra aux_sym_8036
  have : i.val + 1 ≤ finsetOptionDef_4 β :=
    Finset.le_sup (f := fun i : Fin s => i.val + 1)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 aux_sym_8036⟩)
  omega

theorem ne_of_option_lem (hs : 0 < s) {β : Fin s → Option aux_sym_4990} (h : ∃ i, β i ≠ none) :
    β (finsetOptionDef_9 hs β) ≠ none := by
  obtain ⟨i, hi⟩ := h
  have aux_sym_8036 : (Finset.univ.filter fun i => (β i).isSome).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 hi⟩⟩
  obtain ⟨j, hj, hjs⟩ := Finset.exists_mem_eq_sup _ aux_sym_8036 fun i : Fin s => i.val + 1
  have hlj : finsetOptionDef_9 hs β = j := Fin.ext (by simp [finsetOptionDef_9, finsetOptionDef_4, hjs])
  rw [hlj]
  exact Option.isSome_iff_ne_none.1 (Finset.mem_filter.1 hj).2

theorem eq_of_option_lem_43 (hs : 0 < s) (β : Fin s → Option aux_sym_4990) (k : ℕ) :
    optionDef_109 k (Function.update β (finsetOptionDef_9 hs β) none) = optionDef_109 (min k (finsetOptionDef_9 hs β).val) β := by
  funext i
  simp only [optionDef_109]
  by_cases hi : i = finsetOptionDef_9 hs β
  · subst hi
    simp
  rw [Function.update_of_ne hi]
  have aux_sym_6589 : i.val ≠ (finsetOptionDef_9 hs β).val := fun e => hi (Fin.ext e)
  have hp : (finsetOptionDef_9 hs β).val = finsetOptionDef_4 β - 1 := rfl
  by_cases hlt : i.val < (finsetOptionDef_9 hs β).val
  · by_cases hk : i.val < k
    · simp [hk, show i.val < min k (finsetOptionDef_9 hs β).val by omega]
    · simp [hk, show ¬ i.val < min k (finsetOptionDef_9 hs β).val by omega]
  · have hnone : β i = none := eq_of_option_lem_76 (by omega)
    simp [hnone, show ¬ i.val < min k (finsetOptionDef_9 hs β).val by omega]

theorem eq_of_option_lem_47 {k : ℕ} (hk : s ≤ k) (β : Fin s → Option aux_sym_4990) : optionDef_109 k β = β := by
  funext i
  simp [optionDef_109, show i.val < k by have := i.isLt; omega]

variable {K : intermediateFieldDef_17 s}

theorem eq_of_option_lem_31 (v : aux_sym_4990 → K) (β : Fin s → Option aux_sym_4990) (p : Fin s) :
    optionDef_16 v (Function.update β p none) = Function.update (optionDef_16 v β) p (mvpolyAlgHomDef_19 K p) := by
  funext i
  by_cases hi : i = p
  · subst hi
    simp [optionDef_16]
  · simp [optionDef_16, Function.update_of_ne hi]

theorem det_eq_lem_65 (𝒟 : AuxNs2465 K) (v : aux_sym_4990 → K) : 𝒟.det (optionDef_16 v fun _ => none) = 1 := by
  have h : (Matrix.of fun a i => 𝒟.D i (optionDef_16 v (fun _ : Fin s => (none : Option aux_sym_4990)) a)) = 1 := by
    ext a i
    simp [optionDef_16, 𝒟.coord, Matrix.one_apply, eq_comm]
  unfold AuxNs2465.det
  rw [h, Matrix.det_one]

theorem aux_lem_11498 {X b : ℕ} (hX : 2 ≤ X) (hb : 1 ≤ b) (i : Fin s) : aux_sym_907 X b (mvpolyAlgHomDef_19 K i) := by
  have h_step_55049 : ∀ r : ℝ, 1 ≤ r → (1 : ℝ) ≤ X * r := fun r hr => by
    have : (2 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hcoe : ((ringHomDef (MvPolynomial.X i) : auxDef_9537 s) : auxDef_5737 s) =
      algebraMap (localizationDef_13 s) (auxDef_5737 s) (algebraMap (mvpolyDef_89 s) (localizationDef_13 s) (MvPolynomial.X i)) := by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  refine ⟨ringHomDef (MvPolynomial.X i), 1, ?_, ?_, ?_, ?_, one_ne_zero, ?_⟩
  · rw [hcoe]
    exact K.algebraMap_mem _
  · simp
  · intro χ r hr hχ
    calc ‖χ (ringHomDef (MvPolynomial.X i))‖ ≤ r := hχ i
      _ ≤ X * r := by
        have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
        nlinarith [mul_nonneg (sub_nonneg.2 hX2) (sub_nonneg.2 hr)]
      _ ≤ (X * r) ^ b := le_self_pow₀ (h_step_55049 r hr) (by omega)
  · intro χ r hr _
    rw [map_one, norm_one]
    exact one_le_pow₀ (h_step_55049 r hr)
  · rw [hcoe, OneMemClass.coe_one, mul_one]
    rfl

end Frames

theorem mvpoly_matrix_of_derivation_lem (hC : AuxNs159) {F : Type} [Field F] {s : ℕ} (D : Fin s → Derivation ℤ F F)
    (u : Fin s → F) (t : F) (p : Fin s) (P : MvPolynomial (Option (Fin s)) ℤ)
    (hP : aeval (fun o => o.elim t u) P = 0) :
    (Matrix.of fun a i => D i (Function.update u p t a)).det * aeval (fun o => o.elim t u) (pderiv none P) =
      -(aeval (fun o => o.elim t u) (pderiv (some p) P) * (Matrix.of fun a i => D i (u a)).det) := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin s) (Fin s) F, M = Matrix.of fun a i => D i (u a) := ⟨_, rfl⟩
  have aux_sym_10077 : aeval (fun o => o.elim t u) (pderiv none P) • (fun i => D i t) =
      ∑ a, (-aeval (fun o => o.elim t u) (pderiv (some a) P)) • M a := by
    funext i
    have h := hC F (Option (Fin s)) (D i) (fun o => o.elim t u) P
    rw [hP, map_zero, Fintype.sum_option] at h
    simp only [Option.elim_none, Option.elim_some] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hM, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    linear_combination -h
  have h_step_28212 : (Matrix.of fun a i => D i (Function.update u p t a)) = M.updateRow p (fun i => D i t) := by
    ext a i
    by_cases ha : a = p
    · subst ha
      simp [Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply, ha, hM]
  have hsum := Matrix.det_updateRow_sum M p fun a => -aeval (fun o => o.elim t u) (pderiv (some a) P)
  rw [h_step_28212, ← hM, mul_comm (Matrix.det _), ← Matrix.det_updateRow_smul, aux_sym_10077, hsum, smul_eq_mul]
  ring

theorem aux_lem_23843 (G : ℕ → ℕ) (hC : AuxNs159) (hE : mvpolyOptionDef_21 G) : AuxNs4274 G := by
  classical
  intro X b s aux_sym_4990 _ _ Θ 𝒟 v hX hs aux_sym_8090 hΘ aux_sym_8921 aux_sym_6589
  have hb1 : 1 ≤ b := by omega
  set S : Finset (Fin s → Option aux_sym_4990) :=
    Finset.univ.filter fun β => ∀ k, 𝒟.det (optionDef_16 v (optionDef_109 k β)) ≠ 0 with hS
  have hmem : ∀ β, β ∈ S ↔ ∀ k, 𝒟.det (optionDef_16 v (optionDef_109 k β)) ≠ 0 := fun β => by simp [hS]
  have h_step_51307 : (fun _ => none) ∈ S := (hmem _).2 fun k => by
    have h0 : optionDef_109 k (fun _ : Fin s => (none : Option aux_sym_4990)) = fun _ => none := by
      funext i
      simp [optionDef_109]
    rw [h0, det_eq_lem_65]
    exact one_ne_zero
  have h_step_55802 : ∀ β ∈ S, Function.update β (finsetOptionDef_9 hs β) none ∈ S := fun β hβ => (hmem _).2 fun k => by
    rw [eq_of_option_lem_43]
    exact (hmem β).1 hβ _
  have h_step_15639 : ∀ β ∈ S, 𝒟.det (optionDef_16 v β) ≠ 0 := fun β hβ => by
    have h := (hmem β).1 hβ s
    rwa [eq_of_option_lem_47 le_rfl] at h
  let root : S := ⟨fun _ => none, h_step_51307⟩
  let pos : S → Fin s := fun β => finsetOptionDef_9 hs β.1
  let par : S → S := fun β => ⟨Function.update β.1 (finsetOptionDef_9 hs β.1) none, h_step_55802 β.1 β.2⟩
  have h_step_43002 : ∀ (β : S) (o : Option (Fin s)), aux_sym_907 X b (o.elim (mvpolyAlgHomDef_19 _ (pos β)) (optionDef_16 v β.1)) := by
    intro β o
    rcases o with _ | i
    · exact aux_lem_11498 hX hb1 _
    · show aux_sym_907 X b (optionDef_16 v β.1 i)
      unfold optionDef_16
      rcases β.1 i with _ | σ
      · exact aux_lem_11498 hX hb1 _
      · exact aux_sym_6589 σ
  have hrel : ∀ β : S, ∃ P : MvPolynomial (Option (Fin s)) ℤ, aux_sym_270 X (G b) P ∧ (β ≠ root →
      aeval (fun o => o.elim (mvpolyAlgHomDef_19 _ (pos β)) (optionDef_16 v β.1)) P = 0 ∧
      aeval (fun o => o.elim (mvpolyAlgHomDef_19 _ (pos β)) (optionDef_16 v β.1)) (pderiv none P) ≠ 0 ∧
      aeval (fun o => o.elim (mvpolyAlgHomDef_19 _ (pos β)) (optionDef_16 v β.1)) (pderiv (some (pos β)) P) ≠ 0) := by
    intro β
    by_cases hβ : β = root
    · exact ⟨0, by simp [aux_sym_270, mvpolyCoeffSumDef_18], fun h => absurd hβ h⟩
    · have aux_sym_10764 : 𝒟.det (Function.update (optionDef_16 v β.1) (pos β) (mvpolyAlgHomDef_19 _ (pos β))) ≠ 0 := by
        rw [← eq_of_option_lem_31]
        exact h_step_15639 _ (par β).2
      obtain ⟨P, hPs, hP0, h_step_43576, hPp⟩ := hE X b s Θ 𝒟 (fun o => o.elim (mvpolyAlgHomDef_19 _ (pos β)) (optionDef_16 v β.1))
        (pos β) hX aux_sym_8090 hΘ aux_sym_8921 (h_step_43002 β) (h_step_15639 _ β.2) aux_sym_10764
      exact ⟨P, hPs, fun _ => ⟨hP0, h_step_43576, hPp⟩⟩
  choose P hPs h_step_34635 using hrel
  refine ⟨S, root, par, pos, P, rfl, fun β => ⟨h_step_15639 _ β.2, hPs β⟩, fun β hβ => ?_, fun H hH => ?_⟩
  · obtain ⟨hP0, h_step_43576, hPp⟩ := h_step_34635 β hβ
    have aux_sym_8036 : ∃ i, β.1 i ≠ none := by
      by_contra aux_sym_3246
      push Not at aux_sym_3246
      exact hβ (Subtype.ext (funext aux_sym_3246))
    refine ⟨ne_of_option_lem hs aux_sym_8036, rfl, hP0, h_step_43576, hPp, ?_⟩
    have h := mvpoly_matrix_of_derivation_lem hC 𝒟.D (optionDef_16 v β.1) (mvpolyAlgHomDef_19 _ (pos β)) (pos β) (P β) hP0
    rw [← eq_of_option_lem_31] at h
    exact h
  · obtain ⟨π, hπ⟩ := det_ne_zero_of_matrix_lem_19 (fun a i => 𝒟.D i (v (H a))) hH
    refine ⟨π, (hmem _).2 fun k => ?_⟩
    have hm : (Matrix.of fun a i => 𝒟.D i (optionDef_16 v (optionDef_109 k fun a => some (H (π a))) a)) =
        aux_decl_564 (fun a i => 𝒟.D i (v (H a))) π k := by
      ext a i
      by_cases ha : a.val < k
      · simp [aux_decl_564, optionDef_109, optionDef_16, ha]
      · simp [aux_decl_564, optionDef_109, optionDef_16, ha, 𝒟.coord, Pi.single_apply]
    unfold AuxNs2465.det
    rw [hm]
    exact hπ k

theorem aux_lem_31889 : auxDef_675 := by
  rintro hC ⟨G₀, hG₀⟩
  exact ⟨G₀, fun G hG hle => aux_lem_23843 G hC (hG₀ G hG hle)⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472
