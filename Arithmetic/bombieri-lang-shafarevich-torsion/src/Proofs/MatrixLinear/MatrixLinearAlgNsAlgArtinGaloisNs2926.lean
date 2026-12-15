import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.MatrixLinearAlgNs
open Matrix
open Fintype (card)

def ArtinGaloisNs2926 (R : Type) [Ring R] : Prop := ∀ (δ : ℕ) (x y : R), 0 < δ → δ • x = δ • y → x = y

theorem matrix_linear_eq_lem_4244 : ArtinGaloisNs2926 ℝ := fun δ x y hδ h => by
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hδ.ne') h

theorem matrix_lt_lem_92 (IsConvexMeasureExistsPred82 : IsPolynomialRingsExistsPred32) : ArtinGaloisNs2926 CoreArithmeticNs2548 := fun δ x y hδ h => by
  refine sub_eq_zero.mp (IsConvexMeasureExistsPred82.2.1 δ _ (by exact_mod_cast hδ.ne') ?_)
  rw [smul_sub, natCast_zsmul, natCast_zsmul, h, sub_self]

section alg
variable {κ ι : Type} {R : Type} [Ring R]

theorem matrix_eq_lem_404 (hR : ArtinGaloisNs2926 R) {X Y : Matrix κ ι R} {δ : ℕ} (hδ : 0 < δ) (h : δ • X = δ • Y) : X = Y := by
  ext i j; exact hR δ _ _ hδ (by simpa using congrFun (congrFun h i) j)

theorem matrix_eq_lem_2614 (δ : ℕ) (a : Matrix κ ι ℤ) : IsAbsPropPred2 R (δ • a) = δ • IsAbsPropPred2 R a := by ext; simp

theorem matrix_eq_zero_lem_264 [DecidableEq ι] : IsAbsPropPred2 R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, one_apply]

theorem matrix_eq_lem_1454 (a : Matrix κ ι ℤ) : IsAbsPropPred2 R aᵀ = (IsAbsPropPred2 R a)ᵀ := rfl

theorem matrix_linear_eq_of_matrix_lem_20 [Fintype κ] [DecidableEq ι] {a : Matrix ι κ ℤ} {T : Matrix κ ι ℤ} {δ : ℕ} (h : a * T = δ • 1) :
    IsAbsPropPred2 R a * IsAbsPropPred2 R T = δ • 1 := by rw [← matrix_eq_lem_372, h, matrix_eq_lem_2614, matrix_eq_zero_lem_264]

variable [Fintype ι] [Fintype κ]

theorem matrix_linear_eq_of_matrix_lem_1172 (hR : ArtinGaloisNs2926 R) {A : Matrix κ ι R} {A' : Matrix ι κ R} {J : Matrix ι ι R} {J' : Matrix κ κ R}
    {δ : ℕ} (hδ : 0 < δ) [DecidableEq ι] [DecidableEq κ] (h1 : A' * A = δ • 1) (h2 : A * A' = δ • 1)
    (hc : A * J = J' * A) : A' * J' = J * A' := by
  refine matrix_eq_lem_404 hR hδ ?_
  calc δ • (A' * J') = A' * J' * (A * A') := by rw [h2, Matrix.mul_smul, Matrix.mul_one]
    _ = A' * (A * J) * A' := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = δ • (J * A') := by rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

theorem matrix_linear_eq_of_matrix_lem_108 (hR : ArtinGaloisNs2926 R) {A : Matrix κ ι R} {A' : Matrix ι κ R} {J : Matrix ι ι R} {J' : Matrix κ κ R}
    {δ : ℕ} (hδ : 0 < δ) [DecidableEq ι] [DecidableEq κ] (h1 : A' * A = δ • 1) (hc : A * J = J' * A) (matrix_eq_zero_lem_168 : J' * J' = -1) :
    J * J = -1 := by
  refine matrix_eq_lem_404 hR hδ ?_
  calc δ • (J * J) = A' * (A * J) * J := by
        rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
    _ = A' * (J' * J') * A := by
        rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, hc]; simp only [Matrix.mul_assoc]
    _ = δ • (-1) := by rw [matrix_eq_zero_lem_168, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, h1, smul_neg]

theorem matrix_linear_eq_of_matrix_lem {μ : Type} [Fintype μ] {A : Matrix κ ι R} {B : Matrix ι μ R} {J₁ : Matrix μ μ R}
    {J : Matrix ι ι R} {J' : Matrix κ κ R} (hB : B * J₁ = J * B) (hA : A * J = J' * A) :
    A * B * J₁ = J' * (A * B) := by
  rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

end alg

section int
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem det_ne_zero_of_matrix_lem_30 {A B : Matrix ι ι ℤ} {δ : ℕ} (hδ : 0 < δ) (h : A * B = δ • 1) : B * A = δ • 1 := by
  have hd : A.det ≠ 0 := by
    intro h0
    have := congrArg det h
    rw [det_mul, h0, zero_mul, ← Nat.cast_smul_eq_nsmul ℤ, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (by exact_mod_cast hδ.ne') this.symm
  have e1 : A.det • (B * A) = A.det • (δ • (1 : Matrix ι ι ℤ)) := by
    calc A.det • (B * A) = (A.adjugate * A) * (B * A) := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = A.adjugate * (A * B) * A := by simp only [Matrix.mul_assoc]
      _ = A.det • (δ • (1 : Matrix ι ι ℤ)) := by
          rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, adjugate_mul, smul_comm]
  ext i j
  exact mul_left_cancel₀ hd (by simpa only [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun e1 i) j)

theorem matrix_linear_eq_of_matrix_lem_342 (hc : card ι = card κ) {T : Matrix κ ι ℤ} {a : Matrix ι κ ℤ} {δ : ℕ} (hδ : 0 < δ)
    (h : a * T = δ • 1) : T * a = δ • 1 := by
  let e := Fintype.equivOfCardEq hc
  have h1 : a.submatrix id e * T.submatrix e id = δ • 1 := by
    rw [submatrix_mul_equiv, h, submatrix_id_id]
  have h2 := det_ne_zero_of_matrix_lem_30 hδ h1
  rw [← submatrix_mul T a e id e Function.bijective_id] at h2
  ext i j
  have := congrFun (congrFun h2 (e.symm i)) (e.symm j)
  simpa [one_apply] using this

end int

section blocks
variable {ι κ : Type}

theorem core_arithmetic_eq_of_matrix_lem_800 {R : Type} [Ring R] (A : Matrix ι ι ℤ) (D : Matrix κ κ ℤ) :
    IsAbsPropPred2 R (fromBlocks A 0 0 D) = fromBlocks (IsAbsPropPred2 R A) 0 0 (IsAbsPropPred2 R D) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp

theorem matrix_linear_prop_of_matrix_lem_64 [Fintype ι] [Fintype κ] {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hD.1) fun x hx => ?_
  have key : star x ⬝ᵥ (fromBlocks A 0 0 D *ᵥ x) = star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
      star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
    simp [dotProduct, Fintype.sum_sum_type, fromBlocks_mulVec]
  rw [key]
  by_cases ha : x ∘ Sum.inl = 0
  · have hb : x ∘ Sum.inr ≠ 0 := fun hb => hx (by
      funext i; rcases i with i | i
      exacts [congrFun ha i, congrFun hb i])
    rw [ha]; simpa using hD.dotProduct_mulVec_pos hb
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos ha) (hD.posSemidef.dotProduct_mulVec_nonneg _)

end blocks

section sys
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem core_arithmetic_iff_of_matrix_lem_10 {L : WittSubspaceNs1120 Γ ι} {L' : WittSubspaceNs1120 Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ IsAbsPropPred2 ℝ a * L.j = L'.j * IsAbsPropPred2 ℝ a ∧ ∀ s ∈ Δ, IsAbsPropPred2 CoreArithmeticNs2548 a * L.ρ s = L'.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 a :=
  Iff.rfl

theorem matrix_linear_eq_lem_5980 (L : WittSubspaceNs1120 Γ ι) (L' : WittSubspaceNs1120 Γ κ) : (L.core_arithmetic_prop_lem_8 L').j = fromBlocks L.j 0 0 L'.j := rfl
theorem matrix_linear_eq_lem_2518 (L : WittSubspaceNs1120 Γ ι) (L' : WittSubspaceNs1120 Γ κ) (s : Γ) : (L.core_arithmetic_prop_lem_8 L').ρ s = fromBlocks (L.ρ s) 0 0 (L'.ρ s) := rfl

theorem IsAbsExistsPred10 (IsConvexMeasureExistsPred82 : IsPolynomialRingsExistsPred32) (L : WittSubspaceNs1120 Γ ι) (L' : WittSubspaceNs1120 Γ κ) (Δ : Subgroup Γ) : IsSaturated (Hom L L' Δ) := by
  unfold IsSaturated
  intro m a hm ha
  rw [core_arithmetic_iff_of_matrix_lem_10] at ha ⊢
  simp only [matrix_eq_lem_2614, Matrix.smul_mul, Matrix.mul_smul] at ha
  exact ⟨matrix_eq_lem_404 matrix_linear_eq_lem_4244 hm ha.1, fun s hs => matrix_eq_lem_404 (matrix_lt_lem_92 IsConvexMeasureExistsPred82) hm (ha.2 s hs)⟩

theorem matrix_eq_lem_2480 (L : WittSubspaceNs1120 Γ ι) : CoreArithmeticNs2436 L L := by
  unfold CoreArithmeticNs2436 AbelianHeightsNs216
  exact ⟨rfl, 1, core_arithmetic_iff_of_matrix_lem_10.2 ⟨by rw [matrix_eq_zero_lem_264, Matrix.one_mul, Matrix.mul_one],
    fun s _ => by rw [matrix_eq_zero_lem_264, Matrix.one_mul, Matrix.mul_one]⟩, 1, one_pos, 1, by simp⟩

theorem matrix_linear_eq_lem_8994 (IsConvexMeasureExistsPred82 : IsPolynomialRingsExistsPred32) {L : WittSubspaceNs1120 Γ ι} {L' : WittSubspaceNs1120 Γ κ} (h : CoreArithmeticNs2436 L L') : CoreArithmeticNs2436 L' L := by
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  have hb := matrix_linear_eq_of_matrix_lem_342 hc hδ ha
  rw [core_arithmetic_iff_of_matrix_lem_10] at hT
  unfold CoreArithmeticNs2436 AbelianHeightsNs216
  exact ⟨hc.symm, a, core_arithmetic_iff_of_matrix_lem_10.2 ⟨matrix_linear_eq_of_matrix_lem_1172 matrix_linear_eq_lem_4244 hδ (matrix_linear_eq_of_matrix_lem_20 ha) (matrix_linear_eq_of_matrix_lem_20 hb) hT.1,
    fun s _ => matrix_linear_eq_of_matrix_lem_1172 (matrix_lt_lem_92 IsConvexMeasureExistsPred82) hδ (matrix_linear_eq_of_matrix_lem_20 ha) (matrix_linear_eq_of_matrix_lem_20 hb) (hT.2 s (Subgroup.mem_top s))⟩,
    δ, hδ, T, hb⟩

theorem matrix_linear_eq_lem_10886 {L₁ L : WittSubspaceNs1120 Γ ι} {L' : WittSubspaceNs1120 Γ κ} (h₁ : CoreArithmeticNs2436 L₁ L) (h : CoreArithmeticNs2436 L L') : CoreArithmeticNs2436 L₁ L' := by
  obtain ⟨_, T₁, hT₁, δ₁, hδ₁, a₁, ha₁⟩ := h₁
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  rw [core_arithmetic_iff_of_matrix_lem_10] at hT₁ hT
  unfold CoreArithmeticNs2436 AbelianHeightsNs216
  refine ⟨hc, T * T₁, core_arithmetic_iff_of_matrix_lem_10.2 ⟨?_, fun s hs => ?_⟩, δ * δ₁, Nat.mul_pos hδ hδ₁, a₁ * a, ?_⟩
  · rw [matrix_eq_lem_372]; exact matrix_linear_eq_of_matrix_lem hT₁.1 hT.1
  · rw [matrix_eq_lem_372]; exact matrix_linear_eq_of_matrix_lem (hT₁.2 s hs) (hT.2 s hs)
  · calc a₁ * a * (T * T₁) = a₁ * (a * T) * T₁ := by simp only [Matrix.mul_assoc]
      _ = (δ * δ₁) • 1 := by
        rw [ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ha₁, mul_smul]

theorem matrix_linear_prop_lem_916 {L : WittSubspaceNs1120 Γ ι} {L' : WittSubspaceNs1120 Γ κ} (h : CoreArithmeticNs2436 L L') (χ : Γ → CoreArithmeticNs2548) (hp : MatrixLinearNs2040 χ L') :
    MatrixLinearNs2040 χ L := by
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  obtain ⟨E', hj, ⟨val_fld_2826, val_fld_1674⟩, val_fld_2138⟩ := hp
  rw [core_arithmetic_iff_of_matrix_lem_10] at hT
  unfold MatrixLinearNs2040 MatrixLinearNs92 IsMatrixMatrixEqPred
  refine ⟨Tᵀ * E' * T, matrix_linear_eq_of_matrix_lem_108 matrix_linear_eq_lem_4244 hδ (matrix_linear_eq_of_matrix_lem_20 ha) hT.1 hj, ⟨?_, ?_⟩, fun s => ?_⟩
  · simp [transpose_mul, val_fld_2826, Matrix.mul_assoc]
  · have hj2 : L.jᵀ * (IsAbsPropPred2 ℝ T)ᵀ = (IsAbsPropPred2 ℝ T)ᵀ * L'.jᵀ := by
      rw [← transpose_mul, ← transpose_mul, hT.1]
    have e : L.jᵀ * IsAbsPropPred2 ℝ (Tᵀ * E' * T) = (IsAbsPropPred2 ℝ T)ᴴ * (L'.jᵀ * IsAbsPropPred2 ℝ E') * IsAbsPropPred2 ℝ T := by
      calc L.jᵀ * IsAbsPropPred2 ℝ (Tᵀ * E' * T) = L.jᵀ * (IsAbsPropPred2 ℝ T)ᵀ * IsAbsPropPred2 ℝ E' * IsAbsPropPred2 ℝ T := by
            rw [matrix_eq_lem_372, matrix_eq_lem_372, matrix_eq_lem_1454]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hj2, conjTranspose_eq_transpose_of_trivial]; simp only [Matrix.mul_assoc]
    have inj : Function.Injective (IsAbsPropPred2 ℝ T).mulVec := by
      intro v w hvw
      have := congrArg (IsAbsPropPred2 ℝ a *ᵥ ·) hvw
      simp only [mulVec_mulVec, matrix_linear_eq_of_matrix_lem_20 ha, smul_mulVec, one_mulVec] at this
      exact funext fun i => matrix_linear_eq_lem_4244 δ _ _ hδ (by simpa using congrFun this i)
    rw [e]; exact val_fld_1674.conjTranspose_mul_mul_same inj
  · have h1 := hT.2 s (Subgroup.mem_top s)
    have h2 : (L.ρ s)ᵀ * (IsAbsPropPred2 CoreArithmeticNs2548 T)ᵀ = (IsAbsPropPred2 CoreArithmeticNs2548 T)ᵀ * (L'.ρ s)ᵀ := by
      rw [← transpose_mul, ← transpose_mul, h1]
    calc (L.ρ s)ᵀ * IsAbsPropPred2 CoreArithmeticNs2548 (Tᵀ * E' * T) * L.ρ s
        = (L.ρ s)ᵀ * (IsAbsPropPred2 CoreArithmeticNs2548 T)ᵀ * IsAbsPropPred2 CoreArithmeticNs2548 E' * (IsAbsPropPred2 CoreArithmeticNs2548 T * L.ρ s) := by
          rw [matrix_eq_lem_372, matrix_eq_lem_372, matrix_eq_lem_1454]; simp only [Matrix.mul_assoc]
      _ = (IsAbsPropPred2 CoreArithmeticNs2548 T)ᵀ * ((L'.ρ s)ᵀ * IsAbsPropPred2 CoreArithmeticNs2548 E' * L'.ρ s) * IsAbsPropPred2 CoreArithmeticNs2548 T := by
          rw [h2, h1]; simp only [Matrix.mul_assoc]
      _ = χ s • IsAbsPropPred2 CoreArithmeticNs2548 (Tᵀ * E' * T) := by
          rw [val_fld_2138 s, Matrix.mul_smul, Matrix.smul_mul, matrix_eq_lem_372, matrix_eq_lem_372, matrix_eq_lem_1454]

theorem matrix_linear_prop_lem_944 {L L₁ : WittSubspaceNs1120 Γ ι} {L' L₁' : WittSubspaceNs1120 Γ κ} (h : CoreArithmeticNs2436 L₁ L) (h' : CoreArithmeticNs2436 L₁' L') :
    CoreArithmeticNs2436 (L₁.core_arithmetic_prop_lem_8 L₁') (L.core_arithmetic_prop_lem_8 L') := by
  obtain ⟨_, T, hT, δ, hδ, a, ha⟩ := h
  obtain ⟨_, T', hT', δ', prop_fld_1140, a', ha'⟩ := h'
  rw [core_arithmetic_iff_of_matrix_lem_10] at hT hT'
  unfold CoreArithmeticNs2436 AbelianHeightsNs216
  refine ⟨rfl, fromBlocks T 0 0 T', core_arithmetic_iff_of_matrix_lem_10.2 ⟨?_, fun s hs => ?_⟩, δ * δ', Nat.mul_pos hδ prop_fld_1140,
    fromBlocks (δ' • a) 0 0 (δ • a'), ?_⟩
  · rw [core_arithmetic_eq_of_matrix_lem_800, matrix_linear_eq_lem_5980, matrix_linear_eq_lem_5980, fromBlocks_multiply, fromBlocks_multiply]; simp [hT.1, hT'.1]
  · rw [core_arithmetic_eq_of_matrix_lem_800, matrix_linear_eq_lem_2518, matrix_linear_eq_lem_2518, fromBlocks_multiply, fromBlocks_multiply]; simp [hT.2 s hs, hT'.2 s hs]
  · have e1 : δ' • a * T = (δ * δ') • (1 : Matrix ι ι ℤ) := by
      rw [Matrix.smul_mul, ha, smul_smul, Nat.mul_comm]
    have e2 : δ • a' * T' = (δ * δ') • (1 : Matrix κ κ ℤ) := by rw [Matrix.smul_mul, ha', smul_smul]
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, e1, e2]
    rw [← fromBlocks_one, fromBlocks_smul]; simp only [smul_zero]

theorem matrix_linear_prop_of_matrix_lem_56 {L : WittSubspaceNs1120 Γ ι} {L' : WittSubspaceNs1120 Γ κ} (χ : Γ → CoreArithmeticNs2548) (E : Matrix ι ι ℤ) (E' : Matrix κ κ ℤ)
    (h : MatrixLinearNs92 χ L E) (h' : MatrixLinearNs92 χ L' E') : MatrixLinearNs92 χ (L.core_arithmetic_prop_lem_8 L') (fromBlocks E 0 0 E') := by
  obtain ⟨hj, ⟨val_fld_2826, val_fld_1674⟩, val_fld_2138⟩ := h
  obtain ⟨hj', ⟨h_step_hyp_9682, h_step_hyp_42688⟩, h_step_hyp_50888⟩ := h'
  unfold MatrixLinearNs92 IsMatrixMatrixEqPred
  refine ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [matrix_linear_eq_lem_5980, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp [hj, hj']
  · rw [fromBlocks_transpose, val_fld_2826, h_step_hyp_9682, fromBlocks_neg]; simp
  · have e : (fromBlocks L.j 0 0 L'.j)ᵀ * (fromBlocks E 0 0 E').map (Int.cast : ℤ → ℝ) =
        fromBlocks (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) 0 0 (L'.jᵀ * E'.map (Int.cast : ℤ → ℝ)) := by
      rw [fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply]; simp
    rw [matrix_linear_eq_lem_5980, e]; exact matrix_linear_prop_of_matrix_lem_64 val_fld_1674 h_step_hyp_42688
  · rw [matrix_linear_eq_lem_2518, core_arithmetic_eq_of_matrix_lem_800, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
    simp [val_fld_2138 s, h_step_hyp_50888 s]

end sys
end TorsionPoints.P.MatrixLinearAlgNs

open TorsionPoints.P.MatrixLinearAlgNs in
theorem TorsionPoints.P.matrix_linear_eq_lem_9348 (h_step_hyp_13196 : TorsionPoints.IsPolynomialRingsExistsPred32) : TorsionPoints.AbelianHeightsNs446 := by
  unfold TorsionPoints.AbelianHeightsNs446 TorsionPoints.CoreArithmeticNs6
  intro Γ ι κ _ _ _ _ _ L L'
  exact ⟨fun Δ => IsAbsExistsPred10 h_step_hyp_13196 L L' Δ, matrix_eq_lem_2480 L,
    fun h => ⟨matrix_linear_eq_lem_8994 h_step_hyp_13196 h, fun L₁ h₁ => matrix_linear_eq_lem_10886 h₁ h, fun χ hp => matrix_linear_prop_lem_916 h χ hp⟩,
    fun L₁ L₁' h₁ h₁' => matrix_linear_prop_lem_944 h₁ h₁', fun χ E E' hE h_exp_le_hyp_114 => matrix_linear_prop_of_matrix_lem_56 χ E E' hE h_exp_le_hyp_114⟩
