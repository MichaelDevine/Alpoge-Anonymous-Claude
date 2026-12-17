import Proofs.Matrix.MatrixTraceFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.MatrixDetNs51
open Matrix
open Fintype (card)

def aux_sym_10149 (R : Type) [Ring R] : Prop := ∀ (δ : ℕ) (x y : R), 0 < δ → δ • x = δ • y → x = y

theorem aux_lem_10050 : aux_sym_10149 ℝ := fun δ x y hδ h => by
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hδ.ne') h

theorem aux_lem_17761 (aux_sym_5944 : aux_sym_655) : aux_sym_10149 aux_sym_6885 := fun δ x y hδ h => by
  refine sub_eq_zero.mp (aux_sym_5944.2.1 δ _ (by exact_mod_cast hδ.ne') ?_)
  rw [smul_sub, natCast_zsmul, natCast_zsmul, h, sub_self]

section alg
variable {κ ι : Type} {R : Type} [Ring R]

theorem eq_of_matrix_lem_132 (hR : aux_sym_10149 R) {X Y : Matrix κ ι R} {δ : ℕ} (hδ : 0 < δ) (h : δ • X = δ • Y) : X = Y := by
  ext i j; exact hR δ _ _ hδ (by simpa using congrFun (congrFun h i) j)

theorem eq_of_matrix_lem_811 (δ : ℕ) (a : Matrix κ ι ℤ) : aux_sym_364 R (δ • a) = δ • aux_sym_364 R a := by ext; simp

theorem aux_eq_lem_14325 [DecidableEq ι] : aux_sym_364 R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, one_apply]

theorem eq_of_matrix_lem_433 (a : Matrix κ ι ℤ) : aux_sym_364 R aᵀ = (aux_sym_364 R a)ᵀ := rfl

theorem eq_of_matrix_lem_15 [Fintype κ] [DecidableEq ι] {a : Matrix ι κ ℤ} {T : Matrix κ ι ℤ} {δ : ℕ} (h : a * T = δ • 1) :
    aux_sym_364 R a * aux_sym_364 R T = δ • 1 := by rw [← aux_sym_1428, h, eq_of_matrix_lem_811, aux_eq_lem_14325]

variable [Fintype ι] [Fintype κ]

theorem eq_of_matrix_lem_775 (hR : aux_sym_10149 R) {A : Matrix κ ι R} {A' : Matrix ι κ R} {J : Matrix ι ι R} {J' : Matrix κ κ R}
    {δ : ℕ} (hδ : 0 < δ) [DecidableEq ι] [DecidableEq κ] (h1 : A' * A = δ • 1) (h2 : A * A' = δ • 1)
    (hc : A * J = J' * A) : A' * J' = J * A' := by
  refine eq_of_matrix_lem_132 hR hδ ?_
  calc δ • (A' * J') = A' * J' * (A * A') := by rw [h2, Matrix.mul_smul, Matrix.mul_one]
    _ = A' * (A * J) * A' := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = δ • (J * A') := by rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

theorem eq_of_matrix_lem_75 (hR : aux_sym_10149 R) {A : Matrix κ ι R} {A' : Matrix ι κ R} {J : Matrix ι ι R} {J' : Matrix κ κ R}
    {δ : ℕ} (hδ : 0 < δ) [DecidableEq ι] [DecidableEq κ] (h1 : A' * A = δ • 1) (hc : A * J = J' * A) (aux_sym_5952 : J' * J' = -1) :
    J * J = -1 := by
  refine eq_of_matrix_lem_132 hR hδ ?_
  calc δ • (J * J) = A' * (A * J) * J := by
        rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
    _ = A' * (J' * J') * A := by
        rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, hc]; simp only [Matrix.mul_assoc]
    _ = δ • (-1) := by rw [aux_sym_5952, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, h1, smul_neg]

theorem aux_lem_7 {μ : Type} [Fintype μ] {A : Matrix κ ι R} {B : Matrix ι μ R} {J₁ : Matrix μ μ R}
    {J : Matrix ι ι R} {J' : Matrix κ κ R} (hB : B * J₁ = J * B) (hA : A * J = J' * A) :
    A * B * J₁ = J' * (A * B) := by
  rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

end alg

section int
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem aux_sym_6298 {A B : Matrix ι ι ℤ} {δ : ℕ} (hδ : 0 < δ) (h : A * B = δ • 1) : B * A = δ • 1 := by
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

theorem eq_of_matrix_card_lem_2 (hc : card ι = card κ) {T : Matrix κ ι ℤ} {a : Matrix ι κ ℤ} {δ : ℕ} (hδ : 0 < δ)
    (h : a * T = δ • 1) : T * a = δ • 1 := by
  let e := Fintype.equivOfCardEq hc
  have h1 : a.submatrix id e * T.submatrix e id = δ • 1 := by
    rw [submatrix_mul_equiv, h, submatrix_id_id]
  have h2 := aux_sym_6298 hδ h1
  rw [← submatrix_mul T a e id e Function.bijective_id] at h2
  ext i j
  have := congrFun (congrFun h2 (e.symm i)) (e.symm j)
  simpa [one_apply] using this

end int

section blocks
variable {ι κ : Type}

theorem eq_of_matrix_lem_853 {R : Type} [Ring R] (A : Matrix ι ι ℤ) (D : Matrix κ κ ℤ) :
    aux_sym_364 R (fromBlocks A 0 0 D) = fromBlocks (aux_sym_364 R A) 0 0 (aux_sym_364 R D) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp

theorem of_matrix_lem_103 [Fintype ι] [Fintype κ] {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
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

theorem iff_of_matrix_lem_15 {L : aux_sym_10109 Γ ι} {L' : aux_sym_10109 Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ aux_sym_364 ℝ a * L.j = L'.j * aux_sym_364 ℝ a ∧ ∀ s ∈ Δ, aux_sym_364 aux_sym_6885 a * L.ρ s = L'.ρ s * aux_sym_364 aux_sym_6885 a :=
  Iff.rfl

theorem aux_eq_lem_7008 (L : aux_sym_10109 Γ ι) (L' : aux_sym_10109 Γ κ) : (L.aux_sym_39 L').j = fromBlocks L.j 0 0 L'.j := rfl
theorem aux_eq_lem_3122 (L : aux_sym_10109 Γ ι) (L' : aux_sym_10109 Γ κ) (s : Γ) : (L.aux_sym_39 L').ρ s = fromBlocks (L.ρ s) 0 0 (L'.ρ s) := rfl

theorem aux_decl_279 (aux_sym_5944 : aux_sym_655) (L : aux_sym_10109 Γ ι) (L' : aux_sym_10109 Γ κ) (Δ : Subgroup Γ) : aux_sym_305 (Hom L L' Δ) := by
  unfold aux_sym_305
  intro m a hm ha
  rw [iff_of_matrix_lem_15] at ha ⊢
  simp only [eq_of_matrix_lem_811, Matrix.smul_mul, Matrix.mul_smul] at ha
  exact ⟨eq_of_matrix_lem_132 aux_lem_10050 hm ha.1, fun s hs => eq_of_matrix_lem_132 (aux_lem_17761 aux_sym_5944) hm (ha.2 s hs)⟩

theorem aux_lem_27290 (L : aux_sym_10109 Γ ι) : AuxNs4167 L L := by
  unfold AuxNs4167 AuxNs2553
  exact ⟨rfl, 1, iff_of_matrix_lem_15.2 ⟨by rw [aux_eq_lem_14325, Matrix.one_mul, Matrix.mul_one],
    fun s _ => by rw [aux_eq_lem_14325, Matrix.one_mul, Matrix.mul_one]⟩, 1, one_pos, 1, by simp⟩

theorem aux_lem_21171 (aux_sym_5944 : aux_sym_655) {L : aux_sym_10109 Γ ι} {L' : aux_sym_10109 Γ κ} (h : AuxNs4167 L L') : AuxNs4167 L' L := by
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  have hb := eq_of_matrix_card_lem_2 hc hδ ha
  rw [iff_of_matrix_lem_15] at hT
  unfold AuxNs4167 AuxNs2553
  exact ⟨hc.symm, a, iff_of_matrix_lem_15.2 ⟨eq_of_matrix_lem_775 aux_lem_10050 hδ (eq_of_matrix_lem_15 ha) (eq_of_matrix_lem_15 hb) hT.1,
    fun s _ => eq_of_matrix_lem_775 (aux_lem_17761 aux_sym_5944) hδ (eq_of_matrix_lem_15 ha) (eq_of_matrix_lem_15 hb) (hT.2 s (Subgroup.mem_top s))⟩,
    δ, hδ, T, hb⟩

theorem aux_lem_25726 {L₁ L : aux_sym_10109 Γ ι} {L' : aux_sym_10109 Γ κ} (h₁ : AuxNs4167 L₁ L) (h : AuxNs4167 L L') : AuxNs4167 L₁ L' := by
  obtain ⟨_, T₁, hT₁, δ₁, hδ₁, a₁, ha₁⟩ := h₁
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  rw [iff_of_matrix_lem_15] at hT₁ hT
  unfold AuxNs4167 AuxNs2553
  refine ⟨hc, T * T₁, iff_of_matrix_lem_15.2 ⟨?_, fun s hs => ?_⟩, δ * δ₁, Nat.mul_pos hδ hδ₁, a₁ * a, ?_⟩
  · rw [aux_sym_1428]; exact aux_lem_7 hT₁.1 hT.1
  · rw [aux_sym_1428]; exact aux_lem_7 (hT₁.2 s hs) (hT.2 s hs)
  · calc a₁ * a * (T * T₁) = a₁ * (a * T) * T₁ := by simp only [Matrix.mul_assoc]
      _ = (δ * δ₁) • 1 := by
        rw [ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ha₁, mul_smul]

theorem aux_lem_12825 {L : aux_sym_10109 Γ ι} {L' : aux_sym_10109 Γ κ} (h : AuxNs4167 L L') (χ : Γ → aux_sym_6885) (hp : aux_sym_7951 χ L') :
    aux_sym_7951 χ L := by
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  obtain ⟨E', hj, ⟨aux_sym_4735, aux_sym_2947⟩, aux_sym_3652⟩ := hp
  rw [iff_of_matrix_lem_15] at hT
  unfold aux_sym_7951 AuxNs262 auxDef_65
  refine ⟨Tᵀ * E' * T, eq_of_matrix_lem_75 aux_lem_10050 hδ (eq_of_matrix_lem_15 ha) hT.1 hj, ⟨?_, ?_⟩, fun s => ?_⟩
  · simp [transpose_mul, aux_sym_4735, Matrix.mul_assoc]
  · have hj2 : L.jᵀ * (aux_sym_364 ℝ T)ᵀ = (aux_sym_364 ℝ T)ᵀ * L'.jᵀ := by
      rw [← transpose_mul, ← transpose_mul, hT.1]
    have e : L.jᵀ * aux_sym_364 ℝ (Tᵀ * E' * T) = (aux_sym_364 ℝ T)ᴴ * (L'.jᵀ * aux_sym_364 ℝ E') * aux_sym_364 ℝ T := by
      calc L.jᵀ * aux_sym_364 ℝ (Tᵀ * E' * T) = L.jᵀ * (aux_sym_364 ℝ T)ᵀ * aux_sym_364 ℝ E' * aux_sym_364 ℝ T := by
            rw [aux_sym_1428, aux_sym_1428, eq_of_matrix_lem_433]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hj2, conjTranspose_eq_transpose_of_trivial]; simp only [Matrix.mul_assoc]
    have inj : Function.Injective (aux_sym_364 ℝ T).mulVec := by
      intro v w hvw
      have := congrArg (aux_sym_364 ℝ a *ᵥ ·) hvw
      simp only [mulVec_mulVec, eq_of_matrix_lem_15 ha, smul_mulVec, one_mulVec] at this
      exact funext fun i => aux_lem_10050 δ _ _ hδ (by simpa using congrFun this i)
    rw [e]; exact aux_sym_2947.conjTranspose_mul_mul_same inj
  · have h1 := hT.2 s (Subgroup.mem_top s)
    have h2 : (L.ρ s)ᵀ * (aux_sym_364 aux_sym_6885 T)ᵀ = (aux_sym_364 aux_sym_6885 T)ᵀ * (L'.ρ s)ᵀ := by
      rw [← transpose_mul, ← transpose_mul, h1]
    calc (L.ρ s)ᵀ * aux_sym_364 aux_sym_6885 (Tᵀ * E' * T) * L.ρ s
        = (L.ρ s)ᵀ * (aux_sym_364 aux_sym_6885 T)ᵀ * aux_sym_364 aux_sym_6885 E' * (aux_sym_364 aux_sym_6885 T * L.ρ s) := by
          rw [aux_sym_1428, aux_sym_1428, eq_of_matrix_lem_433]; simp only [Matrix.mul_assoc]
      _ = (aux_sym_364 aux_sym_6885 T)ᵀ * ((L'.ρ s)ᵀ * aux_sym_364 aux_sym_6885 E' * L'.ρ s) * aux_sym_364 aux_sym_6885 T := by
          rw [h2, h1]; simp only [Matrix.mul_assoc]
      _ = χ s • aux_sym_364 aux_sym_6885 (Tᵀ * E' * T) := by
          rw [aux_sym_3652 s, Matrix.mul_smul, Matrix.smul_mul, aux_sym_1428, aux_sym_1428, eq_of_matrix_lem_433]

theorem aux_lem_13170 {L L₁ : aux_sym_10109 Γ ι} {L' L₁' : aux_sym_10109 Γ κ} (h : AuxNs4167 L₁ L) (h' : AuxNs4167 L₁' L') :
    AuxNs4167 (L₁.aux_sym_39 L₁') (L.aux_sym_39 L') := by
  obtain ⟨_, T, hT, δ, hδ, a, ha⟩ := h
  obtain ⟨_, T', hT', δ', aux_sym_5513, a', ha'⟩ := h'
  rw [iff_of_matrix_lem_15] at hT hT'
  unfold AuxNs4167 AuxNs2553
  refine ⟨rfl, fromBlocks T 0 0 T', iff_of_matrix_lem_15.2 ⟨?_, fun s hs => ?_⟩, δ * δ', Nat.mul_pos hδ aux_sym_5513,
    fromBlocks (δ' • a) 0 0 (δ • a'), ?_⟩
  · rw [eq_of_matrix_lem_853, aux_eq_lem_7008, aux_eq_lem_7008, fromBlocks_multiply, fromBlocks_multiply]; simp [hT.1, hT'.1]
  · rw [eq_of_matrix_lem_853, aux_eq_lem_3122, aux_eq_lem_3122, fromBlocks_multiply, fromBlocks_multiply]; simp [hT.2 s hs, hT'.2 s hs]
  · have e1 : δ' • a * T = (δ * δ') • (1 : Matrix ι ι ℤ) := by
      rw [Matrix.smul_mul, ha, smul_smul, Nat.mul_comm]
    have e2 : δ • a' * T' = (δ * δ') • (1 : Matrix κ κ ℤ) := by rw [Matrix.smul_mul, ha', smul_smul]
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, e1, e2]
    rw [← fromBlocks_one, fromBlocks_smul]; simp only [smul_zero]

theorem of_matrix_lem_97 {L : aux_sym_10109 Γ ι} {L' : aux_sym_10109 Γ κ} (χ : Γ → aux_sym_6885) (E : Matrix ι ι ℤ) (E' : Matrix κ κ ℤ)
    (h : AuxNs262 χ L E) (h' : AuxNs262 χ L' E') : AuxNs262 χ (L.aux_sym_39 L') (fromBlocks E 0 0 E') := by
  obtain ⟨hj, ⟨aux_sym_4735, aux_sym_2947⟩, aux_sym_3652⟩ := h
  obtain ⟨hj', ⟨h_step_8508, h_step_37692⟩, h_step_45055⟩ := h'
  unfold AuxNs262 auxDef_65
  refine ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [aux_eq_lem_7008, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp [hj, hj']
  · rw [fromBlocks_transpose, aux_sym_4735, h_step_8508, fromBlocks_neg]; simp
  · have e : (fromBlocks L.j 0 0 L'.j)ᵀ * (fromBlocks E 0 0 E').map (Int.cast : ℤ → ℝ) =
        fromBlocks (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) 0 0 (L'.jᵀ * E'.map (Int.cast : ℤ → ℝ)) := by
      rw [fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply]; simp
    rw [aux_eq_lem_7008, e]; exact of_matrix_lem_103 aux_sym_2947 h_step_37692
  · rw [aux_eq_lem_3122, eq_of_matrix_lem_853, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
    simp [aux_sym_3652 s, h_step_45055 s]

end sys
end aux_sym_9716.P.MatrixDetNs51

open aux_sym_9716.P.MatrixDetNs51 in
theorem aux_sym_9716.P.aux_sym_7347 (h_step_11640 : aux_sym_9716.aux_sym_655) : aux_sym_9716.aux_sym_8266 := by
  unfold aux_sym_9716.aux_sym_8266 aux_sym_9716.AuxNs21
  intro Γ ι κ _ _ _ _ _ L L'
  exact ⟨fun Δ => aux_decl_279 h_step_11640 L L' Δ, aux_lem_27290 L,
    fun h => ⟨aux_lem_21171 h_step_11640 h, fun L₁ h₁ => aux_lem_25726 h₁ h, fun χ hp => aux_lem_12825 h χ hp⟩,
    fun L₁ L₁' h₁ h₁' => aux_lem_13170 h₁ h₁', fun χ E E' hE h_step_42058 => of_matrix_lem_97 χ E E' hE h_step_42058⟩
