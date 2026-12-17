module
public import Proofs.Matrix.MatrixDetSubmonoid
public import Proofs.Matrix.MatrixDetComplexEq33

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private lemma zmod_iff_of_matrix_lem {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (γ : Matrix ι ι ℤ) : AuxNs5772 n γ ↔ γ.map (Int.cast : ℤ → ZMod n) = 1 := by
  constructor
  · intro h
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 (h i j)
    rw [Matrix.sub_apply, Int.cast_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this]
    by_cases hij : i = j <;> simp [one_apply, hij]
  · intro h i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1
    have := congrFun (congrFun h i) j
    rw [Matrix.map_apply] at this
    rw [Matrix.sub_apply, Int.cast_sub, this]
    by_cases hij : i = j <;> simp [one_apply, hij]

private lemma of_matrix_lem_119 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {γ δ : Matrix ι ι ℤ} (hγ : AuxNs5772 n γ) (hδ : AuxNs5772 n δ) :
    AuxNs5772 n (γ * δ) := by
  rw [zmod_iff_of_matrix_lem] at hγ hδ ⊢
  have := Matrix.map_mul (f := Int.castRingHom (ZMod n)) (L := γ) (M := δ)
  simp only [Int.coe_castRingHom] at this
  rw [this, hγ, hδ, Matrix.one_mul]

private lemma of_matrix_lem_187 {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hA : AuxNs5772 2 A) (hB : ∀ i j, (2 : ℤ) ∣ B i j) (hC : ∀ i j, (2 : ℤ) ∣ C i j)
    (hD : AuxNs5772 2 D) : AuxNs5772 2 (fromBlocks A B C D) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa [one_apply] using hA i j
  · simpa [one_apply] using hB i j
  · simpa [one_apply] using hC i j
  · simpa [one_apply] using hD i j

private lemma eq_of_matrix_lem_859 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma eq_of_matrix_complex_lem_132 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma eq_of_matrix_complex_lem_223 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma eq_of_matrix_det_lem_34 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hu : IsUnit (matrixComplexDef_27 γ₂ τ).det) :
    matrixComplexDef_27 (γ₁ * γ₂) τ = matrixComplexDef_27 γ₁ (matrixComplexDef_3 γ₂ τ) * matrixComplexDef_27 γ₂ τ := by
  have aux_sym_5060 : (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) =
      γ₁.map (Int.cast : ℤ → ℂ) * γ₂.map (Int.cast : ℤ → ℂ) := by
    simpa using Matrix.map_mul (f := Int.castRingHom ℂ) (L := γ₁) (M := γ₂)
  set G₁ := γ₁.map (Int.cast : ℤ → ℂ) with hG₁
  set G₂ := γ₂.map (Int.cast : ℤ → ℂ) with hG₂
  set τ₂ := matrixComplexDef_3 γ₂ τ with hτ₂
  set Q₂ := matrixComplexDef_27 γ₂ τ with hQ₂
  have h1 : τ₂ * Q₂ = G₂.toBlocks₁₁ * τ + G₂.toBlocks₁₂ := by
    rw [hτ₂, matrixComplexDef_3, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have h_step_4199 : matrixComplexDef_27 γ₁ τ₂ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
  have h_step_51679 : Q₂ = G₂.toBlocks₂₁ * τ + G₂.toBlocks₂₂ := rfl
  have h2 : (G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂) * Q₂ =
      G₁.toBlocks₂₁ * (τ₂ * Q₂) + G₁.toBlocks₂₂ * Q₂ := by noncomm_ring
  rw [matrixComplexDef_27, aux_sym_5060, eq_of_matrix_complex_lem_132, eq_of_matrix_complex_lem_223, h_step_4199, h2, h1, h_step_51679]
  noncomm_ring

private def aux_sym_1583 (a : ZMod 4) : ℂ := if a = 1 then 1 else -1

private lemma det_zmod_eq_of_matrix_lem_2 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    matrixDetZmodDef γ = aux_sym_1583 ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) := rfl

private lemma eq_of_zmod_lem_333 {a b : ZMod 4} (ha : a = 1 ∨ a = 3) (hb : b = 1 ∨ b = 3) :
    aux_sym_1583 (a * b) = aux_sym_1583 a * aux_sym_1583 b := by
  have e : (3 : ZMod 4) * 3 = 1 := by decide
  have n : (3 : ZMod 4) ≠ 1 := by decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [aux_sym_1583, e, n]

private lemma of_matrix_lem_90 {n : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : AuxNs5772 n γ) : AuxNs5772 n γ.toBlocks₂₂ := fun i j => by
  simpa [toBlocks₂₂, one_apply] using h (Sum.inr i) (Sum.inr j)

private lemma det_zmod_eq_of_matrix_lem {n : ℕ} {D : Matrix (Fin g) (Fin g) ℤ}
    (h : AuxNs5772 n D) : ((D.det : ℤ) : ZMod n) = 1 := by
  rw [zmod_iff_of_matrix_lem] at h
  have := RingHom.map_det (Int.castRingHom (ZMod n)) D
  simp only [Int.coe_castRingHom, RingHom.mapMatrix_apply] at this
  rw [this, h, det_one]

private lemma det_zmod_eq_of_matrix_lem_4 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : AuxNs5772 2 γ) :
    ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 1 ∨ ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 3 := by
  have h2 := det_zmod_eq_of_matrix_lem (of_matrix_lem_90 h)
  have h2' : γ.toBlocks₂₂.det % 2 = 1 := by
    have := (ZMod.intCast_eq_intCast_iff' (γ.toBlocks₂₂.det) 1 2).1 (by simpa using h2)
    simpa using this
  have h4 : γ.toBlocks₂₂.det % 4 = 1 ∨ γ.toBlocks₂₂.det % 4 = 3 := by omega
  rw [← ZMod.intCast_mod (γ.toBlocks₂₂.det) 4]
  have aux_sym_755 : ((4 : ℕ) : ℤ) = 4 := rfl
  rcases h4 with h4 | h4 <;> rw [aux_sym_755, h4] <;> simp

private lemma of_matrix_lem_378 {M N : Matrix (Fin g) (Fin g) ℤ} (hM : ∀ i j, (2 : ℤ) ∣ M i j)
    (hN : ∀ i j, (2 : ℤ) ∣ N i j) (i j : Fin g) : (4 : ℤ) ∣ (M * N) i j := by
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => by
    have := mul_dvd_mul (hM i k) (hN k j)
    norm_num at this
    exact this

private lemma eq_of_matrix_lem_886 {γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : AuxNs5772 2 γ) (hδ : AuxNs5772 2 δ) :
    matrixDetZmodDef (γ * δ) = matrixDetZmodDef γ * matrixDetZmodDef δ := by
  have hC : ∀ i j, (2 : ℤ) ∣ γ.toBlocks₂₁ i j := fun i j => by
    simpa [toBlocks₂₁, one_apply] using hγ (Sum.inr i) (Sum.inl j)
  have hB : ∀ i j, (2 : ℤ) ∣ δ.toBlocks₁₂ i j := fun i j => by
    simpa [toBlocks₁₂, one_apply] using hδ (Sum.inl i) (Sum.inr j)
  have aux_sym_6647 : (γ.toBlocks₂₁ * δ.toBlocks₁₂).map (Int.cast : ℤ → ZMod 4) = 0 := by
    ext i j
    rw [Matrix.map_apply, Matrix.zero_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by exact_mod_cast of_matrix_lem_378 hC hB i j)
  have hmul : ∀ M N : Matrix (Fin g) (Fin g) ℤ,
      (M * N).map (Int.cast : ℤ → ZMod 4) =
        M.map (Int.cast : ℤ → ZMod 4) * N.map (Int.cast : ℤ → ZMod 4) := fun M N => by
    simpa using Matrix.map_mul (f := Int.castRingHom (ZMod 4)) (L := M) (M := N)
  have aux_sym_6395 : ∀ M : Matrix (Fin g) (Fin g) ℤ,
      ((M.det : ℤ) : ZMod 4) = (M.map (Int.cast : ℤ → ZMod 4)).det := fun M => by
    simpa using RingHom.map_det (Int.castRingHom (ZMod 4)) M
  have key : (((γ * δ).toBlocks₂₂.det : ℤ) : ZMod 4) =
      ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) * ((δ.toBlocks₂₂.det : ℤ) : ZMod 4) := by
    rw [aux_sym_6395, aux_sym_6395, aux_sym_6395, eq_of_matrix_lem_859, Matrix.map_add _ Int.cast_add, aux_sym_6647, zero_add, hmul, det_mul]
  rw [det_zmod_eq_of_matrix_lem_2, det_zmod_eq_of_matrix_lem_2, det_zmod_eq_of_matrix_lem_2, key,
    eq_of_zmod_lem_333 (det_zmod_eq_of_matrix_lem_4 hγ) (det_zmod_eq_of_matrix_lem_4 hδ)]

private lemma eq_of_matrix_lem_47 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : AuxNs5772 4 γ) : matrixDetZmodDef γ = 1 := by
  rw [det_zmod_eq_of_matrix_lem_2, det_zmod_eq_of_matrix_lem (of_matrix_lem_90 h)]
  simp [aux_sym_1583]

private lemma of_matrix_lem_219 {n m : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hnm : n ∣ m) (h : AuxNs5772 m γ) : AuxNs5772 n γ := fun i j =>
  dvd_trans (Int.natCast_dvd_natCast.2 hnm) (h i j)

private lemma of_matrix_det_lem_60 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (h : AuxNs5772 2 U) : AuxNs5772 2 (U⁻¹)ᵀ := by
  rw [zmod_iff_of_matrix_lem] at h ⊢
  have hm := Matrix.map_mul (f := Int.castRingHom (ZMod 2)) (L := U) (M := U⁻¹)
  rw [mul_nonsing_inv _ hU] at hm
  have hm' : (U⁻¹).map (Int.cast : ℤ → ZMod 2) = 1 := by
    have h' : U.map (Int.castRingHom (ZMod 2)) = 1 := by simpa using h
    rw [h', Matrix.one_mul] at hm
    simpa using hm.symm
  rw [Matrix.transpose_map, hm', transpose_one]

private lemma mem_of_matrix_lem_10 {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : AuxNs3018 δ) : δ ∈ symplecticGroup (Fin g) ℤ ∧ AuxNs5772 2 δ := by
  have h1 : AuxNs5772 2 (1 : Matrix (Fin g) (Fin g) ℤ) := fun i j => by simp
  have h0 : ∀ i j, (2 : ℤ) ∣ (0 : Matrix (Fin g) (Fin g) ℤ) i j := fun i j => by simp
  have h2 : ∀ (B : Matrix (Fin g) (Fin g) ℤ) i j, (2 : ℤ) ∣ (2 • B) i j := fun B i j => by
    simp [Matrix.smul_apply]
  rcases h with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨U, hU, aux_sym_3777, rfl⟩
  · exact ⟨SymplecticGroup.fromBlocks_mem_iff.2
      ⟨by simp, by simp [hB.eq, (Commute.ofNat_right B 2).eq], by simp⟩,
      of_matrix_lem_187 h1 (h2 B) h0 h1⟩
  · exact ⟨SymplecticGroup.fromBlocks_mem_iff.2
      ⟨by simp [hB.eq, (Commute.ofNat_right B 2).eq], by simp, by simp⟩,
      of_matrix_lem_187 h1 h0 (h2 B) h1⟩
  · have hinv : U * U⁻¹ = 1 := mul_nonsing_inv _ hU
    exact ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
      rw [← transpose_mul, mul_eq_one_comm.1 hinv]; simp⟩,
      of_matrix_lem_187 aux_sym_3777 h0 h0 (of_matrix_det_lem_60 hU aux_sym_3777)⟩

private lemma matrix_det_eq_lem_45 (hT : matrixDetComplexDef_29)
    (hL : matrixDetComplexDef_9) (hU : matrixDetComplexDef_45)
    {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h : AuxNs3018 δ) :
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ ∧ ∃ s : ℂ, matrixComplexExpDef_5 δ τ s ∧
      s ^ 2 = matrixDetZmodDef δ * (matrixComplexDef_27 δ τ).det := by
  rcases h with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨U, aux_sym_6395, aux_sym_3777, rfl⟩
  · obtain ⟨τ, hτ, s, hs, aux_sym_6589⟩ := hT g B hB
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [aux_sym_6589, det_zmod_eq_of_matrix_lem_2, toBlocks_fromBlocks₂₂, det_one]
    simp [aux_sym_1583]
  · obtain ⟨τ, hτ, s, hs, aux_sym_6589⟩ := hL g B hB
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [aux_sym_6589, det_zmod_eq_of_matrix_lem_2, toBlocks_fromBlocks₂₂, det_one]
    simp [aux_sym_1583]
  · obtain ⟨τ, hτ, s, hs, aux_sym_6589⟩ := hU g U aux_sym_6395 aux_sym_3777
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [aux_sym_6589, det_zmod_eq_of_matrix_lem_2, toBlocks_fromBlocks₂₂, det_transpose]
    have hm : U.det * (U⁻¹).det = 1 := by rw [← det_mul, mul_nonsing_inv _ aux_sym_6395, det_one]
    congr 1
    rcases Int.isUnit_iff.1 aux_sym_6395 with h1 | h1
    · have : (U⁻¹).det = 1 := by rw [h1] at hm; omega
      rw [this, h1]
      simp [aux_sym_1583]
    · have : (U⁻¹).det = -1 := by rw [h1] at hm; omega
      have n : (-1 : ZMod 4) ≠ 1 := by decide
      rw [this, h1]
      simp [aux_sym_1583, n]

private lemma matrix_complex_lem_41 (g : ℕ) : AuxNs1421 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

theorem aux_lem_30629 : auxDef_12634 := by
  intro hC h_step_46992 h_step_17875 hT hL hU g
  have h_step_11806 : ∀ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, AuxNs3018 δ →
      ∀ τ, AuxNs1421 τ → ∀ s, matrixComplexExpDef_5 δ τ s →
        s ^ 2 = matrixDetZmodDef δ * (matrixComplexDef_27 δ τ).det := by
    intro δ hδ τ hτ s hs
    obtain ⟨aux_sym_2720, h2⟩ := mem_of_matrix_lem_10 hδ
    obtain ⟨c, hc⟩ := hC g δ aux_sym_2720 h2
    obtain ⟨τ₀, h_step_13602, s₀, hs₀, aux_sym_6589⟩ := matrix_det_eq_lem_45 hT hL hU hδ
    have h_step_5008 : (matrixComplexDef_27 δ τ₀).det ≠ 0 :=
      (aux_lem_33507 g δ aux_sym_2720 τ₀ h_step_13602).1.ne_zero
    have hc0 : c = matrixDetZmodDef δ := by
      have h := hc τ₀ h_step_13602 s₀ hs₀
      rw [aux_sym_6589] at h
      exact (mul_right_cancel₀ h_step_5008 h).symm
    rw [hc τ hτ s hs, hc0]
  have key : ∀ δ ∈ Submonoid.closure {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ |
      AuxNs3018 δ}, δ ∈ symplecticGroup (Fin g) ℤ ∧ AuxNs5772 2 δ ∧
        ∀ τ, AuxNs1421 τ → ∀ s, matrixComplexExpDef_5 δ τ s →
          s ^ 2 = matrixDetZmodDef δ * (matrixComplexDef_27 δ τ).det := by
    intro δ hδ
    induction hδ using Submonoid.closure_induction_left with
    | one =>
      have h1 : AuxNs3018 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
        Or.inl ⟨0, Matrix.isSymm_zero, by simp [fromBlocks_one]⟩
      exact ⟨(mem_of_matrix_lem_10 h1).1, (mem_of_matrix_lem_10 h1).2, h_step_11806 1 h1⟩
    | mul_left x hx y hy ih =>
      obtain ⟨h_step_8799, hy2, h_step_49566⟩ := ih
      obtain ⟨h_step_26369, hx2⟩ := mem_of_matrix_lem_10 hx
      have hxy : x * y ∈ symplecticGroup (Fin g) ℤ := mul_mem h_step_26369 h_step_8799
      have hxy2 : AuxNs5772 2 (x * y) := of_matrix_lem_119 hx2 hy2
      refine ⟨hxy, hxy2, fun τ hτ s hs => ?_⟩
      obtain ⟨h_step_31066, h_step_22319, -⟩ := aux_lem_33507 g y h_step_8799 τ hτ
      have h_step_241 : IsUnit (matrixComplexDef_27 y τ).det := h_step_31066
      have hyS : AuxNs1421 (matrixComplexDef_3 y τ) := h_step_22319
      obtain ⟨s₂, -, hs₂⟩ := complex_ne_zero_of_matrix_lem_7 h_step_8799 hy2 hτ
      obtain ⟨s₁, -, hs₁⟩ := complex_ne_zero_of_matrix_lem_7 h_step_26369 hx2 hyS
      have h12 := h_step_46992 g x y h_step_26369 h_step_8799 τ hτ s₁ s₂ hs₁ hs₂
      obtain ⟨c, hc⟩ := hC g (x * y) hxy hxy2
      have hss : s ^ 2 = (s₁ * s₂) ^ 2 := by rw [hc τ hτ s hs, hc τ hτ _ h12]
      rw [hss, mul_pow, h_step_11806 x hx _ hyS s₁ hs₁, h_step_49566 τ hτ s₂ hs₂, eq_of_matrix_det_lem_34 x y τ h_step_241,
        det_mul, eq_of_matrix_lem_886 hx2 hy2]
      ring
  refine ⟨4, by norm_num, fun γ hγ h4 => ?_⟩
  have h2 : AuxNs5772 2 γ := of_matrix_lem_219 (by norm_num) h4
  obtain ⟨-, -, hQ⟩ := key γ (h_step_17875 g γ hγ h2)
  have hτ := matrix_complex_lem_41 g
  obtain ⟨s, -, hs⟩ := complex_ne_zero_of_matrix_lem_7 hγ h2 hτ
  refine ⟨_, hτ, s, hs, ?_⟩
  rw [hQ _ hτ s hs, eq_of_matrix_lem_47 h4, one_mul]

end aux_sym_5167.aux_sym_6953

