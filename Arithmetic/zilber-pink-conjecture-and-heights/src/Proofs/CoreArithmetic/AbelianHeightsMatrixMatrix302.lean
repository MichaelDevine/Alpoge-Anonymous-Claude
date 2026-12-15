module
public import Proofs.MatrixLinear.AbelianHeightsMatrixExistsPred124

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix

variable {g M : ℕ}

def matrixMatrixDef_302 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks γ.toBlocks₂₂ (-γ.toBlocks₂₁) (-γ.toBlocks₁₂) γ.toBlocks₁₁

def matrixDef_914 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j)
    fun j => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j

def IsCoreArithmeticLtPred28 (c : CoreArithmeticNs3768 g M) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => ((c.1 j : ℕ) : ℤ)) fun j => ((c.2 j : ℕ) : ℤ)

def IsCoreArithmeticLePred188 (hM : 0 < M) (x : ℤ) : Fin M :=
  ⟨(x % M).toNat, by
    have := Int.emod_lt_of_pos x (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

def IsMatrixLtPred4 (hM : 0 < M) (v : Fin g ⊕ Fin g → ℤ) : CoreArithmeticNs3768 g M :=
  (fun j => IsCoreArithmeticLePred188 hM (v (Sum.inl j)), fun j => IsCoreArithmeticLePred188 hM (v (Sum.inr j)))

def matrixDef_72 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hM : 0 < M)
    (c : CoreArithmeticNs3768 g M) : CoreArithmeticNs3768 g M :=
  IsMatrixLtPred4 hM
    (matrixMatrixDef_302 γ *ᵥ IsCoreArithmeticLtPred28 c + ((M / 2 : ℕ) : ℤ) • matrixDef_914 γ)

theorem core_arithmetic_lt_lem_208 (hM : 0 < M) (x : ℤ) : (((IsCoreArithmeticLePred188 hM x : Fin M) : ℕ) : ℤ) = x % M := by
  simp only [IsCoreArithmeticLePred188]
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (by exact_mod_cast hM.ne'))

theorem core_arithmetic_eq_lem_5662 (hM : 0 < M) (v : Fin g ⊕ Fin g → ℤ) :
    IsCoreArithmeticLtPred28 (IsMatrixLtPred4 hM v) = fun i => v i % M := by
  funext i
  rcases i with j | j <;>
    simp only [IsCoreArithmeticLtPred28, IsMatrixLtPred4, Sum.elim_inl, Sum.elim_inr,
      core_arithmetic_lt_lem_208]

theorem core_arithmetic_le_lem_2712 (c : CoreArithmeticNs3768 g M) (i : Fin g ⊕ Fin g) :
    0 ≤ IsCoreArithmeticLtPred28 c i ∧ IsCoreArithmeticLtPred28 c i < M := by
  rcases i with j | j <;> simp only [IsCoreArithmeticLtPred28, Sum.elim_inl, Sum.elim_inr] <;>
    exact ⟨by positivity, by exact_mod_cast Fin.isLt _⟩

theorem inj_prop_lem_176 :
    Function.Injective (IsCoreArithmeticLtPred28 : CoreArithmeticNs3768 g M → Fin g ⊕ Fin g → ℤ) := by
  intro c₁ c₂ h
  refine Prod.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
  · have := congrFun h (Sum.inl j)
    simp only [IsCoreArithmeticLtPred28, Sum.elim_inl] at this
    exact_mod_cast this
  · have := congrFun h (Sum.inr j)
    simp only [IsCoreArithmeticLtPred28, Sum.elim_inr] at this
    exact_mod_cast this

theorem core_arithmetic_eq_of_matrix_lem_252 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    matrixMatrixDef_302 γ = -(J (Fin g) ℤ * γ * J (Fin g) ℤ) := by
  conv_rhs => rw [← fromBlocks_toBlocks γ]
  simp [matrixMatrixDef_302, J, fromBlocks_multiply, fromBlocks_neg]

theorem core_arithmetic_eq_of_matrix_lem_854 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) : matrixMatrixDef_302 γ * γᵀ = 1 := by
  have h := SymplecticGroup.mem_iff.mp hγ
  calc matrixMatrixDef_302 γ * γᵀ = -(J (Fin g) ℤ * (γ * J (Fin g) ℤ * γᵀ)) := by
        simp only [core_arithmetic_eq_of_matrix_lem_252, Matrix.neg_mul, Matrix.mul_assoc]
    _ = 1 := by rw [h, J_squared, neg_neg]

theorem core_arithmetic_eq_of_matrix_lem_20 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) : γᵀ * matrixMatrixDef_302 γ = 1 :=
  mul_eq_one_comm.mp (core_arithmetic_eq_of_matrix_lem_854 hγ)

private theorem core_arithmetic_prop_of_matrix_lem_46 {ι : Type*} [Fintype ι] {m : ℤ} (N : Matrix ι ι ℤ)
    {v w : ι → ℤ} (h : ∀ i, v i ≡ w i [ZMOD m]) (i : ι) :
    (N *ᵥ v) i ≡ (N *ᵥ w) i [ZMOD m] := by
  rw [Int.modEq_iff_dvd]
  simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (h j)) _

private theorem core_arithmetic_prop_of_matrix_lem_136 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {m : ℤ} {v w : Fin g ⊕ Fin g → ℤ}
    (h : ∀ i, (matrixMatrixDef_302 γ *ᵥ v) i ≡ (matrixMatrixDef_302 γ *ᵥ w) i [ZMOD m])
    (i : Fin g ⊕ Fin g) : v i ≡ w i [ZMOD m] := by
  have := core_arithmetic_prop_of_matrix_lem_46 γᵀ h i
  rwa [mulVec_mulVec, mulVec_mulVec, core_arithmetic_eq_of_matrix_lem_20 hγ, one_mulVec,
    one_mulVec] at this

theorem inj_prop_of_matrix_lem_12 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) :
    Function.Injective (matrixDef_72 γ hM) := by
  intro c₁ c₂ h
  apply inj_prop_lem_176
  have h' := congrArg IsCoreArithmeticLtPred28 h
  simp only [matrixDef_72, core_arithmetic_eq_lem_5662] at h'
  funext i
  have absDef_164 : IsCoreArithmeticLtPred28 c₁ i ≡ IsCoreArithmeticLtPred28 c₂ i [ZMOD M] :=
    core_arithmetic_prop_of_matrix_lem_136 hγ (fun k => Int.ModEq.add_right_cancel' _ (congrFun h' k)) i
  have h₁ := core_arithmetic_le_lem_2712 c₁ i
  have h₂ := core_arithmetic_le_lem_2712 c₂ i
  unfold Int.ModEq at absDef_164
  rwa [Int.emod_eq_of_lt h₁.1 h₁.2, Int.emod_eq_of_lt h₂.1 h₂.2] at absDef_164

def matrixDef_262 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M :=
  Equiv.ofBijective _ (inj_prop_of_matrix_lem_12 hγ hM).bijective_of_finite

theorem core_arithmetic_eq_of_matrix_lem_86 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) (c : CoreArithmeticNs3768 g M) :
    matrixDef_262 hγ hM c = matrixDef_72 γ hM c := rfl


def coreArithmeticDef_2318 (w : Fin g ⊕ Fin g → ℤ) : (Fin g → ℕ) × (Fin g → ℕ) :=
  (fun j => (w (Sum.inl j)).toNat, fun j => (w (Sum.inr j)).toNat)

def matrixDef_766 (e : (Fin g → ℕ) × (Fin g → ℕ)) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => (e.1 j : ℤ)) fun j => (e.2 j : ℤ)

def matrixDef_530 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (e : (Fin g → ℕ) × (Fin g → ℕ)) : (Fin g → ℕ) × (Fin g → ℕ) :=
  coreArithmeticDef_2318 fun i => (matrixMatrixDef_302 γ *ᵥ matrixDef_766 e) i % 2

private theorem core_arithmetic_eq_lem_12738 {w : Fin g ⊕ Fin g → ℤ} (hw : ∀ i, 0 ≤ w i) :
    matrixDef_766 (coreArithmeticDef_2318 w) = w := by
  funext i
  rcases i with j | j <;> simp only [matrixDef_766, coreArithmeticDef_2318, Sum.elim_inl, Sum.elim_inr] <;>
    exact Int.toNat_of_nonneg (hw _)

private theorem core_arithmetic_eq_lem_15376 (e : (Fin g → ℕ) × (Fin g → ℕ)) :
    coreArithmeticDef_2318 (matrixDef_766 e) = e := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp [coreArithmeticDef_2318, matrixDef_766]

private theorem core_arithmetic_le_of_abs_lem_62 {e : (Fin g → ℕ) × (Fin g → ℕ)}
    (he : e ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (i : Fin g ⊕ Fin g) : 0 ≤ matrixDef_766 e i ∧ matrixDef_766 e i < 2 := by
  rcases i with j | j
  · simp only [matrixDef_766, Sum.elim_inl]
    exact ⟨by positivity, by exact_mod_cast (he j).1⟩
  · simp only [matrixDef_766, Sum.elim_inr]
    exact ⟨by positivity, by exact_mod_cast (he j).2⟩

private theorem core_arithmetic_eq_of_abs_lem_2 {e e' : (Fin g → ℕ) × (Fin g → ℕ)}
    (he : e ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (matrix_linear_eq_zero_lem_1192 : e' ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (h : ∀ i, matrixDef_766 e i ≡ matrixDef_766 e' i [ZMOD 2]) : e = e' := by
  rw [← core_arithmetic_eq_lem_15376 e, ← core_arithmetic_eq_lem_15376 e']
  congr 1
  funext i
  have h₁ := core_arithmetic_le_of_abs_lem_62 he i
  have h₂ := core_arithmetic_le_of_abs_lem_62 matrix_linear_eq_zero_lem_1192 i
  have := h i
  unfold Int.ModEq at this
  omega

theorem abs_lt_of_matrix_lem_4 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    Set.BijOn (matrixDef_530 γ) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2}
      {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2} := by
  have hmaps : ∀ w : Fin g ⊕ Fin g → ℤ,
      coreArithmeticDef_2318 (fun i => w i % 2) ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} := by
    intro w j
    simp only [coreArithmeticDef_2318]
    constructor <;> omega
  have hnn : ∀ (w : Fin g ⊕ Fin g → ℤ) (i : Fin g ⊕ Fin g), 0 ≤ w i % 2 := fun w i => by omega
  refine ⟨fun e _ => hmaps _, fun e he e' matrix_linear_eq_zero_lem_1192 h => ?_, fun e he => ?_⟩
  · apply core_arithmetic_eq_of_abs_lem_2 he matrix_linear_eq_zero_lem_1192
    refine core_arithmetic_prop_of_matrix_lem_136 hγ fun i => ?_
    have := congrArg matrixDef_766 h
    simp only [matrixDef_530, core_arithmetic_eq_lem_12738 (hnn _)] at this
    exact congrFun this i
  · refine ⟨coreArithmeticDef_2318 fun i => (γᵀ *ᵥ matrixDef_766 e) i % 2, hmaps _, ?_⟩
    apply core_arithmetic_eq_of_abs_lem_2 (hmaps _) he
    intro i
    simp only [core_arithmetic_eq_lem_12738 (hnn _)]
    have h₁ : (matrixMatrixDef_302 γ *ᵥ fun i => (γᵀ *ᵥ matrixDef_766 e) i % 2) i ≡
        (matrixMatrixDef_302 γ *ᵥ (γᵀ *ᵥ matrixDef_766 e)) i [ZMOD 2] :=
      core_arithmetic_prop_of_matrix_lem_46 _ (fun k => Int.mod_modEq _ _) i
    rw [mulVec_mulVec, core_arithmetic_eq_of_matrix_lem_854 hγ, one_mulVec] at h₁
    exact (Int.mod_modEq _ _).trans h₁

def coreArithmeticDef_1454 (M : ℕ) (v : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℤ :=
  fun i => 4 * v i / M % 2

theorem core_arithmetic_eq_lem_14690 (c : CoreArithmeticNs3768 g M) :
    polynomialRingsDef_768 M c = coreArithmeticDef_2318 (coreArithmeticDef_1454 M (IsCoreArithmeticLtPred28 c)) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp only [polynomialRingsDef_768, coreArithmeticDef_2318, coreArithmeticDef_1454, IsCoreArithmeticLtPred28, Sum.elim_inl,
      Sum.elim_inr] <;>
    · rw [← Int.toNat_natCast (_ / M % 2)]
      congr 1

theorem core_arithmetic_iff_lem_694 (c : CoreArithmeticNs3768 g M) :
    IsPolynomialRingsDvdPred2 M c ↔ ∀ i, (M : ℤ) ∣ 4 * IsCoreArithmeticLtPred28 c i := by
  simp only [IsPolynomialRingsDvdPred2, Sum.forall, IsCoreArithmeticLtPred28, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    exact ⟨fun j => by exact_mod_cast (h j).1, fun j => by exact_mod_cast (h j).2⟩
  · intro h j
    exact ⟨by exact_mod_cast h.1 j, by exact_mod_cast h.2 j⟩

theorem core_arithmetic_eq_of_matrix_lem_818 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : 0 < M) (h2 : 2 ∣ M) {c : CoreArithmeticNs3768 g M} (hc : IsPolynomialRingsDvdPred2 M c) :
    IsPolynomialRingsDvdPred2 M (matrixDef_72 γ hM c) ∧
      polynomialRingsDef_768 M (matrixDef_72 γ hM c) = matrixDef_530 γ (polynomialRingsDef_768 M c) := by
  rw [core_arithmetic_iff_lem_694] at hc ⊢
  set v := IsCoreArithmeticLtPred28 c
  set L := matrixMatrixDef_302 γ
  set s := matrixDef_914 γ
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h_step_hyp_33772 : (M : ℤ) = 2 * ((M / 2 : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' h2).symm
  set q : Fin g ⊕ Fin g → ℤ := fun i => 4 * v i / M
  have hq : ∀ i, 4 * v i = M * q i := fun i => (Int.mul_ediv_cancel' (hc i)).symm
  have h_eq_hyp_5380 : ∀ i, 4 * (L *ᵥ v) i = M * (L *ᵥ q) i := by
    intro i
    have h4 : (4 : ℤ) • v = (M : ℤ) • q := funext fun k => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hq k
    have := congrFun (congrArg (L *ᵥ ·) h4) i
    rw [mulVec_smul, mulVec_smul] at this
    simpa only [Pi.smul_apply, smul_eq_mul] using this
  have hv' : ∀ i, IsCoreArithmeticLtPred28 (matrixDef_72 γ hM c) i =
      ((L *ᵥ v) i + ((M / 2 : ℕ) : ℤ) * s i) % M := by
    intro i
    simp only [matrixDef_72, core_arithmetic_eq_lem_5662, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, L, v, s]
  have h_eq_hyp_322 : ∀ i, 4 * IsCoreArithmeticLtPred28 (matrixDef_72 γ hM c) i =
      M * ((L *ᵥ q) i + 2 * s i - 4 * (((L *ᵥ v) i + ((M / 2 : ℕ) : ℤ) * s i) / M)) := by
    intro i
    rw [hv', Int.emod_def]
    linear_combination h_eq_hyp_5380 i - 2 * s i * h_step_hyp_33772
  refine ⟨fun i => ⟨_, h_eq_hyp_322 i⟩, ?_⟩
  rw [core_arithmetic_eq_lem_14690, core_arithmetic_eq_lem_14690, matrixDef_530,
    core_arithmetic_eq_lem_12738 (fun i => by simp only [coreArithmeticDef_1454]; omega)]
  congr 1
  funext i
  simp only [coreArithmeticDef_1454]
  rw [h_eq_hyp_322 i, Int.mul_ediv_cancel_left _ hM'.ne']
  have h₁ : (L *ᵥ fun i => q i % 2) i ≡ (L *ᵥ q) i [ZMOD 2] :=
    core_arithmetic_prop_of_matrix_lem_46 _ (fun k => Int.mod_modEq _ _) i
  unfold Int.ModEq at h₁
  change _ = (L *ᵥ fun i => q i % 2) i % 2
  omega

theorem core_arithmetic_prop_of_matrix_lem_114 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) (h2 : 2 ∣ M)
    (T : Finset (CoreArithmeticNs3768 g M)) (hT : IsMvpolyPolyAbsLtPred M T) :
    IsMvpolyPolyAbsLtPred M (T.map (matrixDef_262 hγ hM).toEmbedding) := by
  obtain ⟨hq, hbij⟩ := hT
  have hΦ := abs_lt_of_matrix_lem_4 hγ
  have hact := fun c (hc : c ∈ T) => core_arithmetic_eq_of_matrix_lem_818 (γ := γ) hM h2 (hq c hc)
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hx
    exact (hact c hc).1
  · intro x hx
    rw [Finset.coe_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    simp only [Equiv.coe_toEmbedding, core_arithmetic_eq_of_matrix_lem_86, (hact c hc).2]
    exact hΦ.mapsTo (hbij.mapsTo hc)
  · intro x hx y hy hxy
    rw [Finset.coe_map] at hx hy
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨d, hd, rfl⟩ := hy
    simp only [Equiv.coe_toEmbedding, core_arithmetic_eq_of_matrix_lem_86, (hact c hc).2,
      (hact d hd).2] at hxy ⊢
    rw [hbij.injOn hc hd (hΦ.injOn (hbij.mapsTo hc) (hbij.mapsTo hd) hxy)]
  · intro e he
    obtain ⟨e', matrix_linear_eq_zero_lem_1192, rfl⟩ := hΦ.surjOn he
    obtain ⟨c, hc, rfl⟩ := hbij.surjOn matrix_linear_eq_zero_lem_1192
    refine ⟨matrixDef_262 hγ hM c, ?_, ?_⟩
    · rw [Finset.coe_map]
      exact ⟨c, hc, rfl⟩
    · rw [core_arithmetic_eq_of_matrix_lem_86, (hact c hc).2]

end Arithmetic2.AbelianHeights
