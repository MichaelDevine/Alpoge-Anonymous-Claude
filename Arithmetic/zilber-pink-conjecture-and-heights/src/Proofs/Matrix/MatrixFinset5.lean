module
public import Proofs.MvPolynomial.MvpolyMatrixDet64

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix

variable {g M : ℕ}

def matrixDef_356 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks γ.toBlocks₂₂ (-γ.toBlocks₂₁) (-γ.toBlocks₁₂) γ.toBlocks₁₁

def auxDef_14152 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j)
    fun j => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j

def aux_sym_4021 (c : aux_sym_10374 g M) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => ((c.1 j : ℕ) : ℤ)) fun j => ((c.2 j : ℕ) : ℤ)

def auxDef_5532 (hM : 0 < M) (x : ℤ) : Fin M :=
  ⟨(x % M).toNat, by
    have := Int.emod_lt_of_pos x (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

def auxDef_1135 (hM : 0 < M) (v : Fin g ⊕ Fin g → ℤ) : aux_sym_10374 g M :=
  (fun j => auxDef_5532 hM (v (Sum.inl j)), fun j => auxDef_5532 hM (v (Sum.inr j)))

def matrixDef_23 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hM : 0 < M)
    (c : aux_sym_10374 g M) : aux_sym_10374 g M :=
  auxDef_1135 hM
    (matrixDef_356 γ *ᵥ aux_sym_4021 c + ((M / 2 : ℕ) : ℤ) • auxDef_14152 γ)

theorem aux_eq_lem_4195 (hM : 0 < M) (x : ℤ) : (((auxDef_5532 hM x : Fin M) : ℕ) : ℤ) = x % M := by
  simp only [auxDef_5532]
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (by exact_mod_cast hM.ne'))

theorem aux_eq_lem_3746 (hM : 0 < M) (v : Fin g ⊕ Fin g → ℤ) :
    aux_sym_4021 (auxDef_1135 hM v) = fun i => v i % M := by
  funext i
  rcases i with j | j <;>
    simp only [aux_sym_4021, auxDef_1135, Sum.elim_inl, Sum.elim_inr,
      aux_eq_lem_4195]

theorem aux_le_lem_4082 (c : aux_sym_10374 g M) (i : Fin g ⊕ Fin g) :
    0 ≤ aux_sym_4021 c i ∧ aux_sym_4021 c i < M := by
  rcases i with j | j <;> simp only [aux_sym_4021, Sum.elim_inl, Sum.elim_inr] <;>
    exact ⟨by positivity, by exact_mod_cast Fin.isLt _⟩

theorem aux_injective_lem_270 :
    Function.Injective (aux_sym_4021 : aux_sym_10374 g M → Fin g ⊕ Fin g → ℤ) := by
  intro c₁ c₂ h
  refine Prod.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
  · have := congrFun h (Sum.inl j)
    simp only [aux_sym_4021, Sum.elim_inl] at this
    exact_mod_cast this
  · have := congrFun h (Sum.inr j)
    simp only [aux_sym_4021, Sum.elim_inr] at this
    exact_mod_cast this

theorem eq_of_matrix_lem_266 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    matrixDef_356 γ = -(J (Fin g) ℤ * γ * J (Fin g) ℤ) := by
  conv_rhs => rw [← fromBlocks_toBlocks γ]
  simp [matrixDef_356, J, fromBlocks_multiply, fromBlocks_neg]

theorem eq_of_matrix_lem_918 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) : matrixDef_356 γ * γᵀ = 1 := by
  have h := SymplecticGroup.mem_iff.mp hγ
  calc matrixDef_356 γ * γᵀ = -(J (Fin g) ℤ * (γ * J (Fin g) ℤ * γᵀ)) := by
        simp only [eq_of_matrix_lem_266, Matrix.neg_mul, Matrix.mul_assoc]
    _ = 1 := by rw [h, J_squared, neg_neg]

theorem eq_of_matrix_lem_31 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) : γᵀ * matrixDef_356 γ = 1 :=
  mul_eq_one_comm.mp (eq_of_matrix_lem_918 hγ)

private theorem of_matrix_lem_152 {ι : Type*} [Fintype ι] {m : ℤ} (N : Matrix ι ι ℤ)
    {v w : ι → ℤ} (h : ∀ i, v i ≡ w i [ZMOD m]) (i : ι) :
    (N *ᵥ v) i ≡ (N *ᵥ w) i [ZMOD m] := by
  rw [Int.modEq_iff_dvd]
  simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (h j)) _

private theorem of_matrix_lem_362 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {m : ℤ} {v w : Fin g ⊕ Fin g → ℤ}
    (h : ∀ i, (matrixDef_356 γ *ᵥ v) i ≡ (matrixDef_356 γ *ᵥ w) i [ZMOD m])
    (i : Fin g ⊕ Fin g) : v i ≡ w i [ZMOD m] := by
  have := of_matrix_lem_152 γᵀ h i
  rwa [mulVec_mulVec, mulVec_mulVec, eq_of_matrix_lem_31 hγ, one_mulVec,
    one_mulVec] at this

theorem injective_of_matrix_lem_3 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) :
    Function.Injective (matrixDef_23 γ hM) := by
  intro c₁ c₂ h
  apply aux_injective_lem_270
  have h' := congrArg aux_sym_4021 h
  simp only [matrixDef_23, aux_eq_lem_3746] at h'
  funext i
  have aux_sym_3024 : aux_sym_4021 c₁ i ≡ aux_sym_4021 c₂ i [ZMOD M] :=
    of_matrix_lem_362 hγ (fun k => Int.ModEq.add_right_cancel' _ (congrFun h' k)) i
  have h₁ := aux_le_lem_4082 c₁ i
  have h₂ := aux_le_lem_4082 c₂ i
  unfold Int.ModEq at aux_sym_3024
  rwa [Int.emod_eq_of_lt h₁.1 h₁.2, Int.emod_eq_of_lt h₂.1 h₂.2] at aux_sym_3024

def matrixDef_92 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) : aux_sym_10374 g M ≃ aux_sym_10374 g M :=
  Equiv.ofBijective _ (injective_of_matrix_lem_3 hγ hM).bijective_of_finite

theorem eq_of_matrix_lem_99 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) (c : aux_sym_10374 g M) :
    matrixDef_92 hγ hM c = matrixDef_23 γ hM c := rfl


def aux_sym_8768 (w : Fin g ⊕ Fin g → ℤ) : (Fin g → ℕ) × (Fin g → ℕ) :=
  (fun j => (w (Sum.inl j)).toNat, fun j => (w (Sum.inr j)).toNat)

def aux_sym_8723 (e : (Fin g → ℕ) × (Fin g → ℕ)) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => (e.1 j : ℤ)) fun j => (e.2 j : ℤ)

def matrixDef_202 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (e : (Fin g → ℕ) × (Fin g → ℕ)) : (Fin g → ℕ) × (Fin g → ℕ) :=
  aux_sym_8768 fun i => (matrixDef_356 γ *ᵥ aux_sym_8723 e) i % 2

private theorem aux_eq_lem_8235 {w : Fin g ⊕ Fin g → ℤ} (hw : ∀ i, 0 ≤ w i) :
    aux_sym_8723 (aux_sym_8768 w) = w := by
  funext i
  rcases i with j | j <;> simp only [aux_sym_8723, aux_sym_8768, Sum.elim_inl, Sum.elim_inr] <;>
    exact Int.toNat_of_nonneg (hw _)

private theorem aux_eq_lem_9910 (e : (Fin g → ℕ) × (Fin g → ℕ)) :
    aux_sym_8768 (aux_sym_8723 e) = e := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp [aux_sym_8768, aux_sym_8723]

private theorem aux_le_lem_9499 {e : (Fin g → ℕ) × (Fin g → ℕ)}
    (he : e ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (i : Fin g ⊕ Fin g) : 0 ≤ aux_sym_8723 e i ∧ aux_sym_8723 e i < 2 := by
  rcases i with j | j
  · simp only [aux_sym_8723, Sum.elim_inl]
    exact ⟨by positivity, by exact_mod_cast (he j).1⟩
  · simp only [aux_sym_8723, Sum.elim_inr]
    exact ⟨by positivity, by exact_mod_cast (he j).2⟩

private theorem aux_eq_lem_607 {e e' : (Fin g → ℕ) × (Fin g → ℕ)}
    (he : e ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (aux_sym_7719 : e' ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (h : ∀ i, aux_sym_8723 e i ≡ aux_sym_8723 e' i [ZMOD 2]) : e = e' := by
  rw [← aux_eq_lem_9910 e, ← aux_eq_lem_9910 e']
  congr 1
  funext i
  have h₁ := aux_le_lem_9499 he i
  have h₂ := aux_le_lem_9499 aux_sym_7719 i
  have := h i
  unfold Int.ModEq at this
  omega

theorem lt_of_matrix_lem_12 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    Set.BijOn (matrixDef_202 γ) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2}
      {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2} := by
  have hmaps : ∀ w : Fin g ⊕ Fin g → ℤ,
      aux_sym_8768 (fun i => w i % 2) ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} := by
    intro w j
    simp only [aux_sym_8768]
    constructor <;> omega
  have hnn : ∀ (w : Fin g ⊕ Fin g → ℤ) (i : Fin g ⊕ Fin g), 0 ≤ w i % 2 := fun w i => by omega
  refine ⟨fun e _ => hmaps _, fun e he e' aux_sym_7719 h => ?_, fun e he => ?_⟩
  · apply aux_eq_lem_607 he aux_sym_7719
    refine of_matrix_lem_362 hγ fun i => ?_
    have := congrArg aux_sym_8723 h
    simp only [matrixDef_202, aux_eq_lem_8235 (hnn _)] at this
    exact congrFun this i
  · refine ⟨aux_sym_8768 fun i => (γᵀ *ᵥ aux_sym_8723 e) i % 2, hmaps _, ?_⟩
    apply aux_eq_lem_607 (hmaps _) he
    intro i
    simp only [aux_eq_lem_8235 (hnn _)]
    have h₁ : (matrixDef_356 γ *ᵥ fun i => (γᵀ *ᵥ aux_sym_8723 e) i % 2) i ≡
        (matrixDef_356 γ *ᵥ (γᵀ *ᵥ aux_sym_8723 e)) i [ZMOD 2] :=
      of_matrix_lem_152 _ (fun k => Int.mod_modEq _ _) i
    rw [mulVec_mulVec, eq_of_matrix_lem_918 hγ, one_mulVec] at h₁
    exact (Int.mod_modEq _ _).trans h₁

def auxDef_6947 (M : ℕ) (v : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℤ :=
  fun i => 4 * v i / M % 2

theorem aux_eq_lem_9451 (c : aux_sym_10374 g M) :
    auxDef_8465 M c = aux_sym_8768 (auxDef_6947 M (aux_sym_4021 c)) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp only [auxDef_8465, aux_sym_8768, auxDef_6947, aux_sym_4021, Sum.elim_inl,
      Sum.elim_inr] <;>
    · rw [← Int.toNat_natCast (_ / M % 2)]
      congr 1

theorem aux_iff_lem_1372 (c : aux_sym_10374 g M) :
    auxDef_6642 M c ↔ ∀ i, (M : ℤ) ∣ 4 * aux_sym_4021 c i := by
  simp only [auxDef_6642, Sum.forall, aux_sym_4021, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    exact ⟨fun j => by exact_mod_cast (h j).1, fun j => by exact_mod_cast (h j).2⟩
  · intro h j
    exact ⟨by exact_mod_cast h.1 j, by exact_mod_cast h.2 j⟩

theorem eq_of_matrix_lem_866 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : 0 < M) (h2 : 2 ∣ M) {c : aux_sym_10374 g M} (hc : auxDef_6642 M c) :
    auxDef_6642 M (matrixDef_23 γ hM c) ∧
      auxDef_8465 M (matrixDef_23 γ hM c) = matrixDef_202 γ (auxDef_8465 M c) := by
  rw [aux_iff_lem_1372] at hc ⊢
  set v := aux_sym_4021 c
  set L := matrixDef_356 γ
  set s := auxDef_14152 γ
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h_step_29749 : (M : ℤ) = 2 * ((M / 2 : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' h2).symm
  set q : Fin g ⊕ Fin g → ℤ := fun i => 4 * v i / M
  have hq : ∀ i, 4 * v i = M * q i := fun i => (Int.mul_ediv_cancel' (hc i)).symm
  have h_step_30974 : ∀ i, 4 * (L *ᵥ v) i = M * (L *ᵥ q) i := by
    intro i
    have h4 : (4 : ℤ) • v = (M : ℤ) • q := funext fun k => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hq k
    have := congrFun (congrArg (L *ᵥ ·) h4) i
    rw [mulVec_smul, mulVec_smul] at this
    simpa only [Pi.smul_apply, smul_eq_mul] using this
  have hv' : ∀ i, aux_sym_4021 (matrixDef_23 γ hM c) i =
      ((L *ᵥ v) i + ((M / 2 : ℕ) : ℤ) * s i) % M := by
    intro i
    simp only [matrixDef_23, aux_eq_lem_3746, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, L, v, s]
  have h_step_2030 : ∀ i, 4 * aux_sym_4021 (matrixDef_23 γ hM c) i =
      M * ((L *ᵥ q) i + 2 * s i - 4 * (((L *ᵥ v) i + ((M / 2 : ℕ) : ℤ) * s i) / M)) := by
    intro i
    rw [hv', Int.emod_def]
    linear_combination h_step_30974 i - 2 * s i * h_step_29749
  refine ⟨fun i => ⟨_, h_step_2030 i⟩, ?_⟩
  rw [aux_eq_lem_9451, aux_eq_lem_9451, matrixDef_202,
    aux_eq_lem_8235 (fun i => by simp only [auxDef_6947]; omega)]
  congr 1
  funext i
  simp only [auxDef_6947]
  rw [h_step_2030 i, Int.mul_ediv_cancel_left _ hM'.ne']
  have h₁ : (L *ᵥ fun i => q i % 2) i ≡ (L *ᵥ q) i [ZMOD 2] :=
    of_matrix_lem_152 _ (fun k => Int.mod_modEq _ _) i
  unfold Int.ModEq at h₁
  change _ = (L *ᵥ fun i => q i % 2) i % 2
  omega

theorem of_matrix_finset_lem_7 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) (h2 : 2 ∣ M)
    (T : Finset (aux_sym_10374 g M)) (hT : finsetDef_323 M T) :
    finsetDef_323 M (T.map (matrixDef_92 hγ hM).toEmbedding) := by
  obtain ⟨hq, hbij⟩ := hT
  have hΦ := lt_of_matrix_lem_12 hγ
  have hact := fun c (hc : c ∈ T) => eq_of_matrix_lem_866 (γ := γ) hM h2 (hq c hc)
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hx
    exact (hact c hc).1
  · intro x hx
    rw [Finset.coe_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    simp only [Equiv.coe_toEmbedding, eq_of_matrix_lem_99, (hact c hc).2]
    exact hΦ.mapsTo (hbij.mapsTo hc)
  · intro x hx y hy hxy
    rw [Finset.coe_map] at hx hy
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨d, hd, rfl⟩ := hy
    simp only [Equiv.coe_toEmbedding, eq_of_matrix_lem_99, (hact c hc).2,
      (hact d hd).2] at hxy ⊢
    rw [hbij.injOn hc hd (hΦ.injOn (hbij.mapsTo hc) (hbij.mapsTo hd) hxy)]
  · intro e he
    obtain ⟨e', aux_sym_7719, rfl⟩ := hΦ.surjOn he
    obtain ⟨c, hc, rfl⟩ := hbij.surjOn aux_sym_7719
    refine ⟨matrixDef_92 hγ hM c, ?_, ?_⟩
    · rw [Finset.coe_map]
      exact ⟨c, hc, rfl⟩
    · rw [eq_of_matrix_lem_99, (hact c hc).2]

end aux_sym_5167.aux_sym_6953
