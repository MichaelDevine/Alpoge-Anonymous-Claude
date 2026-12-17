module
public import Proofs.Matrix.MatrixDetFinrank4

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs1874.AuxNs1317

open Matrix Equiv

variable {F τ : Type} [Field F] [Fintype τ] [DecidableEq τ]

def aux_sym_288 (t₀ t₁ : τ) (a b : τ → F) (Y : τ → τ → F) : Matrix τ τ F :=
  Matrix.of fun s c => if c = t₀ then a s else if c = t₁ then b s else Y c s

theorem aux_eq_lem_14201 {t₀ t₁ c : τ} (h₀ : c ≠ t₀) (h₁ : c ≠ t₁) (a b : τ → F) (Y : τ → τ → F)
    (y : τ → F) : aux_sym_288 t₀ t₁ a b (Function.update Y c y) = (aux_sym_288 t₀ t₁ a b Y).updateCol c y := by
  ext s d
  by_cases hd : d = c
  · subst hd; simp [aux_sym_288, h₀, h₁]
  · simp [aux_sym_288, updateCol_apply, hd, Function.update_of_ne hd]

theorem matrix_det_mem_of_submodule_lem_2 {k : ℕ} (t₀ t₁ : τ) (a b : Fin k → τ → F) (V : Set (τ → F))
    (hV : Submodule.span F V = ⊤) (S : Submodule F (Matrix (Fin k) (Fin k) F))
    (hS : ∀ Y : τ → τ → F, (∀ c, c ≠ t₀ → c ≠ t₁ → Y c ∈ V) →
      (Matrix.of fun i i' => (aux_sym_288 t₀ t₁ (a i) (b i') Y).det) ∈ S) (Y : τ → τ → F) :
    (Matrix.of fun i i' => (aux_sym_288 t₀ t₁ (a i) (b i') Y).det) ∈ S := by
  suffices H : ∀ (T : Finset τ) (Y : τ → τ → F), (∀ c, c ∉ T → c ≠ t₀ → c ≠ t₁ → Y c ∈ V) →
      (Matrix.of fun i i' => (aux_sym_288 t₀ t₁ (a i) (b i') Y).det) ∈ S from
    H Finset.univ Y (fun c hc => absurd (Finset.mem_univ c) hc)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun Y hY => hS Y fun c => hY c (Finset.notMem_empty c)
  | insert c T hc ih =>
    intro Y hY
    by_cases hc₀ : c = t₀ ∨ c = t₁
    · refine ih Y fun d hd h₀ h₁ => hY d ?_ h₀ h₁
      intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | hd'
      · exact hc₀.elim h₀ h₁
      · exact hd hd'
    · push_neg at hc₀
      let L : (τ → F) →ₗ[F] Matrix (Fin k) (Fin k) F :=
        { toFun := fun y => Matrix.of fun i i' => (aux_sym_288 t₀ t₁ (a i) (b i') (Function.update Y c y)).det
          map_add' := fun u v => by
            ext i i'
            simp [aux_eq_lem_14201 hc₀.1 hc₀.2, det_updateCol_add]
          map_smul' := fun r u => by
            ext i i'
            simp [aux_eq_lem_14201 hc₀.1 hc₀.2, det_updateCol_smul] }
      have h_step_22745 : V ⊆ S.comap L := by
        intro y hy
        refine ih _ fun d hd h₀ h₁ => ?_
        by_cases hdc : d = c
        · subst hdc; simpa using hy
        · rw [Function.update_of_ne hdc]
          exact hY d (by simp [hdc, hd]) h₀ h₁
      have hmem : Y c ∈ S.comap L := by
        have := Submodule.span_le.mpr h_step_22745
        rw [hV] at this
        exact this Submodule.mem_top
      simpa [L] using hmem

theorem matrix_det_eq_lem_44 {t t' : τ} (h_step_36891 : t ≠ t') (α β : τ → F) :
    ((1 : Matrix τ τ F).updateCol t α |>.updateCol t' β).det = α t * β t' - α t' * β t := by
  set A := (1 : Matrix τ τ F).updateCol t α with hA
  have h_step_8530 : A.det = α t := by
    rw [hA, ← cramer_apply, cramer_one]; rfl
  set c : τ → F := fun i => if i = t ∨ i = t' then 0 else β i with hc
  have hγ : (fun k => ∑ i, c i • A k i) = fun k => if k = t ∨ k = t' then 0 else β k := by
    funext k
    rw [Finset.sum_eq_single k]
    · by_cases hk : k = t
      · subst hk; simp [hc]
      · simp [hc, hA, updateCol_apply, hk]
    · intro i _ hik
      by_cases hi : i = t
      · subst hi; simp [hc]
      · simp [hA, updateCol_apply, hi, one_apply, Ne.symm hik]
    · simp
  have hβ : β = (fun k => ∑ i, c i • A k i) + β t • Pi.single t 1 + β t' • Pi.single t' 1 := by
    rw [hγ]
    funext k
    by_cases hk : k = t
    · subst hk; simp [h_step_36891]
    · by_cases hk' : k = t'
      · subst hk'; simp [hk]
      · simp [hk, hk']
  have h0 : (A.updateCol t' fun k => ∑ i, c i • A k i).det = 0 := by
    rw [det_updateCol_sum]; simp [hc]
  have h1 : (A.updateCol t' (Pi.single t' 1)).det = α t := by
    have : A.updateCol t' (Pi.single t' 1) = A := by
      ext r d
      by_cases hd : d = t'
      · subst hd; simp [hA, updateCol_apply, Ne.symm h_step_36891, one_apply, Pi.single_apply]
      · simp [updateCol_apply, hd]
    rw [this, h_step_8530]
  have h2 : (A.updateCol t' (Pi.single t 1)).det = -α t' := by
    have hsub : (A.updateCol t' (Pi.single t 1)).submatrix id (swap t t') =
        (1 : Matrix τ τ F).updateCol t' α := by
      ext r d
      by_cases hd : d = t
      · subst hd; simp [hA, updateCol_apply, h_step_36891, Ne.symm h_step_36891, Pi.single_apply, one_apply]
      · by_cases hd' : d = t'
        · subst hd'; simp [hA, updateCol_apply, h_step_36891, hd]
        · simp [hA, updateCol_apply, hd, hd', swap_apply_of_ne_of_ne hd hd']
    have hc1 : ((1 : Matrix τ τ F).updateCol t' α).det = α t' := by
      rw [← cramer_apply, cramer_one]; rfl
    have := det_permute' (swap t t') (A.updateCol t' (Pi.single t 1))
    rw [hsub, hc1, Perm.sign_swap h_step_36891] at this
    push_cast at this
    linear_combination this
  conv_lhs => rw [hβ]
  rw [det_updateCol_add, det_updateCol_add, det_updateCol_smul, det_updateCol_smul, h0, h1, h2]
  ring

theorem aux_eq_lem_14875 {t₀ t₁ t t' : τ} (h₀₁ : t₀ ≠ t₁) (h_step_36891 : t ≠ t') :
    ∃ π : Perm τ, π t₀ = t ∧ π t₁ = t' := by
  refine ⟨swap (swap t₀ t t₁) t' * swap t₀ t, ?_, ?_⟩
  · have hu : t ≠ swap t₀ t t₁ := by
      intro h
      have : swap t₀ t t₀ = swap t₀ t t₁ := by rw [swap_apply_left]; exact h
      exact h₀₁ ((swap t₀ t).injective this)
    simp only [Perm.mul_apply, swap_apply_left]
    exact swap_apply_of_ne_of_ne hu h_step_36891
  · simp only [Perm.mul_apply, swap_apply_left]

theorem eq_of_matrix_lem_834 {g : ℕ} {B : Matrix (Fin g) (Fin g) F} (hB : B.IsSymm) (x y : Fin g → F) :
    x ⬝ᵥ B *ᵥ y = y ⬝ᵥ B *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hB.eq, dotProduct_comm]

theorem eq_of_matrix_lem_450 {k : ℕ} (A B : Matrix (Fin k) (Fin k) F) (j j' i i' : Fin k) (c : F) :
    (A * single j j' c * B) i i' = A i j * c * B j' i' := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j']
  · rw [mul_single_apply_same]
  · intro x _ hx
    simp [hx]
  · simp

def aux_decl_156 {g k : ℕ} (B : τ → Matrix (Fin g) (Fin g) F) (h : Fin k → Fin g → F) (u : τ) :
    Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i i' => h i ⬝ᵥ B u *ᵥ h i'

theorem mem_of_matrix_det_lem_5 {g k : ℕ} (B : τ → Matrix (Fin g) (Fin g) F) (h : Fin k → Fin g → F)
    {t₀ t₁ : τ} (h₀₁ : t₀ ≠ t₁) (hsymm : ∀ t, (B t).IsSymm)
    (h_step_26873 : Submodule.span F
      (Set.range fun p : (Fin g → F) × (Fin g → F) => fun s => p.1 ⬝ᵥ B s *ᵥ p.2) = ⊤)
    (S : Submodule F (Matrix (Fin k) (Fin k) F))
    (hS : ∀ X : τ → (Fin g → F) × (Fin g → F), (Matrix.of fun i i' =>
      (Matrix.of fun s t => if t = t₀ then h i ⬝ᵥ B s *ᵥ (X t).2 else if t = t₁ then h i' ⬝ᵥ B s *ᵥ (X t).2
        else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det) ∈ S)
    (t t' : τ) (j j' : Fin k) (c : F) :
    aux_decl_156 B h t * single j j' c * aux_decl_156 B h t' - aux_decl_156 B h t' * single j j' c * aux_decl_156 B h t ∈ S := by
  by_cases h_step_36891 : t = t'
  · subst h_step_36891; simp
  have aux_sym_3246 : ∀ Y : τ → τ → F, (Matrix.of fun i i' => (aux_sym_288 t₀ t₁ (fun s => h i ⬝ᵥ B s *ᵥ h j)
      (fun s => h i' ⬝ᵥ B s *ᵥ h j') Y).det) ∈ S := by
    refine matrix_det_mem_of_submodule_lem_2 t₀ t₁ (fun i s => h i ⬝ᵥ B s *ᵥ h j) (fun i s => h i ⬝ᵥ B s *ᵥ h j') _
      h_step_26873 S ?_
    intro Y hY
    have hp : ∀ u, ∃ p : (Fin g → F) × (Fin g → F), u ≠ t₀ → u ≠ t₁ →
        (fun s => p.1 ⬝ᵥ B s *ᵥ p.2) = Y u := by
      intro u
      by_cases hu : u ≠ t₀ ∧ u ≠ t₁
      · obtain ⟨p, hp⟩ := hY u hu.1 hu.2
        exact ⟨p, fun _ _ => hp⟩
      · exact ⟨0, fun h₀ h₁ => absurd ⟨h₀, h₁⟩ hu⟩
    choose p hp using hp
    convert hS (fun u => if u = t₀ then (0, h j) else if u = t₁ then (0, h j') else p u) using 1
    ext i i'
    simp only [Matrix.of_apply]
    congr 1
    ext s u
    by_cases h₀ : u = t₀
    · simp [aux_sym_288, h₀]
    · by_cases h₁ : u = t₁
      · simp [aux_sym_288, h₀, h₁, h₀₁.symm]
      · simp [aux_sym_288, h₀, h₁, ← congrFun (hp u h₀ h₁) s]
  obtain ⟨π, hπ₀, hπ₁⟩ := aux_eq_lem_14875 h₀₁ h_step_36891
  have aux_sym_6395 : ∀ a b : τ → F, (aux_sym_288 t₀ t₁ a b fun u => Pi.single (π u) 1).det =
      ((Perm.sign π : ℤ) : F) * (a t * b t' - a t' * b t) := by
    intro a b
    have hsub : (aux_sym_288 t₀ t₁ a b fun u => Pi.single (π u) 1).submatrix id π.symm =
        ((1 : Matrix τ τ F).updateCol t a).updateCol t' b := by
      ext r d
      obtain ⟨u, rfl⟩ := π.surjective d
      simp only [submatrix_apply, id, Equiv.symm_apply_apply]
      by_cases h0 : u = t₀
      · simp [aux_sym_288, h0, hπ₀, updateCol_apply, h_step_36891]
      · by_cases h1 : u = t₁
        · simp [aux_sym_288, h1, hπ₁, updateCol_apply, h₀₁.symm]
        · have e0 : π u ≠ t := fun e => h0 (π.injective (e.trans hπ₀.symm))
          have e1 : π u ≠ t' := fun e => h1 (π.injective (e.trans hπ₁.symm))
          simp [aux_sym_288, updateCol_apply, h0, h1, e0, e1, one_apply, Pi.single_apply]
    have := det_permute' π.symm (aux_sym_288 t₀ t₁ a b fun u => Pi.single (π u) 1)
    rw [hsub, matrix_det_eq_lem_44 h_step_36891, Perm.sign_symm] at this
    rcases Int.units_eq_one_or (Perm.sign π) with hs | hs <;> rw [hs] at this ⊢ <;>
      push_cast at this ⊢ <;> first | linear_combination -this | linear_combination this
  have hε : ((Perm.sign π : ℤ) : F) * ((Perm.sign π : ℤ) : F) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign π) with hs | hs <;> simp [hs]
  have heq : aux_decl_156 B h t * single j j' c * aux_decl_156 B h t' - aux_decl_156 B h t' * single j j' c * aux_decl_156 B h t =
      (c * ((Perm.sign π : ℤ) : F)) • Matrix.of fun i i' =>
        (aux_sym_288 t₀ t₁ (fun s => h i ⬝ᵥ B s *ᵥ h j) (fun s => h i' ⬝ᵥ B s *ᵥ h j')
          fun u => Pi.single (π u) 1).det := by
    ext i i'
    rw [Matrix.sub_apply, eq_of_matrix_lem_450, eq_of_matrix_lem_450, Matrix.smul_apply,
      Matrix.of_apply, aux_sym_6395, smul_eq_mul]
    simp only [aux_decl_156, Matrix.of_apply]
    rw [eq_of_matrix_lem_834 (hsymm t') (h j') (h i'), eq_of_matrix_lem_834 (hsymm t) (h j') (h i')]
    linear_combination (-(c * (h i ⬝ᵥ B t *ᵥ h j * (h i' ⬝ᵥ B t' *ᵥ h j') -
      h i ⬝ᵥ B t' *ᵥ h j * (h i' ⬝ᵥ B t *ᵥ h j')))) * hε
  rw [heq]
  exact S.smul_mem _ (aux_sym_3246 _)

end AuxNs1317

public theorem aux_lem_18331 : AuxNs1317 := by
  intro F τ _ _ _ g k B h t₀ t₁ h₀₁ hsymm h_step_26873 t t' C
  change AuxNs1317.aux_decl_156 B h t * C * AuxNs1317.aux_decl_156 B h t' -
    AuxNs1317.aux_decl_156 B h t' * C * AuxNs1317.aux_decl_156 B h t ∈ _
  rw [Matrix.matrix_eq_sum_single C]
  simp only [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun j' _ => ?_
  refine AuxNs1317.mem_of_matrix_det_lem_5 B h h₀₁ hsymm h_step_26873 _ ?_ t t' j j' (C j j')
  intro X
  exact Submodule.subset_span ⟨X, rfl⟩

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs1874
