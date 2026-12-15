import Proofs.WittSubspace.WittSubspaceNs696InfPlaceFin
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth.Subspace2
open _root_.NumberField Matrix Function

namespace WittSubspaceHeightNs

variable {K : Type} [Field K] {n k m : ℕ}

def wittSubspaceDef_1062 (h : k + m = n) : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr h)

def wittSubspaceDef_106 {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) : Fin n → X :=
  fun i => Sum.elim f g ((wittSubspaceDef_1062 h).symm i)

theorem witt_subspace_eq_lem_710 {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin k) :
    wittSubspaceDef_106 h f g (wittSubspaceDef_1062 h (Sum.inl a)) = f a := by
  simp [wittSubspaceDef_106]

theorem witt_subspace_eq_lem_1356 {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin m) :
    wittSubspaceDef_106 h f g (wittSubspaceDef_1062 h (Sum.inr a)) = g a := by
  simp [wittSubspaceDef_106]

theorem witt_subspace_eq_lem_1082 {X : Type} [DecidableEq (Fin m)] (h : k + m = n) (f : Fin k → X)
    (g : Fin m → X) (j : Fin m) (x : X) :
    wittSubspaceDef_106 h f (update g j x) = update (wittSubspaceDef_106 h f g) (wittSubspaceDef_1062 h (Sum.inr j)) x := by
  funext i
  obtain ⟨t, rfl⟩ := (wittSubspaceDef_1062 h).surjective i
  rcases t with a | a
  · rw [witt_subspace_eq_lem_710, update_of_ne (by simp), witt_subspace_eq_lem_710]
  · rw [witt_subspace_eq_lem_1356]
    by_cases ha : a = j
    · subst ha
      simp
    · rw [update_of_ne ha, update_of_ne (by simpa using ha), witt_subspace_eq_lem_1356]

theorem inj_prop_lem_120 {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (hf : Injective f) (hg : Injective g) (hfg : ∀ a b, f a ≠ g b) : Injective (wittSubspaceDef_106 h f g) := by
  intro i j hij
  obtain ⟨x, rfl⟩ := (wittSubspaceDef_1062 h).surjective i
  obtain ⟨y, rfl⟩ := (wittSubspaceDef_1062 h).surjective j
  congr 1
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [witt_subspace_eq_lem_710, witt_subspace_eq_lem_1356] at hij
  · rw [hf hij]
  · exact absurd hij (hfg a b)
  · exact absurd hij.symm (hfg b a)
  · rw [hg hij]

theorem inj_not_lem_2 {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (a : Fin k) (b : Fin m) (hab : f a = g b) : ¬ Injective (wittSubspaceDef_106 h f g) := fun hinj =>
  Sum.inl_ne_inr ((wittSubspaceDef_1062 h).injective (hinj (by rw [witt_subspace_eq_lem_710, witt_subspace_eq_lem_1356, hab])))

theorem matrix_det_eq_zero_of_inj_lem (u : Fin n → Fin n → K) {γ : Fin n → Fin n} (hγ : ¬ Injective γ) :
    (Matrix.of (u ∘ γ)).det = 0 := by
  obtain ⟨i, j, hij, coeff_ne_zero_of_val_lem⟩ : ∃ i j, γ i = γ j ∧ i ≠ j := by
    by_contra hc
    push Not at hc
    exact hγ hc
  exact det_zero_of_row_eq coeff_ne_zero_of_val_lem (by funext l; simp [hij])

theorem matrix_det_ne_zero_of_lin_indep_inj_lem {u : Fin n → Fin n → K} (hu : LinearIndependent K u) {γ : Fin n → Fin n}
    (hγ : Injective γ) : (Matrix.of (u ∘ γ)).det ≠ 0 := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective γ (Finite.injective_iff_bijective.mp hγ)
  have hM : Matrix.of (u ∘ γ) = (Matrix.of u).submatrix σ id := rfl
  have hunit : IsUnit (Matrix.of u) := Matrix.linearIndependent_rows_iff_isUnit.mp hu
  rw [hM, det_permute]
  refine mul_ne_zero ?_ ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def matrixDetDef_8 (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) : K :=
  (Matrix.of (wittSubspaceDef_106 h w v)).det

theorem matrix_det_eq_lem_62 [DecidableEq (Fin m)] (h : k + m = n) (w : Fin k → Fin n → K)
    (v : Fin m → Fin n → K) (j : Fin m) (x : Fin n → K) :
    matrixDetDef_8 h w (update v j x) =
      (updateRow (Matrix.of (wittSubspaceDef_106 h w v)) (wittSubspaceDef_1062 h (Sum.inr j)) x).det := by
  rw [matrixDetDef_8, witt_subspace_eq_lem_1082]
  rfl

def wittSubspaceDef_128 (h : k + m = n) (w : Fin k → Fin n → K) : (Fin n → K) [⋀^Fin m]→ₗ[K] K where
  toFun v := matrixDetDef_8 h w v
  map_update_add' v j x y := by
    rw [matrix_det_eq_lem_62, matrix_det_eq_lem_62, matrix_det_eq_lem_62, det_updateRow_add]
  map_update_smul' v j c x := by
    rw [matrix_det_eq_lem_62, matrix_det_eq_lem_62, det_updateRow_smul, smul_eq_mul]
  map_eq_zero_of_eq' v i j core_arithmetic_eq_lem_15176 hij := by
    refine det_zero_of_row_eq (i := wittSubspaceDef_1062 h (Sum.inr i)) (j := wittSubspaceDef_1062 h (Sum.inr j))
      (by simpa using hij) ?_
    show wittSubspaceDef_106 h w v _ = wittSubspaceDef_106 h w v _
    rw [witt_subspace_eq_lem_1356, witt_subspace_eq_lem_1356, core_arithmetic_eq_lem_15176]

theorem matrix_det_eq_lem_82 (h : k + m = n) (u : Fin n → Fin n → K) (α : Fin k → Fin n)
    (β : Fin m → Fin n) :
    matrixDetDef_8 h (fun a => u (α a)) (fun b => u (β b)) = (Matrix.of (u ∘ wittSubspaceDef_106 h α β)).det := by
  unfold matrixDetDef_8
  congr 1
  ext i j
  obtain ⟨t, rfl⟩ := (wittSubspaceDef_1062 h).surjective i
  rcases t with a | a <;> simp [Matrix.of_apply, witt_subspace_eq_lem_710, witt_subspace_eq_lem_1356]

theorem witt_subspace_eq_zero_lem_166 (h : k + m = n) (u : Fin n → Fin n → K) {α : Fin k → Fin n}
    {β : Fin m → Fin n} (a : Fin k) (b : Fin m) (hab : α a = β b) :
    matrixDetDef_8 h (fun a => u (α a)) (fun b => u (β b)) = 0 := by
  rw [matrix_det_eq_lem_82]
  exact matrix_det_eq_zero_of_inj_lem u (inj_not_lem_2 h a b hab)

theorem witt_subspace_ne_zero_of_lin_indep_inj_lem (h : k + m = n) {u : Fin n → Fin n → K} (hu : LinearIndependent K u)
    {α : Fin k → Fin n} {β : Fin m → Fin n} (hα : Injective α) (hβ : Injective β)
    (hαβ : ∀ a b, α a ≠ β b) : matrixDetDef_8 h (fun a => u (α a)) (fun b => u (β b)) ≠ 0 := by
  rw [matrix_det_eq_lem_82]
  exact matrix_det_ne_zero_of_lin_indep_inj_lem hu (inj_prop_lem_120 h hα hβ hαβ)

theorem matrix_linear_eq_lem_2834 {s : ℕ} (I : Fin (n.choose s)) : Injective (matrixDef_912 n s I) := by
  unfold matrixDef_912
  exact (Finset.orderEmbOfFin _ _).injective

theorem witt_subspace_eq_lem_142 {s : ℕ} (I : Fin (n.choose s)) :
    Set.range (matrixDef_912 n s I) = ↑((cardDef_70 n s).symm I).1 := by
  unfold matrixDef_912
  exact Finset.range_orderEmbOfFin _ _

theorem witt_subspace_eq_lem_2912 {s : ℕ} {I J : Fin (n.choose s)}
    (hIJ : ∀ c, matrixDef_912 n s I c ∈ Set.range (matrixDef_912 n s J)) : I = J := by
  have hsub : ((cardDef_70 n s).symm I).1 ⊆ ((cardDef_70 n s).symm J).1 := by
    intro x hx
    have hx' : x ∈ Set.range (matrixDef_912 n s I) := by
      rw [witt_subspace_eq_lem_142]
      exact Finset.mem_coe.mpr hx
    obtain ⟨c, rfl⟩ := hx'
    have hc := hIJ c
    rw [witt_subspace_eq_lem_142] at hc
    exact Finset.mem_coe.mp hc
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [((cardDef_70 n s).symm I).2, ((cardDef_70 n s).symm J).2])
  exact (cardDef_70 n s).symm.injective (Subtype.ext heq)

theorem witt_subspace_exists_of_inj_lem_2 {b : Fin m → Fin n} (hb : Injective b) :
    ∃ (I : Fin (n.choose m)) (σ : Equiv.Perm (Fin m)), ∀ c, b c = matrixDef_912 n m I (σ c) := by
  classical
  let S : cardDef_36 n m := ⟨Finset.univ.image b, by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]⟩
  have hr : Set.range (matrixDef_912 n m (cardDef_70 n m S)) = Set.range b := by
    rw [witt_subspace_eq_lem_142, Equiv.symm_apply_apply]
    simp [S]
  have hmem : ∀ c, ∃ d, matrixDef_912 n m (cardDef_70 n m S) d = b c := fun c => by
    have hc : b c ∈ Set.range (matrixDef_912 n m (cardDef_70 n m S)) := hr ▸ Set.mem_range_self c
    exact hc
  choose σ₀ h_step_hyp_41162 using hmem
  have hinj : Injective σ₀ := fun c c' hcc => hb (by rw [← h_step_hyp_41162 c, ← h_step_hyp_41162 c', hcc])
  exact ⟨cardDef_70 n m S, Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hinj),
    fun c => (h_step_hyp_41162 c).symm⟩

theorem witt_subspace_eq_lem_1204 (I : Fin (n.choose m)) :
    finrankSubmoduleMatrixDef (fun c => (Pi.single (matrixDef_912 n m I c) 1 : Fin n → K)) = Pi.single I 1 := by
  classical
  funext J
  by_cases matrix_eq_zero_lem_168 : J = I
  · subst matrix_eq_zero_lem_168
    have h1 : (Matrix.of fun a b => (Pi.single (matrixDef_912 n m J b) (1 : K) : Fin n → K)
        (matrixDef_912 n m J a)) = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [Pi.single_apply, (matrix_linear_eq_lem_2834 J).eq_iff, hab, Ne.symm hab]
    simp only [finrankSubmoduleMatrixDef, h1, det_one, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne matrix_eq_zero_lem_168]
    obtain ⟨c, hc⟩ : ∃ c, matrixDef_912 n m I c ∉ Set.range (matrixDef_912 n m J) := by
      by_contra hcon
      push Not at hcon
      exact matrix_eq_zero_lem_168 (witt_subspace_eq_lem_2912 hcon).symm
    exact det_eq_zero_of_column_eq_zero c fun a =>
      Pi.single_eq_of_ne (fun hac => hc ⟨a, hac⟩) _

def wittSubspaceDef_196 (h : k + m = n) (w : Fin k → Fin n → K) : Fin (n.choose m) → K :=
  fun J => matrixDetDef_8 h w fun a => Pi.single (matrixDef_912 n m J a) 1

def matrixDetDef_54 (I : Fin (n.choose m)) : (Fin n → K) [⋀^Fin m]→ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin m → K) [⋀^Fin m]→ₗ[K] K).compLinearMap
    (LinearMap.funLeft K K (matrixDef_912 n m I))

theorem witt_subspace_eq_lem_2526 (I : Fin (n.choose m)) (v : Fin m → Fin n → K) :
    matrixDetDef_54 I v = finrankSubmoduleMatrixDef v I := by
  rw [finrankSubmoduleMatrixDef, ← det_transpose]
  rfl

theorem sum_mem_lem_1012 {ι : Type} (s : Finset ι) (f : ι → (Fin n → K) [⋀^Fin m]→ₗ[K] K)
    (v : Fin m → Fin n → K) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, AlternatingMap.add_apply, ih]

theorem witt_subspace_eq_lem_2824 (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) :
    wittSubspaceDef_196 h w ⬝ᵥ finrankSubmoduleMatrixDef v = matrixDetDef_8 h w v := by
  classical
  have key : (∑ I, wittSubspaceDef_196 h w I • matrixDetDef_54 I) = wittSubspaceDef_128 h w := by
    refine (Pi.basisFun K (Fin n)).ext_alternating fun b hb => ?_
    simp only [Pi.basisFun_apply]
    obtain ⟨I, σ, hσ⟩ := witt_subspace_exists_of_inj_lem_2 hb
    have core_arithmetic_eq_lem_15176 : (fun c => (Pi.single (b c) (1 : K) : Fin n → K)) =
        (fun c => (Pi.single (matrixDef_912 n m I c) (1 : K) : Fin n → K)) ∘ σ := by
      funext c
      simp [hσ]
    rw [core_arithmetic_eq_lem_15176, AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    rw [sum_mem_lem_1012]
    simp only [AlternatingMap.smul_apply, witt_subspace_eq_lem_2526, witt_subspace_eq_lem_1204, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have core_arithmetic_eq_lem_15176 := congrArg (fun f : (Fin n → K) [⋀^Fin m]→ₗ[K] K => f v) key
  simp only [sum_mem_lem_1012, AlternatingMap.smul_apply, witt_subspace_eq_lem_2526, smul_eq_mul] at core_arithmetic_eq_lem_15176
  exact core_arithmetic_eq_lem_15176

def wittSubspaceDef_66 (h : k + m = n) : cardDef_36 n m ≃ cardDef_36 n k where
  toFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  invFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  left_inv S := Subtype.ext (compl_compl _)
  right_inv S := Subtype.ext (compl_compl _)

def wittSubspaceDef_540 (h : k + m = n) : Fin (n.choose m) ≃ Fin (n.choose k) :=
  (cardDef_70 n m).symm.trans ((wittSubspaceDef_66 h).trans (cardDef_70 n k))

theorem witt_subspace_eq_lem_954 (h : k + m = n) (J : Fin (n.choose m)) :
    Set.range (matrixDef_912 n k (wittSubspaceDef_540 h J)) = (Set.range (matrixDef_912 n m J))ᶜ := by
  rw [witt_subspace_eq_lem_142, witt_subspace_eq_lem_142]
  simp [wittSubspaceDef_540, wittSubspaceDef_66]

theorem witt_subspace_eq_lem_2310 (h : k + m = n) (w : Fin k → Fin n → K) (J : Fin (n.choose m)) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ wittSubspaceDef_196 h w J = ε * finrankSubmoduleMatrixDef w (wittSubspaceDef_540 h J) := by
  classical
  have hdisj : ∀ a b, matrixDef_912 n k (wittSubspaceDef_540 h J) a ≠ matrixDef_912 n m J b := by
    intro a b hab
    have h1 : matrixDef_912 n k (wittSubspaceDef_540 h J) a ∈ (Set.range (matrixDef_912 n m J))ᶜ := by
      rw [← witt_subspace_eq_lem_954 h]
      exact ⟨a, rfl⟩
    exact h1 ⟨b, hab.symm⟩
  have hinj : Injective (wittSubspaceDef_106 h (matrixDef_912 n k (wittSubspaceDef_540 h J)) (matrixDef_912 n m J)) :=
    inj_prop_lem_120 h (matrix_linear_eq_lem_2834 _) (matrix_linear_eq_lem_2834 _) hdisj
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  let M : Matrix (Fin n) (Fin n) K :=
    Matrix.of (wittSubspaceDef_106 h w fun a => Pi.single (matrixDef_912 n m J a) 1)
  have h_eq_hyp_4536 : (M.submatrix id τ).submatrix (wittSubspaceDef_1062 h) (wittSubspaceDef_1062 h) =
      Matrix.fromBlocks (Matrix.of fun a b => w a (matrixDef_912 n k (wittSubspaceDef_540 h J) b))
        (Matrix.of fun a b => w a (matrixDef_912 n m J b)) 0 1 := by
    ext (a | a) (b | b)
    · simp [M, τ, witt_subspace_eq_lem_710]
    · simp [M, τ, witt_subspace_eq_lem_710, witt_subspace_eq_lem_1356]
    · simp [M, τ, witt_subspace_eq_lem_710, witt_subspace_eq_lem_1356, Pi.single_apply, hdisj b a]
    · by_cases hab : a = b
      · subst hab
        simp [M, τ, witt_subspace_eq_lem_1356]
      · simp [M, τ, witt_subspace_eq_lem_1356, Pi.single_apply, (matrix_linear_eq_lem_2834 J).eq_iff, hab,
          Ne.symm hab, Matrix.one_apply]
  have diff_det_eq_of_matrix_lem_6 : ((Equiv.Perm.sign τ : ℤ) : K) * M.det = finrankSubmoduleMatrixDef w (wittSubspaceDef_540 h J) := by
    rw [← det_permute', ← det_submatrix_equiv_self (wittSubspaceDef_1062 h), h_eq_hyp_4536, det_fromBlocks_zero₂₁,
      det_one, mul_one, finrankSubmoduleMatrixDef, ← det_transpose]
    rfl
  have hsq : ((Equiv.Perm.sign τ : ℤ) : K) * ((Equiv.Perm.sign τ : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine ⟨((Equiv.Perm.sign τ : ℤ) : K), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
  · rw [← diff_det_eq_of_matrix_lem_6, ← mul_assoc, hsq, one_mul]
    rfl

section Height
variable [NumberField K]

theorem witt_subspace_eq_lem_2708 {a b : ℕ} (c : Fin a ≃ Fin b) (ε : Fin a → K)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : Fin b → K) :
    affineHeight (fun i => ε i * x (c i)) = affineHeight x := by
  have habs : ∀ (f : AbsoluteValue K ℝ) i, f (ε i * x (c i)) = f (x (c i)) := by
    intro f i
    rcases hε i with he | he <;> simp [he, AbsoluteValue.map_neg]
  have h1 : ∀ w : InfinitePlace K, infiniteNorm w (fun i => ε i * x (c i)) = infiniteNorm w x := by
    intro w
    unfold infiniteNorm
    simp only [InfinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => w.1 (x j))
  have h2 : ∀ v : FinitePlace K, finiteNorm v (fun i => ε i * x (c i)) = finiteNorm v x := by
    intro v
    unfold finiteNorm
    simp only [FinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => v.val (x j))
  simp only [affineHeight, relativeLogHeight, h1, h2]

end Height

theorem card_le_lem_252 (n k : ℕ) :
    (Finset.univ.filter fun i : Fin n => k ≤ i.val).card = n - k := by
  have mvpoly_poly_coeff_eq_lem_106 : (Finset.univ.filter fun i : Fin n => k ≤ i.val).map Fin.valEmbedding =
      Finset.Ico k n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, mvpoly_poly_coeff_eq_lem_106, Nat.card_Ico]

theorem lin_indep_eq_lem_26 (h : k + m = n) {u : Fin n → Fin n → K}
    (hu : LinearIndependent K u) :
    LinearIndependent K (fun J : cardDef_36 n m => finrankSubmoduleMatrixDef fun a => u (J.1.orderEmbOfFin J.2 a)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg S
  have hφ := congrArg (fun z => wittSubspaceDef_196 h (fun a => u ((wittSubspaceDef_66 h S).1.orderEmbOfFin
    (wittSubspaceDef_66 h S).2 a)) ⬝ᵥ z) hg
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, witt_subspace_eq_lem_2824,
    smul_eq_mul] at hφ
  have h_mem_hyp_1054 : ∀ x, x ∈ (wittSubspaceDef_66 h S).1 ↔ x ∉ S.1 := fun x => Finset.mem_compl
  rw [Finset.sum_eq_single S] at hφ
  · refine (mul_eq_zero.mp hφ).resolve_right (witt_subspace_ne_zero_of_lin_indep_inj_lem h hu
      (Finset.orderEmbOfFin _ _).injective (Finset.orderEmbOfFin _ _).injective fun a b hab => ?_)
    have ha := (h_mem_hyp_1054 _).mp
      (Finset.orderEmbOfFin_mem (wittSubspaceDef_66 h S).1 (wittSubspaceDef_66 h S).2 a)
    exact ha (by rw [hab]; exact Finset.orderEmbOfFin_mem S.1 S.2 b)
  · intro T _ hTS
    obtain ⟨t, htT, htS⟩ : ∃ t ∈ T.1, t ∉ S.1 := by
      by_contra hcon
      push Not at hcon
      exact hTS (Subtype.ext (Finset.eq_of_subset_of_card_le hcon (by rw [S.2, T.2])))
    have core_arithmetic_eq_lem_1284 : t ∈ Set.range ((wittSubspaceDef_66 h S).1.orderEmbOfFin (wittSubspaceDef_66 h S).2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ((h_mem_hyp_1054 t).mpr htS)
    have polynomial_rings_eq_lem_2624 : t ∈ Set.range (T.1.orderEmbOfFin T.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr htT
    obtain ⟨a, ha⟩ := core_arithmetic_eq_lem_1284
    obtain ⟨b, hb⟩ := polynomial_rings_eq_lem_2624
    rw [witt_subspace_eq_zero_lem_166 h u a b (ha.trans hb.symm), mul_zero]
  · intro hS
    exact absurd (Finset.mem_univ S) hS

end WittSubspaceHeightNs

open WittSubspaceHeightNs in
theorem witt_subspace_eq_lem_1148 : LinIndepCardStruct2 := by
  intro K _ _ n k hk u hu
  classical
  have h : k + (n - k) = n := by omega
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : cardDef_36 n (n - k),
      J₀.1 = Finset.univ.filter fun i : Fin n => k ≤ i.val :=
    ⟨⟨_, card_le_lem_252 n k⟩, rfl⟩
  let P : Finset (cardDef_36 n (n - k)) := Finset.univ.filter fun J => ∃ i ∈ J.1, i.val < k
  have hP : P = Finset.univ.erase J₀ := by
    ext J
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨i, hi, hik⟩ matrix_eq_zero_lem_168
      rw [matrix_eq_zero_lem_168, hJ₀, Finset.mem_filter] at hi
      omega
    · intro coeff_ne_zero_of_val_lem
      by_contra hcon
      push Not at hcon
      refine coeff_ne_zero_of_val_lem (Subtype.ext (Finset.eq_of_subset_of_card_le (fun i hi => ?_)
        (by rw [J.2, J₀.2])))
      rw [hJ₀, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hcon i hi⟩
  have hcard : P.card = n.choose (n - k) - 1 := by
    rw [hP, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset_len, Fintype.card_fin]
  let e : Fin (n.choose (n - k) - 1) ≃ P := (Finset.equivFinOfCardEq hcard).symm
  have h_step_hyp_35970 : ∀ c, ∃ i ∈ (e c).1.1, i.val < k := fun c => (Finset.mem_filter.mp (e c).2).2
  refine ⟨wittSubspaceDef_196 h (wittSubspaceDef_278 u k hk.le),
    fun c => finrankSubmoduleMatrixDef fun a => u ((e c).1.1.orderEmbOfFin (e c).1.2 a), ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro h0
    have coeff_ne_zero_of_val_lem := witt_subspace_ne_zero_of_lin_indep_inj_lem h hu (α := Fin.castLE hk.le)
      (β := J₀.1.orderEmbOfFin J₀.2) (Fin.castLE_injective _) (Finset.orderEmbOfFin _ _).injective
      fun a b hab => by
        have hmem : ∀ x ∈ J₀.1, k ≤ x.val := fun x hx => by
          rw [hJ₀, Finset.mem_filter] at hx
          exact hx.2
        have hb := hmem _ (Finset.orderEmbOfFin_mem J₀.1 J₀.2 b)
        rw [← hab] at hb
        simp only [Fin.coe_castLE] at hb
        omega
    apply coeff_ne_zero_of_val_lem
    have hd := witt_subspace_eq_lem_2824 h (wittSubspaceDef_278 u k hk.le)
      (fun a => u (J₀.1.orderEmbOfFin J₀.2 a))
    rw [h0, zero_dotProduct] at hd
    exact hd.symm
  ·
    choose ε hε hξ using witt_subspace_eq_lem_2310 h (wittSubspaceDef_278 u k hk.le)
    rw [show wittSubspaceDef_196 h (wittSubspaceDef_278 u k hk.le) =
      fun J => ε J * finrankSubmoduleMatrixDef (wittSubspaceDef_278 u k hk.le) (wittSubspaceDef_540 h J) from funext hξ]
    exact witt_subspace_eq_lem_2708 (wittSubspaceDef_540 h) ε hε _
  ·
    exact (lin_indep_eq_lem_26 h hu).comp (fun c => (e c).1)
      fun c c' hcc => e.injective (Subtype.ext hcc)
  ·
    intro c
    refine (witt_subspace_eq_lem_2824 h _ _).trans ?_
    obtain ⟨i, h_step_hyp_1844, hik⟩ := h_step_hyp_35970 c
    have hi : i ∈ Set.range ((e c).1.1.orderEmbOfFin (e c).1.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr h_step_hyp_1844
    obtain ⟨b, hb⟩ := hi
    exact witt_subspace_eq_zero_lem_166 h u (α := Fin.castLE hk.le) ⟨i.val, hik⟩ b
      (by rw [hb]; exact Fin.ext rfl)
  · intro c
    exact ⟨(e c).1.1, (e c).1.2, h_step_hyp_35970 c, rfl⟩

end ExplicitBounds.WittSubspaceNs696
