import Proofs.Galois.GaloisNumberFieldPlace7
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField Matrix Function

namespace AuxNs2415

variable {K : Type} [Field K] {n k m : ℕ}

def auxDef_14251 (h : k + m = n) : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr h)

def auxDef_1040 {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) : Fin n → X :=
  fun i => Sum.elim f g ((auxDef_14251 h).symm i)

theorem aux_sym_2459 {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin k) :
    auxDef_1040 h f g (auxDef_14251 h (Sum.inl a)) = f a := by
  simp [auxDef_1040]

theorem aux_sym_4407 {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin m) :
    auxDef_1040 h f g (auxDef_14251 h (Sum.inr a)) = g a := by
  simp [auxDef_1040]

theorem aux_eq_lem_5213 {X : Type} [DecidableEq (Fin m)] (h : k + m = n) (f : Fin k → X)
    (g : Fin m → X) (j : Fin m) (x : X) :
    auxDef_1040 h f (update g j x) = update (auxDef_1040 h f g) (auxDef_14251 h (Sum.inr j)) x := by
  funext i
  obtain ⟨t, rfl⟩ := (auxDef_14251 h).surjective i
  rcases t with a | a
  · rw [aux_sym_2459, update_of_ne (by simp), aux_sym_2459]
  · rw [aux_sym_4407]
    by_cases ha : a = j
    · subst ha
      simp
    · rw [update_of_ne ha, update_of_ne (by simpa using ha), aux_sym_4407]

theorem aux_injective_lem_188 {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (hf : Injective f) (hg : Injective g) (hfg : ∀ a b, f a ≠ g b) : Injective (auxDef_1040 h f g) := by
  intro i j hij
  obtain ⟨x, rfl⟩ := (auxDef_14251 h).surjective i
  obtain ⟨y, rfl⟩ := (auxDef_14251 h).surjective j
  congr 1
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [aux_sym_2459, aux_sym_4407] at hij
  · rw [hf hij]
  · exact absurd hij (hfg a b)
  · exact absurd hij.symm (hfg b a)
  · rw [hg hij]

theorem aux_injective_lem_150 {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (a : Fin k) (b : Fin m) (hab : f a = g b) : ¬ Injective (auxDef_1040 h f g) := fun hinj =>
  Sum.inl_ne_inr ((auxDef_14251 h).injective (hinj (by rw [aux_sym_2459, aux_sym_4407, hab])))

theorem matrix_det_eq_zero_lem_2 (u : Fin n → Fin n → K) {γ : Fin n → Fin n} (hγ : ¬ Injective γ) :
    (Matrix.of (u ∘ γ)).det = 0 := by
  obtain ⟨i, j, hij, aux_sym_8036⟩ : ∃ i j, γ i = γ j ∧ i ≠ j := by
    by_contra hc
    push Not at hc
    exact hγ hc
  exact det_zero_of_row_eq aux_sym_8036 (by funext l; simp [hij])

theorem matrix_det_ne_zero_of_lin_indep_lem_3 {u : Fin n → Fin n → K} (hu : LinearIndependent K u) {γ : Fin n → Fin n}
    (hγ : Injective γ) : (Matrix.of (u ∘ γ)).det ≠ 0 := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective γ (Finite.injective_iff_bijective.mp hγ)
  have hM : Matrix.of (u ∘ γ) = (Matrix.of u).submatrix σ id := rfl
  have hunit : IsUnit (Matrix.of u) := Matrix.linearIndependent_rows_iff_isUnit.mp hu
  rw [hM, det_permute]
  refine mul_ne_zero ?_ ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def matrixDetDef_4 (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) : K :=
  (Matrix.of (auxDef_1040 h w v)).det

theorem matrix_det_lem_10 [DecidableEq (Fin m)] (h : k + m = n) (w : Fin k → Fin n → K)
    (v : Fin m → Fin n → K) (j : Fin m) (x : Fin n → K) :
    matrixDetDef_4 h w (update v j x) =
      (updateRow (Matrix.of (auxDef_1040 h w v)) (auxDef_14251 h (Sum.inr j)) x).det := by
  rw [matrixDetDef_4, aux_eq_lem_5213]
  rfl

def linearMapDef_12 (h : k + m = n) (w : Fin k → Fin n → K) : (Fin n → K) [⋀^Fin m]→ₗ[K] K where
  toFun v := matrixDetDef_4 h w v
  map_update_add' v j x y := by
    rw [matrix_det_lem_10, matrix_det_lem_10, matrix_det_lem_10, det_updateRow_add]
  map_update_smul' v j c x := by
    rw [matrix_det_lem_10, matrix_det_lem_10, det_updateRow_smul, smul_eq_mul]
  map_eq_zero_of_eq' v i j aux_sym_6589 hij := by
    refine det_zero_of_row_eq (i := auxDef_14251 h (Sum.inr i)) (j := auxDef_14251 h (Sum.inr j))
      (by simpa using hij) ?_
    show auxDef_1040 h w v _ = auxDef_1040 h w v _
    rw [aux_sym_4407, aux_sym_4407, aux_sym_6589]

theorem matrix_det_eq_lem_33 (h : k + m = n) (u : Fin n → Fin n → K) (α : Fin k → Fin n)
    (β : Fin m → Fin n) :
    matrixDetDef_4 h (fun a => u (α a)) (fun b => u (β b)) = (Matrix.of (u ∘ auxDef_1040 h α β)).det := by
  unfold matrixDetDef_4
  congr 1
  ext i j
  obtain ⟨t, rfl⟩ := (auxDef_14251 h).surjective i
  rcases t with a | a <;> simp [Matrix.of_apply, aux_sym_2459, aux_sym_4407]

theorem aux_eq_zero_lem_1269 (h : k + m = n) (u : Fin n → Fin n → K) {α : Fin k → Fin n}
    {β : Fin m → Fin n} (a : Fin k) (b : Fin m) (hab : α a = β b) :
    matrixDetDef_4 h (fun a => u (α a)) (fun b => u (β b)) = 0 := by
  rw [matrix_det_eq_lem_33]
  exact matrix_det_eq_zero_lem_2 u (aux_injective_lem_150 h a b hab)

theorem ne_zero_of_lin_indep_lem_7 (h : k + m = n) {u : Fin n → Fin n → K} (hu : LinearIndependent K u)
    {α : Fin k → Fin n} {β : Fin m → Fin n} (hα : Injective α) (hβ : Injective β)
    (hαβ : ∀ a b, α a ≠ β b) : matrixDetDef_4 h (fun a => u (α a)) (fun b => u (β b)) ≠ 0 := by
  rw [matrix_det_eq_lem_33]
  exact matrix_det_ne_zero_of_lin_indep_lem_3 hu (aux_injective_lem_188 h hα hβ hαβ)

theorem aux_lem_6785 {s : ℕ} (I : Fin (n.choose s)) : Injective (aux_decl_1017 n s I) := by
  unfold aux_decl_1017
  exact (Finset.orderEmbOfFin _ _).injective

theorem aux_eq_lem_867 {s : ℕ} (I : Fin (n.choose s)) :
    Set.range (aux_decl_1017 n s I) = ↑((auxDef_9226 n s).symm I).1 := by
  unfold aux_decl_1017
  exact Finset.range_orderEmbOfFin _ _

theorem aux_eq_lem_13590 {s : ℕ} {I J : Fin (n.choose s)}
    (hIJ : ∀ c, aux_decl_1017 n s I c ∈ Set.range (aux_decl_1017 n s J)) : I = J := by
  have hsub : ((auxDef_9226 n s).symm I).1 ⊆ ((auxDef_9226 n s).symm J).1 := by
    intro x hx
    have hx' : x ∈ Set.range (aux_decl_1017 n s I) := by
      rw [aux_eq_lem_867]
      exact Finset.mem_coe.mpr hx
    obtain ⟨c, rfl⟩ := hx'
    have hc := hIJ c
    rw [aux_eq_lem_867] at hc
    exact Finset.mem_coe.mp hc
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [((auxDef_9226 n s).symm I).2, ((auxDef_9226 n s).symm J).2])
  exact (auxDef_9226 n s).symm.injective (Subtype.ext heq)

theorem aux_eq_lem_12924 {b : Fin m → Fin n} (hb : Injective b) :
    ∃ (I : Fin (n.choose m)) (σ : Equiv.Perm (Fin m)), ∀ c, b c = aux_decl_1017 n m I (σ c) := by
  classical
  let S : finsetCardDef_28 n m := ⟨Finset.univ.image b, by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]⟩
  have hr : Set.range (aux_decl_1017 n m (auxDef_9226 n m S)) = Set.range b := by
    rw [aux_eq_lem_867, Equiv.symm_apply_apply]
    simp [S]
  have hmem : ∀ c, ∃ d, aux_decl_1017 n m (auxDef_9226 n m S) d = b c := fun c => by
    have hc : b c ∈ Set.range (aux_decl_1017 n m (auxDef_9226 n m S)) := hr ▸ Set.mem_range_self c
    exact hc
  choose σ₀ h_step_36334 using hmem
  have hinj : Injective σ₀ := fun c c' hcc => hb (by rw [← h_step_36334 c, ← h_step_36334 c', hcc])
  exact ⟨auxDef_9226 n m S, Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hinj),
    fun c => (h_step_36334 c).symm⟩

theorem aux_eq_lem_5763 (I : Fin (n.choose m)) :
    aux_sym_245 (fun c => (Pi.single (aux_decl_1017 n m I c) 1 : Fin n → K)) = Pi.single I 1 := by
  classical
  funext J
  by_cases aux_sym_5952 : J = I
  · subst aux_sym_5952
    have h1 : (Matrix.of fun a b => (Pi.single (aux_decl_1017 n m J b) (1 : K) : Fin n → K)
        (aux_decl_1017 n m J a)) = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [Pi.single_apply, (aux_lem_6785 J).eq_iff, hab, Ne.symm hab]
    simp only [aux_sym_245, h1, det_one, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne aux_sym_5952]
    obtain ⟨c, hc⟩ : ∃ c, aux_decl_1017 n m I c ∉ Set.range (aux_decl_1017 n m J) := by
      by_contra hcon
      push Not at hcon
      exact aux_sym_5952 (aux_eq_lem_13590 hcon).symm
    exact det_eq_zero_of_column_eq_zero c fun a =>
      Pi.single_eq_of_ne (fun hac => hc ⟨a, hac⟩) _

def auxDef_2128 (h : k + m = n) (w : Fin k → Fin n → K) : Fin (n.choose m) → K :=
  fun J => matrixDetDef_4 h w fun a => Pi.single (aux_decl_1017 n m J a) 1

def matrixLinearMapDef_21 (I : Fin (n.choose m)) : (Fin n → K) [⋀^Fin m]→ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin m → K) [⋀^Fin m]→ₗ[K] K).compLinearMap
    (LinearMap.funLeft K K (aux_decl_1017 n m I))

theorem aux_eq_lem_11668 (I : Fin (n.choose m)) (v : Fin m → Fin n → K) :
    matrixLinearMapDef_21 I v = aux_sym_245 v I := by
  rw [aux_sym_245, ← det_transpose]
  rfl

theorem sum_eq_of_linear_map_finset_lem_3 {ι : Type} (s : Finset ι) (f : ι → (Fin n → K) [⋀^Fin m]→ₗ[K] K)
    (v : Fin m → Fin n → K) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, AlternatingMap.add_apply, ih]

theorem aux_eq_lem_13189 (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) :
    auxDef_2128 h w ⬝ᵥ aux_sym_245 v = matrixDetDef_4 h w v := by
  classical
  have key : (∑ I, auxDef_2128 h w I • matrixLinearMapDef_21 I) = linearMapDef_12 h w := by
    refine (Pi.basisFun K (Fin n)).ext_alternating fun b hb => ?_
    simp only [Pi.basisFun_apply]
    obtain ⟨I, σ, hσ⟩ := aux_eq_lem_12924 hb
    have aux_sym_6589 : (fun c => (Pi.single (b c) (1 : K) : Fin n → K)) =
        (fun c => (Pi.single (aux_decl_1017 n m I c) (1 : K) : Fin n → K)) ∘ σ := by
      funext c
      simp [hσ]
    rw [aux_sym_6589, AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    rw [sum_eq_of_linear_map_finset_lem_3]
    simp only [AlternatingMap.smul_apply, aux_eq_lem_11668, aux_eq_lem_5763, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have aux_sym_6589 := congrArg (fun f : (Fin n → K) [⋀^Fin m]→ₗ[K] K => f v) key
  simp only [sum_eq_of_linear_map_finset_lem_3, AlternatingMap.smul_apply, aux_eq_lem_11668, smul_eq_mul] at aux_sym_6589
  exact aux_sym_6589

def finsetDef_27 (h : k + m = n) : finsetCardDef_28 n m ≃ finsetCardDef_28 n k where
  toFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  invFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  left_inv S := Subtype.ext (compl_compl _)
  right_inv S := Subtype.ext (compl_compl _)

def auxDef_6987 (h : k + m = n) : Fin (n.choose m) ≃ Fin (n.choose k) :=
  (auxDef_9226 n m).symm.trans ((finsetDef_27 h).trans (auxDef_9226 n k))

theorem aux_eq_lem_4554 (h : k + m = n) (J : Fin (n.choose m)) :
    Set.range (aux_decl_1017 n k (auxDef_6987 h J)) = (Set.range (aux_decl_1017 n m J))ᶜ := by
  rw [aux_eq_lem_867, aux_eq_lem_867]
  simp [auxDef_6987, finsetDef_27]

theorem aux_eq_lem_10728 (h : k + m = n) (w : Fin k → Fin n → K) (J : Fin (n.choose m)) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ auxDef_2128 h w J = ε * aux_sym_245 w (auxDef_6987 h J) := by
  classical
  have hdisj : ∀ a b, aux_decl_1017 n k (auxDef_6987 h J) a ≠ aux_decl_1017 n m J b := by
    intro a b hab
    have h1 : aux_decl_1017 n k (auxDef_6987 h J) a ∈ (Set.range (aux_decl_1017 n m J))ᶜ := by
      rw [← aux_eq_lem_4554 h]
      exact ⟨a, rfl⟩
    exact h1 ⟨b, hab.symm⟩
  have hinj : Injective (auxDef_1040 h (aux_decl_1017 n k (auxDef_6987 h J)) (aux_decl_1017 n m J)) :=
    aux_injective_lem_188 h (aux_lem_6785 _) (aux_lem_6785 _) hdisj
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  let M : Matrix (Fin n) (Fin n) K :=
    Matrix.of (auxDef_1040 h w fun a => Pi.single (aux_decl_1017 n m J a) 1)
  have h_step_26231 : (M.submatrix id τ).submatrix (auxDef_14251 h) (auxDef_14251 h) =
      Matrix.fromBlocks (Matrix.of fun a b => w a (aux_decl_1017 n k (auxDef_6987 h J) b))
        (Matrix.of fun a b => w a (aux_decl_1017 n m J b)) 0 1 := by
    ext (a | a) (b | b)
    · simp [M, τ, aux_sym_2459]
    · simp [M, τ, aux_sym_2459, aux_sym_4407]
    · simp [M, τ, aux_sym_2459, aux_sym_4407, Pi.single_apply, hdisj b a]
    · by_cases hab : a = b
      · subst hab
        simp [M, τ, aux_sym_4407]
      · simp [M, τ, aux_sym_4407, Pi.single_apply, (aux_lem_6785 J).eq_iff, hab,
          Ne.symm hab, Matrix.one_apply]
  have aux_sym_6395 : ((Equiv.Perm.sign τ : ℤ) : K) * M.det = aux_sym_245 w (auxDef_6987 h J) := by
    rw [← det_permute', ← det_submatrix_equiv_self (auxDef_14251 h), h_step_26231, det_fromBlocks_zero₂₁,
      det_one, mul_one, aux_sym_245, ← det_transpose]
    rfl
  have hsq : ((Equiv.Perm.sign τ : ℤ) : K) * ((Equiv.Perm.sign τ : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine ⟨((Equiv.Perm.sign τ : ℤ) : K), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
  · rw [← aux_sym_6395, ← mul_assoc, hsq, one_mul]
    rfl

section Height
variable [NumberField K]

theorem aux_eq_lem_12572 {a b : ℕ} (c : Fin a ≃ Fin b) (ε : Fin a → K)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : Fin b → K) :
    aux_decl_372 (fun i => ε i * x (c i)) = aux_decl_372 x := by
  have habs : ∀ (f : AbsoluteValue K ℝ) i, f (ε i * x (c i)) = f (x (c i)) := by
    intro f i
    rcases hε i with he | he <;> simp [he, AbsoluteValue.map_neg]
  have h1 : ∀ w : InfinitePlace K, placeISupDef_2 w (fun i => ε i * x (c i)) = placeISupDef_2 w x := by
    intro w
    unfold placeISupDef_2
    simp only [InfinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => w.1 (x j))
  have h2 : ∀ v : FinitePlace K, placeISupDef v (fun i => ε i * x (c i)) = placeISupDef v x := by
    intro v
    unfold placeISupDef
    simp only [FinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => v.val (x j))
  simp only [aux_decl_372, auxDef_2074, h1, h2]

end Height

theorem finset_card_le_lem_18 (n k : ℕ) :
    (Finset.univ.filter fun i : Fin n => k ≤ i.val).card = n - k := by
  have aux_sym_5060 : (Finset.univ.filter fun i : Fin n => k ≤ i.val).map Fin.valEmbedding =
      Finset.Ico k n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, aux_sym_5060, Nat.card_Ico]

theorem lin_indep_lem_26 (h : k + m = n) {u : Fin n → Fin n → K}
    (hu : LinearIndependent K u) :
    LinearIndependent K (fun J : finsetCardDef_28 n m => aux_sym_245 fun a => u (J.1.orderEmbOfFin J.2 a)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg S
  have hφ := congrArg (fun z => auxDef_2128 h (fun a => u ((finsetDef_27 h S).1.orderEmbOfFin
    (finsetDef_27 h S).2 a)) ⬝ᵥ z) hg
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, aux_eq_lem_13189,
    smul_eq_mul] at hφ
  have h_step_13127 : ∀ x, x ∈ (finsetDef_27 h S).1 ↔ x ∉ S.1 := fun x => Finset.mem_compl
  rw [Finset.sum_eq_single S] at hφ
  · refine (mul_eq_zero.mp hφ).resolve_right (ne_zero_of_lin_indep_lem_7 h hu
      (Finset.orderEmbOfFin _ _).injective (Finset.orderEmbOfFin _ _).injective fun a b hab => ?_)
    have ha := (h_step_13127 _).mp
      (Finset.orderEmbOfFin_mem (finsetDef_27 h S).1 (finsetDef_27 h S).2 a)
    exact ha (by rw [hab]; exact Finset.orderEmbOfFin_mem S.1 S.2 b)
  · intro T _ hTS
    obtain ⟨t, htT, htS⟩ : ∃ t ∈ T.1, t ∉ S.1 := by
      by_contra hcon
      push Not at hcon
      exact hTS (Subtype.ext (Finset.eq_of_subset_of_card_le hcon (by rw [S.2, T.2])))
    have aux_sym_799 : t ∈ Set.range ((finsetDef_27 h S).1.orderEmbOfFin (finsetDef_27 h S).2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ((h_step_13127 t).mpr htS)
    have aux_sym_4050 : t ∈ Set.range (T.1.orderEmbOfFin T.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr htT
    obtain ⟨a, ha⟩ := aux_sym_799
    obtain ⟨b, hb⟩ := aux_sym_4050
    rw [aux_eq_zero_lem_1269 h u a b (ha.trans hb.symm), mul_zero]
  · intro hS
    exact absurd (Finset.mem_univ S) hS

end AuxNs2415

open AuxNs2415 in
theorem aux_lem_11065 : numberFieldLinIndepFinsetDef := by
  intro K _ _ n k hk u hu
  classical
  have h : k + (n - k) = n := by omega
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : finsetCardDef_28 n (n - k),
      J₀.1 = Finset.univ.filter fun i : Fin n => k ≤ i.val :=
    ⟨⟨_, finset_card_le_lem_18 n k⟩, rfl⟩
  let P : Finset (finsetCardDef_28 n (n - k)) := Finset.univ.filter fun J => ∃ i ∈ J.1, i.val < k
  have hP : P = Finset.univ.erase J₀ := by
    ext J
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨i, hi, hik⟩ aux_sym_5952
      rw [aux_sym_5952, hJ₀, Finset.mem_filter] at hi
      omega
    · intro aux_sym_8036
      by_contra hcon
      push Not at hcon
      refine aux_sym_8036 (Subtype.ext (Finset.eq_of_subset_of_card_le (fun i hi => ?_)
        (by rw [J.2, J₀.2])))
      rw [hJ₀, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hcon i hi⟩
  have hcard : P.card = n.choose (n - k) - 1 := by
    rw [hP, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset_len, Fintype.card_fin]
  let e : Fin (n.choose (n - k) - 1) ≃ P := (Finset.equivFinOfCardEq hcard).symm
  have h_step_31735 : ∀ c, ∃ i ∈ (e c).1.1, i.val < k := fun c => (Finset.mem_filter.mp (e c).2).2
  refine ⟨auxDef_2128 h (auxDef_3289 u k hk.le),
    fun c => aux_sym_245 fun a => u ((e c).1.1.orderEmbOfFin (e c).1.2 a), ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro h0
    have aux_sym_8036 := ne_zero_of_lin_indep_lem_7 h hu (α := Fin.castLE hk.le)
      (β := J₀.1.orderEmbOfFin J₀.2) (Fin.castLE_injective _) (Finset.orderEmbOfFin _ _).injective
      fun a b hab => by
        have hmem : ∀ x ∈ J₀.1, k ≤ x.val := fun x hx => by
          rw [hJ₀, Finset.mem_filter] at hx
          exact hx.2
        have hb := hmem _ (Finset.orderEmbOfFin_mem J₀.1 J₀.2 b)
        rw [← hab] at hb
        simp only [Fin.coe_castLE] at hb
        omega
    apply aux_sym_8036
    have hd := aux_eq_lem_13189 h (auxDef_3289 u k hk.le)
      (fun a => u (J₀.1.orderEmbOfFin J₀.2 a))
    rw [h0, zero_dotProduct] at hd
    exact hd.symm
  ·
    choose ε hε hξ using aux_eq_lem_10728 h (auxDef_3289 u k hk.le)
    rw [show auxDef_2128 h (auxDef_3289 u k hk.le) =
      fun J => ε J * aux_sym_245 (auxDef_3289 u k hk.le) (auxDef_6987 h J) from funext hξ]
    exact aux_eq_lem_12572 (auxDef_6987 h) ε hε _
  ·
    exact (lin_indep_lem_26 h hu).comp (fun c => (e c).1)
      fun c c' hcc => e.injective (Subtype.ext hcc)
  ·
    intro c
    refine (aux_eq_lem_13189 h _ _).trans ?_
    obtain ⟨i, h_step_1603, hik⟩ := h_step_31735 c
    have hi : i ∈ Set.range ((e c).1.1.orderEmbOfFin (e c).1.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr h_step_1603
    obtain ⟨b, hb⟩ := hi
    exact aux_eq_zero_lem_1269 h u (α := Fin.castLE hk.le) ⟨i.val, hik⟩ b
      (by rw [hb]; exact Fin.ext rfl)
  · intro c
    exact ⟨(e c).1.1, (e c).1.2, h_step_31735 c, rfl⟩

end aux_sym_4781.AuxNs4098
