module
public import Proofs.Derivation.DerivationMvpolyMatrix
public import Proofs.General.AuxLeLemmas21
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly20

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs5464
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs289 aux_sym_5167.V.aux_sym_6479.AuxNs3730.IntermediateFieldDerivationNs17 Matrix

section AuxNs6858
variable {τ K : Type} [Field K]

private theorem aux_sym_10705 (y : τ → K) {a a' : ℕ} {x : K} (h : aux_sym_9536 a y x)
    (ha : a ≤ a') : aux_sym_9536 a' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans ha, hs.trans (Nat.pow_le_pow_right (by norm_num) ha)⟩, he⟩

private theorem aux_lem_19447 (y : τ → K) : aux_sym_9536 1 y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨by simp, ?_⟩, by simp⟩
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  norm_num

end AuxNs6858

variable {G : ℕ → ℕ}

private theorem aux_lem_20749 (hL : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) (E : AuxNs1828) {a : ℕ} (ha : G 1 ≤ a) :
    aux_sym_9536 a E.y 0 ∧ aux_sym_9536 a E.y 1 := by
  have h0 := aux_lem_19447 E.y
  have h1 := (hL.1 E 1 0 0 h0 h0).2.2.2.2.2 1 (by norm_num)
  rw [Int.cast_one] at h1
  exact ⟨aux_sym_10705 E.y h0 ((hG.aux_sym_117 1).trans_le ha).le, aux_sym_10705 E.y h1 ha⟩

private theorem aux_lem_13348 (hL : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) (E : AuxNs1828) {n a : ℕ}
    (M : Matrix (Fin n) (Fin n) E.K) (hn : n ≤ a) (aux_sym_3145 : aux_sym_9536 a E.y 0 ∧ aux_sym_9536 a E.y 1)
    (hM : ∀ i j, aux_sym_9536 a E.y (M i j)) (i j : Fin n) :
    aux_sym_9536 (G (G (G a))) E.y (M⁻¹ i j) := by
  have hn' : Fintype.card (Fin n) ≤ a := by simpa using hn
  have hadj : aux_sym_9536 (G a) E.y (M.adjugate i j) := by
    rw [adjugate_apply]
    refine (hL.2.1 E a (Fin n)).2 _ hn' fun k l => ?_
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      exacts [aux_sym_3145.2, aux_sym_3145.1]
    · exact hM k l
  have aux_sym_6395 : aux_sym_9536 (G a) E.y M.det := (hL.2.1 E a (Fin n)).2 M hn' hM
  have hinv := (hL.1 E (G a) _ _ aux_sym_6395 aux_sym_6395).2.2.2.1
  have h_step_18062 := aux_sym_10705 E.y hadj (hG.aux_sym_117 (G a)).le
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (hL.1 E (G (G a)) _ _ hinv h_step_18062).2.1

private theorem card_le_lem_395 (X : AuxStruct121) {g : ℕ} (hS : X.AuxNs32 g) :
    Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by
  have := hS.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
  omega

private theorem aux_lem_22405 (hL : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) (X : AuxStruct121) {g : ℕ}
    (hS : X.AuxNs32 g) (a : Fin X.s) {x : X.K} (hx : aux_sym_9536 g X.y x) :
    aux_sym_9536 (G (G g)) X.y (X.D a x) := by
  let E : AuxNs1828 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hS.indep⟩
  have hcard := card_le_lem_395 X hS
  have h_step_24792 : Fintype.card E.τ ≤ G g := hcard.trans (hG.aux_sym_117 g).le
  refine (hL.2.2.2.2.2.2.2.1 E (G g) (X.D a) x ⟨h_step_24792, h_step_24792, fun l => ?_⟩
    (aux_sym_10705 X.y hx (hG.aux_sym_117 g).le))
  have hg : 1 ≤ g := le_trans (Fintype.card_pos_iff.mpr ⟨l⟩) hcard
  have aux_sym_3145 := aux_lem_20749 hL hG E (hG.1 hg)
  change aux_sym_9536 (G g) X.y (X.D a (X.y l))
  rcases l with k | i
  · have hk : X.y (.inl k) ∈ X.κ := by
      rw [hS.base]
      exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩
    rw [X.vertical a _ hk]
    exact aux_sym_3145.1
  · change aux_sym_9536 (G g) X.y (X.D a (X.T i))
    rw [X.dual]
    split_ifs
    exacts [aux_sym_3145.2, aux_sym_3145.1]

private theorem lin_indep_of_derivation_lem_6 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (D : ι → Derivation ℚ K K) (u w : ι → K) (hw : ∀ l, w l ≠ 0)
    (h : ∀ k l, D k (u l) = if k = l then w l else 0) : LinearIndependent K D := by
  refine Fintype.linearIndependent_iff.mpr fun c hc l => ?_
  have h1 := congrArg (fun d : Derivation ℚ K K => d (u l)) hc
  simp only [sum_eq_of_derivation_lem_17, h, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Derivation.zero_apply] at h1
  exact (mul_eq_zero.mp h1).resolve_right (hw l)

private theorem aux_ne_zero_lem_465 {K : Type} [Field K] {m n : ℕ} (N : Matrix (Fin n) (Fin m) K)
    (P : Matrix (Fin m) (Fin n) K) (h : N * P = 1) :
    ∃ R : Fin n → Fin m, (P.submatrix R id).det ≠ 0 := by
  have aux_sym_10077 : N * P = fun i => ∑ j, N i j • P j := by
    ext i l
    simp [mul_apply, Finset.sum_apply]
  have key :
      (N * P).det = ∑ f : Fin n → Fin m, (∏ i, N i (f i)) * (P.submatrix f id).det := by
    rw [aux_sym_10077]
    change (detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K).toMultilinearMap
      (fun i => ∑ j, N i j • P j) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  have h1 : ∑ f : Fin n → Fin m, (∏ i, N i (f i)) * (P.submatrix f id).det ≠ 0 := by
    rw [← key, h, det_one]
    exact one_ne_zero
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  exact ⟨f, right_ne_zero_of_mul hf⟩

theorem aux_lem_14813 : auxDef_3350 := by
  intro dual h_step_33882 G G' h_step_51950 hL X g hS
  have hG := h_step_51950.1
  let E : AuxNs1828 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hS.indep⟩
  have hcard := card_le_lem_395 X hS
  have hsg : X.s ≤ g := le_trans (by simp) hcard
  have aux_sym_10764 : ∀ {x : X.K} (i : ℕ), i ≤ 99 → aux_sym_9536 (G^[i] g) X.y x →
      aux_sym_9536 (G' g) X.y x :=
    fun i hi hx => aux_sym_10705 X.y hx (h_step_51950.le le_rfl hi)
  refine ⟨fun ξ hξ aux_sym_6395 => ?_, fun b t ht hind => ?_⟩
  · set M : Matrix (Fin X.s) (Fin X.s) X.K := Matrix.of fun a i => X.D a (ξ i) / ξ i with hM
    have hdet' : M.det ≠ 0 := aux_sym_6395
    let D : Fin X.s → Derivation ℚ X.K X.K := fun c => ∑ a, M⁻¹ c a • X.D a
    have hD : intermediateFieldDerivationDef_17 X.κ D ξ := by
      refine ⟨fun c x hx => ?_, fun c j => ?_⟩
      · change (∑ a, M⁻¹ c a • X.D a) x = 0
        rw [sum_eq_of_derivation_lem_17]
        exact Finset.sum_eq_zero fun a _ => by rw [X.vertical a x hx, mul_zero]
      · change (∑ a, M⁻¹ c a • X.D a) (ξ j) / ξ j = _
        have h2 := congrFun (congrFun (nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet')) c) j
        rw [mul_apply, one_apply] at h2
        rw [sum_eq_of_derivation_lem_17, Finset.sum_div]
        simp_rw [mul_div_assoc]
        exact h2
    have h_step_12211 : ∀ j, ξ j ≠ 0 := fun j hj => by
      have h1 := hD.2 j j
      rw [hj, div_zero] at h1
      simp at h1
    have h_step_14463 : ∀ c j, D c (ξ j) = if c = j then ξ j else 0 := fun c j => by
      have h1 := hD.2 c j
      rw [div_eq_iff (h_step_12211 j)] at h1
      rw [h1]
      split_ifs <;> simp
    refine ⟨D, hD, hD.1, lin_indep_of_derivation_lem_6 D ξ ξ h_step_12211 h_step_14463, fun c i => ?_⟩
    have aux_sym_1515 : D c (X.T i) = M⁻¹ c i := by
      change (∑ a, M⁻¹ c a • X.D a) (X.T i) = _
      simp [X.dual]
    rw [aux_sym_1515]
    have hg1 : 1 ≤ g := le_trans (Nat.one_le_iff_ne_zero.mpr (Fin.pos c).ne') hsg
    have h_step_1308 : ∀ a i, aux_sym_9536 (G (G (G (G g)))) X.y (M a i) := fun a i => by
      have h_step_47264 := aux_lem_22405 hL hG X hS a (hξ i)
      have h_step_26704 := aux_sym_10705 X.y (hξ i) (hG.aux_sym_582 2 g)
      have hinv := (hL.1 E (G (G g)) _ _ h_step_26704 h_step_26704).2.2.2.1
      have h_step_7281 := aux_sym_10705 X.y h_step_47264 (hG.aux_sym_117 _).le
      have := (hL.1 E (G (G (G g))) _ _ h_step_7281 hinv).2.1
      rw [hM, of_apply, div_eq_mul_inv]
      exact this
    have aux_sym_3145 := aux_lem_20749 hL hG E (a := G (G (G (G g))))
      ((hG.1 hg1).trans (hG.aux_sym_582 3 (G g)))
    exact aux_sym_10764 7 (by norm_num) (aux_lem_13348 hL hG E M (hsg.trans (hG.aux_sym_582 4 g)) aux_sym_3145 h_step_1308 c i)
  · classical
    obtain ⟨B, hsub, hB⟩ :=
      exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) hind.to_subtype_range
    obtain ⟨D', hD'⟩ := dual X.K X.κ B Subtype.val hB
    let F : Fin b → Derivation ℚ X.K X.K := fun k => D' ⟨t k, hsub ⟨k, rfl⟩⟩
    have hF : ∀ k l, F k (t l) = if k = l then 1 else 0 := fun k l => by
      have h := hD'.2 ⟨t k, hsub ⟨k, rfl⟩⟩ ⟨t l, hsub ⟨l, rfl⟩⟩
      by_cases aux_sym_8910 : k = l
      · subst aux_sym_8910
        simpa using h
      · have aux_sym_8036 : (⟨t k, hsub ⟨k, rfl⟩⟩ : B) ≠ ⟨t l, hsub ⟨l, rfl⟩⟩ :=
          fun e => aux_sym_8910 (hind.injective (congrArg Subtype.val e))
        simpa [aux_sym_8910, aux_sym_8036] using h
    have aux_sym_4200 := h_step_33882 X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩
    let P : Matrix (Fin X.s) (Fin b) X.K := Matrix.of fun j l => X.D j (t l)
    let N : Matrix (Fin b) (Fin X.s) X.K := Matrix.of fun k j => F k (X.T j)
    have h_step_208 : N * P = 1 := by
      ext k l
      have h := congrArg (fun d : Derivation ℚ X.K X.K => d (t l)) (aux_sym_4200 (F k) (hD'.1 _))
      simp only [sum_eq_of_derivation_lem_17] at h
      rw [mul_apply, one_apply, ← hF, h]
      rfl
    obtain ⟨R, hR⟩ := aux_ne_zero_lem_465 N P h_step_208
    have h_step_35516 : Function.Injective R := by
      intro r₁ r₂ h
      by_contra aux_sym_8036
      exact hR (det_zero_of_row_eq aux_sym_8036 (by ext l; simp [h]))
    have hbs : b ≤ X.s := by simpa using Fintype.card_le_of_injective R h_step_35516
    set Q := P.submatrix R id with hQ
    let D : Fin b → Derivation ℚ X.K X.K := fun k => ∑ r, Q⁻¹ k r • X.D (R r)
    have h_step_21322 : ∀ k l, D k (t l) = if k = l then 1 else 0 := fun k l => by
      have h2 := congrFun (congrFun (nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hR)) k) l
      rw [mul_apply, one_apply] at h2
      change (∑ r, Q⁻¹ k r • X.D (R r)) (t l) = _
      rw [sum_eq_of_derivation_lem_17]
      exact h2
    refine ⟨D, ⟨fun k x hx => ?_, h_step_21322⟩, fun k x hx => ?_,
      lin_indep_of_derivation_lem_6 D t 1 (fun _ => one_ne_zero) (by simpa using h_step_21322), fun k i => ?_⟩
    · change (∑ r, Q⁻¹ k r • X.D (R r)) x = 0
      rw [sum_eq_of_derivation_lem_17]
      exact Finset.sum_eq_zero fun r _ => by rw [X.vertical _ x hx, mul_zero]
    · change (∑ r, Q⁻¹ k r • X.D (R r)) x = 0
      rw [sum_eq_of_derivation_lem_17]
      exact Finset.sum_eq_zero fun r _ => by rw [X.vertical _ x hx, mul_zero]
    · have hg1 : 1 ≤ g := le_trans (Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne') hsg
      by_cases h : ∃ r, R r = i
      · obtain ⟨r₀, rfl⟩ := h
        have aux_sym_1515 : D k (X.T (R r₀)) = Q⁻¹ k r₀ := by
          change (∑ r, Q⁻¹ k r • X.D (R r)) (X.T (R r₀)) = _
          simp [X.dual, h_step_35516.eq_iff]
        rw [aux_sym_1515]
        have h_step_1308 : ∀ r l, aux_sym_9536 (G (G g)) X.y (Q r l) := fun r l =>
          aux_lem_22405 hL hG X hS (R r) (ht l)
        have aux_sym_3145 := aux_lem_20749 hL hG E (a := G (G g)) ((hG.1 hg1).trans (hG.aux_sym_117 _).le)
        exact aux_sym_10764 5 (by norm_num)
          (aux_lem_13348 hL hG E Q ((hbs.trans hsg).trans (hG.aux_sym_582 2 g)) aux_sym_3145 h_step_1308 k r₀)
      · simp only [not_exists] at h
        have aux_sym_1515 : D k (X.T i) = 0 := by
          change (∑ r, Q⁻¹ k r • X.D (R r)) (X.T i) = _
          rw [sum_eq_of_derivation_lem_17]
          exact Finset.sum_eq_zero fun r _ => by simp [X.dual, h r]
        rw [aux_sym_1515]
        exact aux_sym_10705 X.y (aux_lem_19447 X.y)
          (h_step_51950.le (i := 0) hg1 (by norm_num))

end aux_sym_5167.V.AuxNs1934.AuxNs5464
