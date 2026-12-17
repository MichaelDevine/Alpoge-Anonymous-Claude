module
public import Proofs.Matrix.MatrixDetFinset19

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380.AuxNs5888
open Matrix

variable {A : Type} [Field A] {n : ℕ}

def cardDef_77 (v : AbsoluteValue A ℝ) (κ : ℕ → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → A) (c : ℝ), 0 ≤ c → (∀ i, v (f i) ≤ c) →
    v (∑ i, f i) ≤ κ (Fintype.card ι) * c

theorem aux_lem_10947 (v : AbsoluteValue A ℝ) : cardDef_77 v (fun m => (m : ℝ)) := by
  intro ι _ f c _ hf
  calc v (∑ i, f i) ≤ ∑ i, v (f i) := AbsoluteValue.sum_le v _ _
    _ ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ => hf i
    _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem aux_lem_9263 (v : AbsoluteValue A ℝ) (aux_sym_6589 : ∀ p q : A, v (p + q) ≤ max (v p) (v q)) :
    cardDef_77 v (fun _ => 1) := by
  intro ι _ f c hc hf
  rw [one_mul]
  exact Finset.sum_induction f (fun x => v x ≤ c)
    (fun p q hp hq => (aux_sym_6589 p q).trans (max_le hp hq)) (by simp [hc]) fun i _ => hf i

theorem aux_eq_lem_10313 (v : AbsoluteValue A ℝ) {s : ℕ} (σ : Equiv.Perm (Fin s)) (x : A) :
    v (((Equiv.Perm.sign σ : ℤ) : A) * x) = v x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem det_prod_le_of_matrix_lem {κ : ℕ → ℝ} {v : AbsoluteValue A ℝ} (aux_sym_6589 : cardDef_77 v κ) {s : ℕ}
    (P : Matrix (Fin s) (Fin s) A) (α β : Fin s → ℝ) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hP : ∀ i j, v (P i j) ≤ α i * β j) :
    v P.det ≤ κ s.factorial * ((∏ i, α i) * ∏ j, β j) := by
  rw [Matrix.det_apply']
  have h := aux_sym_6589 (Equiv.Perm (Fin s))
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : A) * ∏ i, P (σ i) i) ((∏ i, α i) * ∏ j, β j)
    (mul_nonneg (Finset.prod_nonneg fun i _ => hα i) (Finset.prod_nonneg fun j _ => hβ j))
    (fun σ => by
      rw [aux_eq_lem_10313, map_prod]
      calc ∏ i, v (P (σ i) i) ≤ ∏ i, (α (σ i) * β i) :=
            Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => hP (σ i) i
        _ = (∏ i, α i) * ∏ j, β j := by
            rw [Finset.prod_mul_distrib, Equiv.prod_comp σ α])
  simpa [Fintype.card_perm, Fintype.card_fin] using h

theorem matrix_prod_le_lem_2 {κ : ℕ → ℝ} {v : AbsoluteValue A ℝ} (aux_sym_6589 : cardDef_77 v κ) {s : ℕ}
    (G : Matrix (Fin s) (Fin s) A) (α β : Fin s → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hG : ∀ i j, v (G i j) ≤ α i * β j) (i j : Fin s) :
    v (adjugate G i j) ≤ (κ s.factorial * ((∏ r, α r) * ∏ c, β c)) * ((β i)⁻¹ * (α j)⁻¹) := by
  classical
  rw [adjugate_apply]
  have h := det_prod_le_of_matrix_lem aux_sym_6589 (G.updateRow j (Pi.single i 1)) (Function.update α j (β i)⁻¹) β
    (fun r => by
      rcases eq_or_ne r j with rfl | hr
      · simp [(hβ i).le]
      · simp [hr, (hα r).le])
    (fun c => (hβ c).le) (fun r c => by
      rcases eq_or_ne r j with rfl | hr
      · rcases eq_or_ne c i with rfl | hc
        · simp [(hβ c).ne']
        · simp [hc]
          exact mul_nonneg (inv_nonneg.mpr (hβ i).le) (hβ c).le
      · simpa [hr] using hG r c)
  refine h.trans (le_of_eq ?_)
  rw [Finset.prod_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
    ← Finset.prod_erase_mul Finset.univ α (Finset.mem_univ j)]
  have h_step_5462 := (hα j).ne'
  field_simp <;> ring

theorem matrix_prod_le_lem {κ : ℕ → ℝ} {v : AbsoluteValue A ℝ} (aux_sym_6589 : cardDef_77 v κ)
    (hκ : ∀ m, 0 ≤ κ m) (G : Matrix (Fin n) (Fin n) A) (α β : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    (hβ : ∀ j, 0 < β j) (hG : ∀ i j, v (G i j) ≤ α i * β j) (k : ℕ) (I J : Fin (n.choose k)) :
    v (matrixDetDef_40 k (adjugate G) I J) ≤
      κ k.factorial * (κ n.factorial * ((∏ r, α r) * ∏ c, β c)) ^ k *
        ((∏ a, β (aux_decl_1017 n k I a))⁻¹ * (∏ b, α (aux_decl_1017 n k J b))⁻¹) := by
  have h_step_4308 : 0 ≤ κ n.factorial * ((∏ r, α r) * ∏ c, β c) :=
    mul_nonneg (hκ _) (mul_nonneg (Finset.prod_nonneg fun r _ => (hα r).le)
      (Finset.prod_nonneg fun c _ => (hβ c).le))
  have h := det_prod_le_of_matrix_lem aux_sym_6589 ((adjugate G).submatrix (aux_decl_1017 n k I) (aux_decl_1017 n k J))
    (fun a => (κ n.factorial * ((∏ r, α r) * ∏ c, β c)) * (β (aux_decl_1017 n k I a))⁻¹)
    (fun b => (α (aux_decl_1017 n k J b))⁻¹)
    (fun a => mul_nonneg h_step_4308 (inv_nonneg.mpr (hβ _).le)) (fun b => inv_nonneg.mpr (hα _).le)
    (fun a b => by
      have := matrix_prod_le_lem_2 aux_sym_6589 G α β hα hβ hG (aux_decl_1017 n k I a) (aux_decl_1017 n k J b)
      simp only [submatrix_apply]
      exact this.trans (le_of_eq (by ring)))
  refine h.trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_inv_distrib, Finset.prod_inv_distrib]
  ring

theorem eq_of_matrix_lem_119 {R : Type} [CommRing R] (k : ℕ) (c : R) (M : Matrix (Fin n) (Fin n) R) :
    matrixDetDef_40 k (c • M) = c ^ k • matrixDetDef_40 k M := by
  ext I J
  simp [matrixDetDef_40, Matrix.submatrix_smul, Matrix.det_smul, Fintype.card_fin]

theorem matrix_det_eq_lem_46 (k : ℕ) (B X : Matrix (Fin n) (Fin n) A) :
    B.det ^ k • matrixDetDef_40 k (adjugate X) = matrixDetDef_40 k (adjugate (B * X)) * matrixDetDef_40 k B := by
  rw [← (aux_lem_7943 A n k (adjugate (B * X)) B).1, adjugate_mul_distrib, Matrix.mul_assoc,
    adjugate_mul, Matrix.mul_smul, Matrix.mul_one, eq_of_matrix_lem_119]

theorem matrix_det_eq_lem_85 (k : ℕ) (X : Matrix (Fin n) (Fin n) A) :
    matrixDetDef_40 k X * matrixDetDef_40 k (adjugate X) = X.det ^ k • (1 : Matrix _ _ A) := by
  rw [← (aux_lem_7943 A n k X (adjugate X)).1, mul_adjugate, eq_of_matrix_lem_119,
    (aux_lem_7943 A n k X X).2.1]

theorem matrix_det_eq_lem_99 (k : ℕ) (X : Matrix (Fin n) (Fin n) A) :
    matrixDetDef_40 k (adjugate X) * matrixDetDef_40 k X = X.det ^ k • (1 : Matrix _ _ A) := by
  rw [← (aux_lem_7943 A n k (adjugate X) X).1, adjugate_mul, eq_of_matrix_lem_119,
    (aux_lem_7943 A n k X X).2.1]

theorem eq_zero_of_matrix_det_lem_11 {k : ℕ} {X : Matrix (Fin n) (Fin n) A} (hX : X.det ≠ 0)
    {y : Fin (n.choose k) → A} (hy : matrixDetDef_40 k X *ᵥ y = 0) : y = 0 := by
  have h := congrArg (fun z => matrixDetDef_40 k (adjugate X) *ᵥ z) hy
  simp only [Matrix.mulVec_mulVec, matrix_det_eq_lem_99, Matrix.mulVec_zero,
    Matrix.smul_mulVec, Matrix.one_mulVec] at h
  exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ hX)

theorem matrix_lem_65 {R : ℕ} (L : Fin R → Fin n → A) (f : Fin n → Fin R) (k : ℕ)
    (ω : Fin (n.choose k) → A) (J : Fin (n.choose k)) :
    (matrixDetDef_40 k (Matrix.of fun i j => L (f i) j) *ᵥ ω) J =
      auxDef_4515 L (fun a => f (aux_decl_1017 n k J a)) ⬝ᵥ ω := by
  simp only [mulVec, dotProduct, matrixDetDef_40, auxDef_4515, aux_sym_245]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  rw [← Matrix.det_transpose]
  rfl

def finsetDef_200 (n k : ℕ) (hk : k ≤ n) : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hk)

theorem aux_iff_lem_1667 {k : ℕ} {hk : k ≤ n} {i : Fin n} : i ∈ finsetDef_200 n k hk ↔ i.val < k := by
  simp only [finsetDef_200, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro h
    exact ⟨⟨i.val, h⟩, Fin.ext (by simp)⟩

theorem card_eq_lem_208 {k : ℕ} (hk : k ≤ n) : (finsetDef_200 n k hk).card = k := by
  simp [finsetDef_200]

def auxDef_10043 (n k : ℕ) (hk : k ≤ n) : Fin (n.choose k) :=
  auxDef_9226 n k ⟨finsetDef_200 n k hk, card_eq_lem_208 hk⟩

theorem aux_eq_lem_12443 {k : ℕ} (s : finsetCardDef_28 n k) :
    aux_decl_1017 n k (auxDef_9226 n k s) = s.1.orderEmbOfFin s.2 := by
  simp [aux_decl_1017]

theorem aux_lem_14799 {k : ℕ} (I : Fin (n.choose k)) : StrictMono (aux_decl_1017 n k I) :=
  (Finset.orderEmbOfFin _ _).strictMono

theorem aux_eq_lem_15263 {k : ℕ} (hk : k ≤ n) : aux_decl_1017 n k (auxDef_10043 n k hk) = Fin.castLE hk := by
  rw [auxDef_10043, aux_eq_lem_12443]
  exact (Finset.orderEmbOfFin_unique _ (fun a => aux_iff_lem_1667.mpr (by simp))
    (Fin.strictMono_castLE hk)).symm

theorem aux_lem_6785 {k : ℕ} {I J : Fin (n.choose k)} (h : aux_decl_1017 n k I = aux_decl_1017 n k J) :
    I = J := by
  have h1 : ((auxDef_9226 n k).symm I).1 = ((auxDef_9226 n k).symm J).1 := by
    have := congrArg Set.range h
    simp only [aux_decl_1017, Finset.range_orderEmbOfFin] at this
    exact_mod_cast this
  exact (auxDef_9226 n k).symm.injective (Subtype.ext h1)

theorem aux_le_lem_3254 {k m : ℕ} {f : Fin k → Fin m} (hf : StrictMono f) (b : Fin k) :
    b.val ≤ (f b).val := by
  obtain ⟨b, hb⟩ := b
  induction b with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 : f ⟨j, by omega⟩ < f ⟨j + 1, hb⟩ := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    rw [Fin.lt_def] at h2
    simp only at h1 ⊢
    omega

theorem aux_le_lem_1631 {k : ℕ} (hk : k ≤ n) (aux_sym_6640 : 1 ≤ k) {I : Fin (n.choose k)}
    (hI : I ≠ auxDef_10043 n k hk) : k ≤ (aux_decl_1017 n k I ⟨k - 1, by omega⟩).val := by
  by_contra hlt
  push_neg at hlt
  apply hI
  apply aux_lem_6785
  have aux_sym_3246 : ∀ a, aux_decl_1017 n k I a ∈ finsetDef_200 n k hk := by
    intro a
    have hmono := (aux_lem_14799 I).monotone (show a ≤ ⟨k - 1, by omega⟩ from
      Fin.le_def.mpr (by simp only; omega))
    rw [Fin.le_def] at hmono
    exact aux_iff_lem_1667.mpr (by omega)
  rw [Finset.orderEmbOfFin_unique (card_eq_lem_208 hk) aux_sym_3246 (aux_lem_14799 I), auxDef_10043,
    aux_eq_lem_12443]

theorem aux_lem_27557 {k : ℕ} (hk : k ≤ n) :
    aux_sym_245 (fun b : Fin k => (Pi.single (Fin.castLE hk b) (1 : A) : Fin n → A)) =
      Pi.single (auxDef_10043 n k hk) 1 := by
  funext I
  by_cases hI : I = auxDef_10043 n k hk
  · subst hI
    simp only [aux_sym_245, aux_eq_lem_15263, Pi.single_eq_same]
    have : (Matrix.of fun a b : Fin k => (Pi.single (Fin.castLE hk b) (1 : A) : Fin n → A)
        (Fin.castLE hk a)) = 1 := by
      ext a b
      simp [Matrix.one_apply, Pi.single_apply, (Fin.castLE_injective hk).eq_iff]
    rw [this, Matrix.det_one]
  · rw [Pi.single_eq_of_ne hI]
    rcases Nat.eq_zero_or_pos k with rfl | aux_sym_6640
    · exfalso
      apply hI
      apply Fin.ext
      have h1 := I.isLt
      have h2 := (auxDef_10043 n 0 hk).isLt
      simp only [Nat.choose_zero_right] at h1 h2
      omega
    · refine Matrix.det_eq_zero_of_row_eq_zero ⟨k - 1, by omega⟩ fun b => ?_
      have hle := aux_le_lem_1631 hk aux_sym_6640 hI
      have aux_sym_8036 : aux_decl_1017 n k I ⟨k - 1, by omega⟩ ≠ Fin.castLE hk b := by
        intro h
        rw [h] at hle
        simp at hle
        omega
      simp [Pi.single_apply, aux_sym_8036]

def aux_sym_243 {M : ℕ} (u : Fin M → Fin (M + 1) → A) : Fin (M + 1) → A :=
  fun c => (-1) ^ (c : ℕ) * (Matrix.of fun i j => u i (c.succAbove j)).det

theorem matrix_det_eq_lem_96 {M : ℕ} (u : Fin M → Fin (M + 1) → A) (y : Fin (M + 1) → A) :
    y ⬝ᵥ aux_sym_243 u = (Matrix.of (Fin.cons y u : Fin (M + 1) → Fin (M + 1) → A)).det := by
  rw [Matrix.det_succ_row_zero, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : (Matrix.of (Fin.cons y u : Fin (M + 1) → Fin (M + 1) → A)).submatrix Fin.succ
      c.succAbove = Matrix.of fun i j => u i (c.succAbove j) := by
    ext i j
    simp
  simp only [aux_sym_243, Matrix.of_apply, Fin.cons_zero, this]
  ring

theorem aux_eq_zero_lem_1888 {M : ℕ} (u : Fin M → Fin (M + 1) → A) (i : Fin M) :
    u i ⬝ᵥ aux_sym_243 u = 0 := by
  rw [matrix_det_eq_lem_96]
  exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by ext j; simp)

theorem aux_ne_zero_lem_843 {M : ℕ} {u : Fin M → Fin (M + 1) → A} (hu : LinearIndependent A u) :
    aux_sym_243 u ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_linearIndependent_cons_of_lt_finrank hu (by simp)
  intro h0
  have aux_sym_6395 : (Matrix.of (Fin.cons y u : Fin (M + 1) → Fin (M + 1) → A)).det ≠ 0 := by
    have := (Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of (Fin.cons y u : Fin (M + 1) → Fin (M + 1) → A))).mp hy
    exact ((Matrix.isUnit_iff_isUnit_det _).mp this).ne_zero
  exact aux_sym_6395 (by rw [← matrix_det_eq_lem_96, h0, dotProduct_zero])

theorem det_mem_of_matrix_subring_lem (S : Subring A) {s : ℕ} (P : Matrix (Fin s) (Fin s) A)
    (hP : ∀ i j, P i j ∈ S) : P.det ∈ S := by
  rw [Matrix.det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun i _ => hP _ _)

theorem submodule_lin_indep_eq_lem_3 {M : ℕ} {ι : Type} [Fintype ι] (φ : ι → Fin (M + 1) → A)
    (hG : Submodule.span A (Set.range φ) ≠ ⊤) :
    ∃ u : Fin M → Fin (M + 1) → A, (∀ i, (∃ j, u i = φ j) ∨ ∃ c, u i = Pi.single c 1) ∧
      LinearIndependent A u ∧ ∀ j, φ j ∈ Submodule.span A (Set.range u) := by
  classical
  obtain ⟨κ, a, ha, h_step_26873, hli⟩ := exists_linearIndependent' A φ
  haveI : Finite κ := Finite.of_injective a ha
  haveI : Fintype κ := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  let u0 : Fin (Fintype.card κ) → Fin (M + 1) → A := (φ ∘ a) ∘ e.symm
  have h_step_33524 : LinearIndependent A u0 := hli.comp _ e.symm.injective
  have h_step_31343 : Set.range u0 = Set.range (φ ∘ a) := e.symm.surjective.range_comp _
  have hm0 : Fintype.card κ ≤ M := by
    have h1 : Module.finrank A (Submodule.span A (Set.range u0)) = Fintype.card κ := by
      simpa using finrank_span_eq_card h_step_33524
    have h2 : Module.finrank A (Submodule.span A (Set.range u0)) < M + 1 := by
      rw [h_step_31343, h_step_26873]
      simpa using Submodule.finrank_lt hG
    omega
  have step : ∀ m, Fintype.card κ ≤ m → m ≤ M → ∃ u : Fin m → Fin (M + 1) → A,
      (∀ i, (∃ j, u i = φ j) ∨ ∃ c, u i = Pi.single c 1) ∧ LinearIndependent A u ∧
      ∀ j, φ j ∈ Submodule.span A (Set.range u) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      refine ⟨u0, fun i => Or.inl ⟨a (e.symm i), rfl⟩, h_step_33524, fun j => ?_⟩
      rw [h_step_31343, h_step_26873]
      exact Submodule.subset_span ⟨j, rfl⟩
    | succ m _ ih =>
      intro hmM
      obtain ⟨u, hu1, hu2, hu3⟩ := ih (by omega)
      obtain ⟨y, hy⟩ : ∃ c : Fin (M + 1), Pi.single c (1 : A) ∉ Submodule.span A (Set.range u) := by
        by_contra! h
        have htop : Submodule.span A (Set.range u) = ⊤ := by
          rw [eq_top_iff, ← (Pi.basisFun A (Fin (M + 1))).span_eq, Submodule.span_le]
          rintro _ ⟨c, rfl⟩
          simpa using h c
        have h1 := finrank_span_eq_card hu2
        rw [htop, finrank_top] at h1
        simp at h1
        omega
      refine ⟨Fin.cons (Pi.single y 1) u, fun i => ?_, linearIndependent_fin_cons.mpr ⟨hu2, hy⟩,
        fun j => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact Or.inr ⟨y, rfl⟩
        · simpa using hu1 i
      · rw [Fin.range_cons]
        exact Submodule.span_mono (Set.subset_insert _ _) (hu3 j)
  exact step M hm0 le_rfl

theorem subring_ne_zero_of_submodule_lem {N : ℕ} (hN : 1 ≤ N) {ι : Type} [Fintype ι] (φ : ι → Fin N → A)
    (hG : Submodule.span A (Set.range φ) ≠ ⊤) :
    ∃ y : Fin N → A, y ≠ 0 ∧ (∀ j, φ j ⬝ᵥ y = 0) ∧
      (∀ S : Subring A, (∀ j l, φ j l ∈ S) → ∀ l, y l ∈ S) ∧
      (∀ (v : AbsoluteValue A ℝ) (κ : ℕ → ℝ), cardDef_77 v κ → ∀ c : ℝ, 1 ≤ c →
        (∀ j l, v (φ j l) ≤ c) → ∀ l, v (y l) ≤ κ (N - 1).factorial * c ^ (N - 1)) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨u, hu1, hu2, hu3⟩ := submodule_lin_indep_eq_lem_3 φ hG
  refine ⟨aux_sym_243 u, aux_ne_zero_lem_843 hu2, fun j => ?_, fun S hS l => ?_, fun v κ aux_sym_6589 c hc hφ l => ?_⟩
  · refine Submodule.span_induction (p := fun z _ => z ⬝ᵥ aux_sym_243 u = 0) ?_ ?_ ?_ ?_ (hu3 j)
    · rintro _ ⟨i, rfl⟩
      exact aux_eq_zero_lem_1888 u i
    · simp
    · intro a b _ _ ha hb
      rw [add_dotProduct, ha, hb, add_zero]
    · intro t a _ ha
      rw [smul_dotProduct, ha, smul_zero]
  · have aux_sym_10077 : ∀ i m, u i m ∈ S := by
      intro i m
      rcases hu1 i with ⟨j, hj⟩ | ⟨c, hc⟩
      · rw [hj]
        exact hS j m
      · rw [hc]
        by_cases h : m = c
        · subst h
          simp [S.one_mem]
        · simp [Pi.single_apply, h, S.zero_mem]
    exact S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (det_mem_of_matrix_subring_lem S _ fun i j => aux_sym_10077 i _)
  · have aux_sym_10077 : ∀ i m, v (u i m) ≤ c * 1 := by
      intro i m
      rw [mul_one]
      rcases hu1 i with ⟨j, hj⟩ | ⟨c', hc'⟩
      · rw [hj]
        exact hφ j m
      · rw [hc']
        by_cases h : m = c'
        · subst h
          simp [hc]
        · simp only [Pi.single_apply, h, if_false, map_zero]
          linarith
    have h := det_prod_le_of_matrix_lem aux_sym_6589 (Matrix.of fun i j => u i (l.succAbove j)) (fun _ => c)
      (fun _ => 1) (fun _ => by linarith) (fun _ => zero_le_one) (fun i j => aux_sym_10077 i _)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one] at h
    simp only [aux_sym_243, map_mul, map_pow, AbsoluteValue.map_neg, map_one, one_pow, one_mul,
      Nat.add_sub_cancel]
    exact h

end aux_sym_5167.AuxNs191.AuxNs380.AuxNs5888
