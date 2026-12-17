module

public import Proofs.Polynomial.PolyMatrixFinset15

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial

namespace PolyMatrixNs31

section h_step_22916

variable {A : Type} [CommRing A]

theorem poly_eq_lem_65 (a c i j e : ℕ) (h : c + j ≤ i) :
    polyMatrixCoeffDef_3 (Polynomial.X ^ a : A[X]) i e * polyMatrixCoeffDef_3 (Polynomial.X ^ c) j i = polyMatrixCoeffDef_3 (Polynomial.X ^ (a + c)) j e := by
  ext r n
  erw [Matrix.mul_apply]
  simp only [polyMatrixCoeffDef_3, ← pow_add, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨c + n, by have := n.isLt; omega⟩]
  · simp [add_assoc]
  · intro m _ hm
    have hm' : (m : ℕ) ≠ c + n := fun h' => hm (Fin.ext h')
    simp [hm']
  · simp

theorem poly_eq_zero_lem_10 (b c i j : ℕ) (h : b ≤ c) :
    trunc A b i * polyMatrixCoeffDef_3 (Polynomial.X ^ c : A[X]) j i = 0 := by
  ext r n
  erw [Matrix.mul_apply]
  simp only [trunc, polyMatrixCoeffDef_3, ← pow_add, Polynomial.coeff_X_pow, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hr := r.isLt
  by_cases h1 : (r : ℕ) = m
  · have h2 : ¬ ((m : ℕ) = c + n) := by omega
    simp [h2]
  · simp [h1]

theorem poly_eq_lem_4 (a i e : ℕ) (h : a + i ≤ e) :
    aux_sym_10991 A (fun m : Fin i => (⟨a + m, by have := m.isLt; omega⟩ : Fin e)) * polyMatrixCoeffDef_3 (Polynomial.X ^ a : A[X]) i e = 1 := by
  ext m n
  erw [Matrix.mul_apply]
  simp only [aux_sym_10991, polyMatrixCoeffDef_3, ← pow_add, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨a + m, by have := m.isLt; omega⟩]
  · simp [Matrix.one_apply, Fin.ext_iff]
  · intro r _ hr
    simp [hr]
  · simp

theorem poly_eq_lem_110 (e : ℕ) : polyMatrixCoeffDef_3 (Polynomial.X ^ 0 : A[X]) e e = 1 := by
  ext r n
  simp [polyMatrixCoeffDef_3, Polynomial.coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

end h_step_22916

section AuxNs6666

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem poly_eq_lem_125 (a i e : ℕ) (h : a + i ≤ e) :
    ((⊥ : M.Sub (Fin e)).aux_sym_254 (polyMatrixCoeffDef_3 (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i)) = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc ((⊥ : M.Sub (Fin e)).aux_sym_254 (polyMatrixCoeffDef_3 (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i))
      ≤ (((⊥ : M.Sub (Fin i)).aux_sym_254
          (aux_sym_10991 K (fun m : Fin i => (⟨a + m, by have := m.isLt; omega⟩ : Fin e)))).aux_sym_254
          (polyMatrixCoeffDef_3 (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i)) := AuxStruct26.Sub.aux_lem_427 _ bot_le
    _ = ⊥ := by rw [AuxStruct26.Sub.aux_eq_lem_255, poly_eq_lem_4 a i e h, AuxStruct26.Sub.aux_lem_27450]

theorem poly_eq_lem_102 (a i e : ℕ) (h : a + i ≤ e) (S : M.Sub (Fin i)) :
    aux_sym_3844.aux_sym_6360 (S.map (polyMatrixCoeffDef_3 (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin e)) = aux_sym_3844.aux_sym_6360 S := by
  have hl := aux_sym_3844.eq_of_matrix_lem_354 (polyMatrixCoeffDef_3 (Polynomial.X ^ a : K[X]) i e) S
  rw [poly_eq_lem_125 a i e h, inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398, add_zero] at hl
  exact hl.symm

theorem eq_of_matrix_lem_540 {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι K}
    (ht : ((⊥ : M.Sub κ).aux_sym_254 t : M.Sub ι) = ⊥) (T : M.Sub κ) (K₀ : M.Sub ι) :
    ((T ⊔ K₀.map t).aux_sym_254 t : M.Sub ι) = T.aux_sym_254 t ⊔ K₀ := by
  have hinj : ∀ S : M.Sub ι, ((S.map t).aux_sym_254 t : M.Sub ι) = S := fun S => by
    rw [AuxStruct26.Sub.aux_eq_lem_126, ht, sup_bot_eq]
  calc ((T ⊔ K₀.map t).aux_sym_254 t : M.Sub ι)
      = ((((T ⊔ K₀.map t).aux_sym_254 t : M.Sub ι).map t).aux_sym_254 t : M.Sub ι) := (hinj _).symm
    _ = (((T.aux_sym_254 t ⊔ K₀ : M.Sub ι)).map t).aux_sym_254 t := by
        rw [AuxStruct26.Sub.aux_eq_lem_36, AuxStruct26.Sub.of_matrix_lem_4, AuxStruct26.Sub.aux_eq_lem_36,
          (inf_sup_assoc_of_le T (AuxStruct26.Sub.aux_lem_91 t (le_top : K₀ ≤ ⊤)))]
    _ = T.aux_sym_254 t ⊔ K₀ := hinj _

theorem poly_lem_109 (b i : ℕ) (hb : b ≤ i) :
    ((⊥ : M.Sub (Fin b)).aux_sym_254 (trunc K b i) : M.Sub (Fin i)) =
      (⊤ : M.Sub (Fin (i - b))).map (polyMatrixCoeffDef_3 (Polynomial.X ^ b : K[X]) (i - b) i) := by
  refine le_antisymm ?_ ?_
  · rw [AuxStruct26.Sub.aux_iff_lem_16]
    intro x hx
    rw [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot] at hx
    rw [AuxStruct26.Sub.aux_sym_206]
    refine ⟨fun m => x ⟨m + b, by have := m.isLt; omega⟩, by simp, ?_⟩
    funext r
    rw [aux_sym_9294]
    simp only [polyMatrixCoeffDef_3, ← pow_add, Polynomial.coeff_X_pow]
    by_cases hr : b ≤ (r : ℕ)
    · rw [Finset.sum_eq_single ⟨r - b, by have := r.isLt; omega⟩]
      · rw [ite_eq_left (by dsimp only; omega), one_smul]
        congr 1
        ext
        dsimp only
        omega
      · intro m _ hm
        rw [ite_eq_right, zero_smul]
        intro h'
        apply hm
        ext
        dsimp only
        omega
      · simp
    · rw [Finset.sum_eq_zero fun m _ => by rw [ite_eq_right (by omega), zero_smul]]
      have h0 := congrFun hx ⟨r, by omega⟩
      rw [aux_sym_9294, Finset.sum_eq_single r] at h0
      · simpa [trunc] using h0.symm
      · intro m _ hm
        rw [trunc, ite_eq_right, zero_smul]
        intro h'
        exact hm (Fin.ext h'.symm)
      · simp
  · rw [AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_eq_lem_255, poly_eq_zero_lem_10 b b i (i - b) le_rfl,
      AuxStruct26.Sub.matrix_eq_lem]

theorem poly_eq_of_matrix_det_lem (𝔟 : AuxNs4727 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {q e : ℕ}
    (h : q ≤ e) : (𝔟.aux_sym_3864 g e).aux_sym_254 (polyMatrixCoeffDef_3 (Polynomial.X ^ (e - q) : K[X]) q e) = 𝔟.aux_sym_3864 g q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  exact 𝔟.aux_eq_lem_10961 hg q n

end AuxNs6666

theorem aux_le_lem_3151 {aux_sym_7579 b i : ℕ} (h_step_25814 : b ∣ 2 * aux_sym_7579) (hi : i ∈ finsetDef_414 aux_sym_7579 b) :
    b ≤ i ∧ i ≤ 2 * aux_sym_7579 := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
  rw [Finset.mem_Icc] at ht
  refine ⟨Nat.le_mul_of_pos_left b (by omega), ?_⟩
  calc t * b ≤ 2 * aux_sym_7579 / b * b := Nat.mul_le_mul_right b ht.2
    _ = 2 * aux_sym_7579 := Nat.div_mul_cancel h_step_25814

theorem aux_le_lem_5323 {aux_sym_7579 b i j : ℕ} (hj : j ∈ finsetDef_414 aux_sym_7579 b) (hi : i ∈ finsetDef_414 aux_sym_7579 b) (h : j < i) :
    j + b ≤ i := by
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hj
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
  have hst : s < t := Nat.lt_of_mul_lt_mul_right h
  calc s * b + b = (s + 1) * b := by ring
    _ ≤ t * b := Nat.mul_le_mul_right b hst

end PolyMatrixNs31

namespace AuxNs5834

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

open PolyMatrixNs31 in
theorem poly_eq_lem_12 {b : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * F.aux_sym_7579) {B : ℕ → AuxNs4727 A.M} (hB : Antitone B)
    (hfin : ∀ i, (B i).AuxNs586) (v : Fin k) {i : ℕ} (hi : i ∈ finsetDef_414 F.aux_sym_7579 b) :
    (((F.aux_sym_8519 b B v).aux_sym_254 (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - i)) i (2 * F.aux_sym_7579))).map
        (trunc ℚ b i) : A.M.Sub (Fin b)) = (B i).aux_sym_3864 (F.E.g v) b := by
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  obtain ⟨aux_sym_6026, h_step_51390⟩ := aux_le_lem_3151 h_step_25814 hi
  apply le_antisymm
  · have key : F.aux_sym_8519 b B v ≤ (B i).aux_sym_3864 (F.E.g v) (2 * F.aux_sym_7579) ⊔
        (((⊥ : A.M.Sub (Fin b)).aux_sym_254 (trunc ℚ b i) : A.M.Sub (Fin i)).map
          (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - i)) i (2 * F.aux_sym_7579)) : A.M.Sub (Fin (2 * F.aux_sym_7579))) := by
      unfold AuxNs5834.aux_sym_8519 polyMatrixISupDef
      refine iSup₂_le fun j hj => ?_
      obtain ⟨hbj, h_step_35353⟩ := aux_le_lem_3151 h_step_25814 hj
      rcases le_or_gt i j with hij | hji
      · refine le_sup_of_le_left ?_
        rw [AuxStruct26.Sub.iff_of_matrix_lem_7, poly_eq_of_matrix_det_lem (B i) hg h_step_35353]
        exact AuxNs4727.le_of_matrix_lem_142 (hB hij) _ _
      · refine le_sup_of_le_right ?_
        have aux_sym_3898 := aux_le_lem_5323 hj hi hji
        calc _ ≤ ((⊤ : A.M.Sub (Fin j)).map (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - j)) j (2 * F.aux_sym_7579)) :
                A.M.Sub (Fin (2 * F.aux_sym_7579))) := AuxStruct26.Sub.aux_lem_91 _ le_top
          _ = (((⊤ : A.M.Sub (Fin j)).map (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (i - j)) j i) : A.M.Sub (Fin i)).map
                (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - i)) i (2 * F.aux_sym_7579)) : A.M.Sub (Fin (2 * F.aux_sym_7579))) := by
              rw [AuxStruct26.Sub.aux_eq_lem_195]
              erw [poly_eq_lem_65 (2 * F.aux_sym_7579 - i) (i - j) i j (2 * F.aux_sym_7579) (by omega)]
              rw [show 2 * F.aux_sym_7579 - i + (i - j) = 2 * F.aux_sym_7579 - j by omega]
          _ ≤ _ := by
              refine AuxStruct26.Sub.aux_lem_91 _ ?_
              rw [AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_eq_lem_255]
              erw [poly_eq_zero_lem_10 b (i - j) i j (by omega)]
              rw [AuxStruct26.Sub.matrix_eq_lem]
    have hK := eq_of_matrix_lem_540 (M := A.M)
      (poly_eq_lem_125 (2 * F.aux_sym_7579 - i) i (2 * F.aux_sym_7579) (by omega))
      ((B i).aux_sym_3864 (F.E.g v) (2 * F.aux_sym_7579)) ((⊥ : A.M.Sub (Fin b)).aux_sym_254 (trunc ℚ b i))
    rw [poly_eq_of_matrix_det_lem (B i) hg h_step_51390] at hK
    calc _ ≤ ((((B i).aux_sym_3864 (F.E.g v) i ⊔ (⊥ : A.M.Sub (Fin b)).aux_sym_254 (trunc ℚ b i))).map
            (trunc ℚ b i) : A.M.Sub (Fin b)) :=
          AuxStruct26.Sub.aux_lem_91 _ ((AuxStruct26.Sub.aux_lem_427 _ key).trans hK.le)
      _ ≤ _ := by
          rw [AuxStruct26.Sub.of_matrix_lem_4, (B i).aux_eq_lem_2829 hg aux_sym_6026]
          exact sup_le le_rfl (((AuxStruct26.Sub.iff_of_matrix_lem_7 (B := ⊥)).2 le_rfl).trans bot_le)
  · rw [← (B i).aux_eq_lem_2829 hg aux_sym_6026]
    refine AuxStruct26.Sub.aux_lem_91 _ (AuxStruct26.Sub.iff_of_matrix_lem_7.1 ?_)
    unfold AuxNs5834.aux_sym_8519 polyMatrixISupDef
    exact le_iSup₂_of_le (f := fun j (_ : j ∈ finsetDef_414 F.aux_sym_7579 b) =>
      (((B j).aux_sym_3864 (F.E.g v) j).map (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - j)) j (2 * F.aux_sym_7579)) :
        A.M.Sub (Fin (2 * F.aux_sym_7579)))) i hi le_rfl

open PolyMatrixNs31 in
theorem sum_eq_lem_401 {b : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * F.aux_sym_7579) {B : ℕ → AuxNs4727 A.M} (hB : Antitone B)
    (hfin : ∀ i, (B i).AuxNs586) (v : Fin k) :
    aux_sym_3844.aux_sym_6360 (F.aux_sym_8519 b B v) = b * ∑ i ∈ finsetDef_414 F.aux_sym_7579 b, (B i).aux_sym_332 := by
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  have hm : 2 * F.aux_sym_7579 / b * b = 2 * F.aux_sym_7579 := Nat.div_mul_cancel h_step_25814
  have step : ∀ s, s ≤ 2 * F.aux_sym_7579 / b →
      aux_sym_3844.aux_sym_6360 (F.aux_sym_8519 b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
        (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - s * b)) (s * b) (2 * F.aux_sym_7579)) : A.M.Sub (Fin (2 * F.aux_sym_7579))))
        = b * ∑ t ∈ Finset.Icc 1 s, (B (t * b)).aux_sym_332 := by
    intro s
    induction s with
    | zero =>
      intro _
      have aux_sym_8993 : ∀ j, j = 0 →
          ((⊤ : A.M.Sub (Fin j)).map (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - j)) j (2 * F.aux_sym_7579)) :
            A.M.Sub (Fin (2 * F.aux_sym_7579))) = ⊥ := by
        rintro j rfl
        have h0 : (⊤ : A.M.Sub (Fin 0)) = ⊥ := by
          ext x
          simp only [AuxStruct26.Sub.aux_eq_lem_252, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_top, Submodule.mem_bot, true_iff]
          exact Subsingleton.elim _ _
        rw [h0, AuxStruct26.Sub.eq_of_matrix_lem_14]
      rw [aux_sym_8993 _ (Nat.zero_mul b), inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398]
      simp
    | succ s ih =>
      intro hs
      have e1 : (s + 1) * b = s * b + b := by ring
      have hi : (s + 1) * b ∈ finsetDef_414 F.aux_sym_7579 b :=
        Finset.mem_image.2 ⟨s + 1, Finset.mem_Icc.2 ⟨by omega, hs⟩, rfl⟩
      obtain ⟨aux_sym_6026, h_step_51390⟩ := aux_le_lem_3151 h_step_25814 hi
      have h_step_16956 : ∀ j, j = s * b →
          F.aux_sym_8519 b B v ⊓ ((⊤ : A.M.Sub (Fin j)).map (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - j)) j (2 * F.aux_sym_7579)) :
            A.M.Sub (Fin (2 * F.aux_sym_7579))) =
          F.aux_sym_8519 b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
            (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - s * b)) (s * b) (2 * F.aux_sym_7579)) : A.M.Sub (Fin (2 * F.aux_sym_7579))) := by
        rintro j rfl
        rfl
      have hC : F.aux_sym_8519 b B v ⊓ ((⊤ : A.M.Sub (Fin ((s + 1) * b))).map
            (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - (s + 1) * b)) ((s + 1) * b) (2 * F.aux_sym_7579)) :
              A.M.Sub (Fin (2 * F.aux_sym_7579))) =
          (((F.aux_sym_8519 b B v).aux_sym_254 (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - (s + 1) * b)) ((s + 1) * b) (2 * F.aux_sym_7579)) :
            A.M.Sub (Fin ((s + 1) * b))).map
            (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - (s + 1) * b)) ((s + 1) * b) (2 * F.aux_sym_7579))) := by
        rw [AuxStruct26.Sub.aux_eq_lem_36, inf_comm]
      have e2 : ((((F.aux_sym_8519 b B v).aux_sym_254
            (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - (s + 1) * b)) ((s + 1) * b) (2 * F.aux_sym_7579)) :
              A.M.Sub (Fin ((s + 1) * b))) ⊓ (⊥ : A.M.Sub (Fin b)).aux_sym_254 (trunc ℚ b ((s + 1) * b))).map
            (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - (s + 1) * b)) ((s + 1) * b) (2 * F.aux_sym_7579)) :
              A.M.Sub (Fin (2 * F.aux_sym_7579))) =
          F.aux_sym_8519 b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
            (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - s * b)) (s * b) (2 * F.aux_sym_7579)) : A.M.Sub (Fin (2 * F.aux_sym_7579))) := by
        rw [poly_lem_109 b _ aux_sym_6026, inf_comm, AuxStruct26.Sub.eq_of_matrix_lem_378, AuxStruct26.Sub.aux_eq_lem_195]
        erw [poly_eq_lem_65 (2 * F.aux_sym_7579 - (s + 1) * b) b ((s + 1) * b) ((s + 1) * b - b) (2 * F.aux_sym_7579) (by omega)]
        rw [show 2 * F.aux_sym_7579 - (s + 1) * b + b = 2 * F.aux_sym_7579 - ((s + 1) * b - b) by omega, inf_comm]
        exact h_step_16956 _ (by omega)
      rw [hC, poly_eq_lem_102 _ _ _ (by omega), aux_sym_3844.eq_of_matrix_lem_354 (trunc ℚ b ((s + 1) * b)),
        F.poly_eq_lem_12 hb h_step_25814 hB hfin v hi, (B _).aux_eq_lem_8157 hg b,
        ← poly_eq_lem_102 (M := A.M) (2 * F.aux_sym_7579 - (s + 1) * b) ((s + 1) * b) (2 * F.aux_sym_7579) (by omega) (_ ⊓ _),
        e2, ih (by omega), Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 1)]
      ring
  have h_step_27684 : ∀ j, j = 2 * F.aux_sym_7579 →
      F.aux_sym_8519 b B v ⊓ ((⊤ : A.M.Sub (Fin j)).map (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - j)) j (2 * F.aux_sym_7579)) :
        A.M.Sub (Fin (2 * F.aux_sym_7579))) = F.aux_sym_8519 b B v := by
    rintro j rfl
    rw [Nat.sub_self]
    erw [poly_eq_lem_110]
    rw [AuxStruct26.Sub.aux_lem_78, inf_top_eq]
  rw [← h_step_27684 _ hm, step _ le_rfl, finsetDef_414,
    Finset.sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hb h]

end AuxNs5834

end aux_sym_10207.aux_sym_4778
