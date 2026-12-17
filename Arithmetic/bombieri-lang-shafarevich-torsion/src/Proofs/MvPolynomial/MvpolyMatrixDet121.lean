import Proofs.MvPolynomial.MvpolyMatrixDetEq27

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2944

open MvPolynomial Matrix aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs6656 AuxNs4304 AuxNs2315 AuxNs2092.K
open scoped Nat

variable {g M s D : ℕ}

abbrev auxDef_10806 (g M s D : ℕ) : Type :=
  (Fin s → aux_sym_10374 g M × aux_sym_10374 g M) × (Fin D → Fin s × (Fin g → auxDef_3815 g M) × Fin g)

abbrev auxDef_6263 (q : auxDef_10806 g M s D) (j : Fin s) : Type := {i : Fin D // (q.2 i).1 = j}

def matrixComplexFinsetDef_4 (q : auxDef_10806 g M s D) (j : Fin s) (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  ∑ x : auxDef_6263 q j → Fin g, (∏ i, (M : ℂ) ^ (g - 1) * matrixComplexDef_121 τ (q.2 i.1).2 (x i)) *
    ∑ t ∈ (Finset.univ : Finset (auxDef_6263 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
      (((M : ℂ) ^ t.card * matrixComplexMultisetDef_6 (t.val.map x) M τ 0 (q.1 j).1) *
        ((M : ℂ) ^ (Finset.univ \ t).card * matrixComplexMultisetDef_6 ((Finset.univ \ t).val.map x) M τ 0 (q.1 j).2))

theorem complex_finset_eq_of_matrix_lem (hH : AuxNs6372) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (q : auxDef_10806 g M s D) (j : Fin s) :
    mvpolyMatrixComplexDef τ (q.1 j) (∏ i with (q.2 i).1 = j, mvpolyMatrixDetDef_12 τ (q.2 i).2) =
      ∑ x : auxDef_6263 q j → Fin g, (∏ i, matrixComplexDef_121 τ (q.2 i.1).2 (x i)) *
        ∑ t ∈ (Finset.univ : Finset (auxDef_6263 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
          (matrixComplexMultisetDef_6 (t.val.map x) M τ 0 (q.1 j).1 * matrixComplexMultisetDef_6 ((Finset.univ \ t).val.map x) M τ 0 (q.1 j).2) := by
  obtain ⟨aux_sym_8385, hmono⟩ := hH g M τ (q.1 j) hτ
  let L : MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ := IsLinearMap.mk' _ aux_sym_8385
  have hL : ∀ P, mvpolyMatrixComplexDef τ (q.1 j) P = L P := fun _ => rfl
  rw [Finset.prod_subtype (Finset.univ.filter fun i => (q.2 i).1 = j) (p := fun i => (q.2 i).1 = j)
    (fun i => by simp)]
  simp only [sum_eq_of_matrix_complex_lem_19]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, hL, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, C_mul', map_smul, smul_eq_mul, ← hL, hmono]

theorem complex_prod_eq_of_matrix_lem (hH : AuxNs6372) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (q : auxDef_10806 g M s D) : (M : ℂ) ^ (g * D) * matrixComplexProdDef τ q = ∏ j, matrixComplexFinsetDef_4 q j τ := by
  have hcard : D = ∑ j : Fin s, Fintype.card (auxDef_6263 q j) := by
    simp only [auxDef_6263, Fintype.card_subtype]
    simpa using Finset.card_eq_sum_card_fiberwise (f := fun i => (q.2 i).1) (s := Finset.univ)
      (t := Finset.univ) fun _ _ => Finset.mem_univ _
  have aux_sym_5406 : (M : ℂ) ^ (g * D) = ∏ j : Fin s, (M : ℂ) ^ (g * Fintype.card (auxDef_6263 q j)) := by
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← hcard]
  rw [aux_sym_5406, matrixComplexProdDef, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  set n := Fintype.card (auxDef_6263 q j)
  have hn : g * n = (g - 1) * n + n := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · have : n = 0 := Fintype.card_eq_zero_iff.2 ⟨fun i => by have := (q.2 i.1).2.2.isLt; omega⟩
      simp [this]
    · rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h0]
  rw [complex_finset_eq_of_matrix_lem hH hτ, matrixComplexFinsetDef_4]
  simp only [Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => ?_
  have ht : t.card + (Finset.univ \ t).card = n := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ t), Finset.card_univ]
  have e : (M : ℂ) ^ (g * n) = ((M : ℂ) ^ (g - 1)) ^ n * ((M : ℂ) ^ t.card * (M : ℂ) ^ (Finset.univ \ t).card) := by
    rw [← pow_mul, ← pow_add, ← pow_add, ht, hn]
  rw [e]
  ring

theorem card_le_lem_252 (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ g * g := by
  simpa using Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))

def auxDef_6457 (g : ℕ) : ℕ := g * (1 + 2 * g + Fintype.card (Sym2 (Fin g))) + g !

def auxDef_398 (g D : ℕ) : ℕ := D * (auxDef_6457 g + Fintype.card (Sym2 (Fin g))) +
  (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)) + 2 ^ D) + Fintype.card (Sym2 (Fin g)) + (g + 1) ^ D

theorem complex_lem_386 (e : auxDef_3815 g M) (j : Fin g) :
    AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} (1 + 2 * g) fun ξ => (M : ℂ) * matrixComplexDef (aux_decl_145 M ξ) e j := by
  have h := complex_card_lem_12 (M := M) {j} e.1
  rw [Multiset.card_singleton] at h
  exact h.congr fun ξ _ => by rw [pow_one]; rfl

theorem complex_lem_10 (q : (Fin g → auxDef_3815 g M) × Fin g) (l : Fin g) :
    AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} (auxDef_6457 g) fun ξ => (M : ℂ) ^ (g - 1) * matrixComplexDef_121 (aux_decl_145 M ξ) q l := by
  have h := AuxNs5558.det (H := {ξ | aux_sym_4990 (aux_decl_145 M ξ)}) (A := 1 + 2 * g)
    (F := fun ξ => ((M : ℂ) • (of fun i j => matrixComplexDef (aux_decl_145 M ξ) (q.1 i) j)ᵀ).updateRow l (Pi.single q.2 1))
    fun i j => ?_
  · rw [Fintype.card_fin] at h
    exact h.congr fun ξ _ => (det_complex_of_matrix_lem_4 _ q l).symm
  · by_cases hi : i = l
    · by_cases hj : j = q.2
      · exact ((AuxNs5558.const (H := {ξ | aux_sym_4990 (aux_decl_145 M ξ)}) (z := 1) IsOfFinOrder.one).mono
          (Nat.zero_le _)).congr fun ξ _ => by simp [updateRow_apply, hi, hj]
      · exact ((AuxNs5558.aux_sym_39 (H := {ξ | aux_sym_4990 (aux_decl_145 M ξ)}) (A := 1 + 2 * g) (s := (∅ : Finset Unit))
          (F := fun _ _ => 0) (by simp)).mono (by simp)).congr fun ξ _ => by simp [updateRow_apply, hi, hj]
    · exact (complex_lem_386 (q.1 j) i).congr fun ξ _ => by simp [updateRow_apply, hi]

theorem norm_card_le_of_complex_lem_4 {ι : Type} (T : Finset ι) {f : ι → ℂ} {B : ℝ} (h : ∀ i ∈ T, ‖f i‖ ≤ B) :
    ‖∑ i ∈ T, f i‖ ≤ T.card * B :=
  (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))

theorem aux_lem_8655 (q : auxDef_10806 g M s D) (j : Fin s) :
    AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} (auxDef_398 g D) fun ξ => matrixComplexFinsetDef_4 q j (aux_decl_145 M ξ) := by
  set H : Set (Sym2 (Fin g) → ℂ) := {ξ | aux_sym_4990 (aux_decl_145 M ξ)}
  have hn : Fintype.card (auxDef_6263 q j) ≤ D := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin D)
  have hP : ∀ x : auxDef_6263 q j → Fin g, AuxNs5558 H (Fintype.card (auxDef_6263 q j) * (auxDef_6457 g + Fintype.card (Sym2 (Fin g)))) fun ξ =>
      ∏ i, (M : ℂ) ^ (g - 1) * matrixComplexDef_121 (aux_decl_145 M ξ) (q.2 i.1).2 (x i) := fun x => by
    simpa using AuxNs5558.aux_decl_100 (s := Finset.univ) fun i _ => complex_lem_10 (M := M) (q.2 i.1).2 (x i)
  have hm : ∀ (u : Multiset (Fin g)) (c : aux_sym_10374 g M) (k : ℕ), Multiset.card u = k → k ≤ D →
      AuxNs5558 H (D + 2 * g) fun ξ => (M : ℂ) ^ k * matrixComplexMultisetDef_6 u M (aux_decl_145 M ξ) 0 c := by
    rintro u c k rfl hk
    exact (complex_card_lem_12 u c).mono (by omega)
  have hI : ∀ a : ℕ, IsOfFinOrder (Complex.I ^ a) := fun a =>
    (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, Complex.I_pow_four⟩).pow
  have hS : ∀ x : auxDef_6263 q j → Fin g, AuxNs5558 H (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)) + 2 ^ D) fun ξ =>
      ∑ t ∈ (Finset.univ : Finset (auxDef_6263 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
        (((M : ℂ) ^ t.card * matrixComplexMultisetDef_6 (t.val.map x) M (aux_decl_145 M ξ) 0 (q.1 j).1) *
          ((M : ℂ) ^ (Finset.univ \ t).card *
            matrixComplexMultisetDef_6 ((Finset.univ \ t).val.map x) M (aux_decl_145 M ξ) 0 (q.1 j).2)) := fun x => by
    have hT : ∀ t ∈ (Finset.univ : Finset (auxDef_6263 q j)).powerset, AuxNs5558 H (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)))
        fun ξ => Complex.I ^ (Finset.univ \ t).card *
          (((M : ℂ) ^ t.card * matrixComplexMultisetDef_6 (t.val.map x) M (aux_decl_145 M ξ) 0 (q.1 j).1) *
            ((M : ℂ) ^ (Finset.univ \ t).card *
              matrixComplexMultisetDef_6 ((Finset.univ \ t).val.map x) M (aux_decl_145 M ξ) 0 (q.1 j).2)) := fun t _ => by
      have h1 := hm (t.val.map x) (q.1 j).1 t.card (by rw [Multiset.card_map, Finset.card_val])
        ((Finset.card_le_univ t).trans hn)
      have h2 := hm ((Finset.univ \ t).val.map x) (q.1 j).2 (Finset.univ \ t).card (by rw [Multiset.card_map, Finset.card_val])
        ((Finset.card_le_univ _).trans hn)
      exact ((h1.mul h2).aux_lem_195 (hI _)).mono (le_of_eq (by ring))
    refine (AuxNs5558.aux_sym_39 hT).mono ?_
    rw [Finset.card_powerset, Finset.card_univ]
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hn
    omega
  have hX : ∀ x : auxDef_6263 q j → Fin g, AuxNs5558 H (auxDef_398 g D - (g + 1) ^ D) fun ξ =>
      (∏ i, (M : ℂ) ^ (g - 1) * matrixComplexDef_121 (aux_decl_145 M ξ) (q.2 i.1).2 (x i)) *
        ∑ t ∈ (Finset.univ : Finset (auxDef_6263 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
          (((M : ℂ) ^ t.card * matrixComplexMultisetDef_6 (t.val.map x) M (aux_decl_145 M ξ) 0 (q.1 j).1) *
            ((M : ℂ) ^ (Finset.univ \ t).card *
              matrixComplexMultisetDef_6 ((Finset.univ \ t).val.map x) M (aux_decl_145 M ξ) 0 (q.1 j).2)) := fun x => by
    refine ((hP x).mul (hS x)).mono ?_
    have := Nat.mul_le_mul_right (auxDef_6457 g + Fintype.card (Sym2 (Fin g))) hn
    simp only [auxDef_398]
    omega
  refine (AuxNs5558.aux_sym_39 fun x _ => hX x).mono ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have h1 : g ^ Fintype.card (auxDef_6263 q j) ≤ (g + 1) ^ D :=
    (Nat.pow_le_pow_left (Nat.le_succ g) _).trans (Nat.pow_le_pow_right (Nat.succ_pos g) hn)
  simp only [auxDef_398]
  generalize 2 ^ D = u
  omega

section Norm
variable {K : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem complex_norm_le_lem_87 (hK : 0 < K) (h_step_54887 : AuxNs734 (1 / (K : ℝ)) Ω) (e : auxDef_3815 g M) (j : Fin g) :
    ‖(M : ℂ) * matrixComplexDef Ω e j‖ ≤ M * 12 ^ (K * g) := by
  have h := norm_card_le_of_matrix_lem_4 (M := M) hK {j} e.1 h_step_54887
  rw [Multiset.card_singleton, Nat.cast_one, one_pow, one_mul] at h
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem complex_norm_le_lem_18 (hM : 0 < M) (hK : 0 < K) (h_step_54887 : AuxNs734 (1 / (K : ℝ)) Ω)
    (q : (Fin g → auxDef_3815 g M) × Fin g) (l : Fin g) :
    ‖(M : ℂ) ^ (g - 1) * matrixComplexDef_121 Ω q l‖ ≤ g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g := by
  rw [det_complex_of_matrix_lem_4]
  refine det_norm_le_lem _ fun i k => ?_
  have hB : (1 : ℝ) ≤ M * 12 ^ (K * g) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) (one_le_pow₀ (by norm_num))
  by_cases hi : i = l
  · rw [updateRow_apply, if_pos hi]
    by_cases hk : k = q.2
    · simp [hk, hB]
    · simp only [Pi.single_apply, hk, if_false, norm_zero]
      linarith
  · rw [updateRow_apply, if_neg hi, Matrix.smul_apply, transpose_apply, of_apply, smul_eq_mul]
    exact complex_norm_le_lem_87 hK h_step_54887 _ _

theorem complex_norm_le_of_card_lem (hK : 0 < K) (h_step_54887 : AuxNs734 (1 / (K : ℝ)) Ω) (u : Multiset (Fin g))
    (c : aux_sym_10374 g M) {k : ℕ} (hu : Multiset.card u = k) (hk : k ≤ D) :
    ‖(M : ℂ) ^ k * matrixComplexMultisetDef_6 u M Ω 0 c‖ ≤ ((M : ℝ) * D + 1) ^ D * 12 ^ (K * g) := by
  have h := norm_card_le_of_matrix_lem_4 (M := M) hK u c h_step_54887
  rw [hu] at h
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have h1 : ((M : ℝ) * k) ^ k ≤ ((M : ℝ) * D + 1) ^ D := by
    refine (pow_le_pow_left₀ (by positivity) ?_ k).trans (pow_le_pow_right₀ (by nlinarith [M.cast_nonneg (α := ℝ), D.cast_nonneg (α := ℝ)]) hk)
    have : (k : ℝ) ≤ D := by exact_mod_cast hk
    nlinarith [M.cast_nonneg (α := ℝ)]
  calc (M : ℝ) ^ k * ‖matrixComplexMultisetDef_6 u M Ω 0 c‖ ≤ (M : ℝ) ^ k * ((k : ℝ) ^ k * 12 ^ (K * g)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((M : ℝ) * k) ^ k * 12 ^ (K * g) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

theorem norm_le_lem_237 (hM : 0 < M) (hK : 0 < K) (h_step_54887 : AuxNs734 (1 / (K : ℝ)) Ω)
    (q : auxDef_10806 g M s D) (j : Fin s) :
    ‖matrixComplexFinsetDef_4 q j Ω‖ ≤ ((g : ℝ) + 1) ^ D * ((g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g) ^ D *
      (2 ^ D * (((M : ℝ) * D + 1) ^ D * 12 ^ (K * g)) ^ 2)) := by
  have hn : Fintype.card (auxDef_6263 q j) ≤ D := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin D)
  set AuxStruct65 : ℝ := g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g
  set AuxStruct196 : ℝ := ((M : ℝ) * D + 1) ^ D * 12 ^ (K * g)
  have h_step_16341 : 1 ≤ AuxStruct65 := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 g.factorial_ne_zero)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) (one_le_pow₀ (by norm_num))))
  have h_step_10881 : 0 ≤ AuxStruct196 := by positivity
  rw [matrixComplexFinsetDef_4]
  refine (norm_card_le_of_complex_lem_4 _ (B := AuxStruct65 ^ D * (2 ^ D * AuxStruct196 ^ 2)) fun x _ => ?_).trans ?_
  · rw [norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [norm_prod]
      calc ∏ i, ‖(M : ℂ) ^ (g - 1) * matrixComplexDef_121 Ω (q.2 i.1).2 (x i)‖ ≤ ∏ _i : auxDef_6263 q j, AuxStruct65 := by
            gcongr with i
            exact complex_norm_le_lem_18 hM hK h_step_54887 _ _
        _ = AuxStruct65 ^ Fintype.card (auxDef_6263 q j) := by rw [Finset.prod_const, Finset.card_univ]
        _ ≤ AuxStruct65 ^ D := pow_le_pow_right₀ h_step_16341 hn
    · refine (norm_card_le_of_complex_lem_4 _ (B := AuxStruct196 ^ 2) fun t _ => ?_).trans ?_
      · rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_mul, sq]
        exact mul_le_mul
          (complex_norm_le_of_card_lem hK h_step_54887 _ _ (by rw [Multiset.card_map, Finset.card_val])
            ((Finset.card_le_univ t).trans hn))
          (complex_norm_le_of_card_lem hK h_step_54887 _ _ (by rw [Multiset.card_map, Finset.card_val])
            ((Finset.card_le_univ _).trans hn)) (norm_nonneg _) h_step_10881
      · rw [Finset.card_powerset, Finset.card_univ]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : g ^ Fintype.card (auxDef_6263 q j) ≤ (g + 1) ^ D :=
      (Nat.pow_le_pow_left (Nat.le_succ g) _).trans (Nat.pow_le_pow_right (Nat.succ_pos g) hn)
    exact_mod_cast this

end Norm

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2944
