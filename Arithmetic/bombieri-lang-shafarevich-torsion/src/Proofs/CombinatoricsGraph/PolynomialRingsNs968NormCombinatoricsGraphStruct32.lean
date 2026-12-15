import Proofs.CombinatoricsGraph.PolynomialRingsNs968SumEqMatrix

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs968

open MvPolynomial Matrix Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.MatrixLinearNs2836 CoreArithmeticNs2522 CombinatoricsGraphNs334 CoreArithmeticNs1168.K
open scoped Nat

variable {g M s D : ℕ}

abbrev CombinatoricsGraphStruct32 (g M s D : ℕ) : Type :=
  (Fin s → CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M) × (Fin D → Fin s × (Fin g → MatrixStruct28 g M) × Fin g)

abbrev MatrixStruct56 (q : CombinatoricsGraphStruct32 g M s D) (j : Fin s) : Type := {i : Fin D // (q.2 i).1 = j}

def matrixCardSumDef (q : CombinatoricsGraphStruct32 g M s D) (j : Fin s) (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  ∑ x : MatrixStruct56 q j → Fin g, (∏ i, (M : ℂ) ^ (g - 1) * matrixSumMatrixDef_18 τ (q.2 i.1).2 (x i)) *
    ∑ t ∈ (Finset.univ : Finset (MatrixStruct56 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
      (((M : ℂ) ^ t.card * matrixDef_900 (t.val.map x) M τ 0 (q.1 j).1) *
        ((M : ℂ) ^ (Finset.univ \ t).card * matrixDef_900 ((Finset.univ \ t).val.map x) M τ 0 (q.1 j).2))

theorem card_sum_mem_of_matrix_lem_2 (hH : CombinatoricsGraphNs1002) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (q : CombinatoricsGraphStruct32 g M s D) (j : Fin s) :
    mvpolyPolyDef_22 τ (q.1 j) (∏ i with (q.2 i).1 = j, mvpolyPolyMatrixDef_62 τ (q.2 i).2) =
      ∑ x : MatrixStruct56 q j → Fin g, (∏ i, matrixSumMatrixDef_18 τ (q.2 i.1).2 (x i)) *
        ∑ t ∈ (Finset.univ : Finset (MatrixStruct56 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
          (matrixDef_900 (t.val.map x) M τ 0 (q.1 j).1 * matrixDef_900 ((Finset.univ \ t).val.map x) M τ 0 (q.1 j).2) := by
  obtain ⟨matrixLinearDef_1242, hmono⟩ := hH g M τ (q.1 j) hτ
  let L : MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ := IsLinearMap.mk' _ matrixLinearDef_1242
  have hL : ∀ P, mvpolyPolyDef_22 τ (q.1 j) P = L P := fun _ => rfl
  rw [Finset.prod_subtype (Finset.univ.filter fun i => (q.2 i).1 = j) (p := fun i => (q.2 i).1 = j)
    (fun i => by simp)]
  simp only [sum_eq_of_matrix_lem_192]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, hL, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, C_mul', map_smul, smul_eq_mul, ← hL, hmono]

theorem prod_eq_of_matrix_lem_10 (hH : CombinatoricsGraphNs1002) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (q : CombinatoricsGraphStruct32 g M s D) : (M : ℂ) ^ (g * D) * matrixDef_238 τ q = ∏ j, matrixCardSumDef q j τ := by
  have hcard : D = ∑ j : Fin s, Fintype.card (MatrixStruct56 q j) := by
    simp only [MatrixStruct56, Fintype.card_subtype]
    simpa using Finset.card_eq_sum_card_fiberwise (f := fun i => (q.2 i).1) (s := Finset.univ)
      (t := Finset.univ) fun _ _ => Finset.mem_univ _
  have deriv_coeff_nat_deg_le_lem_6 : (M : ℂ) ^ (g * D) = ∏ j : Fin s, (M : ℂ) ^ (g * Fintype.card (MatrixStruct56 q j)) := by
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← hcard]
  rw [deriv_coeff_nat_deg_le_lem_6, matrixDef_238, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  set n := Fintype.card (MatrixStruct56 q j)
  have hn : g * n = (g - 1) * n + n := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · have : n = 0 := Fintype.card_eq_zero_iff.2 ⟨fun i => by have := (q.2 i.1).2.2.isLt; omega⟩
      simp [this]
    · rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h0]
  rw [card_sum_mem_of_matrix_lem_2 hH hτ, matrixCardSumDef]
  simp only [Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => ?_
  have ht : t.card + (Finset.univ \ t).card = n := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ t), Finset.card_univ]
  have e : (M : ℂ) ^ (g * n) = ((M : ℂ) ^ (g - 1)) ^ n * ((M : ℂ) ^ t.card * (M : ℂ) ^ (Finset.univ \ t).card) := by
    rw [← pow_mul, ← pow_add, ← pow_add, ht, hn]
  rw [e]
  ring

theorem card_le_lem_690 (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ g * g := by
  simpa using Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))

def cardDef_50 (g : ℕ) : ℕ := g * (1 + 2 * g + Fintype.card (Sym2 (Fin g))) + g !

def cardAbsDef (g D : ℕ) : ℕ := D * (cardDef_50 g + Fintype.card (Sym2 (Fin g))) +
  (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)) + 2 ^ D) + Fintype.card (Sym2 (Fin g)) + (g + 1) ^ D

theorem abs_eq_lem_1544 (e : MatrixStruct28 g M) (j : Fin g) :
    CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} (1 + 2 * g) fun ξ => (M : ℂ) * mvpolyPolyMatrixDef (matrixSumDef M ξ) e j := by
  have h := card_abs_eq_lem_28 (M := M) {j} e.1
  rw [Multiset.card_singleton] at h
  exact h.congr fun ξ _ => by rw [pow_one]; rfl

theorem abs_eq_lem_48 (q : (Fin g → MatrixStruct28 g M) × Fin g) (l : Fin g) :
    CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} (cardDef_50 g) fun ξ => (M : ℂ) ^ (g - 1) * matrixSumMatrixDef_18 (matrixSumDef M ξ) q l := by
  have h := CombinatoricsGraphNs868.det (H := {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)}) (A := 1 + 2 * g)
    (F := fun ξ => ((M : ℂ) • (of fun i j => mvpolyPolyMatrixDef (matrixSumDef M ξ) (q.1 i) j)ᵀ).updateRow l (Pi.single q.2 1))
    fun i j => ?_
  · rw [Fintype.card_fin] at h
    exact h.congr fun ξ _ => (det_eq_of_matrix_lem_48 _ q l).symm
  · by_cases hi : i = l
    · by_cases hj : j = q.2
      · exact ((CombinatoricsGraphNs868.const (H := {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)}) (z := 1) IsOfFinOrder.one).mono
          (Nat.zero_le _)).congr fun ξ _ => by simp [updateRow_apply, hi, hj]
      · exact ((CombinatoricsGraphNs868.core_arithmetic_prop_lem_8 (H := {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)}) (A := 1 + 2 * g) (s := (∅ : Finset Unit))
          (F := fun _ _ => 0) (by simp)).mono (by simp)).congr fun ξ _ => by simp [updateRow_apply, hi, hj]
    · exact (abs_eq_lem_1544 (q.1 j) i).congr fun ξ _ => by simp [updateRow_apply, hi]

theorem card_norm_sum_le_lem {ι : Type} (T : Finset ι) {f : ι → ℂ} {B : ℝ} (h : ∀ i ∈ T, ‖f i‖ ≤ B) :
    ‖∑ i ∈ T, f i‖ ≤ T.card * B :=
  (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))

theorem abs_eq_lem_426 (q : CombinatoricsGraphStruct32 g M s D) (j : Fin s) :
    CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} (cardAbsDef g D) fun ξ => matrixCardSumDef q j (matrixSumDef M ξ) := by
  set H : Set (Sym2 (Fin g) → ℂ) := {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)}
  have hn : Fintype.card (MatrixStruct56 q j) ≤ D := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin D)
  have hP : ∀ x : MatrixStruct56 q j → Fin g, CombinatoricsGraphNs868 H (Fintype.card (MatrixStruct56 q j) * (cardDef_50 g + Fintype.card (Sym2 (Fin g)))) fun ξ =>
      ∏ i, (M : ℂ) ^ (g - 1) * matrixSumMatrixDef_18 (matrixSumDef M ξ) (q.2 i.1).2 (x i) := fun x => by
    simpa using CombinatoricsGraphNs868.sum_prod_mem_of_mvpoly_poly_lem (s := Finset.univ) fun i _ => abs_eq_lem_48 (M := M) (q.2 i.1).2 (x i)
  have hm : ∀ (u : Multiset (Fin g)) (c : CoreArithmeticNs3768 g M) (k : ℕ), Multiset.card u = k → k ≤ D →
      CombinatoricsGraphNs868 H (D + 2 * g) fun ξ => (M : ℂ) ^ k * matrixDef_900 u M (matrixSumDef M ξ) 0 c := by
    rintro u c k rfl hk
    exact (card_abs_eq_lem_28 u c).mono (by omega)
  have hI : ∀ a : ℕ, IsOfFinOrder (Complex.I ^ a) := fun a =>
    (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, Complex.I_pow_four⟩).pow
  have hS : ∀ x : MatrixStruct56 q j → Fin g, CombinatoricsGraphNs868 H (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)) + 2 ^ D) fun ξ =>
      ∑ t ∈ (Finset.univ : Finset (MatrixStruct56 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
        (((M : ℂ) ^ t.card * matrixDef_900 (t.val.map x) M (matrixSumDef M ξ) 0 (q.1 j).1) *
          ((M : ℂ) ^ (Finset.univ \ t).card *
            matrixDef_900 ((Finset.univ \ t).val.map x) M (matrixSumDef M ξ) 0 (q.1 j).2)) := fun x => by
    have hT : ∀ t ∈ (Finset.univ : Finset (MatrixStruct56 q j)).powerset, CombinatoricsGraphNs868 H (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)))
        fun ξ => Complex.I ^ (Finset.univ \ t).card *
          (((M : ℂ) ^ t.card * matrixDef_900 (t.val.map x) M (matrixSumDef M ξ) 0 (q.1 j).1) *
            ((M : ℂ) ^ (Finset.univ \ t).card *
              matrixDef_900 ((Finset.univ \ t).val.map x) M (matrixSumDef M ξ) 0 (q.1 j).2)) := fun t _ => by
      have h1 := hm (t.val.map x) (q.1 j).1 t.card (by rw [Multiset.card_map, Finset.card_val])
        ((Finset.card_le_univ t).trans hn)
      have h2 := hm ((Finset.univ \ t).val.map x) (q.1 j).2 (Finset.univ \ t).card (by rw [Multiset.card_map, Finset.card_val])
        ((Finset.card_le_univ _).trans hn)
      exact ((h1.mul h2).combinatorics_graph_eq_lem_8 (hI _)).mono (le_of_eq (by ring))
    refine (CombinatoricsGraphNs868.core_arithmetic_prop_lem_8 hT).mono ?_
    rw [Finset.card_powerset, Finset.card_univ]
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hn
    omega
  have hX : ∀ x : MatrixStruct56 q j → Fin g, CombinatoricsGraphNs868 H (cardAbsDef g D - (g + 1) ^ D) fun ξ =>
      (∏ i, (M : ℂ) ^ (g - 1) * matrixSumMatrixDef_18 (matrixSumDef M ξ) (q.2 i.1).2 (x i)) *
        ∑ t ∈ (Finset.univ : Finset (MatrixStruct56 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
          (((M : ℂ) ^ t.card * matrixDef_900 (t.val.map x) M (matrixSumDef M ξ) 0 (q.1 j).1) *
            ((M : ℂ) ^ (Finset.univ \ t).card *
              matrixDef_900 ((Finset.univ \ t).val.map x) M (matrixSumDef M ξ) 0 (q.1 j).2)) := fun x => by
    refine ((hP x).mul (hS x)).mono ?_
    have := Nat.mul_le_mul_right (cardDef_50 g + Fintype.card (Sym2 (Fin g))) hn
    simp only [cardAbsDef]
    omega
  refine (CombinatoricsGraphNs868.core_arithmetic_prop_lem_8 fun x _ => hX x).mono ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have h1 : g ^ Fintype.card (MatrixStruct56 q j) ≤ (g + 1) ^ D :=
    (Nat.pow_le_pow_left (Nat.le_succ g) _).trans (Nat.pow_le_pow_right (Nat.succ_pos g) hn)
  simp only [cardAbsDef]
  generalize 2 ^ D = u
  omega

section Norm
variable {K : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem norm_le_lem_716 (hK : 0 < K) (h_step_hyp_61992 : MatrixLinearNs242 (1 / (K : ℝ)) Ω) (e : MatrixStruct28 g M) (j : Fin g) :
    ‖(M : ℂ) * mvpolyPolyMatrixDef Ω e j‖ ≤ M * 12 ^ (K * g) := by
  have h := card_norm_le_of_matrix_lem_6 (M := M) hK {j} e.1 h_step_hyp_61992
  rw [Multiset.card_singleton, Nat.cast_one, one_pow, one_mul] at h
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem norm_le_lem_152 (hM : 0 < M) (hK : 0 < K) (h_step_hyp_61992 : MatrixLinearNs242 (1 / (K : ℝ)) Ω)
    (q : (Fin g → MatrixStruct28 g M) × Fin g) (l : Fin g) :
    ‖(M : ℂ) ^ (g - 1) * matrixSumMatrixDef_18 Ω q l‖ ≤ g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g := by
  rw [det_eq_of_matrix_lem_48]
  refine det_card_le_of_matrix_lem_2 _ fun i k => ?_
  have hB : (1 : ℝ) ≤ M * 12 ^ (K * g) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) (one_le_pow₀ (by norm_num))
  by_cases hi : i = l
  · rw [updateRow_apply, if_pos hi]
    by_cases hk : k = q.2
    · simp [hk, hB]
    · simp only [Pi.single_apply, hk, if_false, norm_zero]
      linarith
  · rw [updateRow_apply, if_neg hi, Matrix.smul_apply, transpose_apply, of_apply, smul_eq_mul]
    exact norm_le_lem_716 hK h_step_hyp_61992 _ _

theorem norm_le_of_card_lem (hK : 0 < K) (h_step_hyp_61992 : MatrixLinearNs242 (1 / (K : ℝ)) Ω) (u : Multiset (Fin g))
    (c : CoreArithmeticNs3768 g M) {k : ℕ} (hu : Multiset.card u = k) (hk : k ≤ D) :
    ‖(M : ℂ) ^ k * matrixDef_900 u M Ω 0 c‖ ≤ ((M : ℝ) * D + 1) ^ D * 12 ^ (K * g) := by
  have h := card_norm_le_of_matrix_lem_6 (M := M) hK u c h_step_hyp_61992
  rw [hu] at h
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have h1 : ((M : ℝ) * k) ^ k ≤ ((M : ℝ) * D + 1) ^ D := by
    refine (pow_le_pow_left₀ (by positivity) ?_ k).trans (pow_le_pow_right₀ (by nlinarith [M.cast_nonneg (α := ℝ), D.cast_nonneg (α := ℝ)]) hk)
    have : (k : ℝ) ≤ D := by exact_mod_cast hk
    nlinarith [M.cast_nonneg (α := ℝ)]
  calc (M : ℝ) ^ k * ‖matrixDef_900 u M Ω 0 c‖ ≤ (M : ℝ) ^ k * ((k : ℝ) ^ k * 12 ^ (K * g)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((M : ℝ) * k) ^ k * 12 ^ (K * g) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

theorem norm_le_lem_924 (hM : 0 < M) (hK : 0 < K) (h_step_hyp_61992 : MatrixLinearNs242 (1 / (K : ℝ)) Ω)
    (q : CombinatoricsGraphStruct32 g M s D) (j : Fin s) :
    ‖matrixCardSumDef q j Ω‖ ≤ ((g : ℝ) + 1) ^ D * ((g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g) ^ D *
      (2 ^ D * (((M : ℝ) * D + 1) ^ D * 12 ^ (K * g)) ^ 2)) := by
  have hn : Fintype.card (MatrixStruct56 q j) ≤ D := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin D)
  set ArtinGaloisNs452 : ℝ := g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g
  set MatrixLinearNs1586 : ℝ := ((M : ℝ) * D + 1) ^ D * 12 ^ (K * g)
  have h_le_hyp_4490 : 1 ≤ ArtinGaloisNs452 := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 g.factorial_ne_zero)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) (one_le_pow₀ (by norm_num))))
  have h_eq_hyp_1912 : 0 ≤ MatrixLinearNs1586 := by positivity
  rw [matrixCardSumDef]
  refine (card_norm_sum_le_lem _ (B := ArtinGaloisNs452 ^ D * (2 ^ D * MatrixLinearNs1586 ^ 2)) fun x _ => ?_).trans ?_
  · rw [norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [norm_prod]
      calc ∏ i, ‖(M : ℂ) ^ (g - 1) * matrixSumMatrixDef_18 Ω (q.2 i.1).2 (x i)‖ ≤ ∏ _i : MatrixStruct56 q j, ArtinGaloisNs452 := by
            gcongr with i
            exact norm_le_lem_152 hM hK h_step_hyp_61992 _ _
        _ = ArtinGaloisNs452 ^ Fintype.card (MatrixStruct56 q j) := by rw [Finset.prod_const, Finset.card_univ]
        _ ≤ ArtinGaloisNs452 ^ D := pow_le_pow_right₀ h_le_hyp_4490 hn
    · refine (card_norm_sum_le_lem _ (B := MatrixLinearNs1586 ^ 2) fun t _ => ?_).trans ?_
      · rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_mul, sq]
        exact mul_le_mul
          (norm_le_of_card_lem hK h_step_hyp_61992 _ _ (by rw [Multiset.card_map, Finset.card_val])
            ((Finset.card_le_univ t).trans hn))
          (norm_le_of_card_lem hK h_step_hyp_61992 _ _ (by rw [Multiset.card_map, Finset.card_val])
            ((Finset.card_le_univ _).trans hn)) (norm_nonneg _) h_eq_hyp_1912
      · rw [Finset.card_powerset, Finset.card_univ]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : g ^ Fintype.card (MatrixStruct56 q j) ≤ (g + 1) ^ D :=
      (Nat.pow_le_pow_left (Nat.le_succ g) _).trans (Nat.pow_le_pow_right (Nat.succ_pos g) hn)
    exact_mod_cast this

end Norm

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs968
