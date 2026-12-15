import Proofs.WittSubspace.FixedDegreeSubmoduleStruct22

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

namespace MatrixLinearNs560

theorem sum_eq_lem_1752 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : CombinatoricsGraphNs4 dep) :
    ∑ l, absDef_436 p b l = Finsupp.weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) b := by
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem sum_le_lem_1406 {p m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    (Γ - 2 * m) * ∑ l, absDef_436 p I l ≤ index p m Γ I := by
  rw [sum_eq_lem_1752]
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have core_arithmetic_eq_lem_15176 : v.1.2 < m + 1 := v.2
  calc (Γ - 2 * m) * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * (Γ - 2 * m)) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))


theorem matrix_linear_prop_of_sum_lem_6 {s r : ℕ} {φ : Type} (P : WittSubspaceNs422 s r φ) {p m W T θ g : ℕ} (hnum : P.CoreArithmeticNs2644 W T θ g)
    (I : CombinatoricsGraphNs4 fun _ : Fin (s + r) => m + 1) (hN : ∑ k, absDef_436 p I k ≤ ((s + r - 1) * T + 3) * p ^ m) :
    P.WittSubspaceNs516 p m T P.j₁ I := by
  obtain ⟨hj1, hjs, -, -, -, -, a, ha, hG⟩ := hnum
  unfold WittSubspaceNs422.WittSubspaceNs516
  by_cases h1 : ∃ k, T * p ^ m ≤ absDef_436 p I k
  · exact Or.inl h1
  by_cases h2 : ∑ k : Fin (s + r) with P.j₁ ≤ k.val, absDef_436 p I k + P.y P.j₁ * p ^ m < (s + r - P.j₁) * T * p ^ m
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  push Not at h1 h2
  set q := p ^ m with hq
  set L := Finset.univ.filter fun k : Fin (s + r) => k.val < P.j₁ with hL
  set U := Finset.univ.filter fun k : Fin (s + r) => P.j₁ ≤ k.val with hU
  have hLc : L.card = P.j₁ := by rw [hL, Fin.card_filter_val_lt]; omega
  have h_step_hyp_53834 : U = Finset.univ.filter fun k : Fin (s + r) => ¬ k.val < P.j₁ := by
    rw [hU]; simp only [not_lt]
  have hUc : U.card = s + r - P.j₁ := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (s + r))))
      (fun k : Fin (s + r) => k.val < P.j₁)
    rw [← hL, ← h_step_hyp_53834, hLc, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hsplit : ∑ k ∈ L, absDef_436 p I k + ∑ k ∈ U, absDef_436 p I k = ∑ k, absDef_436 p I k := by
    rw [h_step_hyp_53834, hL]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  set X : ℤ := ∑ k ∈ L, ((T * q : ℕ) - (absDef_436 p I k : ℤ)) with h_step_hyp_53260
  have hX : X = (P.j₁ : ℤ) * T * q - ∑ k ∈ L, (absDef_436 p I k : ℤ) := by
    rw [h_step_hyp_53260, Finset.sum_sub_distrib, Finset.sum_const, hLc]; push_cast; ring
  have h_le_hyp_540 : ((T : ℤ) - 3 - P.y P.j₁) * q ≤ X := by
    have e1 : ((∑ k ∈ L, absDef_436 p I k : ℕ) : ℤ) + ((∑ k ∈ U, absDef_436 p I k : ℕ) : ℤ) = ((∑ k, absDef_436 p I k : ℕ) : ℤ) := by
      exact_mod_cast hsplit
    have e2 : ((s + r - P.j₁) * T * q : ℕ) ≤ ((∑ k ∈ U, absDef_436 p I k + P.y P.j₁ * q : ℕ) : ℤ) := by
      exact_mod_cast h2
    have matrix_linear_eq_lem_9940 : ((∑ k, absDef_436 p I k : ℕ) : ℤ) ≤ (((s + r - 1) * T + 3) * q : ℕ) := by exact_mod_cast hN
    have c1 : ((s + r - P.j₁ : ℕ) : ℤ) = (s : ℤ) + r - P.j₁ := by push_cast [show P.j₁ ≤ s + r by omega]; ring
    have c2 : ((s + r - 1 : ℕ) : ℤ) = (s : ℤ) + r - 1 := by push_cast [show 1 ≤ s + r by omega]; ring
    push_cast [c1, c2] at e1 e2 matrix_linear_eq_lem_9940
    rw [hX]
    linarith
  have hsum : ∑ k, ((P.σ P.j₁ k : ℤ) * absDef_436 p I k) =
      (T * q : ℤ) * ∑ k, (P.σ P.j₁ k : ℤ) - ∑ k, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (absDef_436 p I k : ℤ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; push_cast; ring_nf
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (a : ℤ) * X ≤ ∑ k, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (absDef_436 p I k : ℤ)) := by
    have hnn : ∀ k, (0 : ℤ) ≤ (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (absDef_436 p I k : ℤ)) := fun k => by
      have := h1 k; push_cast; nlinarith
    calc (a : ℤ) * X = ∑ k ∈ L, (a : ℤ) * ((T * q : ℕ) - (absDef_436 p I k : ℤ)) := by rw [h_step_hyp_53260, Finset.mul_sum]
      _ ≤ ∑ k ∈ L, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (absDef_436 p I k : ℤ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k.val < P.j₁ := (Finset.mem_filter.1 hk).2
        have := h1 k
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha k hk') (by push_cast; linarith)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hnn k
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have polynomial_rings_eq_lem_1442 : (0 : ℤ) ≤ q := by positivity
  have h3 : (a : ℤ) * (((T : ℤ) - 3 - P.y P.j₁) * q) ≤ a * X := mul_le_mul_of_nonneg_left h_le_hyp_540 ha0
  have hG' : ((T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a : ℕ) : ℤ) * q ≤
      ((P.G P.j₁ + T * a : ℕ) : ℤ) * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hG) polynomial_rings_eq_lem_1442
  zify
  push_cast at hG' hsum polynomial_rings_le_of_mvpoly_poly_lem_152 ⊢
  rw [hsum]
  linarith

theorem sum_le_lem_378 {p m D T Γ θ' n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (hD : D + 1 ≤ T)
    (hΓ : Γ = wittSubspaceDef_514 m D n) (hθ : θ' ≤ wittSubspaceDef_168 m D n) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1)
    (hI : index p m Γ I < (θ' + 1) * p ^ m) : ∑ k, absDef_436 p I k ≤ ((n - 1) * T + 3) * p ^ m := by
  set E := (n - 1) * (D + 1) with hE
  have hsplit : 2 * m * (E + 3) = 2 * m * (E + 2) + 2 * m := by ring
  have hG : Γ - 2 * m = 2 * m * (E + 2) + 2 := by
    rw [hΓ, wittSubspaceDef_514, ← hE, hsplit]; omega
  have hlast : θ' + 1 ≤ (E + 3) * (Γ - 2 * m) := by
    have h0 : θ' + 1 ≤ Γ * (E + 1) + 1 := by
      have : wittSubspaceDef_168 m D n = Γ * (E + 1) := by rw [wittSubspaceDef_168, hΓ]
      omega
    have h_step_hyp_63162 : Γ = 2 * m * (E + 3) + 2 := by rw [hΓ, wittSubspaceDef_514]
    rw [hG]
    refine h0.trans ?_
    rw [h_step_hyp_63162]
    nlinarith
  have h1 := sum_le_lem_1406 (p := p) (Γ := Γ) I
  have h2 : (Γ - 2 * m) * ∑ k, absDef_436 p I k < (Γ - 2 * m) * ((E + 3) * p ^ m) := by
    calc (Γ - 2 * m) * ∑ k, absDef_436 p I k < (θ' + 1) * p ^ m := lt_of_le_of_lt h1 hI
      _ ≤ (E + 3) * (Γ - 2 * m) * p ^ m := Nat.mul_le_mul_right _ hlast
      _ = (Γ - 2 * m) * ((E + 3) * p ^ m) := by ring
  have h3 := (Nat.lt_of_mul_lt_mul_left h2).le
  refine h3.trans (Nat.mul_le_mul_right _ ?_)
  have : E ≤ (n - 1) * T := Nat.mul_le_mul_left _ hD
  omega

theorem matrix_linear_le_lem_1804 {g k θ' : ℕ} (hk : θ' ≤ k) : (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : θ' + 1 ≤ (g + k + 2) ^ 2 := le_trans (by omega : θ' + 1 ≤ g + k + 2) (Nat.le_self_pow (by norm_num) _)
  calc (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 3 * (g + k + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (g + k + 2) ^ 5 := by rw [← pow_add]

end MatrixLinearNs560

open MatrixLinearNs560 in
theorem matrix_linear_le_lem_1984 : MatrixLinearNs560 := by
  intro val_fld_5846 h_ne_zero_hyp_538 h_step_hyp_18290 h_le_hyp_4372 hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 hC hΓ hθ hk h_step_hyp_14332 I hI
  have hjs : P.j₁ ≤ s := hC.matrix_linear_le_lem_2140.2.1
  obtain ⟨M, -, h_step_hyp_39844, h_step_hyp_40764⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨P.j₁, by omega⟩ hC
  have h_step_hyp_55712 : P.matrixDef_68 z P.j₁ * M = 1 := h_step_hyp_39844
  have h_le_hyp_11218 : 2 * m + 1 ≤ Γ := by
    have : 2 * m ≤ 2 * m * ((s + r - 1) * (D + 1) + 3) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hΓ, wittSubspaceDef_514]; omega
  obtain ⟨abelianHeightsDef_240, h_ne_zero_hyp_806, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h_ne_zero_hyp_538 p m Γ K (Fin (s + r)) (Fin s ⊕ Fin r) (by omega)
  have h_coeff_eq_hyp_48 : (shift p m z.x Q).coeff I = (mvpolyPolyDerivDef_50 p m z.x (P.matrixDef_68 z P.j₁ * M) Q).coeff I := by
    rw [h_step_hyp_55712, h_step_hyp_18290]
  rw [h_coeff_eq_hyp_48, (matrix_linear_eq_of_mvpoly_poly_lem_12 S M I).1 _ z.x (P.matrixDef_68 z P.j₁) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  by_cases h0 : abelianHeightsDef_240 I' I = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h0)
  obtain ⟨-, -, hind⟩ := h_ne_zero_hyp_806 I' I b hb
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hmem : (mvpolyPolyDerivDef_50 p m z.x (P.matrixDef_68 z P.j₁) Q).coeff I' ∈ 𝔅 :=
    h_step_hyp_14332 ⟨I', hI', matrix_linear_prop_of_sum_lem_6 P hC.matrix_linear_le_lem_2140 I' (sum_le_lem_378 hC.degree_lt hΓ hθ I' hI'), rfl⟩
  have h_sum_le_hyp_118 : ∑ l, absDef_436 p I l ≤ (θ' + 1) * p ^ m := by
    have := sum_le_lem_1406 (p := p) (Γ := Γ) I
    have h1 : 1 ≤ Γ - 2 * m := by omega
    nlinarith
  have hd : abelianHeightsDef_240 I' I ∈ IsSubmoduleAbsLePred p _ K 1 ((θ' + 1 : ℕ) : ℝ) := by
    refine h_le_hyp_4372 p m K (Fin (s + r) × (Fin s ⊕ Fin r)) (abelianHeightsDef_240 I' I) (θ' + 1) fun b' hb' => ?_
    obtain ⟨-, h_step_hyp_57022, -⟩ := h_ne_zero_hyp_806 I' I b' hb'
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [h_step_hyp_57022] using h_sum_le_hyp_118
  have hJ1 : ev K _ (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) (abelianHeightsDef_240 I' I) ∈
      wittSubmoduleWittDef_2 p K (m + 1) (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) ((θ' + 1 : ℕ) : ℝ) :=
    Submodule.mem_map_of_mem hd
  have hJ2 := (val_fld_5846 p K (m + 1) η S w).2.2.2.2.2.2.2 _ (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2)
    ((g + 2) ^ 3) ((θ' + 1 : ℕ) : ℝ) (fun q => h_step_hyp_40764 q.1 q.2) hJ1
  have hle : (((g + 2) ^ 3 : ℕ) : ℝ) * ((θ' + 1 : ℕ) : ℝ) ≤ (((g + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]; exact_mod_cast matrix_linear_le_lem_1804 (by omega)
  exact Submodule.mul_mem_mul hmem ((val_fld_5846 p K (m + 1) η S w).1 hle hJ2)

end Arithmetic2.FixedDegree
