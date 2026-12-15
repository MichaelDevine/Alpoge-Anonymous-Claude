import Proofs.WittSubspace.FieldWittSubspace646
import Proofs.AbelianHeights.PlaneOcticCoreArithmeticNs2126

noncomputable section

namespace Arithmetic2.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

namespace CombinatoricsGraphNs1018

variable {k : Type} [Field k]

theorem ncard_abs_eq_lem [CharZero k] [IsAlgClosed k] {n : ℕ} (hn : 0 < n) {a : k} (ha : a ≠ 0) :
    {z : k | z ^ n = a}.ncard = n := by
  classical
  have h_closed_hyp_32 : {z : k | z ^ n = a} = ↑(Polynomial.nthRoots n a).toFinset := by
    ext z; simp [Polynomial.mem_nthRoots hn]
  rw [h_closed_hyp_32, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup]
  · rw [Polynomial.nthRoots, IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_X_pow_sub_C]
  · exact Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C a (by exact_mod_cast hn.ne') ha)

theorem combinatorics_graph_eq_lem_2518 {R : Type} (y : Fin 4 → R) (j : Fin 3) :
    (y ∘ derivDef_2 j) ∘ derivDef_2 j = y := by
  funext i; simp [derivDef_2]

def core_arithmetic_eq_lem_13672 (p : Fin 3 × k × k) : Set (Fin 4 → k) := {x | IsAbelianHeightsEqPred152 p.2.1 p.2.2 (x ∘ derivDef_2 p.1)}

def absDef_280 (p : Fin 3 × k × k × k) : Set (Fin 4 → k) :=
  {x | IsAbelianHeightsEqPred604 p.2.1 p.2.2.1 p.2.2.2 (x ∘ derivDef_2 p.1)}

theorem abs_eq_lem_332 (N : ℕ) : polynomial_rings_exists_of_prime_lem k N =
    core_arithmetic_eq_lem_13672 '' (Set.univ ×ˢ ({z : k | z ^ N = -1} ×ˢ {z : k | z ^ N = -1})) := by
  ext C
  simp only [polynomial_rings_exists_of_prime_lem, core_arithmetic_eq_lem_13672, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨j, ζ, η, hζ, hη, rfl⟩; exact ⟨j, ζ, η, ⟨hζ, hη⟩, rfl⟩
  · rintro ⟨j, ζ, η, ⟨hζ, hη⟩, rfl⟩; exact ⟨j, ζ, η, hζ, hη, rfl⟩

theorem abs_eq_lem_728 : IsAbsExistsPred28 k =
    absDef_280 '' (Set.univ ×ˢ ({z : k | z ^ 2 = -2} ×ˢ ({z : k | z ^ 8 = 4} ×ˢ
      {z : k | z ^ 8 = 4}))) := by
  ext C
  simp only [IsAbsExistsPred28, absDef_280, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ,
    true_and, Prod.exists]
  constructor
  · rintro ⟨j, δ, β, γ, hδ, hβ, hγ, rfl⟩; exact ⟨j, δ, β, γ, ⟨hδ, hβ, hγ⟩, rfl⟩
  · rintro ⟨j, δ, β, γ, ⟨hδ, hβ, hγ⟩, rfl⟩; exact ⟨j, δ, β, γ, hδ, hβ, hγ, rfl⟩

theorem combinatorics_graph_prop_lem_1474 {N : ℕ} (hN : 0 < N) :
    Set.InjOn (core_arithmetic_eq_lem_13672 (k := k)) (Set.univ ×ˢ ({z : k | z ^ N = -1} ×ˢ {z : k | z ^ N = -1})) := by
  rintro ⟨j, ζ, η⟩ ⟨-, hζ, hη⟩ ⟨j', ζ', η'⟩ ⟨-, hζ', val_fld_128⟩ h
  simp only [Set.mem_ofPred_eq] at hζ hη hζ' val_fld_128
  have prop_fld_972 : ζ ≠ 0 := by rintro rfl; simp [zero_pow hN.ne'] at hζ
  have artin_galois_subset_lem_58 : (![ζ, 1, 0, 0] ∘ derivDef_2 j) ∈ core_arithmetic_eq_lem_13672 (j', ζ', η') := by
    rw [← h]; show IsAbelianHeightsEqPred152 ζ η ((![ζ, 1, 0, 0] ∘ derivDef_2 j) ∘ derivDef_2 j)
    rw [combinatorics_graph_eq_lem_2518]; simp [IsAbelianHeightsEqPred152]
  have h_step_hyp_6864 : (![0, 0, η, 1] ∘ derivDef_2 j) ∈ core_arithmetic_eq_lem_13672 (j', ζ', η') := by
    rw [← h]; show IsAbelianHeightsEqPred152 ζ η ((![0, 0, η, 1] ∘ derivDef_2 j) ∘ derivDef_2 j)
    rw [combinatorics_graph_eq_lem_2518]; simp [IsAbelianHeightsEqPred152]
  have hj : j = j' := by
    have hA := artin_galois_subset_lem_58.1
    fin_cases j <;> fin_cases j' <;> simp [derivDef_2, Equiv.swap_apply_def] at hA ⊢ <;> exact prop_fld_972 hA
  subst hj
  have hA := artin_galois_subset_lem_58.1
  have hB := h_step_hyp_6864.2
  simp only [combinatorics_graph_eq_lem_2518] at hA hB
  simp at hA hB
  simp [hA, hB]

theorem combinatorics_graph_eq_lem_2976 [CharZero k] {δ β γ : k} (hδ : δ ^ 2 = -2) (hβ : β ^ 8 = 4) (hγ : γ ^ 8 = 4)
    {y : Fin 4 → k} (hy : IsAbelianHeightsEqPred604 δ β γ y) (h0 : y 0 = 0) :
    y 2 ^ 8 = y 3 ^ 8 ∧ y 1 ^ 8 = -2 * y 3 ^ 8 := by
  obtain ⟨e1, e2⟩ := hy
  simp only [smul_eq_mul, h0] at e1 e2
  have h2 : δ * y 2 ^ 2 = -(β ^ 2 * y 3 ^ 2) := by linear_combination e2
  have h1 : γ ^ 2 * y 1 ^ 2 = -(δ * β * (y 2 * y 3)) := by linear_combination -e1
  have h_le_hyp_12628 : δ ^ 4 = 4 := by linear_combination (δ ^ 2 - 2) * hδ
  have f1 : γ ^ 8 * y 1 ^ 8 = δ ^ 4 * β ^ 4 * y 2 ^ 4 * y 3 ^ 4 := by
    have := congrArg (· ^ 4) h1; linear_combination this
  have f2 : δ ^ 2 * y 2 ^ 4 = β ^ 4 * y 3 ^ 4 := by
    have := congrArg (· ^ 2) h2; linear_combination this
  have linear_recurrence_eq_lem_228 : δ ^ 4 * y 2 ^ 8 = β ^ 8 * y 3 ^ 8 := by
    have := congrArg (· ^ 4) h2; linear_combination this
  have g1 : 4 * y 1 ^ 8 = 4 * (β ^ 4 * y 2 ^ 4 * y 3 ^ 4) := by
    linear_combination f1 - y 1 ^ 8 * hγ + β ^ 4 * y 2 ^ 4 * y 3 ^ 4 * h_le_hyp_12628
  have g2 : β ^ 4 * y 2 ^ 4 = -2 * y 3 ^ 4 := by
    linear_combination (-1 / 2 : k) * (β ^ 4 * f2 - β ^ 4 * y 2 ^ 4 * hδ + y 3 ^ 4 * hβ)
  constructor
  · linear_combination (1 / 4 : k) * (linear_recurrence_eq_lem_228 - y 2 ^ 8 * h_le_hyp_12628 + y 3 ^ 8 * hβ)
  · linear_combination (1 / 4 : k) * g1 + y 3 ^ 4 * g2

theorem combinatorics_graph_prop_lem_1576 [CharZero k] [IsAlgClosed k] :
    Set.InjOn (absDef_280 (k := k)) (Set.univ ×ˢ ({z : k | z ^ 2 = -2} ×ˢ ({z : k | z ^ 8 = 4} ×ˢ
      {z : k | z ^ 8 = 4}))) := by
  rintro ⟨j, δ, β, γ⟩ ⟨-, hδ, hβ, hγ⟩ ⟨j', δ', β', γ'⟩ ⟨-, prop_fld_1140, hβ', hγ'⟩ h
  simp only [Set.mem_ofPred_eq] at hδ hβ hγ prop_fld_1140 hβ' hγ'
  have prop_fld_1244 : δ ≠ 0 := by rintro rfl; norm_num at hδ
  have h_ne_zero_hyp_1696 : β ≠ 0 := by rintro rfl; norm_num at hβ
  have h_le_hyp_8336 : γ ≠ 0 := by rintro rfl; norm_num at hγ
  have h_le_hyp_8880 : δ' ≠ 0 := by rintro rfl; norm_num at prop_fld_1140
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-β ^ 2 / δ) two_pos
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(δ * β * r) / γ ^ 2) two_pos
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (γ ^ 2 / δ) two_pos
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (δ * γ * t / β ^ 2) two_pos
  have a2 : δ * r ^ 2 + β ^ 2 = 0 := by rw [hr]; field_simp; ring
  have a1 : -(γ ^ 2 * s ^ 2) = δ * β * r := by rw [hs]; field_simp
  have mvpoly_poly_eq_lem_1986 : δ * t ^ 2 - γ ^ 2 = 0 := by rw [ht]; field_simp; ring
  have polynomial_rings_eq_lem_4406 : β ^ 2 * u ^ 2 = δ * γ * t := by rw [hu]; field_simp
  have h_step_hyp_45750 : IsAbelianHeightsEqPred604 δ β γ ![0, s, r, 1] := by
    constructor
    · simp; linear_combination a1
    · simp; linear_combination a2
  have h_eq_hyp_6416 : IsAbelianHeightsEqPred604 δ β γ ![t, 1, 0, u] := by
    constructor
    · simp; linear_combination mvpoly_poly_eq_lem_1986
    · simp; linear_combination polynomial_rings_eq_lem_4406
  have h_step_hyp_8184 : r ^ 8 = 1 := by
    have := (combinatorics_graph_eq_lem_2976 hδ hβ hγ h_step_hyp_45750 rfl).1; simpa using this
  have h_le_hyp_11532 : s ^ 8 = -2 := by
    have := (combinatorics_graph_eq_lem_2976 hδ hβ hγ h_step_hyp_45750 rfl).2; simpa using this
  have mem : ∀ y : Fin 4 → k, IsAbelianHeightsEqPred604 δ β γ y → y ∘ derivDef_2 j ∈ absDef_280 (j', δ', β', γ') := by
    intro y hy
    rw [← h]; show IsAbelianHeightsEqPred604 δ β γ ((y ∘ derivDef_2 j) ∘ derivDef_2 j)
    rwa [combinatorics_graph_eq_lem_2518]
  have hj : j = j' := by
    have hA := combinatorics_graph_eq_lem_2976 prop_fld_1140 hβ' hγ' (mem _ h_step_hyp_45750) (by fin_cases j <;> rfl)
    fin_cases j <;> fin_cases j' <;> simp [derivDef_2, Equiv.swap_apply_def, h_step_hyp_8184, h_le_hyp_11532] at hA ⊢ <;>
      norm_num at hA
  subst hj
  have artin_galois_subset_lem_58 := mem _ h_step_hyp_45750
  have h_step_hyp_6864 := mem _ h_eq_hyp_6416
  simp only [absDef_280, Set.mem_ofPred_eq, combinatorics_graph_eq_lem_2518] at artin_galois_subset_lem_58 h_step_hyp_6864
  obtain ⟨h_le_hyp_4932, a2'⟩ := artin_galois_subset_lem_58
  obtain ⟨h_le_hyp_13800, h_eq_hyp_4788⟩ := h_step_hyp_6864
  simp at h_le_hyp_4932 a2' h_le_hyp_13800 h_eq_hyp_4788
  have hr0 : r ≠ 0 := by rintro rfl; apply h_ne_zero_hyp_1696; simpa using a2
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by rintro rfl; apply h_le_hyp_8336; simpa using mvpoly_poly_eq_lem_1986
  have matrix_det_ne_zero_of_lin_indep_lem_4 : β ^ 2 * δ' = β' ^ 2 * δ := by linear_combination δ' * a2 - δ * a2'
  have gg : γ ^ 2 * δ' = γ' ^ 2 * δ := by linear_combination -δ' * mvpoly_poly_eq_lem_1986 + δ * h_le_hyp_13800
  have h_diff_on_diff_hyp_6 : (δ' - δ) * (δ' + δ) = 0 := by linear_combination prop_fld_1140 - hδ
  rcases mul_eq_zero.1 h_diff_on_diff_hyp_6 with hd | hd
  · have hd : δ' = δ := by linear_combination hd
    subst hd
    have prop_fld_1236 : β' ^ 2 = β ^ 2 := mul_right_cancel₀ h_le_hyp_8880 (by linear_combination -matrix_det_ne_zero_of_lin_indep_lem_4)
    have h_step_hyp_19418 : γ' ^ 2 = γ ^ 2 := mul_right_cancel₀ h_le_hyp_8880 (by linear_combination -gg)
    have e1 : δ' * r * (β - β') = 0 := by linear_combination -a1 + h_le_hyp_4932 + s ^ 2 * h_step_hyp_19418
    have e2 : δ' * t * (γ - γ') = 0 := by linear_combination -polynomial_rings_eq_lem_4406 + h_eq_hyp_4788 - u ^ 2 * prop_fld_1236
    simp only [mul_eq_zero, h_le_hyp_8880, hr0, matrix_linear_exists_lem_1318, false_or, sub_eq_zero] at e1 e2
    rw [e1, e2]
  · have hd : δ' = -δ := by linear_combination hd
    subst hd
    have prop_fld_1236 : β' ^ 2 = -β ^ 2 := mul_right_cancel₀ prop_fld_1244 (by linear_combination -matrix_det_ne_zero_of_lin_indep_lem_4)
    have h_step_hyp_19418 : γ' ^ 2 = -γ ^ 2 := mul_right_cancel₀ prop_fld_1244 (by linear_combination -gg)
    have e1 : δ * r * (β - β') = 0 := by linear_combination -a1 - h_le_hyp_4932 - s ^ 2 * h_step_hyp_19418
    simp only [mul_eq_zero, prop_fld_1244, hr0, false_or, sub_eq_zero] at e1
    subst e1
    exact absurd (by linear_combination (1 / 2 : k) * prop_fld_1236 : β ^ 2 = 0) (pow_ne_zero 2 h_ne_zero_hyp_1696)

theorem disjoint_ne_zero_lem [CharZero k] : Disjoint (polynomial_rings_exists_of_prime_lem k 8) (IsAbsExistsPred28 k) := by
  rw [Set.disjoint_left]
  rintro C ⟨j, ζ, η, hζ, hη, rfl⟩ ⟨j', δ, β, γ, hδ, hβ, hγ, hC⟩
  have prop_fld_972 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  have prop_fld_1244 : δ ≠ 0 := by rintro rfl; norm_num at hδ
  have h_le_hyp_8336 : γ ≠ 0 := by rintro rfl; norm_num at hγ
  have artin_galois_subset_lem_58 : (![ζ, 1, 0, 0] ∘ derivDef_2 j) ∈ {x : Fin 4 → k | IsAbelianHeightsEqPred604 δ β γ (x ∘ derivDef_2 j')} := by
    rw [← hC]; show IsAbelianHeightsEqPred152 ζ η ((![ζ, 1, 0, 0] ∘ derivDef_2 j) ∘ derivDef_2 j)
    rw [combinatorics_graph_eq_lem_2518]; simp [IsAbelianHeightsEqPred152]
  obtain ⟨e1, e2⟩ := artin_galois_subset_lem_58
  fin_cases j <;> fin_cases j' <;> simp [derivDef_2, Equiv.swap_apply_def] at e1 e2 <;>
    simp_all

end CombinatoricsGraphNs1018

open CombinatoricsGraphNs1018 in
theorem CombinatoricsGraphNs1018 : CoreArithmeticNs2632 := by
  intro k _ _ _
  refine ⟨fun N hN => ?_, ?_, disjoint_ne_zero_lem⟩
  · rw [abs_eq_lem_332, (combinatorics_graph_prop_lem_1474 hN).ncard_image, Set.ncard_prod, Set.ncard_prod,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      ncard_abs_eq_lem hN (neg_ne_zero.2 one_ne_zero)]
    ring
  · rw [abs_eq_lem_728, combinatorics_graph_prop_lem_1576.ncard_image, Set.ncard_prod, Set.ncard_prod,
      Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      ncard_abs_eq_lem two_pos (by norm_num), ncard_abs_eq_lem (by norm_num) (by norm_num)]
    norm_num

end Arithmetic2.PlaneOctic
