import Proofs.CoreArithmetic.PDisjoint
import Proofs.CoreArithmetic.PDetNeZero
import Proofs.ComplexAnalytic.CoreArithmeticNs4000ArtinGaloisEq

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.P
open MatrixLinearNs2372 Matrix Complex
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080)
open EuclideanPlaneR2

theorem core_arithmetic_eq_lem_4722 : IsComplexAnalyticEqPred14 := fun core_arithmetic_iff_lem_726 tm sum_eq_lem_1098 g M hM => by
  obtain ⟨Λ₁, Λ₂⟩ := det_eq_lem_278 hM
  have N := (combinatorics_graph_le_lem_1456 g).2
  have h_le_hyp_14152 : (((M / 2 : ℕ) : ℝ))⁻¹ ≤ (polynomial_rings_eq_lem_2 g : ℝ) ^ (-16 : ℤ) := by
    rw [_root_.zpow_neg, zpow_ofNat]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Λ₂)
  have h_le_hyp_10298 : (polynomial_rings_eq_lem_2 g : ℝ) ^ (-16 : ℤ) ≤ 1 / 2 := (zpow_le_zpow_right₀ (by linarith) (show -16 ≤ -1 by norm_num)).trans (by
    rw [_root_.zpow_neg_one, one_div]
    exact inv_anti₀ two_pos (by linarith))
  have ke : ∀ (i i' : Option (Fin g)) j, (0 : ℝ) ≤ (complexAnalyticDef_42 i + complexAnalyticDef_42 i') j ∧ ((complexAnalyticDef_42 i + complexAnalyticDef_42 i') j : ℝ) ≤ 2 := fun i i' j => by
    have : ∀ i : Option (Fin g), 0 ≤ complexAnalyticDef_42 i j ∧ complexAnalyticDef_42 i j ≤ 1 := fun i => by
      cases i
      exacts [⟨le_rfl, zero_le_one⟩, by rw [complexAnalyticDef_42, Option.elim, Pi.single_apply]; split_ifs <;> omega]
    have a := this i
    have b := this i'
    rw [Pi.add_apply]
    exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩
  have ne : ∀ v ∈ ConvexMeasureNs1340 g, ∀ i j c, CoreArithmeticNs1748 M (complexAnalyticDef_42 i + complexAnalyticDef_42 j) c 1 v ≠ 0 := fun v core_arithmetic_eq_lem_15176 i j c z => by
    have a := (sum_eq_lem_1098 g _ (fun l => (complexAnalyticDef_42 i + complexAnalyticDef_42 j) l - (c (.inr l) % 2 : ℕ) / M) (fun l => (c (.inl l) % 2 : ℕ) / M) [] Λ₁
      (fun l => by
        have : ((c (.inr l) % 2 : ℕ) : ℝ) / M ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 (by
          have := (Nat.two_pow_pos _).trans_le Λ₁
          omega)) M.cast_nonneg
        have : 0 ≤ ((c (.inr l) % 2 : ℕ) : ℝ) / M := by positivity
        exact abs_le.2 ⟨by linarith [ke i j l], by linarith [ke i j l]⟩) (by simp) v core_arithmetic_eq_lem_15176).2.1
    simp only [if_true, List.map_nil, List.prod_nil, one_div] at a
    rw [show matrix_linear_le_lem_2338 _ _ _ (fun _ => 1) v = 0 from z, zero_div, zero_sub, norm_neg, norm_one] at a
    linarith
  obtain ⟨L, hL⟩ : ∃ L : (Fin g → ℤ) → complexAnalyticDef_90 g → ℂ, ∀ k v,
    ex ((fun j => (k j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (k j : ℂ)) / 2) = L k v := ⟨_, fun _ _ => rfl⟩
  have h_eq_hyp_7516 : ∀ k v, L k v ≠ 0 := fun k v => hL k v ▸ CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _
  have e : ∀ i i' (l : List (Fin g)), l.length ≤ 2 → WittSubspaceNs282 (fun v => (polynomial_rings_eq_lem_2 g : ℝ) ^ (-16 : ℤ) * (l.map fun j =>
      (polynomialRingsDef_766 v j j ^ 2)⁻¹).prod) fun v => CoreArithmeticNs1748 M (complexAnalyticDef_42 i + complexAnalyticDef_42 i') 0 (fun u => (l.map fun j => u j - (complexAnalyticDef_42 i + complexAnalyticDef_42 i') j).prod) v /
        L (complexAnalyticDef_42 i + complexAnalyticDef_42 i') v - if l = [] then 1 else 0 := fun i i' l hl => by
    have a := sum_eq_lem_1098 g _ (fun j => (complexAnalyticDef_42 i + complexAnalyticDef_42 i') j) 0 l Λ₁ (fun j => abs_le.2 ⟨by linarith [ke i i' j], by
      linarith [ke i i' j]⟩) hl
    generalize complexAnalyticDef_42 i + complexAnalyticDef_42 i' = k at a
    refine congr tm (mono tm a fun v _ => ?_) fun v _ => by simp [CoreArithmeticNs1748, ← hL, Pi.zero_def]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right h_le_hyp_14152 (List.prod_nonneg fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      positivity)
  have e₀ := fun i i' => ((tm g _ 0 _ 0).2.2.1 (e i i' [] (by simp))).2.2.2 fun _ _ => (mul_one _).trans_le h_le_hyp_10298
  simp only [if_true, add_sub_cancel, List.map_nil, List.prod_nil, mul_one] at e₀
  have IsAbsExistsPred290 : ∀ i i', WittSubspaceNs282 (fun _ => 4 * (polynomial_rings_eq_lem_2 g : ℝ) ^ (-16 : ℤ)) (matrixLinearDef_900 M (complexAnalyticDef_42 i + complexAnalyticDef_42 i')) := fun i i' =>
    congr tm (mono tm (mul tm (e₀ i i').2 (const tm (2 * Real.pi * I)⁻¹)) fun v _ => by
      have : ‖(2 * Real.pi * I : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three])
      have := mul_le_of_le_one_right (show 0 ≤ (polynomial_rings_eq_lem_2 g : ℝ) ^ (-16 : ℤ) by positivity) this
      simp only [Pi.mul_apply, Pi.ofNat_apply]
      linarith) fun v _ => by rw [matrixLinearDef_900, hL, div_eq_mul_inv (log _)]; rfl
  have z : complexAnalyticDef_42 (none : Option (Fin g)) = 0 := rfl
  have ψ : ∀ p, WittSubspaceNs282 (fun _ => 16 * (polynomial_rings_eq_lem_2 g : ℝ) ^ (-16 : ℤ)) fun v : complexAnalyticDef_90 g => IsSuppAbsLePred M v p := fun p =>
    congr tm (mono tm (add tm (add tm (add tm (IsAbsExistsPred290 (some p.1.1) (some p.1.2)) (mvpoly_poly_eq_lem_14 (IsAbsExistsPred290 (some p.1.1) none)))
      (mvpoly_poly_eq_lem_14 (IsAbsExistsPred290 (some p.1.2) none))) (IsAbsExistsPred290 none none)) fun _ _ => by linarith) fun v _ => by
        simp only [IsSuppAbsLePred, z, add_zero, sub_eq_add_neg]
  have Ψ : CombinatoricsGraphNs978 (-15) 0 0 fun v : complexAnalyticDef_90 g => sym (IsSuppAbsLePred M v) := .matrix_linear_eq_lem_192 tm (n := -16) N fun i j => by
    simp only [sym, of_apply, zpow_zero, mul_one]
    split_ifs <;> exact ψ _
  have ψ' : ∀ p, WittSubspaceNs282 (fun _ => 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4) fun v : complexAnalyticDef_90 g => IsSuppAbsLePred M v p := fun p => by
    simpa [sym, p.2, zpow_ofNat] using (Ψ.le tm : CombinatoricsGraphNs978 (-4) 0 0 _) p.1.1 p.1.2
  have D : CombinatoricsGraphNs978 (-15) 0 (-1) fun v : complexAnalyticDef_90 g => complexAnalyticDef_78 M v - 1 := .matrix_linear_eq_lem_192 tm (n := -16) (κ := 4) (by linarith) fun i j =>
    congr tm (mono tm (mul tm (e (some i) none [j] (by simp)) (e₀ (some i) none).1) fun v _ => by
      simp only [List.map, List.prod_cons, List.prod_nil, Pi.ofNat_apply, zpow_zero, _root_.zpow_neg_one]
      linarith) fun v core_arithmetic_eq_lem_15176 => by
      have a := (combinatorics_graph_lt_lem_464 core_arithmetic_iff_lem_726 hM (complexAnalyticDef_42 (some i)) 0).sub' core_arithmetic_iff_lem_726 (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176) (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 j) (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 (complexAnalyticDef_42 (some i) j))
      have b := (combinatorics_graph_lt_lem_464 core_arithmetic_iff_lem_726 hM (complexAnalyticDef_42 (some i)) 0).matrix_det_eq_zero_lem_2 (v := v) (complexAnalyticDef_42 (some i) j) fun _ => 1
      have n := ne v core_arithmetic_eq_lem_15176 (some i) none 0
      have l := h_eq_hyp_7516 (complexAnalyticDef_42 (some i)) v
      simp only [z, add_zero, List.map, List.prod_cons, List.prod_nil, mul_one, Pi.one_def] at b n ⊢
      rw [a, b, if_neg (by simp), Matrix.sub_apply, show (1 : ArtinGaloisNs1088 g) i j = complexAnalyticDef_42 (some i) j by
        simp [complexAnalyticDef_42, one_apply, Pi.single_apply, eq_comm], complexAnalyticDef_78, of_apply, Pi.one_def]
      field
  have m : CombinatoricsGraphNs978 (-15) (-1) (-1) (complexAnalyticDef_6 (g := g) M) := .matrix_linear_eq_lem_192 tm (n := -16) (κ := 4) (by linarith) fun i j =>
    congr tm (mono tm (mul tm (e none none [i, j] (by simp)) (e₀ none none).1) fun v _ => by
      simp only [List.map, List.prod_cons, List.prod_nil, Pi.ofNat_apply, _root_.zpow_neg_one]
      linarith) fun v core_arithmetic_eq_lem_15176 => by
      have l := h_eq_hyp_7516 0 v
      simp only [z, add_zero, List.map, List.prod_cons, List.prod_nil, mul_one, Pi.zero_apply, Int.cast_zero, sub_zero]
      rw [if_neg (by simp), complexAnalyticDef_6, of_apply, MatrixLinearNs2180, Pi.one_def]
      field
  obtain ⟨d, G⟩ := disjointDef tm D (H := fun v => (2 * Real.pi * I : ℂ) • complexAnalyticDef_6 M v) (.matrix_linear_eq_lem_192 tm (n := -15)
    (κ := 2 * ‖(2 * Real.pi * I : ℂ)‖) (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_lt_four]) fun i j =>
      mono tm (mul tm (const tm _) (m i j)) fun _ _ => (mul_assoc _ _ _).ge) Ψ
  simp only [add_sub_cancel] at d G
  refine ⟨ψ', fun i j => congr tm (G i j) fun v _ => by rw [SchemesCurvesNs400, show sym (v + _) = _ from matrixLinearDef_920.map_add _ _]; rfl,
    fun v core_arithmetic_eq_lem_15176 => ⟨ne v core_arithmetic_eq_lem_15176, d v core_arithmetic_eq_lem_15176, det_ne_zero_lem_102 core_arithmetic_eq_lem_15176 (d v core_arithmetic_eq_lem_15176) ψ', fun p => ?_⟩⟩
  have x : ∀ i i', CoreArithmeticNs1748 M (complexAnalyticDef_42 i + complexAnalyticDef_42 i') 0 1 v = ex (matrixLinearDef_900 M (complexAnalyticDef_42 i + complexAnalyticDef_42 i') v) * L (complexAnalyticDef_42 i + complexAnalyticDef_42 i') v := fun i i' => by
    rw [matrixLinearDef_900, hL, ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (div_ne_zero (ne v core_arithmetic_eq_lem_15176 _ _ _) (h_eq_hyp_7516 _ _)),
      div_mul_cancel₀ _ (h_eq_hyp_7516 _ _)]
  have x₁ := fun i => x i none
  have n := fun i => ne v core_arithmetic_eq_lem_15176 i none 0
  simp only [z, add_zero] at x₁ n
  have s : ∀ i : Fin g, (fun j => (complexAnalyticDef_42 (some i) j : ℂ)) = Pi.single i 1 := fun i => funext fun j => by
    simp [complexAnalyticDef_42, Pi.single_apply]
  rw [eq_div_iff (mul_ne_zero (n _) (n _)), MatrixLinearNs2180, ← z, x, x₁, x₁, x₁]
  simp only [← hL, ← CoreArithmeticNs4000.artin_galois_eq_lem_10166, Pi.add_apply, Int.cast_add]
  rw [show (fun j => (complexAnalyticDef_42 (some p.1.1) j : ℂ) + complexAnalyticDef_42 (some p.1.2) j) = _ from congrArg₂ (· + ·) (s _) (s _), s, s, IsSuppAbsLePred,
    show v p = sym v p.1.1 p.1.2 by simp [sym, p.2]]
  refine congrArg _ ?_
  simp [z, mulVec_add, core_arithmetic_eq_lem_16472 v p.1.1 p.1.2, ← Pi.zero_def]
  ring

end CoreArithmeticNs1418.P
