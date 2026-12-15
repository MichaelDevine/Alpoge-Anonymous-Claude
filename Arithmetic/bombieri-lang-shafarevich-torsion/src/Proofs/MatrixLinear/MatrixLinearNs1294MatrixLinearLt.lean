import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1294MatrixLinearEventually

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.H.MatrixLinearNs1294

open Finset

noncomputable section

theorem matrix_linear_lt_lem_302 {n : ℕ} (P : ArtinGaloisNs1844 n) (u : ℂ) (hu : u ∈ MatrixLinearNs4) (k : Fin n) :
    0 < (P.β u k).im := by
  have hu' : 0 < u.im := hu
  have hq : complexAnalyticDef_42 u ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, exp_norm_eq_lem_42, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have h1 := P.prop_fld_328 k (complexAnalyticDef_42 u) hq
  have h2 := P.val_fld_6608
  have h3 : 0 ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) hu'.le
  have h4 : (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (complexAnalyticDef_42 u)).im := by
    simp [ArtinGaloisNs1844.β, Complex.add_im, Complex.mul_im]
  rw [h4]
  linarith

theorem matrix_linear_lt_lem_260 (E X z s : ℕ) (hz2 : 2 ≤ z) (h_le_hyp_11242 : z ≤ 8) (hs : s ≤ 2)
    (hK : 319277809664 * X < E + 1) :
    4 * ((2 * (2 * E) + 1) ^ s * (2 ^ 8 * X * (8 * E + E + 2 * E + 1) ^ (z - 1))) <
      (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) := by
  have hF0 : 0 < E + 1 := by omega
  have h1 : (2 * (2 * E) + 1) ^ s ≤ 16 * (E + 1) ^ s := by
    calc (2 * (2 * E) + 1) ^ s ≤ (4 * (E + 1)) ^ s := Nat.pow_le_pow_left (by omega) s
      _ = 4 ^ s * (E + 1) ^ s := mul_pow _ _ _
      _ ≤ 16 * (E + 1) ^ s := Nat.mul_le_mul_right _ (by
          calc 4 ^ s ≤ 4 ^ 2 := Nat.pow_le_pow_right (by norm_num) hs
            _ = 16 := by norm_num)
  have h2 : (8 * E + E + 2 * E + 1) ^ (z - 1) ≤ 11 ^ 7 * (E + 1) ^ (z - 1) := by
    calc (8 * E + E + 2 * E + 1) ^ (z - 1) ≤ (11 * (E + 1)) ^ (z - 1) :=
          Nat.pow_le_pow_left (by omega) _
      _ = 11 ^ (z - 1) * (E + 1) ^ (z - 1) := mul_pow _ _ _
      _ ≤ 11 ^ 7 * (E + 1) ^ (z - 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpos : 0 < (E + 1) ^ s * (E + 1) ^ (z - 1) := Nat.mul_pos (pow_pos hF0 _) (pow_pos hF0 _)
  have matrix_linear_eq_lem_5150 : (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) = (E + 1) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := by
    rw [← pow_add, ← pow_add, ← pow_succ']
    congr 1
    omega
  calc 4 * ((2 * (2 * E) + 1) ^ s * (2 ^ 8 * X * (8 * E + E + 2 * E + 1) ^ (z - 1)))
      ≤ 4 * (16 * (E + 1) ^ s * (2 ^ 8 * X * (11 ^ 7 * (E + 1) ^ (z - 1)))) := by gcongr
    _ = (319277809664 * X) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := by ring
    _ < (E + 1) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := Nat.mul_lt_mul_of_pos_right hK hpos
    _ = (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) := matrix_linear_eq_lem_5150.symm

def prodDef_38 {n : ℕ} (T : Finset (Fin n)) (m : T → ℕ) (k : Fin n) : ℕ :=
  if h : k ∈ T then m ⟨k, h⟩ else 0

theorem matrix_linear_prop_of_prod_lem_2 {n : ℕ} (T : Finset (Fin n)) (t : Fin n → ℂ) (m : T → ℕ) :
    ∏ k, t k ^ prodDef_38 T m k = ∏ s : T, t s ^ m s := by
  rw [← Finset.prod_subset (Finset.subset_univ T) (fun k _ hk => by simp [prodDef_38, hk])]
  rw [← Finset.prod_coe_sort T]
  apply Finset.prod_congr rfl
  intro s _
  simp [prodDef_38, s.2]

def toF {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) : T →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun s => (m s : ℕ))

theorem matrix_linear_eq_lem_5260 {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) (s : T) :
    toF m s = (m s : ℕ) := by
  simp [toF]

theorem matrix_linear_eq_lem_4898 {n : ℕ} {T : Finset (Fin n)} {E : ℕ} {m m' : T → Fin (E + 1)}
    (h : toF m = toF m') : m = m' := by
  funext s
  apply Fin.ext
  rw [← matrix_linear_eq_lem_5260 m s, ← matrix_linear_eq_lem_5260 m' s, h]

theorem matrix_linear_prop_of_mvpoly_poly_lem_326 {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) (t : T → ℂ) :
    MvPolynomial.eval t (MvPolynomial.monomial (toF m) (1 : ℂ)) = ∏ s : T, t s ^ (m s : ℕ) := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [matrix_linear_eq_lem_5260]

end

end PolynomialRingsNs360.H.MatrixLinearNs1294

namespace PolynomialRingsNs360.H

open PolynomialRingsNs360.H.MatrixLinearNs1294 Finset

theorem abs_sum_le_lem_176 (h_step_hyp_62540 : IsCardLePred40) (h1b : IsCardLePred20) (h2 : PolynomialRingsNs38) : ArtinGaloisNs2688 := by
  classical
  intro n P S i k i' k' v1 v2 MatrixLinearNs1282 x z δ hconst h_mem_hyp_1638 hv1 h_step_hyp_53570 h_step_hyp_59132 h_mem_hyp_1862 matrix_linear_eq_lem_4296 h_mem_hyp_4102 hrel h_sum_hyp_324
    mvpoly_poly_supp_mem_lem_114 h_step_hyp_35390 hz2 h_le_hyp_11242 hδ h_step_hyp_42128 J' hJ'
  set E := 2 ^ 39 * δ ^ 8 with hE
  set T := CoreArithmeticNs38 S i k i' k' with hT
  have prop_fld_2 : ∀ (w : Fin n) (U : Finset (Fin n)), (w ∈ S → w ∈ U) →
      (w ∈ U ∨ ∃ c : ℂ, ∀ u ∈ MatrixLinearNs1282, P.β u w = c) := by
    intro w U hU
    by_cases hw : w ∈ S
    · exact Or.inl (hU hw)
    · obtain ⟨c, hc⟩ := hconst w hw
      exact Or.inr ⟨c, fun u hu => hc u (h_mem_hyp_4102 (Finset.mem_coe.2 hu))⟩
  have h_mem_hyp_4026 : ∀ w, w ∈ S → (w = i ∨ w = k ∨ w = i' ∨ w = k') → w ∈ T := by
    intro w hw hw'
    refine Finset.mem_inter.2 ⟨hw, ?_⟩
    rcases hw' with h | h | h | h <;> simp [h]
  have core_arithmetic_eq_of_has_deriv_lem : ∀ (a : Fin n), ∀ u ∈ MatrixLinearNs1282, 0 < (P.β u a).im :=
    fun a u hu => matrix_linear_lt_lem_302 P u (h_mem_hyp_4102 (Finset.mem_coe.2 hu)) a
  have h_mem_hyp_4040 : v1 ∈ T := h_mem_hyp_4026 v1 h_mem_hyp_1638 (by rcases hv1 with h | h <;> simp [h])
  have h_mem_hyp_988 : v2 ∈ T := h_mem_hyp_4026 v2 h_mem_hyp_1862 (by rcases matrix_linear_eq_lem_4296 with h | h <;> simp [h])
  have h21 : v2 ≠ v1 := by
    rintro rfl
    rcases matrix_linear_eq_lem_4296 with h | h
    · exact h_step_hyp_53570 h
    · exact h_step_hyp_59132 h
  have h_mem_hyp_2148 : v2 ∈ T.erase v1 := Finset.mem_erase.2 ⟨h21, h_mem_hyp_988⟩
  set MatrixLinearNs352 := (T.erase v1).erase v2 with val_fld_6406
  have h_finrank_hyp_70 : MatrixLinearNs352.card + 2 = T.card := by
    rw [val_fld_6406, Finset.card_erase_of_mem h_mem_hyp_2148, Finset.card_erase_of_mem h_mem_hyp_4040]
    have : 0 < T.card := Finset.card_pos.2 ⟨v1, h_mem_hyp_4040⟩
    have : 1 < T.card := by
      have := Finset.card_erase_of_mem h_mem_hyp_4040
      have : 0 < (T.erase v1).card := Finset.card_pos.2 ⟨v2, h_mem_hyp_2148⟩
      omega
    omega
  have h_card_le_hyp_80 : T.card ≤ 4 := by
    have hsub : T ⊆ ({i, k, i', k'} : Finset (Fin n)) := Finset.inter_subset_right
    have a0 := Finset.card_le_card hsub
    have a1 := Finset.card_insert_le i ({k, i', k'} : Finset (Fin n))
    have a2 := Finset.card_insert_le k ({i', k'} : Finset (Fin n))
    have a3 := Finset.card_insert_le i' ({k'} : Finset (Fin n))
    have polynomial_rings_le_lem_1128 := Finset.card_singleton k'
    omega
  have witt_subspace_eq_lem_336 : IsMatrixLinearPropPred32 P.β MatrixLinearNs1282 x (T.erase v1) v1 := by
    refine matrix_linear_mem_lem_1214 n P.β MatrixLinearNs1282 x 0 i k v1 (T.erase v1) hv1 (fun u hu => ⟨core_arithmetic_eq_of_has_deriv_lem i u hu, core_arithmetic_eq_of_has_deriv_lem k u hu⟩)
      hrel mvpoly_poly_supp_mem_lem_114 (fun hik h_step_hyp_11634 => prop_fld_2 i _ (fun hiS => Finset.mem_erase.2 ⟨?_, h_mem_hyp_4026 i hiS (by simp)⟩))
      (fun hik h_eq_hyp_7176 => prop_fld_2 k _ (fun h_step_hyp_19120 => Finset.mem_erase.2 ⟨?_, h_mem_hyp_4026 k h_step_hyp_19120 (by simp)⟩))
    · rw [h_step_hyp_11634]; exact hik
    · rw [h_eq_hyp_7176]; exact fun h => hik h.symm
  have core_arithmetic_exists_lem_182 : IsMatrixLinearPropPred32 P.β MatrixLinearNs1282 x MatrixLinearNs352 v2 := by
    refine matrix_linear_mem_lem_1214 n P.β MatrixLinearNs1282 x 1 i' k' v2 MatrixLinearNs352 matrix_linear_eq_lem_4296 (fun u hu => ⟨core_arithmetic_eq_of_has_deriv_lem i' u hu, core_arithmetic_eq_of_has_deriv_lem k' u hu⟩)
      h_sum_hyp_324 h_step_hyp_35390 (fun hik h_step_hyp_11634 => prop_fld_2 i' _ (fun hiS => Finset.mem_erase.2 ⟨?_,
        Finset.mem_erase.2 ⟨fun h => h_step_hyp_53570 h.symm, h_mem_hyp_4026 i' hiS (by simp)⟩⟩))
      (fun hik h_eq_hyp_7176 => prop_fld_2 k' _ (fun h_step_hyp_19120 => Finset.mem_erase.2 ⟨?_,
        Finset.mem_erase.2 ⟨fun h => h_step_hyp_59132 h.symm, h_mem_hyp_4026 k' h_step_hyp_19120 (by simp)⟩⟩))
    · rw [h_step_hyp_11634]; exact hik
    · rw [h_eq_hyp_7176]; exact fun h => hik h.symm
  have r1 := matrix_linear_eq_lem_1094 n P.β MatrixLinearNs1282 x (T.erase v1) v1 (8 * E) E witt_subspace_eq_lem_336
  rw [Finset.insert_erase h_mem_hyp_4040] at r1
  have r2 := matrix_linear_eq_lem_1094 n P.β MatrixLinearNs1282 x MatrixLinearNs352 v2 (8 * E + E) (2 * E) core_arithmetic_exists_lem_182
  rw [val_fld_6406, Finset.insert_erase h_mem_hyp_2148] at r2
  have matrix_linear_le_lem_238 := finrank_card_le_lem_46 P.β MatrixLinearNs1282 x (8 * E + E + 2 * E) (2 * (2 * E)) MatrixLinearNs352
  have matrix_linear_le_lem_1950 := h2 n P.β MatrixLinearNs1282 x z δ (8 * E + E + 2 * E) hδ h_step_hyp_42128
  have val_fld_864 := h_step_hyp_62540 z δ (8 * E + E + 2 * E) (by omega) h_le_hyp_11242 hδ
  have hrank : Module.finrank ℂ (submoduleDef_58 P.β MatrixLinearNs1282 x (8 * E) E T) ≤
      4 * ((2 * (2 * E) + 1) ^ MatrixLinearNs352.card * (2 ^ 8 * δ ^ 8 * (8 * E + E + 2 * E + 1) ^ (z - 1))) := by
    rw [← val_fld_6406] at r2
    calc Module.finrank ℂ (submoduleDef_58 P.β MatrixLinearNs1282 x (8 * E) E T)
        ≤ 2 * (2 * Module.finrank ℂ (submoduleDef_58 P.β MatrixLinearNs1282 x (8 * E + E + 2 * E) (2 * (2 * E)) MatrixLinearNs352)) := by
          omega
      _ ≤ 2 * (2 * ((2 * (2 * E) + 1) ^ MatrixLinearNs352.card *
            Module.finrank ℂ (submoduleDef_58 P.β MatrixLinearNs1282 x (8 * E + E + 2 * E) 0 ∅))) := by gcongr
      _ ≤ 4 * ((2 * (2 * E) + 1) ^ MatrixLinearNs352.card * (2 ^ 8 * δ ^ 8 * (8 * E + E + 2 * E + 1) ^ (z - 1))) := by
          have := matrix_linear_le_lem_1950.trans val_fld_864
          have core_arithmetic_eq_lem_23628 := Nat.mul_le_mul_left ((2 * (2 * E) + 1) ^ MatrixLinearNs352.card) this
          omega
  have h_card_le_hyp_108 : (E + 1) ^ (z - 2) ≤ (IsMatrixLinearEqZeroPred6 J' (8 * E)).card := by
    have coeff_ne_zero_of_val_lem : J'.Nonempty := Finset.card_pos.1 (by omega)
    have := h1b J' E coeff_ne_zero_of_val_lem
    have e : J'.card - 1 = z - 2 := by omega
    rwa [e] at this
  have hK : 319277809664 * δ ^ 8 < E + 1 := by
    have h_eq_hyp_7130 : (2 : ℕ) ^ 39 = 549755813888 := by norm_num
    have hd : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
    rw [hE, h_eq_hyp_7130]
    omega
  have hlt := matrix_linear_lt_lem_260 E (δ ^ 8) z MatrixLinearNs352.card hz2 h_le_hyp_11242 (by omega) hK
  let W := submoduleDef_58 P.β MatrixLinearNs1282 x (8 * E) E T
  let ι := MatrixLinearStruct356 J' (8 * E) × (T → Fin (E + 1))
  have h_card_le_hyp_66 : Fintype.card ι = (IsMatrixLinearEqZeroPred6 J' (8 * E)).card * (E + 1) ^ T.card := by
    simp [ι, Fintype.card_prod, Fintype.card_coe]
  let lin_indep_exists_lem : ι → W := fun q => ⟨fun u : MatrixLinearNs1282 => mono P.β x q.1.1 (prodDef_38 T (fun s => (q.2 s : ℕ))) u,
    matrix_linear_eventually_of_ideal_lem P.β MatrixLinearNs1282 x q.1.1 (Finset.mem_filter.1 q.1.2).1 _
      (fun k hk => by simp [prodDef_38, hk])
      (fun k => by
        unfold prodDef_38
        split_ifs with hk
        · exact Nat.lt_succ_iff.1 (q.2 ⟨k, hk⟩).2
        · exact Nat.zero_le _)⟩
  have sumDef_588 : ∀ (q : ι) (u : MatrixLinearNs1282), ((lin_indep_exists_lem q : W) : MatrixLinearNs1282 → ℂ) u =
      mono P.β x q.1.1 (prodDef_38 T (fun s => (q.2 s : ℕ))) u := fun q u => rfl
  have hlt' : Module.finrank ℂ W < Fintype.card ι := by
    rw [h_card_le_hyp_66]
    calc Module.finrank ℂ W < (E + 1) ^ (z - 2) * (E + 1) ^ (MatrixLinearNs352.card + 2) := lt_of_le_of_lt hrank hlt
      _ ≤ (IsMatrixLinearEqZeroPred6 J' (8 * E)).card * (E + 1) ^ T.card := by
          rw [h_finrank_hyp_70]
          exact Nat.mul_le_mul_right _ h_card_le_hyp_108
  have h_lin_indep_not_hyp_2 : ¬ LinearIndependent ℂ lin_indep_exists_lem := fun hli =>
    absurd hli.fintype_card_le_finrank (not_le.2 hlt')
  obtain ⟨g, hg, q0, polynomial_rings_eq_lem_1442⟩ := Fintype.not_linearIndependent_iff.1 h_lin_indep_not_hyp_2
  have hg' : ∀ u : MatrixLinearNs1282, ∑ q : ι, g q * mono P.β x q.1.1 (prodDef_38 T (fun s => (q.2 s : ℕ))) u = 0 := by
    intro u
    have := congrArg (fun w : W => (w : MatrixLinearNs1282 → ℂ) u) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, sumDef_588] at this
    exact this
  let Q : (Fin 8 → ℕ) → MvPolynomial T ℂ := fun α =>
    if h : α ∈ IsMatrixLinearEqZeroPred6 J' (8 * E) then
      ∑ m : T → Fin (E + 1), g (⟨α, h⟩, m) • MvPolynomial.monomial (toF m) (1 : ℂ)
    else 0
  have hQ : ∀ a : MatrixLinearStruct356 J' (8 * E),
      Q a.1 = ∑ m : T → Fin (E + 1), g (a, m) • MvPolynomial.monomial (toF m) (1 : ℂ) := by
    intro a
    simp only [Q, dif_pos a.2]
  refine ⟨Q, ⟨q0.1.1, q0.1.2, ?_⟩, ?_, ?_⟩
  ·
    intro h0
    have hc : (Q q0.1).coeff (toF q0.2) = (∑ m : T → Fin (E + 1),
        g (q0.1, m) • MvPolynomial.monomial (toF m) (1 : ℂ)).coeff (toF q0.2) := by
      rw [hQ q0.1]
    rw [h0, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single q0.2] at hc
    · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_pos rfl, smul_eq_mul,
        mul_one] at hc
      exact polynomial_rings_eq_lem_1442 hc.symm
    · intro m _ hm
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        if_neg (fun h => hm (matrix_linear_eq_lem_4898 h)), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  ·
    intro α s
    by_cases hα : α ∈ IsMatrixLinearEqZeroPred6 J' (8 * E)
    · rw [show Q α = ∑ m : T → Fin (E + 1), g (⟨α, hα⟩, m) • MvPolynomial.monomial (toF m) (1 : ℂ)
        from dif_pos hα]
      rw [MvPolynomial.degreeOf_le_iff]
      intro d hd
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hd
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with h_finrank_le_hyp_74
      · rw [← h_finrank_le_hyp_74, matrix_linear_eq_lem_5260]
        exact Nat.lt_succ_iff.1 (m s).2
      · simp at hm
    · rw [show Q α = 0 from dif_neg hα, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le _
  ·
    intro u hu
    have key := hg' ⟨u, hu⟩
    rw [Fintype.sum_prod_type] at key
    rw [← Finset.sum_coe_sort (IsMatrixLinearEqZeroPred6 J' (8 * E))]
    rw [← key]
    apply Finset.sum_congr rfl
    intro a _
    rw [hQ a, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.smul_eval, matrix_linear_prop_of_mvpoly_poly_lem_326]
    simp only [mono, matrix_linear_prop_of_prod_lem_2]
    ring

end PolynomialRingsNs360.H
