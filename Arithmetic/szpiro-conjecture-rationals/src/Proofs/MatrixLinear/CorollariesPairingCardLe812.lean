module
public import Proofs.AbelianHeights.CorollariesSizeRoot
public import Proofs.AbelianHeights.CorollariesCoreArithmeticLe
public import Proofs.AbelianHeights.CorollariesSubstitutionAbelianHeights326
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart113

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem card_le_lem_812 (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * √(n : ℝ) := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n.sqrt ∪ (Finset.Icc 1 n.sqrt).image (n / ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨e, he⟩, hn⟩ := hd
    have core_arithmetic_exists_lem_828 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    rcases Nat.le_sqrt_of_eq_mul he with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨core_arithmetic_exists_lem_828, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 ⟨he0, h⟩, ?_⟩)
      rw [he, Nat.mul_div_cancel _ he0]
  have hcard : n.divisors.card ≤ 2 * n.sqrt := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_image_le (s := Finset.Icc 1 n.sqrt) (f := (n / ·))
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1 h2
    omega
  calc (n.divisors.card : ℝ) ≤ ((2 * n.sqrt : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * √(n : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)

private theorem lseries_norm_le_lem_4 (a : ℕ → ℤ) (ha : IsCardAbsLePred a) {s : ℂ}
    (hs : 4 ≤ s.re) (n : ℕ) :
    ‖LSeries.term (fun n => (a n : ℂ)) s n‖ ≤ 2 / ((n : ℝ) ^ 3) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn; simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by linarith
    have h1 : ‖(a n : ℂ)‖ ≤ 2 * n := by
      rw [Complex.norm_intCast]
      calc |(a n : ℝ)| ≤ n.divisors.card * √(n : ℝ) := ha n
        _ ≤ 2 * √(n : ℝ) * √(n : ℝ) := by
          gcongr; exact card_le_lem_812   n
        _ = 2 * n := by rw [mul_assoc, Real.mul_self_sqrt core_arithmetic_le_lem_1142.le]
    have h2 : (n : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
    have h3 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 : ℕ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ‖(a n : ℂ)‖ * (n : ℝ) ^ 3 ≤ 2 * n * n ^ 3 := by gcongr
      _ = 2 * (n : ℝ) ^ (4 : ℝ) := by rw [h3]; ring
      _ ≤ 2 * (n : ℝ) ^ s.re := by gcongr

private theorem sum_le_lem_1370 : ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) ≤ 1 / 2 := by
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range N, 2 / (((i : ℝ) + 2) ^ 3) ≤
      1 / 2 - 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hx : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have he : 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) - 1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) =
          2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        field_simp; ring
      have hb : 2 / (((N : ℝ) + 2) ^ 3) ≤ 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      have hc : 1 / ((((N + 1 : ℕ) : ℝ) + 1) * (((N + 1 : ℕ) : ℝ) + 2)) =
          1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        push_cast; ring_nf
      rw [hc]
      linarith
  exact Real.tsum_le_of_sum_range_le (fun n => by positivity)
    fun N => (key N).trans (sub_le_self _ (by positivity))

private theorem norm_le_of_has_sum_lem_10 (a : ℕ → ℤ) (G : ℂ → ℂ) (h1 : a 1 = 1) (ha : IsCardAbsLePred a)
    (hG : IsLseriesDiffLtPred a G) (s : ℂ) (hs : 4 ≤ s.re) : ‖G s - 1‖ ≤ 1 / 2 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ, T = LSeries.term (fun n => (a n : ℂ)) s := ⟨_, rfl⟩
  have hb : ∀ n : ℕ, ‖T (n + 2)‖ ≤ 2 / (((n : ℝ) + 2) ^ 3) := fun n => by
    have := lseries_norm_le_lem_4 a ha hs (n + 2)
    rw [hT]; push_cast at this; exact this
  have hsum : Summable fun n : ℕ => 2 / (((n : ℝ) + 2) ^ 3) := by
    have h := (summable_nat_add_iff 2).2 ((Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num))
    refine (h.mul_left 2).congr fun n => ?_
    push_cast; ring
  have h_sum_hyp_338 : Summable fun n => ‖T (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
  have hT' : Summable T := (summable_nat_add_iff 2).1 (Summable.of_norm h_sum_hyp_338)
  have h_le_hyp_6126 : G s = 1 + ∑' n, T (n + 2) := by
    rw [hG.2 s (by linarith), LSeries, ← hT, ← hT'.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, hT, h1]
  rw [h_le_hyp_6126, add_sub_cancel_left]
  calc ‖∑' n, T (n + 2)‖ ≤ ∑' n, ‖T (n + 2)‖ := norm_tsum_le_tsum_norm h_sum_hyp_338
    _ ≤ ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) := h_sum_hyp_338.tsum_le_tsum hb hsum
    _ ≤ 1 / 2 := sum_le_lem_1370

private theorem norm_le_lem_132 (hconv : IsNormLePred8)
    (h_log_norm_eventually_hyp : IsNormAbsLePred10) (h_log_height_eq_hyp_10 : IsDiffNormAbsNeZeroPred) {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (G : ℂ → ℂ) (r : ℕ) (B : ℝ) (hM : 1 ≤ M) (hf : CoreArithmeticNs2810 f a) (h1 : a 1 = 1)
    (ha : IsCardAbsLePred a) (hG : IsLseriesDiffLtPred a G) (hB : IsAbelianHeightsExistsPred116 f G r B) :
    ‖iteratedDeriv r G 1‖ ≤ B := by
  rcases hB with ⟨hfe, rfl⟩ | ⟨hnz, n, rfl⟩
  · exact hconv r M f a G hM hf ha hG hfe
  · have prop_fld_1538 : (0 : ℝ) < M := by exact_mod_cast hM
    have diff_on_diff_exists_lem_8 : 0 ≤ log (M : ℝ) := log_nonneg (by exact_mod_cast hM)
    have h := h_log_height_eq_hyp_10 r n G (log M) diff_on_diff_exists_lem_8 hG.1 hnz (norm_le_of_has_sum_lem_10 a G h1 ha hG)
      (h_log_norm_eventually_hyp M f a G hM hf ha hG)
    have he : exp (log (M : ℝ) / ((n  : ℝ) + 1)) = (M : ℝ) ^ (1 / ((n : ℝ) + 1)) := by
      rw [rpow_def_of_pos prop_fld_1538, mul_one_div]
    rwa [he] at h

private theorem matrix_linear_le_lem_1528 {ε K : ℝ} (hε : 0 < ε)
    (h_le_hyp_15370 : ε < 1 / 5) (hK : 1 ≤ K) (h_step_hyp_11966 : NaturalInequalityAt ε K) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (artin_galois_exists_of_submodule_matrix_lem : IsGloballyMinimal W) :
    1 ≤ 3 * sizeRoot ε K (abelianHeightsDef_422 W) * IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) := by
  set X : ℝ := max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) with h_step_hyp_53260
  have h_step_hyp_29600 : normDef (W.map (Int.castRingHom ℂ)) = X := by
    simp [h_step_hyp_53260, normDef, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆,
      Complex.norm_intCast]
  have h_ne_zero_hyp_1774 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ, eq_intCast]
    exact_mod_cast hΔ
  have hR := core_arithmetic_eq_lem_22228 _ h_ne_zero_hyp_1774
  have hXR : max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) =
      X := by
    simp [h_step_hyp_53260, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, sq_abs]
  have hX1 : 0 < X := by
    rcases eq_or_ne (W.c₄ : ℝ) 0 with h4 | h4
    · have core_arithmetic_eq_lem_23628 : (W.c₆ : ℝ) ≠ 0 := by
        intro core_arithmetic_eq_lem_23628
        have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
          exact_mod_cast W.c_relation
        rw [h4, core_arithmetic_eq_lem_23628] at hrel
        exact hΔ (by exact_mod_cast (show (W.Δ : ℝ) = 0 by linarith))
      exact lt_max_of_lt_right (pow_pos (abs_pos.2 core_arithmetic_eq_lem_23628) 2)
    · exact lt_max_of_lt_left (pow_pos (abs_pos.2 h4) 3)
  have hp : 0 < X ^ (1 / 12 : ℝ) := rpow_pos_of_pos hX1 _
  have hle : X ^ (1 / 12 : ℝ) ≤ sizeRoot ε K (abelianHeightsDef_422 W) := by
    rw [← h_step_hyp_29600]
    exact abelian_heights_eq_lem_2194 ε K hε h_le_hyp_15370 hK h_step_hyp_11966 W hΔ artin_galois_exists_of_submodule_matrix_lem
  rw [hXR, rpow_neg hX1.le] at hR
  have matrix_linear_le_lem_796 : 1 ≤ sizeRoot ε K (abelianHeightsDef_422 W) * (X ^ (1 / 12 : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hp]
    exact hle
  calc (1 : ℝ) ≤ sizeRoot ε K (abelianHeightsDef_422 W) * (X ^ (1 / 12 : ℝ))⁻¹ := matrix_linear_le_lem_796
    _ = 3 * sizeRoot ε K (abelianHeightsDef_422 W) * (1 / 3 * (X ^ (1 / 12 : ℝ))⁻¹) := by ring
    _ ≤ 3 * sizeRoot ε K (abelianHeightsDef_422 W) * IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) :=
        mul_le_mul_of_nonneg_left hR (by linarith [hp.trans_le hle])

private theorem witt_subspace_le_of_card_lem (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ WittSubspaceStruct44 A B) (N : ℕ)
    (hN : ∀ s : Finset (WittSubspaceStruct44 A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    cardDef_30 W ≤ N := by
  unfold cardDef_30
  by_cases hfin : Finite (AddCommGroup.torsion W.toAffine.Point)
  · obtain ⟨_⟩ := nonempty_fintype (AddCommGroup.torsion W.toAffine.Point)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hinj : Function.Injective
        (fun x : AddCommGroup.torsion W.toAffine.Point => e (x : W.toAffine.Point)) :=
      e.injective.comp Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply hN
    intro P hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨n, hn, hx⟩ := (x.2 : IsOfFinAddOrder (x : W.toAffine.Point)).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  · have : Infinite (AddCommGroup.torsion W.toAffine.Point) := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

section Pairing

variable {G : Type*} [AddCommGroup G] {h : G → ℝ}

private lemma matrix_linear_eq_zero_lem_1144
    (coreArithmeticDef_1500 : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) : h 0 = 0 := by
  have := coreArithmeticDef_1500 0 0
  simp only [add_zero, sub_zero] at this
  linarith

private lemma matrix_linear_eq_lem_2574
    (coreArithmeticDef_1500 : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) (x y z : G) :
    h (x + y + z) = h (x + y) + h (y + z) + h (x + z) - h x - h y - h z := by
  have p2 := coreArithmeticDef_1500 (x + y) z
  have core_arithmetic_ne_zero_lem_70 := coreArithmeticDef_1500 (x + z) y
  have matrix_linear_le_lem_512 := coreArithmeticDef_1500 x (y - z)
  have core_arithmetic_iff_lem_736 := coreArithmeticDef_1500 y z
  rw [show x + z + y = x + y + z by abel, show x + z - y = x - y + z by abel] at core_arithmetic_ne_zero_lem_70
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x - y + z by abel] at matrix_linear_le_lem_512
  linarith

private lemma sum_eq_lem_1034
    (coreArithmeticDef_1500 : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) (z : G) :
    h ((∑ i, v i • P i) + z) - h (∑ i, v i • P i) - h z =
      ∑ i, (v i : ℝ) * (h (P i + z) - h (P i) - h z) := by
  let φ : G →+ ℝ := AddMonoidHom.mk' (fun x => h (x + z) - h x - h z) fun x y => by
    have := matrix_linear_eq_lem_2574 coreArithmeticDef_1500 x y z
    linarith
  have := map_sum φ (fun i => v i • P i) Finset.univ
  simp only [map_zsmul, zsmul_eq_mul] at this
  exact this

private lemma sum_eq_lem_1130
    (coreArithmeticDef_1500 : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) :
    h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) := by
  have h0 := matrix_linear_eq_zero_lem_1144 coreArithmeticDef_1500
  have val_fld_6544 := coreArithmeticDef_1500 (∑ i, v i • P i) (∑ i, v i • P i)
  rw [sub_self, h0] at val_fld_6544
  have e1 := sum_eq_lem_1034 coreArithmeticDef_1500 v P (∑ i, v i • P i)
  have e2 : ∀ i, h (P i + ∑ i, v i • P i) - h (P i) - h (∑ i, v i • P i) =
      ∑ j, (v j : ℝ) * (h (P j + P i) - h (P j) - h (P i)) := by
    intro i
    have := sum_eq_lem_1034 coreArithmeticDef_1500 v P (P i)
    rw [add_comm (P i)]
    linarith
  have h_step_hyp_34564 : 2 * h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ) := by
    rw [show 2 * h (∑ i, v i • P i) = h ((∑ i, v i • P i) + ∑ i, v i • P i) -
      h (∑ i, v i • P i) - h (∑ i, v i • P i) by linarith, e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (P j) (P i)]
    ring
  have h_le_hyp_1738 : ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) =
      (∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h_le_hyp_1738]
  linarith

end Pairing

private lemma prod_le_lem_210 {k : ℕ} (a : Fin k → ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (ha : ∀ l, μ ≤ a l) (l : Fin k) : a l * μ ^ (k - 1) ≤ ∏ m, a m := by
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ l)]
  have hcard : (Finset.univ.erase l).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (hμ.trans (ha l))
  rw [← hcard, ← Finset.prod_const]
  gcongr with m hm
  all_goals first | exact hμ | exact ha _

private lemma sum_not_of_lin_indep_lem {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  intro ht
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  have hsum : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp_rw [mul_smul, ← Finset.smul_sum, natCast_zsmul]
    exact hnx
  have witt_subspace_eq_zero_lem_174 := Fintype.linearIndependent_iff.mp hP _ hsum
  refine core_arithmetic_eq_lem_15176 (funext fun i => ?_)
  rcases mul_eq_zero.mp (witt_subspace_eq_zero_lem_174 i) with h | h
  · exact absurd h (by exact_mod_cast hn.ne')
  · exact h

private lemma matrix_linear_ne_zero_lem_298 (k : ℕ) : (4 / 3 : ℝ) ^ (k * (k - 1) / 2) ≤ (4 / 3) ^ (k * k) :=
  pow_le_pow_right₀ (by norm_num)
    ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1)))

private theorem matrix_linear_prop_of_lin_indep_lem_8 {c : ℝ} (hc : 0 < c)
    (h_step_hyp_24782 : ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B → ∀ P : WittSubspaceStruct44 A B,
      ¬ IsOfFinAddOrder P → c * logAbsDef A B ≤ logHeightDef_4 P)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (artin_galois_exists_of_submodule_matrix_lem : IsGloballyMinimal W) {k : ℕ}
    (P : Fin k → (W.baseChange ℚ).toAffine.Point) (hP : LinearIndependent ℤ P) :
    1 ≤ (4 / 3 : ℝ) ^ (k * k) * (2 / c) ^ k * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P ∧
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
          matrixLinearDef_1100 (W.baseChange ℚ) (Q i) ≤
            (4 / 3) ^ (k * k) * (2 / c) ^ (k - 1) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P := by
  obtain ⟨A₀, B₀, e, hdisc, h_step_hyp_26672, -, h_le_hyp_3772⟩ :=
    abelian_heights_eq_lem_2334 abelian_heights_eq_lem_238 abelian_heights_lt_lem_152.1 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have coreArithmeticDef_1500 := abelian_heights_lt_lem_152.2.2.1
  have h_step_hyp_30402 : ∀ x y,
      matrixLinearDef_1100 (W.baseChange ℚ) (x + y) + matrixLinearDef_1100 (W.baseChange ℚ) (x - y) =
      2 * matrixLinearDef_1100 (W.baseChange ℚ) x + 2 * matrixLinearDef_1100 (W.baseChange ℚ) y := by
    intro x y
    simp only [h_le_hyp_3772, map_add, map_sub]
    exact coreArithmeticDef_1500 A₀ B₀ hdisc (e x) (e y)
  have hμ₀ : 0 < c / 2 := half_pos hc
  have hsize : log 2 ≤ logAbsDef A₀ B₀ := by
    unfold logAbsDef
    exact log_le_log two_pos (le_max_right _ _)
  have hμ : c / 2 ≤ c * logAbsDef A₀ B₀ := by
    have := Real.log_two_gt_d9
    nlinarith
  have h_step_hyp_24308 : ∀ v : Fin k → ℤ, v ≠ 0 →
      c * logAbsDef A₀ B₀ ≤ matrixLinearDef_1100 (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v core_arithmetic_eq_lem_15176
    rw [h_le_hyp_3772]
    refine h_step_hyp_24782 A₀ B₀ hdisc h_step_hyp_26672 _ fun ht => sum_not_of_lin_indep_lem hP core_arithmetic_eq_lem_15176 ?_
    have ht' : IsOfFinAddOrder (e (∑ i, v i • P i)) := ht
    exact (Function.Injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom) e.injective).mp ht'
  let MatrixLinearNs540 : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    (matrixLinearDef_1100 (W.baseChange ℚ) (P i + P j) - matrixLinearDef_1100 (W.baseChange ℚ) (P i) -
      matrixLinearDef_1100 (W.baseChange ℚ) (P j)) / 2
  have sumDef_264 : ∀ v : Fin k → ℤ, ∑ i, ∑ j, MatrixLinearNs540 i j * (v i : ℝ) * (v j : ℝ) =
      matrixLinearDef_1100 (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v
    rw [sum_eq_lem_1130 h_step_hyp_30402 v P]
    rfl
  have hsymm : MatrixLinearNs540.IsSymm := by
    ext i j
    simp only [MatrixLinearNs540, Matrix.transpose_apply, Matrix.of_apply, add_comm (P i) (P j)]
    ring
  obtain ⟨U, hU⟩ := matrix_linear_eq_lem_11290 k MatrixLinearNs540 (c * logAbsDef A₀ B₀) hsymm (hμ₀.trans_le hμ)
    fun v core_arithmetic_eq_lem_15176 => (h_step_hyp_24308 v core_arithmetic_eq_lem_15176).trans_eq (sumDef_264 v).symm
  let Q : Fin k → (W.baseChange ℚ).toAffine.Point := fun l =>
    ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i
  have artin_galois_le_lem_3434 : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have hz : ∀ i, (U : Matrix (Fin k) (Fin k) ℤ) l i = 0 := fun i => congrFun hl i
    have h1 : ((U : Matrix (Fin k) (Fin k) ℤ) *
        ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)) l l = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    simp [hz] at h1
  have hQ : ∀ l, c / 2 ≤ matrixLinearDef_1100 (W.baseChange ℚ) (Q l) :=
    fun l => hμ.trans (h_step_hyp_24308 _ (artin_galois_le_lem_3434 l))
  have h_ne_zero_hyp_1728 : ∏ m, matrixLinearDef_1100 (W.baseChange ℚ) (Q m) ≤
      (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * MatrixLinearNs540.det :=
    (Finset.prod_congr rfl fun m _ => (sumDef_264 _).symm).trans_le hU
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (c / 2) ^ k ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * MatrixLinearNs540.det := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin k => c / 2)
      (fun _ _ => hμ₀.le) (fun l _ => hQ l)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this.trans h_ne_zero_hyp_1728
  have diff_det_eq_of_matrix_lem_6 : 0 ≤ MatrixLinearNs540.det := by
    have h1 : 0 < (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * MatrixLinearNs540.det := (pow_pos hμ₀ k).trans_le polynomial_rings_le_of_mvpoly_poly_lem_152
    exact (pos_of_mul_pos_right h1 (by positivity)).le
  have hreg : core_arithmetic_eq_lem_88 (W.baseChange ℚ) P = MatrixLinearNs540.det := rfl
  have hinv : ∀ j : ℕ, (c / 2) ^ j * (2 / c) ^ j = 1 := by
    intro j
    rw [← mul_pow, show c / 2 * (2 / c) = 1 by field_simp, one_pow]
  have h_step_hyp_16948 : ∀ i,
      P i = ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l • Q l := by
    intro i
    have h_sum_hyp_248 : ∀ m, ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l *
        (U : Matrix (Fin k) (Fin k) ℤ) l m = if i = m then 1 else 0 := by
      intro m
      rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
    simp only [Q, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h_sum_hyp_248, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  refine ⟨?_, Q, le_antisymm ?_ ?_, fun l => ?_⟩
  · rw [hreg]
    calc (1 : ℝ) = (c / 2) ^ k * (2 / c) ^ k := (hinv k).symm
      _ ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * MatrixLinearNs540.det * (2 / c) ^ k :=
          mul_le_mul_of_nonneg_right polynomial_rings_le_of_mvpoly_poly_lem_152 (by positivity)
      _ ≤ (4 / 3 : ℝ) ^ (k * k) * MatrixLinearNs540.det * (2 / c) ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (matrix_linear_ne_zero_lem_298 k) diff_det_eq_of_matrix_lem_6)
            (by positivity)
      _ = (4 / 3 : ℝ) ^ (k * k) * (2 / c) ^ k * MatrixLinearNs540.det := by ring
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [h_step_hyp_16948 i]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have infPlaceFinPlaceDiscrDef : 0 ≤ matrixLinearDef_1100 (W.baseChange ℚ) (Q l) := hμ₀.le.trans (hQ l)
    have core_arithmetic_exists_lem_630 : matrixLinearDef_1100 (W.baseChange ℚ) (Q l) * (c / 2) ^ (k - 1) ≤
        (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * MatrixLinearNs540.det :=
      (prod_le_lem_210 (fun m => matrixLinearDef_1100 (W.baseChange ℚ) (Q m)) hμ₀.le hQ l).trans
        h_ne_zero_hyp_1728
    rw [hreg]
    calc matrixLinearDef_1100 (W.baseChange ℚ) (Q l)
        = matrixLinearDef_1100 (W.baseChange ℚ) (Q l) * (c / 2) ^ (k - 1) * (2 / c) ^ (k - 1) := by
          rw [mul_assoc, hinv, mul_one]
      _ ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * MatrixLinearNs540.det * (2 / c) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right core_arithmetic_exists_lem_630 (by positivity)
      _ ≤ (4 / 3 : ℝ) ^ (k * k) * MatrixLinearNs540.det * (2 / c) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (matrix_linear_ne_zero_lem_298 k) diff_det_eq_of_matrix_lem_6)
            (by positivity)
      _ = (4 / 3 : ℝ) ^ (k * k) * (2 / c) ^ (k - 1) * MatrixLinearNs540.det := by ring

theorem matrix_linear_prop_lem_1914 (hconv : IsNormLePred8) (h_log_norm_eventually_hyp : IsNormAbsLePred10) (h_log_height_eq_hyp_10 : IsDiffNormAbsNeZeroPred) :
    IsCardNeZeroPred20 := by
  intro ε K c t hε h_le_hyp_15370 hK h_step_hyp_11966 hc h_step_hyp_24782 h_exists_hyp_262 W L M f G r k B h_mem_hyp_568 hG hB P hP
  obtain ⟨hΔ, artin_galois_exists_of_submodule_matrix_lem, -, hM, hf⟩ := h_mem_hyp_568
  have hE := prime_spectrum_eq_lem_22 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have h_step_hyp_60468 := norm_le_lem_132 hconv h_log_norm_eventually_hyp h_log_height_eq_hyp_10 f _ G r B hM hf
    hE.2.1 (core_arithmetic_eq_lem_16922 W _ hE) hG hB
  obtain ⟨A₀, B₀, e, hdisc, -, -, -⟩ :=
    abelian_heights_eq_lem_2334 abelian_heights_eq_lem_238 abelian_heights_lt_lem_152.1 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hT : cardDef_30 (W.baseChange ℚ) ≤ t := witt_subspace_le_of_card_lem _ e t (h_exists_hyp_262 A₀ B₀ hdisc)
  have h_step_hyp_61992 := matrix_linear_le_lem_1528 hε h_le_hyp_15370 hK h_step_hyp_11966 W hΔ artin_galois_exists_of_submodule_matrix_lem
  obtain ⟨hreg, Q, h_mem_hyp_2074, hQ⟩ := matrix_linear_prop_of_lin_indep_lem_8 hc h_step_hyp_24782 W hΔ artin_galois_exists_of_submodule_matrix_lem P hP
  refine ⟨?_, Q, h_mem_hyp_2074, hQ⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans h_step_hyp_60468
  have h2 : (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hx : 0 ≤ B * (t : ℝ) ^ 2 := by positivity
  calc ‖iteratedDeriv r G 1‖ * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 ≤ B * (t : ℝ) ^ 2 :=
        mul_le_mul h_step_hyp_60468 h2 (by positivity) hB0
    _ ≤ B * (t : ℝ) ^ 2 * ((3 * sizeRoot ε K (abelianHeightsDef_422 W) *
          IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ))) *
          ((4 / 3 : ℝ) ^ (k * k) * (2 / c) ^ k * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P)) :=
        le_mul_of_one_le_right hx (one_le_mul_of_one_le_of_one_le h_step_hyp_61992 hreg)
    _ = _ := by ring

end Corollaries
