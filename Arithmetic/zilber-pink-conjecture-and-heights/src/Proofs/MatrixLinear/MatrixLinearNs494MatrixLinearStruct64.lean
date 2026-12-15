import Proofs.MatrixLinear.MatrixLinearNs494MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.MatrixLinearNs494
open Matrix PureShimura.L PureShimura.PolynomialRingsNs280 PureShimura.H PureShimura.MatrixLinearNs1216.Ab
open PureShimura.WittSubspaceNs26 (matrix_linear_eq_of_matrix_lem_974 submodule_iff_lem_134)
open PureShimura.MatrixLinearNs806 (matrixLinearDef_916)
open PureShimura.MatrixLinearNs806.MatrixLinearNs1450 (submodule_iff_lem_46 matrix_iff_lem_144)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G (artin_galois_le_lem_50 matrix_lt_lem_32)
open MixedShimura (IsSumExistsPred54)

theorem MatrixLinearStruct64 (lv : F.CanonicalHeights) (artin_galois_le_of_submodule_sum_lem : IsLinIndepExistsPred20) (cg : MixedShimura.IsPrimeIffPred24) (D : PolynomialRingsNs280) : ∃ c : ℕ, ∀ (G H : Type) [Group G] [Group H] (ρ : Bool → G →* D.core_arithmetic_eq_of_matrix_lem_476 3) 𝒯,
    ConvexMeasureNs1988 ρ 𝒯 → ∀ s ∈ 𝒯, ∀ (σ σ' : H →* D.core_arithmetic_eq_of_matrix_lem_476 3) (A : Set H) y (B : ℝ) U N v x, 2 ≤ B → AbelianHeightsNs314 B y → PolynomialRingsNs1658 σ A B → PolynomialRingsNs1658 σ' A B → D.ArtinGaloisNs1668 U (s false) →
    D.MatrixLinearNs80 U N v → Stab (complexAnalyticDef_62 (s false) (s false)) (IsMatrixLinearMemPred30 σ σ' A y) → MatrixLinearNs92 (ρ false) (ρ false) (IsMatrixLinearMemPred30 σ σ' A y) → MatrixLinearNs2072 (IsMatrixLinearMemPred30 σ σ' A y) x →
    ad D.L ℝ (s false) *ᵥ x ≠ 0 → ArtinGaloisNs842 𝒯 v (s false) ∨ ∃ (w : _) (m : ℕ), IsSumExistsPred54 D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
      ∀ l : ℕ, l.Prime → (∀ z ∈ IsMatrixLinearMemPred30 σ σ' A y, Commute (matrix_linear_exists_lem_470 l z) (matrix_linear_exists_lem_470 l w)) → l ∣ m := by
  obtain ⟨c₁, artin_galois_le_of_submodule_sum_lem⟩ := artin_galois_le_of_submodule_sum_lem D
  obtain ⟨c₂, cg⟩ := cg D
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G H _ _ ρ 𝒯 F s hs σ σ' A y B U N v x hB hy sh h_step_hyp_1910 hn hp st core_arithmetic_iff_lem_206 complexAnalyticDef_134 ne => ?_⟩
  obtain ⟨b, n, w, -, hw, -, sp⟩ := artin_galois_le_of_submodule_sum_lem H σ σ' A y B hB hy sh h_step_hyp_1910
  obtain ⟨sub, e⟩ := matrix_linear_eq_of_mvpoly_poly_lem hw sp
  obtain ⟨V, t, k, o⟩ := cg U _ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp
    (hB.trans (matrix_linear_exists_lem_1464 hB _)) (fun i => artin_galois_le_lem_50 (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) (by unfold Stab; rwa [e])
  rw [← pow_mul] at o
  exact o.imp (sumDef lv F hs core_arithmetic_iff_lem_206 st t (fun a p => (k a p).trans (forall_congr' fun z => imp_congr_left
    ⟨fun h u m => matrix_linear_iff_lem_452 (Set.forall_mem_range.2 h) u (e.ge m), fun h i => h _ (submodule_mem_lem_328 (sub ⟨i, rfl⟩))⟩)) complexAnalyticDef_134 ne)
    fun ⟨w, m, h0, h1, h2, h3⟩ => ⟨w, m, h0, h1, h2, fun l q hl => h3 l q fun i => hl _ (sub ⟨i, rfl⟩)⟩

def IsPrimeExistsPred86 : Prop := IsMatrixLinearExistsPred396 fun D c _ _ ρ 𝒯 A B => ∀ s ∈ 𝒯, ∀ U N v, D.ArtinGaloisNs1668 U (s false) → D.MatrixLinearNs80 U N v → PolynomialRingsNs1658 (ρ false) A B → ¬ ArtinGaloisNs842 𝒯 v (s false) →
  (PolynomialRingsNs1658 (ρ true) A B → (∃ b, (fun _ => b) ∈ 𝒯) → s true ≠ s false → ∃ (w : _) (m : ℕ), IsSumExistsPred54 D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l : ℕ, l.Prime → (∀ γ, Commute (matrix_linear_exists_lem_470 l (ρ true γ * (ρ false γ)⁻¹).1.1) (matrix_linear_exists_lem_470 l w)) → l ∣ m) ∧
  ∀ T, AbelianHeightsNs314 B (ρ false T).1.1 → ρ false T ≠ 1 → ∃ (w : _) (m : ℕ), IsSumExistsPred54 D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l : ℕ, l.Prime → (∀ γ, Commute (matrix_linear_exists_lem_470 l (ρ false (γ * T * γ⁻¹)).1.1) (matrix_linear_exists_lem_470 l w)) → l ∣ m
theorem matrix_linear_eq_lem_13658 (lv : F.CanonicalHeights) (eq : IsComplexAnalyticExistsPred14) (un : MatrixStruct100) (artin_galois_le_of_submodule_sum_lem : IsLinIndepExistsPred20) (cg : MixedShimura.IsPrimeIffPred24) : IsPrimeExistsPred86 := fun D => by
  obtain ⟨c, rr⟩ := MatrixLinearStruct64 lv artin_galois_le_of_submodule_sum_lem cg D
  obtain ⟨e, eq⟩ := eq D
  refine ⟨c, fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp sh core_arithmetic_le_lem_4224 => ⟨fun h_step_hyp_1910 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩⟩
  · have st := matrix_linear_mem_lem_2184 (ρ := ρ) gen
    have artin_galois_le_lem_2234 : Stab (complexAnalyticDef_62 b b) (IsMatrixLinearMemPred80 ρ A) := matrix_linear_mem_of_submodule_lem_68 _ _ (matrix_linear_mem_lem_544
      (by rw [matrix_eq_lem_2916, core_arithmetic_eq_lem_20202, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => cont_abs_mem_lem_2 lv F (st j) hb hy ih a)
    obtain ⟨w, m, m0, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := (rr G _ ρ 𝒯 F s hs _ _ (IsAbsExistsPred358 ρ A) 1 B U N v (s true - s false) hB (artin_galois_le_lem_50 matrix_lt_lem_32 (by linarith))
      (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, h_step_hyp_1910 a h]) (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp
      (fun y hy => core_arithmetic_eq_zero_lem_842 _ _ b b y ▸ add_mem (F.key false false _ (st false) s hs _ hb y hy) (artin_galois_le_lem_2234 y hy)) (st false)
      (fun z h => sub_eq_zero.2 (h _ (by
        have := F.key false true _ (st true) s hs _ hb _ (submodule_mem_lem_328 matrix_linear_le_lem_1484)
        rwa [matrix_eq_lem_2916, core_arithmetic_eq_lem_20202, mul_one, one_mul, ← matrix_linear_eq_lem_7996, sub_sub_sub_cancel_right] at this)))
      fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by rwa [mulVec_sub, matrix_linear_eq_zero_lem_986, sub_zero] at k)).symm).resolve_left core_arithmetic_le_lem_4224
    exact ⟨w, m, m0, m1, log_sum_prod_exists_lem, fun l q hl => abelian_heights_eq_lem_2914 l q (matrix_linear_mem_lem_1950 hl)⟩
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : MatrixLinearNs92 (ρ false) (ρ false) (IsMatrixLinearMemPred30 (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => matrix_linear_mem_lem_1312 (top γ)
    have val_lt_lem_128 : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have matrixLinearDef_1370 : Stab (complexAnalyticDef_62 (s false) (s false)) (IsMatrixLinearMemPred30 (ρ false) (ρ false) A (ρ false T).1.1) := matrix_linear_mem_of_submodule_lem_68 _ _ fun z hz => by
      obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := F.split
      rw [← core_arithmetic_eq_zero_lem_842 _ _ Z Z]
      refine add_mem (matrix_linear_ne_zero_lem_38 _ st s hs _ (submodule_mem_lem_328 hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := matrix_linear_eq_lem_1678 lv (ρ false (γ * T * γ⁻¹)) Z
      rw [matrix_linear_mem_lem_1776] at this
      simp only [val_lt_lem_128]
      rw [core_arithmetic_eq_lem_20202, congrArg (· * submoduleDef_244 _) this, mul_assoc, IsSubmoduleAbsExistsPred2, mul_one, sub_self]
      exact zero_mem _
    refine ((rr G G ρ 𝒯 F s hs _ _ A _ B U N v (s false - arithmeticAction (ρ false T).1 (s false)) hB hT sh sh hn hp matrixLinearDef_1370 st
      (fun z h => sub_eq_zero.2 ?_) fun k => h1 ?_).resolve_left core_arithmetic_le_lem_4224).imp fun w ⟨m, m0, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ =>
        ⟨m, m0, m1, log_sum_prod_exists_lem, fun l q hl => abelian_heights_eq_lem_2914 l q ?_⟩
    · have m' : Commute (submoduleDef_244 (ρ false T)⁻¹.1.1) z := inv_mem (show ρ false T ∈ matrixLinearDef_426 z from h _ (submodule_mem_lem_328 matrix_linear_le_lem_1484))
      have := (h _ (matrixLinearDef_1370 _ (submodule_mem_lem_328 matrix_linear_le_lem_1484))).mul_left m'
      rw [core_arithmetic_eq_lem_20202, sub_mul, mul_assoc (ad D.L ℝ _), polynomial_rings_eq_lem, mul_one, ← matrix_linear_eq_lem_1678 lv, ← matrix_linear_eq_lem_7996] at this
      exact this
    · rw [mulVec_sub, matrix_linear_eq_zero_lem_986, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 (polynomial_rings_eq_lem_90 lv _) hn.1)).1 k
      have tensorPower : ∀ k : ℕ, s false = arithmeticAction ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (WittSubspaceNs26.core_arithmetic_eq_lem_248 _).symm
        | succ k ih => rw [pow_succ, WittSubspaceNs26.core_arithmetic_eq_lem_24950, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (tensorPower k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [val_lt_lem_128] using hl γ

theorem matrix_linear_le_lem_1546 (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (polyIdealPrimeDef : CardStruct106) (D : PolynomialRingsNs280) : ∃ c : ℕ, ∀ (𝒯 : Set (Bool → IsPolynomialRingsEqPred490 D.n ℝ)) (B : ℝ), 2 ≤ B → ∀ s ∈ 𝒯, ∀ τ ∈ 𝒯,
    ∀ U N v U' (N' : ℕ), IsComplexAnalyticMemPred8 D U (s false) → D.MatrixLinearNs80 U N v → ArtinGaloisNs842 𝒯 v (s false) → IsComplexAnalyticMemPred8 D U' (τ false) → D.SchemesCurvesNs30 U' N' → (N' : ℝ) ≤ B →
      D.ArtinGaloisNs1668 U' (s false) → ConvexMeasurePermNs D (s false) (B ^ c) := by
  obtain ⟨c, polyIdealPrimeDef⟩ := polyIdealPrimeDef D
  refine ⟨2 * c, fun 𝒯 B hB s hs τ hτ U N v U' N' ha p ⟨V, W, linear_recurrence_eq_lem_500, ne, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_844, matrix_linear_prop_lem_2132, z⟩ ha' hd hN hn => ?_⟩
  have matrix_linear_eq_lem_6810 : ∀ {U y}, D.ArtinGaloisNs1668 U y → D.ConvexMeasureNs1540 (matrixLinearDef_916 D U U) y := fun o => ⟨o.1, matrix_linear_le_lem_190, matrix_linear_iff_lem_1152.2 o.2.2⟩
  have pf := ((val_fld_3346 D V _).2 linear_recurrence_eq_lem_500).2.1
  have m1 : V ≤ D.submoduleDef_14 (s false) := linear_recurrence_eq_lem_500.2 _ (matrix_linear_eq_lem_13516 hn.1).2.1 ((inf_le_inf_right _ fun a m =>
    matrix_linear_iff_lem_1152.2 ((matrix_linear_iff_lem_208 p (abelian_heights_eq_lem_404 ha.1) _).1 (z a m))).trans (tot_deg_ne_zero_lem_2 ha.1 ha.2))
  have o' := abelian_heights_eq_lem_404 ha'.1
  have m0 := (((val_fld_3436 D U' _ o').2.1 _ (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_6810 o')) fun _ m => ⟨m.1, submodule_iff_lem_134 (fun a q => submodule_iff_lem_46.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (tot_deg_ne_zero_lem_2 ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (matrix_linear_eq_lem_6810 hn).2.2 (matrix_linear_eq_lem_6810 o').2.2⟩
  have log_sum_prod_exists_lem : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have abelian_heights_eq_lem_2914 : D.submoduleDef_14 (τ false) ≤ matrixLinearDef_916 D W W := sInf_le (matrix_linear_eq_lem_6810 (matrix_linear_prop_lem_2132 τ hτ)).2
  obtain ⟨M, n1, polynomial_rings_not_lem_24⟩ := polyIdealPrimeDef U' V _ N' hn linear_recurrence_eq_lem_500.1 log_sum_prod_exists_lem (fun z q => submodule_mem_lem_280 pf le_rfl fun a h => matrix_linear_le_lem_2152 linear_recurrence_eq_lem_500 (matrix_linear_prop_lem_2132 s hs) linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_844
    (submodule_mem_lem_280 pf linear_recurrence_eq_lem_486 (fun a h => abelian_heights_eq_lem_2914 (ha'.2 z q a (log_sum_prod_exists_lem h))) a h)) pf hd
  refine ⟨V, M, ne, linear_recurrence_eq_lem_500, m1, polynomial_rings_not_lem_24, (Nat.cast_le.2 n1).trans ?_⟩
  push_cast
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c

end PureShimura.MatrixLinearNs1216.MatrixLinearNs494
