import Proofs.CoreArithmetic.GWittSubspaceNs304
import Proofs.MatrixLinear.AbAbs232

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.Ab
open PureShimuraBounds.H PureShimuraBounds.H.G
open PureShimuraBounds.K (Sc CoreArithmeticNs1070 absDef)
variable {s : Sc} {D : PolynomialRingsNs280} {c c₁ c₂ i j : ℕ}
open Matrix PureShimura.PolynomialRingsNs280 PureShimura.H
open PureShimura.L hiding core_arithmetic_eq_lem_248 core_arithmetic_eq_lem_24950
open PureShimura.WittSubspaceNs26 (matrix_linear_eq_of_matrix_lem_974 core_arithmetic_eq_lem_24950 core_arithmetic_eq_lem_248 submodule_iff_lem_134)
open PureShimura.MatrixLinearNs806 (matrixLinearDef_916)
open PureShimura.MatrixLinearNs806.MatrixLinearNs1450 (submodule_iff_lem_46 matrix_iff_lem_144)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G (artin_galois_le_lem_50 matrix_lt_lem_32)
theorem matrix_linear_le_lem_1552 (artin_galois_le_of_submodule_sum_lem : coreArithmeticDef_2042 D c₁) (cg : coreArithmeticDef_2480 D c₂) : ∀ (G : Type) [Group G] (σ σ' : G →* D.core_arithmetic_eq_of_matrix_lem_476 3) (A : Set G) y (B : ℝ) U τ N v,
    2 ≤ B → AbelianHeightsNs314 B y → PolynomialRingsNs1658 σ A B → PolynomialRingsNs1658 σ' A B → D.ArtinGaloisNs1668 U τ → D.MatrixLinearNs80 U N v → (N : ℝ) ≤ B → Stab (complexAnalyticDef_62 τ τ) (IsMatrixLinearMemPred30 σ σ' A y) →
      (∀ z ∈ submoduleDef_294 (IsMatrixLinearMemPred30 σ σ' A y), Commute z (submoduleDef_244 v)) ∨
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ ((c₁ * (c₁ + 1) + 1) * c₂) ∧ ∀ l, (∀ z ∈ IsMatrixLinearMemPred30 σ σ' A y, Commute (matrix_linear_exists_lem_470 l z) (matrix_linear_exists_lem_470 l v)) → l ∣ m := by
  intro G _ σ σ' A y B U τ N v hB hy s s' hn hp hN st
  obtain ⟨b, n, w, -, hw, li, sp⟩ := artin_galois_le_of_submodule_sum_lem G σ σ' A y B hB hy s s'
  obtain ⟨sub, e⟩ := matrix_linear_eq_of_mvpoly_poly_lem hw sp
  have := cg U τ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (matrix_linear_exists_lem_1464 hB _))
    (hN.trans (matrix_linear_exists_lem_1464 hB _)) (fun i => artin_galois_le_lem_50 (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem matrix_linear_eq_lem_10086 (lv : F.CanonicalHeights) (eq : IsComplexAnalyticExistsPred14) (un : MatrixStruct100) (artin_galois_le_of_submodule_sum_lem : coreArithmeticDef_2042 D c₁) (cg : coreArithmeticDef_2480 D c₂) : coreArithmeticDef_508 D ((c₁ * (c₁ + 1) + 1) * c₂) := by
  have rr := matrix_linear_le_lem_1552 artin_galois_le_of_submodule_sum_lem cg
  generalize (c₁ * (c₁ + 1) + 1) * c₂ = c at rr ⊢
  obtain ⟨e, eq⟩ := eq D
  refine fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp hN sh => ⟨fun h_step_hyp_1910 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩
  · have st := matrix_linear_mem_lem_2184 (ρ := ρ) gen
    have artin_galois_le_lem_2234 : Stab (complexAnalyticDef_62 b b) (IsMatrixLinearMemPred80 ρ A) := matrix_linear_mem_of_submodule_lem_68 _ _ (matrix_linear_mem_lem_544
      (by rw [matrix_eq_lem_2916, core_arithmetic_eq_lem_20202, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => cont_abs_mem_lem_2 lv F (st j) hb hy ih a)
    refine (rr _ _ _ (IsAbsExistsPred358 ρ A) 1 B U _ N v hB (artin_galois_le_lem_50 matrix_lt_lem_32 (by linarith)) (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, h_step_hyp_1910 a h])
      (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp hN fun y hy => core_arithmetic_eq_zero_lem_842 _ _ b b y ▸
        add_mem (F.key false false _ (st false) s hs _ hb y hy) (artin_galois_le_lem_2234 y hy)).imp
      (fun h => ⟨s true - s false, fun γ => sub_eq_zero.2 (h _ ?_), fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by
        rwa [mulVec_sub, matrix_linear_eq_zero_lem_986, sub_zero] at k)).symm⟩) fun ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ => ⟨m, m1, log_sum_prod_exists_lem, fun l v' hl => abelian_heights_eq_lem_2914 l (matrix_linear_mem_lem_1950 hl)⟩
    rw [matrix_linear_eq_lem_1678 lv]
    refine matrix_linear_mem_lem_2478 (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (submodule_mem_lem_328 matrix_linear_le_lem_1484)
    rwa [matrix_eq_lem_2916, core_arithmetic_eq_lem_20202, mul_one, one_mul, ← matrix_linear_eq_lem_7996, sub_sub_sub_cancel_right] at this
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
    refine (rr G _ _ A _ B U _ N v hB hT sh sh hn hp hN matrixLinearDef_1370).imp (fun h => ⟨s false - arithmeticAction (ρ false T).1 (s false),
      fun γ => sub_eq_zero.2 ?_, fun k => h1 ?_⟩) fun ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ => ⟨m, m1, log_sum_prod_exists_lem, fun l hl => abelian_heights_eq_lem_2914 l ?_⟩
    · have m : ρ false γ * ρ false T * (ρ false γ)⁻¹ ∈ matrixLinearDef_426 (submoduleDef_244 v) := h _ (submodule_mem_lem_328 ⟨γ, top γ, rfl⟩)
      have m' : Commute (submoduleDef_244 ((ρ false γ).1.1 * (ρ false T)⁻¹.1.1 * (ρ false γ)⁻¹.1.1)) (submoduleDef_244 v) := by
        have := inv_mem m
        rw [conj_inv] at this
        exact this
      have := (h _ (matrix_linear_mem_lem_2478 (st γ) _ (matrixLinearDef_1370 _ (submodule_mem_lem_328 matrix_linear_le_lem_1484)))).mul_left m'
      rw [matrix_eq_lem_284, matrix_eq_lem_284, core_arithmetic_eq_lem_20202, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (submoduleDef_244 (ρ false γ).1.1), IsSubmoduleAbsExistsPred2, mul_one,
        mul_assoc (submoduleDef_244 (ρ false γ).1.1), sub_mul, mul_assoc (ad D.L ℝ _), polynomial_rings_eq_lem, mul_one, ← matrix_linear_eq_lem_1678 lv, ← matrix_linear_eq_lem_7996, ← matrix_linear_eq_lem_1678 lv] at this
      exact this
    · rw [mulVec_sub, matrix_linear_eq_zero_lem_986, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 (polynomial_rings_eq_lem_90 lv _) hn.1)).1 k
      have tensorPower : ∀ k : ℕ, s false = arithmeticAction ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (core_arithmetic_eq_lem_248 _).symm
        | succ k ih => rw [pow_succ, core_arithmetic_eq_lem_24950, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (tensorPower k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [val_lt_lem_128] using hl γ
theorem matrix_linear_prop_lem_256 (lv : F.CanonicalHeights) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (polyIdealPrimeDef : coreArithmeticDef_2090 D c) : coreArithmeticDef_1598 D (2 * c) := by
  refine fun G _ ρ 𝒯 _ B F _ hB s hs τ hτ U N v U' N' ha p ⟨x, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ ha' hd hN hn => ?_
  have matrix_linear_eq_lem_6810 : ∀ {U y}, D.ArtinGaloisNs1668 U y → D.ConvexMeasureNs1540 (matrixLinearDef_916 D U U) y := fun o => ⟨o.1, matrix_linear_le_lem_190, matrix_linear_iff_lem_1152.2 o.2.2⟩
  obtain ⟨W, le, mem, matrix_linear_prop_lem_2132⟩ := matrix_linear_prop_of_matrix_lem lv F hs (matrix_linear_eq_lem_6810 (abelian_heights_eq_lem_404 ha.1))
  obtain ⟨V, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := (val_fld_3346 D W _).1 (matrix_linear_prop_lem_2132 s hs)
  have pf := ((val_fld_3346 D V _).2 linear_recurrence_eq_lem_500).2.1
  have linear_recurrence_eq_lem_844 : matrixLinearDef_666 W ⊓ D.pp (s false) ≤ matrixLinearDef_666 V := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (submodule_iff_lem_134 linear_recurrence_eq_lem_486)) (by
    rw [finrank_eq_lem_152 (matrix_linear_prop_lem_2132 s hs), finrank_eq_lem_152 linear_recurrence_eq_lem_500.1]
    exact Nat.mul_le_mul_left 2 ((val_fld_3436 D W _ (matrix_linear_prop_lem_2132 s hs)).2.1 V linear_recurrence_eq_lem_500.1 linear_recurrence_eq_lem_320.ge).1)).ge.trans inf_le_left
  have m1 : V ≤ D.submoduleDef_14 (s false) := linear_recurrence_eq_lem_500.2 _ (matrix_linear_eq_lem_13516 hn.1).2.1 ((inf_le_inf_right _ (submodule_iff_lem_134 (linear_recurrence_eq_lem_486.trans le))).trans (tot_deg_ne_zero_lem_2 ha.1 ha.2))
  have o' := abelian_heights_eq_lem_404 ha'.1
  have m0 := (((val_fld_3436 D U' _ o').2.1 _ (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_6810 o')) fun _ m => ⟨m.1, submodule_iff_lem_134 (fun a q => submodule_iff_lem_46.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (tot_deg_ne_zero_lem_2 ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (matrix_linear_eq_lem_6810 hn).2.2 (matrix_linear_eq_lem_6810 o').2.2⟩
  have log_sum_prod_exists_lem : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have abelian_heights_eq_lem_2914 : D.submoduleDef_14 (τ false) ≤ matrixLinearDef_916 D W W := sInf_le (matrix_linear_eq_lem_6810 (matrix_linear_prop_lem_2132 τ hτ)).2
  obtain ⟨M, n1, polynomial_rings_not_lem_24⟩ := polyIdealPrimeDef U' V _ N' hn linear_recurrence_eq_lem_500.1 log_sum_prod_exists_lem (fun z q => submodule_mem_lem_280 pf le_rfl fun a h => matrix_linear_le_lem_2152 linear_recurrence_eq_lem_500 (matrix_linear_prop_lem_2132 s hs) linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_844
    (submodule_mem_lem_280 pf linear_recurrence_eq_lem_486 (fun a h => abelian_heights_eq_lem_2914 (ha'.2 z q a (log_sum_prod_exists_lem h))) a h)) pf hd
  refine ⟨V, M, fun h0 => core_arithmetic_le_lem_5916 ?_, linear_recurrence_eq_lem_500, m1, polynomial_rings_not_lem_24, (Nat.cast_le.2 n1).trans ?_⟩
  · refine (submodule_iff_lem_198 (U := V) (W := ⊥)).2 (fun w k => ?_) (linear_recurrence_eq_lem_844 ⟨WittSubspaceNs26.matrix_linear_mem_lem_2298 (matrix_linear_prop_lem_2132 s hs) (mem x fun γ =>
      matrix_linear_iff_lem_1152.2 ((matrix_linear_iff_lem_208 p (abelian_heights_eq_lem_404 ha.1) _).1 (core_arithmetic_le_lem_5742 γ))), _, rfl⟩)
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end PureShimura.MatrixLinearNs1216.Ab
