import Proofs.MatrixLinear.WittSubspaceNs2MatrixLinearPred22

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

namespace MatrixLinearNs2636

variable {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K]

omit [MatrixLinearNs232 ArtinGaloisStruct462 K] in
theorem matrix_linear_eq_lem_10116 (n : ℤ) (D : SchemesCurvesNs8 ArtinGaloisStruct462 K) : (n • D).deg_ne_lem = n * D.deg_ne_lem := by
  unfold SchemesCurvesNs8.deg_ne_lem
  rw [Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.mul_sum]
  rfl

omit [MatrixLinearNs232 ArtinGaloisStruct462 K] in
theorem ideal_abs_exists_lem_10 (P : Place ArtinGaloisStruct462 K) : P.nat_deg_exists_lem 0 = 0 := by
  have h : {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.IsIdealAbsExistsPred6 0 = 0 := by
    unfold Place.IsIdealAbsExistsPred6
    rw [h]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [Place.nat_deg_exists_lem, P.R.zero_mem, h0]

theorem artin_galois_eq_zero_lem_278 (L : LinearRecurrenceNs64) (P : Place ArtinGaloisStruct462 K) : P.nat_deg_exists_lem 1 = 0 := by
  have := L.val_eq_lem_308 ArtinGaloisStruct462 K P 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  omega

theorem witt_subspace_eq_lem_3564 (L : LinearRecurrenceNs64) (P : Place ArtinGaloisStruct462 K) (a : K) (ha : a ≠ 0) (i : ℕ) :
    P.nat_deg_exists_lem (a ^ i) = i * P.nat_deg_exists_lem a := by
  induction i with
  | zero => simp [artin_galois_eq_zero_lem_278 L P]
  | succ i ih =>
    rw [pow_succ, L.val_eq_lem_308 ArtinGaloisStruct462 K P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem combinatorics_graph_ne_zero_lem_152 (L : LinearRecurrenceNs64) (X : Frame ArtinGaloisStruct462 K) (P : Place ArtinGaloisStruct462 K) (z : K)
    (hz : P.nat_deg_exists_lem z = 1) : X.D z ≠ 0 := by
  intro h0
  have hc : ∀ c : ArtinGaloisStruct462, z ≠ algebraMap ArtinGaloisStruct462 K c := by
    intro c hc
    by_cases h : c = 0
    · rw [hc, h, map_zero, ideal_abs_exists_lem_10] at hz
      exact absurd hz (by norm_num)
    · rw [hc, L.val_fld_270 ArtinGaloisStruct462 K P c h] at hz
      exact absurd hz (by norm_num)
  obtain ⟨D, hD⟩ := L.val_fld_2444 ArtinGaloisStruct462 K z hc
  have h1 := L.val_fld_2134 ArtinGaloisStruct462 K D X.D z hD
  rw [h0, zero_smul] at h1
  have h2 : X.D X.x = 0 := by rw [h1]; exact Derivation.zero_apply _
  exact one_ne_zero (X.hD.symm.trans h2)

theorem matrix_linear_eq_lem_114 (L : LinearRecurrenceNs64) (X Y : Frame ArtinGaloisStruct462 K) (u : K) :
    Y.D u = Y.D X.x * X.D u := by
  have h := L.val_fld_2134 ArtinGaloisStruct462 K X.D Y.D X.x X.hD
  rw [DFunLike.congr_fun h u, Derivation.smul_apply, smul_eq_mul]

theorem polynomial_rings_ne_zero_lem_186 (L : LinearRecurrenceNs64) (X Y : Frame ArtinGaloisStruct462 K) : Y.D X.x ≠ 0 := by
  intro h0
  have h := matrix_linear_eq_lem_114 L X Y Y.x
  rw [h0, zero_mul, Y.hD] at h
  exact one_ne_zero h

theorem matrix_linear_eq_lem_10742 (L : LinearRecurrenceNs64) (X Y : Frame ArtinGaloisStruct462 K) (P : Place ArtinGaloisStruct462 K) :
    Y.K P = X.K P - P.nat_deg_exists_lem (Y.D X.x) := by
  obtain ⟨z, hz⟩ := L.val_fld_3306 ArtinGaloisStruct462 K P
  rw [L.val_fld_2682 ArtinGaloisStruct462 K Y P z hz, L.val_fld_2682 ArtinGaloisStruct462 K X P z hz, matrix_linear_eq_lem_114 L X Y z,
    L.val_eq_lem_308 ArtinGaloisStruct462 K P _ _ (polynomial_rings_ne_zero_lem_186 L X Y) (combinatorics_graph_ne_zero_lem_152 L X P z hz)]
  ring

theorem artin_galois_iff_lem_136 (L : LinearRecurrenceNs64) (X : Frame ArtinGaloisStruct462 K) (w : ℤ) (φ : K) :
    φ ∈ X.R w 0 ↔ ∀ P : Place ArtinGaloisStruct462 K, φ = 0 ∨ -(w * X.K P) ≤ P.nat_deg_exists_lem φ := by
  show φ ∈ matrixDef_200 ArtinGaloisStruct462 (w • X.K + 0) ↔ _
  rw [L.val_fld_2362]
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, Place.suppSumProdDef]

theorem witt_subspace_mem_of_witt_lem (L : LinearRecurrenceNs64) (X : Frame ArtinGaloisStruct462 K) (w i : ℕ) (φ : K) (h : φ ∈ X.R w 0) :
    φ ^ i ∈ X.R (w * i : ℕ) 0 := by
  rw [artin_galois_iff_lem_136 L] at h ⊢
  intro P
  rcases i.eq_zero_or_pos with rfl | hi
  · right
    simp [artin_galois_eq_zero_lem_278 L P]
  by_cases hφ : φ = 0
  · left
    rw [hφ]
    exact zero_pow hi.ne'
  rcases h P with h0 | h1
  · exact absurd h0 hφ
  right
  rw [witt_subspace_eq_lem_3564 L P φ hφ]
  push_cast
  have hi' : (0 : ℤ) ≤ i := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hi']

theorem matrix_linear_iff_lem_1026 (L : LinearRecurrenceNs64) (X Y : Frame ArtinGaloisStruct462 K) (w : ℕ) (φ : K) :
    φ ∈ X.R w 0 ↔ φ * Y.D X.x ^ w ∈ Y.R w 0 := by
  rw [artin_galois_iff_lem_136 L, artin_galois_iff_lem_136 L]
  apply forall_congr'
  intro P
  have ht := polynomial_rings_ne_zero_lem_186 L X Y
  by_cases hφ : φ = 0
  · simp [hφ]
  have h1 : φ * Y.D X.x ^ w ≠ 0 := mul_ne_zero hφ (pow_ne_zero _ ht)
  rw [L.val_eq_lem_308 ArtinGaloisStruct462 K P _ _ hφ (pow_ne_zero _ ht), witt_subspace_eq_lem_3564 L P _ ht, matrix_linear_eq_lem_10742 L X Y P]
  simp only [hφ, h1, false_or]
  constructor <;> intro h <;> linarith

theorem matrix_linear_prop_lem_1690 (L : LinearRecurrenceNs64) (X Y : Frame ArtinGaloisStruct462 K) (w : ℕ) (A : Set K) (φ : K)
    (h : IsFinPlaceExistsPred6 X A w φ) : IsFinPlaceExistsPred6 Y A w (φ * Y.D X.x ^ w) := by
  obtain ⟨c, hc, u, rfl⟩ := h
  refine ⟨c, hc, u, ?_⟩
  rw [matrix_linear_eq_lem_114 L X Y u]
  ring

theorem submodule_mem_lem_142 (L : LinearRecurrenceNs64) (X Y : Frame ArtinGaloisStruct462 K) (w r : ℕ) (e : Fin r → K)
    (h : Submodule.span ArtinGaloisStruct462 (.range e) = X.R w 0) :
    Submodule.span ArtinGaloisStruct462 (.range fun j => e j * Y.D X.x ^ w) = Y.R w 0 := by
  have hr : Set.range (fun j => e j * Y.D X.x ^ w) =
      (LinearMap.mulRight ArtinGaloisStruct462 (Y.D X.x ^ w)) '' Set.range e := by
    rw [← Set.range_comp]
    congr 1
  rw [hr, Submodule.span_image, h]
  ext ψ
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact (matrix_linear_iff_lem_1026 L X Y w φ).1 hφ
  · intro hψ
    have ht := pow_ne_zero w (polynomial_rings_ne_zero_lem_186 L X Y)
    refine ⟨ψ / Y.D X.x ^ w, (matrix_linear_iff_lem_1026 L X Y w _).2 ?_, ?_⟩
    · rwa [div_mul_cancel₀ _ ht]
    · rw [LinearMap.mulRight_apply, div_mul_cancel₀ _ ht]

theorem lin_indep_submodule_eq_of_finrank_lem_6 (L : LinearRecurrenceNs64) (X : Frame ArtinGaloisStruct462 K) (g w : ℕ) (hg : genus ArtinGaloisStruct462 K = g)
    (g2 : 2 ≤ g) (complexAnalyticDef_38 : 2 ≤ w) :
    finrank ArtinGaloisStruct462 (X.R w 0) = dim g w ∧ ∀ e : Fin (dim g w) → K,
      Submodule.span ArtinGaloisStruct462 (.range e) = X.R w 0 → LinearIndependent ArtinGaloisStruct462 e := by
  have hw : (2 : ℤ) ≤ w := by exact_mod_cast complexAnalyticDef_38
  have hg2 : (2 : ℤ) ≤ g := by exact_mod_cast g2
  have IsPolyCoeffNatDegLePred6 : ((w : ℤ) • X.K + 0).deg_ne_lem = w * (2 * (g : ℤ) - 2) := by
    rw [add_zero, matrix_linear_eq_lem_10116, L.val_fld_2456 ArtinGaloisStruct462 K X, hg]
  have hlt : 2 * (genus ArtinGaloisStruct462 K : ℤ) - 2 < ((w : ℤ) • X.K + 0).deg_ne_lem := by
    rw [IsPolyCoeffNatDegLePred6, hg]
    nlinarith
  have hfr := L.val_fld_3828 ArtinGaloisStruct462 K _ hlt
  rw [IsPolyCoeffNatDegLePred6, hg] at hfr
  have hfin : finrank ArtinGaloisStruct462 (X.R w 0) = dim g w := by
    have : (finrank ArtinGaloisStruct462 (X.R w 0) : ℤ) = ((dim g w : ℕ) : ℤ) := by
      rw [show X.R (w : ℤ) 0 = matrixDef_200 ArtinGaloisStruct462 ((w : ℤ) • X.K + 0) from rfl, hfr]
      simp only [dim]
      push_cast [Nat.cast_sub (show 1 ≤ 2 * w by omega), Nat.cast_sub (show 1 ≤ g by omega)]
      ring
    exact_mod_cast this
  refine ⟨hfin, fun e he => ?_⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, he, hfin]

end MatrixLinearNs2636

theorem MatrixLinearNs2636 : IsCoreArithmeticEqPred2368 := by
  intro L K _ _ _ X
  refine ⟨fun g w hg g2 complexAnalyticDef_38 => MatrixLinearNs2636.lin_indep_submodule_eq_of_finrank_lem_6 L X g w hg g2 complexAnalyticDef_38,
    fun w i φ hφ => MatrixLinearNs2636.witt_subspace_mem_of_witt_lem L X w i φ hφ, fun Y => ?_⟩
  exact ⟨MatrixLinearNs2636.polynomial_rings_ne_zero_lem_186 L X Y, fun u => MatrixLinearNs2636.matrix_linear_eq_lem_114 L X Y u,
    fun w => ⟨fun φ => MatrixLinearNs2636.matrix_linear_iff_lem_1026 L X Y w φ,
      fun A φ h => MatrixLinearNs2636.matrix_linear_prop_lem_1690 L X Y w A φ h,
      fun r e h => MatrixLinearNs2636.submodule_mem_lem_142 L X Y w r e h⟩⟩

end Arithmetic2.Parshin.WittSubspaceNs2
