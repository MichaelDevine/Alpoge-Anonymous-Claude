import Proofs.MatrixLinear.WittSubspaceNs138SumLe1312
import Proofs.WittSubspace.WittSubspaceRelationsNs2RelationsWittMvpoly28Part2
import Proofs.CoreArithmetic.ExplicitBoundsWittMvpolyPoly

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs246
open Arithmetic2 PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

set_option maxHeartbeats 4000000 in
private theorem artin_galois_prop_lem_2536 {G : ℕ → ℕ}
    (hc : ∀ d N n k a a' κ E : ℕ, d * (E + E * N + κ * a') ≤ G (d + N + n + k + a + a' + κ + E))
    (IsPolyCoeffNatDegLePred6 : ∀ d N n k a a' κ E s polynomialRingsDef_92 : ℕ,
      polynomialRingsDef_92 ≤ (d + a' + (d * (E + E * N) + κ + 1) + s + 2) ^ 4 →
      1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
        d * (k + (E * N + κ * a' + k) + E) + polynomialRingsDef_92 ≤ G (d + N + n + k + a + a' + κ + E + s)) :
    WittSubspaceNs86.IsMvpolyPolyPrimeExistsPred60 G := by
  intro d N n k a a' κ E hn
  refine ⟨d * (E + E * N + κ * a'), hc d N n k a a' κ E, fun Γ k' hk' => ?_⟩
  obtain ⟨polynomialRingsDef_92, h_le_hyp_5516, hD⟩ :=
    PolynomialRingsNs1930.WittSubspaceNs138.sum_exists_lem_340 d a' (d * (E + E * N) + κ + 1) (fun i => Γ i)
  rw [Fin.sum_univ_eq_sum_range (fun j => Γ j) d] at h_le_hyp_5516
  have hk₀ := (IsPolyCoeffNatDegLePred6 d N n k a a' κ E _ polynomialRingsDef_92 h_le_hyp_5516).trans hk'
  clear hk'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden h_step_hyp_18768 hsurj hτ polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_14332 h_le_hyp_8336 hγ
    x hx
  obtain ⟨-, -, -, h_step_hyp_56518, -⟩ := witt_mvpoly_poly_lt_lem_2 p K (m + 1)
  have schemes_curves_mem_lem_272 : 1 ≤ k' := by omega
  have h_le_hyp_916 : k ≤ k' := by omega
  have h_le_hyp_5516 : (polynomialRingsDef_92 : ℝ) ≤ k' := by exact_mod_cast (show polynomialRingsDef_92 ≤ k' by omega)
  have hA1 : (d : ℝ) * (E + k) ≤ k' := by exact_mod_cast (show d * (E + k) ≤ k' by omega)
  have hA2 : (2 * E * (N + 1) + a + k + E + d * (E + k + 1) : ℝ) ≤ k' := by
    exact_mod_cast (show 2 * E * (N + 1) + a + k + E + d * (E + k + 1) ≤ k' by omega)
  have val_fld_2980 : (d * (k + (E * N + κ * a' + k) + E) + polynomialRingsDef_92 : ℝ) ≤ k' := by
    exact_mod_cast (show d * (k + (E * N + κ * a' + k) + E) + polynomialRingsDef_92 ≤ k' by omega)
  have h_step_hyp_4904 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_le_hyp_5262 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have h_lt_hyp_2124 : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  have h_le_hyp_8702 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  have matrix_linear_exists_lem_1318 : 0 ≤ t := (h_le_hyp_8702 (.inr (.inl 0))).trans (hτ _).2
  have hs₀ : (0 : ℝ) ≤ d * (k + (E * N + κ * a' + k) + E) := by positivity
  unfold WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs468 at h_step_hyp_14332
  choose 𝒳 h_step_hyp_1044 h_step_hyp_3118 hloc form h_sum_hyp_288 h_step_hyp_48202 h_step_hyp_38 using h_step_hyp_14332
  set τ' := fun q : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => τ q.1 with hτ'
  set U : ℕ → Unit → CoreArithmeticNs16 K (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) := fun j _ =>
    (∏ i, IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
        (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
      (if j = 0 then 1 else Γ (j - 1)) with hU
  set ArtinGaloisNs2082 := submoduleAbsDef_20 p K (m + 1) k' (WittSubspaceNs86.WittSubspaceRelationsNs2.wittMvpolyDef_28 p K (m + 1) den num e u a E
      mon) with log_le_fld_16
  set Z := fun j => null p K (m + 1) k' (WittSubspaceNs86.WittSubspaceRelationsNs2.wittMvpolyDef_28 p K
      (m + 1) den num e u a E mon) τ' γ U j with IsConvexMeasureExistsPred82
  have hx' : ∀ Q ∈ Z (d + 1), ev K
      (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) x Q = 0 := hx
  set IsNatDegLePred24 := fun i : Fin d => IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 1), i)) with h_eq_hyp_696
  set MvpolyPolyStruct30 := fun i : Fin d => IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 0), i)) with h_le_hyp_776
  set CoreArithmeticNs2530 := fun i : Fin d => IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 2), i)) with h_step_hyp_39754
  set CoreArithmeticNs632 := fun i : Fin d => IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 3), i)) with h_step_hyp_44912
  set ub := fun i : Fin d => IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
      (X (.inl (.inl u), i)) with combinatoricsGraphDef_132
  set CombinatoricsGraphNs460 := fun i : Fin d => IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
    (rename (fun l => WittSubspaceNs86.WittSubspaceRelationsNs2.injDef_80 (μ := μ) i (Sum.inl l))
        (map (WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_14 K m) (den i))) with h_step_hyp_28116
  set CoreArithmeticNs2000 := fun i : Fin d => IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
    (rename (fun s => WittSubspaceNs86.WittSubspaceRelationsNs2.injDef_80 (μ := μ) i (Sum.inl (e s)))
        (form i)) with h_step_hyp_10834
  set P := fun i : Fin d => WittSubspaceNs940.matrixLinearDef_40 p K (m + 1)
      (WittSubspaceNs86.WittSubspaceRelationsNs2.injDef_80 (μ := μ) (α := α) (β := β) i) with hP
  set V := fun i : Fin d => (𝒳 i).map (P i).toLinearMap with hV
  have h_le_hyp_6554 : U 0 () = ∏ i, CoreArithmeticNs2530 i := by simp only [hU, h_step_hyp_39754, ↓reduceIte, pow_one]
  have hUs : ∀ j, U (j + 1) () = (∏ i, CoreArithmeticNs632 i) ^ Γ j := fun j => by
    simp only [hU, h_step_hyp_44912, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hX1 : ∀ (l : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ) (i : Fin d),
      IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
              (X (l, i)) ∈ IsSubmoduleAbsLePred p _ K 1 1 :=
    fun l i => WittSubspaceNs612.WittSubspaceNs60.witt_subspace_mem_lem_518 m 1 (l, i) zero_le_one
  have h_step_hyp_2660 : ∀ (l : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ) (i : Fin d),
      IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K (X (l, i)) ∈ IsSubmoduleAbsLePred p _ K τ'
              (τ l) :=
    fun l i => WittSubspaceNs612.WittSubspaceNs60.witt_subspace_mem_lem_518 m τ' (l, i) (h_le_hyp_8702 l)
  have h_mem_hyp_3678 : ∀ i, CombinatoricsGraphNs460 i ∈ IsSubmoduleAbsLePred p
      (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1 N := fun i => by
    refine WittSubspaceNs940.matrix_linear_le_lem_914 ?_ (WittSubspaceNs612.WittSubspaceNs60.tot_deg_mem_of_mvpoly_poly_lem m
      (rename (fun l => WittSubspaceNs86.WittSubspaceRelationsNs2.injDef_80 (μ := μ) i (Sum.inl l))
          (map (WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_14 K m) (den i))) 1 1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le
        (fun l => WittSubspaceNs86.WittSubspaceRelationsNs2.injDef_80 (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((WittSubspaceNs612.WittSubspaceNs60.tot_deg_le_of_mvpoly_poly_lem_326 (WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_14 K m) (den i)).trans (hden i))
    rw [one_mul]
    exact_mod_cast h1
  have h_mem_hyp_3052 : ∀ i, CombinatoricsGraphNs460 i ∈ IsSubmoduleAbsLePred p
      (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K τ' (t * N) :=
      fun i => by
    refine WittSubspaceNs940.matrix_linear_le_lem_914 ?_ (WittSubspaceNs612.WittSubspaceNs60.tot_deg_mem_of_mvpoly_poly_lem m
      (rename (fun l => WittSubspaceNs86.WittSubspaceRelationsNs2.injDef_80 (μ := μ) i (Sum.inl l))
          (map (WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_14 K m) (den i))) τ' t matrix_linear_exists_lem_1318 fun l
          _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le
        (fun l => WittSubspaceNs86.WittSubspaceRelationsNs2.injDef_80 (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((WittSubspaceNs612.WittSubspaceNs60.tot_deg_le_of_mvpoly_poly_lem_326 (WittSubspaceNs612.WittSubspaceNs60.wittCoeffDef_14 K m) (den i)).trans (hden i))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) matrix_linear_exists_lem_1318
  have h_mem_hyp_4344 : ∀ i, CoreArithmeticNs2000 i ∈ IsSubmoduleAbsLePred p
      (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1 κ := fun i => by
    refine WittSubspaceNs940.matrix_linear_le_lem_914 ?_ (WittSubspaceNs612.WittSubspaceNs60.tot_deg_mem_of_mvpoly_poly_lem m
      (rename (fun s => WittSubspaceNs86.WittSubspaceRelationsNs2.injDef_80 (μ := μ) i (Sum.inl (e s))) (form i)) 1
          1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le
        (fun s => WittSubspaceNs86.WittSubspaceRelationsNs2.injDef_80 (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (h_step_hyp_48202 i).totalDegree_le
    rw [one_mul]
    exact_mod_cast h1
  have h_mem_hyp_4342 : ∀ i, CoreArithmeticNs2000 i ∈ IsSubmoduleAbsLePred p
      (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K τ' (t * κ) :=
      fun i => by
    refine WittSubspaceNs940.matrix_linear_le_lem_914 ?_ (WittSubspaceNs612.WittSubspaceNs60.tot_deg_mem_of_mvpoly_poly_lem m
      (rename (fun s => WittSubspaceNs86.WittSubspaceRelationsNs2.injDef_80 (μ := μ) i (Sum.inl (e s))) (form i))
          τ' t matrix_linear_exists_lem_1318 fun l _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le
        (fun s => WittSubspaceNs86.WittSubspaceRelationsNs2.injDef_80 (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (h_step_hyp_48202 i).totalDegree_le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) matrix_linear_exists_lem_1318
  have hR1 : ∀ i, IsNatDegLePred24 i - MvpolyPolyStruct30 i * CombinatoricsGraphNs460 i ∈ ArtinGaloisNs2082 :=
      fun i => WittSubspaceNs86.WittSubspaceRelationsNs2.witt_subspace_eq_lem_2960 den num e u a E mon m k' schemes_curves_mem_lem_272 i
  have h_le_hyp_668 : ∀ i, CoreArithmeticNs2530 i - ub i ^ a * IsNatDegLePred24 i ^ E ∈ ArtinGaloisNs2082 :=
    fun i => WittSubspaceNs86.WittSubspaceRelationsNs2.witt_subspace_mem_lem_508 den num e u a E mon m k' schemes_curves_mem_lem_272 i
  have hPdeg : ∀ i (ω : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d → ℝ) (c : ℝ) A,
      A ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => m + 1) K (ω ∘ WittSubspaceNs86.WittSubspaceRelationsNs2.injDef_80 (μ := μ) i) c →
        P i A ∈ IsSubmoduleAbsLePred p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K ω c :=
    fun i => (h_step_hyp_56518 (WittSubspaceNs86.WittSubspaceRelationsNs2.injDef_80 i)
        (WittSubspaceNs86.WittSubspaceRelationsNs2.inj_prop_lem_128 i)).1
  have h_step_hyp_9658 : ∀ i,
      (submoduleAbsDef_20 p K (m + 1) k (WittSubspaceNs940.wittSubspaceDef_40 p K (m + 1) (den i) (num i))).map (P
          i).toLinearMap ≤ ArtinGaloisNs2082 :=
    fun i => (Submodule.map_mono (WittSubspaceNs940.matrix_linear_le_of_prime_lem_28 h_le_hyp_916 _)).trans
      (WittSubspaceNs86.WittSubspaceRelationsNs2.witt_subspace_prop_lem_378 den num e u a E mon (m + 1) k' h_step_hyp_56518 i)
  have h_mem_hyp_1020 : ∀ i (M : Submodule K (CoreArithmeticNs16 K fun _ : α ⊕ β => m + 1)) (c : ℝ) A,
      A ∈ M * IsSubmoduleAbsLePred p (fun _ : α ⊕ β => m + 1) K 1 c →
        P i A ∈
          M.map (P i).toLinearMap * IsSubmoduleAbsLePred p
              (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1 c := by
    intro i M c A hA
    have h1 := Submodule.mem_map_of_mem (f := (P i).toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl
        (Submodule.map_le_iff_le_comap.2 fun B hB => Submodule.mem_comap.2 (hPdeg i 1 c B hB)) h1
  have h_step_hyp_21866 : ∀ i, P i (WittSubspaceNs940.coeffDef_18 p K (m + 1) (β := β) (den i)) = CombinatoricsGraphNs460 i :=
      fun i => by
    rw [WittSubspaceNs612.WittSubspaceNs60.artin_galois_prop_of_witt_mvpoly_lem_10]
    exact WittSubspaceNs86.WittSubspaceRelationsNs2.witt_subspace_prop_of_mvpoly_poly_lem_62 (m + 1) h_step_hyp_56518 i Sum.inl _
  have h_val_hyp_196 : ∀ i, P i (WittSubspaceNs940.coeffDef_4 p K (m + 1) (β := β) u) = ub i := fun i => by
    rw [WittSubspaceNs612.WittSubspaceNs60.witt_mvpoly_poly_le_lem_4, ← rename_X (R := K) (Sum.inl : α → α ⊕ β) u]
    exact (WittSubspaceNs86.WittSubspaceRelationsNs2.witt_subspace_prop_of_mvpoly_poly_lem_62 (m + 1) h_step_hyp_56518 i Sum.inl (X u)).trans
        (by rw [rename_X]; try rfl)
  have h_step_hyp_40060 : ∀ i, P i (IsPolynomialRingsExistsPred102 p _ K (rename (fun s => Sum.inl (e s)) (form i))) = CoreArithmeticNs2000 i :=
    fun i => WittSubspaceNs86.WittSubspaceRelationsNs2.witt_subspace_prop_of_mvpoly_poly_lem_62 (m + 1) h_step_hyp_56518 i _ _
  have h_le_hyp_12146 : ∀ i, V i ≤ IsSubmoduleAbsLePred p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1 k :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i 1 k Q (h_step_hyp_1044 i hQ))
  have h_le_hyp_11008 : ∀ i, V i ≤ IsSubmoduleAbsLePred p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K τ' γ' :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i τ' γ' Q (h_step_hyp_3118 i hQ))
  have h_step_hyp_36456 : ∀ q : Fin d → CoreArithmeticNs16 K
      (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1), (∀ i, q i ∈ V i) →
      ∏ i, IsNatDegLePred24 i ^ E * q i ∈ Z 1 := by
    intro q hq
    have h_step_hyp_58130 : ∀ i, q i ∈ IsSubmoduleAbsLePred p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1 k :=
      fun i => h_le_hyp_12146 i (hq i)
    have hrep : ∀ i, ∃ B, B ∈ IsSubmoduleAbsLePred p
        (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1 k ∧
        IsNatDegLePred24 i ^ E * q i - CoreArithmeticNs2530 i * B ∈ ArtinGaloisNs2082 * IsSubmoduleAbsLePred p
            (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1
          (2 * E * (N + 1) + a + k + E) := by
      intro i
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      have h_step_hyp_44270 : P i Q = q i := hQq
      obtain ⟨B, hB, h_step_hyp_40938⟩ := hloc i Q hQ
      have h_le_hyp_15198 : P i B ∈ IsSubmoduleAbsLePred p
          (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1 k := hPdeg i 1 k B hB
      refine ⟨P i B, h_le_hyp_15198, ?_⟩
      have hrel : CombinatoricsGraphNs460 i ^ E * (q i - ub i ^ a * P i B) ∈ ArtinGaloisNs2082 * IsSubmoduleAbsLePred p
          (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1 k := by
        have h1 := h_mem_hyp_1020 i _ k _ h_step_hyp_40938
        simp only [map_mul, map_pow, map_sub] at h1
        rw [h_step_hyp_21866, h_val_hyp_196, h_step_hyp_44270] at h1
        exact mul_le_mul' (h_step_hyp_9658 i) le_rfl h1
      have hx1 : IsNatDegLePred24 i ∈ IsSubmoduleAbsLePred p
          (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1 (N + 1) :=
        WittSubspaceNs940.matrix_linear_le_lem_914 (by linarith) (hX1 _ i)
      have hy1 : MvpolyPolyStruct30 i * CombinatoricsGraphNs460 i ∈ IsSubmoduleAbsLePred p
          (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1 (N + 1) :=
        WittSubspaceNs940.matrix_linear_le_lem_914 (by linarith) (witt_subspace_mem_lem_190 (hX1 _ i) (h_mem_hyp_3678 i))
      have deriv_coeff_nat_deg_le_lem_6 := WittSubspaceNs612.WittSubspaceNs60.matrix_linear_mem_of_mvpoly_poly_lem_128 (M := ArtinGaloisNs2082) (by positivity) hx1 hy1 (hR1 i) E
      have hdiff : q i - ub i ^ a * P i B ∈ IsSubmoduleAbsLePred p
          (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1
          (a + k) := by
        refine sub_mem (WittSubspaceNs940.matrix_linear_le_lem_914 (by linarith) (h_step_hyp_58130 i)) ?_
        exact WittSubspaceNs940.matrix_linear_le_lem_914 (le_of_eq (by ring)) (witt_subspace_mem_lem_190 (abs_mem_lem_232 (hX1 _ i) a) h_le_hyp_15198)
      have e1 : IsNatDegLePred24 i ^ E * q i - CoreArithmeticNs2530 i * P i B =
          (IsNatDegLePred24 i ^ E - (MvpolyPolyStruct30 i * CombinatoricsGraphNs460 i) ^ E) * (q i - ub i ^ a * P i B) +
            (CombinatoricsGraphNs460 i ^ E * (q i - ub i ^ a * P i B)) * MvpolyPolyStruct30 i ^ E -
              (CoreArithmeticNs2530 i - ub i ^ a * IsNatDegLePred24 i ^ E) * P i B := by ring
      have h_le_hyp_8370 : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
      rw [e1]
      refine sub_mem (add_mem ?_ ?_) ?_
      · exact WittSubspaceNs940.matrix_linear_mem_of_submodule_lem_152 le_rfl
          (by linarith) (WittSubspaceNs940.matrix_linear_mem_of_submodule_lem_18 deriv_coeff_nat_deg_le_lem_6 hdiff)
      · exact WittSubspaceNs940.matrix_linear_mem_of_submodule_lem_152 le_rfl
          (by linarith) (WittSubspaceNs940.matrix_linear_mem_of_submodule_lem_18 hrel (abs_mem_lem_232 (hX1 _ i) E))
      · exact WittSubspaceNs940.matrix_linear_mem_of_submodule_lem_152 le_rfl
          (by linarith) (WittSubspaceNs940.matrix_linear_mem_of_submodule_lem_18
              (WittSubspaceNs940.matrix_linear_mem_of_submodule_lem_42 le_rfl (h_le_hyp_668 i)) h_le_hyp_15198)
    choose B hB h_step_hyp_56102 using hrep
    have hc0 : (0 : ℝ) ≤ E + k + 1 := by positivity
    have hdiff := WittSubspaceNs612.WittSubspaceNs60.sum_prod_mem_of_mvpoly_poly_lem_10 (M := ArtinGaloisNs2082) Finset.univ (fun i => IsNatDegLePred24 i ^ E * q i)
        (fun i => CoreArithmeticNs2530 i * B i) hc0
      (fun i _ => WittSubspaceNs940.matrix_linear_le_lem_914 (by linarith)
          (witt_subspace_mem_lem_190 (abs_mem_lem_232 (hX1 _ i) E) (h_step_hyp_58130 i)))
      (fun i _ => WittSubspaceNs940.matrix_linear_le_lem_914 (by linarith) (witt_subspace_mem_lem_190 (hX1 _ i) (hB i)))
          (fun i _ => h_step_hyp_56102 i)
    rw [Finset.card_univ, Fintype.card_fin] at hdiff
    have h_prod_mem_hyp_8 : ∏ i, CoreArithmeticNs2530 i * B i ∈
        Submodule.span K {∏ i, CoreArithmeticNs2530 i} * IsSubmoduleAbsLePred p
            (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1
            (d * k) := by
      rw [Finset.prod_mul_distrib]
      refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
      have h1 := WittSubspaceNs612.WittSubspaceNs60.sum_prod_mem_lem_224 Finset.univ B (fun _ => (k : ℝ)) fun i _ => hB i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    refine WittSubspaceNs940.matrix_linear_mem_of_submodule_prime_lem_2 (j := 0) ?_ ?_ ?_
    · have h1 := WittSubspaceNs612.WittSubspaceNs60.sum_prod_mem_lem_224 Finset.univ (fun i => IsNatDegLePred24 i ^ E * q i)
          (fun _ => (E + k : ℝ))
        fun i _ =>
        WittSubspaceNs940.matrix_linear_le_lem_914 (le_of_eq (by ring)) (witt_subspace_mem_lem_190 (abs_mem_lem_232 (hX1 _ i) E) (h_step_hyp_58130 i))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact WittSubspaceNs940.matrix_linear_le_lem_914 hA1 h1
    · have h1 := WittSubspaceNs612.WittSubspaceNs60.sum_prod_mem_lem_224 Finset.univ (fun i => IsNatDegLePred24 i ^ E * q i)
        (fun _ => (γ' + E * τ (.inr (.inl 1)) : ℝ)) fun i _ =>
          WittSubspaceNs940.matrix_linear_le_lem_914 (le_of_eq
              (by ring)) (witt_subspace_mem_lem_190 (abs_mem_lem_232 (h_step_hyp_2660 _ i) E) (h_le_hyp_11008 i (hq i)))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact WittSubspaceNs940.matrix_linear_le_lem_914 h_le_hyp_8336 h1
    · intro f
      cases f
      rw [h_le_hyp_6554]
      have e2 : ∏ i, IsNatDegLePred24 i ^ E * q i =
          ∏ i, CoreArithmeticNs2530 i * B i + (∏ i, IsNatDegLePred24 i ^ E * q i - ∏ i, CoreArithmeticNs2530 i * B i) := by ring
      rw [e2]
      refine add_mem (WittSubspaceNs940.matrix_linear_mem_of_submodule_lem_152 (le_sup_left.trans le_sup_left) ?_ h_prod_mem_hyp_8)
        (WittSubspaceNs940.matrix_linear_mem_of_submodule_lem_152 (le_sup_right.trans le_sup_left) ?_ hdiff)
      · have : (d : ℝ) * k ≤ d * (E + k) := mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_828
        linarith
      · linarith
  have h_mem_hyp_3886 : ∀ i, CombinatoricsGraphNs460 i ^ E * CoreArithmeticNs2000 i ^ a' ∈
      (V i ⊔ ArtinGaloisNs2082) * IsSubmoduleAbsLePred p
          (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1 k := fun i => by
    have h1 := h_mem_hyp_1020 i _ k _ (h_step_hyp_38 i)
    simp only [map_mul, map_pow] at h1
    rw [h_step_hyp_21866, h_step_hyp_40060, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup le_rfl (h_step_hyp_9658 i)) le_rfl h1
  have h_prod_hyp_26 : ∏ i, IsNatDegLePred24 i ^ E * (CombinatoricsGraphNs460 i ^ E * CoreArithmeticNs2000 i ^ a') ∈
      (Z 1 ⊔ ArtinGaloisNs2082) * IsSubmoduleAbsLePred p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1
          (d * (k + (E * N + κ * a' + k) + E)) := by
    have hc₁ : (0 : ℝ) ≤ E * N + κ * a' + k := by positivity
    have h1 := WittSubspaceNs612.WittSubspaceNs60.prod_mem_of_submodule_lem_6 V ArtinGaloisNs2082 (Z 1) (fun i => IsNatDegLePred24 i ^ E)
        (fun i => CombinatoricsGraphNs460 i ^ E * CoreArithmeticNs2000 i ^ a')
      (c := (k : ℝ)) (c₁ := (E * N + κ * a' + k : ℝ)) (c₂ := (E : ℝ)) core_arithmetic_exists_lem_758 hc₁ h_step_hyp_4904
      (fun i => (h_le_hyp_12146 i).trans (WittSubspaceNs940.matrix_linear_le_lem_914 (by
        have := mul_nonneg h_step_hyp_4904 val_fld_4070
        have := mul_nonneg h_le_hyp_5262 h_lt_hyp_2124
        linarith)))
      (fun i => WittSubspaceNs940.matrix_linear_le_lem_914 (le_of_eq (by ring)) (abs_mem_lem_232 (hX1 _ i) E))
      h_step_hyp_36456 h_mem_hyp_3886
      (fun i => WittSubspaceNs940.matrix_linear_le_lem_914 (by linarith)
          (witt_subspace_mem_lem_190 (abs_mem_lem_232 (h_mem_hyp_3678 i) E) (abs_mem_lem_232 (h_mem_hyp_4344 i) a')))
    rw [Fintype.card_fin] at h1
    exact h1
  set g := ∏ i, IsNatDegLePred24 i ^ E * CombinatoricsGraphNs460 i ^ E with hg
  set α' := fun (i : Fin d) (j : μ) => (form i).coeff (mon j) with hα'
  set ℓ := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inr (b i, j, true))), i))
            with hℓ
  set tt := fun (b : Fin d → μ) (i : Fin d) =>
    IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inl (b i))), i)) with h_ne_hyp_304
  set polynomial_rings_eq_lem_2610 := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inr (b i, j, false))), i))
            with h_eq_hyp_9068
  set F' := fun (b : Fin d → μ) (j : ℕ) => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, CoreArithmeticNs632 i' ^ Γ i else CoreArithmeticNs2000 i ^ a'
        with hF'
  have h_step_hyp_44062 : ∀ i, CoreArithmeticNs2000 i = ∑ j, α' i j • IsPolynomialRingsExistsPred102 p
      (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
      (rename (fun s => WittSubspaceNs86.WittSubspaceRelationsNs2.injDef_80 (μ := μ) i (Sum.inl (e s)))
          (monomial (mon j) (1 : K))) :=
      fun i => by
    have h1 := congrArg
        (fun F => IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
      (rename (fun s => WittSubspaceNs86.WittSubspaceRelationsNs2.injDef_80 (μ := μ) i (Sum.inl (e s))) F))
          (WittSubspaceNs86.WittSubspaceRelationsNs2.coeff_sum_eq_of_mvpoly_poly_lem_2 mon h_step_hyp_18768 hsurj (h_step_hyp_48202 i))
    simp only [map_sum, map_smul] at h1
    exact h1
  have h_step_hyp_18426 : ∀ b i, ℓ b i - (tt b i * CoreArithmeticNs2000 i + CoreArithmeticNs632 i * polynomial_rings_eq_lem_2610 b i) ∈ ArtinGaloisNs2082 := fun b i => by
    rw [h_step_hyp_44062 i]
    simp only [hℓ, h_eq_hyp_9068]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
    exact Submodule.smul_mem _ _ (WittSubspaceNs86.WittSubspaceRelationsNs2.witt_subspace_eq_lem_1034 den num e u a E mon m
        k' schemes_curves_mem_lem_272 i (b i) j)
  have h_step_hyp_41072 : ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) = d * (E + E * N) + κ + 1 := by push_cast; ring
  have h_le_hyp_10436 : (0 : ℝ) ≤ d * (E + E * N) := by positivity
  have h_step_hyp_2352 : (1 : ℝ) ≤ ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by rw [h_step_hyp_41072]; linarith
  have h_mem_hyp_16 : g ∈ IsSubmoduleAbsLePred p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1
      ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by
    have h1 := WittSubspaceNs612.WittSubspaceNs60.sum_prod_mem_lem_224 Finset.univ (fun i => IsNatDegLePred24 i ^ E * CombinatoricsGraphNs460 i ^ E)
        (fun _ => (E + E * N : ℝ))
        fun i _ =>
      WittSubspaceNs940.matrix_linear_le_lem_914 (le_of_eq
          (by ring)) (witt_subspace_mem_lem_190 (abs_mem_lem_232 (hX1 _ i) E) (abs_mem_lem_232 (h_mem_hyp_3678 i) E))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact WittSubspaceNs940.matrix_linear_le_lem_914 (by rw [h_step_hyp_41072]; linarith) h1
  have h_step_hyp_44948 : ∀ (b : Fin d → μ) (i : Fin d) (flag : Bool), ∑ j, α' i j •
      IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K
              (X (.inr (.inr (.inr (b i, j, flag))), i)) ∈
        IsSubmoduleAbsLePred p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1
                ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) :=
    fun b i flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (WittSubspaceNs940.matrix_linear_le_lem_914 h_step_hyp_2352 (hX1 _ i))
  have h_step_hyp_9402 : ∀ (b : Fin d → μ) (j : Fin d), F' b (j + 1) ∈ IsSubmoduleAbsLePred p _ K 1 polynomialRingsDef_92 ∧
      F' b (j + 1) ∈ (Submodule.span K {(∏ i, CoreArithmeticNs632 i) ^ Γ j} ⊔ ArtinGaloisNs2082 ⊔ Submodule.span K {F' b j}) *
        IsSubmoduleAbsLePred p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1 polynomialRingsDef_92 :=
    fun b => hD p K (WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d) (m + 1) ArtinGaloisNs2082 g CoreArithmeticNs2000 (ℓ b) (tt b) CoreArithmeticNs632
        (polynomial_rings_eq_lem_2610 b) h_mem_hyp_16 fun i =>
      ⟨WittSubspaceNs940.matrix_linear_le_lem_914 (by rw [h_step_hyp_41072]; linarith) (h_mem_hyp_4344 i), h_step_hyp_44948 b i true,
        WittSubspaceNs940.matrix_linear_le_lem_914 h_step_hyp_2352 (hX1 _ i), WittSubspaceNs940.matrix_linear_le_lem_914 h_step_hyp_2352 (hX1 _ i),
            h_step_hyp_44948 b i false, h_step_hyp_18426 b i⟩
  have h_mem_hyp_3232 : g ∈ IsSubmoduleAbsLePred p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K τ'
      (d * (E * t + E * (t * N))) := by
    have h1 := WittSubspaceNs612.WittSubspaceNs60.sum_prod_mem_lem_224 Finset.univ (fun i => IsNatDegLePred24 i ^ E * CombinatoricsGraphNs460 i ^ E)
      (fun _ => (E * t + E * (t * N) : ℝ)) fun i _ =>
        witt_subspace_mem_lem_190 (WittSubspaceNs940.matrix_linear_le_lem_914 (mul_le_mul_of_nonneg_left (hτ _).2 h_step_hyp_4904) (abs_mem_lem_232
            (h_step_hyp_2660 _ i) E))
          (abs_mem_lem_232 (h_mem_hyp_3052 i) E)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  have h_step_hyp_26058 : ∀ (b : Fin d → μ) (j : ℕ), j < d →
      F' b (j + 1) ∈ IsSubmoduleAbsLePred p
          (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K τ' (γ (j + 1)) := by
    intro b j h_lt_hyp_170
    have core_arithmetic_eq_lem_3242 : 1 ≤ d := by omega
    set Af : ℕ → ℝ := fun i => ((a' + Γ i : ℕ) : ℝ) * s + ((d - 1 : ℕ) : ℝ) *
        ((Γ i : ℝ) * τ (.inr (.inl 3)))
      with h_step_hyp_352
    set CoreArithmeticNs966 : ℝ := (a' : ℝ) * (t * κ) with h_compact_hyp_6
    have val_fld_5594 : 0 ≤ CoreArithmeticNs966 := by positivity
    have hfac : ∀ i : Fin d,
        (if (i : ℕ) < j + 1 then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, CoreArithmeticNs632 i' ^ Γ i
        else CoreArithmeticNs2000 i ^ a') ∈ IsSubmoduleAbsLePred p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K τ'
          (if (i : ℕ) < j + 1 then Af i else CoreArithmeticNs966) := by
      intro i
      by_cases hi : (i : ℕ) < j + 1
      · rw [ite_eq_left hi, ite_eq_left hi]
        have h_mem_hyp_604 : ℓ b i ∈ IsSubmoduleAbsLePred p
            (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K τ' s :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
              (WittSubspaceNs940.matrix_linear_le_lem_914 (polynomial_rings_eq_of_mvpoly_poly_lem_560 (b i) j) (h_step_hyp_2660 _ i))
        have h1 := WittSubspaceNs612.WittSubspaceNs60.sum_prod_mem_lem_224 (Finset.univ.erase i) (fun i' => CoreArithmeticNs632 i' ^ Γ i)
          (fun _ => (Γ i : ℝ) * τ (.inr (.inl 3))) fun i' _ => abs_mem_lem_232 (h_step_hyp_2660 _ i') (Γ i)
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin,
          nsmul_eq_mul] at h1
        exact witt_subspace_mem_lem_190 (abs_mem_lem_232 h_mem_hyp_604 (a' + Γ i)) h1
      · rw [ite_eq_right hi, ite_eq_right hi]
        exact abs_mem_lem_232 (h_mem_hyp_4342 i) a'
    have mvpoly_poly_tot_deg_le_lem_206 := WittSubspaceNs612.WittSubspaceNs60.sum_prod_mem_lem_224 Finset.univ _
        (fun i : Fin d => if (i : ℕ) < j + 1 then Af i else CoreArithmeticNs966)
      fun i _ => hfac i
    have hsum : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else CoreArithmeticNs966) ≤
        ∑ i ∈ Finset.range (j + 1), Af i + d * CoreArithmeticNs966 := by
      have h1 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else CoreArithmeticNs966) ≤
          ∑ i : Fin d, ((if (i : ℕ) < j + 1 then Af i else 0) + CoreArithmeticNs966) :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> linarith
      have h2 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else 0) =
          ∑ i ∈ Finset.range (j + 1), Af i := by
        rw [Fin.sum_univ_eq_sum_range (fun i => if i < j + 1 then Af i else 0) d,
          ← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      rw [Finset.sum_add_distrib, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h1
      exact h1
    have h_sum_mem_hyp_72 : ∑ i ∈ Finset.range (j + 1), Af i = ∑ i ∈ Finset.range (j + 1),
        (((a' : ℝ) + (Γ i : ℝ)) * s + (Γ i : ℝ) * ((d : ℝ) - 1) * τ (.inr (.inl 3))) :=
      Finset.sum_congr rfl fun i _ => by
        simp only [h_step_hyp_352]
        push_cast [Nat.cast_sub core_arithmetic_eq_lem_3242]
        ring
    have h_eq_hyp_5256 := hγ j h_lt_hyp_170
    push_cast at h_eq_hyp_5256
    have h_mvpoly_poly_hyp_58 : (d : ℝ) * CoreArithmeticNs966 = d * a' * t * κ := by rw [h_compact_hyp_6]; ring
    refine WittSubspaceNs940.matrix_linear_le_lem_914 ?_ (witt_subspace_mem_lem_190 h_mem_hyp_3232 mvpoly_poly_tot_deg_le_lem_206)
    linarith [hsum, h_sum_mem_hyp_72, h_eq_hyp_5256, h_mvpoly_poly_hyp_58]
  have card_le_lem_1152 : ∀ (b : Fin d → μ) (j : ℕ), j ≤ d →
      F' b j ∈ (Z (j + 1) ⊔ ArtinGaloisNs2082) * IsSubmoduleAbsLePred p
          (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1
        (d * (k + (E * N + κ * a' + k) + E)) ∧ (1 ≤ j → F' b j ∈ Z (j + 1)) := by
    intro b j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, fun h => absurd h (by norm_num)⟩
      have e0 : F' b 0 = ∏ i, IsNatDegLePred24 i ^ E * (CombinatoricsGraphNs460 i ^ E * CoreArithmeticNs2000 i ^ a') := by
        simp only [hF', hg, Nat.not_lt_zero, ↓reduceIte]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by ring
      rw [e0]
      exact h_prod_hyp_26
    | succ j ih =>
      intro hj
      have h_lt_hyp_170 : j < d := hj
      have ih1 := (ih h_lt_hyp_170.le).1
      obtain ⟨IsPolyCoeffNatDegLePred6, h_mem_hyp_2074⟩ := h_step_hyp_9402 b ⟨j, h_lt_hyp_170⟩
      have hle : (Submodule.span K {(∏ i, CoreArithmeticNs632 i) ^ Γ j} ⊔ ArtinGaloisNs2082 ⊔ Submodule.span K {F' b j}) *
            IsSubmoduleAbsLePred p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1 polynomialRingsDef_92 ≤
          (Submodule.span K {(∏ i, CoreArithmeticNs632 i) ^ Γ j} ⊔ ArtinGaloisNs2082 ⊔ Z (j + 1)) *
            IsSubmoduleAbsLePred p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K 1 k' := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        refine sup_le (sup_le ?_ ?_) ?_
        · exact mul_le_mul' (le_sup_left.trans le_sup_left) (WittSubspaceNs940.matrix_linear_le_lem_914 h_le_hyp_5516)
        · exact mul_le_mul' (le_sup_right.trans le_sup_left) (WittSubspaceNs940.matrix_linear_le_lem_914 h_le_hyp_5516)
        · exact (WittSubspaceNs612.WittSubspaceNs60.submodule_le_lem_120 ih1).trans
            (mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                (WittSubspaceNs940.matrix_linear_le_lem_914 val_fld_2980))
      have hmem : F' b (j + 1) ∈ Z (j + 1 + 1) := by
        refine WittSubspaceNs940.matrix_linear_mem_of_submodule_prime_lem_2 (j := j + 1) (WittSubspaceNs940.matrix_linear_le_lem_914 h_le_hyp_5516 IsPolyCoeffNatDegLePred6)
            (h_step_hyp_26058 b j h_lt_hyp_170) ?_
        intro f
        cases f
        rw [hUs j]
        exact hle h_mem_hyp_2074
      exact ⟨WittSubspaceNs940.matrix_linear_mem_of_submodule_lem_42 hs₀ (Submodule.mem_sup_left hmem), fun _ => hmem⟩
  have h_step_hyp_41838 : ∀ l, ev K (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) x
      (IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ × Fin d => m + 1) K (X l)) =
          (x l).coeff 0 ^ p ^ m :=
      fun l => by
    rw [WittSubspaceNs86.WittSubspaceRelationsNs2.coeff_eq_of_mvpoly_poly_lem_286, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  rcases Nat.eq_zero_or_pos d with core_arithmetic_exists_lem_828 | core_arithmetic_eq_lem_3242
  · subst core_arithmetic_exists_lem_828
    exfalso
    have h1 := hx' 1 (WittSubspaceNs940.matrix_linear_mem_of_submodule_prime_lem_2 (j := 0) (WittSubspaceNs940.matrix_linear_mem_lem_1504
        (Nat.cast_nonneg _))
      (WittSubspaceNs940.matrix_linear_mem_lem_1504 (by simpa using h_le_hyp_8336)) fun f => by
        cases f
        rw [h_le_hyp_6554, Finset.univ_eq_empty, Finset.prod_empty]
        have h2 : (1 : CoreArithmeticNs16 K _) ∈ (Submodule.span K {1} ⊔ ⊥ ⊔ ArtinGaloisNs2082) * IsSubmoduleAbsLePred p _ K 1 (k' : ℝ) :=
          WittSubspaceNs940.submodule_mem_lem_230 ⊥ ArtinGaloisNs2082 (WittSubspaceNs940.matrix_linear_mem_lem_1504 (Nat.cast_nonneg _))
        rw [sup_bot_eq] at h2
        exact WittSubspaceNs940.matrix_linear_mem_of_submodule_lem_152 le_sup_left le_rfl h2)
    rw [map_one] at h1
    exact one_ne_zero h1
  by_contra hcon
  push Not at hcon
  have hnz : ∀ i, (x (.inr (.inl 1), i)).coeff 0 ≠ 0 ∧
      (eval (fun l => x (.inl (.inl l), i)) (den i)).coeff 0 ≠ 0 ∧
      (x (.inr (.inl 3), i)).coeff 0 ≠ 0 ∧
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ≠ 0 := by
    intro i
    have h := hcon i
    have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := K))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i))).symm
    rw [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ← diff_det_eq_of_matrix_lem_6]
      at h
    simp only [ne_eq, mul_eq_zero, not_or] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hα0 : ∀ i, (fun j => α' i j) ≠ 0 := by
    intro i h0
    apply h_sum_hyp_288 i
    rw [WittSubspaceNs86.WittSubspaceRelationsNs2.coeff_sum_eq_of_mvpoly_poly_lem_2 mon h_step_hyp_18768 hsurj (h_step_hyp_48202 i)]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show (form i).coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have artin_galois_le_lem_3434 : ∀ i, ∃ b,
      ∑ j, α' i j * (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m ≠ 0 := by
    intro i
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    have h_step_hyp_1626 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun j => α' i j, hα0 i, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← core_arithmetic_eq_lem_7230 b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h_coeff_sum_eq_hyp_2 := RingHom.map_det (iterateFrobenius K p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0)
    have h1 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, h_coeff_sum_eq_hyp_2]
      exact h_step_hyp_1626
    exact (hnz i).2.2.2 ((pow_eq_zero_iff hp0).1 h1)
  choose b hb using artin_galois_le_lem_3434
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := hx' _ ((card_le_lem_1152 b d le_rfl).2 core_arithmetic_eq_lem_3242)
  have IsArtinGaloisLtPred82 : F' b d = g * ∏ i : Fin d,
      (ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, CoreArithmeticNs632 i' ^ Γ i) := by
    simp only [hF']
    exact congrArg (g * ·) (Finset.prod_congr rfl fun i _ => ite_eq_left i.isLt)
  rw [IsArtinGaloisLtPred82, hg, map_mul, map_prod, map_prod] at matrix_linear_eq_of_mvpoly_poly_lem_12
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_) matrix_linear_eq_of_mvpoly_poly_lem_12
  · rw [map_mul, map_pow, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)
    · simp only [h_eq_hyp_696]
      rw [h_step_hyp_41838]
      exact pow_ne_zero _ (hnz i).1
    · simp only [h_step_hyp_28116]
      rw [WittSubspaceNs86.WittSubspaceRelationsNs2.coeff_eq_of_mvpoly_poly_lem_286, eval_rename]
      have h2 := pow_ne_zero (p ^ m) (hnz i).2.1
      rw [WittSubspaceNs86.WittSubspaceRelationsNs2.coeff_eq_of_witt_mvpoly_lem_12] at h2
      exact h2
  · rw [map_mul, map_pow, map_prod]
    refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.2 fun i' _ => ?_)
    · simp only [hℓ]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, h_step_hyp_41838]
      exact hb i
    · rw [map_pow]
      refine pow_ne_zero _ ?_
      simp only [h_step_hyp_44912]
      rw [h_step_hyp_41838]
      exact pow_ne_zero _ (hnz i').2.2.1

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs246
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 PolynomialRingsNs1930.PolynomialRingsNs246

theorem CombinatoricsGraphNs718.artin_galois_eq_lem_3990 : MatrixLinearNs1300 WittSubspaceNs86.IsMvpolyPolyPrimeExistsPred60 := fun _ _ _ h =>
  artin_galois_prop_lem_2536 (matrix_linear_le_lem_1760 h) (matrix_linear_le_lem_144 h)

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
