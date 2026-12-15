import Proofs.WittSubspace.WittSubspaceNs138RationalMvpolyPoly66
import Proofs.WittSubspace.WittSubspaceNs60HelpersWittSubspaceMem
import Proofs.WittSubspace.WittSubspaceNs60HomogenizePrimeCoeffLt
import Proofs.WittSubspace.WittSubspaceNs972NormLeSum

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

private theorem witt_mvpoly_poly_lt_lem_2 : WittSubspaceNs940.IsWittMvpolyPolyEqPred := WittSubspaceNs972.core_arithmetic_eq_lem_14920

private theorem witt_subspace_prop_of_witt_mvpoly_lem_46 (core_arithmetic_eq_lem_14920 : WittSubspaceNs940.IsWittMvpolyPolyEqPred) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b
    : ℕ)
    (hb : b = a * (N + κ + 2 * k + 1) + 1) (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K]
    [CharP K p] [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ) (hden : den.totalDegree ≤ N)
    (hnum : ∀ l, (num l).totalDegree ≤ N) (h_step_hyp_40868 : WittSubspaceNs940.coeffDef_18 p K n (β := β) den ≠ 0)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (sumDef_588 : WittSubspaceNs612.WittSubspaceNs60.IsAbelianHeightsExistsPred40 p K n den num e u τ γ κ k) :
    WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs468 p K n den num e u τ (a * γ + t₀ * (((n * N + N + 1) * 1 : ℕ) : ℝ)) a a κ
      (n * (b - 1) + n + a) (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  classical
  obtain ⟨m, P, R, A, h, hPR, infPlaceFinPlaceDiscrDef, hhom, hY⟩ := sumDef_588
  obtain ⟨h_step_hyp_1168, -, -, h_step_hyp_21922, -⟩ := core_arithmetic_eq_lem_14920 p K n
  obtain ⟨T, h_step_hyp_29252, val_fld_5822, h_deg_eq_hyp_8, h_step_hyp_5728⟩ := h_step_hyp_1168 α β den num N 1 hn one_pos hden hnum h_step_hyp_40868
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := WittSubspaceNs940.coeffDef_18 p K n (β := β) den with h_step_hyp_8568
  set H : WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β) := IsPolynomialRingsExistsPred102 p _ K (rename
      (fun s => Sum.inl (e s)) h) with h_step_hyp_47006
  set coreArithmeticDef_2134 : WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β) := WittSubspaceNs940.coeffDef_4 p K n (β := β) u with
      hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have matrix_linear_le_lem_796 : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
      fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 N := WittSubspaceNs612.WittSubspaceNs60.artin_galois_prop_of_witt_mvpoly_lem_20 hn hden
  have hH : H ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
      (hhom.rename_isHomogeneous (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact supp_iff_lem_50.2 fun c hc => le_of_eq (supp_iff_lem_32.1 h1 c hc)
  have h_mem_hyp_408 : coreArithmeticDef_2134 ∈ IsSubmoduleAbsLePred p
      (fun _ : α ⊕ β => n) K 1 1 := WittSubspaceNs612.WittSubspaceNs60.artin_galois_ne_zero_lem_418 hn (Sum.inl u : α ⊕ β)
  have h_step_hyp_54104 : ∀ x : WittSubspaceNs940.WittMvpolyPolyStruct12 K n α, x ∈ IsSubmoduleAbsLePred p _ K 1 (a * k) →
      WittSubspaceNs940.matrixLinearDef_40 p K n Sum.inl x ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (h_step_hyp_21922 Sum.inl Sum.inl_injective).1 1 _ x hx
  have h_mem_hyp_2734 : ∀ x : WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β), x ∈ IsSubmoduleAbsLePred p _ K 1 (a * k) → T x ∈ IsSubmoduleAbsLePred p _ K 1
      k' := fun x hx =>
    WittSubspaceNs612.WittSubspaceNs60.witt_subspace_mem_lem_182 (h_deg_eq_hyp_8 1 1 _ x zero_le_one matrix_linear_le_lem_796 hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β)) :=
      Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have h_step_hyp_10362 : ∀ c : ℕ, WittSubspaceNs940.submoduleDef_168 p K n ((1 : ℕ) : ℝ) c (WittSubspaceNs940.wittSubspaceDef_40 p K n
      den num) =
      submoduleAbsDef_20 p K n c (WittSubspaceNs940.wittSubspaceDef_40 p K n den num) :=
    fun c => by simp only [WittSubspaceNs940.submoduleDef_168, submoduleAbsDef_20, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, infPlaceFinPlaceDiscrDef, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_mem_hyp_2734 _ (WittSubspaceNs612.WittSubspaceNs60.prod_mem_lem_110 _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_deg_eq_hyp_8 τ t₀ _ _ ht₀ hτ (WittSubspaceNs612.WittSubspaceNs60.prod_mem_lem_110 _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - coreArithmeticDef_2134 ^ a * B) ∈
          submoduleAbsDef_20 p K n k' (WittSubspaceNs940.wittSubspaceDef_40 p K n den num) * IsSubmoduleAbsLePred p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), h_mem_hyp_2734 _ (WittSubspaceNs612.WittSubspaceNs60.prod_mem_lem_110 _
          fun j => (hPR (f j)).2.2.1), ?_⟩
      have h_mem_hyp_1406 := WittSubspaceNs612.WittSubspaceNs60.prod_prop_of_witt_mvpoly_lem (den := den) (num := num) (fun j => P (f j))
          (fun j => R (f j)) coreArithmeticDef_2134
        fun j => (hPR (f j)).2.2.2.2
      have IsPolyCoeffNatDegLePred6 : ∏ j, P (f j) - coreArithmeticDef_2134 ^ a * ∏ j, R (f j) ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (WittSubspaceNs612.WittSubspaceNs60.witt_subspace_mem_lem_182 (WittSubspaceNs612.WittSubspaceNs60.prod_mem_lem_110 _
            fun j => (hPR (f j)).2.1) ?_)
          (WittSubspaceNs612.WittSubspaceNs60.witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_mem_hyp_408 a)
              (WittSubspaceNs612.WittSubspaceNs60.prod_mem_lem_110 _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := h_step_hyp_5728 b _ hb1 IsPolyCoeffNatDegLePred6 h_mem_hyp_1406
      rw [h_step_hyp_10362] at hT
      have h_mem_hyp_672 : T (∏ j, P (f j) - coreArithmeticDef_2134 ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - coreArithmeticDef_2134 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, WittSubspaceNs612.WittSubspaceNs60.artin_galois_prop_lem_2182, ← map_pow, h_step_hyp_29252]
      rw [h_mem_hyp_672] at hT
      have hmul := WittSubspaceNs612.WittSubspaceNs60.matrix_linear_mem_of_submodule_lem_122 hT (abs_mem_lem_232 hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - coreArithmeticDef_2134 ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - coreArithmeticDef_2134 ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine WittSubspaceNs612.WittSubspaceNs60.artin_galois_le_lem_1672 _ (by rw [hk']; omega) ?_ hmul
      have h1 : b + n * N * b + (a + n) * N ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact gen f
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨B₁, hB₁, h₁⟩ := hx
      obtain ⟨B₂, hB₂, h₂⟩ := hy
      refine ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (x + y - coreArithmeticDef_2134 ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - coreArithmeticDef_2134 ^ a * B₁) + D ^ (n * (b - 1) + n + a) *
              (y - coreArithmeticDef_2134 ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - coreArithmeticDef_2134 ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - coreArithmeticDef_2134 ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β) := ∑ i, WittSubspaceNs940.matrixLinearDef_40 p K n Sum.inl (A i) * P i
      with h_step_hyp_54166
    have h_step_hyp_52078 : Y ^ a = ∑ f : Fin a → Fin m, WittSubspaceNs940.matrixLinearDef_40 p K n Sum.inl (∏ j, A (f j)) * ∏ j, P
        (f j) := by
      rw [h_step_hyp_54166, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => WittSubspaceNs940.matrixLinearDef_40 p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have h_mem_hyp_1406 : WittSubspaceNs940.SubmoduleCoeffStruct4 p K n den num ((D * H) ^ a - Y ^ a) :=
        WittSubspaceNs612.WittSubspaceNs60.artin_galois_prop_of_witt_mvpoly_lem_8 a hY
    have h_log_le_hyp_598 : Y ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => witt_subspace_mem_lem_190
          ((h_step_hyp_21922 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have IsPolyCoeffNatDegLePred6 : (D * H) ^ a - Y ^ a ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (WittSubspaceNs612.WittSubspaceNs60.witt_subspace_mem_lem_182 (abs_mem_lem_232 (witt_subspace_mem_lem_190 hD hH) a) ?_)
          (WittSubspaceNs612.WittSubspaceNs60.witt_subspace_mem_lem_182 (abs_mem_lem_232 h_log_le_hyp_598 a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := h_step_hyp_5728 b _ hb1 IsPolyCoeffNatDegLePred6 h_mem_hyp_1406
    rw [h_step_hyp_10362] at hT
    have h_le_hyp_12488 : (D * H) ^ a = WittSubspaceNs940.matrixLinearDef_40 p K n Sum.inl
        (((WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * IsPolynomialRingsExistsPred102 p _ K
            (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (h_step_hyp_21922 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
          ← WittSubspaceNs612.WittSubspaceNs60.artin_galois_prop_of_witt_mvpoly_lem_14]
      rfl
    have h_step_hyp_53968 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), h_le_hyp_12488, h_step_hyp_29252, val_fld_5822, ← h_le_hyp_12488]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m,
        WittSubspaceNs940.matrixLinearDef_40 p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [h_step_hyp_52078, map_sum]
      exact Finset.sum_congr rfl fun f _ => h_step_hyp_29252 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) *
              (D ^ (n * (b - 1)) * WittSubspaceNs940.matrixLinearDef_40 p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, h_step_hyp_53968, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) *
          (WittSubspaceNs940.matrixLinearDef_40 p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) = ∑ f : Fin a → Fin
              m,
              T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * WittSubspaceNs940.matrixLinearDef_40 p K n Sum.inl (∏ j, A (f
                  j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        submoduleAbsDef_20 p K n k' (WittSubspaceNs940.wittSubspaceDef_40 p K n den num) * IsSubmoduleAbsLePred p _ K 1 k' ≤
        (𝒳 ⊔ submoduleAbsDef_20 p K n k' (WittSubspaceNs940.wittSubspaceDef_40 p K n den num)) * _) ?_
      refine WittSubspaceNs612.WittSubspaceNs60.artin_galois_le_lem_1672 _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine WittSubspaceNs612.WittSubspaceNs60.witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 hD _)
          (h_step_hyp_54104 _ (WittSubspaceNs612.WittSubspaceNs60.prod_mem_lem_110 _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith

private theorem witt_subspace_le_lem_356 {A : ℕ} {G G' : ℕ → ℕ} (hG : CoreArithmeticNs24 A G G') (x : ℕ) :
    (A + x + 2) ^ 9 ≤ G' x := by
  have h_le_hyp_5482 : ∀ y, (A + y + 2) ^ (A + 10) ^ 2 ≤ G y := hG.1.2
  have hpos : (A + 10) ^ 2 ≠ 0 := by positivity
  have coreArithmeticDef_2274 : id ≤ G := fun y =>
    (Nat.le_add_left y A).trans ((Nat.le_succ _).trans ((Nat.le_succ _).trans
      ((Nat.le_self_pow hpos _).trans (h_le_hyp_5482 y))))
  have h_dvd_hyp_98 : x ≤ G^[8] x := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 8 x
  have h_eq_hyp_32 : G x ≤ G^[9] x := by
    rw [Function.iterate_succ_apply']
    exact hG.1.1 h_dvd_hyp_98
  have matrix_linear_eq_lem_5150 : 9 ≤ (A + 10) ^ 2 :=
    (by norm_num : 9 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (Nat.le_add_left 10 A) 2)
  calc (A + x + 2) ^ 9 ≤ (A + x + 2) ^ (A + 10) ^ 2 := Nat.pow_le_pow_right (by omega) matrix_linear_eq_lem_5150
    _ ≤ G x := h_le_hyp_5482 x
    _ ≤ G^[9] x := h_eq_hyp_32
    _ ≤ G' x := hG.2 x

private theorem witt_subspace_le_lem_972 {S : ℕ} (hS : 2 ≤ S) :
    4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 ≤ S ^ 9 := by
  have h1 : 1 ≤ S := by omega
  have h2 : S ≤ S ^ 2 := by nlinarith
  have h3 : S ^ 2 ≤ S ^ 3 := by nlinarith
  have h4 : S ^ 3 ≤ S ^ 4 := by nlinarith
  have h5 : 32 ≤ S ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ S ^ 5 := Nat.pow_le_pow_left hS 5
  have h_eq_hyp_32 : S ^ 9 = S ^ 4 * S ^ 5 := by ring
  have h_eq_hyp_1048 : 1 ≤ S ^ 4 := by nlinarith
  rw [h_eq_hyp_32]
  nlinarith

theorem CombinatoricsGraphNs718.witt_subspace_le_lem_522 : MatrixLinearNs1300 WittSubspaceNs86.IsWittMvpolyPolyExistsPred24 := by
  intro A G G' hG n N hn
  refine ⟨(n * N + N + 1) * 1, ?_, fun k κ a => ?_⟩
  · refine le_trans ?_ (witt_subspace_le_lem_356 hG (n + N))
    have hS : 2 ≤ A + (n + N) + 2 := by omega
    have hq := witt_subspace_le_lem_972 hS
    have hn' : n ≤ A + (n + N) + 2 := by omega
    have hN' : N ≤ A + (n + N) + 2 := by omega
    have hm : n * N ≤ (A + (n + N) + 2) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hn' hN'
    nlinarith
  refine ⟨n * (a * (N + κ + 2 * k + 1) + 1 - 1) + n + a,
    (a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N + a * k +
      (n * N + N + 1) * 1, ?_, fun p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum h_step_hyp_40868 hτ sumDef_588 =>
      witt_subspace_prop_of_witt_mvpoly_lem_46 witt_mvpoly_poly_lt_lem_2 N hn k κ a _ rfl p K α β σ den num e u τ γ t₀ hden hnum
        h_step_hyp_40868 hτ sumDef_588⟩
  refine le_trans ?_ (witt_subspace_le_lem_356 hG (n + N + k + κ + a))
  set S := A + (n + N + k + κ + a) + 2 with h_step_hyp_43226
  have hS : 2 ≤ S := by omega
  have hnS : n ≤ S := by omega
  have h_le_hyp_12420 : N ≤ S := by omega
  have h_step_hyp_19120 : k ≤ S := by omega
  have h_step_hyp_47196 : κ ≤ S := by omega
  have haS : a ≤ S := by omega
  rw [Nat.add_sub_cancel]
  calc n * (a * (N + κ + 2 * k + 1)) + n + a +
        ((a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N +
          a * k + (n * N + N + 1) * 1)
      ≤ S * (S * (S + S + 2 * S + 1)) + S + S +
        ((S * (S + S + 2 * S + 1) + 1) + S * S * (S * (S + S + 2 * S + 1) + 1) + (S + S) * S +
          S * S + (S * S + S + 1) * 1) := by gcongr
    _ = 4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 := by ring
    _ ≤ S ^ 9 := witt_subspace_le_lem_972 hS

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
