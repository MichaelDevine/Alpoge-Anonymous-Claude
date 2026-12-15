module
public import Proofs.WittSubspace.PolynomialRingsNs52PolynomialRingsNs1084
public import Proofs.ArtinGalois.WittSubspaceNs60WittSubspaceMem

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60

namespace WittSubspaceNs818
open Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204

theorem abelian_heights_le_lem_8 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : x ≤ G x := by
  have h1 : x + 2 ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 x
  omega

theorem core_arithmetic_le_lem_262 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (j x : ℕ) : x ≤ G^[j] x := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact (abelian_heights_le_lem_8 hG x).trans (ih _)

theorem witt_subspace_le_lem_346 {G G' : ℕ → ℕ} (hL : Lift G G') (x : ℕ) : x ≤ G x ∧ (G x + 2) ^ 6 ≤ G' x := by
  refine ⟨abelian_heights_le_lem_8 hL.1 x, ?_⟩
  set y := G x with hy
  have h4 : 4 ≤ y := by
    have h1 : 2 ^ 2 ≤ (x + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hL.1.2 x
    omega
  have core_arithmetic_eq_lem_23628 : (y + 2) ^ 6 ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_hyp_53004 : G^[99] x = G^[97] (G^[2] x) := by rw [← Function.iterate_add_apply]
  have h2 : G^[2] x = G y := rfl
  calc (y + 2) ^ 6 ≤ G y := core_arithmetic_eq_lem_23628.trans (hL.1.2 y)
    _ ≤ G^[99] x := by rw [h_step_hyp_53004, h2]; exact core_arithmetic_le_lem_262 hL.1 _ _
    _ ≤ G' x := hL.2 x

theorem witt_mvpoly_poly_le_lem_6 (core_arithmetic_eq_lem_14920 : PolynomialRingsNs54) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b : ℕ) (hb : b = a * (N + κ + 2 * k + 1) + 1) :
    ∀ (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α)
    (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N → (∀ l, (num l).totalDegree ≤ N) →
    coeffDef_64 p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → AbelianHeightsStateNs p K n den num e u τ γ κ k →
    WittSubspaceNs468 p K n den num e u τ (a * γ + t₀ * ((n * N + N + 1) * 1 : ℕ)) a a κ (n * (b - 1) + n + a)
      (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum h_step_hyp_40868 hτ sumDef_588
  classical
  obtain ⟨m, P, R, A, h, hPR, infPlaceFinPlaceDiscrDef, hhom, hY⟩ := sumDef_588
  obtain ⟨h_step_hyp_1168, -, -, h_step_hyp_21922, -⟩ := core_arithmetic_eq_lem_14920 p K n
  obtain ⟨T, h_step_hyp_29252, val_fld_5822, h_deg_eq_hyp_8, h_step_hyp_5728⟩ := h_step_hyp_1168 α β den num N 1 hn one_pos hden hnum h_step_hyp_40868
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := coeffDef_64 p K n (β := β) den with h_step_hyp_8568
  set H : MatrixLinearNs166 K n (α ⊕ β) := IsPolynomialRingsExistsPred102 p _ K (rename (fun s => Sum.inl (e s)) h) with h_step_hyp_47006
  set coreArithmeticDef_2134 : MatrixLinearNs166 K n (α ⊕ β) := coeffDef_60 p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have matrix_linear_le_lem_796 : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 N := artin_galois_prop_of_witt_mvpoly_lem_20 hn hden
  have hH : H ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn) (hhom.rename_isHomogeneous
      (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact supp_iff_lem_50.2 fun c hc => le_of_eq (supp_iff_lem_32.1 h1 c hc)
  have h_mem_hyp_408 : coreArithmeticDef_2134 ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 1 := artin_galois_ne_zero_lem_418 hn (Sum.inl u : α ⊕ β)
  have h_step_hyp_54104 : ∀ x : MatrixLinearNs166 K n α, x ∈ IsSubmoduleAbsLePred p _ K 1 (a * k) →
      pull p K n Sum.inl x ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (h_step_hyp_21922 Sum.inl Sum.inl_injective).1 1 _ x hx
  have h_mem_hyp_2734 : ∀ x : MatrixLinearNs166 K n (α ⊕ β), x ∈ IsSubmoduleAbsLePred p _ K 1 (a * k) → T x ∈ IsSubmoduleAbsLePred p _ K 1 k' := fun x hx =>
    witt_subspace_mem_lem_182 (h_deg_eq_hyp_8 1 1 _ x zero_le_one matrix_linear_le_lem_796 hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (MatrixLinearNs166 K n (α ⊕ β)) := Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have h_step_hyp_10362 : ∀ c : ℕ, IsConvexMeasureLePred100 p K n ((1 : ℕ) : ℝ) c (rel p K n den num) = submoduleAbsDef_20 p K n c (rel p K n den num) :=
    fun c => by simp only [IsConvexMeasureLePred100, submoduleAbsDef_20, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, infPlaceFinPlaceDiscrDef, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_mem_hyp_2734 _ (prod_mem_lem_110 _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_deg_eq_hyp_8 τ t₀ _ _ ht₀ hτ (prod_mem_lem_110 _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - coreArithmeticDef_2134 ^ a * B) ∈
          submoduleAbsDef_20 p K n k' (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), h_mem_hyp_2734 _ (prod_mem_lem_110 _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have h_mem_hyp_1406 := prod_prop_of_witt_mvpoly_lem (den := den) (num := num) (fun j => P (f j)) (fun j => R (f j)) coreArithmeticDef_2134
        fun j => (hPR (f j)).2.2.2.2
      have IsPolyCoeffNatDegLePred6 : ∏ j, P (f j) - coreArithmeticDef_2134 ^ a * ∏ j, R (f j) ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (witt_subspace_mem_lem_182 (prod_mem_lem_110 _ fun j => (hPR (f j)).2.1) ?_)
          (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_mem_hyp_408 a) (prod_mem_lem_110 _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := h_step_hyp_5728 b _ hb1 IsPolyCoeffNatDegLePred6 h_mem_hyp_1406
      rw [h_step_hyp_10362] at hT
      have h_mem_hyp_672 : T (∏ j, P (f j) - coreArithmeticDef_2134 ^ a * ∏ j, R (f j)) = T (∏ j, P (f j)) - coreArithmeticDef_2134 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, artin_galois_prop_lem_2182, ← map_pow, h_step_hyp_29252]
      rw [h_mem_hyp_672] at hT
      have hmul := matrix_linear_mem_of_submodule_lem_122 hT (abs_mem_lem_232 hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - coreArithmeticDef_2134 ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - coreArithmeticDef_2134 ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine artin_galois_le_lem_1672 _ (by rw [hk']; omega) ?_ hmul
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
          D ^ (n * (b - 1) + n + a) * (x - coreArithmeticDef_2134 ^ a * B₁) + D ^ (n * (b - 1) + n + a) * (y - coreArithmeticDef_2134 ^ a * B₂) := by ring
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
  · set Y : MatrixLinearNs166 K n (α ⊕ β) := ∑ i, pull p K n Sum.inl (A i) * P i with h_step_hyp_54166
    have h_step_hyp_52078 : Y ^ a = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [h_step_hyp_54166, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => pull p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have h_mem_hyp_1406 : IsMvpolyPolyNeZeroPred8 p K n den num ((D * H) ^ a - Y ^ a) := artin_galois_prop_of_witt_mvpoly_lem_8 a hY
    have h_log_le_hyp_598 : Y ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => witt_subspace_mem_lem_190 ((h_step_hyp_21922 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have IsPolyCoeffNatDegLePred6 : (D * H) ^ a - Y ^ a ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (witt_subspace_mem_lem_182 (abs_mem_lem_232 (witt_subspace_mem_lem_190 hD hH) a) ?_) (witt_subspace_mem_lem_182 (abs_mem_lem_232 h_log_le_hyp_598 a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := h_step_hyp_5728 b _ hb1 IsPolyCoeffNatDegLePred6 h_mem_hyp_1406
    rw [h_step_hyp_10362] at hT
    have h_le_hyp_12488 : (D * H) ^ a = pull p K n Sum.inl
        (((wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * IsPolynomialRingsExistsPred102 p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (h_step_hyp_21922 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename, ← artin_galois_prop_of_witt_mvpoly_lem_14]
      rfl
    have h_step_hyp_53968 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), h_le_hyp_12488, h_step_hyp_29252, val_fld_5822, ← h_le_hyp_12488]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [h_step_hyp_52078, map_sum]
      exact Finset.sum_congr rfl fun f _ => h_step_hyp_29252 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, h_step_hyp_53968, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) * (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        submoduleAbsDef_20 p K n k' (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1 k' ≤ (𝒳 ⊔ submoduleAbsDef_20 p K n k' (rel p K n den num)) * _) ?_
      refine artin_galois_le_lem_1672 _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 hD _) (h_step_hyp_54104 _ (prod_mem_lem_110 _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith


theorem core_arithmetic_le_lem_6780 {G G' : ℕ → ℕ} (hL : Lift G G') (n N : ℕ) : (n * N + N + 1) * 1 ≤ G' (n + N) := by
  obtain ⟨hx, core_arithmetic_eq_lem_23628⟩ := witt_subspace_le_lem_346 hL (n + N)
  set y := G (n + N)
  calc (n * N + N + 1) * 1 ≤ (y * y + y + 1) * 1 := by gcongr <;> omega
    _ ≤ (y + 2) ^ 6 := by
      have e : (y + 2) ^ 6 = (y * y + y + 1) * 1 + (y ^ 6 + 12 * y ^ 5 + 60 * y ^ 4 + 160 * y ^ 3 + 239 * y ^ 2 + 191 * y + 63) := by ring
      omega
    _ ≤ _ := core_arithmetic_eq_lem_23628

theorem sum_le_lem_1278 {G G' : ℕ → ℕ} (hL : Lift G G') (n N k κ a : ℕ) :
    let b := a * (N + κ + 2 * k + 1) + 1
    n * (b - 1) + n + a + (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) ≤ G' (n + N + k + κ + a) := by
  intro b
  obtain ⟨hx, core_arithmetic_eq_lem_23628⟩ := witt_subspace_le_lem_346 hL (n + N + k + κ + a)
  set y := G (n + N + k + κ + a)
  have hb : b - 1 = a * (N + κ + 2 * k + 1) := rfl
  rw [hb]
  calc n * (a * (N + κ + 2 * k + 1)) + n + a + (a * (N + κ + 2 * k + 1) + 1 + n * N * (a * (N + κ + 2 * k + 1) + 1) +
        (a + n) * N + a * k + (n * N + N + 1) * 1)
      ≤ y * (y * (y + y + 2 * y + 1)) + y + y + (y * (y + y + 2 * y + 1) + 1 + y * y * (y * (y + y + 2 * y + 1) + 1) +
        (y + y) * y + y * y + (y * y + y + 1) * 1) := by gcongr <;> omega
    _ ≤ (y + 2) ^ 6 := by
      have e : (y + 2) ^ 6 = y * (y * (y + y + 2 * y + 1)) + y + y + (y * (y + y + 2 * y + 1) + 1 +
          y * y * (y * (y + y + 2 * y + 1) + 1) + (y + y) * y + y * y + (y * y + y + 1) * 1) +
          (y ^ 6 + 12 * y ^ 5 + 56 * y ^ 4 + 155 * y ^ 3 + 230 * y ^ 2 + 188 * y + 62) := by ring
      omega
    _ ≤ _ := core_arithmetic_eq_lem_23628

end WittSubspaceNs818

open WittSubspaceNs818 in
theorem witt_subspace_eq_lem_2878 : WittSubspaceNs818 := by
  intro core_arithmetic_eq_lem_14920 G G' hL n N hn
  refine ⟨(n * N + N + 1) * 1, core_arithmetic_le_lem_6780 hL n N, fun k κ a => ?_⟩
  exact ⟨_, _, sum_le_lem_1278 hL n N k κ a, witt_mvpoly_poly_le_lem_6 core_arithmetic_eq_lem_14920 N hn k κ a _ rfl⟩

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
