module
public import Proofs.WittVector.WittNumberFieldPlace5
public import Proofs.WittVector.WittMvpolySubmoduleMem10

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309

namespace AuxNs4694
open aux_sym_5167.V.aux_sym_309.AuxNs2723

theorem aux_le_lem_22 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (x : ℕ) : x ≤ G x := by
  have h1 : x + 2 ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 x
  omega

theorem aux_sym_582 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (j x : ℕ) : x ≤ G^[j] x := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact (aux_le_lem_22 hG x).trans (ih _)

theorem aux_le_lem_2859 {G G' : ℕ → ℕ} (hL : Lift G G') (x : ℕ) : x ≤ G x ∧ (G x + 2) ^ 6 ≤ G' x := by
  refine ⟨aux_le_lem_22 hL.1 x, ?_⟩
  set y := G x with hy
  have h4 : 4 ≤ y := by
    have h1 : 2 ^ 2 ≤ (x + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hL.1.2 x
    omega
  have aux_sym_10106 : (y + 2) ^ 6 ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_46925 : G^[99] x = G^[97] (G^[2] x) := by rw [← Function.iterate_add_apply]
  have h2 : G^[2] x = G y := rfl
  calc (y + 2) ^ 6 ≤ G y := aux_sym_10106.trans (hL.1.2 y)
    _ ≤ G^[99] x := by rw [h_step_46925, h2]; exact aux_sym_582 hL.1 _ _
    _ ≤ G' x := hL.2 x

theorem aux_sym_4487 (aux_sym_6476 : AuxNs210) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b : ℕ) (hb : b = a * (N + κ + 2 * k + 1) + 1) :
    ∀ (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α)
    (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N → (∀ l, (num l).totalDegree ≤ N) →
    aux_sym_5221 p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → AuxNs409 p K n den num e u τ γ κ k →
    AuxNs2862 p K n den num e u τ (a * γ + t₀ * ((n * N + N + 1) * 1 : ℕ)) a a κ (n * (b - 1) + n + a)
      (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum h_step_36098 hτ aux_sym_9871
  classical
  obtain ⟨m, P, R, A, h, hPR, aux_sym_8602, hhom, hY⟩ := aux_sym_9871
  obtain ⟨h_step_988, -, -, h_step_19381, -⟩ := aux_sym_6476 p K n
  obtain ⟨T, h_step_25840, aux_sym_9572, h_step_54371, h_step_5019⟩ := h_step_988 α β den num N 1 hn one_pos hden hnum h_step_36098
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := aux_sym_5221 p K n (β := β) den with h_step_7547
  set H : AuxNs536 K n (α ⊕ β) := aux_sym_2528 p _ K (rename (fun s => Sum.inl (e s)) h) with h_step_41540
  set aux_sym_7898 : AuxNs536 K n (α ⊕ β) := coeffDef_24 p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have aux_sym_3753 : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 N := mem_of_witt_mvpoly_lem_11 hn hden
  have hH : H ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := mem_of_mvpoly_lem_114 (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn) (hhom.rename_isHomogeneous
      (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact aux_sym_6919.2 fun c hc => le_of_eq (aux_iff_lem_956.1 h1 c hc)
  have h_step_4761 : aux_sym_7898 ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 1 := aux_mem_lem_1315 hn (Sum.inl u : α ⊕ β)
  have h_step_47878 : ∀ x : AuxNs536 K n α, x ∈ submoduleDef_45 p _ K 1 (a * k) →
      pull p K n Sum.inl x ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (h_step_19381 Sum.inl Sum.inl_injective).1 1 _ x hx
  have h_step_35489 : ∀ x : AuxNs536 K n (α ⊕ β), x ∈ submoduleDef_45 p _ K 1 (a * k) → T x ∈ submoduleDef_45 p _ K 1 k' := fun x hx =>
    aux_sym_3449 (h_step_54371 1 1 _ x zero_le_one aux_sym_3753 hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (AuxNs536 K n (α ⊕ β)) := Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have h_step_9111 : ∀ c : ℕ, aux_sym_8070 p K n ((1 : ℕ) : ℝ) c (rel p K n den num) = aux_sym_8787 p K n c (rel p K n den num) :=
    fun c => by simp only [aux_sym_8070, aux_sym_8787, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, aux_sym_8602, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_step_35489 _ (prod_mem_lem_11 _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_step_54371 τ t₀ _ _ ht₀ hτ (prod_mem_lem_11 _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - aux_sym_7898 ^ a * B) ∈
          aux_sym_8787 p K n k' (rel p K n den num) * submoduleDef_45 p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), h_step_35489 _ (prod_mem_lem_11 _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have h_step_17180 := prod_of_witt_mvpoly_lem (den := den) (num := num) (fun j => P (f j)) (fun j => R (f j)) aux_sym_7898
        fun j => (hPR (f j)).2.2.2.2
      have aux_sym_8921 : ∏ j, P (f j) - aux_sym_7898 ^ a * ∏ j, R (f j) ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (aux_sym_3449 (prod_mem_lem_11 _ fun j => (hPR (f j)).2.1) ?_)
          (aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 h_step_4761 a) (prod_mem_lem_11 _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := h_step_5019 b _ hb1 aux_sym_8921 h_step_17180
      rw [h_step_9111] at hT
      have h_step_8167 : T (∏ j, P (f j) - aux_sym_7898 ^ a * ∏ j, R (f j)) = T (∏ j, P (f j)) - aux_sym_7898 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, aux_eq_lem_11635, ← map_pow, h_step_25840]
      rw [h_step_8167] at hT
      have hmul := mem_of_submodule_lem_61 hT (aux_mem_lem_1507 hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - aux_sym_7898 ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - aux_sym_7898 ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine aux_le_lem_4864 _ (by rw [hk']; omega) ?_ hmul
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
      have e : D ^ (n * (b - 1) + n + a) * (x + y - aux_sym_7898 ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - aux_sym_7898 ^ a * B₁) + D ^ (n * (b - 1) + n + a) * (y - aux_sym_7898 ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - aux_sym_7898 ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - aux_sym_7898 ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : AuxNs536 K n (α ⊕ β) := ∑ i, pull p K n Sum.inl (A i) * P i with h_step_47949
    have h_step_46113 : Y ^ a = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [h_step_47949, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => pull p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have h_step_17180 : auxDef_2247 p K n den num ((D * H) ^ a - Y ^ a) := of_witt_mvpoly_lem_9 a hY
    have h_step_31370 : Y ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => aux_sym_3570 ((h_step_19381 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have aux_sym_8921 : (D * H) ^ a - Y ^ a ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (aux_sym_3449 (aux_mem_lem_1507 (aux_sym_3570 hD hH) a) ?_) (aux_sym_3449 (aux_mem_lem_1507 h_step_31370 a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := h_step_5019 b _ hb1 aux_sym_8921 h_step_17180
    rw [h_step_9111] at hT
    have h_step_44809 : (D * H) ^ a = pull p K n Sum.inl
        (((wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * aux_sym_2528 p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (h_step_19381 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename, ← coeff_of_witt_mvpoly_lem_5]
      rfl
    have h_step_47762 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), h_step_44809, h_step_25840, aux_sym_9572, ← h_step_44809]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [h_step_46113, map_sum]
      exact Finset.sum_congr rfl fun f _ => h_step_25840 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, h_step_47762, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) * (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        aux_sym_8787 p K n k' (rel p K n den num) * submoduleDef_45 p _ K 1 k' ≤ (𝒳 ⊔ aux_sym_8787 p K n k' (rel p K n den num)) * _) ?_
      refine aux_le_lem_4864 _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 hD _) (h_step_47878 _ (prod_mem_lem_11 _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith


theorem aux_lem_33159 {G G' : ℕ → ℕ} (hL : Lift G G') (n N : ℕ) : (n * N + N + 1) * 1 ≤ G' (n + N) := by
  obtain ⟨hx, aux_sym_10106⟩ := aux_le_lem_2859 hL (n + N)
  set y := G (n + N)
  calc (n * N + N + 1) * 1 ≤ (y * y + y + 1) * 1 := by gcongr <;> omega
    _ ≤ (y + 2) ^ 6 := by
      have e : (y + 2) ^ 6 = (y * y + y + 1) * 1 + (y ^ 6 + 12 * y ^ 5 + 60 * y ^ 4 + 160 * y ^ 3 + 239 * y ^ 2 + 191 * y + 63) := by ring
      omega
    _ ≤ _ := aux_sym_10106

theorem aux_lem_27651 {G G' : ℕ → ℕ} (hL : Lift G G') (n N k κ a : ℕ) :
    let b := a * (N + κ + 2 * k + 1) + 1
    n * (b - 1) + n + a + (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) ≤ G' (n + N + k + κ + a) := by
  intro b
  obtain ⟨hx, aux_sym_10106⟩ := aux_le_lem_2859 hL (n + N + k + κ + a)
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
    _ ≤ _ := aux_sym_10106

end AuxNs4694

open AuxNs4694 in
theorem aux_lem_26988 : AuxNs4694 := by
  intro aux_sym_6476 G G' hL n N hn
  refine ⟨(n * N + N + 1) * 1, aux_lem_33159 hL n N, fun k κ a => ?_⟩
  exact ⟨_, _, aux_lem_27651 hL n N k κ a, aux_sym_4487 aux_sym_6476 N hn k κ a _ rfl⟩

end aux_sym_5167.V.aux_sym_7037.AuxNs207
