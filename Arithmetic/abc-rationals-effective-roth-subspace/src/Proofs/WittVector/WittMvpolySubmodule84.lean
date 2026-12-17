import Proofs.WittVector.WittNumberFieldMvpoly46
import Proofs.WittVector.WittMvpolySubmoduleMem23
import Proofs.WittVector.WittMvpolyPoly58
import Proofs.WittVector.WittMvpolyPrime20

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

private theorem aux_lem_17406 : aux_sym_8528.wittMvpolyPrimeDef_3 := AuxNs5543.aux_sym_6476

private theorem of_witt_mvpoly_lem_13 (aux_sym_6476 : aux_sym_8528.wittMvpolyPrimeDef_3) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b
    : ℕ)
    (hb : b = a * (N + κ + 2 * k + 1) + 1) (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K]
    [CharP K p] [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ) (hden : den.totalDegree ≤ N)
    (hnum : ∀ l, (num l).totalDegree ≤ N) (h_step_36098 : aux_sym_8528.coeffDef_10 p K n (β := β) den ≠ 0)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (aux_sym_9871 : aux_sym_5681.aux_sym_309.auxDef_2253 p K n den num e u τ γ κ k) :
    aux_sym_5681.aux_sym_309.AuxNs2862 p K n den num e u τ (a * γ + t₀ * (((n * N + N + 1) * 1 : ℕ) : ℝ)) a a κ
      (n * (b - 1) + n + a) (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  classical
  obtain ⟨m, P, R, A, h, hPR, aux_sym_8602, hhom, hY⟩ := aux_sym_9871
  obtain ⟨h_step_988, -, -, h_step_19381, -⟩ := aux_sym_6476 p K n
  obtain ⟨T, h_step_25840, aux_sym_9572, h_step_54371, h_step_5019⟩ := h_step_988 α β den num N 1 hn one_pos hden hnum h_step_36098
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := aux_sym_8528.coeffDef_10 p K n (β := β) den with h_step_7547
  set H : aux_sym_8528.auxDef_4972 K n (α ⊕ β) := aux_sym_2528 p _ K (rename
      (fun s => Sum.inl (e s)) h) with h_step_41540
  set aux_sym_7898 : aux_sym_8528.auxDef_4972 K n (α ⊕ β) := aux_sym_8528.coeffDef_7 p K n (β := β) u with
      hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have aux_sym_3753 : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
      fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 N := aux_sym_5681.aux_sym_309.mem_of_witt_mvpoly_lem_11 hn hden
  have hH : H ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := mem_of_mvpoly_lem_114 (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
      (hhom.rename_isHomogeneous (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact aux_sym_6919.2 fun c hc => le_of_eq (aux_iff_lem_956.1 h1 c hc)
  have h_step_4761 : aux_sym_7898 ∈ submoduleDef_45 p
      (fun _ : α ⊕ β => n) K 1 1 := aux_sym_5681.aux_sym_309.aux_mem_lem_1315 hn (Sum.inl u : α ⊕ β)
  have h_step_47878 : ∀ x : aux_sym_8528.auxDef_4972 K n α, x ∈ submoduleDef_45 p _ K 1 (a * k) →
      aux_sym_8528.aux_decl_258 p K n Sum.inl x ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (h_step_19381 Sum.inl Sum.inl_injective).1 1 _ x hx
  have h_step_35489 : ∀ x : aux_sym_8528.auxDef_4972 K n (α ⊕ β), x ∈ submoduleDef_45 p _ K 1 (a * k) → T x ∈ submoduleDef_45 p _ K 1
      k' := fun x hx =>
    aux_sym_5681.aux_sym_309.aux_sym_3449 (h_step_54371 1 1 _ x zero_le_one aux_sym_3753 hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (aux_sym_8528.auxDef_4972 K n (α ⊕ β)) :=
      Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have h_step_9111 : ∀ c : ℕ, aux_sym_8528.submoduleDef_73 p K n ((1 : ℕ) : ℝ) c (aux_sym_8528.auxDef_402 p K n
      den num) =
      aux_sym_8787 p K n c (aux_sym_8528.auxDef_402 p K n den num) :=
    fun c => by simp only [aux_sym_8528.submoduleDef_73, aux_sym_8787, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, aux_sym_8602, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_step_35489 _ (aux_sym_5681.aux_sym_309.prod_mem_lem_11 _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_step_54371 τ t₀ _ _ ht₀ hτ (aux_sym_5681.aux_sym_309.prod_mem_lem_11 _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - aux_sym_7898 ^ a * B) ∈
          aux_sym_8787 p K n k' (aux_sym_8528.auxDef_402 p K n den num) * submoduleDef_45 p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), h_step_35489 _ (aux_sym_5681.aux_sym_309.prod_mem_lem_11 _
          fun j => (hPR (f j)).2.2.1), ?_⟩
      have h_step_17180 := aux_sym_5681.aux_sym_309.prod_of_witt_mvpoly_lem (den := den) (num := num) (fun j => P (f j))
          (fun j => R (f j)) aux_sym_7898
        fun j => (hPR (f j)).2.2.2.2
      have aux_sym_8921 : ∏ j, P (f j) - aux_sym_7898 ^ a * ∏ j, R (f j) ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (aux_sym_5681.aux_sym_309.aux_sym_3449 (aux_sym_5681.aux_sym_309.prod_mem_lem_11 _
            fun j => (hPR (f j)).2.1) ?_)
          (aux_sym_5681.aux_sym_309.aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 h_step_4761 a)
              (aux_sym_5681.aux_sym_309.prod_mem_lem_11 _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := h_step_5019 b _ hb1 aux_sym_8921 h_step_17180
      rw [h_step_9111] at hT
      have h_step_8167 : T (∏ j, P (f j) - aux_sym_7898 ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - aux_sym_7898 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, aux_sym_5681.aux_sym_309.aux_eq_lem_11635, ← map_pow, h_step_25840]
      rw [h_step_8167] at hT
      have hmul := aux_sym_5681.aux_sym_309.mem_of_submodule_lem_61 hT (aux_mem_lem_1507 hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - aux_sym_7898 ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - aux_sym_7898 ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine aux_sym_5681.aux_sym_309.aux_le_lem_4864 _ (by rw [hk']; omega) ?_ hmul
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
          D ^ (n * (b - 1) + n + a) * (x - aux_sym_7898 ^ a * B₁) + D ^ (n * (b - 1) + n + a) *
              (y - aux_sym_7898 ^ a * B₂) := by ring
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
  · set Y : aux_sym_8528.auxDef_4972 K n (α ⊕ β) := ∑ i, aux_sym_8528.aux_decl_258 p K n Sum.inl (A i) * P i
      with h_step_47949
    have h_step_46113 : Y ^ a = ∑ f : Fin a → Fin m, aux_sym_8528.aux_decl_258 p K n Sum.inl (∏ j, A (f j)) * ∏ j, P
        (f j) := by
      rw [h_step_47949, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => aux_sym_8528.aux_decl_258 p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have h_step_17180 : aux_sym_8528.coeffDef_44 p K n den num ((D * H) ^ a - Y ^ a) :=
        aux_sym_5681.aux_sym_309.of_witt_mvpoly_lem_9 a hY
    have h_step_31370 : Y ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => aux_sym_3570
          ((h_step_19381 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have aux_sym_8921 : (D * H) ^ a - Y ^ a ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (aux_sym_5681.aux_sym_309.aux_sym_3449 (aux_mem_lem_1507 (aux_sym_3570 hD hH) a) ?_)
          (aux_sym_5681.aux_sym_309.aux_sym_3449 (aux_mem_lem_1507 h_step_31370 a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := h_step_5019 b _ hb1 aux_sym_8921 h_step_17180
    rw [h_step_9111] at hT
    have h_step_44809 : (D * H) ^ a = aux_sym_8528.aux_decl_258 p K n Sum.inl
        (((aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * aux_sym_2528 p _ K
            (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (h_step_19381 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
          ← aux_sym_5681.aux_sym_309.coeff_of_witt_mvpoly_lem_5]
      rfl
    have h_step_47762 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), h_step_44809, h_step_25840, aux_sym_9572, ← h_step_44809]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m,
        aux_sym_8528.aux_decl_258 p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [h_step_46113, map_sum]
      exact Finset.sum_congr rfl fun f _ => h_step_25840 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) *
              (D ^ (n * (b - 1)) * aux_sym_8528.aux_decl_258 p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, h_step_47762, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) *
          (aux_sym_8528.aux_decl_258 p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) = ∑ f : Fin a → Fin
              m,
              T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * aux_sym_8528.aux_decl_258 p K n Sum.inl (∏ j, A (f
                  j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        aux_sym_8787 p K n k' (aux_sym_8528.auxDef_402 p K n den num) * submoduleDef_45 p _ K 1 k' ≤
        (𝒳 ⊔ aux_sym_8787 p K n k' (aux_sym_8528.auxDef_402 p K n den num)) * _) ?_
      refine aux_sym_5681.aux_sym_309.aux_le_lem_4864 _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine aux_sym_5681.aux_sym_309.aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 hD _)
          (h_step_47878 _ (aux_sym_5681.aux_sym_309.prod_mem_lem_11 _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith

private theorem aux_le_lem_2948 {A : ℕ} {G G' : ℕ → ℕ} (hG : AuxNs57 A G G') (x : ℕ) :
    (A + x + 2) ^ 9 ≤ G' x := by
  have h_step_19720 : ∀ y, (A + y + 2) ^ (A + 10) ^ 2 ≤ G y := hG.1.2
  have hpos : (A + 10) ^ 2 ≠ 0 := by positivity
  have aux_sym_8526 : id ≤ G := fun y =>
    (Nat.le_add_left y A).trans ((Nat.le_succ _).trans ((Nat.le_succ _).trans
      ((Nat.le_self_pow hpos _).trans (h_step_19720 y))))
  have h_step_21241 : x ≤ G^[8] x := Function.id_le_iterate_of_id_le aux_sym_8526 8 x
  have h_step_256 : G x ≤ G^[9] x := by
    rw [Function.iterate_succ_apply']
    exact hG.1.1 h_step_21241
  have aux_sym_4200 : 9 ≤ (A + 10) ^ 2 :=
    (by norm_num : 9 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (Nat.le_add_left 10 A) 2)
  calc (A + x + 2) ^ 9 ≤ (A + x + 2) ^ (A + 10) ^ 2 := Nat.pow_le_pow_right (by omega) aux_sym_4200
    _ ≤ G x := h_step_19720 x
    _ ≤ G^[9] x := h_step_256
    _ ≤ G' x := hG.2 x

private theorem aux_le_lem_7634 {S : ℕ} (hS : 2 ≤ S) :
    4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 ≤ S ^ 9 := by
  have h1 : 1 ≤ S := by omega
  have h2 : S ≤ S ^ 2 := by nlinarith
  have h3 : S ^ 2 ≤ S ^ 3 := by nlinarith
  have h4 : S ^ 3 ≤ S ^ 4 := by nlinarith
  have h5 : 32 ≤ S ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ S ^ 5 := Nat.pow_le_pow_left hS 5
  have h_step_256 : S ^ 9 = S ^ 4 * S ^ 5 := by ring
  have h_step_6129 : 1 ≤ S ^ 4 := by nlinarith
  rw [h_step_256]
  nlinarith

theorem AuxNs4522.aux_lem_13313 : AuxNs3273 AuxNs508.wittMvpolyPrimeDef_23 := by
  intro A G G' hG n N hn
  refine ⟨(n * N + N + 1) * 1, ?_, fun k κ a => ?_⟩
  · refine le_trans ?_ (aux_le_lem_2948 hG (n + N))
    have hS : 2 ≤ A + (n + N) + 2 := by omega
    have hq := aux_le_lem_7634 hS
    have hn' : n ≤ A + (n + N) + 2 := by omega
    have hN' : N ≤ A + (n + N) + 2 := by omega
    have hm : n * N ≤ (A + (n + N) + 2) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hn' hN'
    nlinarith
  refine ⟨n * (a * (N + κ + 2 * k + 1) + 1 - 1) + n + a,
    (a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N + a * k +
      (n * N + N + 1) * 1, ?_, fun p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum h_step_36098 hτ aux_sym_9871 =>
      of_witt_mvpoly_lem_13 aux_lem_17406 N hn k κ a _ rfl p K α β σ den num e u τ γ t₀ hden hnum
        h_step_36098 hτ aux_sym_9871⟩
  refine le_trans ?_ (aux_le_lem_2948 hG (n + N + k + κ + a))
  set S := A + (n + N + k + κ + a) + 2 with h_step_38171
  have hS : 2 ≤ S := by omega
  have hnS : n ≤ S := by omega
  have h_step_44574 : N ≤ S := by omega
  have h_step_16911 : k ≤ S := by omega
  have h_step_41720 : κ ≤ S := by omega
  have haS : a ≤ S := by omega
  rw [Nat.add_sub_cancel]
  calc n * (a * (N + κ + 2 * k + 1)) + n + a +
        ((a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N +
          a * k + (n * N + N + 1) * 1)
      ≤ S * (S * (S + S + 2 * S + 1)) + S + S +
        ((S * (S + S + 2 * S + 1) + 1) + S * S * (S * (S + S + 2 * S + 1) + 1) + (S + S) * S +
          S * S + (S * S + S + 1) * 1) := by gcongr
    _ = 4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 := by ring
    _ ≤ S ^ 9 := aux_le_lem_7634 hS

end aux_sym_4781.aux_sym_9190.AuxNs896
