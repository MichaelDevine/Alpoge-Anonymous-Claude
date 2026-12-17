import Proofs.WittVector.WittMvpolyRingHom30
import Proofs.Prime.PrimeMod15
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomEq4

noncomputable section

namespace aux_sym_4781.aux_sym_5681.aux_sym_309

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4781.aux_sym_8528 (auxDef_4972 coeffDef_44 aux_decl_258 coeffDef_10 coeffDef_7 wittMvpolyRingHomDef
    auxDef_402 submoduleDef_73)

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem aux_sym_3449 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : auxDef_4972 K n ι}
    (h : A ∈ submoduleDef_45 p _ K ω x) (hxy : x ≤ y) : A ∈ submoduleDef_45 p _ K ω y :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hxy

theorem prod_mem_lem_11 {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → auxDef_4972 K n ι)
    (h : ∀ j, A j ∈ submoduleDef_45 p _ K ω γ) : ∏ j, A j ∈ submoduleDef_45 p _ K ω (a * γ) := by
  simpa using aux_sym_4781.aux_sym_9450.prod_mem_lem_31 Finset.univ A (fun _ => γ) fun j _ => h j

theorem mem_of_submodule_lem_61 {ι : Type} {M : Submodule K (auxDef_4972 K n ι)} {c c' : ℝ}
    {x y : auxDef_4972 K n ι} (hx : x ∈ M * submoduleDef_45 p _ K 1 c) (hy : y ∈ submoduleDef_45 p _ K 1 c') :
    x * y ∈ M * submoduleDef_45 p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd => simpa only [mul_assoc] using Submodule.mul_mem_mul hm (aux_sym_3570 hd hy)
  | add x _ z _ hx hz => simpa only [add_mul] using add_mem hx hz

theorem aux_le_lem_4864 {ι κ : Type} (r : aux_sym_3628 p κ (auxDef_4972 K n ι)) {b k : ℕ} {c c' : ℝ}
    (hb : b ≤ k) (hc : c ≤ c') :
    aux_sym_5167.aux_sym_8787 p K n b r * submoduleDef_45 p _ K 1 c ≤ aux_sym_5167.aux_sym_8787 p K n k r * submoduleDef_45 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h =>
    aux_sym_3449 h (by exact_mod_cast hb))) fun _ h => aux_sym_3449 h hc

private def aux_sym_167 {ι : Type} (l : ι) (j : ℕ) (h : j < n) : aux_sym_384 fun _ : ι => n := ⟨(l, j), h⟩

theorem aux_mem_lem_1315 {ι : Type} (hn : 0 < n) (l : ι) :
    auxDef_7583 p K n l ∈ submoduleDef_45 p _ K 1 1 := by
  have hu : (aux_sym_3790 p (fun _ : ι => n) K l).coeff 0 = (X (aux_sym_167 l 0 hn) : auxDef_4972 K n ι) :=
    dite_eq_left hn
  rw [auxDef_7583, hu, X_pow_eq_monomial]
  refine aux_sym_6919.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), aux_sym_377, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_3308, aux_sym_167, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
private theorem coeff_lem_47 {α β : Type} (a : α) (j : ℕ) :
    aux_decl_258 p K n (Sum.inl : α → α ⊕ β) ((aux_sym_3790 p (fun _ : α => n) K a).coeff j) =
      (aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (aux_sym_3790 p (fun _ : α => n) K a).coeff j = X (aux_sym_167 a j h) := dite_eq_left h
    rw [e, aux_decl_258, ev, aeval_X]
    rfl
  · have e : (aux_sym_3790 p (fun _ : α => n) K a).coeff j = 0 := dite_eq_right h
    have e' : (aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dite_eq_right h
    rw [e, e', map_zero]

theorem prod_of_witt_mvpoly_lem {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {a : ℕ} (P R : Fin a → auxDef_4972 K n (α ⊕ β))
    (g : auxDef_4972 K n (α ⊕ β)) (h : ∀ j, coeffDef_44 p K n den num (P j - g * R j)) :
    coeffDef_44 p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    simpa [sub_eq_zero] using h j S x h0 hrel
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj,
    Finset.prod_mul_distrib, Fin.prod_const, sub_self]

theorem of_witt_mvpoly_lem_9 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {Y Z : auxDef_4972 K n (α ⊕ β)} (a : ℕ)
    (h : coeffDef_44 p K n den num (Y - Z)) :
    coeffDef_44 p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem aux_eq_lem_11635 {α β : Type} (u : α) :
    coeffDef_7 p K n (β := β) u = aux_decl_258 p K n Sum.inl (auxDef_7583 p K n u) := by
  rw [auxDef_7583, map_pow, coeff_lem_47]
  rfl

theorem coeff_of_witt_mvpoly_lem_5 {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    coeffDef_10 p K n (β := β) den =
      aux_decl_258 p K n Sum.inl ((wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : α => n) K) den).coeff 0 ^
        p ^ (n - 1)) := by
  rw [map_pow, coeffDef_10]
  congr 1
  have aux_sym_5060 : (WittVector.map (aux_decl_258 p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : α => n) K)) =
        wittMvpolyRingHomDef p K fun a => aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [wittMvpolyRingHomDef, comp_eval₂Hom, wittMvpolyRingHomDef]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      exact WittVector.ext fun j => (WittVector.map_coeff _ _ _).trans (coeff_lem_47 a j)
  rw [← aux_sym_5060, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem mem_of_witt_mvpoly_lem_11 {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)}
    {N : ℕ} (hden : den.totalDegree ≤ N) :
    coeffDef_10 p K n (β := β) den ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 N := by
  have key : coeffDef_10 p K n (β := β) den = ((wittRingHomDef_4 p n (auxDef_4972 K n (α ⊕ β))).comp
      (wittMvpolyRingHomDef p K fun a => aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, wittMvpolyRingHomDef, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((wittRingHomDef_4 p n (auxDef_4972 K n (α ⊕ β))).comp
      (WittVector.map (algebraMap K (auxDef_4972 K n (α ⊕ β))))) (den.coeff m) =
        algebraMap K (auxDef_4972 K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, coeff_eq_of_witt_lem_25, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (aux_sym_3449
    (aux_sym_4781.aux_sym_9450.prod_mem_lem_31 _ _ (fun i => (m i : ℝ) * 1)
      fun i _ => aux_mem_lem_1507 (aux_mem_lem_1315 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end Helpers

theorem witt_mvpoly_ne_zero_lem (n N : ℕ) (hn : 0 < n) : ∃ t : ℕ, ∀ k κ a : ℕ, ∃ E k' : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
      (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
      (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
      (∀ l, (num l).totalDegree ≤ N) → coeffDef_10 p K n (β := β) den ≠ 0 →
      (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → auxDef_2253 p K n den num e u τ γ κ k →
      AuxNs2862 p K n den num e u τ (a * γ + t₀ * t) a a κ E k' := by
  refine ⟨(n * N + N + 1) * 1, fun k κ a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = a * (N + κ + 2 * k + 1) + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  refine ⟨n * (b - 1) + (n + a), b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1, ?_⟩
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum h_step_36098 hτ aux_sym_9871
  classical
  obtain ⟨m, P, R, A, h, hPR, aux_sym_8602, hhom, hY⟩ := aux_sym_9871
  obtain ⟨h_step_988, -, -, h_step_19381, -⟩ := aux_lem_17406 p K n
  obtain ⟨T, h_step_25840, aux_sym_9572, h_step_54371, h_step_5019⟩ := h_step_988 α β den num N 1 hn one_pos hden hnum h_step_36098
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := coeffDef_10 p K n (β := β) den
  set H : auxDef_4972 K n (α ⊕ β) := aux_sym_2528 p _ K (rename (fun s => Sum.inl (e s)) h)
  set aux_sym_7898 : auxDef_4972 K n (α ⊕ β) := coeffDef_7 p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have aux_sym_3753 : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
    fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 N := mem_of_witt_mvpoly_lem_11 hn hden
  have hH : H ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := mem_of_mvpoly_lem_114 (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
      (hhom.rename_isHomogeneous (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact aux_sym_6919.2 fun c hc => le_of_eq (aux_iff_lem_956.1 h1 c hc)
  have h_step_4761 : aux_sym_7898 ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 1 := aux_mem_lem_1315 hn (Sum.inl u : α ⊕ β)
  have aux_sym_3375 : ∀ (c : ℝ) (x : auxDef_4972 K n α), x ∈ submoduleDef_45 p _ K 1 c →
      aux_decl_258 p K n Sum.inl x ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 c :=
    fun c x hx => (h_step_19381 Sum.inl Sum.inl_injective).1 1 c x hx
  have h_step_35489 : ∀ x : auxDef_4972 K n (α ⊕ β), x ∈ submoduleDef_45 p _ K 1 (a * k) → T x ∈ submoduleDef_45 p _ K 1 k' := by
    refine fun x hx => aux_sym_3449 (h_step_54371 1 1 _ x zero_le_one aux_sym_3753 hx) ?_
    have : ((a * k + (n * N + N + 1) * 1 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : _ ≤ k')
    push_cast at this ⊢
    linarith
  have h_step_9111 : ∀ c : ℕ, submoduleDef_73 p K n ((1 : ℕ) : ℝ) c (auxDef_402 p K n den num) =
      aux_sym_5167.aux_sym_8787 p K n c (auxDef_402 p K n den num) :=
    fun c => by simp only [submoduleDef_73, aux_sym_5167.aux_sym_8787, Nat.cast_one]
  let 𝒳 : Submodule K (auxDef_4972 K n (α ⊕ β)) :=
    Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  refine ⟨𝒳, ?_, ?_, ?_, h, aux_sym_8602, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_step_35489 _ (prod_mem_lem_11 _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_step_54371 τ t₀ _ _ ht₀ hτ (prod_mem_lem_11 _ fun j => (hPR (f j)).1)
  ·
    have gen : ∀ f : Fin a → Fin m, ∃ B ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + (n + a)) * (T (∏ j, P (f j)) - aux_sym_7898 ^ a * B) ∈
          aux_sym_5167.aux_sym_8787 p K n k' (auxDef_402 p K n den num) * submoduleDef_45 p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), h_step_35489 _ (prod_mem_lem_11 _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have h_step_17180 := prod_of_witt_mvpoly_lem (den := den) (num := num) (fun j => P (f j))
        (fun j => R (f j)) aux_sym_7898 fun j => (hPR (f j)).2.2.2.2
      have aux_sym_8921 : ∏ j, P (f j) - aux_sym_7898 ^ a * ∏ j, R (f j) ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (aux_sym_3449 (prod_mem_lem_11 _ fun j => (hPR (f j)).2.1) ?_)
          (aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 h_step_4761 a)
            (prod_mem_lem_11 _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have : ((a * (1 + k) : ℕ) : ℝ) ≤ b := by exact_mod_cast hab (1 + k) (by omega)
          push_cast at this ⊢
          linarith
      have hT := h_step_5019 b _ hb1 aux_sym_8921 h_step_17180
      have h_step_8167 : T (∏ j, P (f j) - aux_sym_7898 ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - aux_sym_7898 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, aux_eq_lem_11635, ← map_pow, h_step_25840]
      rw [h_step_9111, h_step_8167] at hT
      have hmul := mem_of_submodule_lem_61 hT (aux_mem_lem_1507 hD (n + a))
      rw [mul_right_comm (D ^ _), ← pow_add] at hmul
      refine aux_le_lem_4864 _ (by omega) ?_ hmul
      have : b + n * N * b + (a + n) * N ≤ k' := by omega
      have h2 : ((b + n * N * b + (a + n) * N : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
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
      rw [mul_add, add_sub_add_comm, mul_add]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      rw [mul_smul_comm, ← smul_sub, mul_smul_comm]
      exact Submodule.smul_mem _ c h₁
  ·
    set Y : auxDef_4972 K n (α ⊕ β) := ∑ i, aux_decl_258 p K n Sum.inl (A i) * P i with h_step_47949
    have h_step_46113 : Y ^ a =
        ∑ f : Fin a → Fin m, aux_decl_258 p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [h_step_47949, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => aux_decl_258 p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun f _ => by rw [Finset.prod_mul_distrib, map_prod]
    have h_step_17180 : coeffDef_44 p K n den num ((D * H) ^ a - Y ^ a) := of_witt_mvpoly_lem_9 a hY
    have h_step_31370 : Y ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => aux_sym_3570 (aux_sym_3375 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have aux_sym_8921 : (D * H) ^ a - Y ^ a ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (aux_sym_3449 (aux_mem_lem_1507 (aux_sym_3570 hD hH) a) ?_)
        (aux_sym_3449 (aux_mem_lem_1507 h_step_31370 a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := h_step_5019 b _ hb1 aux_sym_8921 h_step_17180
    rw [h_step_9111] at hT
    have h_step_44809 : (D * H) ^ a = aux_decl_258 p K n Sum.inl
        (((wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) *
          aux_sym_2528 p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (h_step_19381 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
        ← coeff_of_witt_mvpoly_lem_5]
      rfl
    have h_step_47762 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), h_step_44809, h_step_25840, aux_sym_9572, ← h_step_44809]
    have hTY : T (Y ^ a) =
        ∑ f : Fin a → Fin m, aux_decl_258 p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [h_step_46113, map_sum]
      exact Finset.sum_congr rfl fun f _ => h_step_25840 _ _
    have heq : D ^ (n * (b - 1) + (n + a)) * H ^ a = D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
        ∑ f : Fin a → Fin m,
          D ^ (n * (b - 1)) * (aux_decl_258 p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) := by
      rw [map_sub, h_step_47762, hTY, mul_sub, Finset.mul_sum]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        aux_sym_5167.aux_sym_8787 p K n k' (auxDef_402 p K n den num) * submoduleDef_45 p _ K 1 k' ≤ (𝒳 ⊔ _) * _) ?_
      refine aux_le_lem_4864 _ (by omega) ?_ hT
      have : b + n * N * b ≤ k' := by omega
      exact_mod_cast this
    · rw [← mul_assoc, mul_comm (D ^ (n * (b - 1)) * _) (T _)]
      refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (Submodule.subset_span ⟨f, rfl⟩)) ?_
      refine aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 hD _)
        (aux_sym_3375 _ _ (prod_mem_lem_11 _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : ((n * (b - 1) * N + a * k : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : _ ≤ k')
      push_cast at h3 ⊢
      linarith

end aux_sym_4781.aux_sym_5681.aux_sym_309
