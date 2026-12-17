module
public import Proofs.Measure.MeasureZmodNnreal28
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.Metric.DistNnreal4
public import Proofs.ZMod.ZmodPrimeNnreal30
public import Proofs.Metric.ZmodDistExpLe5
public import Proofs.ZMod.ZmodNnrealFinsetEqZero
public import Proofs.Measure.MeasurableMeasureIntegralEq47
public import Proofs.Measure.MeasureZmodLog11
public import Proofs.Measure.MeasureZmodPrimeEq60
public import Proofs.Finset.LogNnrealFinsetEq2
public import Proofs.Measure.MeasureZmodPrime68

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

private theorem zmod_lem_71 {q aux_sym_9563 q' P Ω : ℕ} [NeZero q] [NeZero aux_sym_9563] [NeZero q'] (x₁ : ZMod q) (e : ZMod aux_sym_9563)
    (x' : ZMod q') (hP : P ∣ aux_sym_9563) (h_step_54887 : Ω ∣ q) (h_step_52168 : ¬ Ω ≤ x₁.val % Ω + aux_sym_9563 * q') :
    (((x₁ + (e.val : ZMod q) + ((aux_sym_9563 * x'.val : ℕ) : ZMod q)).val : ZMod P),
        (x₁ + (e.val : ZMod q) + ((aux_sym_9563 * x'.val : ℕ) : ZMod q)).val / Ω) =
      ((((x₁.val + e.val : ℕ)) : ZMod P), x₁.val / Ω) := by
  have he : e.val < aux_sym_9563 := ZMod.val_lt e
  have hx' : x'.val < q' := ZMod.val_lt x'
  have hx₁ : x₁.val < q := ZMod.val_lt x₁
  have hs : e.val + aux_sym_9563 * x'.val < aux_sym_9563 * q' := by
    have : aux_sym_9563 * x'.val + aux_sym_9563 ≤ aux_sym_9563 * q' := by
      calc aux_sym_9563 * x'.val + aux_sym_9563 = aux_sym_9563 * (x'.val + 1) := by ring
        _ ≤ aux_sym_9563 * q' := Nat.mul_le_mul_left _ hx'
    omega
  have h_step_26016 : 0 < Ω := by
    rcases Nat.eq_zero_or_pos Ω with h | h
    · subst h; simp at h_step_52168
    · exact h
  have aux_sym_3024 := Nat.div_add_mod' x₁.val Ω
  have hr := Nat.mod_lt x₁.val h_step_26016
  have ha : x₁.val / Ω < q / Ω := Nat.div_lt_div_of_lt_of_dvd h_step_54887 hx₁
  have hq : q / Ω * Ω = q := Nat.div_mul_cancel h_step_54887
  have hle : (x₁.val / Ω + 1) * Ω ≤ q := by
    calc (x₁.val / Ω + 1) * Ω ≤ q / Ω * Ω := Nat.mul_le_mul_right _ ha
      _ = q := hq
  have hsum : x₁.val + (e.val + aux_sym_9563 * x'.val) < q := by
    have : (x₁.val / Ω + 1) * Ω = x₁.val / Ω * Ω + Ω := by ring
    omega
  have hcast : x₁ + (e.val : ZMod q) + ((aux_sym_9563 * x'.val : ℕ) : ZMod q) =
      ((x₁.val + (e.val + aux_sym_9563 * x'.val) : ℕ) : ZMod q) := by
    push_cast; rw [ZMod.natCast_zmod_val]; ring
  have aux_sym_1515 : (x₁ + (e.val : ZMod q) + ((aux_sym_9563 * x'.val : ℕ) : ZMod q)).val = x₁.val + (e.val + aux_sym_9563 * x'.val) := by
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hsum]
  rw [aux_sym_1515]
  refine Prod.ext ?_ ?_
  · have h0 : ((aux_sym_9563 : ℕ) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff aux_sym_9563 P).2 hP
    simp only
    push_cast
    rw [h0]; ring
  · simp only
    have hx : x₁.val + (e.val + aux_sym_9563 * x'.val) = (x₁.val % Ω + (e.val + aux_sym_9563 * x'.val)) + Ω * (x₁.val / Ω) := by
      have := Nat.mod_add_div x₁.val Ω
      omega
    rw [hx, Nat.add_mul_div_left _ _ h_step_26016, Nat.div_eq_of_lt (by omega), zero_add]

private theorem finset_card_le_lem_42 {q Ω L : ℕ} [NeZero q] (h_step_54887 : Ω ∣ q) (h_step_26016 : 0 < Ω) :
    (((Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L).card : ℕ) : ℝ) / (Fintype.card (ZMod q) : ℝ) ≤
      (L : ℝ) / Ω := by
  classical
  set f : Fin (q / Ω) × Fin L → ZMod q := fun p => ((p.1.val * Ω + (Ω - L) + p.2.val : ℕ) : ZMod q)
  have hsub : (Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L) ⊆ Finset.univ.image f := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hxq : x.val < q := ZMod.val_lt x
    have hr := Nat.mod_lt x.val h_step_26016
    refine ⟨(⟨x.val / Ω, Nat.div_lt_div_of_lt_of_dvd h_step_54887 hxq⟩, ⟨x.val % Ω - (Ω - L), by omega⟩), ?_⟩
    simp only [f]
    have aux_sym_3024 := Nat.div_add_mod' x.val Ω
    have : x.val / Ω * Ω + (Ω - L) + (x.val % Ω - (Ω - L)) = x.val := by omega
    rw [this, ZMod.natCast_zmod_val]
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [ZMod.card, div_le_div_iff₀ aux_sym_2439 (by exact_mod_cast h_step_26016)]
  have h1 : ((q / Ω : ℕ) : ℝ) * Ω = q := by exact_mod_cast Nat.div_mul_cancel h_step_54887
  calc ((Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L).card : ℝ) * Ω
      ≤ ((q / Ω * L : ℕ) : ℝ) * Ω := by gcongr
    _ = L * q := by rw [← h1]; push_cast; ring_nf

private theorem aux_lem_16242 {Γ Δ : Type} {V : aux_sym_1797 → Γ} (hV : Loc V) (f : Γ → Δ) : Loc (fun ω => f (V ω)) := by
  obtain ⟨I, hI⟩ := hV
  exact ⟨I, fun ω ω' h => congrArg f (hI h)⟩

private theorem aux_le_lem_8408 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono (fun ω hω => h ω hω)

private theorem dist_le_of_zmod_log_lem_19 {K : Type} [Field K] (W : AuxStruct53 K) {P q Ω : ℕ} [NeZero P] [NeZero q]
    {V : aux_sym_1797 → ((ZMod P × ZMod q) × (ZMod P × ZMod q))} (hV : Loc V) {τ T : ℝ}
    (hpr : aux_sym_297 (fun ω => ((V ω).1.1, (V ω).1.2.val / Ω) ≠ ((V ω).2.1, (V ω).2.2.val / Ω)) ≤ τ)
    (hτ : τ ≤ 1 / 2) (hT : Real.log ((P : ℝ) * q) ≤ T) :
    dist (aux_sym_9505 W fun ω => ((V ω).1.1, (V ω).1.2.val / Ω)) (aux_sym_9505 W fun ω => ((V ω).2.1, (V ω).2.2.val / Ω)) ≤
      2 * aux_sym_2300 τ T := by
  let g : ZMod P × ZMod q → ZMod P × Fin q := fun p =>
    (p.1, ⟨p.2.val / Ω, lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt p.2)⟩)
  have e1 : aux_sym_9505 W (fun ω => ((V ω).1.1, (V ω).1.2.val / Ω)) = aux_sym_9505 W (fun ω => g (V ω).1) :=
    AuxNs4172.aux_eq_lem_2849 (fun ω ω' h => by
        simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
      (fun ω ω' h => by simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
  have e2 : aux_sym_9505 W (fun ω => ((V ω).2.1, (V ω).2.2.val / Ω)) = aux_sym_9505 W (fun ω => g (V ω).2) :=
    AuxNs4172.aux_eq_lem_2849 (fun ω ω' h => by
        simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
      (fun ω ω' h => by simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
  rw [e1, e2]
  refine dist_le_of_log_card_lem_3 W (aux_lem_16242 hV (fun v => g v.1)) (aux_lem_16242 hV (fun v => g v.2)) ?_ hτ ?_
  · refine le_trans (aux_le_lem_8408 fun ω h => ?_) hpr
    intro h'; apply h
    simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h' ⊢; exact h'
  · simpa [Fintype.card_prod, ZMod.card] using hT

private theorem aux_lem_17578 {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : Loc Z') :
    Loc (fun ω => (Z ω, Z' ω)) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨I', hI'⟩ := h'
  refine ⟨I ∪ I', fun ω ω' hh => ?_⟩
  exact Prod.ext (hI fun i hi => hh i (by simp [hi])) (hI' fun i hi => hh i (by simp [hi]))

private theorem of_zmod_lem_100 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' aux_sym_9563 : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (aux_sym_9563 α)] [∀ α, NeZero (q' α)] (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (aux_sym_9563 k.1))
    (X' : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q' k.1)) (hU : AuxNs2909 (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    AuxNs2909 (fun ω k => zmodFinsetDef_18 ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((aux_sym_9563 k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := aux_sym_4249.AuxNs1028.AuxNs1232.aux_lem_17925 hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (zmodFinsetDef_18 ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, zmodFinsetDef_18]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact aux_lem_19558 h1

private theorem aux_le_lem_2742 {T β Ω L Q : ℝ} {c' : ℕ} (hc : 40 ≤ c') (hT : 100 ≤ T) (hβ : 1 ≤ β) (h_step_54887 : 0 < Ω)
    (hL : 0 ≤ L) (h1 : L * (β * T) ^ (2 * c') ≤ Q) (h2 : Q ≤ 2 * T ^ c' * Ω) :
    L / Ω ≤ ((1 / (2 * T) ^ 3) / (2 * T)) ^ 4 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_13241 : (0 : ℝ) < T ^ c' := by positivity
  have hA : T ^ (2 * c') ≤ (β * T) ^ (2 * c') :=
    pow_le_pow_left₀ aux_sym_4786.le (by nlinarith) _
  have h_step_23698 : L * (T ^ c' * T ^ c') ≤ 2 * T ^ c' * Ω := by
    calc L * (T ^ c' * T ^ c') = L * T ^ (2 * c') := by rw [two_mul, pow_add]
      _ ≤ L * (β * T) ^ (2 * c') := mul_le_mul_of_nonneg_left hA hL
      _ ≤ Q := h1
      _ ≤ 2 * T ^ c' * Ω := h2
  have h_step_53656 : L * T ^ c' ≤ 2 * Ω := by
    have : T ^ c' * (L * T ^ c') ≤ T ^ c' * (2 * Ω) := by nlinarith
    exact le_of_mul_le_mul_left this h_step_13241
  have h_step_43846 : (2 : ℝ) ^ 17 ≤ T ^ 24 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
  have h_step_34892 : 2 * (2 * T) ^ 16 ≤ T ^ c' := by
    calc 2 * (2 * T) ^ 16 = 2 ^ 17 * T ^ 16 := by ring
      _ ≤ T ^ 24 * T ^ 16 := by gcongr
      _ = T ^ 40 := by ring
      _ ≤ T ^ c' := pow_le_pow_right₀ aux_sym_9572 hc
  rw [div_le_iff₀ h_step_54887, show ((1 / (2 * T) ^ 3) / (2 * T)) ^ 4 * Ω = Ω / (2 * T) ^ 16 by field_simp,
    le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h_step_34892 hL]

private theorem aux_le_lem_9194 {T S z β M : ℝ} (hT : 100 ≤ T) (hS : 1 ≤ S) (hz : 0 ≤ z) (h_step_3067 : z ≤ S)
    (aux_sym_2784 : S ^ 4 ≤ T) (hβ : 0 < β) (aux_sym_7333 : 0 ≤ M) (hM : M ≤ S * T) :
    2 * √T * M * (M * (2 * z * β * (2 * (2 * (1 / (2 * T) ^ 3) / (2 * T))))) ≤ M * β / (2 * S ^ 2) := by
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have hsq : √T ≤ T := by
    rw [Real.sqrt_le_left aux_sym_4786.le]; nlinarith
  have h_step_27875 : 0 ≤ √T := Real.sqrt_nonneg T
  have h_step_2030 : √T * M * z * (2 * S ^ 2) ≤ T ^ 4 := by
    calc √T * M * z * (2 * S ^ 2) ≤ T * (S * T) * S * (2 * S ^ 2) := by gcongr
      _ = 2 * S ^ 4 * T ^ 2 := by ring
      _ ≤ 2 * T * T ^ 2 := by gcongr
      _ ≤ T ^ 4 := by nlinarith [pow_pos aux_sym_4786 2, pow_pos aux_sym_4786 3]
  have hL : 2 * √T * M * (M * (2 * z * β * (2 * (2 * (1 / (2 * T) ^ 3) / (2 * T))))) =
      M * β * (√T * M * z / T ^ 4) := by
    field_simp
  have h1 : √T * M * z / T ^ 4 ≤ 1 / (2 * S ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [hL]
  calc M * β * (√T * M * z / T ^ 4) ≤ M * β * (1 / (2 * S ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = M * β / (2 * S ^ 2) := by ring

theorem zmod_nnreal_le_lem (hH : expNnrealDef_4) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : AuxNs1686), distDef_18 w.A →
    ∀ (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ), aux_sym_7899 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (ch : Finset σ) (q' aux_sym_9563 : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (aux_sym_9563 α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, aux_sym_9563 α = finsetProdDef_17 Q A α) →
      (∀ α ∈ ch, (aux_sym_9563 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (aux_sym_9563 k.1))
      (X' : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q' k.1)), AuxNs2909 (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.auxDef_10495 (Q j) (w.zmodNnrealDef_11 N J (zmodFinsetDef_18 ch X₁ E X'))
        (w.aux_decl_8 N (expDef_80 sc g) Ω (Q j) (A j) (zmodFinsetDef_18 ch X₁ E X')) ≤
      w.auxDef_10495 (Q j) (w.zmodNnrealDef_11 N J (zmodFinsetDef_18 ch X₁ E X')) (w.zmodFinsetDef_4 (expDef_80 sc g) Ω (Q j) (A j) X₁ E) +
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by
  refine ⟨40, fun c' hc' w _ sc g S z hM σ _ _ N a q Ω _ hF J ch q' aux_sym_9563 _ _ m Q A _ h_step_49029 h_step_8794 h_step_45970 hq'
    X₁ E X' hU j => ?_⟩
  have : NeZero ((Q j : ℕ)) := ⟨(Q j).2.ne_zero⟩
  set X := zmodFinsetDef_18 ch X₁ E X' with h_step_47152
  set W := w.A.toAuxStruct53 with hW
  set t := expDef_80 sc g with ht
  set s := Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A j with hs
  set aux_sym_1183 : ℝ := 2 * sc.T with aux_sym_10464
  set e0 : ℝ := 1 / aux_sym_1183 ^ 3 with he0
  set τ₀ : ℝ := (e0 / aux_sym_1183) ^ 4 with h_step_13602
  have h_step_36681 : AuxNs2909 (fun ω k => X k ω) := of_zmod_lem_100 ch X₁ E X' hU
  have h_step_745 : ∀ k, AuxNs2909 (X₁ k) := fun k => of_zmod_lem_169 (aux_lem_19558 hU) k
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have hc1 : 1 ≤ c' := by omega
  have h_step_45884 : sc.T ^ c' ≤ g.β := hM.aux_sym_7415.2.2.2.1
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_45884
  have hS1 : 1 ≤ S := by linarith [hM.fld_935, hM.aux_sym_7790]
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ hS1 (by omega)) hM.fld_767
  have aux_sym_2784 : S ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.fld_767
  have h_step_26016 : ∀ α, 0 < Ω α := by
    intro α
    rcases Nat.eq_zero_or_pos (Ω α) with h | h
    · have := hF.fld_1795 α
      rw [h, zero_dvd_iff] at this
      exact absurd this (NeZero.ne (q α))
    · exact h
  have hτ : ∀ α ∈ ch, (aux_sym_9563 α * q' α : ℝ) / Ω α ≤ τ₀ := by
    intro α hα
    exact aux_le_lem_2742 (Q := (q α : ℝ)) hc' hT h_step_10953 (by exact_mod_cast h_step_26016 α) (by positivity) (hq' α hα)
      (hF.fld_1643 α)
  have h_step_48606 : τ₀ ≤ 1 / 2 := by
    have hu0 : 0 ≤ e0 / aux_sym_1183 := by positivity
    have hu : e0 / aux_sym_1183 ≤ 1 / 2 := by
      rw [he0, aux_sym_10464, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ 2 * sc.T by linarith) 3]
    calc τ₀ = (e0 / aux_sym_1183) ^ 4 := rfl
      _ ≤ e0 / aux_sym_1183 := pow_le_of_le_one hu0 (by linarith) (by norm_num)
      _ ≤ 1 / 2 := hu
  have aux_sym_5417 : ∀ α, Real.log (((Q j : ℕ) : ℝ) * q α) ≤ aux_sym_1183 := by
    intro α
    have hP0 : (0 : ℝ) < ((Q j : ℕ) : ℝ) := by exact_mod_cast (Q j).2.pos
    have aux_sym_2439 : (0 : ℝ) < (q α : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [Real.log_mul hP0.ne' aux_sym_2439.ne']
    have h1 : Real.log ((Q j : ℕ) : ℝ) ≤ sc.T :=
      (Real.log_le_log hP0 (h_step_49029 j).2).trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
    have h2 : Real.log (q α) ≤ sc.T := (hF.log_fld_15 α).trans (hM.aux_sym_7790.trans hST)
    rw [aux_sym_10464]; linarith
  have hk : ∀ k ∈ s, dist (aux_sym_9505 W fun ω => (((X k ω).val : ZMod (Q j : ℕ)), (X k ω).val / Ω k.1))
      (aux_sym_9505 W fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1)) ≤
      2 * aux_sym_2300 τ₀ aux_sym_1183 := by
    intro k hk
    have h_step_54914 : k.1 ∈ A j := (Finset.mem_filter.1 hk).2
    have h_step_24728 : k.1 ∈ ch := h_step_8794 j h_step_54914
    have hdvd : (Q j : ℕ) ∣ aux_sym_9563 k.1 := by
      rw [h_step_45970 _ h_step_24728, finsetProdDef_17]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_step_54914⟩)
    refine dist_le_of_zmod_log_lem_19 (V := fun ω => ((((X k ω).val : ZMod (Q j : ℕ)), X k ω),
      ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), X₁ k ω))) W ?_ ?_ h_step_48606 (aux_sym_5417 k.1)
    · exact aux_lem_16242 (aux_lem_17578 h_step_36681.1 hU.1) (fun p => ((((p.1 k).val : ZMod (Q j : ℕ)), p.1 k),
        ((((p.2 k).1.val + (p.2 k).2.1.val : ℕ) : ZMod (Q j : ℕ)), (p.2 k).1)))
    · refine le_trans (aux_le_lem_8408 (B := fun ω => X₁ k ω ∈
        (Finset.univ.filter fun x : ZMod (q k.1) => Ω k.1 ≤ x.val % Ω k.1 + aux_sym_9563 k.1 * q' k.1)) fun ω aux_sym_8036 => ?_) ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra h_step_52168
        apply aux_sym_8036
        have := zmod_lem_71 (X₁ k ω) (E k ω) (X' k ω) hdvd (hF.fld_1795 k.1) h_step_52168
        simp only [X, zmodFinsetDef_18, h_step_24728, ↓reduceIte]
        exact this
      · refine (aux_sym_4249.AuxNs1028.AuxNs1232.card_le_of_finset_lem_64 (h_step_745 k) _).trans ?_
        refine (finset_card_le_lem_42 (hF.fld_1795 k.1) (h_step_26016 k.1)).trans ?_
        have := hτ k.1 h_step_24728
        push_cast at this ⊢
        exact this
  have h_step_31539 : ∀ k, Loc (fun ω => (((X k ω).val : ZMod (Q j : ℕ)), (X k ω).val / Ω k.1)) := fun k =>
    aux_lem_16242 h_step_36681.1 (fun v => (((v k).val : ZMod (Q j : ℕ)), (v k).val / Ω k.1))
  have h_step_13457 : ∀ k, Loc (fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1)) :=
    fun k => aux_lem_16242 hU.1 (fun v => ((((v k).1.val + (v k).2.1.val : ℕ) : ZMod (Q j : ℕ)), (v k).1.val / Ω k.1))
  have hx0 : (w.aux_decl_8 N t Ω (Q j) (A j) X).aux_sym_181 = 0 :=
    w.of_finset_lem_230 s (fun _ => t.toNNReal) _ (fun k _ => aux_eq_zero_lem_1234 W (h_step_31539 k))
  have h_step_13186 : (w.zmodFinsetDef_4 t Ω (Q j) (A j) X₁ E).aux_sym_181 = 0 :=
    w.of_finset_lem_230 s (fun _ => t.toNNReal) _ (fun k _ => aux_eq_zero_lem_1234 W (h_step_13457 k))
  have hy0 : (w.zmodNnrealDef_11 N J X).aux_sym_181 = 0 := by
    have : w.zmodNnrealDef_11 N J X = w.nnrealFinsetDef_6 (fun k : σ × Fin N => J k.1) (fun _ => 1) X := by
      simp only [AuxNs1686.zmodNnrealDef_11, AuxNs1686.nnrealFinsetDef_6, AuxNs1686.nnrealFinsetDef, one_smul]
    rw [this]
    exact w.of_nnreal_lem_455 _ _ h_step_36681
  have h_step_29681 : aux_sym_2804 (w.zmodNnrealDef_11 N J X) ≤ 2 * √sc.T * (Fintype.card (σ × Fin N) : ℝ) :=
    card_le_of_nnreal_lem_2 w sc (fun k : σ × Fin N => J k.1) X h_step_36681
  have h_step_705 : 0 ≤ aux_sym_2300 τ₀ aux_sym_1183 := Real.sqrt_nonneg _
  have hdist : dist (w.aux_decl_8 N t Ω (Q j) (A j) X) (w.zmodFinsetDef_4 t Ω (Q j) (A j) X₁ E) ≤
      (Fintype.card (σ × Fin N) : ℝ) * ((t.toNNReal : ℝ) * (2 * aux_sym_2300 τ₀ aux_sym_1183)) := by
    unfold AuxNs1686.aux_decl_8 AuxNs1686.zmodFinsetDef_4
    refine (dist_sum_le_of_finset_lem_2 _ _ _).trans ((Finset.sum_le_sum (g := fun _ => (t.toNNReal : ℝ) * (2 * aux_sym_2300 τ₀ aux_sym_1183)) fun k aux_sym_1427 => ?_).trans ?_)
    · exact (aux_sym_10020.dist_eq_of_nnreal_lem _ _ _).le.trans (mul_le_mul_of_nonneg_left (hk k aux_sym_1427) (by positivity))
    · rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_le_univ _
  have h_step_26612 : aux_sym_2300 τ₀ aux_sym_1183 ≤ 2 * e0 / aux_sym_1183 :=
    aux_le_lem_6175 (by rw [aux_sym_10464]; linarith) (by positivity)
      (by rw [he0]; exact one_div_le_one_div_of_le (by positivity) (le_self_pow₀ (by rw [aux_sym_10464]; linarith) (by norm_num))) (by positivity) le_rfl
  have hl := dist_le_lem_189 (w.A.pl (Q j)) hy0 hy0 hx0 h_step_13186
  rw [dist_self, zero_mul, add_zero] at hl
  have hlt := (abs_le.1 hl).2
  have aux_sym_9449 : 0 ≤ t := by rw [ht, expDef_80]; have := g.fld_2271; positivity
  have h_step_37723 : (t.toNNReal : ℝ) ≤ 2 * z * g.β := by
    rw [Real.coe_toNNReal _ aux_sym_9449, ht, expDef_80]
    have hn : (sc.n : ℝ) ≤ z := hM.aux_sym_9024
    have := g.fld_2271
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn this.le) hM.aux_sym_4968 (Real.exp_pos _).le
            (mul_nonneg (by linarith [hM.fld_935]) this.le)
      _ = 2 * z * g.β := by ring
  have aux_sym_7333 : (Fintype.card (σ × Fin N) : ℝ) = ((Fintype.card σ * N : ℕ) : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have h_step_35219 : ((Fintype.card σ * N : ℕ) : ℝ) ≤ S * sc.T := by
    push_cast
    have hN : (N : ℝ) ≤ sc.T := hF.aux_sym_9794.trans (by
      calc sc.T ^ (1 / 10 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
        _ = sc.T := Real.rpow_one _)
    exact mul_le_mul hF.card_le hN (by positivity) (by linarith)
  have aux_sym_8200 : aux_sym_2804 (w.zmodNnrealDef_11 N J X) * dist (w.aux_decl_8 N t Ω (Q j) (A j) X) (w.zmodFinsetDef_4 t Ω (Q j) (A j) X₁ E) ≤
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by
    rw [aux_sym_7333] at h_step_29681 hdist
    refine (mul_le_mul h_step_29681 hdist dist_nonneg (by positivity)).trans ?_
    refine le_trans ?_ (aux_le_lem_9194 hT hS1 (by linarith [hM.fld_935]) hM.aux_sym_7790 aux_sym_2784 g.fld_2271 (by positivity) h_step_35219)
    have hf2 : 2 * aux_sym_2300 τ₀ aux_sym_1183 ≤ 2 * (2 * (1 / (2 * sc.T) ^ 3) / (2 * sc.T)) := by
      have : 2 * e0 / aux_sym_1183 = 2 * (1 / (2 * sc.T) ^ 3) / (2 * sc.T) := by rw [he0, aux_sym_10464]
      linarith
    gcongr
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hM.fld_935])) g.fld_2271.le
  unfold AuxNs1686.auxDef_10495 at hlt ⊢
  linarith

end aux_sym_10207
