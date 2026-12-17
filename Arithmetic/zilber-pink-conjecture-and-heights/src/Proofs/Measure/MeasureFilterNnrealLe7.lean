module

public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureIntegrableIntegralEq52

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_3844

theorem aux_le_lem_9818 {r D : ℝ} (h : ∀ N : ℕ, 0 < N → N * r ≤ D * √N) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((D / r) ^ 2)
  have aux_sym_6804 : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
  have hs : D / r < √N :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rwa [Real.sq_sqrt aux_sym_6804.le])
  have hD : D < √N * r := (div_lt_iff₀ hr).1 hs
  have e := Real.mul_self_sqrt aux_sym_6804.le
  have := h N (by exact_mod_cast aux_sym_6804)
  nlinarith [mul_lt_mul_of_pos_left hD (Real.sqrt_pos.2 aux_sym_6804)]
section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem aux_eq_lem_1292 {z : ℕ → X} {c : ℝ} (hc : 0 ≤ c) (hn : ∀ i, aux_sym_2804 (z i) = c)
    (h : ∀ N, aux_sym_6129 (aux_sym_5842 z N) (z N) = 0) (N : ℕ) : aux_sym_2804 (aux_sym_5842 z N) = c * √N := by
  induction N with
  | zero => simp [aux_sym_5842, aux_sym_2804]
  | succ n ih =>
    have e : aux_sym_2804 (aux_sym_5842 z (n + 1)) ^ 2 = (c * √(n + 1 : ℕ)) ^ 2 := by
      rw [aux_sym_5842, aux_eq_lem_15214, ih, h, hn, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      ring
    exact (pow_left_inj₀ (aux_sym_6881 _) (mul_nonneg hc (Real.sqrt_nonneg _)) two_ne_zero).1 e
theorem AuxNs5943.aux_sym_5842 {𝒦 : Set X} (h : AuxNs5943 𝒦) {z : ℕ → X} {N : ℕ}
    (hz : ∀ i < N, z i ∈ 𝒦) : aux_sym_5842 z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ n ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz n (by omega))
variable [MulAction auxDef_4947 X] [IsIsometricSMul auxDef_4947 X] [SMulCommClass auxDef_4947 ℝ≥0 X]
theorem aux_lem_30020 {x : X} (g : ℕ → auxDef_4947)
    (h : ∀ N, aux_sym_6129 (aux_sym_5842 (fun i => g i • x) N) (g N • x) = 0) : AuxNs3846 x := fun p hp => by
  have hn : ∀ i, aux_sym_2804 (g i • x) = aux_sym_2804 x := fun i => by
    rw [aux_sym_2804, aux_sym_2804, ← dist_smul (g i) x 0, aux_sym_9332]
  have e : ∀ i, aux_sym_6129 p (g i • x) = aux_sym_6129 x p := fun i => by rw [aux_sym_876, ← aux_sym_5245 (g i) x p, hp]
  refine aux_le_lem_9818 (D := aux_sym_2804 x * aux_sym_2804 p) fun N _ => ?_
  have h₁ := finset_sum_le_lem_19 p (fun i => g i • x) N
  have h₂ := aux_le_lem_2748 p (aux_sym_5842 (fun i => g i • x) N)
  rw [aux_eq_lem_1292 (aux_sym_6881 x) hn h N] at h₂
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  nlinarith [le_abs_self (aux_sym_6129 p (aux_sym_5842 (fun i => g i • x) N))]
theorem aux_le_lem_1232 {I σ J} (h : AuxNs6822 ∅ I σ J) {x : X} (hN : AuxNs3846 x)
    (hx : AuxNs6681 I x) {N : ℕ} (pos : 0 < N) :
    aux_sym_2804 (aux_sym_5842 (fun i => σ i • x) N) ≤ aux_sym_2804 x * √N := by
  have hm := dist_le_lem_334 h (u := x) (by simpa using hx) pos
  rw [eq_of_finset_lem_108 hx, (aux_iff_lem_2107 x).1 hN, ← aux_sym_2804, aux_sym_1581, aux_eq_lem_14871] at hm
  have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast pos
  push_cast at hm
  rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) aux_sym_6804] at hm
  rw [← Real.sqrt_sq (aux_sym_6881 x), ← Real.sqrt_mul (sq_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
end Cone

variable {K : Type} [Field K] {W : AuxStruct53 K} {ι : Type} [Fintype ι]

theorem aux_eq_zero_lem_1856 {x : W.M.F} (h : AuxNs3846 x) : x.aux_sym_181 = 0 := by
  have e : ∀ c : ℝ, aux_sym_6129 x ((0 : W.M.F).aux_sym_366 c) = c * x.aux_sym_181 := fun c => by
    rw [aux_sym_6440.aux_eq_lem_12527]; simp
  have inv : ∀ c : ℝ, aux_sym_6945 ((0 : W.M.F).aux_sym_366 c) := fun c g => by
    rw [W.aux_eq_lem_22, W.aux_eq_lem_2644, W.aux_sym_4690]
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  rw [e] at h₁ h₂
  linarith
theorem finset_sum_le_lem_100 (z : ℕ → W.M.F) (S : W.M.Sub ι) (N : ℕ) :
    ∑ i ∈ Finset.range N, aux_sym_6865 (z i) S ≤ aux_sym_6865 (aux_sym_5842 z N) S := by
  have h_step_49043 : aux_sym_6865 (0 : W.M.F) S = 0 := by
    cases isEmpty_or_nonempty ι
    · simp [aux_sym_6865, aux_eq_zero_lem_2044]
    · rw [card_eq_lem_163, aux_iff_lem_479.1 ((aux_eq_lem_15044 ι 0).trans (aux_iff_lem_479.2 rfl)), aux_eq_zero_lem_235,
        mul_zero]
  induction N with
  | zero => rw [Finset.sum_range_zero]; exact h_step_49043.symm.le
  | succ n ih =>
    rw [Finset.sum_range_succ, aux_sym_5842]
    linarith [aux_le_lem_7204 (aux_sym_5842 z n) (z n) S]
theorem aux_eq_lem_16088 (g : auxDef_4947) (x : W.M.F) (S : W.M.Sub ι) :
    aux_sym_6865 (g • x) ((W.act.hom g).app ι S) = aux_sym_6865 x S := by
  have e : auxDef_6692 (g • x) ((W.act.hom g).app ι S) = auxDef_6692 x S := funext fun a => by
    rw [auxDef_6692, auxDef_6692, aux_eq_lem_12783, ← AuxStruct26.Hom.aux_eq_lem_1114, ← AuxStruct26.Hom.aux_eq_lem_2067, W.fld_1840, W.fld_1840]
  simp only [aux_sym_6865, e]
theorem of_finset_lem_295 {I : Finset aux_sym_247} {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) : AuxNs6681 I (W.F x) :=
  of_finset_lem_247 h
theorem eq_of_finset_lem_128 {I : Finset aux_sym_247} {S : W.M.Sub ι} (hS : AuxStruct26.AuxNs457 (finsetDef_246 W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g : auxDef_4947) J, Renaming g.1 J → Disjoint I' J →
      (W.act.hom g).app ι S = S := by
  have key : ∃ I', Disjoint I I' ∧ AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 W.F I') ι S := by
    induction hS with
    | gen hU => obtain ⟨I', hd, hU⟩ := hU; exact ⟨I', hd, .gen hU⟩
    | bot => exact ⟨∅, Finset.disjoint_empty_right _, .bot _⟩
    | inf _ _ a b | sup _ _ a b =>
      obtain ⟨I₁, d₁, a⟩ := a
      obtain ⟨I₂, d₂, b⟩ := b
      refine ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, ?_⟩
      constructor
      exacts [a.mono fun _ hU => .gen (subset_of_finset_lem_5 (by simp) hU),
        b.mono fun _ hU => .gen (subset_of_finset_lem_5 (by simp) hU)]
    | map t _ a => obtain ⟨I', d, a⟩ := a; exact ⟨I', d, a.map t⟩
    | comap t _ a => obtain ⟨I', d, a⟩ := a; exact ⟨I', d, a.comap t⟩
  obtain ⟨I', hd, hw⟩ := key
  exact ⟨I', hd, fun g J hg aux_sym_5952 => AuxStruct26.Hom.aux_eq_lem_9532 (W.act.hom g) (ψ := AuxStruct26.Hom.aux_decl_6 _)
    (fun U hU => eq_of_finset_lem_263 hg aux_sym_5952.symm hU) hw⟩
theorem le_of_finset_lem_90 {I : Finset aux_sym_247} {x : W.M.F} (hN : AuxNs3846 x) (hx : AuxNs6681 I x) {S : W.M.Sub ι}
    (hS : AuxStruct26.AuxNs457 (finsetDef_246 W I) ι S) : aux_sym_6865 x S ≤ 0 := by
  obtain ⟨I', hd, fix⟩ := eq_of_finset_lem_128 hS
  obtain ⟨σ, J, hc, aux_sym_5952⟩ := aux_lem_8330 (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, hfv⟩ := aux_le_lem_7973 S
  have e : ∀ i, aux_sym_6865 (σ i • x) S = aux_sym_6865 x S := fun i => by
    rw [← aux_eq_lem_16088 (σ i) x S, fix (σ i) _ (hc.aux_sym_8974 i).renaming.1
      (Finset.disjoint_union_right.2 ⟨hd.symm, (aux_sym_5952 i).symm⟩)]
  refine aux_le_lem_9818 (D := C * aux_sym_2804 x) fun N aux_sym_6804 => ?_
  have h₁ := finset_sum_le_lem_100 (fun i => σ i • x) S N
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  linarith [hfv (aux_sym_5842 (fun i => σ i • x) N),
    mul_le_mul_of_nonneg_left (aux_le_lem_1232 hc hN hx aux_sym_6804) hC]
theorem eq_zero_of_finset_lem_50 {I : Finset aux_sym_247} {x : W.M.F} (hN : AuxNs3846 x) (hx : AuxNs6681 I x)
    (ind : ∀ U ∈ finsetDef_246 W I, aux_sym_6129 (aux_sym_6440.aux_sym_294 U) x = 0) {S : W.M.Sub ι}
    (hS : AuxStruct26.AuxNs457 (finsetDef_246 W I) ι S) : aux_sym_6865 x S = 0 :=
  aux_eq_zero_lem_1644 (aux_eq_zero_lem_1856 hN) (fun _ _ _ hS' => le_of_finset_lem_90 hN hx hS')
    (fun U hU => (aux_eq_lem_8702 x U).trans (ind U hU)) hS
theorem aux_eq_zero_lem_1630 {I : Finset aux_sym_247} {x y : W.M.F} (hN : AuxNs3846 x) (hx : AuxNs6681 I x)
    (ind : ∀ U ∈ finsetDef_246 W I, aux_sym_6129 (aux_sym_6440.aux_sym_294 U) x = 0) (hy : AuxNs1285 W I y) : aux_sym_6129 x y = 0 :=
  aux_eq_zero_lem_1334 (aux_eq_zero_lem_1856 hN) (fun _ hS => eq_zero_of_finset_lem_50 hN hx ind hS) hy
theorem aux_eq_lem_5841 {U : W.M.Sub Unit} {x : W.M.F}
    (h : ∀ a, aux_sym_6360 (U ⊓ x.step a) = aux_sym_6360 U * aux_sym_6360 (x.step a)) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 U) x = aux_sym_6360 U * x.aux_sym_181 := by
  have e : ∀ a, auxDef_6692 x U a = aux_sym_6360 U * auxDef_6692 x (⊤ : W.M.Sub Unit) a := fun a => by
    simp only [auxDef_6692, AuxStruct26.Sub.aux_eq_lem_16223, top_inf_eq, h, aux_sym_3844.aux_eq_lem_930, Fintype.card_unit, Nat.cast_one,
      one_mul, W.mass]
    split_ifs <;> ring
  have e' : aux_sym_6865 x U = aux_sym_6360 U * aux_sym_6865 x (⊤ : W.M.Sub Unit) := by simp only [aux_sym_6865, e, integral_const_mul]
  rw [← aux_eq_lem_8702, e', card_eq_lem_94]
  simp
end aux_sym_4249.aux_sym_1256
