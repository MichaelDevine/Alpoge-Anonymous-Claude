module

public import Proofs.Measure.MeasureSubgroupFilter4
public import Proofs.Measure.MeasureIntegrableIntegralEq8

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_3844

theorem aux_le_lem_9818 {r D : ℝ} (h : ∀ N : ℕ, 0 < N → N * r ≤ D * √N) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((D / r) ^ 2)
  have pos : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
  have h₁ : D < √N * r := (div_lt_iff₀ hr).1 (Real.lt_sqrt_of_sq_lt hN)
  have h₂ := h N (Nat.cast_pos.1 pos)
  have h₃ := mul_lt_mul_of_pos_right h₁ (Real.sqrt_pos.2 pos)
  rw [mul_right_comm, Real.mul_self_sqrt pos.le] at h₃
  linarith

section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem aux_eq_lem_1292 {z : ℕ → X} {c : ℝ} (hc : 0 ≤ c) (hn : ∀ i, aux_sym_2804 (z i) = c)
    (h : ∀ N, aux_sym_6129 (aux_sym_5842 z N) (z N) = 0) (N : ℕ) : aux_sym_2804 (aux_sym_5842 z N) = c * √N := by
  have sq : aux_sym_2804 (aux_sym_5842 z N) ^ 2 = c ^ 2 * N := by
    induction N with
    | zero => simp [aux_sym_5842]
    | succ N ih => rw [aux_sym_5842, aux_eq_lem_15214, ih, hn, h]; push_cast; ring
  rw [← Real.sqrt_sq (aux_sym_6881 _), sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem AuxNs5943.aux_sym_5842 {𝒦 : Set X} (h : AuxNs5943 𝒦) {z : ℕ → X} {N : ℕ} (hz : ∀ i < N, z i ∈ 𝒦) : aux_sym_5842 z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ N ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz N (by omega))

variable [MulAction auxDef_4947 X] [IsIsometricSMul auxDef_4947 X] [SMulCommClass auxDef_4947 ℝ≥0 X]
theorem aux_lem_30020 {x : X} (g : ℕ → auxDef_4947) (h : ∀ N, aux_sym_6129 (aux_sym_5842 (fun i => g i • x) N) (g N • x) = 0) : AuxNs3846 x := by
  intro p hp
  refine aux_le_lem_9818 (D := aux_sym_2804 p * aux_sym_2804 x) fun N _ => ?_
  have hn : ∀ i, aux_sym_2804 (g i • x) = aux_sym_2804 x := fun i => by rw [aux_sym_2804, ← aux_sym_9332 (g i), _root_.dist_smul, aux_sym_2804]
  have h₁ := finset_sum_le_lem_19 p (fun i => g i • x) N
  have h₂ : ∀ i, aux_sym_6129 p (g i • x) = aux_sym_6129 x p := fun i => by rw [← hp (g i), aux_sym_5245, hp, aux_sym_876]
  simp only [h₂, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc, ← aux_eq_lem_1292 (aux_sym_6881 x) hn h]
  exact h₁.trans ((le_abs_self _).trans (aux_le_lem_2748 _ _))

theorem aux_le_lem_1232 {I σ J} (h : AuxNs6822 ∅ I σ J) {x : X} (hN : AuxNs3846 x) (hx : AuxNs6681 I x) {N : ℕ}
    (pos : 0 < N) : aux_sym_2804 (aux_sym_5842 (fun i => σ i • x) N) ≤ aux_sym_2804 x * √N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 pos
  have h₁ := dist_le_lem_334 h (u := x) (by simpa using hx) pos
  rw [eq_of_finset_lem_108 hx, (aux_iff_lem_2107 x).1 hN, ← aux_sym_2804, aux_sym_1581, aux_eq_lem_14871, NNReal.coe_inv, NNReal.coe_natCast, mul_pow, inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h₁
  refine (pow_le_pow_iff_left₀ (aux_sym_6881 _) (mul_nonneg (aux_sym_6881 _) (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hN'.le]
  refine h₁.trans_eq ?_
  field_simp
end Cone

variable {K : Type} [Field K] {W : AuxStruct53 K} {ι : Type} [Fintype ι]

theorem aux_eq_zero_lem_1856 {x : W.M.F} (h : AuxNs3846 x) : x.aux_sym_181 = 0 := by
  have inv : ∀ c, aux_sym_6945 (aux_sym_6440.const c : W.M.F) := fun c g =>
    aux_sym_6440.aux_eq_lem_8661 _ (W.fld_1840 g Unit) ((W.act.hom g).app Unit).map_top' c
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  rw [aux_sym_876, aux_sym_6440.aux_eq_lem_2372] at h₁ h₂
  linarith

theorem finset_sum_le_lem_100 (z : ℕ → W.M.F) (S : W.M.Sub ι) (N : ℕ) :
    ∑ i ∈ Finset.range N, aux_sym_6865 (z i) S ≤ aux_sym_6865 (aux_sym_5842 z N) S := by
  induction N with
  | zero =>
    have e : auxDef_6692 (0 : W.M.F) S = 0 := funext fun a => by
      rw [auxDef_6692, aux_sym_6440.aux_sym_8603]; split_ifs <;> simp [aux_eq_zero_lem_1398]
    simp [aux_sym_5842, aux_sym_6865, e]
  | succ N ih => rw [Finset.sum_range_succ, aux_sym_5842]; linarith [aux_le_lem_7204 (aux_sym_5842 z N) (z N) S]

theorem aux_eq_lem_16088 (g : auxDef_4947) (x : W.M.F) (S : W.M.Sub ι) : aux_sym_6865 (g • x) ((W.act.hom g).app ι S) = aux_sym_6865 x S := by
  simp only [aux_sym_6865, auxDef_6692, W.aux_eq_lem_22, W.aux_sym_4406, ← AuxStruct26.Hom.aux_eq_lem_1114, ← AuxStruct26.Hom.aux_eq_lem_2067, W.fld_1840]

theorem of_finset_lem_295 {I : Finset aux_sym_247} {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) : AuxNs6681 I (W.F x) := fun g _ hg hd => by
  rw [W.aux_eq_lem_22, W.aux_eq_lem_11722 g ⟨I, h⟩, h.aux_eq_lem_4608 hg hd.symm]

theorem eq_of_finset_lem_128 {I : Finset aux_sym_247} {S : W.M.Sub ι} (hS : AuxStruct26.AuxNs457 (finsetDef_246 W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g : auxDef_4947) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι S = S := by
  have two : ∀ {ι : Type} [Fintype ι] {A B : W.M.Sub ι},
      (∃ I', Disjoint I I' ∧ ∀ (g : auxDef_4947) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι A = A) →
      (∃ I', Disjoint I I' ∧ ∀ (g : auxDef_4947) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι B = B) →
      ∃ I', Disjoint I I' ∧ ∀ (g : auxDef_4947) J, Renaming g.1 J → Disjoint I' J →
        (W.act.hom g).app ι A = A ∧ (W.act.hom g).app ι B = B := fun ⟨I₁, d₁, h₁⟩ ⟨I₂, d₂, h₂⟩ =>
    ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, fun g J hg hd =>
      ⟨h₁ g J hg (Finset.disjoint_union_left.1 hd).1, h₂ g J hg (Finset.disjoint_union_left.1 hd).2⟩⟩
  induction hS with
  | gen h =>
    obtain ⟨I', hd, x, a, -, hx, rfl⟩ := h
    exact ⟨I', hd, fun g J hg aux_sym_5952 => congrArg (aux_sym_6440.step · a) (of_finset_lem_295 hx g J hg aux_sym_5952)⟩
  | bot => exact ⟨∅, by simp, fun g _ _ _ => AuxStruct26.Hom.aux_sym_7875 _⟩
  | inf _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [AuxStruct26.Hom.aux_eq_lem_2067, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | sup _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [AuxStruct26.Hom.aux_sym_1511, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | map t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [AuxStruct26.Hom.aux_sym_2216, h.2 g J hg hd]⟩
  | comap t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [AuxStruct26.Hom.matrix_fld_24, h.2 g J hg hd]⟩

theorem le_of_finset_lem_90 {I : Finset aux_sym_247} {x : W.M.F} (hN : AuxNs3846 x) (hx : AuxNs6681 I x) {S : W.M.Sub ι}
    (hS : AuxStruct26.AuxNs457 (finsetDef_246 W I) ι S) : aux_sym_6865 x S ≤ 0 := by
  obtain ⟨I', hd, fix⟩ := eq_of_finset_lem_128 hS
  obtain ⟨σ, J, hσ, aux_sym_5952⟩ := aux_lem_8330 (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, le⟩ := aux_le_lem_7973 S
  refine aux_le_lem_9818 (D := C * aux_sym_2804 x) fun N pos => ?_
  have e : ∀ i, aux_sym_6865 (σ i • x) S = aux_sym_6865 x S := fun i => by
    rw [← aux_eq_lem_16088 (σ i) x S,
      fix (σ i) _ (hσ.aux_sym_8974 i).renaming.1 (Finset.disjoint_union_right.2 ⟨hd.symm, (aux_sym_5952 i).symm⟩)]
  have h₁ := finset_sum_le_lem_100 (fun i => σ i • x) S N
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc]
  exact h₁.trans ((le _).trans (mul_le_mul_of_nonneg_left (aux_le_lem_1232 hσ hN hx pos) hC))

theorem eq_zero_of_finset_lem_50 {I : Finset aux_sym_247} {x : W.M.F} (hN : AuxNs3846 x) (hx : AuxNs6681 I x)
    (ind : ∀ U ∈ finsetDef_246 W I, aux_sym_6129 (aux_sym_6440.aux_sym_294 U) x = 0) {S : W.M.Sub ι} (hS : AuxStruct26.AuxNs457 (finsetDef_246 W I) ι S) :
    aux_sym_6865 x S = 0 :=
  aux_eq_zero_lem_1644 (aux_eq_zero_lem_1856 hN) (fun _ _ _ h => le_of_finset_lem_90 hN hx h) (fun U hU => by rw [aux_eq_lem_8702, ind U hU]) hS

theorem aux_eq_zero_lem_1630 {I : Finset aux_sym_247} {x y : W.M.F} (hN : AuxNs3846 x) (hx : AuxNs6681 I x)
    (ind : ∀ U ∈ finsetDef_246 W I, aux_sym_6129 (aux_sym_6440.aux_sym_294 U) x = 0) (hy : AuxNs1285 W I y) : aux_sym_6129 x y = 0 :=
  aux_eq_zero_lem_1334 (aux_eq_zero_lem_1856 hN) (fun _ hS => eq_zero_of_finset_lem_50 hN hx ind hS) hy

theorem aux_eq_lem_5841 {U : W.M.Sub Unit} {x : W.M.F} (h : ∀ a, aux_sym_6360 (U ⊓ x.step a) = aux_sym_6360 U * aux_sym_6360 (x.step a)) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 U) x = aux_sym_6360 U * x.aux_sym_181 := by
  have top : aux_sym_6360 (⊤ : W.M.Sub Unit) = 1 := W.mass
  rw [← one_mul x.aux_sym_181, ← aux_sym_6440.aux_eq_lem_2372, ← aux_sym_6440.aux_eq_lem_4087, aux_sym_6440.integral_le_lem_47, aux_sym_6440.integral_le_lem_47,
    ← integral_const_mul]
  simp only [aux_eq_lem_4150, h, top, top_inf_eq, mul_sub, mul_ite, mul_one, mul_zero]

end aux_sym_4249.aux_sym_1256
