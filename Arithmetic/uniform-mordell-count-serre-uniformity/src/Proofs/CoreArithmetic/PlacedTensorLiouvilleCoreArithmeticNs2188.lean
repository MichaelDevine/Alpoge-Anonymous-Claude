module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSumLe474
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2846

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace LogPlacedTensorCost
variable {P : Type} (F : LogPlacedTensorCost P)

def CoreArithmeticNs2188 (O : Option TensorLiouvilleNs156) (F : LogPlacedTensorCost P) : Prop := ∀ O' ∈ O, F.TensorLiouvilleNs16 O'

private theorem CoreArithmeticNs2188.tensorLiouvilleDef_10 {Q : Type} {O : Option TensorLiouvilleNs156} {F : LogPlacedTensorCost P} (hF : F.CoreArithmeticNs2188 O) (f : Q → P) :
    (F.tensorLiouvilleDef_10 f).CoreArithmeticNs2188 O := fun O' h => TensorLiouvilleNs16.tensorLiouvilleDef_10 (hF O' h) f

private theorem sum_le_lem_1544 {Z Ω : Type} [Fintype Ω] {O : Option TensorLiouvilleNs156} (hF : F.CoreArithmeticNs2188 O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : LogPlacedTensorCost (P ⊕ Z), G.CoreArithmeticNs2188 O ∧ G.tensorLiouvilleDef_10 Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  have ext : ∃ G : LogPlacedTensorCost (P ⊕ Z), G.CoreArithmeticNs2188 O ∧ G.tensorLiouvilleDef_10 Sum.inl = F ∧
      ∀ x : CoreArithmeticNs444 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.tensorLiouvilleDef_10 (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.sum_le_lem_132 w hw hw1 σ).imp fun _ h => ⟨by simp [CoreArithmeticNs2188], h⟩
    | some O =>
      exact (F.sum_le_lem_630 O (hF O rfl) w hw hw1 σ).imp fun _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, h.2⟩
  obtain ⟨G, hG, tensorLiouvilleDef_128, hle⟩ := ext
  refine ⟨G, hG, tensorLiouvilleDef_128, fun a b => ?_⟩
  refine (div_le_div_of_nonneg_right (hle (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := Bool) univ) ![a, b]))
    (Real.log_nonneg one_le_two)).trans_eq ?_
  rw [sum_div]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_div_assoc, ← F.tensor_liouville_eq_lem_166]
  rfl

private noncomputable def IsSumExistsPred70 (N : ℕ) (ω : Fin N) (z : P × P × ℝ) : P :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem tendstoCardNcardDef {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s : ℝ, r ≤ s ∧ s ≤ r + 1 / N ∧ ∀ a b : ℝ,
      ∑ ω : Fin N, (1 / N : ℝ) * (if ω.val < ⌈r * N⌉₊ then a else b) = s * a + (1 - s) * b := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : ⌈r * N⌉₊ ≤ N := Nat.ceil_le.2 (mul_le_of_le_one_left hN'.le hr.2)
  refine ⟨⌈r * N⌉₊ / N, (le_div_iff₀ hN').2 (Nat.le_ceil _), ?_, fun a b => ?_⟩
  · rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hr.1 hN'.le)).le
  · have hsplit : ∀ ω : Fin N, (if ω.val < ⌈r * N⌉₊ then a else b) =
        b + if ω.val < ⌈r * N⌉₊ then a - b else 0 := fun ω => by split_ifs <;> ring
    simp only [hsplit]
    rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, Fin.card_filter_val_lt, min_eq_right hk,
      card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    field_simp
    ring

private def ArtinGaloisStruct12 : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

private noncomputable def finrankExpDef : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z => F.d z.1 z.2.1

private theorem core_arithmetic_le_lem_1314 (N : ℕ) (ω : Fin N) (a : P ⊕ P × P × ℝ) :
    F.d (ArtinGaloisStruct12 a) (Sum.elim id (IsSumExistsPred70 N ω) a) ≤ F.finrankExpDef a := by
  rcases a with p | ⟨p, q, r⟩
  · simp [ArtinGaloisStruct12, finrankExpDef, F.tensor_liouville_eq_zero_lem_36]
  · simp only [ArtinGaloisStruct12, finrankExpDef, IsSumExistsPred70, Sum.elim_inr]
    split_ifs
    exacts [le_rfl, (F.tensor_liouville_eq_zero_lem_36 p).trans_le (F.tensor_liouville_eq_zero_lem_14 p q)]

private theorem core_arithmetic_le_lem_4166 {O : Option TensorLiouvilleNs156} (hF : F.CoreArithmeticNs2188 O) {N : ℕ} (hN : 0 < N) :
    ∃ G : LogPlacedTensorCost (P ⊕ P × P × ℝ), G.CoreArithmeticNs2188 O ∧ G.tensorLiouvilleDef_10 Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.finrankExpDef a + F.d (ArtinGaloisStruct12 a) (ArtinGaloisStruct12 b) + F.finrankExpDef b) ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw1 : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by simp [hN'.ne']
  obtain ⟨G, hG, tensorLiouvilleDef_128, hle⟩ := F.sum_le_lem_1544 hF (fun _ : Fin N => 1 / N) (fun _ => by positivity) hw1 (IsSumExistsPred70 N)
  refine ⟨G, hG, tensorLiouvilleDef_128, fun a b => ?_, fun p q r hr => ?_⟩
  · refine ((hle a b).trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity))).trans_eq
      (by rw [← sum_mul, hw1, one_mul])
    have ha := F.core_arithmetic_le_lem_1314 N ω a
    have hb := F.core_arithmetic_le_lem_1314 N ω b
    have t₁ := F.tensor_liouville_le_lem_212 (Sum.elim id (IsSumExistsPred70 N ω) a) (ArtinGaloisStruct12 a) (Sum.elim id (IsSumExistsPred70 N ω) b)
    have t₂ := F.tensor_liouville_le_lem_212 (ArtinGaloisStruct12 a) (ArtinGaloisStruct12 b) (Sum.elim id (IsSumExistsPred70 N ω) b)
    rw [F.log_card_ne_zero_lem] at ha
    linarith
  · obtain ⟨s, hs₁, hs₂, hs⟩ := tendstoCardNcardDef hN hr
    have h₁ := hle (.inl p) (.inr (p, q, r))
    have h₂ := hle (.inr (p, q, r)) (.inl q)
    simp only [Sum.elim_inl, Sum.elim_inr, id, IsSumExistsPred70, apply_ite (F.d p), apply_ite (F.d · q), F.tensor_liouville_eq_zero_lem_36, hs] at h₁ h₂
    have hd := F.tensor_liouville_eq_zero_lem_14 p q
    constructor <;> nlinarith

theorem core_arithmetic_mem_lem_1072 (O : Option TensorLiouvilleNs156) (hF : F.CoreArithmeticNs2188 O) :
    ∃ G : LogPlacedTensorCost (P ⊕ P × P × ℝ), G.CoreArithmeticNs2188 O ∧ G.tensorLiouvilleDef_10 Sum.inl = F ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG tensorLiouvilleDef_128 supp_coeff_le_of_mvpoly_poly_lem_80 log_height_le_lem_26 using fun n : ℕ => F.core_arithmetic_le_lem_4166 hF n.succ_pos
  obtain ⟨H, hH, absDef_164⟩ := tendsto_eventually_lem_12 (hyperfilter ℕ) G fun a b => ⟨_, .of_forall fun n => supp_coeff_le_of_mvpoly_poly_lem_80 n a b⟩
  have h_step_hyp_49330 : H.tensorLiouvilleDef_10 Sum.inl = F := by
    ext x
    refine tendsto_nhds_unique (hH { x with y := Sum.inl ∘ x.y }) (tendsto_const_nhds.congr fun n => ?_)
    rw [← tensorLiouvilleDef_128 n]
    rfl
  refine ⟨H, fun O' h => absDef_164 O' (.of_forall fun n => hG n O' h), h_step_hyp_49330, fun p q r hr => ?_⟩
  have h_sum_hyp_8 : Tendsto (fun n : ℕ => (r + 1 / (n.succ : ℝ)) * F.d p q) (hyperfilter ℕ) (𝓝 ((r + 0) * F.d p q)) := by
    refine ((tendsto_const_nhds.add ?_).mul_const _).mono_left Nat.hyperfilter_le_atTop
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h₁ := le_of_tendsto_of_tendsto' (tendsto_eq_lem_152 hH _ _) h_sum_hyp_8 fun n => (log_height_le_lem_26 n p q r hr).1
  have h₂ := le_of_tendsto' (tendsto_eq_lem_152 hH _ _) fun n => (log_height_le_lem_26 n p q r hr).2
  have det_eq_lem_342 := H.tensor_liouville_le_lem_212 (.inl p) (.inr (p, q, r)) (.inl q)
  rw [← H.tensor_liouville_eq_lem_166, h_step_hyp_49330] at det_eq_lem_342
  constructor <;> linarith

private inductive LinearRecurrenceNs8 (P : Type) : Type
  | of (p : P)
  | polynomial_rings_eq_lem_2166 (a b : LinearRecurrenceNs8 P) (r : ℝ)

private def LinearRecurrenceNs8.depth : LinearRecurrenceNs8 P → ℕ
  | .of _ => 0
  | .polynomial_rings_eq_lem_2166 a b _ => max a.depth b.depth + 1

private def LinearRecurrenceNs8.absDef_2 : LinearRecurrenceNs8 P → P
  | .of p => p
  | .polynomial_rings_eq_lem_2166 a _ _ => a.absDef_2

private def LinearRecurrenceNs8.convex_measure_prop_lem (n : ℕ) : LinearRecurrenceNs8 P → LinearRecurrenceNs8 P ⊕ LinearRecurrenceNs8 P × LinearRecurrenceNs8 P × ℝ
  | .of p => .inl (.of p)
  | .polynomial_rings_eq_lem_2166 a b r => if max a.depth b.depth + 1 ≤ n then .inl (.polynomial_rings_eq_lem_2166 a b r) else .inr (a, b, r)

private theorem LinearRecurrenceNs8.abs_eq_lem_902 {n : ℕ} {t : LinearRecurrenceNs8 P} (h : t.depth ≤ n) : t.convex_measure_prop_lem n = .inl t := by
  cases t with
  | of p => rfl
  | polynomial_rings_eq_lem_2166 a b r => exact ite_eq_left h

private def WittSubspaceMainNs (n : ℕ) (H K : LogPlacedTensorCost (LinearRecurrenceNs8 P)) : Prop :=
  ∀ x : CoreArithmeticNs444 (LinearRecurrenceNs8 P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem WittSubspaceMainNs.core_arithmetic_eq_lem_132 {n : ℕ} {H K : LogPlacedTensorCost (LinearRecurrenceNs8 P)} (h : WittSubspaceMainNs n H K) {a b : LinearRecurrenceNs8 P} (ha : a.depth ≤ n)
    (hb : b.depth ≤ n) : H.d a b = K.d a b :=
  congrArg (· / Real.log 2) (h (core_arithmetic_eq_lem_4396 _ ![a, b]) fun v => by fin_cases v <;> assumption)

private theorem convex_measure_exists_lem_156 {O : Option TensorLiouvilleNs156} (n : ℕ) (H : {H : LogPlacedTensorCost (LinearRecurrenceNs8 P) // H.CoreArithmeticNs2188 O}) :
    ∃ K : {H : LogPlacedTensorCost (LinearRecurrenceNs8 P) // H.CoreArithmeticNs2188 O}, WittSubspaceMainNs n K.1 H.1 ∧
      ∀ a b : LinearRecurrenceNs8 P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.polynomial_rings_eq_lem_2166 a b r) = r * H.1.d a b ∧ K.1.d (.polynomial_rings_eq_lem_2166 a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, tensorLiouvilleDef_128, log_height_le_lem_26⟩ := H.1.core_arithmetic_mem_lem_1072 O H.2
  refine ⟨⟨G.tensorLiouvilleDef_10 (LinearRecurrenceNs8.convex_measure_prop_lem n), hG.tensorLiouvilleDef_10 _⟩, fun x hx => ?_, fun a b hn r hr => ?_⟩
  · have hy : LinearRecurrenceNs8.convex_measure_prop_lem n ∘ x.y = Sum.inl ∘ x.y := funext fun v => LinearRecurrenceNs8.abs_eq_lem_902 (hx v)
    rw [← tensorLiouvilleDef_128]
    exact congrArg (fun y => G.val { x with y := y }) hy
  · have hnew : (LinearRecurrenceNs8.polynomial_rings_eq_lem_2166 a b r).convex_measure_prop_lem n = .inr (a, b, r) := ite_eq_right (by omega)
    simp only [tensor_liouville_eq_lem_166, hnew, LinearRecurrenceNs8.abs_eq_lem_902 (show a.depth ≤ n by omega),
      LinearRecurrenceNs8.abs_eq_lem_902 (show b.depth ≤ n by omega)]
    exact log_height_le_lem_26 a b r hr

theorem CoreArithmeticStruct190 (O : Option TensorLiouvilleNs156) (hF : F.CoreArithmeticNs2188 O) :
    ∃ (Q : Type) (G : ConvexMeasureNs1390 Q) (i : P → Q), G.toLogPlacedTensorCost.tensorLiouvilleDef_10 i = F ∧ G.toLogPlacedTensorCost.CoreArithmeticNs2188 O := by
  choose next h_step_hyp_48690 log_height_le_lem_26 using convex_measure_exists_lem_156 (P := P) (O := O)
  let S : ℕ → {H : LogPlacedTensorCost (LinearRecurrenceNs8 P) // H.CoreArithmeticNs2188 O} := Nat.rec ⟨F.tensorLiouvilleDef_10 LinearRecurrenceNs8.absDef_2, hF.tensorLiouvilleDef_10 _⟩ next
  have schemes_curves_eq_lem_248 : ∀ n m, n ≤ m → WittSubspaceMainNs n (S m).1 (S n).1 := fun n m h x hx => by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (h_step_hyp_48690 m (S m) x fun v => (hx v).trans h).trans ih
  obtain ⟨G, zmodDef_48, absDef_164⟩ := tensor_liouville_eventually_of_tendsto_lem (l := atTop) (fun n => (S n).1)
    (fun x => (S (univ.sup fun v => (x.y v).depth)).1.val x) fun x => tendsto_const_nhds.congr' <|
      (eventually_ge_atTop _).mono fun m hm =>
        (schemes_curves_eq_lem_248 _ m hm x fun v => le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  have hG : ∀ n, WittSubspaceMainNs n G (S n).1 := fun n x hx => by
    rw [zmodDef_48]
    exact (schemes_curves_eq_lem_248 _ n (Finset.sup_le fun v _ => hx v) x fun v =>
      le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  refine ⟨LinearRecurrenceNs8 P, ⟨G, LinearRecurrenceNs8.polynomial_rings_eq_lem_2166, fun a b r hr => ?_⟩, LinearRecurrenceNs8.of, ?_,
    fun O' h => absDef_164 O' (.of_forall fun n => (S n).2 O' h)⟩
  · have ha := le_max_left a.depth b.depth
    have hb := le_max_right a.depth b.depth
    rw [(hG _).core_arithmetic_eq_lem_132 ha hb, (hG _).core_arithmetic_eq_lem_132 (b := .polynomial_rings_eq_lem_2166 a b r) (Nat.le_succ_of_le ha) le_rfl,
      (hG _).core_arithmetic_eq_lem_132 (a := .polynomial_rings_eq_lem_2166 a b r) le_rfl (Nat.le_succ_of_le hb)]
    exact log_height_le_lem_26 _ (S _) a b rfl r hr
  · ext x
    exact hG 0 { x with y := LinearRecurrenceNs8.of ∘ x.y } fun _ => le_rfl

theorem IsAbsExistsPred14 : ∃ (Q : Type) (G : ConvexMeasureNs1390 Q) (i : P → Q), G.toLogPlacedTensorCost.tensorLiouvilleDef_10 i = F :=
  let ⟨Q, G, i, h, _⟩ := F.CoreArithmeticStruct190 none (by simp [CoreArithmeticNs2188]); ⟨Q, G, i, h⟩

theorem CoreArithmeticStruct366 {O : TensorLiouvilleNs156} (hF : F.TensorLiouvilleNs16 O) :
    ∃ (Q : Type) (G : ConvexMeasureNs1390 Q) (i : P → Q), G.toLogPlacedTensorCost.tensorLiouvilleDef_10 i = F ∧ G.TensorLiouvilleNs16 O :=
  let ⟨Q, G, i, h, h'⟩ := F.CoreArithmeticStruct190 (some O) (fun _ h => Option.some.inj h ▸ hF); ⟨Q, G, i, h, h' O rfl⟩

end LogPlacedTensorCost

end PlacedTensorLiouville
