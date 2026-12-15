module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSumLe630
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2846Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace LogPlacedTensorCost
variable {P : Type} (F : LogPlacedTensorCost P)

def CoreArithmeticNs2188 (O : Option TensorLiouvilleNs156) (F : LogPlacedTensorCost P) : Prop := ∀ O' ∈ O, F.TensorLiouvilleNs16 O'

private theorem CoreArithmeticNs2188.tensorLiouvilleDef_10 {Q : Type} {O : Option TensorLiouvilleNs156} {F : LogPlacedTensorCost P} (hF : F.CoreArithmeticNs2188 O)
    (f : Q → P) : (F.tensorLiouvilleDef_10 f).CoreArithmeticNs2188 O :=
  fun O' h => TensorLiouvilleNs16.tensorLiouvilleDef_10 (hF O' h) f

private theorem sum_le_lem_1544 {Z Ω : Type} [Fintype Ω] {O : Option TensorLiouvilleNs156} (hF : F.CoreArithmeticNs2188 O)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : LogPlacedTensorCost (P ⊕ Z), G.CoreArithmeticNs2188 O ∧ G.tensorLiouvilleDef_10 Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  obtain ⟨G, hG, h_le_hyp_14450, hle⟩ : ∃ G : LogPlacedTensorCost (P ⊕ Z), G.CoreArithmeticNs2188 O ∧ G.tensorLiouvilleDef_10 Sum.inl = F ∧
      ∀ x, G.val x ≤ ∑ ω, w ω * (F.tensorLiouvilleDef_10 (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.sum_le_lem_132 w hw hw1 σ).imp fun _ h => ⟨by simp [CoreArithmeticNs2188], h⟩
    | some O => exact (F.sum_le_lem_630 O (hF O rfl) w hw hw1 σ).imp fun _ h =>
        ⟨fun _ e => by cases e; exact h.1, h.2⟩
  refine ⟨G, hG, h_le_hyp_14450, fun a b =>
    (div_le_div_of_nonneg_right (hle _) (Real.log_nonneg one_le_two)).trans_eq ?_⟩
  rw [sum_div]
  exact sum_congr rfl fun ω _ => (mul_div_assoc _ _ _).trans (congrArg (w ω * ·) (F.tensor_liouville_eq_lem_166 _ a b))

private noncomputable def IsSumExistsPred70 (N : ℕ) (ω : Fin N) (z : P × P × ℝ) : P :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem tendstoCardNcardDef {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s : ℝ, r ≤ s ∧ s ≤ r + 1 / N ∧ ∀ a b : ℝ,
      ∑ ω : Fin N, (1 / N : ℝ) * (if ω.val < ⌈r * N⌉₊ then a else b) = s * a + (1 - s) * b := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hk : ⌈r * N⌉₊ ≤ N := Nat.ceil_le.2 (by nlinarith [hr.2])
  refine ⟨⌈r * N⌉₊ / N, ?_, ?_, fun a b => ?_⟩
  · rw [le_div_iff₀ hN']; exact Nat.le_ceil _
  · rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    exact (Nat.ceil_lt_add_one (by nlinarith [hr.1])).le
  · rw [← mul_sum, sum_ite, sum_const, sum_const,
      Nat.eq_sub_of_add_eq' (card_filter_add_card_filter_not _), Fin.card_filter_val_lt,
      card_univ, Fintype.card_fin, min_eq_right hk, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hk]
    field_simp

private def ArtinGaloisStruct12 : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

private noncomputable def finrankExpDef : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z => F.d z.1 z.2.1

private theorem core_arithmetic_le_lem_1314 (N : ℕ) (ω : Fin N) (a : P ⊕ P × P × ℝ) :
    F.d (ArtinGaloisStruct12 a) (Sum.elim id (IsSumExistsPred70 N ω) a) ≤ F.finrankExpDef a := by
  rcases a with p | z <;> simp [ArtinGaloisStruct12, finrankExpDef, IsSumExistsPred70, F.tensor_liouville_eq_zero_lem_36]
  split_ifs <;> simp [F.tensor_liouville_eq_zero_lem_36, F.tensor_liouville_eq_zero_lem_14]

private theorem core_arithmetic_le_lem_4166 {O : Option TensorLiouvilleNs156} (hF : F.CoreArithmeticNs2188 O) {N : ℕ}
    (hN : 0 < N) :
    ∃ G : LogPlacedTensorCost (P ⊕ P × P × ℝ), G.CoreArithmeticNs2188 O ∧ G.tensorLiouvilleDef_10 Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.finrankExpDef a + F.d (ArtinGaloisStruct12 a) (ArtinGaloisStruct12 b) + F.finrankExpDef b) ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧
          G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsum : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by
    simp [hN'.ne']
  obtain ⟨G, hG, h_le_hyp_14450, h_eq_hyp_7670⟩ :=
    F.sum_le_lem_1544 hF (fun _ : Fin N => (1 / N : ℝ)) (fun _ => by positivity) hsum (IsSumExistsPred70 N)
  refine ⟨G, hG, h_le_hyp_14450, fun a b => (h_eq_hyp_7670 a b).trans ?_, fun p q r hr => ?_⟩
  · refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq
      (by rw [← sum_mul, hsum, one_mul])
    have h1 := F.core_arithmetic_le_lem_1314 N ω a
    rw [F.log_card_ne_zero_lem] at h1
    linarith [F.core_arithmetic_le_lem_1314 N ω b,
      F.tensor_liouville_le_lem_212 (Sum.elim id (IsSumExistsPred70 N ω) a) (ArtinGaloisStruct12 a) (Sum.elim id (IsSumExistsPred70 N ω) b),
      F.tensor_liouville_le_lem_212 (ArtinGaloisStruct12 a) (ArtinGaloisStruct12 b) (Sum.elim id (IsSumExistsPred70 N ω) b)]
  obtain ⟨s, hrs, hsr, hs⟩ := tendstoCardNcardDef hN hr
  have hd := F.tensor_liouville_eq_zero_lem_14 p q
  refine ⟨(h_eq_hyp_7670 _ _).trans ?_, (h_eq_hyp_7670 _ _).trans ?_⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq, IsSumExistsPred70, apply_ite (F.d p), apply_ite F.d,
      ite_apply, hs, F.tensor_liouville_eq_zero_lem_36, mul_zero, add_zero, zero_add]
  exacts [mul_le_mul_of_nonneg_right hsr hd, mul_le_mul_of_nonneg_right (by linarith) hd]

theorem core_arithmetic_mem_lem_1072 (O : Option TensorLiouvilleNs156) (hF : F.CoreArithmeticNs2188 O) :
    ∃ G : LogPlacedTensorCost (P ⊕ P × P × ℝ), G.CoreArithmeticNs2188 O ∧ G.tensorLiouvilleDef_10 Sum.inl = F ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧
        G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG h_le_hyp_14450 h_eq_hyp_696 h_step_hyp_46096 using
    fun n : ℕ => F.core_arithmetic_le_lem_4166 hF (by omega : 0 < n + 1)
  obtain ⟨L, hL, h_log_supp_eq_hyp⟩ :=
    tendsto_eventually_lem_12 (hyperfilter ℕ) G fun a b => ⟨_, .of_forall fun n => h_eq_hyp_696 n a b⟩
  have h_step_hyp_57816 : L.tensorLiouvilleDef_10 Sum.inl = F := LogPlacedTensorCost.ext <| funext fun x =>
    tendsto_nhds_unique (hL _) (tendsto_const_nhds.congr fun n => by rw [← h_le_hyp_14450 n]; rfl)
  refine ⟨L, fun O' h => h_log_supp_eq_hyp O' (.of_forall fun n => hG n O' h), h_step_hyp_57816, fun p q r hr => ?_⟩
  have core_arithmetic_prop_lem_2620 : L.d (.inl p) (.inl q) = F.d p q := by rw [← L.tensor_liouville_eq_lem_166 Sum.inl p q, h_step_hyp_57816]
  have t := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add r).mul_const
    (F.d p q)).mono_left Nat.hyperfilter_le_atTop
  rw [add_zero] at t
  have h1 := le_of_tendsto_of_tendsto' (tendsto_eq_lem_152 hL _ _) t fun n => by
    simpa using (h_step_hyp_46096 n p q r hr).1
  have h2 := le_of_tendsto_of_tendsto' (tendsto_eq_lem_152 hL _ _) tendsto_const_nhds
    fun n => (h_step_hyp_46096 n p q r hr).2
  have h3 := L.tensor_liouville_le_lem_212 (.inl p) (.inr (p, q, r)) (.inl q)
  rw [core_arithmetic_prop_lem_2620] at h3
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

private theorem LinearRecurrenceNs8.abs_eq_lem_902 {n : ℕ} {t : LinearRecurrenceNs8 P} (h : t.depth ≤ n) :
    t.convex_measure_prop_lem n = .inl t := by
  cases t with
  | of p => rfl
  | polynomial_rings_eq_lem_2166 a b r => simp only [LinearRecurrenceNs8.convex_measure_prop_lem]; exact if_pos h

private def WittSubspaceMainNs (n : ℕ) (H K : LogPlacedTensorCost (LinearRecurrenceNs8 P)) : Prop :=
  ∀ x : CoreArithmeticNs444 (LinearRecurrenceNs8 P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem WittSubspaceMainNs.core_arithmetic_eq_lem_132 {n : ℕ} {H K : LogPlacedTensorCost (LinearRecurrenceNs8 P)} (h : WittSubspaceMainNs n H K) {a b : LinearRecurrenceNs8 P}
    (ha : a.depth ≤ n) (hb : b.depth ≤ n) : H.d a b = K.d a b := by
  simp only [d, g]
  congr 1
  exact h _ fun v => by fin_cases v <;> simp [ha, hb]

private theorem convex_measure_exists_lem_156 {O : Option TensorLiouvilleNs156} (n : ℕ)
    (H : {H : LogPlacedTensorCost (LinearRecurrenceNs8 P) // H.CoreArithmeticNs2188 O}) :
    ∃ K : {H : LogPlacedTensorCost (LinearRecurrenceNs8 P) // H.CoreArithmeticNs2188 O}, WittSubspaceMainNs n K.1 H.1 ∧
      ∀ a b : LinearRecurrenceNs8 P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.polynomial_rings_eq_lem_2166 a b r) = r * H.1.d a b ∧ K.1.d (.polynomial_rings_eq_lem_2166 a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, hGH, log_height_le_lem_26⟩ := H.1.core_arithmetic_mem_lem_1072 O H.2
  refine ⟨⟨G.tensorLiouvilleDef_10 (LinearRecurrenceNs8.convex_measure_prop_lem n), hG.tensorLiouvilleDef_10 _⟩, fun x hx => ?_, fun a b hab r hr => ?_⟩
  · have e : LinearRecurrenceNs8.convex_measure_prop_lem n ∘ x.y = Sum.inl ∘ x.y := funext fun v => LinearRecurrenceNs8.abs_eq_lem_902 (hx v)
    show G.val _ = _
    rw [e, ← hGH]
    rfl
  have hg : LinearRecurrenceNs8.convex_measure_prop_lem n (.polynomial_rings_eq_lem_2166 a b r) = .inr (a, b, r) := by
    simp only [LinearRecurrenceNs8.convex_measure_prop_lem]; exact if_neg (by omega)
  simp only [tensor_liouville_eq_lem_166, LinearRecurrenceNs8.abs_eq_lem_902 (show a.depth ≤ n by omega),
    LinearRecurrenceNs8.abs_eq_lem_902 (show b.depth ≤ n by omega), hg]
  exact log_height_le_lem_26 a b r hr

theorem CoreArithmeticStruct190 (O : Option TensorLiouvilleNs156) (hF : F.CoreArithmeticNs2188 O) :
    ∃ (Q : Type) (G : ConvexMeasureNs1390 Q) (i : P → Q), G.toLogPlacedTensorCost.tensorLiouvilleDef_10 i = F ∧ G.toLogPlacedTensorCost.CoreArithmeticNs2188 O := by
  choose R hRA h_step_hyp_33862 using
    fun n (H : {H : LogPlacedTensorCost (LinearRecurrenceNs8 P) // H.CoreArithmeticNs2188 O}) => convex_measure_exists_lem_156 n H
  let S : ℕ → {H : LogPlacedTensorCost (LinearRecurrenceNs8 P) // H.CoreArithmeticNs2188 O} := fun n =>
    Nat.rec ⟨F.tensorLiouvilleDef_10 LinearRecurrenceNs8.absDef_2, hF.tensorLiouvilleDef_10 _⟩ R n
  have schemes_curves_eq_lem_248 : ∀ n m, n ≤ m → WittSubspaceMainNs n (S m).1 (S n).1 := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih =>
      exact fun x hx => (hRA m (S m) x fun v => (hx v).trans hnm).trans (ih x hx)
  have hD : ∀ (x : CoreArithmeticNs444 (LinearRecurrenceNs8 P)) v, (x.y v).depth ≤ univ.sup fun v => (x.y v).depth :=
    fun x v => le_sup (f := fun v => (x.y v).depth) (mem_univ v)
  have lim : ∀ x : CoreArithmeticNs444 (LinearRecurrenceNs8 P), Tendsto (fun m => (S m).1.val x) atTop
      (𝓝 ((S (univ.sup fun v => (x.y v).depth)).1.val x)) := fun x =>
    tendsto_const_nhds.congr' <| (eventually_ge_atTop _).mono fun m hm =>
      (schemes_curves_eq_lem_248 _ m hm x (hD x)).symm
  obtain ⟨L, h_step_hyp_62280, h_log_supp_eq_hyp⟩ := tensor_liouville_eventually_of_tendsto_lem (fun m => (S m).1) _ lim
  have agree : ∀ k, WittSubspaceMainNs k L (S k).1 := fun k x hx => by
    rw [h_step_hyp_62280]
    exact (schemes_curves_eq_lem_248 _ _ (le_max_left _ k) x (hD x)).symm.trans (schemes_curves_eq_lem_248 k _ (le_max_right _ k) x hx)
  refine ⟨LinearRecurrenceNs8 P, ⟨L, LinearRecurrenceNs8.polynomial_rings_eq_lem_2166, fun p q r hr => ?_⟩, LinearRecurrenceNs8.of, ?_,
    fun O' h => h_log_supp_eq_hyp O' (.of_forall fun m => (S m).2 O' h)⟩
  · have h := le_max_left p.depth q.depth
    have h' := le_max_right p.depth q.depth
    rw [(agree _).core_arithmetic_eq_lem_132 (h.trans (Nat.le_succ _)) (le_refl (LinearRecurrenceNs8.polynomial_rings_eq_lem_2166 p q r).depth),
      (agree _).core_arithmetic_eq_lem_132 (le_refl (LinearRecurrenceNs8.polynomial_rings_eq_lem_2166 p q r).depth) (h'.trans (Nat.le_succ _)),
      (agree _).core_arithmetic_eq_lem_132 h h']
    exact h_step_hyp_33862 _ (S _) p q rfl r hr
  · ext x
    show L.val _ = _
    rw [agree 0 _ fun _ => le_rfl]
    rfl

theorem IsAbsExistsPred14 : ∃ (Q : Type) (G : ConvexMeasureNs1390 Q) (i : P → Q), G.toLogPlacedTensorCost.tensorLiouvilleDef_10 i = F := by
  obtain ⟨Q, G, i, h, -⟩ := F.CoreArithmeticStruct190 none (by simp [CoreArithmeticNs2188])
  exact ⟨Q, G, i, h⟩

theorem CoreArithmeticStruct366 {O : TensorLiouvilleNs156} (hF : F.TensorLiouvilleNs16 O) :
    ∃ (Q : Type) (G : ConvexMeasureNs1390 Q) (i : P → Q), G.toLogPlacedTensorCost.tensorLiouvilleDef_10 i = F ∧ G.TensorLiouvilleNs16 O := by
  obtain ⟨Q, G, i, h, hG⟩ := F.CoreArithmeticStruct190 (some O) fun _ h => by cases h; exact hF
  exact ⟨Q, G, i, h, hG O rfl⟩

end LogPlacedTensorCost

end PlacedTensorLiouville
