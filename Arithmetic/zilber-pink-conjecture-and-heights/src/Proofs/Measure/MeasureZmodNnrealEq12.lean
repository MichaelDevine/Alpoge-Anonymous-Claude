module

public import Proofs.ZMod.ZmodLogNnreal4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.MeasureZmodNs130
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 ZmodNnrealNs6

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem aux_lem_33434 {D a b x y : ℕ} (hD : 0 < D) (hx : x < D) (hy : y < D)
    (h : a * D + x = b * D + y) : a = b ∧ x = y := by
  have h1 : (a * D + x) / D = (b * D + y) / D := by rw [h]
  have h2 : (a * D + x) % D = (b * D + y) % D := by rw [h]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hx, zero_add] at h1
  rw [Nat.add_comm (b * D), Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hy, zero_add] at h1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx] at h2
  rw [Nat.add_comm (b * D), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] at h2
  exact ⟨h1, h2⟩

theorem aux_lt_lem_786 {D m a x : ℕ} (ha : a < m) (hx : x < D) : a * D + x < D * m := by
  have h1 : (a + 1) * D ≤ m * D := Nat.mul_le_mul_right D ha
  nlinarith

theorem eq_of_zmod_lem_20 {n a b : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = (b : ZMod n)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem zmod_lem_90 {h : ℕ} {D aux_sym_2186 : σ → ℕ} [NeZero h] [∀ α, NeZero (D α)] [∀ α, NeZero (aux_sym_2186 α)]
    [∀ α, NeZero (D α * h ^ 2)] {U : aux_sym_1797 → ∀ α, ZMod (aux_sym_2186 α)} {V₀ : aux_sym_1797 → ∀ _ : σ, ZMod (h ^ 2)}
    {aux_sym_4628 : aux_sym_1797 → ∀ _ : σ, ZMod h} {L : aux_sym_1797 → ∀ α, ZMod (D α)} (hG : AuxNs2909 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 aux_sym_4628 L)))) :
    AuxNs2909 fun ω α => (((V₀ ω α + (((aux_sym_4628 ω α).val : ℕ) : ZMod (h ^ 2))).val * D α + (L ω α).val : ℕ) :
      ZMod (D α * h ^ 2)) := by
  let f : ((∀ α, ZMod (aux_sym_2186 α)) × ((∀ _ : σ, ZMod (h ^ 2)) × ((∀ _ : σ, ZMod h) × (∀ α, ZMod (D α))))) →
      (∀ α, ZMod (D α * h ^ 2)) × ((∀ α, ZMod (aux_sym_2186 α)) × (∀ _ : σ, ZMod h)) := fun p =>
    (fun α => (((p.2.1 α + (((p.2.2.1 α).val : ℕ) : ZMod (h ^ 2))).val * D α + (p.2.2.2 α).val : ℕ) :
      ZMod (D α * h ^ 2)), (p.1, p.2.2.1))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hy, hu, h_step_28323⟩ := he
      subst hu h_step_28323
      have key : ∀ α, v α = v' α ∧ l α = l' α := by
        intro α
        have e1 := congrFun hy α
        have hD : 0 < D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have := eq_of_zmod_lem_20 (aux_lt_lem_786 (ZMod.val_lt _) (l α).val_lt)
          (aux_lt_lem_786 (ZMod.val_lt _) (l' α).val_lt) e1
        obtain ⟨h1, h2⟩ := aux_lem_33434 hD (l α).val_lt (l' α).val_lt this
        exact ⟨add_right_cancel (ZMod.val_injective _ h1), ZMod.val_injective _ h2⟩
      simp only [Prod.mk.injEq]
      exact ⟨trivial, funext fun α => (key α).1, trivial, funext fun α => (key α).2⟩
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  have := aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_lem_17925 hG (Equiv.ofBijective f hf))
  exact this

theorem le_of_zmod_lem_14 {n : ℕ} [NeZero n] {E : aux_sym_1797 → ZMod n} (hE : AuxNs2909 E) (c : ℕ) :
    aux_sym_297 (fun ω => (E ω).val < c) ≤ (c : ℝ) / n := by
  classical
  rw [aux_sym_1069.aux_eq_lem_2616 hE (fun u => u.val < c), aux_sym_10343.aux_sym_297, ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcard : (Finset.univ.filter fun u : ZMod n => u.val < c).card ≤ (Finset.range c).card := by
    apply Finset.card_le_card_of_injOn (fun u : ZMod n => u.val)
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simpa using hu
    · intro a _ b _ hab
      exact ZMod.val_injective n hab
  rw [Finset.card_range] at hcard
  have h' : ((Finset.univ.filter fun u : ZMod n => u.val < c).card : ℝ) ≤ c := by exact_mod_cast hcard
  convert h'

theorem le_of_zmod_lem_6 {n : ℕ} [NeZero n] {E : aux_sym_1797 → ZMod n} (hE : AuxNs2909 E) (c : ℕ) :
    aux_sym_297 (fun ω => n ≤ (E ω).val + c) ≤ (c : ℝ) / n := by
  classical
  rw [aux_sym_1069.aux_eq_lem_2616 hE (fun u => n ≤ u.val + c), aux_sym_10343.aux_sym_297, ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcard : (Finset.univ.filter fun u : ZMod n => n ≤ u.val + c).card ≤ (Finset.Ico (n - c) n).card := by
    apply Finset.card_le_card_of_injOn (fun u : ZMod n => u.val)
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨by omega, u.val_lt⟩
    · intro a _ b _ hab
      exact ZMod.val_injective n hab
  rw [Nat.card_Ico] at hcard
  have : n - (n - c) ≤ c := by omega
  have h' : ((Finset.univ.filter fun u : ZMod n => n ≤ u.val + c).card : ℝ) ≤ c := by
    exact_mod_cast hcard.trans this
  convert h'

theorem zmod_le_lem_20 {q aux_sym_2186 N : ℕ} [NeZero q] [NeZero aux_sym_2186] [NeZero N] {P : ℕ} {τ₁ τ₂ : ℝ}
    {Z X : aux_sym_1797 → ZMod q} {U : aux_sym_1797 → ZMod aux_sym_2186} {Y : aux_sym_1797 → ZMod N} (aux_sym_5944 : AuxNs2909 Z) (hU : AuxNs2909 U)
    (hX : ∀ ω, X ω = Z ω + (((U ω).val : ℕ) : ZMod q) - ((P * (Y ω).val : ℕ) : ZMod q))
    (h1 : (P : ℝ) * N ≤ τ₁ * aux_sym_2186) (h2 : (aux_sym_2186 : ℝ) ≤ τ₂ * q) :
    aux_sym_297 (fun ω => aux_sym_1850 X ω ≠ aux_sym_1850 Z ω + aux_sym_1850 (fun ω => U ω - ((P * (Y ω).val : ℕ) : ZMod aux_sym_2186)) ω) ≤ τ₁ + τ₂ := by
  classical
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have h_step_51167 : (0 : ℝ) < aux_sym_2186 := Nat.cast_pos.mpr (NeZero.pos aux_sym_2186)
  have hA := le_of_zmod_lem_14 hU (P * N)
  have hB := le_of_zmod_lem_6 aux_sym_5944 aux_sym_2186
  have hmono : aux_sym_297 (fun ω => aux_sym_1850 X ω ≠ aux_sym_1850 Z ω + aux_sym_1850 (fun ω => U ω - ((P * (Y ω).val : ℕ) : ZMod aux_sym_2186)) ω) ≤
      aux_sym_297 (fun ω => (U ω).val < P * N ∨ q ≤ (Z ω).val + aux_sym_2186) := by
    unfold aux_sym_297
    refine MeasureTheory.measureReal_mono (fun ω h_step_21078 => ?_) (MeasureTheory.measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at h_step_21078 ⊢
    by_contra hc
    push Not at hc
    obtain ⟨hc1, aux_sym_514⟩ := hc
    apply h_step_21078
    have hy : P * (Y ω).val ≤ (U ω).val := le_trans (Nat.mul_le_mul_left P (Y ω).val_lt.le) hc1
    have h_step_23455 : U ω - ((P * (Y ω).val : ℕ) : ZMod aux_sym_2186) = (((U ω).val - P * (Y ω).val : ℕ) : ZMod aux_sym_2186) := by
      rw [Nat.cast_sub hy, ZMod.natCast_zmod_val]
    have h_step_12620 : (U ω).val - P * (Y ω).val < aux_sym_2186 := lt_of_le_of_lt (Nat.sub_le _ _) (U ω).val_lt
    have h_step_7558 : (U ω - ((P * (Y ω).val : ℕ) : ZMod aux_sym_2186)).val = (U ω).val - P * (Y ω).val := by
      rw [h_step_23455, ZMod.val_natCast, Nat.mod_eq_of_lt h_step_12620]
    have hX' : X ω = (((Z ω).val + ((U ω).val - P * (Y ω).val) : ℕ) : ZMod q) := by
      rw [hX ω, Nat.cast_add, Nat.cast_sub hy, ZMod.natCast_zmod_val]
      ring
    have hlt : (Z ω).val + ((U ω).val - P * (Y ω).val) < q := by omega
    show ((X ω).val : ℤ) = ((Z ω).val : ℤ) + ((U ω - ((P * (Y ω).val : ℕ) : ZMod aux_sym_2186)).val : ℤ)
    rw [h_step_7558, hX', ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    push_cast
    ring
  have aux_sym_6598 : aux_sym_297 (fun ω => (U ω).val < P * N ∨ q ≤ (Z ω).val + aux_sym_2186) ≤
      aux_sym_297 (fun ω => (U ω).val < P * N) + aux_sym_297 (fun ω => q ≤ (Z ω).val + aux_sym_2186) := by
    unfold aux_sym_297
    rw [Set.ofPred_or]
    exact MeasureTheory.measureReal_union_le _ _
  have e1 : (((P * N : ℕ) : ℝ)) / aux_sym_2186 ≤ τ₁ := by
    rw [div_le_iff₀ h_step_51167]
    push_cast
    linarith
  have e2 : (aux_sym_2186 : ℝ) / q ≤ τ₂ := by
    rw [div_le_iff₀ hq]
    linarith
  linarith

theorem aux_le_lem_3112 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B := by
  unfold aux_sym_297
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

theorem le_of_zmod_lem_30 {N : ℕ} [NeZero N] {Y : aux_sym_1797 → ZMod N} (hY : AuxNs2909 Y) (t : ℕ) :
    aux_sym_297 (fun ω => t ≤ (Y ω).val) ≤ ((N - t : ℕ) : ℝ) / N := by
  rw [aux_sym_1069.aux_eq_lem_2616 hY (fun y => t ≤ y.val)]
  unfold aux_sym_10343.aux_sym_297
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (Finset.univ.filter (fun y : ZMod N => t ≤ y.val)).card ≤ (Finset.Ico t N).card := by
    apply Finset.card_le_card_of_injOn (fun y : ZMod N => y.val)
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨hy, ZMod.val_lt y⟩
    · intro a _ b _ hab
      exact ZMod.val_injective N hab
  rw [Nat.card_Ico] at hc
  have hc' : ((Finset.univ.filter (fun y : ZMod N => t ≤ y.val)).card : ℝ) ≤ ((N - t : ℕ) : ℝ) := by
    exact_mod_cast hc
  convert hc'

theorem eq_zero_of_zmod_lem_26 {h : ℕ} [NeZero h] {Y : aux_sym_1797 → ZMod h} (hY : AuxNs2909 Y) :
    aux_sym_297 (fun ω => Y ω = 0) ≤ 1 / h := by
  rw [aux_sym_1069.aux_eq_lem_2616 hY (fun y => y = 0)]
  unfold aux_sym_10343.aux_sym_297
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (Finset.univ.filter (fun y : ZMod h => y = 0)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha, hb]
  have hc' : ((Finset.univ.filter (fun y : ZMod h => y = 0)).card : ℝ) ≤ 1 := by exact_mod_cast hc
  convert hc'

theorem aux_le_lem_3038 {q N M : ℕ} [NeZero q] [NeZero N] [NeZero M] {P : ℕ} {τ : ℝ}
    {X X' : aux_sym_1797 → ZMod q} {Y : aux_sym_1797 → ZMod N} {W : aux_sym_1797 → ZMod M} (hY : AuxNs2909 Y)
    (hX' : ∀ ω, X' ω = X ω + ((P * (Y ω).val : ℕ) : ZMod q) -
      ((P * (Y ω + (((W ω).val : ℕ) : ZMod N)).val : ℕ) : ZMod q))
    (hM : (M : ℝ) ≤ τ * N) :
    aux_sym_297 (fun ω => X' ω ≠ aux_sym_76 X (fun ω => -((P * (W ω).val : ℕ) : ℤ)) ω) ≤ τ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key : ∀ ω, X' ω ≠ aux_sym_76 X (fun ω => -((P * (W ω).val : ℕ) : ℤ)) ω → N - M ≤ (Y ω).val := by
    intro ω aux_sym_8036
    by_contra hlt'
    have hlt := not_le.mp hlt'
    apply aux_sym_8036
    have hW : (W ω).val < M := ZMod.val_lt _
    have hsum : (Y ω).val + (W ω).val < N := by omega
    have h_step_31419 : (W ω).val < N := by omega
    have aux_sym_6589 : (Y ω + (((W ω).val : ℕ) : ZMod N)).val = (Y ω).val + (W ω).val := by
      rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast, Nat.mod_eq_of_lt h_step_31419]
      exact hsum
    rw [hX' ω, aux_sym_6589]
    simp only [aux_sym_76]
    push_cast
    ring
  have hMN : N - (N - M) ≤ M := by omega
  calc aux_sym_297 _ ≤ aux_sym_297 (fun ω => N - M ≤ (Y ω).val) := aux_le_lem_3112 key
    _ ≤ ((N - (N - M) : ℕ) : ℝ) / N := le_of_zmod_lem_30 hY _
    _ ≤ (M : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ hN.le
        exact_mod_cast hMN
    _ ≤ τ := by rw [div_le_iff₀ hN]; exact hM

theorem zmod_le_lem_41 {h D : ℕ} [NeZero h] [NeZero D] [NeZero (D * h ^ 2)] [NeZero (h * D)]
    {V₀ : aux_sym_1797 → ZMod (h ^ 2)} {aux_sym_4628 : aux_sym_1797 → ZMod h} {L Y₀ : aux_sym_1797 → ZMod D} (hH : AuxNs2909 aux_sym_4628) :
    aux_sym_297 (fun ω => (((V₀ ω).val * D + (Y₀ ω).val : ℕ) : ZMod (D * h ^ 2)) +
             (((((((aux_sym_4628 ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val : ℕ) :
               ZMod (D * h ^ 2))) ≠
      (((V₀ ω + (((aux_sym_4628 ω).val : ℕ) : ZMod (h ^ 2))).val * D + (L ω).val : ℕ) : ZMod (D * h ^ 2))) ≤ 1 / h := by
  have key : ∀ ω, (((V₀ ω).val * D + (Y₀ ω).val : ℕ) : ZMod (D * h ^ 2)) +
        (((((((aux_sym_4628 ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val : ℕ) :
          ZMod (D * h ^ 2))) ≠
      (((V₀ ω + (((aux_sym_4628 ω).val : ℕ) : ZMod (h ^ 2))).val * D + (L ω).val : ℕ) : ZMod (D * h ^ 2)) → aux_sym_4628 ω = 0 := by
    intro ω aux_sym_8036
    by_contra h0
    apply aux_sym_8036
    have h_step_23650 : 1 ≤ (aux_sym_4628 ω).val := Nat.one_le_iff_ne_zero.mpr fun e => h0 ((ZMod.val_eq_zero _).mp e)
    have h_step_28323 : (aux_sym_4628 ω).val < h := ZMod.val_lt _
    have hy : (Y₀ ω).val < D := ZMod.val_lt _
    have hl : (L ω).val < D := ZMod.val_lt _
    have hD1 : D ≤ (aux_sym_4628 ω).val * D := Nat.le_mul_of_pos_left D h_step_23650
    have hle : (Y₀ ω).val ≤ (aux_sym_4628 ω).val * D + (L ω).val := by omega
    have h_step_20393 : ((aux_sym_4628 ω).val + 1) * D ≤ h * D := Nat.mul_le_mul_right D h_step_28323
    have hlt : (aux_sym_4628 ω).val * D + (L ω).val - (Y₀ ω).val < h * D := by
      have : (aux_sym_4628 ω).val * D + (L ω).val < ((aux_sym_4628 ω).val + 1) * D := by rw [add_mul, one_mul]; omega
      omega
    have hW : ((((aux_sym_4628 ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val =
        (aux_sym_4628 ω).val * D + (L ω).val - (Y₀ ω).val := by
      rw [← Nat.cast_sub hle, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have h_step_269 : (aux_sym_4628 ω).val < h ^ 2 := lt_of_lt_of_le h_step_28323 (Nat.le_self_pow two_ne_zero h)
    have hV : (V₀ ω + (((aux_sym_4628 ω).val : ℕ) : ZMod (h ^ 2))).val = ((V₀ ω).val + (aux_sym_4628 ω).val) % h ^ 2 := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt h_step_269]
    have aux_sym_3024 : ((((V₀ ω).val + (aux_sym_4628 ω).val) % h ^ 2 * D : ℕ) : ZMod (D * h ^ 2)) =
        ((((V₀ ω).val + (aux_sym_4628 ω).val) * D : ℕ) : ZMod (D * h ^ 2)) := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mul_comm D (h ^ 2), Nat.mul_mod_mul_right, Nat.mul_mod_mul_right,
        Nat.mod_mod]
    have hsum : (V₀ ω).val * D + (Y₀ ω).val + ((aux_sym_4628 ω).val * D + (L ω).val - (Y₀ ω).val) =
        ((V₀ ω).val + (aux_sym_4628 ω).val) * D + (L ω).val := by
      rw [add_assoc, Nat.add_sub_cancel' hle]
      ring
    rw [hW, hV, ← Nat.cast_add, hsum, Nat.cast_add, Nat.cast_add, aux_sym_3024]
  calc aux_sym_297 _ ≤ aux_sym_297 (fun ω => aux_sym_4628 ω = 0) := aux_le_lem_3112 key
    _ ≤ 1 / h := eq_zero_of_zmod_lem_26 hH

end aux_sym_9833.MeasureZmodNs130
