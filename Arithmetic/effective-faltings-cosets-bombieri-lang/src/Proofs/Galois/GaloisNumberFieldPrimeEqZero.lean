module
public import Proofs.Galois.GaloisNumberFieldMvpoly6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs5246
open aux_sym_5167.aux_sym_10678.Core NumberField

section AuxNs6470
variable {L : Type} [Field L] [NumberField L] {w : aux_sym_7730 L} {q : ℕ}

theorem aux_eq_zero_lem_1338 (hR : numberFieldDef_126) (hw : Over w q) : aux_sym_7136 w q 1 = 0 := by
  have h := (hR L w q hw).1 1 one_ne_zero
  simpa using h

theorem aux_eq_lem_7333 (hR : numberFieldDef_126) (hw : Over w q) {y : L} (hy : y ≠ 0) :
    aux_sym_7136 w q y⁻¹ = -aux_sym_7136 w q y := by
  have h := (hR L w q hw).2.1 y⁻¹ y (inv_ne_zero hy) hy
  rw [inv_mul_cancel₀ hy, aux_eq_zero_lem_1338 hR hw] at h
  linarith

theorem aux_eq_lem_14972 (hR : numberFieldDef_126) (hw : Over w q) {y : L} (hy : y ≠ 0) (n : ℕ) :
    aux_sym_7136 w q (y ^ n) = n * aux_sym_7136 w q y := by
  induction n with
  | zero => simp [aux_eq_zero_lem_1338 hR hw]
  | succ n ih =>
    rw [pow_succ, (hR L w q hw).2.1 _ _ (pow_ne_zero n hy) hy, ih]
    push_cast
    ring

theorem aux_eq_lem_10317 (hR : numberFieldDef_126) (hw : Over w q) {y : L} (hy : y ≠ 0) (n : ℤ) :
    aux_sym_7136 w q (y ^ n) = n * aux_sym_7136 w q y := by
  cases n with
  | ofNat m => simp [aux_eq_lem_14972 hR hw hy]
  | negSucc m =>
    rw [zpow_negSucc, aux_eq_lem_7333 hR hw (pow_ne_zero _ hy), aux_eq_lem_14972 hR hw hy, Int.cast_negSucc]
    push_cast
    ring

theorem aux_eq_lem_12960 (hR : numberFieldDef_126) (hw : Over w q) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    aux_sym_7136 w q (y / z) = aux_sym_7136 w q y - aux_sym_7136 w q z := by
  rw [div_eq_mul_inv, (hR L w q hw).2.1 _ _ hy (inv_ne_zero hz), aux_eq_lem_7333 hR hw hz]
  ring

end AuxNs6470

open Classical in
theorem ne_zero_of_galois_number_field_lem (hFI : galoisNumberFieldDef_4) (h_step_39395 : numberFieldDef_50) (h_step_39403 : numberFieldDef_126) (h_step_30612 : auxDef_4851)
    {Φ B : Type} {s A l c W D₀ aux_sym_2428 δ : ℕ} {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {x : Φ → L} {inv : Φ → Φ} (fr : B → Fin s → Φ) (aux_sym_4184 : B → Φ) {β₀ : B} {w : aux_sym_7730 L} {q : ℕ} {v E : ℤ}
    (hs : 0 < s) (hW : 0 < W) (hA : W + aux_sym_2428 ≤ A) (aux_sym_6589 : v ≠ 0) (hw : Over w q)
    (hx : ∀ a, x a * x (inv a) = 1 ∧ IsIntegral ℤ ((v : L) * x a))
    (h_step_51652 : ¬ (q : ℤ) ∣ E → ∀ i, AuxNs4222 w (x (fr β₀ i))) :
    ∃ (f : AuxNs2085 B s A) (k : ℕ), (q : ℤ) ∣ v → f.1 = β₀ ∧ k ≤ 2 * padicValInt q v ∧ f.2.1 ≠ 2 ∧
      (f.2.1 = 0 → δ < q ∧ ¬ (q : ℤ) ∣ E) ∧ (f.2.1 ≠ 0 → A < padicValInt q v ∨ (q : ℤ) ∣ E ∨ q ≤ δ) ∧
      ∀ u : ℚ, u ≠ 0 → padicValRat q u = k →
        ((∀ y, w.valuation L (((v : ℚ) : L) * x y) ≤ 1) ∧ w.valuation L ((v : ℚ) : L) ≤ 1 ∧
          w.valuation L (u : L) ≤ 1 ∧
          ∀ i, w.valuation L ((u : L) ^ (f.aux_decl_961 i + f.aux_decl_401) * x (inv (fr f.1 i))) ≤ 1 ∧
            w.valuation L (x (fr f.1 i) * (u : L) ^ (-f.aux_decl_961 i)) ≤ 1) ∧
        (l : ℝ) * (aux_sym_7136 w q (x (aux_sym_4184 β₀)) - if ∀ i, w.valuation L (x (fr β₀ i)) = 1 then 0 else 1) -
            (D₀ + s + c + 1) * (padicValInt q v : ℝ) - (if f.2.1 = 0 then 0 else (A : ℝ)) ≤
          aux_sym_7136 w q (x (aux_sym_4184 f.1) ^ l / (((v : ℚ) : L) ^ D₀ * (u : L) ^ f.sumDef_49 l c W)) - 1 -
            if f.2.1 = 0 then 0 else (aux_sym_2428 : ℝ) := by
  by_cases hqv : (q : ℤ) ∣ v
  swap
  · exact ⟨(β₀, 0, fun _ => ⟨0, by simp⟩), 0, fun h => absurd h hqv⟩
  obtain ⟨h1, h2, h3⟩ := h_step_39403 L w q hw
  have hx0 : ∀ a, x a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (hx a).1
  have hinv : ∀ a, aux_sym_7136 w q (x (inv a)) = -aux_sym_7136 w q (x a) := by
    intro a
    have h := h2 _ _ (hx0 a) (hx0 (inv a))
    rw [(hx a).1, aux_eq_zero_lem_1338 h_step_39403 hw] at h
    linarith
  have aux_sym_7917 : ∀ a, |aux_sym_7136 w q (x a)| ≤ padicValInt q v := fun a =>
    h_step_39395 L w q v (x a) (x (inv a)) hw aux_sym_6589 (hx a).1 (hx a).2 (hx (inv a)).2
  have hn1 : 1 ≤ padicValInt q v := by
    have : Fact q.Prime := ⟨hw.1⟩
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 aux_sym_6589) (Int.ofNat_dvd_left.1 hqv)
  have hP0 : ((v : ℚ) : L) ≠ 0 := by exact_mod_cast aux_sym_6589
  have h_step_24241 : aux_sym_7136 w q ((v : ℚ) : L) = padicValInt q v := by
    rw [h1 _ (by exact_mod_cast aux_sym_6589), padicValRat.of_int]
    norm_cast
  have h_step_19161 : (1 : ℝ) ≤ padicValInt q v := by exact_mod_cast hn1
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hsn : (padicValInt q v : ℝ) ≤ s * padicValInt q v := le_mul_of_one_le_left (by positivity) hsr
  have aux_sym_7077 : (c : ℝ) ≤ c * padicValInt q v := le_mul_of_one_le_right hc0 h_step_19161
  have aux_sym_1515 : ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ aux_sym_7136 w q y) := fun y hy => (h3 y hy).1
  have h_step_52945 : (0 : ℝ) ≤ (l : ℝ) * (if ∀ i, w.valuation L (x (fr β₀ i)) = 1 then 0 else 1) := by
    apply mul_nonneg (Nat.cast_nonneg l)
    split_ifs <;> norm_num
  have hb : ∀ (u : ℚ) (N : ℕ), u ≠ 0 → aux_sym_7136 w q (x (aux_sym_4184 β₀) ^ l / (((v : ℚ) : L) ^ D₀ * (u : L) ^ N)) =
      l * aux_sym_7136 w q (x (aux_sym_4184 β₀)) - (D₀ * padicValInt q v + N * padicValRat q u) := by
    intro u N hu
    have h_step_23455 : (u : L) ≠ 0 := by exact_mod_cast hu
    rw [aux_eq_lem_12960 h_step_39403 hw (pow_ne_zero _ (hx0 _)) (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ h_step_23455)),
      h2 _ _ (pow_ne_zero _ hP0) (pow_ne_zero _ h_step_23455), aux_eq_lem_14972 h_step_39403 hw (hx0 _),
      aux_eq_lem_14972 h_step_39403 hw hP0, aux_eq_lem_14972 h_step_39403 hw h_step_23455, h_step_24241, h1 u hu]
  have hPx : ∀ y, w.valuation L (((v : ℚ) : L) * x y) ≤ 1 := by
    intro y
    rw [aux_sym_1515 _ (mul_ne_zero hP0 (hx0 y)), h2 _ _ hP0 (hx0 y), h_step_24241]
    linarith [(abs_le.1 (aux_sym_7917 y)).1]
  have h_step_22719 : w.valuation L ((v : ℚ) : L) ≤ 1 := by
    rw [aux_sym_1515 _ hP0, h_step_24241]
    positivity
  by_cases h_step_20624 : padicValInt q v ≤ A ∧ ¬ (q : ℤ) ∣ E ∧ δ < q
  · have hint : ∀ i, ∃ m : ℤ, aux_sym_7136 w q (x (fr β₀ i)) = m := fun i => hFI L w q _ hw (h_step_51652 h_step_20624.2.1 i)
    choose e he using hint
    have aux_sym_9403 : ∀ i, |e i| ≤ (padicValInt q v : ℤ) := by
      intro i
      have hb' := aux_sym_7917 (fr β₀ i)
      rw [he i] at hb'
      exact_mod_cast hb'
    have h_step_39651 : ∀ i, e i ∈ Set.Icc (-(A : ℤ)) A := by
      intro i
      have := abs_le.1 (aux_sym_9403 i)
      have hA' := h_step_20624.1
      constructor <;> omega
    obtain ⟨f, hf1, h_step_28681, hfe⟩ : ∃ f : AuxNs2085 B s A, f.2.1 = 0 ∧ f.1 = β₀ ∧ ∀ i, f.aux_decl_961 i = e i :=
      ⟨(β₀, 0, fun i => ⟨e i, h_step_39651 i⟩), rfl, rfl, fun _ => rfl⟩
    have h_step_47093 : f.aux_decl_401 = 0 := by rw [AuxNs2085.aux_decl_401, ite_eq_left hf1]
    refine ⟨f, 1, fun _ => ⟨h_step_28681, by omega, by rw [hf1]; decide, fun _ => ⟨h_step_20624.2.2, h_step_20624.2.1⟩,
      fun h => absurd hf1 h, ?_⟩⟩
    subst h_step_28681
    intro u hu hku
    have h_step_23455 : (u : L) ≠ 0 := by exact_mod_cast hu
    have hUo : aux_sym_7136 w q (u : L) = 1 := by
      rw [h1 u hu, hku]
      norm_num
    refine ⟨⟨hPx, h_step_22719, ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
    · rw [aux_sym_1515 _ h_step_23455, hUo]
      norm_num
    · rw [h_step_47093, hfe i, aux_sym_1515 _ (mul_ne_zero (zpow_ne_zero _ h_step_23455) (hx0 _)),
        h2 _ _ (zpow_ne_zero _ h_step_23455) (hx0 _), aux_eq_lem_10317 h_step_39403 hw h_step_23455, hUo, hinv, he i]
      push_cast
      linarith
    · rw [hfe i, aux_sym_1515 _ (mul_ne_zero (hx0 _) (zpow_ne_zero _ h_step_23455)),
        h2 _ _ (hx0 _) (zpow_ne_zero _ h_step_23455), aux_eq_lem_10317 h_step_39403 hw h_step_23455, hUo, he i]
      push_cast
      linarith
    · rw [ite_eq_left hf1, ite_eq_left hf1, hb u _ hu, hku]
      by_cases hz : f.aux_decl_961 = 0
      · have aux_sym_10764 : f.sumDef_49 l c W = 0 := by rw [AuxNs2085.sumDef_49, ite_eq_left hf1, ite_eq_left hz]
        rw [aux_sym_10764]
        push_cast
        linarith
      · have aux_sym_8036 : ¬ ∀ i, w.valuation L (x (fr f.1 i)) = 1 := by
          intro aux_sym_3246
          apply hz
          funext i
          have h0 := (h3 _ (hx0 _)).2.1 (aux_sym_3246 i)
          rw [he i] at h0
          rw [hfe i, Pi.zero_apply]
          exact_mod_cast h0
        have hsum : ∑ i, (f.aux_decl_961 i).natAbs ≤ s * padicValInt q v := by
          have hle : ∀ i ∈ Finset.univ, (f.aux_decl_961 i).natAbs ≤ padicValInt q v := fun i _ => by
            have h := aux_sym_9403 i
            rw [← hfe i, Int.abs_eq_natAbs] at h
            exact_mod_cast h
          simpa using Finset.sum_le_card_nsmul _ _ _ hle
        have aux_sym_10764 : f.sumDef_49 l c W ≤ l + c + s * padicValInt q v := by
          rw [AuxNs2085.sumDef_49, ite_eq_left hf1, ite_eq_right hz]
          exact (min_le_left _ _).trans (by omega)
        have h_step_30308 : (f.sumDef_49 l c W : ℝ) ≤ l + c + s * padicValInt q v := by exact_mod_cast aux_sym_10764
        rw [ite_eq_right aux_sym_8036]
        push_cast
        linarith
  · obtain ⟨k, hk⟩ : ∃ k, k = padicValInt q v / W + 1 := ⟨_, rfl⟩
    have h_step_4176 : padicValInt q v < W * k := hk ▸ Nat.lt_mul_div_succ _ hW
    have h_step_22200 : W * k ≤ padicValInt q v + W := by
      rw [hk, mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) W
    have aux_sym_969 : k ≤ 2 * padicValInt q v := by
      have := Nat.div_le_self (padicValInt q v) W
      omega
    have h_step_43166 : ∀ i, ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ aux_sym_7136 w q (x (fr β₀ i)) - e * k ∧
        aux_sym_7136 w q (x (fr β₀ i)) - e * k < k :=
      fun i => h_step_30612 _ _ _ W hW (aux_sym_7917 _) (by exact_mod_cast h_step_4176)
    choose e he1 aux_sym_5187 h_step_9279 using h_step_43166
    have h_step_39651 : ∀ i, e i ∈ Set.Icc (-(A : ℤ)) A := by
      intro i
      have := abs_le.1 (he1 i)
      constructor <;> omega
    obtain ⟨f, hf1, h_step_28681, hfe⟩ : ∃ f : AuxNs2085 B s A, f.2.1 = 1 ∧ f.1 = β₀ ∧ ∀ i, f.aux_decl_961 i = e i :=
      ⟨(β₀, 1, fun i => ⟨e i, h_step_39651 i⟩), rfl, rfl, fun _ => rfl⟩
    have aux_sym_706 : f.2.1 ≠ 0 := by rw [hf1]; decide
    have h_step_47093 : f.aux_decl_401 = 1 := by rw [AuxNs2085.aux_decl_401, ite_eq_right aux_sym_706]
    refine ⟨f, k, fun _ => ⟨h_step_28681, aux_sym_969, by rw [hf1]; decide, fun h => absurd h aux_sym_706, fun _ => ?_, ?_⟩⟩
    · by_contra hc
      push Not at hc
      exact h_step_20624 ⟨hc.1, hc.2.1, hc.2.2⟩
    subst h_step_28681
    intro u hu hku
    have h_step_23455 : (u : L) ≠ 0 := by exact_mod_cast hu
    have hUo : aux_sym_7136 w q (u : L) = k := by
      rw [h1 u hu, hku]
      norm_cast
    have h_step_15942 : (W : ℝ) * k ≤ padicValInt q v + W := by exact_mod_cast h_step_22200
    have hA' : (W : ℝ) + aux_sym_2428 ≤ A := by exact_mod_cast hA
    refine ⟨⟨hPx, h_step_22719, ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
    · rw [aux_sym_1515 _ h_step_23455, hUo]
      positivity
    · rw [h_step_47093, hfe i, aux_sym_1515 _ (mul_ne_zero (zpow_ne_zero _ h_step_23455) (hx0 _)),
        h2 _ _ (zpow_ne_zero _ h_step_23455) (hx0 _), aux_eq_lem_10317 h_step_39403 hw h_step_23455, hUo, hinv]
      push_cast
      linarith [h_step_9279 i]
    · rw [hfe i, aux_sym_1515 _ (mul_ne_zero (hx0 _) (zpow_ne_zero _ h_step_23455)),
        h2 _ _ (hx0 _) (zpow_ne_zero _ h_step_23455), aux_eq_lem_10317 h_step_39403 hw h_step_23455, hUo]
      push_cast
      linarith [aux_sym_5187 i]
    · have aux_sym_10764 : f.sumDef_49 l c W = W := by rw [AuxNs2085.sumDef_49, ite_eq_right aux_sym_706]
      rw [ite_eq_right aux_sym_706, ite_eq_right    aux_sym_706, hb u _ hu, aux_sym_10764, hku]
      push_cast
      linarith

theorem sum_le_of_finset_lem_53 {ι : Type} (Ps : Finset ι) (X R Y n g : ι → ℝ) (l D₀ c s A W H Λ T T' aux_sym_8258 : ℝ)
    (h_step_12338 : ∀ q ∈ Ps, (l * X q - (D₀ + s + c + 1) * n q - Y q) * g q ≤ R q * g q)
    (hn : ∑ q ∈ Ps, n q * g q = Λ) (hY : ∑ q ∈ Ps, Y q * g q ≤ Λ + A * aux_sym_8258) (hΛ : Λ ≤ H)
    (hK : 0 ≤ D₀ + s + c + 2) (hinf : -(l * T) - D₀ * (H + 1) - H - W ≤ -T') :
    l * ((∑ q ∈ Ps, X q * g q) - T) - (2 * D₀ + c + s + 3) * H - D₀ - W - A * aux_sym_8258 ≤
      (∑ q ∈ Ps, R q * g q) - T' := by
  have h := Finset.sum_le_sum h_step_12338
  have e : ∑ q ∈ Ps, (l * X q - (D₀ + s + c + 1) * n q - Y q) * g q =
      l * ∑ q ∈ Ps, X q * g q - (D₀ + s + c + 1) * ∑ q ∈ Ps, n q * g q - ∑ q ∈ Ps, Y q * g q := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [e, hn] at h
  have hm := mul_le_mul_of_nonneg_left hΛ hK
  linarith

theorem aux_lem_12472 : auxDef_6749 := by
  intro hFI h_step_39395 h_step_39403 h_step_30612 h_step_19339 hCF h_step_7875
  unfold AuxNs6374
  intro Φ B _ s A l c W D₀ aux_sym_2428 δ L _ _ _ x inv fr aux_sym_4184 w β τ βi v E H hs hW hA aux_sym_6589 hE h_step_738 hx hwq
  classical
  have aux_sym_2101 : 0 ≤ aux_sym_17 v := Real.log_nonneg (le_max_left _ _)
  have hH : 0 ≤ H := aux_sym_2101.trans h_step_738
  have hx0 : ∀ a, x a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (hx a).1
  obtain ⟨h_step_25668, h_step_31540, aux_sym_8859, h_step_31596, h_step_55320, h_step_29370, h_step_39668, heI, h_step_42568, h_step_54162, h_step_33445, h_step_21633, h_step_49266⟩ :=
    h_step_7875 Φ s W D₀ l L x inv (fr βi) (aux_sym_4184 βi) τ H hW hH fun a => ⟨(hx a).1, (hx a).2.2⟩
  have h_step_4783 : ∀ i, aux_sym_8859 i ∈ Set.Icc (-(A : ℤ)) A := by
    intro i
    have := abs_le.1 (heI i)
    constructor <;> omega
  obtain ⟨aux_sym_4494, h_step_23640, h_step_8341, h_step_32317⟩ : ∃ aux_sym_4494 : AuxNs2085 B s A, aux_sym_4494.1 = βi ∧ aux_sym_4494.2.1 = 2 ∧ ∀ i, aux_sym_4494.aux_decl_961 i = aux_sym_8859 i :=
    ⟨(βi, 2, fun i => ⟨aux_sym_8859 i, h_step_4783 i⟩), rfl, rfl, fun _ => rfl⟩
  have h_step_82 : aux_sym_4494.2.1 ≠ 0 := by rw [h_step_8341]; decide
  have key := fun q : Nat.Primes => ne_zero_of_galois_number_field_lem hFI h_step_39395 h_step_39403 h_step_30612 (l := l) (c := c) (D₀ := D₀)
    (δ := δ) fr aux_sym_4184 hs hW hA aux_sym_6589 (hwq q).1 (fun a => ⟨(hx a).1, (hx a).2.1⟩) (hwq q).2
  choose cls aux_sym_5119 h_step_22216 using key
  obtain ⟨Ps, aux_sym_2578, hPs, hsum, hum, aux_sym_1515⟩ :=
    h_step_19339 (AuxNs2085 B s A) v cls aux_sym_5119 aux_sym_6589 fun q hq => (h_step_22216 q hq).2.1
  obtain ⟨U, h_step_30295, hUo⟩ : ∃ U : AuxNs2085 B s A → ℚ, U aux_sym_4494 = h_step_25668 ∧ ∀ f, f ≠ aux_sym_4494 → U f = aux_sym_2578 f :=
    ⟨fun f => if f = aux_sym_4494 then h_step_25668 else aux_sym_2578 f, ite_eq_left rfl, fun f h => ite_eq_right h⟩
  obtain ⟨P, h_step_8179, h_step_24241⟩ : ∃ P : AuxNs2085 B s A → ℚ, P aux_sym_4494 = h_step_31540 ∧ ∀ f, f ≠ aux_sym_4494 → P f = v :=
    ⟨fun f => if f = aux_sym_4494 then h_step_31540 else v, ite_eq_left rfl, fun f h => ite_eq_right h⟩
  have aux_sym_8036 : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → cls q ≠ aux_sym_4494 := fun q hq h =>
    (h_step_22216 q hq).2.2.1 (by rw [h]; exact h_step_8341)
  have hloc : ∀ q ∈ Ps, _ := fun q hq => ((h_step_22216 q ((hPs q).1 hq)).2.2.2.2.2 (aux_sym_2578 (cls q))
    (by exact_mod_cast (hum (cls q)).1.ne') (by rw [padicValRat.of_nat, aux_sym_1515 q hq]))
  refine ⟨fun n => cond n.2 (P n.1) (U n.1), Ps, cls, aux_sym_4494, ?_⟩
  dsimp only [Bool.cond_true, Bool.cond_false]
  refine ⟨?_, hPs, ?_, ?_, ?_⟩
  · rintro ⟨f, _ | _⟩
    · simp only [Bool.cond_false]
      by_cases hf : f = aux_sym_4494
      · rw [hf, h_step_30295]
        exact ⟨h_step_31596, h_step_29370⟩
      · rw [hUo f hf]
        have h1 : 1 ≤ aux_sym_2578 f := (hum f).1
        have h_step_43670 : Height.logHeight₁ ((aux_sym_2578 f : ℕ) : ℚ) = Real.log (aux_sym_2578 f) := by
          rw [Rat.logHeight₁_eq_log_max]
          simp [max_eq_left h1]
        refine ⟨by exact_mod_cast (hum f).1.ne', ?_⟩
        rw [h_step_43670]
        linarith [(hum f).2]
    · simp only [Bool.cond_true]
      by_cases hf : f = aux_sym_4494
      · rw [hf, h_step_8179]
        exact ⟨h_step_55320, h_step_39668⟩
      · rw [h_step_24241 f hf]
        have h_step_43670 : Height.logHeight₁ ((v : ℤ) : ℚ) = aux_sym_17 v := by
          show _ = Real.log (max 1 |(v : ℝ)|)
          rw [Rat.logHeight₁_eq_log_max]
          simp [max_comm]
        refine ⟨by exact_mod_cast aux_sym_6589, ?_⟩
        rw [h_step_43670]
        linarith
  · intro q hq
    have hqv := (hPs q).1 hq
    rw [hUo _ (aux_sym_8036 q hqv), h_step_24241 _ (aux_sym_8036 q hqv)]
    exact ⟨(h_step_22216 q hqv).1, (hloc q hq).1, (h_step_22216 q hqv).2.2.2.1⟩
  · rw [h_step_30295, h_step_8179, h_step_23640]
    refine ⟨h_step_42568, h_step_54162, h_step_33445, fun i => ?_⟩
    have h_step_42733 : aux_sym_4494.aux_decl_401 = 1 := by rw [AuxNs2085.aux_decl_401, ite_eq_right h_step_82]
    rw [h_step_32317 i, h_step_42733, Nat.cast_one]
    exact h_step_21633 i
  · rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
    swap
    · intro q hq
      by_contra h_step_38416
      apply hq
      have hqv : ¬ ((q : ℕ) : ℤ) ∣ v := fun h => h_step_38416 ((hPs q).2 h)
      have hR := h_step_39403 L (w q) q (hwq q).1
      have h0 : ∀ a, aux_sym_7136 (w q) q (x a) = 0 := fun a => by
        have hb := h_step_39395 L (w q) q v (x a) (x (inv a)) (hwq q).1 aux_sym_6589 (hx a).1 (hx a).2.1 (hx (inv a)).2.1
        rw [padicValInt.eq_zero_of_not_dvd hqv] at hb
        simpa using hb
      have h1 : ∀ i, (w q).valuation L (x (fr (β q) i)) = 1 := fun i =>
        ((hR.2.2 _ (hx0 _)).2).2 (h0 _)
      simp [h0, h1]
    have h_step_36105 : aux_sym_4494.sumDef_49 l c W = W := by rw [AuxNs2085.sumDef_49, ite_eq_right h_step_82]
    rw [h_step_30295, h_step_8179, h_step_23640, h_step_36105]
    refine sum_le_of_finset_lem_53 Ps _ _ (fun q => if (cls q).2.1 = 0 then 0 else (A : ℝ))
      (fun q => (padicValInt q v : ℝ)) _ _ _ _ _ _ _ _ _ _ _ _ ?_ hsum ?_ h_step_738 ?_ h_step_49266
    · intro q hq
      have hqv := (hPs q).1 hq
      rw [hUo _ (aux_sym_8036 q hqv), h_step_24241 _ (aux_sym_8036 q hqv)]
      exact mul_le_mul_of_nonneg_right (hloc q hq).2
        (Real.log_nonneg (by exact_mod_cast q.2.one_lt.le))
    · have h_step_37854 : 0 < A := by omega
      have h_step_36781 := hCF v E A δ (Ps.filter fun q => (cls q).2.1 ≠ 0) aux_sym_6589 hE h_step_37854 (by
        intro q hq
        rw [Finset.mem_filter]    at hq
        exact (h_step_22216 q ((hPs q).1 hq.1)).2.2.2.2.1 hq.2)
      have e : ∑ q ∈ Ps, (if (cls q).2.1 = 0 then 0 else (A : ℝ)) * Real.log (q : ℕ) =
          A * ∑ q ∈ Ps.filter fun q => (cls q).2.1 ≠ 0, Real.log (q : ℕ) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h : (cls q).2.1 = 0 <;> simp [h]
      rw [e]
      have h_step_25218 : (0 : ℝ) < A := by exact_mod_cast h_step_37854
      have h_step_47973 : (A : ℝ) ≠ 0 := h_step_25218.ne'
      have aux_sym_2075 : (A : ℝ) * (aux_sym_17 v / A) = aux_sym_17 v := by field_simp
      have hm := mul_le_mul_of_nonneg_left h_step_36781 h_step_25218.le
      rw [mul_add, mul_add, aux_sym_2075] at hm
      linarith
    · positivity

end aux_sym_5167.aux_sym_10678.AuxNs5246
