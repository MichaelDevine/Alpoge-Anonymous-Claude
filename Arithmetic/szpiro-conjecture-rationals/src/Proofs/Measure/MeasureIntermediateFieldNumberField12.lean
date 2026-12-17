module
public import Proofs.Measure.MeasureNumberFieldDerivation

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs3730
open NumberField Filter AuxNs289 AuxNs370

namespace aux_sym_141

def optionDef_6 (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ where
  toFun := aux_sym_5179 w
  map_mul' x y := by
    cases w with
    | none => simp [aux_sym_5179, abs_mul]
    | some q =>
      have := Fact.mk q.2
      simp [aux_sym_5179, padicNorm.mul]
  nonneg' x := by
    cases w with
    | none => exact abs_nonneg _
    | some q =>
      have := Fact.mk q.2
      exact Rat.cast_nonneg.2 (padicNorm.nonneg x)
  eq_zero' x := by
    cases w with
    | none => simp [aux_sym_5179]
    | some q =>
      have := Fact.mk q.2
      constructor
      · intro h
        have h' : ((padicNorm q x : ℚ) : ℝ) = 0 := h
        exact padicNorm.zero_of_padicNorm_eq_zero (p := q) (by exact_mod_cast h')
      · rintro rfl
        simp [aux_sym_5179]
  add_le' x y := by
    cases w with
    | none => simpa [aux_sym_5179] using abs_add_le (x : ℝ) y
    | some q =>
      have := Fact.mk q.2
      show ((padicNorm q (x + y) : ℚ) : ℝ) ≤ ((padicNorm q x : ℚ) : ℝ) + ((padicNorm q y : ℚ) : ℝ)
      exact_mod_cast padicNorm.triangle_ineq x y

@[simp] theorem eq_of_option_lem_17 (w : Option Nat.Primes) (x : ℚ) : optionDef_6 w x = aux_sym_5179 w x := rfl

theorem aux_sym_4397 (w : Option Nat.Primes) (x : ℚ) : 0 ≤ aux_sym_5179 w x := (optionDef_6 w).nonneg x

theorem le_of_option_lem_8 (w : Option Nat.Primes) (μ : ℝ) (hμ : 1 ≤ μ) (h2 : w = none → 2 ≤ μ) (a b : ℚ) :
    optionDef_6 w (a + b) ≤ μ * max (optionDef_6 w a) (optionDef_6 w b) := by
  have hm : 0 ≤ max (optionDef_6 w a) (optionDef_6 w b) := le_trans ((optionDef_6 w).nonneg a) (le_max_left _ _)
  cases w with
  | none =>
    have h := (optionDef_6 none).add_le a b
    have ha := le_max_left (optionDef_6 none a) (optionDef_6 none b)
    have hb := le_max_right (optionDef_6 none a) (optionDef_6 none b)
    have h_step_55639 := h2 rfl
    nlinarith
  | some q =>
    have := Fact.mk q.2
    have h : optionDef_6 (some q) (a + b) ≤ max (optionDef_6 (some q) a) (optionDef_6 (some q) b) := by
      show ((padicNorm q (a + b) : ℚ) : ℝ) ≤ max ((padicNorm q a : ℚ) : ℝ) ((padicNorm q b : ℚ) : ℝ)
      exact_mod_cast padicNorm.nonarchimedean
    nlinarith

theorem aux_le_lem_4697 {q : Nat.Primes} {x : ℚ} (h : ¬ (q : ℕ) ∣ x.den) : aux_sym_5179 (some q) x ≤ 1 := by
  have := Fact.mk q.2
  have h1 : padicNorm q x ≤ 1 := by
    rw [← Rat.num_div_den x, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 h, div_one]
    exact padicNorm.of_int _
  show ((padicNorm q x : ℚ) : ℝ) ≤ 1
  exact_mod_cast h1

theorem aux_le_lem_156 {q : Nat.Primes} {x : ℚ} (h : 1 < aux_sym_5179 (some q) x) :
    ((q : ℕ) : ℝ) ≤ aux_sym_5179 (some q) x := by
  have := Fact.mk q.2
  have h' : (1 : ℚ) < padicNorm q x := by
    have : (1 : ℝ) < ((padicNorm q x : ℚ) : ℝ) := h
    exact_mod_cast this
  have hx : x ≠ 0 := by
    rintro rfl
    norm_num at h'
  have hq : (1 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hx] at h'
  have aux_sym_6589 : 0 < -padicValRat q x := (one_lt_zpow_iff_right₀ hq).1 h'
  have h2 := zpow_le_zpow_right₀ hq.le (show (1 : ℤ) ≤ -padicValRat q x by omega)
  rw [zpow_one, ← padicNorm.eq_zpow_of_nonzero hx] at h2
  show ((q : ℕ) : ℝ) ≤ ((padicNorm q x : ℚ) : ℝ)
  exact_mod_cast h2

theorem aux_eq_zero_lem_1601 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  unfold AuxStruct13.val
  rw [dif_pos z.A.zero_mem]
  exact z.φ.map_zero

theorem eventually_eq_of_number_field_lem_2 {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (𝔸 : AuxNs6563 U J F) (x y : 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i ((x * y) ^ 2) = (𝔸.val i x * 𝔸.val i y) ^ 2 := by
  filter_upwards [𝔸.val_mul (x * y) (x * y), 𝔸.val_mul x y] with i h1 h2
  rw [sq, h1, h2, sq]

theorem eventually_eq_of_number_field_lem {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (𝔸 : AuxNs6563 U J F) (x y u : 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i ((x * y * u) ^ 2) = (𝔸.val i x * 𝔸.val i y * 𝔸.val i u) ^ 2 := by
  filter_upwards [𝔸.val_mul (x * y * u) (x * y * u), 𝔸.val_mul (x * y) u, 𝔸.val_mul x y] with i h1 h2 h3
  rw [sq, h1, h2, h3, sq]

theorem aux_lem_4070 {𝒮 : AuxNs1802} (X : AuxNs1544 𝒮) : X.AuxNs670 X.D := by
  refine ⟨X.vertical, ?_⟩
  rw [linearIndependent_iff']
  intro s g hg j hj
  have key : ∀ u : Finset (Fin X.s), (∑ i ∈ u, g i • X.D i) (X.T j) = ∑ i ∈ u, g i * X.D i (X.T j) := by
    intro u
    refine Finset.induction_on u (by simp) ?_
    intro a u ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]
  have h := key s
  rw [hg, Finset.sum_eq_single j] at h
  · simpa [X.dual] using h.symm
  · intro i _ hij
    rw [X.dual, if_neg hij, mul_zero]
  · intro hjs
    exact absurd hj hjs

theorem log_le_lem_402 {h_step_29502 h_step_39934 δ d c a e AuxNs5709 aux_sym_9184 aux_sym_10993 : ℝ} (hd : h_step_29502 = d) (hδ : 0 < δ) (h_step_21006 : 0 < d)
    (hc : 0 < c) (ha : 0 ≤ a) (he : 0 ≤ e) (hR : a * e = δ * d * c) (hle : e ≤ h_step_39934)
    (hloc : -Real.log c + AuxNs5709 ≤ aux_sym_9184 + aux_sym_10993) :
    Real.log h_step_29502 + Real.log δ ≤ Real.log h_step_39934 + (Real.log a - AuxNs5709) + aux_sym_9184 + aux_sym_10993 := by
  subst hd
  have hpos : 0 < a * e := by rw [hR]; positivity
  have ha' : 0 < a := lt_of_le_of_ne ha fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have aux_sym_7719 : 0 < e := lt_of_le_of_ne he fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have h1 := congrArg Real.log hR
  rw [Real.log_mul ha'.ne' aux_sym_7719.ne', Real.log_mul (by positivity) hc.ne', Real.log_mul hδ.ne' h_step_21006.ne'] at h1
  have h2 := Real.log_le_log aux_sym_7719 hle
  linarith

theorem log_le_of_finset_option_lem {w : Option Nat.Primes} {P : Finset (Option Nat.Primes)} {aux_sym_1531 n N : ℕ} {M μ c AuxNs5709 aux_sym_9184 aux_sym_10993 : ℝ}
    (hD0 : 0 < aux_sym_1531) (hM : 2 ≤ M) (hn : n ≤ N) (hnone : none ∈ P)
    (hP : ∀ q : Nat.Primes, some q ∈ P → (q : ℕ) ∣ aux_sym_1531) (hc : 0 < c)
    (h_step_1405 : w ∈ P → μ = M) (hμ1 : w ∉ P → μ = 1) (hc1 : 1 ≤ μ ^ n * c)
    (h_step_9463 : w ∈ P → aux_sym_10993 = N * Real.log M + Real.log aux_sym_1531) (h_step_18681 : w ∉ P → aux_sym_10993 = 0)
    (hI0 : w = none → AuxNs5709 = 0) (hIq : ∀ q : Nat.Primes, w = some q → AuxNs5709 ≤ Real.log (q : ℕ)) (h_step_4308 : 0 ≤ aux_sym_9184)
    (h_step_12015 : ∀ q : Nat.Primes, w = some q → w ∉ P → aux_sym_9184 = Real.log (q : ℕ) ∨ ((q : ℕ) : ℝ) ≤ c ∨ AuxNs5709 = 0) :
    -Real.log c + AuxNs5709 ≤ aux_sym_9184 + aux_sym_10993 := by
  have aux_sym_7333 : 0 < M := by linarith
  have h_step_14570 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have h_step_54504 : 0 ≤ Real.log (aux_sym_1531 : ℝ) := Real.log_nonneg (by exact_mod_cast hD0)
  by_cases hw : w ∈ P
  · rw [h_step_9463 hw]
    rw [h_step_1405 hw] at hc1
    have h := Real.log_le_log one_pos hc1
    rw [Real.log_one, Real.log_mul (pow_pos aux_sym_7333 _).ne' hc.ne', Real.log_pow] at h
    have hnN : (n : ℝ) * Real.log M ≤ N * Real.log M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_step_14570
    have hI : AuxNs5709 ≤ Real.log aux_sym_1531 := by
      rcases w with _ | q
      · rw [hI0 rfl]
        exact h_step_54504
      · refine (hIq q rfl).trans (Real.log_le_log (by exact_mod_cast q.2.pos) ?_)
        exact_mod_cast Nat.le_of_dvd hD0 (hP q hw)
    linarith
  · rw [h_step_18681 hw]
    rw [hμ1 hw, one_pow, one_mul] at hc1
    have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
    rcases w with _ | q
    · exact absurd hnone hw
    · have h_step_30963 := hIq q rfl
      rcases h_step_12015 q rfl hw with h | h | h
      · linarith
      · have := Real.log_le_log (by exact_mod_cast q.2.pos) h
        linarith
      · linarith

end aux_sym_141

open aux_sym_141

theorem aux_lem_6941 : auxDef_13023 := by
  classical
  intro values points volume aux_sym_6266 split aux_sym_2013 𝒮 X Φ b r t D v hΦ h_step_42392 ht hD aux_sym_6589 hvt
  obtain ⟨Δ, hΔ, hsplit⟩ := split 𝒮 X b r t D v h_step_42392 hD aux_sym_6589 hvt
  have h_step_15124 : ∀ aux_sym_444 : Fin X.s → Φ, ∃ (E : Fin X.s → Derivation ℚ X.K X.K) (𝒯 : Finset (Fin b → X.K))
      (S G : Finset X.K) (n : ℕ), (∀ τ ∈ 𝒯, ∀ a, τ a ∈ intermediateFieldDef_48 X.κ t) ∧
      (aux_sym_7846 X.D (fun k => (aux_sym_444 k : X.K)) ≠ 0 → intermediateFieldDerivationDef_17 X.κ E (fun k => (aux_sym_444 k : X.K)) ∧
        (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ X.K)) ∧ ∀ σ : aux_sym_3292 X.K, σ.AuxNs1035 G S → ∃ τ ∈ 𝒯,
          ∃ B : Fin b → Fin X.s, 1 ≤ σ.μ ^ n * σ.size (aux_sym_7846 (E ∘ B) τ) ∧
            (σ.μ = 1 → (∀ j, σ.size (aux_sym_444 j : X.K) = 1) →
              1 < σ.size (aux_sym_7846 (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)) := by
    intro aux_sym_444
    by_cases h : aux_sym_7846 X.D (fun k => (aux_sym_444 k : X.K)) ≠ 0
    · obtain ⟨hbasis, E, hE⟩ := (aux_sym_6266 𝒮 X).1 _ h
      obtain ⟨𝒯, S, G, n, h_step_12787, hS, hσ⟩ := aux_sym_2013 X.K X.κ X.s b _ E t hbasis hE ht
      exact ⟨E, 𝒯, S, G, n, h_step_12787, fun _ => ⟨hE, hS, hσ⟩⟩
    · exact ⟨X.D, ∅, ∅, ∅, 0, by simp, fun h' => absurd h' h⟩
  choose E 𝒯 S G n h_step_12787 h_step_6957 using h_step_15124
  have aux_sym_8683 : ∀ c : X.K, ∃ q : ℚ, c ∈ (⊥ : IntermediateField ℚ X.K) → algebraMap ℚ X.K q = c := by
    intro c
    by_cases hc : c ∈ (⊥ : IntermediateField ℚ X.K)
    · obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hc
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose ρ hρ using aux_sym_8683
  obtain ⟨aux_sym_5784, h_step_54115⟩ : ∃ aux_sym_5784 : Finset X.K, ∀ aux_sym_444, ∀ c ∈ S aux_sym_444, c ∈ aux_sym_5784 :=
    ⟨Finset.univ.biUnion S, fun aux_sym_444 c hc => Finset.mem_biUnion.2 ⟨aux_sym_444, Finset.mem_univ _, hc⟩⟩
  obtain ⟨aux_sym_1531, hD0, h_step_35735⟩ : ∃ aux_sym_1531 : ℕ, 0 < aux_sym_1531 ∧ ∀ c ∈ aux_sym_5784, (ρ c).den ∣ aux_sym_1531 :=
    ⟨∏ c ∈ aux_sym_5784, (ρ c).den, Finset.prod_pos fun c _ => (ρ c).den_pos, fun c hc => Finset.dvd_prod_of_mem _ hc⟩
  obtain ⟨P, h_step_20590, hP1, hP2⟩ : ∃ P : Finset (Option Nat.Primes), none ∈ P ∧
      (∀ q : Nat.Primes, some q ∈ P → (q : ℕ) ∣ aux_sym_1531) ∧ ∀ q : Nat.Primes, (q : ℕ) ∣ aux_sym_1531 → some q ∈ P := by
    refine ⟨insert none (aux_sym_1531.primeFactors.attach.image fun p => some ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩),
      Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.1 hq with h | h
      · exact absurd h (Option.some_ne_none q)
      · obtain ⟨p, -, hp⟩ := Finset.mem_image.1 h
        have hpq := Option.some_injective _ hp
        subst hpq
        exact Nat.dvd_of_mem_primeFactors p.2
    · intro q hq
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.2 ⟨⟨q, Nat.mem_primeFactors.2 ⟨q.2, hq, hD0.ne'⟩⟩, Finset.mem_attach _ _, rfl⟩
  obtain ⟨M, hM, h_step_22929⟩ : ∃ M : ℝ, 2 ≤ M ∧ ∀ w ∈ P, ∀ c ∈ aux_sym_5784, aux_sym_5179 w (ρ c) ≤ M := by
    refine ⟨2 + ∑ w ∈ P, ∑ c ∈ aux_sym_5784, aux_sym_5179 w (ρ c), ?_, ?_⟩
    · have := Finset.sum_nonneg fun w (_ : w ∈ P) => Finset.sum_nonneg fun c (_ : c ∈ aux_sym_5784) => aux_sym_4397 w (ρ c)
      linarith
    · intro w hw c hc
      have h1 : aux_sym_5179 w (ρ c) ≤ ∑ c' ∈ aux_sym_5784, aux_sym_5179 w (ρ c') :=
        Finset.single_le_sum (f := fun c' => aux_sym_5179 w (ρ c')) (fun c' _ => aux_sym_4397 w _) hc
      have h2 : ∑ c' ∈ aux_sym_5784, aux_sym_5179 w (ρ c') ≤ ∑ w' ∈ P, ∑ c' ∈ aux_sym_5784, aux_sym_5179 w' (ρ c') :=
        Finset.single_le_sum (f := fun w' => ∑ c' ∈ aux_sym_5784, aux_sym_5179 w' (ρ c'))
          (fun w' _ => Finset.sum_nonneg fun c' _ => aux_sym_4397 w' _) hw
      linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ aux_sym_444, n aux_sym_444 ≤ N :=
    ⟨∑ aux_sym_444, n aux_sym_444, fun aux_sym_444 => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ aux_sym_444)⟩
  obtain ⟨h_step_16508, h_step_24880, h_step_17799⟩ : ∃ h_step_16508 : Finset (Fin b → X.K), (∀ aux_sym_444, ∀ τ ∈ 𝒯 aux_sym_444, τ ∈ h_step_16508) ∧
      ∀ τ ∈ h_step_16508, ∀ a, τ a ∈ intermediateFieldDef_48 X.κ t := by
    refine ⟨Finset.univ.biUnion 𝒯, fun aux_sym_444 τ h => Finset.mem_biUnion.2 ⟨aux_sym_444, Finset.mem_univ _, h⟩, ?_⟩
    intro τ h a
    obtain ⟨aux_sym_444, -, h'⟩ := Finset.mem_biUnion.1 h
    exact h_step_12787 aux_sym_444 τ h' a
  obtain ⟨aux_sym_4881, h_step_33257, h_step_35702, h_step_39906, h_step_9901, h_step_32086⟩ : ∃ aux_sym_4881 : Finset X.K, (∀ f ∈ Φ, f ∈ aux_sym_4881) ∧ (∀ aux_sym_444, ∀ g ∈ G aux_sym_444, g ∈ aux_sym_4881) ∧
      (∀ aux_sym_444, ∀ c ∈ S aux_sym_444, c ∈ aux_sym_4881) ∧ (∀ aux_sym_444, ∀ τ ∈ 𝒯 aux_sym_444, ∀ a, τ a ∈ aux_sym_4881) ∧
      ∀ aux_sym_444, ∀ τ ∈ 𝒯 aux_sym_444, ∀ B : Fin b → Fin X.s, aux_sym_7846 (E aux_sym_444 ∘ B) τ ∈ aux_sym_4881 :=
    ⟨Φ ∪ Finset.univ.biUnion G ∪ Finset.univ.biUnion S ∪
        Finset.univ.biUnion (fun aux_sym_444 => (𝒯 aux_sym_444).biUnion fun τ => Finset.univ.image τ) ∪
        Finset.univ.biUnion (fun aux_sym_444 => (𝒯 aux_sym_444).biUnion fun τ =>
          Finset.univ.image fun B : Fin b → Fin X.s => aux_sym_7846 (E aux_sym_444 ∘ B) τ),
      fun f hf => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hf))),
      fun aux_sym_444 g hg => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨aux_sym_444, Finset.mem_univ _, hg⟩)))),
      fun aux_sym_444 c hc => Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨aux_sym_444, Finset.mem_univ _, hc⟩))),
      fun aux_sym_444 τ hτ a => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨aux_sym_444, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩⟩⟩)),
      fun aux_sym_444 τ hτ B => Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨aux_sym_444, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_image.2 ⟨B, Finset.mem_univ _, rfl⟩⟩⟩)⟩
  have hV := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨_, h_step_44010⟩ := volume 𝒮 X Φ X.s X.D hΦ (aux_lem_4070 X)
  obtain ⟨_, h_step_24510⟩ := volume 𝒮 X Φ r v hΦ aux_sym_6589
  have h_step_31441 := points 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 X.K X.ι aux_sym_4881
  have h_step_4450 : ∀ᶠ i in 𝒮.U, ∀ aux_sym_444 : Fin X.s → Φ, aux_sym_7846 X.D (fun k => (aux_sym_444 k : X.K)) ≠ 0 → ∀ c ∈ S aux_sym_444,
      𝒮.𝔸.val i (X.ι c) = ρ c := by
    refine Filter.eventually_all.2 fun aux_sym_444 => ?_
    by_cases hg : aux_sym_7846 X.D (fun k => (aux_sym_444 k : X.K)) ≠ 0
    · have hc : ∀ᶠ i in 𝒮.U, ∀ c ∈ S aux_sym_444, 𝒮.𝔸.val i (X.ι c) = ρ c := by
        refine (Filter.eventually_all_finset _).2 fun c hc => ?_
        have h1 : X.ι (algebraMap ℚ X.K (ρ c)) = X.ι c := congrArg X.ι (hρ c ((h_step_6957 aux_sym_444 hg).2.1 c hc))
        have h2 : X.ι (algebraMap ℚ X.K (ρ c)) = ((ρ c : ℚ) : 𝒮.𝔸.L) :=
          eq_ratCast (X.ι.comp (algebraMap ℚ X.K)) (ρ c)
        filter_upwards [hV.1 (ρ c)] with i hi
        rw [← h1, h2]
        exact hi.trans (Rat.cast_id (ρ c))
      filter_upwards [hc] with i hi _ using hi
    · exact Filter.Eventually.of_forall fun i h => absurd h hg
  have h_step_39194 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (X.ι Δ) ≠ 0 := hV.2.2.2.1 _ ((map_ne_zero X.ι).2 hΔ)
  have hmul : ∀ᶠ i in 𝒮.U, ∀ (aux_sym_444 : Fin X.s → Φ) (B : Fin b → Fin X.s) (B' : Fin r → Fin X.s), ∀ τ ∈ 𝒯 aux_sym_444,
      𝒮.𝔸.val i ((X.ι (aux_sym_7846 D τ) * X.ι (aux_sym_7846 v ((fun k => (aux_sym_444 k : X.K)) ∘ B'))) ^ 2) =
        (𝒮.𝔸.val i (X.ι (aux_sym_7846 D τ)) * 𝒮.𝔸.val i (X.ι (aux_sym_7846 v ((fun k => (aux_sym_444 k : X.K)) ∘ B')))) ^ 2 ∧
      𝒮.𝔸.val i ((X.ι Δ * X.ι (aux_sym_7846 X.D fun k => (aux_sym_444 k : X.K)) * X.ι (aux_sym_7846 (E aux_sym_444 ∘ B) τ)) ^ 2) =
        (𝒮.𝔸.val i (X.ι Δ) * 𝒮.𝔸.val i (X.ι (aux_sym_7846 X.D fun k => (aux_sym_444 k : X.K))) *
          𝒮.𝔸.val i (X.ι (aux_sym_7846 (E aux_sym_444 ∘ B) τ))) ^ 2 :=
    Filter.eventually_all.2 fun aux_sym_444 => Filter.eventually_all.2 fun B => Filter.eventually_all.2 fun B' =>
      (Filter.eventually_all_finset _).2 fun τ _ =>
        (eventually_eq_of_number_field_lem_2 _ _ _).and (eventually_eq_of_number_field_lem _ _ _ _)
  refine ⟨Δ, h_step_16508, P, N * Real.log M + Real.log aux_sym_1531, hΔ, h_step_17799, ?_⟩
  filter_upwards [h_step_44010, h_step_24510, h_step_31441, h_step_4450, h_step_39194, hmul] with i hi1 aux_sym_3241 h_step_49003 h_step_28542 h_step_17874 h_step_23783
  obtain ⟨z, hz⟩ := h_step_49003
  intro w
  obtain ⟨h_step_22704, ⟨f, hf, hfne, h_step_9062⟩, -⟩ := hi1.1 w
  obtain ⟨-, -, h_step_21305⟩ := aux_sym_3241.1 w
  obtain ⟨aux_sym_444, rfl⟩ : ∃ aux_sym_444 : Fin X.s → Φ, (fun k => (aux_sym_444 k : X.K)) = f := ⟨fun k => ⟨f k, (hf k).1⟩, rfl⟩
  obtain ⟨hE, -, hσ⟩ := h_step_6957 aux_sym_444 hfne
  have hμ1 : (1 : ℝ) ≤ if w ∈ P then M else 1 := by
    split_ifs
    · linarith
    · exact le_rfl
  have h_step_55639 : w = none → (2 : ℝ) ≤ if w ∈ P then M else 1 := by
    rintro rfl
    rw [if_pos h_step_20590]
    exact hM
  have h_step_17833 : aux_sym_3292.AuxNs1035 (aux_sym_3292.mk ℚ z (optionDef_6 w) (if w ∈ P then M else 1) hμ1 (le_of_option_lem_8 w _ hμ1 h_step_55639))
      (G aux_sym_444) (S aux_sym_444) := by
    refine ⟨fun g hg => (hz g (h_step_35702 aux_sym_444 g hg)).1, fun c hc => ?_⟩
    show aux_sym_5179 w (z.val c) ≤ if w ∈ P then M else 1
    rw [(hz c (h_step_39906 aux_sym_444 c hc)).2, h_step_28542 aux_sym_444 hfne c hc]
    split_ifs with hw
    · exact h_step_22929 w hw c (h_step_54115 aux_sym_444 c hc)
    · rcases w with _ | q
      · exact absurd h_step_20590 hw
      · exact aux_le_lem_4697 fun hq => hw (hP2 q (Nat.dvd_trans hq (h_step_35735 c (h_step_54115 aux_sym_444 c hc))))
  obtain ⟨τ, hτ, B, hc1, aux_sym_514⟩ := hσ _ h_step_17833
  simp only [aux_sym_3292.size] at hc1 aux_sym_514
  have h_step_55273 : aux_sym_7846 (E aux_sym_444 ∘ B) τ ≠ 0 := by
    intro h0
    rw [h0, aux_eq_zero_lem_1601, map_zero, mul_zero] at hc1
    exact absurd hc1 (by norm_num)
  rw [(hz _ (h_step_32086 aux_sym_444 τ hτ B)).2] at hc1 aux_sym_514
  simp only [eq_of_option_lem_17] at hc1 aux_sym_514
  have hc0 : 0 < aux_sym_5179 w (𝒮.𝔸.val i (X.ι (aux_sym_7846 (E aux_sym_444 ∘ B) τ))) :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos hc1) (pow_nonneg (zero_le_one.trans hμ1) _)
  have h_step_49405 : Function.Injective B := by
    intro a a' aux_sym_9233
    by_contra aux_sym_8036
    apply h_step_55273
    unfold aux_sym_7846
    exact Matrix.det_zero_of_row_eq aux_sym_8036 (funext fun k => by simp only [Matrix.of_apply, Function.comp_apply, aux_sym_9233])
  obtain ⟨B', hB'⟩ := hsplit _ (E aux_sym_444) hE B h_step_49405
  have aux_sym_8526 := hB' τ (h_step_12787 aux_sym_444 τ hτ)
  have h_step_28888 : aux_sym_7846 D τ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_pow two_ne_zero] at aux_sym_8526
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hΔ hfne) h_step_55273) aux_sym_8526.symm
  have h_step_51694 := congrArg X.ι aux_sym_8526
  simp only [map_pow, map_mul] at h_step_51694
  have hR := congrArg (fun x => optionDef_6 w (𝒮.𝔸.val i x)) h_step_51694
  rw [(h_step_23783 aux_sym_444 B B' τ hτ).1, (h_step_23783 aux_sym_444 B B' τ hτ).2, AbsoluteValue.map_pow, AbsoluteValue.map_pow,
    AbsoluteValue.map_mul, AbsoluteValue.map_mul, AbsoluteValue.map_mul] at hR
  have hR' := (sq_eq_sq₀ (mul_nonneg ((optionDef_6 w).nonneg _) ((optionDef_6 w).nonneg _))
    (mul_nonneg (mul_nonneg ((optionDef_6 w).nonneg _) ((optionDef_6 w).nonneg _)) ((optionDef_6 w).nonneg _))).1 hR
  simp only [eq_of_option_lem_17] at hR'
  refine ⟨τ, h_step_24880 aux_sym_444 τ hτ, h_step_28888, ?_⟩
  refine log_le_lem_402 h_step_9062 (by simpa using (optionDef_6 w).pos h_step_17874) (h_step_9062 ▸ h_step_22704) hc0 (aux_sym_4397 _ _)
    (aux_sym_4397 _ _) hR' (h_step_21305 _ fun k => hf (B' k)) ?_
  refine log_le_of_finset_option_lem (μ := if w ∈ P then M else 1) hD0 hM (hN aux_sym_444) h_step_20590 hP1 hc0 (fun hw => if_pos hw)
    (fun hw => if_neg hw) hc1 (fun hw => if_pos hw) (fun hw => if_neg hw) ?_ ?_ ?_ ?_
  · rintro rfl
    rfl
  · rintro q rfl
    simp only [Option.elim_some]
    split_ifs
    · exact le_rfl
    · exact Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  · rcases w with _ | q
    · exact le_rfl
    · simp only [Option.elim_some]
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
      · exact le_rfl
  · rintro q rfl hw
    by_cases h_step_49614 : q ∈ 𝒮.E i
    · left
      simp only [Option.elim_some]
      rw [if_pos h_step_49614]
    · right
      have hunit : ∀ j, aux_sym_5179 (some q) (z.val (aux_sym_444 j : X.K)) = 1 := fun j => by
        rw [(hz _ (h_step_33257 _ (hf j).1)).2]
        exact (hf j).2 q rfl h_step_49614
      rcases aux_sym_514 (if_neg hw) hunit with h | h
      · left
        exact aux_le_lem_156 h
      · right
        simp only [Option.elim_some]
        refine if_neg ?_
        push_neg
        intro k
        rw [← (hz _ (h_step_9901 aux_sym_444 τ hτ k)).2]
        exact h k

end aux_sym_5167.V.aux_sym_6479.AuxNs3730
