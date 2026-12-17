module
public import Proofs.Measure.MeasureGaloisNumberField358
public import Proofs.Measure.MeasureGaloisNumberFieldEq142
public import Proofs.Measure.MeasureGaloisNumberField256
public import Proofs.Measure.MeasureGaloisNumberFieldEq150
public import Proofs.Measure.MeasureGaloisNumberFieldEq165

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field.AuxNs4978.AuxNs1161
open aux_sym_4249 aux_sym_10020 AuxNs355

namespace AuxNs3653

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem eq_of_ring_hom_lem_394 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (aux_sym_10033.aux_sym_8762 x e).map φ = aux_sym_10033.aux_sym_8762 (φ x.1, φ x.2) e := by
  ext i j
  simp [aux_sym_10033.aux_sym_8762, map_mul, map_pow]

theorem le_of_matrix_lem_60 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A B : M.Sub ι) : AuxStruct315.rel (A.map t) (B.map t) ≤ AuxStruct315.rel A B := by
  rw [← aux_sym_3844.aux_eq_lem_6490, ← aux_sym_3844.aux_eq_lem_6490]
  exact ENNReal.toReal_mono (aux_sym_3844.aux_ne_lem_71 _ _) (AuxStruct318.aux_le_lem_1306 _ t A B)

theorem aux_eq_lem_3410 {k : ℕ} (E : h.AuxNs4061 k) (p : aux_sym_360 L) {E₁ E₂ : aux_sym_10033.AuxStruct29 (h.A.res p.1.P).M k}
    (h₁ : E.AuxNs3959 p E₁) (h₂ : E.AuxNs3959 p E₂) : E₁ = E₂ := by
  rcases E₁ with ⟨g, dt, ap, z, R, it⟩
  rcases E₂ with ⟨g', h_step_5115, ap', z', R', it'⟩
  obtain ⟨hg1, aux_sym_10234, hR1⟩ := h₁
  obtain ⟨hg2, hz2, h_step_2433⟩ := h₂
  have e1 : g = g' := funext fun v => (hg1 v).trans (hg2 v).symm
  have e2 : z = z' := funext fun v => (aux_sym_10234 v).trans (hz2 v).symm
  have aux_sym_7858 : R = R' := hR1.trans h_step_2433.symm
  subst e1 e2 aux_sym_7858
  rfl

theorem aux_le_lem_4745 {k : ℕ} (E : h.AuxNs4061 k) (q : aux_sym_360 L) (E' : aux_sym_10033.AuxStruct29 (h.A.res q.1.P).M k) (hE : E.AuxNs3959 q E')
    (e : ℕ) : 0 ≤ aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e) := by
  have h1 := aux_sym_3844.aux_sym_4351.monotone (h.aux_le_lem_9334 E q E' hE e)
  rw [(h.res q).aux_sym_9838] at h1
  linarith

theorem aux_le_lem_452 {k : ℕ} (E : h.AuxNs4061 k) (p : 𝓞 L × 𝓞 L) (q : aux_sym_360 L) (e : ℕ) :
    ((h.res q).red (E.aux_sym_10797 e e)).map (aux_sym_10033.aux_sym_8762 (q.1.ι p.1, q.1.ι p.2) e) ≤
      (h.res q).red ((E.aux_sym_10797 e e).map (aux_sym_10033.aux_sym_8762 ((p.1 : L), (p.2 : L)) e)) := by
  have aux_sym_398 : toF (aux_sym_10033.aux_sym_8762 p e) = aux_sym_10033.aux_sym_8762 ((p.1 : L), (p.2 : L)) e := eq_of_ring_hom_lem_394 _ p e
  have h_step_33668 : (aux_sym_10033.aux_sym_8762 p e).map q.1.ι = aux_sym_10033.aux_sym_8762 (q.1.ι p.1, q.1.ι p.2) e := eq_of_ring_hom_lem_394 _ p e
  rw [← aux_sym_398, ← h_step_33668]
  exact (h.res q).aux_sym_8319 _ _

theorem aux_le_lem_4668 {k : ℕ} (E : h.AuxNs4061 k) (p : 𝓞 L × 𝓞 L) (q : aux_sym_360 L) (e : ℕ) :
    0 ≤ aux_sym_3844.aux_sym_6360 ((E.aux_sym_10797 e e).map (aux_sym_10033.aux_sym_8762 ((p.1 : L), (p.2 : L)) e)) -
      aux_sym_3844.aux_sym_6360 (M := (h.A.res q.1.P).M) (((h.res q).red (E.aux_sym_10797 e e)).map (aux_sym_10033.aux_sym_8762 (q.1.ι p.1, q.1.ι p.2) e)) := by
  have h1 := aux_sym_3844.aux_sym_4351.monotone (aux_le_lem_452 h E p q e)
  rw [(h.res q).aux_sym_9838] at h1
  linarith

theorem aux_le_lem_9037 {k : ℕ} (E : h.AuxNs4061 k) (p : 𝓞 L × 𝓞 L) (hp : p ≠ 0) (q : aux_sym_360 L)
    (E' : aux_sym_10033.AuxStruct29 (h.A.res q.1.P).M k) (hE : E.AuxNs3959 q E') (hq : (q.1.ι p.1, q.1.ι p.2) ≠ 0) (e : ℕ) :
    AuxStruct315.aux_decl_247 ((h.res q).red ((E.aux_sym_10797 e e).map (aux_sym_10033.aux_sym_8762 ((p.1 : L), (p.2 : L)) e)))
        ((E'.aux_sym_10797 e e).map (aux_sym_10033.aux_sym_8762 (q.1.ι p.1, q.1.ι p.2) e)) ≤
      2 * ((aux_sym_3844.aux_sym_6360 ((E.aux_sym_10797 e e).map (aux_sym_10033.aux_sym_8762 ((p.1 : L), (p.2 : L)) e)) -
        aux_sym_3844.aux_sym_6360 (M := (h.A.res q.1.P).M) (((h.res q).red (E.aux_sym_10797 e e)).map (aux_sym_10033.aux_sym_8762 (q.1.ι p.1, q.1.ι p.2) e))) +
        AuxStruct315.rel ((h.res q).red (E.aux_sym_10797 e e)) (E'.aux_sym_10797 e e)) +
      (aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)) := by
  have hxa := aux_le_lem_452 h E p q e
  set a := (h.res q).red ((E.aux_sym_10797 e e).map (aux_sym_10033.aux_sym_8762 ((p.1 : L), (p.2 : L)) e)) with ha
  set b := (E'.aux_sym_10797 e e).map (aux_sym_10033.aux_sym_8762 (q.1.ι p.1, q.1.ι p.2) e) with hb
  set x := ((h.res q).red (E.aux_sym_10797 e e)).map (aux_sym_10033.aux_sym_8762 (q.1.ι p.1, q.1.ι p.2) e) with hx
  have hla : aux_sym_3844.aux_sym_6360 (M := (h.A.res q.1.P).M) a =
      aux_sym_3844.aux_sym_6360 ((E.aux_sym_10797 e e).map (aux_sym_10033.aux_sym_8762 ((p.1 : L), (p.2 : L)) e)) := (h.res q).aux_sym_9838 _
  have hp' : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have h1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have h2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    have h_step_48525 : p.1 = 0 := by exact_mod_cast h1
    have h2' : p.2 = 0 := by exact_mod_cast h2
    exact Prod.ext h_step_48525 h2'
  have h_step_25211 : aux_sym_3844.aux_sym_6360 ((E.aux_sym_10797 e e).map (aux_sym_10033.aux_sym_8762 ((p.1 : L), (p.2 : L)) e)) = E.aux_sym_7793 e := by
    rw [← E.aux_eq_lem_8791 e hp', aux_sym_10033.AuxNs4727.aux_sym_5305 _ hp', E.aux_eq_lem_9195]
  have h_step_6714 : aux_sym_3844.aux_sym_6360 b = E'.aux_sym_7793 e := by
    rw [hb, ← E'.aux_eq_lem_8791 e hq, aux_sym_10033.AuxNs4727.aux_sym_5305 _ hq, E'.aux_eq_lem_9195]
  have h_step_3600 : AuxStruct315.rel a b ≤ AuxStruct315.rel a x + AuxStruct315.rel x b := AuxStruct315.aux_le_lem_7259 _ _ _
  have hax : AuxStruct315.rel a x = aux_sym_3844.aux_sym_6360 a - aux_sym_3844.aux_sym_6360 x := by
    rw [AuxStruct315.aux_eq_lem_12754, sup_eq_left.2 hxa, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150]
  have hxb : AuxStruct315.rel x b ≤ AuxStruct315.rel ((h.res q).red (E.aux_sym_10797 e e)) (E'.aux_sym_10797 e e) :=
    le_of_matrix_lem_60 _ _ _
  have hd : AuxStruct315.aux_decl_247 a b = 2 * AuxStruct315.rel a b + (aux_sym_3844.aux_sym_6360 b - aux_sym_3844.aux_sym_6360 a) := by
    have aux_sym_6589 := AuxStruct315.aux_eq_lem_9494 a b
    rw [aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150] at aux_sym_6589
    rw [AuxStruct315.aux_eq_lem_3486]
    linarith
  have hg1 := aux_le_lem_4745 h E q E' hE (e - 1)
  have h_step_40165 : E'.aux_sym_7793 e - E.aux_sym_7793 e ≤ aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e) := by
    unfold aux_sym_10033.AuxStruct29.aux_sym_7793
    linarith
  rw [hd]
  linarith

end AuxNs3653

namespace AuxNs3653

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem log_sum_le_lem_65 {k : ℕ} (E : h.AuxNs4061 k) (c : ℝ) :
    2 * (E.aux_sym_5734 : ℝ) * (∑ v, h.aux_decl_136 (E.z v) + c * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) ≤
      logSumDef_30 h (2 + 2 * max c 0) E 1 := by
  have hS := sum_le_lem_132 h E
  have hΛ := log_le_lem_551 h E
  have hm : 0 ≤ max c 0 := le_max_right _ _
  have aux_sym_7610 : c ≤ max c 0 := le_max_left _ _
  have hr : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  rw [aux_eq_lem_16254]
  unfold aux_decl_39
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  set S := ∑ v, h.aux_decl_136 (E.z v)
  set r : ℝ := (E.aux_sym_5734 : ℝ)
  set Λ := Real.log (2 * E.H * (r + 1))
  rcases eq_or_lt_of_le hr with h0 | hpos
  · have hR : 0 ≤ (2 + 2 * max c 0) * (r + 1) * (S + (r + 1) ^ 2 * Λ) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (add_nonneg hS (mul_nonneg (sq_nonneg _) hΛ))
    have hL : 2 * r * (S + c * r ^ 2 * Real.log (2 * E.H * r)) = 0 := by rw [← h0]; ring
    rw [hL]
    exact hR
  · have h1 : (1 : ℝ) ≤ r := by
      have h3 : (1 : ℕ) ≤ E.aux_sym_5734 := by
        rcases Nat.eq_zero_or_pos E.aux_sym_5734 with h' | h'
        · exfalso
          have h4 : r = 0 := by simp only [r, h', Nat.cast_zero]
          linarith
        · exact h'
      have h2 : ((1 : ℕ) : ℝ) ≤ (E.aux_sym_5734 : ℝ) := Nat.cast_le.2 h3
      simpa [r] using h2
    have h_step_17229 : 0 ≤ Real.log (2 * E.H * r) := Real.log_nonneg (by nlinarith)
    have hl : Real.log (2 * E.H * r) ≤ Λ := Real.log_le_log (by positivity) (by nlinarith)
    have hA : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * ((r + 1) ^ 2 * Λ) := by
      have e1 : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * r ^ 2 * Real.log (2 * E.H * r) := by
        have : 0 ≤ r ^ 2 * Real.log (2 * E.H * r) := mul_nonneg (sq_nonneg _) h_step_17229
        nlinarith
      have e2 : r ^ 2 * Real.log (2 * E.H * r) ≤ (r + 1) ^ 2 * Λ := by
        have : r ^ 2 ≤ (r + 1) ^ 2 := by nlinarith
        exact mul_le_mul this hl h_step_17229 (by positivity)
      have aux_sym_7858 : max c 0 * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * ((r + 1) ^ 2 * Λ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e2 hm
      linarith
    have hB : S + c * r ^ 2 * Real.log (2 * E.H * r) ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) := by
      have : 0 ≤ (r + 1) ^ 2 * Λ := mul_nonneg (sq_nonneg _) hΛ
      nlinarith
    have hB0 : 0 ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) :=
      mul_nonneg (by linarith) (add_nonneg hS (mul_nonneg (sq_nonneg _) hΛ))
    calc 2 * r * (S + c * r ^ 2 * Real.log (2 * E.H * r))
        ≤ 2 * r * ((1 + max c 0) * (S + (r + 1) ^ 2 * Λ)) := by
          apply mul_le_mul_of_nonneg_left hB; positivity
      _ ≤ 2 * (r + 1) * ((1 + max c 0) * (S + (r + 1) ^ 2 * Λ)) := by nlinarith
      _ = (2 + 2 * max c 0) * (r + 1) * (S + (r + 1) ^ 2 * Λ) := by ring

end AuxNs3653

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

open AuxNs3653 in
theorem aux_sym_6813 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.AuxNs4061 k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → aux_sym_360 L → ℝ, ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.aux_sym_5734 → (∀ q, 0 ≤ ε e q) ∧
      (∀ s : Finset (aux_sym_360 L), ∑ q ∈ s, ε e q * h.logCardDef_9 q ≤ logSumDef_30 h c E Hp) ∧
      ∀ (q : aux_sym_360 L) (E' : aux_sym_10033.AuxStruct29 (h.A.res q.1.P).M k), E.AuxNs3959 q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        AuxStruct315.aux_decl_247 ((h.res q).red ((E.aux_sym_10797 e e).map (aux_sym_10033.aux_sym_8762 ((p.1 : L), (p.2 : L)) e)))
          ((E'.aux_sym_10797 e e).map (aux_sym_10033.aux_sym_8762 (q.1.ι p.1, q.1.ι p.2) e)) ≤ ε e q := by
  classical
  obtain ⟨c1, hc1, H1⟩ := number_field_finset_ne_zero_lem h
  obtain ⟨c2, aux_sym_514, H2⟩ := finset_sum_le_lem_49 h
  obtain ⟨aux_sym_10146, aux_sym_5587⟩ := MeasureGaloisNs129.sum_le_lem_220 h
  have hc3 : 0 ≤ 2 + 2 * max aux_sym_10146 0 := by have := le_max_right aux_sym_10146 0; linarith
  refine ⟨2 * c1 + 2 * c2 + (2 + 2 * max aux_sym_10146 0), by positivity, ?_⟩
  intro k E p Hp hp hHp hp1 hp2
  let ev : ℕ → aux_sym_360 L → ℝ := fun e q =>
    aux_sym_3844.aux_sym_6360 ((E.aux_sym_10797 e e).map (aux_sym_10033.aux_sym_8762 ((p.1 : L), (p.2 : L)) e)) -
      aux_sym_3844.aux_sym_6360 (M := (h.A.res q.1.P).M) (((h.res q).red (E.aux_sym_10797 e e)).map (aux_sym_10033.aux_sym_8762 (q.1.ι p.1, q.1.ι p.2) e))
  let G : ℕ → aux_sym_360 L → ℝ := fun e =>
    if he : 1 ≤ e ∧ e ≤ 2 * E.aux_sym_5734 then Classical.choose (H2 E e he.1 he.2) else fun _ => 0
  let X : aux_sym_360 L → ℝ := fun q =>
    if hx : ∃ E' : aux_sym_10033.AuxStruct29 (h.A.res q.1.P).M k, E.AuxNs3959 q E' then
      ∑ e ∈ Finset.Icc 1 (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 (hx.choose.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)) else 0
  have h_step_54353 : ∀ q, 0 ≤ X q := fun q => by
    simp only [X]
    split_ifs with hx
    · exact Finset.sum_nonneg fun e _ => aux_le_lem_4745 h E q _ hx.choose_spec e
    · exact le_rfl
  have h_step_44258 : ∀ s : Finset (aux_sym_360 L), ∑ q ∈ s, X q * h.logCardDef_9 q ≤ logSumDef_30 h (2 + 2 * max aux_sym_10146 0) E 1 := fun s => by
    have hs : ∑ q ∈ s, X q * h.logCardDef_9 q =
        ∑ q ∈ s.filter (fun q => ∃ E' : aux_sym_10033.AuxStruct29 (h.A.res q.1.P).M k, E.AuxNs3959 q E'), X q * h.logCardDef_9 q := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with hx
      · rfl
      · simp [X, hx]
    rw [hs]
    refine (aux_sym_5587 E _ X fun q hq => ?_).trans (log_sum_le_lem_65 h E aux_sym_10146)
    have hx := (Finset.mem_filter.1 hq).2
    exact ⟨hx.choose, hx.choose_spec, by simp only [X, dif_pos hx]⟩
  refine ⟨fun e q => 2 * (ev e q + G e q) + X q, ?_⟩
  intro e he1 aux_sym_5187
  have hG : G e = Classical.choose (H2 E e he1 aux_sym_5187) := by simp only [G, dif_pos (And.intro he1 aux_sym_5187)]
  have h_step_22058 := Classical.choose_spec (H2 E e he1 aux_sym_5187)
  rw [← hG] at h_step_22058
  obtain ⟨h_step_41509, h_step_26399, h_step_51441⟩ := h_step_22058
  refine ⟨fun q => ?_, fun s => ?_, fun q E' hE hq => ?_⟩
  · have := aux_le_lem_4668 h E p q e
    have := h_step_41509 q
    have := h_step_54353 q
    simp only [ev] at *
    linarith
  · have h1 := H1 E p Hp hp hHp hp1 hp2 e he1 aux_sym_5187 s
    have h2 := h_step_26399 s
    have h3 := h_step_44258 s
    have hb1 := aux_le_lem_828 h aux_sym_514 E hHp
    have h_step_52102 := aux_le_lem_828 h hc3 E hHp
    have hsplit : ∑ q ∈ s, (2 * (ev e q + G e q) + X q) * h.logCardDef_9 q =
        2 * ∑ q ∈ s, ev e q * h.logCardDef_9 q + 2 * ∑ q ∈ s, G e q * h.logCardDef_9 q + ∑ q ∈ s, X q * h.logCardDef_9 q := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]
    have h_step_27145 : logSumDef_30 h (2 * c1 + 2 * c2 + (2 + 2 * max aux_sym_10146 0)) E Hp =
        2 * logSumDef_30 h c1 E Hp + 2 * logSumDef_30 h c2 E Hp + logSumDef_30 h (2 + 2 * max aux_sym_10146 0) E Hp := by
      simp only [aux_eq_lem_16254]; ring
    rw [h_step_27145]
    simp only [ev] at h1 ⊢
    linarith
  · have hd := aux_le_lem_9037 h E p hp q E' hE hq e
    have hrel := h_step_51441 q E' hE
    have h_step_55377 : aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e) ≤ X q := by
      have hx : ∃ E'' : aux_sym_10033.AuxStruct29 (h.A.res q.1.P).M k, E.AuxNs3959 q E'' := ⟨E', hE⟩
      have hu : hx.choose = E' := aux_eq_lem_3410 h E q hx.choose_spec hE
      simp only [X, dif_pos hx, hu]
      exact Finset.single_le_sum (f := fun e => aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e))
        (fun e _ => aux_le_lem_4745 h E q E' hE e) (Finset.mem_Icc.2 ⟨he1, aux_sym_5187⟩)
    simp only [ev]
    linarith

end aux_sym_9833.Field.AuxNs4978.AuxNs1161
