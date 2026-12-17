module

public import Proofs.ZMod.ZmodFinsetCard14

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs325
open aux_sym_1069 (aux_lem_24822 aux_sym_10186 aux_lem_22342 aux_eq_lem_14729 aux_lem_22646 sum_eq_of_finset_lem_43
  aux_sym_9113 aux_sym_10511)

variable {Δ : Type} {q r m k : ℕ} [NeZero q] [NeZero r] [NeZero m] [NeZero k]

theorem aux_le_lem_4354 {X : aux_sym_1797 → ZMod q} {V : aux_sym_1797 → ℤ} (hX : AuxNs2909 X) (hi : Indep X V) {b : ℝ}
    (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    aux_sym_297 (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  classical
  refine (le_of_finset_card_lem_19 hX hi (fun (v : ℤ) (x : ZMod q) => ((x + v).val : ℤ) ≠ x.val + v)
    fun ω => ?_).trans_eq (by rw [ZMod.card])
  convert (card_lem_12 q (V ω)).trans (hb ω)

theorem finset_of_zmod_lem_9 {X : aux_sym_1797 → ZMod q} {Z : aux_sym_1797 → Δ} (hX : AuxNs2909 X) (hi : Indep X Z) (c : ℤ)
    (P : Δ → ℤ → Prop) : aux_sym_297 (fun ω => P (Z ω) ((X ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + q), aux_sym_297 fun ω => P (Z ω) a :=
  (aux_eq_lem_14091 hX hi fun z (x : ZMod q) => P z (x.val + c)).trans
    (zmod_finset_eq_lem_7 q c fun a => aux_sym_297 fun ω => P (Z ω) a)

theorem finset_mem_of_zmod_lem_2 {E : aux_sym_1797 → ZMod m} {K : aux_sym_1797 → ZMod k} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 (aux_sym_352 E K))
    (hi : Indep (aux_sym_352 E K) Z) (c : ℤ) (P : Δ → ℤ → Prop) :
    aux_sym_297 (fun ω => P (Z ω) ((E ω).val + m * (K ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + m * k), aux_sym_297 fun ω => P (Z ω) a :=
  (aux_eq_lem_14091 hE hi fun z (x : ZMod m × ZMod k) => P z (x.1.val + m * x.2.val + c)).trans
    (zmod_finset_lem_2 m k c fun a => aux_sym_297 fun ω => P (Z ω) a)

theorem aux_lem_16472 (hk : q / m = k) {X : aux_sym_1797 → ZMod q} {Z : aux_sym_1797 → Δ} (hX : AuxNs2909 X)
    (hi : Indep X Z) : ∃ (E : aux_sym_1797 → ZMod m) (K : aux_sym_1797 → ZMod k), AuxNs2909 (aux_sym_352 E K) ∧
      Indep (aux_sym_352 E K) Z ∧ aux_sym_297 (fun ω => ((X ω).val : ℤ) ≠ (E ω).val + m * (K ω).val) ≤ m / q := by
  classical
  have hN : m * k ≤ q := hk ▸ Nat.mul_div_le q m
  have hm := NeZero.pos m
  have := NeZero.ne (q : ℝ); have := NeZero.ne (m : ℝ); have := NeZero.ne (k : ℝ)
  let d : ℕ → ZMod m × ZMod k := fun n => (n, (n / m : ℕ))
  have hd : ∀ n < m * k, (d n).1.val + m * (d n).2.val = n := fun n hn => by
    simp [d, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hn), Nat.mod_add_div]
  have hc : ∀ c : ZMod m × ZMod k, c.1.val + m * c.2.val < m * k ∧ d (c.1.val + m * c.2.val) = c :=
    fun c => ⟨by nlinarith [ZMod.val_lt c.1, ZMod.val_lt c.2], by
      simp [d, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt c.1)]⟩
  obtain ⟨U, hU, h_step_54534⟩ := aux_lem_9289 (ZMod m × ZMod k) (hX.1.aux_sym_352 hi.2.1)
  let W : aux_sym_1797 → ZMod m × ZMod k := fun ω => if (X ω).val < m * k then d (X ω).val else U ω
  have hS : Loc fun ω => (X ω).val < m * k := hX.1.comp fun x => x.val < m * k
  have hW : Loc W := (hX.1.aux_sym_352 hU.1).comp fun p => if p.1.val < m * k then d p.1.val else p.2
  have hcard : (Fintype.card (ZMod m × ZMod k) : ℝ) = m * k := by simp
  have h₁ : ∀ (B : Δ → Prop) c, aux_sym_297 (fun ω => W ω = c ∧ B (Z ω) ∧ (X ω).val < m * k) =
      aux_sym_297 (fun ω => B (Z ω)) / q := fun B c => by
    rw [aux_eq_lem_4678 (B := fun ω => X ω = ((c.1.val + m * c.2.val : ℕ) : ZMod q) ∧ B (Z ω)) fun ω => ?_,
      aux_eq_lem_14729 hi (· = _) B, hX.2, ZMod.card, one_div_mul_eq_div]
    have e := ZMod.val_natCast_of_lt (n := q) ((hc c).1.trans_le hN)
    constructor
    · rintro ⟨rfl, hB, h⟩
      simp only [W, h, ite_true, hd _ h, ZMod.natCast_zmod_val, hB, and_self]
    · rintro ⟨e', hB⟩
      simp only [W, e', e, (hc c).1, ite_true, (hc c).2, hB, and_self]
  have h₂ : ∀ (B : Δ → Prop) c, aux_sym_297 (fun ω => W ω = c ∧ B (Z ω) ∧ ¬(X ω).val < m * k) =
      aux_sym_297 (fun ω => B (Z ω) ∧ ¬(X ω).val < m * k) / (m * k) := fun B c => by
    rw [aux_eq_lem_4678 (B := fun ω => U ω = c ∧ B (aux_sym_352 X Z ω).2 ∧ ¬(aux_sym_352 X Z ω).1.val < m * k)
      fun ω => by by_cases h : (X ω).val < m * k <;> simp [W, h],
      aux_eq_lem_14729 h_step_54534 (· = c) fun p => B p.2 ∧ ¬p.1.val < m * k, hU.2, hcard, one_div_mul_eq_div]
  have h₃ : ∀ B : Δ → Prop, aux_sym_297 (fun ω => B (Z ω) ∧ (X ω).val < m * k) =
      m * k * (aux_sym_297 (fun ω => B (Z ω)) / q) := fun B => by
    rw [← sum_eq_of_finset_lem_43 (A := fun ω => B (Z ω) ∧ (X ω).val < m * k) hW
      ((hi.2.1.aux_sym_352 hX.1).comp fun p => B p.1 ∧ p.2.val < m * k) (s := .univ)
      fun _ _ => Finset.mem_univ _]
    simp only [h₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have key : ∀ (B : Δ → Prop) c, aux_sym_297 (fun ω => W ω = c ∧ B (Z ω)) =
      aux_sym_297 (fun ω => B (Z ω)) / (m * k) := fun B c => by
    have e := aux_eq_lem_6518 (fun ω => B (Z ω)) hS
    rw [aux_eq_lem_6518 _ hS]
    simp only [and_assoc, h₁, h₂]
    rw [show aux_sym_297 (fun ω => B (Z ω) ∧ ¬(X ω).val < m * k) =
      aux_sym_297 (fun ω => B (Z ω)) - m * k * (aux_sym_297 (fun ω => B (Z ω)) / q) by linarith [h₃ B]]
    field_simp
    ring
  have hu : ∀ c, aux_sym_297 (fun ω => W ω = c) = 1 / (m * k) := fun c => by
    simpa [aux_eq_lem_11241] using key (fun _ => True) c
  refine ⟨fun ω => (W ω).1, fun ω => (W ω).2, ⟨hW, fun c => (hu c).trans (by rw [hcard])⟩,
    ⟨hW, hi.2.1, fun c z => (key (· = z) c).trans (by rw [hu c]; ring)⟩, ?_⟩
  have e := aux_eq_lem_6518 (fun _ => True) hS
  have h₄ := h₃ fun _ => True
  simp only [true_and, aux_eq_lem_11241] at e h₄
  have hq' : (q : ℝ) ≤ m * k + m := by
    exact_mod_cast (hk ▸ Nat.lt_mul_div_succ q hm).le.trans_eq (by ring)
  refine (aux_le_lem_3747 (B := fun ω => ¬(X ω).val < m * k) fun ω hb h => hb (by
    simp only [W, h, ite_true]; exact_mod_cast (hd _ h).symm)).trans ?_
  calc _ = (1 : ℝ) - m * k * (1 / q) := by linarith
    _ = ((q : ℝ) - m * k) / q := by field_simp
    _ ≤ m / q := by gcongr; linarith

theorem aux_lem_8555 (hm : m ≤ q) {X : aux_sym_1797 → ZMod q} {Z : aux_sym_1797 → Δ} (hX : AuxNs2909 X) (hi : Indep X Z) :
    ∃ E : aux_sym_1797 → ZMod m, AuxNs2909 E ∧ Indep E Z ∧ aux_sym_297 (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hu, hi', h⟩ := aux_lem_16472 (k := q / m) rfl hX hi
  refine ⟨E, aux_sym_9113 hu, hi'.mono (aux_sym_10186 E K) (aux_lem_22342 Z),
    h.trans' (aux_le_lem_3747 fun ω hE e => hE ?_)⟩
  simpa using (congrArg (Int.cast : ℤ → ZMod m) e).symm

theorem zmod_le_lem_40 {Q : ℕ} [NeZero Q] (hk : q / Q = k) {X : aux_sym_1797 → ZMod q} {Y : aux_sym_1797 → ZMod r}
    (h : AuxNs2909 (aux_sym_352 X Y)) : ∃ (E : aux_sym_1797 → ZMod Q) (Y' : aux_sym_1797 → ZMod r) (K : aux_sym_1797 → ZMod k),
      AuxNs2909 (aux_sym_352 E Y') ∧ AuxNs2909 K ∧ Indep K (aux_sym_352 E Y') ∧
      aux_sym_297 (fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val) ≤
        Q / q + k / r ∧
      aux_sym_297 (fun ω => ((Y' ω).val : ℤ) ≠ (Y ω).val + (K ω).val) ≤ k / r := by
  obtain ⟨-, hY, hXY⟩ := aux_sym_3104.1 h
  obtain ⟨E, K, hu, hi, h₁⟩ := aux_lem_16472 hk (aux_sym_9113 h) hXY
  obtain ⟨hE, hK, h_step_8498⟩ := aux_sym_3104.1 hu
  obtain ⟨hY', hi'⟩ := hi.symm.aux_sym_4519 hY fun p => Equiv.addRight (((p.2.val : ℤ)) : ZMod r)
  have aux_sym_2220 : ∀ {Γ Θ : Type} (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Θ), auxDef_10189 (aux_sym_352 Z Z') (aux_sym_352 Z' Z) :=
    fun _ _ _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have h₂ := aux_le_lem_4354 hY (hi.symm.mono (aux_lem_22342 Y) (aux_lem_24822 _ fun p => (p.2.val : ℤ)))
    (b := k) fun ω => by rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast (ZMod.val_lt _).le
  refine ⟨E, _, K, aux_sym_3104.2 ⟨hE, hY', (hi'.mono (aux_lem_22342 _) (aux_sym_10186 E K)).symm⟩, hK,
    ((hi'.mono (aux_lem_22342 _) (aux_sym_2220 _ _)).aux_lem_58 h_step_8498.symm).2.mono (aux_lem_22342 K) (aux_sym_2220 _ _),
    (aux_le_lem_2945 fun ω hB hC e => e (by
      rw [not_not] at hB hC; simp only [Equiv.coe_addRight] at hC ⊢
      linear_combination hB - (Q : ℤ) * hC)).trans (add_le_add h₁ h₂), h₂⟩

section auxDef_9118
variable {A B Q : ℕ} [NeZero Q] {X : aux_sym_1797 → ZMod (2 * A + 1)} {Y : aux_sym_1797 → ZMod (2 * B + 1)}

open Classical in
theorem finset_le_lem_34 (hk : (2 * A + 1) / Q = k) (h : AuxNs2909 (aux_sym_352 X Y)) {M : ℕ} (h₁ : Q * B ≤ M)
    (h₂ : M ≤ Q * B + Q) (S : Set ℤ) :
    |aux_sym_297 (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, if a ∈ S then (1 : ℝ) else 0| ≤
      Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ) + (2 * A + 3 * Q + 1) / (M + 1) := by
  obtain ⟨E, Y', K, hu, -, -, h₃, -⟩ := zmod_le_lem_40 hk h
  have e := finset_mem_of_zmod_lem_2 hu (aux_lem_29309 hu.1) (-(A + Q * B) : ℤ) fun _ a => a ∈ S
  have hb := finset_le_lem_9 (A := A) (f := fun a => if a ∈ S then (1 : ℝ) else 0)
    (NeZero.pos Q) h₁ h₂ (fun a => by split_ifs <;> norm_num) fun a => by split_ifs <;> norm_num
  rw [← Finset.expect_congr rfl fun a _ => show aux_sym_297 (fun _ => a ∈ S) = _ from by
    split_ifs with ha <;> simp [ha, aux_eq_lem_11241, aux_eq_zero_lem_490], ← e] at hb
  have := aux_le_lem_7304 (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ))
    (fun ω => (E ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ)) (· ∈ S)
  rw [aux_eq_lem_4678 (B := fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val)
    fun ω => not_congr ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩] at this
  exact (abs_sub_le _ _ _).trans (add_le_add (this.trans h₃) hb)

theorem zmod_le_lem_5 (hk : (2 * A + 1) / Q = k) (hm : m ≤ k) (h : AuxNs2909 (aux_sym_352 X Y)) :
    ∃ E : aux_sym_1797 → ZMod m, AuxNs2909 E ∧ Indep E (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ)) ∧
      aux_sym_297 (fun ω => E ω ≠ (((Y ω).val - B : ℤ) : ZMod m)) ≤
        m / k + k / (2 * B + 1 : ℕ) + 2 * (Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ)) := by
  obtain ⟨E₀, Y', K, -, hK, hi, h₁, h₂⟩ := zmod_le_lem_40 hk h
  obtain ⟨E₁, h_step_20940, hi₁, h₃⟩ := aux_lem_8555 hm hK hi
  obtain ⟨hE, h_step_36107⟩ := hi₁.aux_sym_4519 h_step_20940 fun p => Equiv.subLeft (((p.2.val : ℤ) - B : ℤ) : ZMod m)
  obtain ⟨E, h_step_42058, h_step_12124, h₄⟩ := aux_le_lem_8576
    (L := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ))
    (L' := fun ω => (E₀ ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ))
    (V := fun ω => (((Y ω).val - B : ℤ) : ZMod m))
    (h.1.comp fun p : ZMod (2 * A + 1) × ZMod (2 * B + 1) =>
      ((p.1.val : ℤ) - A + Q * ((p.2.val : ℤ) - B)))
    ((aux_sym_10511 h).1.comp fun y : ZMod (2 * B + 1) =>
      (((y.val : ℤ) - B : ℤ) : ZMod m)) hE
    (h_step_36107.mono (aux_lem_22342 _) (aux_lem_24822 _
      fun p : ZMod Q × ZMod (2 * B + 1) => (p.1.val + Q * p.2.val + (-(A + Q * B)) : ℤ)))
  have h₅ := (aux_le_lem_2945 (A := fun ω => Equiv.subLeft
    ((((aux_sym_352 E₀ Y' ω).2.val : ℤ) - B : ℤ) : ZMod m) (E₁ ω) ≠ (((Y ω).val - B : ℤ) : ZMod m))
    fun ω hB hC e => e (by
      rw [not_not] at hB hC; simp only [Equiv.subLeft_apply, hB, hC]
      push_cast; ring)).trans (add_le_add h₃ h₂)
  have hL := (aux_eq_lem_4678 (A := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ≠
      (E₀ ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ))
    (B := fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E₀ ω).val + Q * (Y' ω).val) fun ω =>
    not_congr ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩).trans_le h₁
  exact ⟨E, h_step_42058, h_step_12124, by linarith⟩

theorem aux_le_lem_6932 (h : AuxNs2909 (aux_sym_352 X Y)) (v : ℤ) : ∃ g : auxDef_4947,
    aux_sym_297 (fun ω => aux_decl_574 g (fun ω => (((X ω).val - A : ℤ), ((Y ω).val - B : ℤ))) ω ≠
      (((X ω).val - A + v * ((Y ω).val - B) : ℤ), ((Y ω).val - B : ℤ))) ≤
        |(v : ℝ)| * B / (2 * A + 1 : ℕ) := by
  obtain ⟨hX, hY, hi⟩ := aux_sym_3104.1 h
  obtain ⟨hX', hi'⟩ := hi.aux_sym_4519 hX fun y => Equiv.addRight (((v * ((y.val : ℤ) - B)) : ℤ) : ZMod _)
  have hu := aux_sym_3104.2 ⟨hX', hY, hi'⟩
  obtain ⟨g, hg⟩ := conj' h.1 hu.1 (aux_lem_22646 h hu)
  refine ⟨g, (aux_le_lem_4354 hX (V := fun ω => v * ((Y ω).val - B))
    (hi.mono (aux_lem_22342 X) (aux_lem_24822 Y fun y => v * ((y.val : ℤ) - B))) fun ω => ?_).trans'
    (aux_le_lem_3747 fun ω hω e => hω ?_)⟩
  · have hy : ((Y ω).val : ℝ) ≤ 2 * B := by exact_mod_cast Nat.lt_succ_iff.1 (ZMod.val_lt (Y ω))
    push_cast; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [(Y ω).val.cast_nonneg (α := ℝ)],
      by linarith⟩) (abs_nonneg _)
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj (congrFun hg _)
    simp only [aux_decl_574, Function.comp_apply] at e₁ e₂ ⊢; rw [e₁, e₂, Equiv.coe_addRight]
    exact Prod.ext (by linear_combination e) rfl

end auxDef_9118

end aux_sym_4249.aux_sym_1256.AuxNs325
