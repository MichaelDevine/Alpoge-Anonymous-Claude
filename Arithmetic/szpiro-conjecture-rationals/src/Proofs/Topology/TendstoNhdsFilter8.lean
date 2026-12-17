module

public import Proofs.Topology.FilterFinsetSumLe
public import Proofs.Topology.EventuallyFilterExpLe2

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxStruct18
variable {P : Type} (F : AuxStruct18 P)

def AuxNs3722 (O : Option AuxNs5159) (F : AuxStruct18 P) : Prop := ∀ O' ∈ O, F.AuxNs462 O'

private theorem AuxNs3722.aux_sym_254 {Q : Type} {O : Option AuxNs5159} {F : AuxStruct18 P} (hF : F.AuxNs3722 O) (f : Q → P) :
    (F.aux_sym_254 f).AuxNs3722 O := fun O' h => AuxNs462.aux_sym_254 (hF O' h) f

private theorem sum_le_of_option_lem_7 {Z Ω : Type} [Fintype Ω] {O : Option AuxNs5159} (hF : F.AuxNs3722 O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : AuxStruct18 (P ⊕ Z), G.AuxNs3722 O ∧ G.aux_sym_254 Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  have ext : ∃ G : AuxStruct18 (P ⊕ Z), G.AuxNs3722 O ∧ G.aux_sym_254 Sum.inl = F ∧
      ∀ x : AuxNs835 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.aux_sym_254 (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.sum_le_lem_36 w hw hw1 σ).imp fun _ h => ⟨by simp [AuxNs3722], h⟩
    | some O =>
      exact (F.sum_le_lem_187 O (hF O rfl) w hw hw1 σ).imp fun _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, h.2⟩
  obtain ⟨G, hG, aux_sym_6193, hle⟩ := ext
  refine ⟨G, hG, aux_sym_6193, fun a b => ?_⟩
  refine (div_le_div_of_nonneg_right (hle (aux_sym_2072 (finset_aux (A := Bool) univ) ![a, b]))
    (Real.log_nonneg one_le_two)).trans_eq ?_
  rw [sum_div]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_div_assoc, ← F.aux_eq_lem_2930]
  rfl

private noncomputable def aux_sym_5831 (N : ℕ) (ω : Fin N) (z : P × P × ℝ) : P :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem aux_sym_182 {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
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

private def aux_sym_363 : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

private noncomputable def aux_sym_91 : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z => F.d z.1 z.2.1

private theorem aux_le_lem_1901 (N : ℕ) (ω : Fin N) (a : P ⊕ P × P × ℝ) :
    F.d (aux_sym_363 a) (Sum.elim id (aux_sym_5831 N ω) a) ≤ F.aux_sym_91 a := by
  rcases a with p | ⟨p, q, r⟩
  · simp [aux_sym_363, aux_sym_91, F.aux_sym_5506]
  · simp only [aux_sym_363, aux_sym_91, aux_sym_5831, Sum.elim_inr]
    split_ifs
    exacts [le_rfl, (F.aux_sym_5506 p).trans_le (F.aux_sym_1976 p q)]

private theorem le_of_option_lem_11 {O : Option AuxNs5159} (hF : F.AuxNs3722 O) {N : ℕ} (hN : 0 < N) :
    ∃ G : AuxStruct18 (P ⊕ P × P × ℝ), G.AuxNs3722 O ∧ G.aux_sym_254 Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.aux_sym_91 a + F.d (aux_sym_363 a) (aux_sym_363 b) + F.aux_sym_91 b) ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw1 : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by simp [hN'.ne']
  obtain ⟨G, hG, aux_sym_6193, hle⟩ := F.sum_le_of_option_lem_7 hF (fun _ : Fin N => 1 / N) (fun _ => by positivity) hw1 (aux_sym_5831 N)
  refine ⟨G, hG, aux_sym_6193, fun a b => ?_, fun p q r hr => ?_⟩
  · refine ((hle a b).trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity))).trans_eq
      (by rw [← sum_mul, hw1, one_mul])
    have ha := F.aux_le_lem_1901 N ω a
    have hb := F.aux_le_lem_1901 N ω b
    have t₁ := F.aux_le_lem_7654 (Sum.elim id (aux_sym_5831 N ω) a) (aux_sym_363 a) (Sum.elim id (aux_sym_5831 N ω) b)
    have t₂ := F.aux_le_lem_7654 (aux_sym_363 a) (aux_sym_363 b) (Sum.elim id (aux_sym_5831 N ω) b)
    rw [F.aux_sym_336] at ha
    linarith
  · obtain ⟨s, hs₁, hs₂, hs⟩ := aux_sym_182 hN hr
    have h₁ := hle (.inl p) (.inr (p, q, r))
    have h₂ := hle (.inr (p, q, r)) (.inl q)
    simp only [Sum.elim_inl, Sum.elim_inr, id, aux_sym_5831, apply_ite (F.d p), apply_ite (F.d · q), F.aux_sym_5506, hs] at h₁ h₂
    have hd := F.aux_sym_1976 p q
    constructor <;> nlinarith

theorem aux_lem_26685 (O : Option AuxNs5159) (hF : F.AuxNs3722 O) :
    ∃ G : AuxStruct18 (P ⊕ P × P × ℝ), G.AuxNs3722 O ∧ G.aux_sym_254 Sum.inl = F ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG aux_sym_6193 aux_sym_7917 aux_sym_2075 using fun n : ℕ => F.le_of_option_lem_11 hF n.succ_pos
  obtain ⟨H, hH, aux_sym_3024⟩ := tendsto_nhds_exists_lem_6 (hyperfilter ℕ) G fun a b => ⟨_, .of_forall fun n => aux_sym_7917 n a b⟩
  have h_step_43658 : H.aux_sym_254 Sum.inl = F := by
    ext x
    refine tendsto_nhds_unique (hH { x with y := Sum.inl ∘ x.y }) (tendsto_const_nhds.congr fun n => ?_)
    rw [← aux_sym_6193 n]
    rfl
  refine ⟨H, fun O' h => aux_sym_3024 O' (.of_forall fun n => hG n O' h), h_step_43658, fun p q r hr => ?_⟩
  have h_step_1806 : Tendsto (fun n : ℕ => (r + 1 / (n.succ : ℝ)) * F.d p q) (hyperfilter ℕ) (𝓝 ((r + 0) * F.d p q)) := by
    refine ((tendsto_const_nhds.add ?_).mul_const _).mono_left Nat.hyperfilter_le_atTop
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h₁ := le_of_tendsto_of_tendsto' (tendsto_nhds_of_filter_lem_4 hH _ _) h_step_1806 fun n => (aux_sym_2075 n p q r hr).1
  have h₂ := le_of_tendsto' (tendsto_nhds_of_filter_lem_4 hH _ _) fun n => (aux_sym_2075 n p q r hr).2
  have aux_sym_9805 := H.aux_le_lem_7654 (.inl p) (.inr (p, q, r)) (.inl q)
  rw [← H.aux_eq_lem_2930, h_step_43658] at aux_sym_9805
  constructor <;> linarith

private inductive aux_sym_170 (P : Type) : Type
  | of (p : P)
  | aux_sym_3431 (a b : aux_sym_170 P) (r : ℝ)

private def aux_sym_170.depth : aux_sym_170 P → ℕ
  | .of _ => 0
  | .aux_sym_3431 a b _ => max a.depth b.depth + 1

private def aux_sym_170.aux_decl_55 : aux_sym_170 P → P
  | .of p => p
  | .aux_sym_3431 a _ _ => a.aux_decl_55

private def aux_sym_170.aux_decl_82 (n : ℕ) : aux_sym_170 P → aux_sym_170 P ⊕ aux_sym_170 P × aux_sym_170 P × ℝ
  | .of p => .inl (.of p)
  | .aux_sym_3431 a b r => if max a.depth b.depth + 1 ≤ n then .inl (.aux_sym_3431 a b r) else .inr (a, b, r)

private theorem aux_sym_170.aux_eq_lem_9773 {n : ℕ} {t : aux_sym_170 P} (h : t.depth ≤ n) : t.aux_decl_82 n = .inl t := by
  cases t with
  | of p => rfl
  | aux_sym_3431 a b r => exact ite_eq_left h

private def AuxNs449 (n : ℕ) (H K : AuxStruct18 (aux_sym_170 P)) : Prop :=
  ∀ x : AuxNs835 (aux_sym_170 P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem AuxNs449.aux_eq_lem_131 {n : ℕ} {H K : AuxStruct18 (aux_sym_170 P)} (h : AuxNs449 n H K) {a b : aux_sym_170 P} (ha : a.depth ≤ n)
    (hb : b.depth ≤ n) : H.d a b = K.d a b :=
  congrArg (· / Real.log 2) (h (aux_sym_2072 _ ![a, b]) fun v => by fin_cases v <;> assumption)

private theorem aux_lem_9704 {O : Option AuxNs5159} (n : ℕ) (H : {H : AuxStruct18 (aux_sym_170 P) // H.AuxNs3722 O}) :
    ∃ K : {H : AuxStruct18 (aux_sym_170 P) // H.AuxNs3722 O}, AuxNs449 n K.1 H.1 ∧
      ∀ a b : aux_sym_170 P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.aux_sym_3431 a b r) = r * H.1.d a b ∧ K.1.d (.aux_sym_3431 a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, aux_sym_6193, aux_sym_2075⟩ := H.1.aux_lem_26685 O H.2
  refine ⟨⟨G.aux_sym_254 (aux_sym_170.aux_decl_82 n), hG.aux_sym_254 _⟩, fun x hx => ?_, fun a b hn r hr => ?_⟩
  · have hy : aux_sym_170.aux_decl_82 n ∘ x.y = Sum.inl ∘ x.y := funext fun v => aux_sym_170.aux_eq_lem_9773 (hx v)
    rw [← aux_sym_6193]
    exact congrArg (fun y => G.val { x with y := y }) hy
  · have hnew : (aux_sym_170.aux_sym_3431 a b r).aux_decl_82 n = .inr (a, b, r) := ite_eq_right (by omega)
    simp only [aux_eq_lem_2930, hnew, aux_sym_170.aux_eq_lem_9773 (show a.depth ≤ n by omega),
      aux_sym_170.aux_eq_lem_9773 (show b.depth ≤ n by omega)]
    exact aux_sym_2075 a b r hr

theorem eq_of_option_lem_27 (O : Option AuxNs5159) (hF : F.AuxNs3722 O) :
    ∃ (Q : Type) (G : AuxNs4435 Q) (i : P → Q), G.toAuxStruct18.aux_sym_254 i = F ∧ G.toAuxStruct18.AuxNs3722 O := by
  choose next h_step_43093 aux_sym_2075 using aux_lem_9704 (P := P) (O := O)
  let S : ℕ → {H : AuxStruct18 (aux_sym_170 P) // H.AuxNs3722 O} := Nat.rec ⟨F.aux_sym_254 aux_sym_170.aux_decl_55, hF.aux_sym_254 _⟩ next
  have aux_sym_940 : ∀ n m, n ≤ m → AuxNs449 n (S m).1 (S n).1 := fun n m h x hx => by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (h_step_43093 m (S m) x fun v => (hx v).trans h).trans ih
  obtain ⟨G, aux_sym_1515, aux_sym_3024⟩ := eventually_eq_of_tendsto_nhds_lem (l := atTop) (fun n => (S n).1)
    (fun x => (S (univ.sup fun v => (x.y v).depth)).1.val x) fun x => tendsto_const_nhds.congr' <|
      (eventually_ge_atTop _).mono fun m hm =>
        (aux_sym_940 _ m hm x fun v => le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  have hG : ∀ n, AuxNs449 n G (S n).1 := fun n x hx => by
    rw [aux_sym_1515]
    exact (aux_sym_940 _ n (Finset.sup_le fun v _ => hx v) x fun v =>
      le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  refine ⟨aux_sym_170 P, ⟨G, aux_sym_170.aux_sym_3431, fun a b r hr => ?_⟩, aux_sym_170.of, ?_,
    fun O' h => aux_sym_3024 O' (.of_forall fun n => (S n).2 O' h)⟩
  · have ha := le_max_left a.depth b.depth
    have hb := le_max_right a.depth b.depth
    rw [(hG _).aux_eq_lem_131 ha hb, (hG _).aux_eq_lem_131 (b := .aux_sym_3431 a b r) (Nat.le_succ_of_le ha) le_rfl,
      (hG _).aux_eq_lem_131 (a := .aux_sym_3431 a b r) le_rfl (Nat.le_succ_of_le hb)]
    exact aux_sym_2075 _ (S _) a b rfl r hr
  · ext x
    exact hG 0 { x with y := aux_sym_170.of ∘ x.y } fun _ => le_rfl

theorem aux_decl_443 : ∃ (Q : Type) (G : AuxNs4435 Q) (i : P → Q), G.toAuxStruct18.aux_sym_254 i = F :=
  let ⟨Q, G, i, h, _⟩ := F.eq_of_option_lem_27 none (by simp [AuxNs3722]); ⟨Q, G, i, h⟩

theorem aux_eq_lem_11790 {O : AuxNs5159} (hF : F.AuxNs462 O) :
    ∃ (Q : Type) (G : AuxNs4435 Q) (i : P → Q), G.toAuxStruct18.aux_sym_254 i = F ∧ G.AuxNs462 O :=
  let ⟨Q, G, i, h, h'⟩ := F.eq_of_option_lem_27 (some O) (fun _ h => Option.some.inj h ▸ hF); ⟨Q, G, i, h, h' O rfl⟩

end AuxStruct18

end aux_sym_4249
