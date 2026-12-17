module

public import Proofs.Topology.FilterFinsetSumLe2
public import Proofs.Topology.EventuallyFilterExpLe4

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxStruct18
variable {P : Type} (F : AuxStruct18 P)

def AuxNs3722 (O : Option AuxNs5159) (F : AuxStruct18 P) : Prop := ∀ O' ∈ O, F.AuxNs462 O'

private theorem AuxNs3722.aux_sym_254 {Q : Type} {O : Option AuxNs5159} {F : AuxStruct18 P} (hF : F.AuxNs3722 O)
    (f : Q → P) : (F.aux_sym_254 f).AuxNs3722 O :=
  fun O' h => AuxNs462.aux_sym_254 (hF O' h) f

private theorem sum_le_of_option_lem_7 {Z Ω : Type} [Fintype Ω] {O : Option AuxNs5159} (hF : F.AuxNs3722 O)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : AuxStruct18 (P ⊕ Z), G.AuxNs3722 O ∧ G.aux_sym_254 Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  obtain ⟨G, hG, h_step_52251, hle⟩ : ∃ G : AuxStruct18 (P ⊕ Z), G.AuxNs3722 O ∧ G.aux_sym_254 Sum.inl = F ∧
      ∀ x, G.val x ≤ ∑ ω, w ω * (F.aux_sym_254 (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.sum_le_lem_36 w hw hw1 σ).imp fun _ h => ⟨by simp [AuxNs3722], h⟩
    | some O => exact (F.sum_le_lem_187 O (hF O rfl) w hw hw1 σ).imp fun _ h =>
        ⟨fun _ e => by cases e; exact h.1, h.2⟩
  refine ⟨G, hG, h_step_52251, fun a b =>
    (div_le_div_of_nonneg_right (hle _) (Real.log_nonneg one_le_two)).trans_eq ?_⟩
  rw [sum_div]
  exact sum_congr rfl fun ω _ => (mul_div_assoc _ _ _).trans (congrArg (w ω * ·) (F.aux_eq_lem_2930 _ a b))

private noncomputable def aux_sym_5831 (N : ℕ) (ω : Fin N) (z : P × P × ℝ) : P :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem aux_sym_182 {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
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

private def aux_sym_363 : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

private noncomputable def aux_sym_91 : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z => F.d z.1 z.2.1

private theorem aux_le_lem_1901 (N : ℕ) (ω : Fin N) (a : P ⊕ P × P × ℝ) :
    F.d (aux_sym_363 a) (Sum.elim id (aux_sym_5831 N ω) a) ≤ F.aux_sym_91 a := by
  rcases a with p | z <;> simp [aux_sym_363, aux_sym_91, aux_sym_5831, F.aux_sym_5506]
  split_ifs <;> simp [F.aux_sym_5506, F.aux_sym_1976]

private theorem le_of_option_lem_11 {O : Option AuxNs5159} (hF : F.AuxNs3722 O) {N : ℕ}
    (hN : 0 < N) :
    ∃ G : AuxStruct18 (P ⊕ P × P × ℝ), G.AuxNs3722 O ∧ G.aux_sym_254 Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.aux_sym_91 a + F.d (aux_sym_363 a) (aux_sym_363 b) + F.aux_sym_91 b) ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧
          G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsum : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by
    simp [hN'.ne']
  obtain ⟨G, hG, h_step_52251, h_step_43943⟩ :=
    F.sum_le_of_option_lem_7 hF (fun _ : Fin N => (1 / N : ℝ)) (fun _ => by positivity) hsum (aux_sym_5831 N)
  refine ⟨G, hG, h_step_52251, fun a b => (h_step_43943 a b).trans ?_, fun p q r hr => ?_⟩
  · refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq
      (by rw [← sum_mul, hsum, one_mul])
    have h1 := F.aux_le_lem_1901 N ω a
    rw [F.aux_sym_336] at h1
    linarith [F.aux_le_lem_1901 N ω b,
      F.aux_le_lem_7654 (Sum.elim id (aux_sym_5831 N ω) a) (aux_sym_363 a) (Sum.elim id (aux_sym_5831 N ω) b),
      F.aux_le_lem_7654 (aux_sym_363 a) (aux_sym_363 b) (Sum.elim id (aux_sym_5831 N ω) b)]
  obtain ⟨s, hrs, hsr, hs⟩ := aux_sym_182 hN hr
  have hd := F.aux_sym_1976 p q
  refine ⟨(h_step_43943 _ _).trans ?_, (h_step_43943 _ _).trans ?_⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq, aux_sym_5831, apply_ite (F.d p), apply_ite F.d,
      ite_apply, hs, F.aux_sym_5506, mul_zero, add_zero, zero_add]
  exacts [mul_le_mul_of_nonneg_right hsr hd, mul_le_mul_of_nonneg_right (by linarith) hd]

theorem aux_lem_26685 (O : Option AuxNs5159) (hF : F.AuxNs3722 O) :
    ∃ G : AuxStruct18 (P ⊕ P × P × ℝ), G.AuxNs3722 O ∧ G.aux_sym_254 Sum.inl = F ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧
        G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG h_step_52251 h_step_4260 h_step_40684 using
    fun n : ℕ => F.le_of_option_lem_11 hF (by omega : 0 < n + 1)
  obtain ⟨L, hL, h_step_9496⟩ :=
    tendsto_nhds_exists_lem_6 (hyperfilter ℕ) G fun a b => ⟨_, .of_forall fun n => h_step_4260 n a b⟩
  have h_step_51169 : L.aux_sym_254 Sum.inl = F := AuxStruct18.ext <| funext fun x =>
    tendsto_nhds_unique (hL _) (tendsto_const_nhds.congr fun n => by rw [← h_step_52251 n]; rfl)
  refine ⟨L, fun O' h => h_step_9496 O' (.of_forall fun n => hG n O' h), h_step_51169, fun p q r hr => ?_⟩
  have aux_sym_7472 : L.d (.inl p) (.inl q) = F.d p q := by rw [← L.aux_eq_lem_2930 Sum.inl p q, h_step_51169]
  have t := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add r).mul_const
    (F.d p q)).mono_left Nat.hyperfilter_le_atTop
  rw [add_zero] at t
  have h1 := le_of_tendsto_of_tendsto' (tendsto_nhds_of_filter_lem_4 hL _ _) t fun n => by
    simpa using (h_step_40684 n p q r hr).1
  have h2 := le_of_tendsto_of_tendsto' (tendsto_nhds_of_filter_lem_4 hL _ _) tendsto_const_nhds
    fun n => (h_step_40684 n p q r hr).2
  have h3 := L.aux_le_lem_7654 (.inl p) (.inr (p, q, r)) (.inl q)
  rw [aux_sym_7472] at h3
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

private theorem aux_sym_170.aux_eq_lem_9773 {n : ℕ} {t : aux_sym_170 P} (h : t.depth ≤ n) :
    t.aux_decl_82 n = .inl t := by
  cases t with
  | of p => rfl
  | aux_sym_3431 a b r => simp only [aux_sym_170.aux_decl_82]; exact if_pos h

private def AuxNs449 (n : ℕ) (H K : AuxStruct18 (aux_sym_170 P)) : Prop :=
  ∀ x : AuxNs835 (aux_sym_170 P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem AuxNs449.aux_eq_lem_131 {n : ℕ} {H K : AuxStruct18 (aux_sym_170 P)} (h : AuxNs449 n H K) {a b : aux_sym_170 P}
    (ha : a.depth ≤ n) (hb : b.depth ≤ n) : H.d a b = K.d a b := by
  simp only [d, g]
  congr 1
  exact h _ fun v => by fin_cases v <;> simp [ha, hb]

private theorem aux_lem_9704 {O : Option AuxNs5159} (n : ℕ)
    (H : {H : AuxStruct18 (aux_sym_170 P) // H.AuxNs3722 O}) :
    ∃ K : {H : AuxStruct18 (aux_sym_170 P) // H.AuxNs3722 O}, AuxNs449 n K.1 H.1 ∧
      ∀ a b : aux_sym_170 P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.aux_sym_3431 a b r) = r * H.1.d a b ∧ K.1.d (.aux_sym_3431 a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, hGH, aux_sym_2075⟩ := H.1.aux_lem_26685 O H.2
  refine ⟨⟨G.aux_sym_254 (aux_sym_170.aux_decl_82 n), hG.aux_sym_254 _⟩, fun x hx => ?_, fun a b hab r hr => ?_⟩
  · have e : aux_sym_170.aux_decl_82 n ∘ x.y = Sum.inl ∘ x.y := funext fun v => aux_sym_170.aux_eq_lem_9773 (hx v)
    show G.val _ = _
    rw [e, ← hGH]
    rfl
  have hg : aux_sym_170.aux_decl_82 n (.aux_sym_3431 a b r) = .inr (a, b, r) := by
    simp only [aux_sym_170.aux_decl_82]; exact if_neg (by omega)
  simp only [aux_eq_lem_2930, aux_sym_170.aux_eq_lem_9773 (show a.depth ≤ n by omega),
    aux_sym_170.aux_eq_lem_9773 (show b.depth ≤ n by omega), hg]
  exact aux_sym_2075 a b r hr

theorem eq_of_option_lem_27 (O : Option AuxNs5159) (hF : F.AuxNs3722 O) :
    ∃ (Q : Type) (G : AuxNs4435 Q) (i : P → Q), G.toAuxStruct18.aux_sym_254 i = F ∧ G.toAuxStruct18.AuxNs3722 O := by
  choose R hRA h_step_29834 using
    fun n (H : {H : AuxStruct18 (aux_sym_170 P) // H.AuxNs3722 O}) => aux_lem_9704 n H
  let S : ℕ → {H : AuxStruct18 (aux_sym_170 P) // H.AuxNs3722 O} := fun n =>
    Nat.rec ⟨F.aux_sym_254 aux_sym_170.aux_decl_55, hF.aux_sym_254 _⟩ R n
  have aux_sym_940 : ∀ n m, n ≤ m → AuxNs449 n (S m).1 (S n).1 := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih =>
      exact fun x hx => (hRA m (S m) x fun v => (hx v).trans hnm).trans (ih x hx)
  have hD : ∀ (x : AuxNs835 (aux_sym_170 P)) v, (x.y v).depth ≤ univ.sup fun v => (x.y v).depth :=
    fun x v => le_sup (f := fun v => (x.y v).depth) (mem_univ v)
  have lim : ∀ x : AuxNs835 (aux_sym_170 P), Tendsto (fun m => (S m).1.val x) atTop
      (𝓝 ((S (univ.sup fun v => (x.y v).depth)).1.val x)) := fun x =>
    tendsto_const_nhds.congr' <| (eventually_ge_atTop _).mono fun m hm =>
      (aux_sym_940 _ m hm x (hD x)).symm
  obtain ⟨L, h_step_55136, h_step_9496⟩ := eventually_eq_of_tendsto_nhds_lem (fun m => (S m).1) _ lim
  have agree : ∀ k, AuxNs449 k L (S k).1 := fun k x hx => by
    rw [h_step_55136]
    exact (aux_sym_940 _ _ (le_max_left _ k) x (hD x)).symm.trans (aux_sym_940 k _ (le_max_right _ k) x hx)
  refine ⟨aux_sym_170 P, ⟨L, aux_sym_170.aux_sym_3431, fun p q r hr => ?_⟩, aux_sym_170.of, ?_,
    fun O' h => h_step_9496 O' (.of_forall fun m => (S m).2 O' h)⟩
  · have h := le_max_left p.depth q.depth
    have h' := le_max_right p.depth q.depth
    rw [(agree _).aux_eq_lem_131 (h.trans (Nat.le_succ _)) (le_refl (aux_sym_170.aux_sym_3431 p q r).depth),
      (agree _).aux_eq_lem_131 (le_refl (aux_sym_170.aux_sym_3431 p q r).depth) (h'.trans (Nat.le_succ _)),
      (agree _).aux_eq_lem_131 h h']
    exact h_step_29834 _ (S _) p q rfl r hr
  · ext x
    show L.val _ = _
    rw [agree 0 _ fun _ => le_rfl]
    rfl

theorem aux_decl_443 : ∃ (Q : Type) (G : AuxNs4435 Q) (i : P → Q), G.toAuxStruct18.aux_sym_254 i = F := by
  obtain ⟨Q, G, i, h, -⟩ := F.eq_of_option_lem_27 none (by simp [AuxNs3722])
  exact ⟨Q, G, i, h⟩

theorem aux_eq_lem_11790 {O : AuxNs5159} (hF : F.AuxNs462 O) :
    ∃ (Q : Type) (G : AuxNs4435 Q) (i : P → Q), G.toAuxStruct18.aux_sym_254 i = F ∧ G.AuxNs462 O := by
  obtain ⟨Q, G, i, h, hG⟩ := F.eq_of_option_lem_27 (some O) fun _ h => by cases h; exact hF
  exact ⟨Q, G, i, h, hG O rfl⟩

end AuxStruct18

end aux_sym_4249
