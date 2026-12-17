module
public import Proofs.Finset.FinsetCardOption53

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs135
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {ι X J : Type} [Fintype X] [Fintype J]

def aux_sym_233 (f : X → ℕ) (x : X) : ℕ := #{y | f y < f x}

lemma aux_le_lem_6615 (f : X → ℕ) (x : X) : aux_sym_233 f x ≤ card X := by
  exact Finset.card_le_univ _

lemma aux_eq_lem_5661 {f : X → ℕ} {m : ℕ} (q : X ≃ Fin m) (h : StrictMono fun i => f (q.symm i)) (x : X) : aux_sym_233 f x = q x := by
  have key : ∀ y, f y < f x ↔ q y < q x := fun y => by
    simpa using h.lt_iff_lt (a := q y) (b := q x)
  unfold aux_sym_233
  simp_rw [key]
  rw [Finset.card_equiv q (t := Finset.Iio (q x)) (by simp), Fin.card_Iio]

lemma exists_of_card_lem_9 {f : X → ℕ} (hf : f.Injective) {m : ℕ} (hm : card X = m) :
    ∃ q : X ≃ Fin m, StrictMono fun i => f (q.symm i) := by
  let e := Fintype.equivFinOfCardEq hm
  let g : Fin m → ℕ := fun i => f (e.symm i)
  refine ⟨e.trans (Tuple.sort g).symm, Monotone.strictMono_of_injective ?_ ?_⟩
  · exact Tuple.monotone_sort g
  · exact fun i j hij => (Tuple.sort g).injective (e.symm.injective (hf hij))

lemma aux_lem_2803 {a b e e' W : ℕ} (h : e < W) (h' : e' < W) : a * W + e < b * W + e' ↔ a < b ∨ a = b ∧ e < e' := by
  constructor
  · intro hlt
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact Or.inl hab
    · exact Or.inr ⟨rfl, by omega⟩
    · have : (b + 1) * W ≤ a * W := Nat.mul_le_mul_right _ hab
      nlinarith
  · rintro (hab | ⟨rfl, hee⟩)
    · have : (a + 1) * W ≤ b * W := Nat.mul_le_mul_right _ hab
      nlinarith
    · omega

omit [Fintype X] in
lemma aux_injective_lem_271 {k e : X → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ x, e x < W) :
    Function.Injective fun x => k x * W + e x := by
  intro x y hxy
  apply he
  have hm : ∀ z, (k z * W + e z) % W = e z := fun z => by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hW z)]
  rw [← hm x, ← hm y]
  exact congrArg (· % W) hxy

private lemma aux_lem_23607 {κ₁ κ₂ : Type} {f : (κ₁ → F) → F} (hf : aux_sym_9419 f) :
    aux_sym_9419 fun y : κ₁ ⊕ κ₂ → F => f fun i => y (.inl i) := by
  obtain ⟨i, φ, h⟩ := hf
  exact ⟨.inl i, φ, fun y => h _⟩

private lemma aux_lem_20647 {κ : Type} (j : κ) : aux_sym_9419 fun y : κ → F => y j := ⟨j, id, fun _ => rfl⟩

private lemma aux_sym_1461 {κ : Type} [Nonempty κ] (c : F) : aux_sym_9419 fun _ : κ → F => c :=
  ⟨Classical.arbitrary κ, fun _ => c, fun _ => rfl⟩

private lemma iff_of_card_lem_2 {h w n : ℕ} (hn : card X = n + 1) (hX : n + 1 < 2 ^ w) {e : X → ℕ} (he : e.Injective)
    (hw : ∀ z, e z < 2 ^ w) (aux_sym_2730 : X → Fin h → F) (pp : X → Fin w → F) (L : Fin (n + 1) → Fin h ⊕ Fin w → F)
    (q : X ≃ Fin (n + 1)) (hq : StrictMono fun i => aux_sym_8261 (aux_sym_2730 (q.symm i)) * 2 ^ w + e (q.symm i)) :
    ((∀ z, aux_sym_8261 (pp z) < n + 1) ∧
      (∀ i : Fin n, aux_sym_8261 (fun a => L i.castSucc (.inl a)) * 2 ^ w + aux_sym_8261 (fun a => L i.castSucc (.inr a)) <
        aux_sym_8261 (fun a => L i.succ (.inl a)) * 2 ^ w + aux_sym_8261 (fun a => L i.succ (.inr a))) ∧
      ∀ j j' : X ⊕ Fin (n + 1), Sum.elim pp (fun i : Fin (n + 1) => aux_sym_7789 w i) j = Sum.elim pp (fun i : Fin (n + 1) => aux_sym_7789 w i) j' →
        Sum.elim (fun z => Sum.elim (aux_sym_2730 z) (aux_sym_7789 w (e z))) L j =
          Sum.elim (fun z => Sum.elim (aux_sym_2730 z) (aux_sym_7789 w (e z))) L j') ↔
    (L = fun i => Sum.elim (aux_sym_2730 (q.symm i)) (aux_sym_7789 w (e (q.symm i)))) ∧
      ∀ z, aux_sym_8261 (pp z) = aux_sym_233 (fun z => aux_sym_8261 (aux_sym_2730 z) * 2 ^ w + e z) z := by
  have h_step_41242 : ∀ i : Fin (n + 1), aux_sym_8261 (aux_sym_7789 w i) = i := fun i => aux_sym_845 (by omega)
  have h_step_45439 : ∀ z, aux_sym_8261 (aux_sym_7789 w (e z)) = e z := fun z => aux_sym_845 (hw z)
  have hpq : ∀ z, aux_sym_233 (fun z => aux_sym_8261 (aux_sym_2730 z) * 2 ^ w + e z) z = q z := aux_eq_lem_5661 q hq
  constructor
  · rintro ⟨h1, h2, h3⟩
    let π : X → Fin (n + 1) := fun z => ⟨aux_sym_8261 (pp z), h1 z⟩
    have h_step_40064 : ∀ z, pp z = aux_sym_7789 w (π z) := fun z => aux_injective_lem_145 (by rw [h_step_41242])
    have hL : ∀ z, L (π z) = Sum.elim (aux_sym_2730 z) (aux_sym_7789 w (e z)) := fun z =>
      (h3 (.inl z) (.inr (π z)) (by simpa using h_step_40064 z)).symm
    have hπ : π.Injective := fun z z' h_step_45611 => by
      have := congrArg (fun v => aux_sym_8261 fun a => v (Sum.inr a)) ((hL z).symm.trans ((congrArg L h_step_45611).trans (hL z')))
      simp only [Sum.elim_inr] at this
      rw [h_step_45439, h_step_45439] at this
      exact he this
    let Q := Equiv.ofBijective π ((Fintype.bijective_iff_injective_and_card π).2 ⟨hπ, by simp [hn]⟩)
    have h_step_22207 : ∀ z, aux_sym_8261 (fun a => L (π z) (.inl a)) * 2 ^ w + aux_sym_8261 (fun a => L (π z) (.inr a)) =
        aux_sym_8261 (aux_sym_2730 z) * 2 ^ w + e z := fun z => by
      simp only [hL z, Sum.elim_inl, Sum.elim_inr]
      rw [h_step_45439]
    have hQ : StrictMono fun i => aux_sym_8261 (aux_sym_2730 (Q.symm i)) * 2 ^ w + e (Q.symm i) := by
      have hm := (Fin.strictMono_iff_lt_succ
        (f := fun i => aux_sym_8261 (fun a => L i (.inl a)) * 2 ^ w + aux_sym_8261 (fun a => L i (.inr a)))).2 h2
      have hs : ∀ i, aux_sym_8261 (aux_sym_2730 (Q.symm i)) * 2 ^ w + e (Q.symm i) =
          aux_sym_8261 (fun a => L i (.inl a)) * 2 ^ w + aux_sym_8261 (fun a => L i (.inr a)) := fun i => by
        rw [← h_step_22207]; exact congrArg (fun i => aux_sym_8261 (fun a => L i (.inl a)) * 2 ^ w + aux_sym_8261 (fun a => L i (.inr a)))
          (Q.apply_symm_apply i)
      intro i j hij
      simp only [hs]
      exact hm hij
    have h_step_14037 : ∀ z, π z = q z := fun z => Fin.ext ((aux_eq_lem_5661 Q hQ z).symm.trans (hpq z))
    refine ⟨funext fun i => ?_, fun z => by rw [hpq]; exact congrArg Fin.val (h_step_14037 z)⟩
    have := hL (q.symm i)
    rwa [h_step_14037, q.apply_symm_apply] at this
  · rintro ⟨rfl, hp⟩
    have hpq' : ∀ z, aux_sym_8261 (pp z) = q z := fun z => (hp z).trans (hpq z)
    refine ⟨fun z => by rw [hpq']; exact (q z).isLt, fun i => ?_, ?_⟩
    · have := Fin.strictMono_iff_lt_succ.1 hq i
      simpa [h_step_45439] using this
    · rintro (z | i) (z' | i') hj <;> simp only [Sum.elim_inl, Sum.elim_inr] at hj ⊢
      · rw [q.injective (Fin.ext ((hpq' z).symm.trans ((congrArg aux_sym_8261 hj).trans (hpq' z'))))]
      · rw [← Fin.ext ((hpq' z).symm.trans ((congrArg aux_sym_8261 hj).trans (h_step_41242 i'))), q.symm_apply_apply]
      · rw [← Fin.ext ((hpq' z').symm.trans ((congrArg aux_sym_8261 hj).symm.trans (h_step_41242 i))), q.symm_apply_apply]
      · rw [Fin.ext ((h_step_41242 i).symm.trans ((congrArg aux_sym_8261 hj).trans (h_step_41242 i')))]

lemma card_eq_lem_122 {h w : ℕ} (hX : card X < 2 ^ w) {e : X → ℕ} (he : e.Injective) (hw : ∀ z, e z < 2 ^ w)
    {k : (ι → F) → X → Fin h → F} {p : (ι → F) → X → Fin w → F} (hk : ∀ z i, aux_sym_9419 (k · z i))
    (hp : ∀ z i, aux_sym_9419 (p · z i)) : auxDef_9346 (3000 * card X * (h + 2 * w + 1) * (w + 2) ^ 2) fun x =>
      aux_sym_294 (∀ z, aux_sym_8261 (p x z) = aux_sym_233 (fun z => aux_sym_8261 (k x z) * 2 ^ w + e z) z) := by
  rcases isEmpty_or_nonempty X with hXe | ⟨⟨z0⟩⟩
  · refine card_sum_iff_lem_2.2 ⟨Empty, Empty, inferInstance, inferInstance, nofun, nofun, by simp, by simp, fun x => ?_⟩
    simp
  obtain ⟨n, hn⟩ : ∃ n, card X = n + 1 := ⟨card X - 1, by have := Fintype.card_pos_iff.2 ⟨z0⟩; omega⟩
  have hX' : n + 1 < 2 ^ w := hn ▸ hX
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hX'
  have : Nonempty ι := by obtain ⟨i, -, -⟩ := hp z0 ⟨0, hw0⟩; exact ⟨i⟩
  let B := Fin (n + 1) × (Fin h ⊕ Fin w)
  let aux_sym_6817 : (ι ⊕ B → F) → ι → F := fun y i => y (.inl i)
  let L : (ι ⊕ B → F) → Fin (n + 1) → Fin h ⊕ Fin w → F := fun y i c => y (.inr (i, c))
  have lp : ∀ z j, aux_sym_9419 fun y : ι ⊕ B → F => p (aux_sym_6817 y) z j := fun z j => aux_lem_23607 (hp z j)
  have aux_sym_3262 : ∀ z j, aux_sym_9419 fun y : ι ⊕ B → F => k (aux_sym_6817 y) z j := fun z j => aux_lem_23607 (hk z j)
  have lL : ∀ i c, aux_sym_9419 fun y : ι ⊕ B → F => L y i c := fun i c => aux_lem_20647 _
  have lc : ∀ c : F, aux_sym_9419 fun _ : ι ⊕ B → F => c := aux_sym_1461
  have t1 : auxDef_9346 (card X * (5 * w + 1)) fun y => aux_sym_294 (∀ z, aux_sym_8261 (p (aux_sym_6817 y) z) < n + 1) := by
    refine card_lem_107 fun z => aux_lem_33111 (ZmodFinsetNs5.aux_iff_lem_1013 w (a := fun y => p (aux_sym_6817 y) z) (b := fun _ => aux_sym_7789 w (n + 1))
      (ci := fun _ => 0) (co := fun _ => 1) (lp z) (fun _ => lc _) (lc _) (lc _)) fun y => aux_eq_lem_4920 ?_
    rw [aux_sym_845 hX']
    simp
  have t2 : auxDef_9346 (n * (5 * (h + w) + 3)) fun y => aux_sym_294 (∀ i : Fin n,
      aux_sym_8261 (fun a => L y i.castSucc (.inl a)) * 2 ^ w + aux_sym_8261 (fun a => L y i.castSucc (.inr a)) <
        aux_sym_8261 (fun a => L y i.succ (.inl a)) * 2 ^ w + aux_sym_8261 (fun a => L y i.succ (.inr a))) := by
    have := card_lem_107 (J := Fin n) fun i => aux_sym_5976.aux_lem_453 (a := fun y a => L y i.castSucc (.inl a))
      (b := fun y a => L y i.succ (.inl a)) (a' := fun y a => L y i.castSucc (.inr a))
      (b' := fun y a => L y i.succ (.inr a)) (fun a => lL _ _) (fun a => lL _ _) (fun a => lL _ _) (fun a => lL _ _)
    rwa [Fintype.card_fin] at this
  have aux_sym_9222 := aux_lem_30474 (ι ⊕ B) (X ⊕ Fin (n + 1)) (Fin w) (Fin h ⊕ Fin w) (w + 1)
    (fun y => Sum.elim (p (aux_sym_6817 y)) fun i : Fin (n + 1) => aux_sym_7789 w i)
    (fun y => Sum.elim (fun z => Sum.elim (k (aux_sym_6817 y) z) (aux_sym_7789 w (e z))) (L y))
    (by simp only [Fintype.card_sum, Fintype.card_fin, hn, pow_succ]; omega)
    (by rintro (z | i) j; exacts [lp z j, lc _])
    (by rintro (z | i) (j | j); exacts [aux_sym_3262 z j, lc _, lL i _, lL i _])
  have hso : ∀ x : ι → F, ∃ q : X ≃ Fin (n + 1), StrictMono fun i => aux_sym_8261 (k x (q.symm i)) * 2 ^ w + e (q.symm i) :=
    fun x => exists_of_card_lem_9 (aux_injective_lem_271 (k := fun z => aux_sym_8261 (k x z)) he hw) hn
  have aux_sym_7413 := card_lem_40 (aux_lem_26413 t1 (aux_lem_26413 t2 aux_sym_9222))
    (fun x b => Sum.elim (k x ((hso x).choose.symm b.1)) (aux_sym_7789 w (e ((hso x).choose.symm b.1))) b.2)
    (q := fun x => ∀ z, aux_sym_8261 (p x z) = aux_sym_233 (fun z => aux_sym_8261 (k x z) * 2 ^ w + e z) z) fun x b => by
      refine (iff_of_card_lem_2 hn hX' he hw (k x) (p x) (fun i c => b (i, c)) _ (hso x).choose_spec).trans
        (and_congr_left' ⟨fun hb => funext fun ⟨i, c⟩ => congrFun (congrFun hb i) c, ?_⟩)
      rintro rfl
      rfl
  refine aux_lem_18852 aux_sym_7413 ?_
  simp only [B, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, hn]
  have h4 : 4 ≤ (w + 2) ^ 2 := by nlinarith
  nlinarith [Nat.zero_le (n * h), Nat.zero_le (n * w), Nat.zero_le ((n + 1) * (h + 2 * w + 1))]

lemma aux_lem_12883 (k : J → ℕ) {e : J × Bool → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ z, e z < W)
    (hb : ∀ i j, e (i, false) < e (j, true)) : ∃ σ : J × Bool → J × Bool,
    (∀ x y, aux_sym_233 (fun z => k z.1 * W + e z) x / 2 = aux_sym_233 (fun z => k z.1 * W + e z) y / 2 ∧
      aux_sym_233 (fun z => k z.1 * W + e z) x % 2 ≠ aux_sym_233 (fun z => k z.1 * W + e z) y % 2 ↔ y = σ x) ∧
    (∀ x, k (σ x).1 = k x.1) ∧
    ∀ i j, k i = k j → (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j := by
  set key : J × Bool → ℕ := fun z => k z.1 * W + e z with h_step_2030
  obtain ⟨q, hq⟩ := exists_of_card_lem_9 (aux_injective_lem_271 (k := fun z => k z.1) he hW) rfl
  have hP : ∀ x, aux_sym_233 key x = q x := aux_eq_lem_5661 q hq
  have hlt : ∀ x y, key x < key y ↔ q x < q y := fun x y => by
    simpa using hq.lt_iff_lt (a := q x) (b := q y)
  have h_step_20954 : ∀ x y, key x < key y ↔ k x.1 < k y.1 ∨ k x.1 = k y.1 ∧ e x < e y :=
    fun x y => aux_lem_2803 (hW x) (hW y)
  have hqm : ∀ x, (q x : ℕ) < 2 * card J := fun x => by
    have := (q x).isLt; simpa [Fintype.card_prod, mul_comm] using this
  let pt : J × Bool → Fin (card (J × Bool)) := fun x =>
    ⟨if (q x : ℕ) % 2 = 0 then (q x : ℕ) + 1 else (q x : ℕ) - 1, by
      have := hqm x; simp only [Fintype.card_prod, Fintype.card_bool]; split_ifs <;> omega⟩
  let σ := fun x => q.symm (pt x)
  have hσ : ∀ x, (q (σ x) : ℕ) = if (q x : ℕ) % 2 = 0 then (q x : ℕ) + 1 else (q x : ℕ) - 1 := fun x => by
    simp [σ, pt]
  have hnb : ∀ u v, (q v : ℕ) = (q u : ℕ) + 1 → (q u : ℕ) % 2 = 0 → k v.1 = k u.1 := by
    intro u v huv aux_sym_398
    by_contra aux_sym_8036
    have h_step_10746 : k u.1 < k v.1 := by
      have := (h_step_20954 u v).1 ((hlt u v).2 (by rw [Fin.lt_def]; omega))
      omega
    have h_step_10179 : (univ.filter fun z => key z < key v) =
        (univ.filter fun j => k j < k v.1 : Finset J) ×ˢ (univ : Finset Bool) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
      constructor
      · intro hz
        have hzu : (q z : ℕ) ≤ q u := by have := (hlt z v).1 hz; rw [Fin.lt_def] at this; omega
        rcases hzu.lt_or_eq with h | h
        · have := (h_step_20954 z u).1 ((hlt z u).2 (Fin.lt_def.2 h)); omega
        · rw [q.injective (Fin.ext h)]; exact h_step_10746
      · intro hz; exact (h_step_20954 z v).2 (Or.inl hz)
    have hpos : (q v : ℕ) = 2 * #{j | k j < k v.1} := by
      rw [← hP v]; unfold aux_sym_233; rw [h_step_10179, card_product, card_univ, Fintype.card_bool, mul_comm]
    omega
  have h_step_16452 : ∀ x, k (σ x).1 = k x.1 := by
    intro x
    have h := hσ x
    split_ifs at h with hx
    · exact hnb x (σ x) h hx
    · exact (hnb (σ x) x (by omega) (by omega)).symm
  have hlast : ∀ i, (σ (i, false)).2 = true → ∀ j, k j = k i → (q (j, false) : ℕ) ≤ q (i, false) := by
    intro i hi j hj
    obtain ⟨v, aux_sym_6589⟩ : ∃ v, v = σ (i, false) := ⟨_, rfl⟩
    rw [← aux_sym_6589] at hi
    have hkv : k v.1 = k i := by rw [aux_sym_6589]; exact h_step_16452 _
    have hvt : v = (v.1, true) := Prod.ext rfl hi
    have hbv : ∀ j, e (j, false) < e v := fun j => by rw [hvt]; exact hb j v.1
    have aux_sym_10764 : (q v : ℕ) = (q (i, false) : ℕ) + 1 := by
      have h := hσ (i, false)
      rw [← aux_sym_6589] at h
      split_ifs at h with hx
      · exact h
      · exfalso
        have h' := (h_step_20954 v (i, false)).1 ((hlt _ _).2 (by rw [Fin.lt_def]; omega))
        have := hbv i
        dsimp only at h'
        omega
    by_contra hgt
    rcases (show (q v : ℕ) ≤ q (j, false) by omega).lt_or_eq with h | h
    · have h' := (h_step_20954 v (j, false)).1 ((hlt _ _).2 (Fin.lt_def.2 h))
      have := hbv j
      dsimp only at h'
      omega
    · have := q.injective (Fin.ext h); rw [hvt] at this; simp at this
  refine ⟨σ, fun x y => ?_, h_step_16452, fun i j hij hi hj => ?_⟩
  · rw [hP, hP]
    constructor
    · intro hxy
      apply q.injective; apply Fin.ext; rw [hσ]; split_ifs <;> omega
    · rintro rfl; rw [hσ]; split_ifs <;> omega
  · have := q.injective (Fin.ext (le_antisymm (hlast i hi j hij.symm) (hlast j hj i hij)))
    simpa using this.symm

end
end aux_sym_4249.AuxNs385.AuxNs135
