module
public import Proofs.Finset.FinsetCardFinsupp7
public import Proofs.Matrix.MatrixSubmoduleLinearMapLe6

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs2943
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section

def aux_sym_6061 (a b : F) : SignType := if a = 1 then (if b = 1 then -1 else 1) else 0
def aux_sym_293 (s : SignType) : Fin 2 → F := ![if s = 0 then 0 else 1, if s = -1 then 1 else 0]

lemma aux_eq_lem_8693 (s : SignType) : aux_sym_6061 (aux_sym_293 s 0) (aux_sym_293 s 1) = s := by
  cases s <;> simp [aux_sym_6061, aux_sym_293]

section h_step_38710
variable {J aux_sym_3127 Q N : Type}

structure AuxStruct215 (role : Q × N → J ⊕ aux_sym_3127) : Prop where
  aux_sym_3054 : ∀ j, ∃ p, role p = .inl j
  aux_sym_10417 : ∀ q t, ∃ n, role (q, n) = .inr t

lemma exists_of_card_lem_8 [Fintype J] [Fintype aux_sym_3127] [Fintype Q] [Fintype N] [Nonempty aux_sym_3127] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card aux_sym_3127 + n ≤ card N) : ∃ role : Q × N → J ⊕ aux_sym_3127, AuxStruct215 role := by
  obtain ⟨a⟩ : Nonempty (J ↪ Q × Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_prod] using h1)
  obtain ⟨b⟩ : Nonempty (aux_sym_3127 ⊕ Fin n ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_sum] using h2)
  obtain ⟨t₀⟩ := ‹Nonempty aux_sym_3127›
  refine ⟨fun p => Function.extend b
    (Sum.elim Sum.inr fun r => Function.extend a Sum.inl (fun _ => .inr t₀) (p.1, r)) (fun _ => .inr t₀) p.2,
    fun j => ⟨((a j).1, b (.inr (a j).2)), ?_⟩, fun q t => ⟨b (.inl t), ?_⟩⟩ <;>
  simp [b.injective.extend_apply, a.injective.extend_apply]

variable {AuxStruct224 Kv : Type} {role : Q × N → J ⊕ (AuxStruct224 → F)}

def aux_sym_259 (role : Q × N → J ⊕ (AuxStruct224 → F)) (tb : (AuxStruct224 → F) → Kv → F) (tag : J → AuxStruct224 → F) (val : J → Kv → F)
    (p : Q × N × (AuxStruct224 ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

lemma prod_eq_lem_102 [Fintype J] [Fintype Q] (h : AuxStruct215 role) (tb : (AuxStruct224 → F) → Kv → F) (tag : J → AuxStruct224 → F)
    (val : J → Kv → F) : ∏ q, AuxNs288 (fun p => aux_sym_259 role tb tag val (q, p)) = ∏ j, aux_sym_294 (val j = tb (tag j)) := by
  simp only [AuxNs288, prod_eq_lem_128]
  refine aux_eq_lem_4920 ⟨fun hc j => ?_, fun aux_sym_6589 q n n' ht k => ?_⟩
  · obtain ⟨⟨q, n⟩, hn⟩ := h.aux_sym_3054 j
    obtain ⟨n', hn'⟩ := h.aux_sym_10417 q (tag j)
    exact funext (by simpa [aux_sym_259, hn, hn'] using hc q n n' (fun k => by simp [aux_sym_259, hn, hn']))
  · have key : ∀ m, (fun k => aux_sym_259 role tb tag val (q, m, .inr k)) =
        tb fun k => aux_sym_259 role tb tag val (q, m, .inl k) := by
      intro m
      cases hr : role (q, m) <;> simp [aux_sym_259, hr, aux_sym_6589]
    simpa using congrFun (key n) k ▸ congrFun (key n') k ▸ congrArg (tb · k) (funext ht)

lemma aux_lem_32556 {ι : Type} [Nonempty ι] (tb : (AuxStruct224 → F) → Kv → F) {tag : (ι → F) → J → AuxStruct224 → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, aux_sym_9419 (tag · j k)) (h2 : ∀ j k, aux_sym_9419 (val · j k)) (p : Q × N × (AuxStruct224 ⊕ Kv)) :
    aux_sym_9419 fun x => aux_sym_259 role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [aux_sym_259]
  rcases role (q, n) with j | t <;> rcases k with k | k
  · exact h1 j k
  · exact h2 j k
  · exact aux_sym_9419.const _
  · exact aux_sym_9419.const _
end h_step_38710

section aux_sym_10171
variable {J aux_sym_1456 AuxStruct224 : Type} [Fintype J] {i d : ℕ}

abbrev aux_decl_471 (J : Type) (i d : ℕ) := Unit ⊕ J × (AuxStruct297 i d ⊕ Fin 2)

def aux_sym_631 (u : AuxStruct297 i d ⊕ Fin 2 → F) : aux_sym_7418 := aux_sym_7538 (fun a => u (.inl a)) * (aux_sym_6061 (u (.inr 0)) (u (.inr 1)) : aux_sym_7418)

def aux_sym_10171 (y : (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F) : aux_sym_7418 :=
  aux_sym_294 (y (.inr (.inl ())) = 0) * ∏ j, aux_sym_631 fun a => y (.inr (.inr (j, a)))

lemma card_lem_105 [V : Val] (hV : ∀ j ≤ i, V.AuxNs346 j (aux_sym_8121 d)) :
    aux_sym_5976 (1 + card J * ((i + 1) * 1 + 1)) (aux_sym_10171 (J := J) (aux_sym_1456 := aux_sym_1456) (i := i) (d := d)) := by
  have : Nonempty ((J × aux_sym_1456) ⊕ aux_decl_471 J i d) := ⟨.inr (.inl ())⟩
  have hw : ∀ j : J, aux_sym_5976 ((i + 1) * 1 + 1) fun y : (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F =>
      aux_sym_631 fun a => y (.inr (.inr (j, a))) := by
    intro j
    have h1 := card_prod_lem_3 (J := Fin (i + 1)) (s := 1) fun j' : Fin (i + 1) =>
      aux_sym_5976.aux_sym_10417 (ι := (J × aux_sym_1456) ⊕ aux_decl_471 J i d) (hV j' (Nat.lt_succ_iff.mp j'.isLt))
        (g := fun x t => x (.inr (.inr (j, .inl (j', t))))) fun t => aux_sym_9419.aux_sym_353 _
    have h2 := aux_sym_5976.val (aux_sym_9419.aux_sym_353 (ι := (J × aux_sym_1456) ⊕ aux_decl_471 J i d) (.inr (.inr (j, .inr 0))))
      (aux_sym_9419.aux_sym_353 (.inr (.inr (j, .inr 1)))) (aux_sym_9419.aux_sym_353 (.inr (.inr (j, .inr 1)))) fun a b _ => (aux_sym_6061 a b : aux_sym_7418)
    rw [Fintype.card_fin] at h1
    exact (aux_sym_5976.mul h1 h2).mono le_rfl fun y => rfl
  have h0 := aux_sym_5976.aux_sym_62 (aux_sym_9419.aux_sym_353 (ι := (J × aux_sym_1456) ⊕ aux_decl_471 J i d) (.inr (.inl ()))) (aux_sym_9419.aux_sym_353 (.inr (.inl ())))
    (aux_sym_9419.aux_sym_353 (.inr (.inl ()))) fun a _ _ => a = 0
  exact (aux_sym_5976.mul h0 (card_prod_lem_3 hw)).mono le_rfl fun y => rfl

lemma card_le_lem_247 {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F) :
    aux_sym_2804 D (aux_sym_10171 y) ≤ 2 ^ (card J * (i + 1)) := by
  rw [← zero_add (card J * (i + 1))]
  exact AuxNs3990.aux_le_lem_2103 (AuxNs3990.aux_le_lem_4156 (AuxNs5954.aux_sym_294 _))
    (AuxNs3990.card_prod_le_lem fun j => AuxNs3990.aux_le_lem_9868 (aux_le_lem_9795 hD _) (AuxNs5954.coe _))

lemma aux_lem_9700 (y : (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F) : AuxNs6840 0 (i + 1) (aux_sym_10171 y) := by
  exact (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs6840.aux_decl_100 fun j _ => (aux_lem_16286 _).mul (AuxNs5954.coe _).aux_sym_2)

def aux_sym_40 (e : aux_sym_1456 ⊕ AuxStruct297 i d ↪ AuxStruct224) (y : (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F) (j : J) : AuxStruct224 → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def aux_decl_225 (e : aux_sym_1456 ⊕ AuxStruct297 i d ↪ AuxStruct224) (β : (aux_sym_1456 → F) → (AuxStruct297 i d → F) → SignType) (t : AuxStruct224 → F) : Fin 2 → F :=
  aux_sym_293 (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma aux_lem_6834 (e : aux_sym_1456 ⊕ AuxStruct297 i d ↪ AuxStruct224) (j : J) (k : AuxStruct224) : aux_sym_9419 (aux_sym_40 e · j k) := by
  by_cases hk : ∃ w, e w = k
  · obtain ⟨w, rfl⟩ := hk
    simp only [aux_sym_40, e.injective.extend_apply]
    rcases w with w | a
    · exact aux_sym_9419.aux_sym_353 (Sum.inl (j, w))
    · exact aux_sym_9419.aux_sym_353 (ι := (J × aux_sym_1456) ⊕ aux_decl_471 J i d) (Sum.inr (Sum.inr (j, Sum.inl a)))
  · have : Nonempty ((J × aux_sym_1456) ⊕ aux_decl_471 J i d) := ⟨.inr (.inl ())⟩
    simp only [aux_sym_40, Function.extend_apply' _ _ _ hk, Pi.zero_apply]
    exact aux_sym_9419.const 0

omit [Fintype J] in
lemma aux_eq_lem_3613 (e : aux_sym_1456 ⊕ AuxStruct297 i d ↪ AuxStruct224) (β : (aux_sym_1456 → F) → (AuxStruct297 i d → F) → SignType)
    (y : (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F) (j : J) :
    aux_decl_225 e β (aux_sym_40 e y j) = aux_sym_293 (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp [aux_decl_225, aux_sym_40, e.injective.extend_apply]

lemma sum_eq_lem_799 (β : (AuxStruct297 i d → F) → SignType) :
    ∑ u : AuxStruct297 i d ⊕ Fin 2 → F, aux_sym_631 u * aux_sym_294 ((fun k => u (.inr k)) = aux_sym_293 (β fun a => u (.inl a))) =
      ∑ φ, aux_sym_7538 φ * (β φ : aux_sym_7418) := by
  rw [sum_eq_lem_922]
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp only [aux_sym_631, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_congr rfl fun v _ => mul_comm _ _, sum_eq_lem_921, aux_eq_lem_8693]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (AuxStruct224 → F)}

def aux_sym_10824 (role : Q × N → J ⊕ (AuxStruct224 → F)) (e : aux_sym_1456 ⊕ AuxStruct297 i d ↪ AuxStruct224) (β : (aux_sym_1456 → F) → (AuxStruct297 i d → F) → SignType)
    (y : (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F) : Q × N × (AuxStruct224 ⊕ Fin 2) → F :=
  aux_sym_259 role (aux_decl_225 e β) (aux_sym_40 e y) fun j k => y (.inr (.inr (j, .inr k)))

lemma sum_prod_lem_32 (h : AuxStruct215 role) (e : aux_sym_1456 ⊕ AuxStruct297 i d ↪ AuxStruct224) (β : (aux_sym_1456 → F) → (AuxStruct297 i d → F) → SignType) (x : J × aux_sym_1456 → F) :
    ∑ u : aux_decl_471 J i d → F, aux_sym_10171 (Sum.elim x u) * ∏ q, AuxNs288 (fun p => aux_sym_10824 role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, aux_sym_7538 φ * (β (fun k => x (j, k)) φ : aux_sym_7418) := by
  have hc : ∀ y : (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F, ∏ q, AuxNs288 (fun p => aux_sym_10824 role e β y (q, p)) =
      ∏ j, aux_sym_294 ((fun k => y (.inr (.inr (j, .inr k)))) =
        aux_sym_293 (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a))))) := by
    intro y
    simp only [aux_sym_10824]
    rw [prod_eq_lem_102 h]
    simp only [aux_eq_lem_3613]
  let G : J → (AuxStruct297 i d ⊕ Fin 2 → F) → aux_sym_7418 := fun j v =>
    aux_sym_631 v * aux_sym_294 ((fun k => v (.inr k)) = aux_sym_293 (β (fun k => x (j, k)) fun a => v (.inl a)))
  have key : ∑ w : J × (AuxStruct297 i d ⊕ Fin 2) → F, ∏ j, G j (fun a => w (j, a)) =
      ∏ j, ∑ φ, aux_sym_7538 φ * (β (fun k => x (j, k)) φ : aux_sym_7418) := by
    rw [sum_eq_lem_59 (f := fun w => ∏ j, G j (w j)), sum_prod_eq_lem_34]
    exact Finset.prod_congr rfl fun j _ => sum_eq_lem_799 _
  have hs : ∑ s : Unit → F, (aux_sym_294 (s () = 0) : aux_sym_7418) = 1 := by
    rw [sum_eq_lem_771 (Q := fun s : Unit → F => s () = 0) (p := True) (fun _ _ => trivial) fun _ => ⟨fun _ => 0, rfl, fun s hs => funext fun _ => hs⟩,
      aux_eq_lem_14101]
  rw [sum_eq_lem_922 (U := Unit) (U' := J × (AuxStruct297 i d ⊕ Fin 2)), ← key]
  calc _ = ∑ s : Unit → F, (aux_sym_294 (s () = 0) : aux_sym_7418) *
        ∑ w : J × (AuxStruct297 i d ⊕ Fin 2) → F, ∏ j, G j (fun a => w (j, a)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hc]
        simp only [aux_sym_10171, G, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, mul_assoc]
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
end aux_sym_10171

lemma aux_sym_7415 {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have hp : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [e] at h ⊢
  generalize 2 ^ (2 * k - 1) = P at h hp ⊢
  rw [mul_left_comm] at h
  generalize W * P = R at h ⊢
  constructor <;> omega

theorem pre [V : Val] {aux_sym_2504 : Frame} {T i c h D₁ m d k W : ℕ} {J aux_sym_1456 : Type} [Fintype J] [Fintype aux_sym_1456]
    {E : (aux_sym_1456 → F) → aux_sym_7418} (hE : ∀ x, aux_sym_2804 D₁ (E x) ≤ 2 ^ m ∧ AuxNs6840 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ aux_sym_2504.D) (hV : ∀ j ≤ i, V.AuxNs346 j (aux_sym_8121 d)) (h3 : card aux_sym_1456 + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : aux_sym_2504.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + aux_sym_2504.s ≤ h) :
    AuxStruct28 aux_sym_2504 i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (prodDef_15 (T := T) (J := J) E)
      (prodDef_32 (Q := Fin W) (J := Fin (2 ^ (2 * k))) (AuxStruct224 := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => sum_exists_lem_2 h0 (hE x).1 (hE x).2 h1
  have hk : 3 ≤ k := by omega
  have hik : i + 1 ≤ (i + 1) * (d + 1) := Nat.le_mul_of_pos_right _ d.succ_pos
  obtain ⟨e⟩ : Nonempty (aux_sym_1456 ⊕ AuxStruct297 i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
  obtain ⟨hr1, aux_sym_4352⟩ := aux_sym_7415 hk h4
  obtain ⟨role, h_step_21397⟩ := exists_of_card_lem_8 (J := J) (Q := Fin W) (N := Fin (2 ^ (2 * k))) (aux_sym_3127 := Fin (k - 2) → F)
    (n := 2 ^ (2 * k - 1)) (by simpa using hr1) (by simpa [Fintype.card_fun, ZMod.card] using aux_sym_4352)
  have : Nonempty ((J × aux_sym_1456) ⊕ aux_decl_471 J i d) := ⟨.inr (.inl ())⟩
  have hS : card (aux_decl_471 J i d) ≤ card J * k + 1 := by
    simp only [aux_decl_471, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul (le_refl (card J)) (show (i + 1) * (d + 1) + 2 ≤ k by omega)
    omega
  have hL : ∀ y : zmodDef T → (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F,
      aux_sym_2804 aux_sym_2504.D (∏ g, aux_sym_10171 (y g)) ≤ 2 ^ (card J * k * 2 ^ T) ∧ AuxNs6840 0 (i + 1) (∏ g, aux_sym_10171 (y g)) := fun y =>
    ⟨AuxNs3990.aux_le_lem_7731 (AuxNs3990.card_prod_le_lem fun g => card_le_lem_247 h2 (y g)) (by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [mul_comm]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) le_rfl), AuxNs6840.aux_decl_100 fun g _ => aux_lem_9700 _⟩
  have aux_sym_6589 : ∀ z : zmodDef T → J × aux_sym_1456 → F, ∑ u : zmodDef T → aux_decl_471 J i d → F, (∏ g, aux_sym_10171 (Sum.elim (z g) (u g))) *
      prodDef_32 (T := T) (fun g => aux_sym_10824 role e β (Sum.elim (z g) (u g))) =
      ∏ g, ∏ j, ∑ φ, aux_sym_7538 φ * (β (fun k => z g (j, k)) φ : aux_sym_7418) := by
    intro z
    simp only [prodDef_32, ← Finset.prod_mul_distrib]
    rw [sum_prod_eq_lem_34 (fun g (u : aux_decl_471 J i d → F) =>
      aux_sym_10171 (Sum.elim (z g) u) * ∏ q, AuxNs288 fun p => aux_sym_10824 role e β (Sum.elim (z g) u) (q, p))]
    exact Finset.prod_congr rfl fun g _ => sum_prod_lem_32 h_step_21397 e β (z g)
  refine ⟨aux_decl_471 J i d, inferInstance, fun y => ∏ g, aux_sym_10171 (y g), fun y => aux_sym_10824 role e β y, hS,
    (aux_sym_4497.aux_decl_367 (I := Unit) (T := T) (card_lem_105 (J := J) (aux_sym_1456 := aux_sym_1456) hV)).mono ?_ le_rfl fun _ _ => rfl, hL,
    fun p => aux_lem_32556 (role := role) (tag := fun y => aux_sym_40 e y) (val := fun y j k => y (.inr (.inr (j, .inr k))))
      (aux_decl_225 e β) (fun j k => aux_lem_6834 e j k) (fun j k => aux_sym_9419.aux_sym_353 _) p, fun h' => ?_⟩
  · have := Nat.mul_le_mul (le_refl (card J)) (show (i + 1) * 1 + 1 ≤ k by omega)
    show 1 + card J * ((i + 1) * 1 + 1) ≤ 10 * (card J * k + 1)
    omega
  refine aux_sym_4500.aux_sym_1783 (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_) (fun z _ _ => ?_) (fun z _ _ => ?_) hc
  · beta_reduce
    rw [aux_sym_6589 z]
    exact AuxNs6329.aux_decl_100 fun g _ => AuxNs6329.aux_decl_100 fun j _ => hβ _
  · exact AuxNs6840.aux_sym_39 fun u _ => (AuxNs6840.aux_decl_100 fun g _ => aux_lem_9700 _).mul
      (AuxNs5954.aux_decl_100 fun g => AuxNs5954.aux_decl_100 fun q => AuxNs5954.aux_sym_294 _).aux_sym_2
  · refine AuxNs3990.aux_le_lem_7731 (AuxNs3990.sum_le_of_card_lem_11 (a := (card J * k + 1) * 2 ^ T) ?_ fun u =>
      AuxNs3990.aux_le_lem_9868 (hL _).1 (AuxNs5954.aux_decl_100 fun g => AuxNs5954.aux_decl_100 fun q => AuxNs5954.aux_sym_294 _))
      (by generalize Fintype.card J * k = X; generalize 2 ^ T = P; nlinarith)
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hS le_rfl)

end
end aux_sym_4249.AuxNs385.AuxNs2943
