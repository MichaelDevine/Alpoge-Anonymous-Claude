module

public import Proofs.Finset.FinsetCardFinsupp2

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

lemma aux_eq_lem_8693 (s : SignType) : aux_sym_6061 (aux_sym_293 s 0) (aux_sym_293 s 1) = s := by cases s <;> simp [aux_sym_6061, aux_sym_293]

section h_step_38710
variable {J aux_sym_3127 Q N : Type}

structure AuxStruct215 (role : Q × N → J ⊕ aux_sym_3127) : Prop where
  aux_sym_3054 : ∀ j, ∃ p, role p = .inl j
  aux_sym_10417 : ∀ q t, ∃ n, role (q, n) = .inr t

lemma exists_of_card_lem_8 [Fintype J] [Fintype aux_sym_3127] [Fintype Q] [Fintype N] [Nonempty aux_sym_3127] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card aux_sym_3127 + n ≤ card N) : ∃ role : Q × N → J ⊕ aux_sym_3127, AuxStruct215 role := by
  obtain ⟨e⟩ : Nonempty (J ↪ Q × Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using h1)
  obtain ⟨f⟩ : Nonempty (aux_sym_3127 ⊕ Fin n ↪ N) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨t₀⟩ := ‹Nonempty aux_sym_3127›
  let aux_sym_2944 : Q × Fin n → J ⊕ aux_sym_3127 := Function.extend e .inl fun _ => .inr t₀
  let item (q : Q) : N → J ⊕ aux_sym_3127 := Function.extend f (Sum.elim .inr fun a => aux_sym_2944 (q, a)) fun _ => .inr t₀
  refine ⟨fun p => item p.1 p.2, fun j => ⟨((e j).1, f (.inr (e j).2)), ?_⟩, fun q t => ⟨f (.inl t), ?_⟩⟩
  · simp only [item, f.injective.extend_apply, Sum.elim_inr, aux_sym_2944, Prod.mk.eta, e.injective.extend_apply]
  · simp only [item, f.injective.extend_apply, Sum.elim_inl]

variable {AuxStruct224 Kv : Type} {role : Q × N → J ⊕ (AuxStruct224 → F)}

def aux_sym_259 (role : Q × N → J ⊕ (AuxStruct224 → F)) (tb : (AuxStruct224 → F) → Kv → F) (tag : J → AuxStruct224 → F) (val : J → Kv → F)
    (p : Q × N × (AuxStruct224 ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

lemma prod_eq_lem_102 [Fintype J] [Fintype Q] (h : AuxStruct215 role) (tb : (AuxStruct224 → F) → Kv → F) (tag : J → AuxStruct224 → F)
    (val : J → Kv → F) : ∏ q, AuxNs288 (fun p => aux_sym_259 role tb tag val (q, p)) = ∏ j, aux_sym_294 (val j = tb (tag j)) := by
  simp only [AuxNs288, prod_eq_lem_128]
  refine aux_eq_lem_4920 ⟨fun H j => ?_, fun H q a b e k => ?_⟩
  · obtain ⟨⟨q, a⟩, ha⟩ := h.aux_sym_3054 j
    obtain ⟨b, hb⟩ := h.aux_sym_10417 q (tag j)
    funext k
    simpa [aux_sym_259, ha, hb] using H q a b (fun k => by simp [aux_sym_259, ha, hb]) k
  · have key : ∀ a, aux_sym_259 role tb tag val (q, a, .inr k) = tb (fun k => aux_sym_259 role tb tag val (q, a, .inl k)) k := by
      intro a
      simp only [aux_sym_259]
      cases role (q, a) <;> simp [H]
    rw [key, key, funext e]

lemma aux_lem_32556 {ι : Type} [Nonempty ι] (tb : (AuxStruct224 → F) → Kv → F) {tag : (ι → F) → J → AuxStruct224 → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, aux_sym_9419 (tag · j k)) (h2 : ∀ j k, aux_sym_9419 (val · j k)) (p : Q × N × (AuxStruct224 ⊕ Kv)) :
    aux_sym_9419 fun x => aux_sym_259 role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [aux_sym_259]
  cases role (q, n) with
  | inl j => cases k with
    | inl k => exact h1 j k
    | inr k => exact h2 j k
  | inr t => exact aux_sym_9419.const _
end h_step_38710

section aux_sym_10171
variable {J aux_sym_1456 AuxStruct224 : Type} [Fintype J] {i d : ℕ}

abbrev aux_decl_471 (J : Type) (i d : ℕ) := Unit ⊕ J × (AuxStruct297 i d ⊕ Fin 2)

def aux_sym_631 (u : AuxStruct297 i d ⊕ Fin 2 → F) : aux_sym_7418 := aux_sym_7538 (fun a => u (.inl a)) * (aux_sym_6061 (u (.inr 0)) (u (.inr 1)) : aux_sym_7418)

def aux_sym_10171 (y : (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F) : aux_sym_7418 :=
  aux_sym_294 (y (.inr (.inl ())) = 0) * ∏ j, aux_sym_631 fun a => y (.inr (.inr (j, a)))

lemma card_lem_105 [V : Val] (hV : ∀ j ≤ i, V.AuxNs346 j (aux_sym_8121 d)) :
    aux_sym_5976 (1 + card J * ((i + 1) * 1 + 1)) (aux_sym_10171 (J := J) (aux_sym_1456 := aux_sym_1456) (i := i) (d := d)) := by
  have aux_sym_6589 : ∀ a : (J × aux_sym_1456) ⊕ aux_decl_471 J i d, aux_sym_9419 fun y : (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F => y a := aux_sym_9419.aux_sym_353
  refine (aux_sym_5976.aux_sym_62 (aux_sym_6589 (.inr (.inl ()))) (aux_sym_6589 (.inr (.inl ()))) (aux_sym_6589 (.inr (.inl ()))) fun a _ _ => a = 0).mul
    (card_prod_lem_3 fun j => aux_sym_5976.mul ?_ ?_)
  · exact aux_lem_18852 (card_prod_lem_3 fun l : Fin (i + 1) => aux_sym_5976.aux_sym_10417 (hV l (Nat.lt_succ_iff.1 l.2))
      fun t => aux_sym_6589 (.inr (.inr (j, .inl (l, t))))) (by simp)
  · exact aux_sym_5976.val (aux_sym_6589 (.inr (.inr (j, .inr 0)))) (aux_sym_6589 (.inr (.inr (j, .inr 1)))) (aux_sym_6589 (.inr (.inl ())))
      fun a b _ => (aux_sym_6061 a b : aux_sym_7418)

lemma aux_le_lem_8487 {D : ℕ} (hD : 2 ^ d ≤ D) (u : AuxStruct297 i d ⊕ Fin 2 → F) : aux_sym_2804 D (aux_sym_631 u) ≤ 2 ^ (i + 1) :=
  calc _ ≤ _ := aux_le_lem_1846
    _ ≤ (2 : ℝ) ^ (i + 1) * 1 := mul_le_mul (aux_le_lem_9795 hD _) (AuxNs5954.coe _).aux_sym_9458 (aux_sym_6881 _ _) (by positivity)
    _ = _ := mul_one _

lemma card_le_lem_247 {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F) :
    aux_sym_2804 D (aux_sym_10171 y) ≤ 2 ^ (card J * (i + 1)) :=
  calc _ ≤ _ := aux_le_lem_1846
    _ ≤ 1 * ∏ _j : J, (2 : ℝ) ^ (i + 1) := mul_le_mul (aux_le_lem_3759 _) ((prod_le_of_finset_lem_17 _ _).trans
        (prod_le_prod₀ (fun _ _ => aux_sym_6881 _ _) fun _ _ => aux_le_lem_8487 hD _)) (aux_sym_6881 _ _) zero_le_one
    _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]

lemma aux_lem_9700 (y : (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F) : AuxNs6840 0 (i + 1) (aux_sym_10171 y) :=
  (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs6840.aux_decl_100 fun _ _ => (aux_lem_16286 _).mul (AuxNs5954.coe _).aux_sym_2)

def aux_sym_40 (e : aux_sym_1456 ⊕ AuxStruct297 i d ↪ AuxStruct224) (y : (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F) (j : J) : AuxStruct224 → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def aux_decl_225 (e : aux_sym_1456 ⊕ AuxStruct297 i d ↪ AuxStruct224) (β : (aux_sym_1456 → F) → (AuxStruct297 i d → F) → SignType) (t : AuxStruct224 → F) : Fin 2 → F :=
  aux_sym_293 (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma aux_lem_6834 (e : aux_sym_1456 ⊕ AuxStruct297 i d ↪ AuxStruct224) (j : J) (k : AuxStruct224) : aux_sym_9419 (aux_sym_40 e · j k) := by
  by_cases h : ∃ a, e a = k
  · obtain ⟨a, rfl⟩ := h
    simp only [aux_sym_40, e.injective.extend_apply]
    cases a <;> exact aux_sym_9419.aux_sym_353 _
  · simp only [aux_sym_40, Function.extend_apply' _ _ _ h]
    exact aux_sym_9419.const _

omit [Fintype J] in
lemma aux_eq_lem_3613 (e : aux_sym_1456 ⊕ AuxStruct297 i d ↪ AuxStruct224) (β : (aux_sym_1456 → F) → (AuxStruct297 i d → F) → SignType)
    (y : (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F) (j : J) :
    aux_decl_225 e β (aux_sym_40 e y j) = aux_sym_293 (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp only [aux_decl_225, aux_sym_40, e.injective.extend_apply, Sum.elim_inl, Sum.elim_inr]

lemma sum_eq_lem_799 (β : (AuxStruct297 i d → F) → SignType) :
    ∑ u : AuxStruct297 i d ⊕ Fin 2 → F, aux_sym_631 u * aux_sym_294 ((fun k => u (.inr k)) = aux_sym_293 (β fun a => u (.inl a))) =
      ∑ φ, aux_sym_7538 φ * (β φ : aux_sym_7418) := by
  rw [sum_eq_lem_922]
  refine sum_congr rfl fun φ _ => ?_
  simp only [aux_sym_631, Sum.elim_inl, Sum.elim_inr, mul_comm _ (aux_sym_294 _)]
  rw [sum_eq_lem_921 (aux_sym_293 (β φ)) fun v => aux_sym_7538 φ * (aux_sym_6061 (v 0) (v 1) : aux_sym_7418), aux_eq_lem_8693]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (AuxStruct224 → F)}

def aux_sym_10824 (role : Q × N → J ⊕ (AuxStruct224 → F)) (e : aux_sym_1456 ⊕ AuxStruct297 i d ↪ AuxStruct224) (β : (aux_sym_1456 → F) → (AuxStruct297 i d → F) → SignType)
    (y : (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F) : Q × N × (AuxStruct224 ⊕ Fin 2) → F :=
  aux_sym_259 role (aux_decl_225 e β) (aux_sym_40 e y) fun j k => y (.inr (.inr (j, .inr k)))

lemma sum_prod_lem_32 (h : AuxStruct215 role) (e : aux_sym_1456 ⊕ AuxStruct297 i d ↪ AuxStruct224) (β : (aux_sym_1456 → F) → (AuxStruct297 i d → F) → SignType) (x : J × aux_sym_1456 → F) :
    ∑ u : aux_decl_471 J i d → F, aux_sym_10171 (Sum.elim x u) * ∏ q, AuxNs288 (fun p => aux_sym_10824 role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, aux_sym_7538 φ * (β (fun k => x (j, k)) φ : aux_sym_7418) := by
  simp only [aux_sym_10824, prod_eq_lem_102 h, aux_eq_lem_3613, aux_sym_10171, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← prod_mul_distrib,
    ← sum_eq_lem_799]
  rw [sum_eq_lem_922, ← sum_prod_eq_lem_34, ← sum_eq_lem_59]
  simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, ← sum_mul]
  rw [sum_eq_lem_771 (Q := fun a : Unit → F => a () = 0) (p := True) (fun _ _ => trivial)
    fun _ => ⟨0, rfl, fun a ha => funext fun _ => ha⟩, aux_eq_lem_14101, one_mul]
end aux_sym_10171

lemma prod_le_lem_25 {T D n : ℕ} {f : zmodDef T → aux_sym_7418} (h : ∀ g, aux_sym_2804 D (f g) ≤ 2 ^ n) : aux_sym_2804 D (∏ g, f g) ≤ 2 ^ (n * 2 ^ T) :=
  calc _ ≤ _ := prod_le_of_finset_lem_17 _ _
    _ ≤ ∏ _g : zmodDef T, (2 : ℝ) ^ n := prod_le_prod₀ (fun _ _ => aux_sym_6881 _ _) fun g _ => h g
    _ = _ := by simp [← pow_mul]

lemma aux_sym_7415 {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have l : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right two_pos (by omega)
  rw [e, mul_left_comm] at h
  omega

theorem pre [V : Val] {aux_sym_2504 : Frame} {T i c h D₁ m d k W : ℕ} {J aux_sym_1456 : Type} [Fintype J] [Fintype aux_sym_1456]
    {E : (aux_sym_1456 → F) → aux_sym_7418} (hE : ∀ x, aux_sym_2804 D₁ (E x) ≤ 2 ^ m ∧ AuxNs6840 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ aux_sym_2504.D) (hV : ∀ j ≤ i, V.AuxNs346 j (aux_sym_8121 d)) (h3 : card aux_sym_1456 + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : aux_sym_2504.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + aux_sym_2504.s ≤ h) :
    AuxStruct28 aux_sym_2504 i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (prodDef_15 (T := T) (J := J) E)
      (prodDef_32 (Q := Fin W) (J := Fin (2 ^ (2 * k))) (AuxStruct224 := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => sum_exists_lem_2 h0 (hE x).1 (hE x).2 h1
  obtain ⟨e⟩ : Nonempty (aux_sym_1456 ⊕ AuxStruct297 i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨r1, r2⟩ := aux_sym_7415 (k := k) (by omega) h4
  obtain ⟨role, hr⟩ := exists_of_card_lem_8 (J := J) (aux_sym_3127 := Fin (k - 2) → F) (Q := Fin W) (N := Fin (2 ^ (2 * k)))
    (n := 2 ^ (2 * k - 1)) (by simpa using r1) (by simpa using r2)
  have hik : i + 2 ≤ k := by nlinarith [Nat.zero_le (i * d), Nat.zero_le (card aux_sym_1456)]
  have hA : card (aux_decl_471 J i d) ≤ card J * k + 1 := by
    have : card J * ((i + 1) * (d + 1) + 2) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    omega
  have hn : ∀ x : zmodDef T → (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F, aux_sym_2804 aux_sym_2504.D (∏ g, aux_sym_10171 (x g)) ≤ 2 ^ (card J * k * 2 ^ T) :=
    fun x => prod_le_lem_25 fun g => (card_le_lem_247 h2 _).trans
      (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (by omega)))
  have he : ∀ x : zmodDef T → (J × aux_sym_1456) ⊕ aux_decl_471 J i d → F, AuxNs6840 0 (i + 1) (∏ g, aux_sym_10171 (x g)) :=
    fun x => AuxNs6840.aux_decl_100 fun g _ => aux_lem_9700 _
  have hs : ∀ x : zmodDef T → Fin W × Fin (2 ^ (2 * k)) × (Fin (k - 2) ⊕ Fin 2) → F, AuxNs5954 (prodDef_32 x) :=
    fun x => AuxNs5954.aux_decl_100 fun g => AuxNs5954.aux_decl_100 fun q => AuxNs5954.aux_sym_294 _
  refine ⟨aux_decl_471 J i d, inferInstance, fun x => ∏ g, aux_sym_10171 (x g), aux_sym_10824 role e β, hA, ?_, fun x => ⟨hn x, he x⟩,
    aux_lem_32556 _ (aux_lem_6834 e) fun j t => aux_sym_9419.aux_sym_353 _, fun h' => ?_⟩
  · refine (aux_sym_4497.aux_decl_367 (card_lem_105 hV)).mono ?_ le_rfl fun _ _ => rfl
    have : card J * ((i + 1) * 1 + 1) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    show _ ≤ 10 * (card J * k + 1)
    omega
  refine aux_sym_4500.aux_sym_1783 (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_)
    (fun z _ _ => AuxNs6840.aux_sym_39 fun u _ => (he _).mul (hs _).aux_sym_2) (fun z _ _ => ?_) hc
  · simp only [prodDef_32, ← prod_mul_distrib]
    rw [sum_prod_eq_lem_34 fun g u => aux_sym_10171 (Sum.elim (z g) u) * ∏ q, AuxNs288 fun p => aux_sym_10824 role e β (Sum.elim (z g) u) (q, p)]
    simp only [sum_prod_lem_32 hr]
    exact AuxNs6329.aux_decl_100 fun g _ => AuxNs6329.aux_decl_100 fun j _ => hβ _
  · have hu : (card (zmodDef T → aux_decl_471 J i d → F) : ℝ) ≤ 2 ^ ((card J * k + 1) * 2 ^ T) := by
      have : card (zmodDef T → aux_decl_471 J i d → F) = 2 ^ (card (aux_decl_471 J i d) * 2 ^ T) := by
        simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
      rw [this]
      exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hA)
    calc _ ≤ _ := sum_le_of_finset_lem_74 _ _
      _ ≤ ∑ _u : zmodDef T → aux_decl_471 J i d → F, (2 : ℝ) ^ (card J * k * 2 ^ T) * 1 := sum_le_sum fun u _ =>
          aux_le_lem_1846.trans (mul_le_mul (hn _) (hs _).aux_sym_9458 (aux_sym_6881 _ _) (by positivity))
      _ ≤ 2 ^ ((card J * k + 1) * 2 ^ T) * 2 ^ (card J * k * 2 ^ T) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
          gcongr
      _ ≤ _ := by
          rw [← pow_add, ← add_mul]
          exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (by omega))

end
end aux_sym_4249.AuxNs385.AuxNs2943
