module
public import Proofs.NumberField.NumberFieldMod53
public import Proofs.NumberField.NumberFieldZmodFinset

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs6046.AuxNs4789
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

namespace NumberFieldZmodNs2

abbrev auxDef_9645 : Type :=
  ((k : Fin G.n) → aux_sym_8728 D (G.aux_sym_10933 k)) × aux_sym_8728 D G.B₀ × aux_sym_8728 D G.aux_sym_447 × (Fin G.N → aux_sym_8728 D G.aux_sym_447 × aux_sym_8728 D G.B₀)

def proj (k : ℕ) (hk : k < G.n) : auxDef_9645 G →+ aux_sym_8728 D (G.aux_sym_10933 k) × auxDef_7395 G k × auxDef_12692 G k where
  toFun t := (t.1 ⟨k, hk⟩, fun a => t.1 a.1, (fun a => t.1 a.1, t.2.1, t.2.2.1))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem aux_surjective_lem_65 (k : ℕ) (hk : k < G.n) : Function.Surjective (proj G k hk) := by
  rintro ⟨x, aux_sym_1305, f1, z, r⟩
  refine ⟨(Function.update (fun i : Fin G.n => if h : (i : ℕ) < k then aux_sym_1305 ⟨i, h⟩ else
    if h' : k < (i : ℕ) then f1 ⟨i, h'⟩ else 0) ⟨k, hk⟩ x, z, r, 0), ?_⟩
  simp only [proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext a
    have aux_sym_8036 : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    simp [Function.update_of_ne aux_sym_8036, a.2]
  · funext a
    have aux_sym_8036 : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    have h2 : ¬ ((a.1 : ℕ) < k) := by have := a.2; omega
    simp [Function.update_of_ne aux_sym_8036, h2, a.2]

theorem aux_lem_26675 {a : ℕ} (ha : a < G.n) : AuxNs2909 (G.X a) := by
  let f : auxDef_9645 G →+ aux_sym_8728 D (G.aux_sym_10933 a) :=
    { toFun := fun t => t.1 ⟨a, ha⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine G.aux_sym_4795.comp (aux_lem_30302 f fun x =>
    ⟨(Function.update (0 : (k : Fin G.n) → aux_sym_8728 D (G.aux_sym_10933 k)) ⟨a, ha⟩ x, 0), ?_⟩)
  simp [f]

theorem aux_lem_23949 : AuxNs2909 G.R := by
  let f : auxDef_9645 G →+ aux_sym_8728 D G.aux_sym_447 :=
    { toFun := fun t => t.2.2.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact G.aux_sym_4795.comp (aux_lem_30302 f fun x => ⟨(0, 0, x, 0), rfl⟩)

theorem aux_eq_lem_12231 {k j : ℕ} (h : j < k) : G.auxDef_4538 k j = fun ω => aux_sym_1850 b (G.X j ω) := by
  rw [AuxNs6046.auxDef_4538, if_pos h]

theorem aux_eq_lem_805 {k j : ℕ} (h : ¬ j < k) : G.auxDef_4538 k j = G.aux_sym_7269 j := by
  rw [AuxNs6046.auxDef_4538, if_neg h]

theorem aux_eq_lem_1214 (c₀ : ℤ) {k j : ℕ} (h : j < k) : G.auxDef_2327 c₀ k j = fun ω => aux_sym_1850 b (G.X j ω) := by
  rw [AuxNs6046.auxDef_2327, if_pos h]

theorem aux_eq_lem_15553 (c₀ : ℤ) {k j : ℕ} (h : ¬ j < k) (h' : j ≠ G.n) :
    G.auxDef_2327 c₀ k j = G.small (G.aux_sym_6888 c₀) j := by
  rw [AuxNs6046.auxDef_2327, if_neg h, if_neg h']

theorem aux_eq_lem_8045 (c₀ : ℤ) {k : ℕ} (h : ¬ G.n < k) : G.auxDef_2327 c₀ k G.n = fun ω => aux_sym_1850 b (G.R ω) := by
  rw [AuxNs6046.auxDef_2327, if_neg h, if_pos rfl]

theorem aux_eq_lem_1756 {k : ℕ} (a : Fin k) : auxDef_832 G k (.inl a) = G.X a := by
  funext ω
  show zmodDef_268 b (G.aux_sym_10933 a) (G.auxDef_4538 k a ω) = G.X a ω
  rw [aux_eq_lem_12231 G a.2]
  exact aux_eq_lem_2846 b _

theorem aux_eq_lem_2942 (c₀ : ℤ) {k : ℕ} (a : Fin k) : auxDef_13575 G c₀ k (.inl a) = G.X a := by
  funext ω
  show zmodDef_268 b (G.aux_sym_10933 a) (G.auxDef_2327 c₀ k a ω) = G.X a ω
  rw [aux_eq_lem_1214 G c₀ a.2]
  exact aux_eq_lem_2846 b _

theorem aux_lem_18325 {Γ : Type} {q : ℕ} {V : aux_sym_1797 → 𝓞 L} {Z : aux_sym_1797 → Γ} (h : auxDef_10189 V Z) :
    auxDef_10189 (fun ω => zmodDef_268 b q (V ω)) Z :=
  fun ω ω' e => by simp only [h ω ω' e]

theorem aux_lem_32025 {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q') {V : aux_sym_1797 → 𝓞 L}
    (hV : AuxNs2909 (fun ω => zmodDef_268 b q (V ω))) : AuxNs2909 (fun ω => zmodDef_268 b q' (V ω)) := by
  subst h
  exact hV

theorem aux_eq_lem_12812 {q q' : ℕ} (h : q = q') (t : 𝓞 L) : aux_sym_1850 b (zmodDef_268 b q t) = aux_sym_1850 b (zmodDef_268 b q' t) := by
  subst h
  rfl

theorem aux_lem_10188 {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    auxDef_10189 (G.auxDef_4538 k (k + 1 + j)) (high G k) := by
  have hj := j.2
  rw [aux_eq_lem_805 G (by omega)]
  intro ω ω' e
  refine G.aux_le_lem_1702 (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω' (Prod.ext (funext fun i => ?_) ?_)
  · exact congrFun (congrArg Prod.fst e) ⟨i.1, by have := i.2; omega⟩
  · exact congrArg Prod.fst (congrArg Prod.snd e)

theorem aux_lem_26071 (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    auxDef_10189 (G.auxDef_2327 c₀ k (k + 1 + j)) (high G k) := by
  have hj := j.2
  by_cases ht : k + 1 + (j : ℕ) = G.n
  · rw [ht, aux_eq_lem_8045 G c₀ (by omega)]
    intro ω ω' e
    show aux_sym_1850 b (G.R ω) = aux_sym_1850 b (G.R ω')
    rw [show G.R ω = G.R ω' from congrArg Prod.snd (congrArg Prod.snd e)]
  · rw [aux_eq_lem_15553 G c₀ (by omega) ht]
    intro ω ω' e
    refine G.aux_le_lem_1855 c₀ (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω' (Prod.ext (funext fun i => ?_) ?_)
    · exact congrFun (congrArg Prod.fst e) ⟨i.1, by have := i.2; omega⟩
    · exact (congrArg Prod.snd (congrArg Prod.snd e) : G.R ω = G.R ω')

theorem aux_lt_lem_394 : 0 < G.S * G.u * G.B₀ * G.aux_sym_447 :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.aux_lt_lem_1205)
    (Nat.pos_of_ne_zero (NeZero.ne _))

theorem aux_le_lem_5408 (i : ℕ) : G.aux_sym_10933 i ≤ G.S * G.u * G.B₀ * G.aux_sym_447 := by
  have h1 : (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) ≤ (G.q₀ : ℕ) ^ (2 * G.e * G.n) * (G.q₀ : ℕ) ^ G.e := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right G.q₀.2.pos
    have : 2 * G.e * (G.n - i - 1) ≤ 2 * G.e * G.n := Nat.mul_le_mul_left _ (by omega)
    omega
  show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) * G.B₀ ≤
    (G.q₀ : ℕ) ^ (2 * G.e * G.n) * (G.q₀ : ℕ) ^ G.e * G.B₀ * G.aux_sym_447
  exact (Nat.mul_le_mul_right _ h1).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _)))

theorem aux_le_lem_9812 : G.B₀ * G.aux_sym_447 ≤ G.S * G.u * G.B₀ * G.aux_sym_447 := by
  have h1 : 1 ≤ G.S := pow_pos G.q₀.2.pos _
  have h2 : 1 ≤ G.u := pow_pos G.q₀.2.pos _
  calc G.B₀ * G.aux_sym_447 = 1 * 1 * G.B₀ * G.aux_sym_447 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl) le_rfl

theorem card_le_lem_389 (p : Fin G.n → Prop) [DecidablePred p] :
    Fintype.card ((a : {i : Fin G.n // p i}) → aux_sym_8728 D (G.aux_sym_10933 a.1)) ≤
      (G.S * G.u * G.B₀ * G.aux_sym_447) ^ (Fintype.card D * Fintype.card {i : Fin G.n // p i}) := by
  rw [Fintype.card_pi]
  calc ∏ a : {i : Fin G.n // p i}, Fintype.card (aux_sym_8728 D (G.aux_sym_10933 a.1))
      ≤ ∏ _a : {i : Fin G.n // p i}, (G.S * G.u * G.B₀ * G.aux_sym_447) ^ Fintype.card D :=
        Finset.prod_le_prod' fun a _ => by
          rw [Fintype.card_fun, ZMod.card]
          exact Nat.pow_le_pow_left (aux_le_lem_5408 G _) _
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]

theorem card_le_lem_326 :
    Fintype.card (aux_sym_8728 D G.B₀) * Fintype.card (aux_sym_8728 D G.aux_sym_447) ≤ (G.S * G.u * G.B₀ * G.aux_sym_447) ^ Fintype.card D := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card, ← mul_pow]
  exact Nat.pow_le_pow_left (aux_le_lem_9812 G) _

end NumberFieldZmodNs2

theorem aux_lem_2022 {k : ℕ} (hk : k < G.n) : AuxNs2909 (fun ω => (G.X k ω, low G k ω, high G k ω)) :=
  G.aux_sym_4795.comp (aux_lem_30302 (NumberFieldZmodNs2.proj G k hk) (NumberFieldZmodNs2.aux_surjective_lem_65 G k hk))

theorem aux_lem_16670 {k : ℕ} (hk : k < G.n) (a : Fin k) : auxDef_10189 (auxDef_832 G k (.inl a)) (low G k) := by
  have ha := a.2
  rw [NumberFieldZmodNs2.aux_eq_lem_1756]
  intro ω ω' e
  exact congrFun e ⟨⟨a, by omega⟩, ha⟩

theorem aux_lem_33543 (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (a : Fin k) :
    auxDef_10189 (auxDef_13575 G c₀ k (.inl a)) (low G k) := by
  have ha := a.2
  rw [NumberFieldZmodNs2.aux_eq_lem_2942]
  intro ω ω' e
  exact congrFun e ⟨⟨a, by omega⟩, ha⟩

theorem aux_lem_26070 {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) : auxDef_10189 (auxDef_832 G k (.inr j)) (high G k) := by
  unfold auxDef_832
  exact NumberFieldZmodNs2.aux_lem_18325 (NumberFieldZmodNs2.aux_lem_10188 G hk j)

theorem aux_lem_15486 (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    auxDef_10189 (auxDef_13575 G c₀ k (.inr j)) (high G k) := by
  unfold auxDef_13575
  exact NumberFieldZmodNs2.aux_lem_18325 (NumberFieldZmodNs2.aux_lem_26071 G c₀ hk j)

theorem aux_lem_26109 {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : AuxNs2909 (auxDef_832 G k γ) := by
  rcases γ with a | j
  · rw [NumberFieldZmodNs2.aux_eq_lem_1756]
    exact NumberFieldZmodNs2.aux_lem_26675 G (by have := a.2; omega)
  · have hj := j.2
    show AuxNs2909 (fun ω => zmodDef_268 b (G.M (k + 1 + j)) (G.auxDef_4538 k (k + 1 + j) ω))
    rw [NumberFieldZmodNs2.aux_eq_lem_805 G (by omega)]
    exact G.aux_lem_26744 (by omega)

theorem aux_lem_6838 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    AuxNs2909 (auxDef_13575 G c₀ k γ) := by
  rcases γ with a | j
  · rw [NumberFieldZmodNs2.aux_eq_lem_2942]
    exact NumberFieldZmodNs2.aux_lem_26675 G (by have := a.2; omega)
  · have hj := j.2
    unfold auxDef_13575
    by_cases ht : k + 1 + (j : ℕ) < G.n
    · refine NumberFieldZmodNs2.aux_lem_32025 (q := G.aux_sym_10933 (k + 1 + j)) (by simp [auxDef_11316, aux_sym_204, ht]) ?_
      show AuxNs2909 (fun ω => zmodDef_268 b (G.aux_sym_10933 (k + 1 + j)) (G.auxDef_2327 c₀ k (k + 1 + j) ω))
      rw [NumberFieldZmodNs2.aux_eq_lem_15553 G c₀ (by omega) (by omega)]
      exact G.aux_lem_4717 hc ht
    · have hn : k + 1 + (j : ℕ) = G.n := by omega
      refine NumberFieldZmodNs2.aux_lem_32025 (q :=           G.aux_sym_447) (by simp [auxDef_11316, aux_sym_204, ht]) ?_
      show AuxNs2909 (fun ω => zmodDef_268 b G.aux_sym_447 (G.auxDef_2327 c₀ k (k + 1 + j) ω))
      rw [hn, NumberFieldZmodNs2.aux_eq_lem_8045 G c₀ (by       omega)]
      simp only [aux_eq_lem_2846]
      exact NumberFieldZmodNs2.aux_lem_23949 G

theorem aux_eq_lem_15629 {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (fun ω => aux_sym_1850 b (auxDef_832 G k γ ω)) = G.auxDef_4538 k (aux_sym_204 G k γ) := by
  rcases γ with a | j
  · funext ω
    show aux_sym_1850 b (zmodDef_268 b (G.aux_sym_10933 a) (G.auxDef_4538 k a ω)) = G.auxDef_4538 k a ω
    rw [NumberFieldZmodNs2.aux_eq_lem_12231 G a.2]
    exact congrArg (aux_sym_1850 b) (aux_eq_lem_2846 b _)
  · have hj := j.2
    show (fun ω => aux_sym_1850 b (zmodDef_268 b (G.M (k + 1 + j)) (G.auxDef_4538 k (k + 1 + j) ω))) = G.auxDef_4538 k (k + 1 + j)
    rw [NumberFieldZmodNs2.aux_eq_lem_805 G (by omega)]
    exact G.aux_eq_lem_1288 (by omega)

theorem aux_eq_lem_15391 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (fun ω => aux_sym_1850 b (auxDef_13575 G c₀ k γ ω)) = G.auxDef_2327 c₀ k (aux_sym_204 G k γ) := by
  rcases γ with a | j
  · funext ω
    show aux_sym_1850 b (zmodDef_268 b (G.aux_sym_10933 a) (G.auxDef_2327 c₀ k a ω)) = G.auxDef_2327 c₀ k a ω
    rw [NumberFieldZmodNs2.aux_eq_lem_1214 G c₀ a.2]
    exact congrArg (aux_sym_1850 b) (aux_eq_lem_2846 b _)
  · have hj := j.2
    funext ω
    show aux_sym_1850 b (zmodDef_268 b (auxDef_11316 G k (.inr j)) (G.auxDef_2327 c₀ k (k + 1 + j) ω)) = G.auxDef_2327 c₀ k (k + 1 + j) ω
    by_cases ht : k + 1 + (j : ℕ) < G.n
    · rw [NumberFieldZmodNs2.aux_eq_lem_12812 (q' := G.aux_sym_10933 (k + 1 + j)) (by simp [auxDef_11316, ht]),
        NumberFieldZmodNs2.aux_eq_lem_15553 G c₀ (by omega) (by omega)]
      exact congrFun (G.aux_eq_lem_9434 hc ht) ω
    · have hn : k + 1 + (j : ℕ) = G.n := by omega
      rw [NumberFieldZmodNs2.aux_eq_lem_12812 (q' := G.aux_sym_447)  (by simp [auxDef_11316, ht]), hn,
        NumberFieldZmodNs2.aux_eq_lem_8045 G c₀ (by omega)]
      exact congrArg (aux_sym_1850 b) (aux_eq_lem_2846 b (G.R ω))

theorem card_le_lem_41 (k : ℕ) :
    Fintype.card (auxDef_7395 G k) ≤ (G.S * G.u * G.B₀ * G.aux_sym_447) ^ (Fintype.card D * (G.n + 1)) := by
  have hc : Fintype.card {i : Fin G.n // (i : ℕ) < k} ≤ G.n := (Fintype.card_subtype_le _).trans (by simp)
  exact (NumberFieldZmodNs2.card_le_lem_389 G (fun i => (i : ℕ) < k)).trans
    (Nat.pow_le_pow_right (NumberFieldZmodNs2.aux_lt_lem_394 G) (Nat.mul_le_mul_left _ (hc.trans (Nat.le_succ _))))

theorem card_le_lem_271 (k : ℕ) :
    Fintype.card (auxDef_12692 G k) ≤ (G.S * G.u * G.B₀ * G.aux_sym_447) ^ (Fintype.card D * (G.n + 1)) := by
  have hA := NumberFieldZmodNs2.card_le_lem_389 G (fun i => k < (i : ℕ))
  have hc : Fintype.card {i : Fin G.n // k < (i : ℕ)} ≤ G.n := (Fintype.card_subtype_le _).trans (by simp)
  rw [Fintype.card_prod, Fintype.card_prod]
  calc _ ≤ (G.S * G.u * G.B₀ * G.aux_sym_447) ^ (Fintype.card D * Fintype.card {i : Fin G.n // k < (i : ℕ)}) *
        (G.S * G.u * G.B₀ * G.aux_sym_447) ^ Fintype.card D := Nat.mul_le_mul hA (NumberFieldZmodNs2.card_le_lem_326 G)
    _ = (G.S * G.u * G.B₀ * G.aux_sym_447) ^ (Fintype.card D * (Fintype.card {i : Fin G.n // k < (i : ℕ)} + 1)) := by
        rw [← pow_add, mul_add, mul_one]
    _ ≤ _ := Nat.pow_le_pow_right (NumberFieldZmodNs2.aux_lt_lem_394 G) (Nat.mul_le_mul_left _ (by omega))

end aux_sym_9833.Field.AuxNs6046.AuxNs4789
