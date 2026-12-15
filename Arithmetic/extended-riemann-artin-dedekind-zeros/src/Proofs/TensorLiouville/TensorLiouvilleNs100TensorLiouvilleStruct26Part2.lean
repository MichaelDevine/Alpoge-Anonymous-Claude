module
public import Proofs.TensorLiouville.TensorLiouvilleNs100TensorLiouvilleStruct38Part2
public import Proofs.MatrixLinear.CoreArithmeticNs2342LineSumLe756Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs100
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section

def TensorLiouvilleStruct26 (a b : F) : SignType := if a = 1 then (if b = 1 then -1 else 1) else 0
def tensorLiouvilleDef_16 (s : SignType) : Fin 2 → F := ![if s = 0 then 0 else 1, if s = -1 then 1 else 0]

lemma tensor_liouville_lt_lem_22 (s : SignType) : TensorLiouvilleStruct26 (tensorLiouvilleDef_16 s 0) (tensorLiouvilleDef_16 s 1) = s := by
  cases s <;> simp [TensorLiouvilleStruct26, tensorLiouvilleDef_16]

section h_step_hyp_43814
variable {J coreArithmeticDef_830 Q N : Type}

structure TensorLiouvilleStruct30 (role : Q × N → J ⊕ coreArithmeticDef_830) : Prop where
  coreArithmeticDef_804 : ∀ j, ∃ p, role p = .inl j
  tensor_liouville_eq_lem_910 : ∀ q t, ∃ n, role (q, n) = .inr t

lemma tensor_liouville_prop_lem_182 [Fintype J] [Fintype coreArithmeticDef_830] [Fintype Q] [Fintype N] [Nonempty coreArithmeticDef_830] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card coreArithmeticDef_830 + n ≤ card N) : ∃ role : Q × N → J ⊕ coreArithmeticDef_830, TensorLiouvilleStruct30 role := by
  obtain ⟨a⟩ : Nonempty (J ↪ Q × Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_prod] using h1)
  obtain ⟨b⟩ : Nonempty (coreArithmeticDef_830 ⊕ Fin n ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_sum] using h2)
  obtain ⟨t₀⟩ := ‹Nonempty coreArithmeticDef_830›
  refine ⟨fun p => Function.extend b
    (Sum.elim Sum.inr fun r => Function.extend a Sum.inl (fun _ => .inr t₀) (p.1, r)) (fun _ => .inr t₀) p.2,
    fun j => ⟨((a j).1, b (.inr (a j).2)), ?_⟩, fun q t => ⟨b (.inl t), ?_⟩⟩ <;>
  simp [b.injective.extend_apply, a.injective.extend_apply]

variable {WittSubspaceNs754 Kv : Type} {role : Q × N → J ⊕ (WittSubspaceNs754 → F)}

def coreArithmeticDef_64 (role : Q × N → J ⊕ (WittSubspaceNs754 → F)) (tb : (WittSubspaceNs754 → F) → Kv → F) (tag : J → WittSubspaceNs754 → F) (val : J → Kv → F)
    (p : Q × N × (WittSubspaceNs754 ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

lemma prod_eq_lem_340 [Fintype J] [Fintype Q] (h : TensorLiouvilleStruct30 role) (tb : (WittSubspaceNs754 → F) → Kv → F) (tag : J → WittSubspaceNs754 → F)
    (val : J → Kv → F) : ∏ q, Deduction (fun p => coreArithmeticDef_64 role tb tag val (q, p)) = ∏ j, propIndicator (val j = tb (tag j)) := by
  simp only [Deduction, prod_eq_lem_438]
  refine core_arithmetic_eq_lem_7614 ⟨fun hc j => ?_, fun core_arithmetic_eq_lem_15176 q n n' ht k => ?_⟩
  · obtain ⟨⟨q, n⟩, hn⟩ := h.coreArithmeticDef_804 j
    obtain ⟨n', hn'⟩ := h.tensor_liouville_eq_lem_910 q (tag j)
    exact funext (by simpa [coreArithmeticDef_64, hn, hn'] using hc q n n' (fun k => by simp [coreArithmeticDef_64, hn, hn']))
  · have key : ∀ m, (fun k => coreArithmeticDef_64 role tb tag val (q, m, .inr k)) =
        tb fun k => coreArithmeticDef_64 role tb tag val (q, m, .inl k) := by
      intro m
      cases hr : role (q, m) <;> simp [coreArithmeticDef_64, hr, core_arithmetic_eq_lem_15176]
    simpa using congrFun (key n) k ▸ congrFun (key n') k ▸ congrArg (tb · k) (funext ht)

lemma tensor_liouville_eq_lem_940 {ι : Type} [Nonempty ι] (tb : (WittSubspaceNs754 → F) → Kv → F) {tag : (ι → F) → J → WittSubspaceNs754 → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, LinearRecurrenceNs152 (tag · j k)) (h2 : ∀ j k, LinearRecurrenceNs152 (val · j k)) (p : Q × N × (WittSubspaceNs754 ⊕ Kv)) :
    LinearRecurrenceNs152 fun x => coreArithmeticDef_64 role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [coreArithmeticDef_64]
  rcases role (q, n) with j | t <;> rcases k with k | k
  · exact h1 j k
  · exact h2 j k
  · exact LinearRecurrenceNs152.const _
  · exact LinearRecurrenceNs152.const _
end h_step_hyp_43814

section core_arithmetic_eq_lem_23790
variable {J coreArithmeticDef_382 WittSubspaceNs754 : Type} [Fintype J] {i d : ℕ}

abbrev tensorLiouvilleDef_22 (J : Type) (i d : ℕ) := Unit ⊕ J × (AlgClosureLoc10 i d ⊕ Fin 2)

def tensorLiouvilleDef_24 (u : AlgClosureLoc10 i d ⊕ Fin 2 → F) : ConvexMeasureNs1494 := IsProdLePred14 (fun a => u (.inl a)) * (TensorLiouvilleStruct26 (u (.inr 0)) (u (.inr 1)) : ConvexMeasureNs1494)

def core_arithmetic_eq_lem_23790 (y : (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F) : ConvexMeasureNs1494 :=
  propIndicator (y (.inr (.inl ())) = 0) * ∏ j, tensorLiouvilleDef_24 fun a => y (.inr (.inr (j, a)))

lemma combinatorics_graph_eq_lem_3938 [V : Val] (hV : ∀ j ≤ i, V.ConvexMeasureNs74 j (TensorLiouvilleStruct38 d)) :
    TensorLiouvilleNs122 (1 + card J * ((i + 1) * 1 + 1)) (core_arithmetic_eq_lem_23790 (J := J) (coreArithmeticDef_382 := coreArithmeticDef_382) (i := i) (d := d)) := by
  have : Nonempty ((J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d) := ⟨.inr (.inl ())⟩
  have hw : ∀ j : J, TensorLiouvilleNs122 ((i + 1) * 1 + 1) fun y : (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F =>
      tensorLiouvilleDef_24 fun a => y (.inr (.inr (j, a))) := by
    intro j
    have h1 := card_prod_eq_lem_10 (J := Fin (i + 1)) (s := 1) fun j' : Fin (i + 1) =>
      TensorLiouvilleNs122.tensor_liouville_eq_lem_910 (ι := (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d) (hV j' (Nat.lt_succ_iff.mp j'.isLt))
        (g := fun x t => x (.inr (.inr (j, .inl (j', t))))) fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
    have h2 := TensorLiouvilleNs122.val (LinearRecurrenceNs152.polynomialRingsDef_42 (ι := (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d) (.inr (.inr (j, .inr 0))))
      (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (.inr (j, .inr 1)))) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (.inr (j, .inr 1)))) fun a b _ => (TensorLiouvilleStruct26 a b : ConvexMeasureNs1494)
    rw [Fintype.card_fin] at h1
    exact (TensorLiouvilleNs122.mul h1 h2).mono le_rfl fun y => rfl
  have h0 := TensorLiouvilleNs122.mvpoly_poly_eq_lem (LinearRecurrenceNs152.polynomialRingsDef_42 (ι := (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d) (.inr (.inl ()))) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (.inl ())))
    (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (.inl ()))) fun a _ _ => a = 0
  exact (TensorLiouvilleNs122.mul h0 (card_prod_eq_lem_10 hw)).mono le_rfl fun y => rfl

lemma tensor_liouville_le_lem_162 {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F) :
    norm_integral_eq_of_measurable_lem D (core_arithmetic_eq_lem_23790 y) ≤ 2 ^ (card J * (i + 1)) := by
  rw [← zero_add (card J * (i + 1))]
  exact CoreArithmeticNs2342.matrix_linear_le_lem_518 (CoreArithmeticNs2342.matrix_linear_le_lem_960 (TensorLiouvilleNs178.propIndicator _))
    (CoreArithmeticNs2342.prod_le_lem_56 fun j => CoreArithmeticNs2342.matrix_linear_le_lem_2286 (tensor_liouville_le_lem_262 hD _) (TensorLiouvilleNs178.coe _))

lemma tensor_liouville_eq_lem_276 (y : (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F) : WittSubspaceNs1200 0 (i + 1) (core_arithmetic_eq_lem_23790 y) := by
  exact (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun j _ => (sum_prod_eq_lem_86 _).mul (TensorLiouvilleNs178.coe _).tensor_liouville_eq_lem)

def tensorLiouvilleDef (e : coreArithmeticDef_382 ⊕ AlgClosureLoc10 i d ↪ WittSubspaceNs754) (y : (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F) (j : J) : WittSubspaceNs754 → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def mvpoly_poly_nat_deg_le_lem (e : coreArithmeticDef_382 ⊕ AlgClosureLoc10 i d ↪ WittSubspaceNs754) (β : (coreArithmeticDef_382 → F) → (AlgClosureLoc10 i d → F) → SignType) (t : WittSubspaceNs754 → F) : Fin 2 → F :=
  tensorLiouvilleDef_16 (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma tensor_liouville_exists_lem_24 (e : coreArithmeticDef_382 ⊕ AlgClosureLoc10 i d ↪ WittSubspaceNs754) (j : J) (k : WittSubspaceNs754) : LinearRecurrenceNs152 (tensorLiouvilleDef e · j k) := by
  by_cases hk : ∃ w, e w = k
  · obtain ⟨w, rfl⟩ := hk
    simp only [tensorLiouvilleDef, e.injective.extend_apply]
    rcases w with w | a
    · exact LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inl (j, w))
    · exact LinearRecurrenceNs152.polynomialRingsDef_42 (ι := (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d) (Sum.inr (Sum.inr (j, Sum.inl a)))
  · have : Nonempty ((J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d) := ⟨.inr (.inl ())⟩
    simp only [tensorLiouvilleDef, Function.extend_apply' _ _ _ hk, Pi.zero_apply]
    exact LinearRecurrenceNs152.const 0

omit [Fintype J] in
lemma tensor_liouville_eq_lem_208 (e : coreArithmeticDef_382 ⊕ AlgClosureLoc10 i d ↪ WittSubspaceNs754) (β : (coreArithmeticDef_382 → F) → (AlgClosureLoc10 i d → F) → SignType)
    (y : (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F) (j : J) :
    mvpoly_poly_nat_deg_le_lem e β (tensorLiouvilleDef e y j) = tensorLiouvilleDef_16 (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp [mvpoly_poly_nat_deg_le_lem, tensorLiouvilleDef, e.injective.extend_apply]

lemma sum_eq_lem_2262 (β : (AlgClosureLoc10 i d → F) → SignType) :
    ∑ u : AlgClosureLoc10 i d ⊕ Fin 2 → F, tensorLiouvilleDef_24 u * propIndicator ((fun k => u (.inr k)) = tensorLiouvilleDef_16 (β fun a => u (.inl a))) =
      ∑ φ, IsProdLePred14 φ * (β φ : ConvexMeasureNs1494) := by
  rw [sum_eq_lem_2580]
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp only [tensorLiouvilleDef_24, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_congr rfl fun v _ => mul_comm _ _, sum_exists_lem_338, tensor_liouville_lt_lem_22]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (WittSubspaceNs754 → F)}

def absSumDef_26 (role : Q × N → J ⊕ (WittSubspaceNs754 → F)) (e : coreArithmeticDef_382 ⊕ AlgClosureLoc10 i d ↪ WittSubspaceNs754) (β : (coreArithmeticDef_382 → F) → (AlgClosureLoc10 i d → F) → SignType)
    (y : (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F) : Q × N × (WittSubspaceNs754 ⊕ Fin 2) → F :=
  coreArithmeticDef_64 role (mvpoly_poly_nat_deg_le_lem e β) (tensorLiouvilleDef e y) fun j k => y (.inr (.inr (j, .inr k)))

lemma sum_prod_eq_lem_168 (h : TensorLiouvilleStruct30 role) (e : coreArithmeticDef_382 ⊕ AlgClosureLoc10 i d ↪ WittSubspaceNs754) (β : (coreArithmeticDef_382 → F) → (AlgClosureLoc10 i d → F) → SignType) (x : J × coreArithmeticDef_382 → F) :
    ∑ u : tensorLiouvilleDef_22 J i d → F, core_arithmetic_eq_lem_23790 (Sum.elim x u) * ∏ q, Deduction (fun p => absSumDef_26 role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, IsProdLePred14 φ * (β (fun k => x (j, k)) φ : ConvexMeasureNs1494) := by
  have hc : ∀ y : (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F, ∏ q, Deduction (fun p => absSumDef_26 role e β y (q, p)) =
      ∏ j, propIndicator ((fun k => y (.inr (.inr (j, .inr k)))) =
        tensorLiouvilleDef_16 (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a))))) := by
    intro y
    simp only [absSumDef_26]
    rw [prod_eq_lem_340 h]
    simp only [tensor_liouville_eq_lem_208]
  let G : J → (AlgClosureLoc10 i d ⊕ Fin 2 → F) → ConvexMeasureNs1494 := fun j v =>
    tensorLiouvilleDef_24 v * propIndicator ((fun k => v (.inr k)) = tensorLiouvilleDef_16 (β (fun k => x (j, k)) fun a => v (.inl a)))
  have key : ∑ w : J × (AlgClosureLoc10 i d ⊕ Fin 2) → F, ∏ j, G j (fun a => w (j, a)) =
      ∏ j, ∑ φ, IsProdLePred14 φ * (β (fun k => x (j, k)) φ : ConvexMeasureNs1494) := by
    rw [sum_eq_lem_208 (f := fun w => ∏ j, G j (w j)), sum_prod_eq_lem_138]
    exact Finset.prod_congr rfl fun j _ => sum_eq_lem_2262 _
  have hs : ∑ s : Unit → F, (propIndicator (s () = 0) : ConvexMeasureNs1494) = 1 := by
    rw [sum_eq_lem_2162 (Q := fun s : Unit → F => s () = 0) (p := True) (fun _ _ => trivial) fun _ => ⟨fun _ => 0, rfl, fun s hs => funext fun _ => hs⟩,
      core_arithmetic_eq_zero_lem_910]
  rw [sum_eq_lem_2580 (U := Unit) (U' := J × (AlgClosureLoc10 i d ⊕ Fin 2)), ← key]
  calc _ = ∑ s : Unit → F, (propIndicator (s () = 0) : ConvexMeasureNs1494) *
        ∑ w : J × (AlgClosureLoc10 i d ⊕ Fin 2) → F, ∏ j, G j (fun a => w (j, a)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hc]
        simp only [core_arithmetic_eq_lem_23790, G, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, mul_assoc]
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
end core_arithmetic_eq_lem_23790

lemma exp_eventually_lem_18 {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have hp : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [e] at h ⊢
  generalize 2 ^ (2 * k - 1) = P at h hp ⊢
  rw [mul_left_comm] at h
  generalize W * P = R at h ⊢
  constructor <;> omega

theorem pre [V : Val] {MatrixLinearNs718 : Frame} {T i c h D₁ m d k W : ℕ} {J coreArithmeticDef_382 : Type} [Fintype J] [Fintype coreArithmeticDef_382]
    {E : (coreArithmeticDef_382 → F) → ConvexMeasureNs1494} (hE : ∀ x, norm_integral_eq_of_measurable_lem D₁ (E x) ≤ 2 ^ m ∧ WittSubspaceNs1200 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ MatrixLinearNs718.D) (hV : ∀ j ≤ i, V.ConvexMeasureNs74 j (TensorLiouvilleStruct38 d)) (h3 : card coreArithmeticDef_382 + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : MatrixLinearNs718.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + MatrixLinearNs718.s ≤ h) :
    CoreArithmeticNs228 MatrixLinearNs718 i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (prodDef_24 (T := T) (J := J) E)
      (prodDef_78 (Q := Fin W) (J := Fin (2 ^ (2 * k))) (WittSubspaceNs754 := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => sum_prop_lem_32 h0 (hE x).1 (hE x).2 h1
  have hk : 3 ≤ k := by omega
  have hik : i + 1 ≤ (i + 1) * (d + 1) := Nat.le_mul_of_pos_right _ d.succ_pos
  obtain ⟨e⟩ : Nonempty (coreArithmeticDef_382 ⊕ AlgClosureLoc10 i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
  obtain ⟨hr1, norm_le_lem_480⟩ := exp_eventually_lem_18 hk h4
  obtain ⟨role, h_eq_hyp_3774⟩ := tensor_liouville_prop_lem_182 (J := J) (Q := Fin W) (N := Fin (2 ^ (2 * k))) (coreArithmeticDef_830 := Fin (k - 2) → F)
    (n := 2 ^ (2 * k - 1)) (by simpa using hr1) (by simpa [Fintype.card_fun, ZMod.card] using norm_le_lem_480)
  have : Nonempty ((J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d) := ⟨.inr (.inl ())⟩
  have hS : card (tensorLiouvilleDef_22 J i d) ≤ card J * k + 1 := by
    simp only [tensorLiouvilleDef_22, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul (le_refl (card J)) (show (i + 1) * (d + 1) + 2 ≤ k by omega)
    omega
  have hL : ∀ y : BitHypercube T → (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F,
      norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (∏ g, core_arithmetic_eq_lem_23790 (y g)) ≤ 2 ^ (card J * k * 2 ^ T) ∧ WittSubspaceNs1200 0 (i + 1) (∏ g, core_arithmetic_eq_lem_23790 (y g)) := fun y =>
    ⟨CoreArithmeticNs2342.matrix_linear_le_lem_1800 (CoreArithmeticNs2342.prod_le_lem_56 fun g => tensor_liouville_le_lem_162 h2 (y g)) (by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [mul_comm]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) le_rfl), WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun g _ => tensor_liouville_eq_lem_276 _⟩
  have core_arithmetic_eq_lem_15176 : ∀ z : BitHypercube T → J × coreArithmeticDef_382 → F, ∑ u : BitHypercube T → tensorLiouvilleDef_22 J i d → F, (∏ g, core_arithmetic_eq_lem_23790 (Sum.elim (z g) (u g))) *
      prodDef_78 (T := T) (fun g => absSumDef_26 role e β (Sum.elim (z g) (u g))) =
      ∏ g, ∏ j, ∑ φ, IsProdLePred14 φ * (β (fun k => z g (j, k)) φ : ConvexMeasureNs1494) := by
    intro z
    simp only [prodDef_78, ← Finset.prod_mul_distrib]
    rw [sum_prod_eq_lem_138 (fun g (u : tensorLiouvilleDef_22 J i d → F) =>
      core_arithmetic_eq_lem_23790 (Sum.elim (z g) u) * ∏ q, Deduction fun p => absSumDef_26 role e β (Sum.elim (z g) u) (q, p))]
    exact Finset.prod_congr rfl fun g _ => sum_prod_eq_lem_168 h_eq_hyp_3774 e β (z g)
  refine ⟨tensorLiouvilleDef_22 J i d, inferInstance, fun y => ∏ g, core_arithmetic_eq_lem_23790 (y g), fun y => absSumDef_26 role e β y, hS,
    (CoreArithmeticNs1730.core_arithmetic_eq_lem_236 (I := Unit) (T := T) (combinatorics_graph_eq_lem_3938 (J := J) (coreArithmeticDef_382 := coreArithmeticDef_382) hV)).mono ?_ le_rfl fun _ _ => rfl, hL,
    fun p => tensor_liouville_eq_lem_940 (role := role) (tag := fun y => tensorLiouvilleDef e y) (val := fun y j k => y (.inr (.inr (j, .inr k))))
      (mvpoly_poly_nat_deg_le_lem e β) (fun j k => tensor_liouville_exists_lem_24 e j k) (fun j k => LinearRecurrenceNs152.polynomialRingsDef_42 _) p, fun h' => ?_⟩
  · have := Nat.mul_le_mul (le_refl (card J)) (show (i + 1) * 1 + 1 ≤ k by omega)
    show 1 + card J * ((i + 1) * 1 + 1) ≤ 10 * (card J * k + 1)
    omega
  refine CoreArithmeticNs1732.poly_eq_of_mvpoly_lem_20 (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_) (fun z _ _ => ?_) (fun z _ _ => ?_) hc
  · beta_reduce
    rw [core_arithmetic_eq_lem_15176 z]
    exact TensorLiouvilleNs192.sum_prod_mem_of_mvpoly_poly_lem fun g _ => TensorLiouvilleNs192.sum_prod_mem_of_mvpoly_poly_lem fun j _ => hβ _
  · exact WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun u _ => (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun g _ => tensor_liouville_eq_lem_276 _).mul
      (TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun g => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun q => TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem
  · refine CoreArithmeticNs2342.matrix_linear_le_lem_1800 (CoreArithmeticNs2342.sum_le_lem_756 (a := (card J * k + 1) * 2 ^ T) ?_ fun u =>
      CoreArithmeticNs2342.matrix_linear_le_lem_2286 (hL _).1 (TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun g => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun q => TensorLiouvilleNs178.propIndicator _))
      (by generalize Fintype.card J * k = X; generalize 2 ^ T = P; nlinarith)
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hS le_rfl)

end
end PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs100
