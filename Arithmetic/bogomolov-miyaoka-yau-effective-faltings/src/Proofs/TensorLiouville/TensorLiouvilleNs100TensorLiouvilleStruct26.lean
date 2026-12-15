module

public import Proofs.TensorLiouville.TensorLiouvilleNs100TensorLiouvilleStruct38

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

lemma tensor_liouville_lt_lem_22 (s : SignType) : TensorLiouvilleStruct26 (tensorLiouvilleDef_16 s 0) (tensorLiouvilleDef_16 s 1) = s := by cases s <;> simp [TensorLiouvilleStruct26, tensorLiouvilleDef_16]

section h_step_hyp_43814
variable {J coreArithmeticDef_830 Q N : Type}

structure TensorLiouvilleStruct30 (role : Q × N → J ⊕ coreArithmeticDef_830) : Prop where
  coreArithmeticDef_804 : ∀ j, ∃ p, role p = .inl j
  tensor_liouville_eq_lem_910 : ∀ q t, ∃ n, role (q, n) = .inr t

lemma tensor_liouville_prop_lem_182 [Fintype J] [Fintype coreArithmeticDef_830] [Fintype Q] [Fintype N] [Nonempty coreArithmeticDef_830] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card coreArithmeticDef_830 + n ≤ card N) : ∃ role : Q × N → J ⊕ coreArithmeticDef_830, TensorLiouvilleStruct30 role := by
  obtain ⟨e⟩ : Nonempty (J ↪ Q × Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using h1)
  obtain ⟨f⟩ : Nonempty (coreArithmeticDef_830 ⊕ Fin n ↪ N) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨t₀⟩ := ‹Nonempty coreArithmeticDef_830›
  let artinGaloisDef_450 : Q × Fin n → J ⊕ coreArithmeticDef_830 := Function.extend e .inl fun _ => .inr t₀
  let item (q : Q) : N → J ⊕ coreArithmeticDef_830 := Function.extend f (Sum.elim .inr fun a => artinGaloisDef_450 (q, a)) fun _ => .inr t₀
  refine ⟨fun p => item p.1 p.2, fun j => ⟨((e j).1, f (.inr (e j).2)), ?_⟩, fun q t => ⟨f (.inl t), ?_⟩⟩
  · simp only [item, f.injective.extend_apply, Sum.elim_inr, artinGaloisDef_450, Prod.mk.eta, e.injective.extend_apply]
  · simp only [item, f.injective.extend_apply, Sum.elim_inl]

variable {WittSubspaceNs754 Kv : Type} {role : Q × N → J ⊕ (WittSubspaceNs754 → F)}

def coreArithmeticDef_64 (role : Q × N → J ⊕ (WittSubspaceNs754 → F)) (tb : (WittSubspaceNs754 → F) → Kv → F) (tag : J → WittSubspaceNs754 → F) (val : J → Kv → F)
    (p : Q × N × (WittSubspaceNs754 ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

lemma prod_eq_lem_340 [Fintype J] [Fintype Q] (h : TensorLiouvilleStruct30 role) (tb : (WittSubspaceNs754 → F) → Kv → F) (tag : J → WittSubspaceNs754 → F)
    (val : J → Kv → F) : ∏ q, Deduction (fun p => coreArithmeticDef_64 role tb tag val (q, p)) = ∏ j, propIndicator (val j = tb (tag j)) := by
  simp only [Deduction, prod_eq_lem_438]
  refine core_arithmetic_eq_lem_7614 ⟨fun H j => ?_, fun H q a b e k => ?_⟩
  · obtain ⟨⟨q, a⟩, ha⟩ := h.coreArithmeticDef_804 j
    obtain ⟨b, hb⟩ := h.tensor_liouville_eq_lem_910 q (tag j)
    funext k
    simpa [coreArithmeticDef_64, ha, hb] using H q a b (fun k => by simp [coreArithmeticDef_64, ha, hb]) k
  · have key : ∀ a, coreArithmeticDef_64 role tb tag val (q, a, .inr k) = tb (fun k => coreArithmeticDef_64 role tb tag val (q, a, .inl k)) k := by
      intro a
      simp only [coreArithmeticDef_64]
      cases role (q, a) <;> simp [H]
    rw [key, key, funext e]

lemma tensor_liouville_eq_lem_940 {ι : Type} [Nonempty ι] (tb : (WittSubspaceNs754 → F) → Kv → F) {tag : (ι → F) → J → WittSubspaceNs754 → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, LinearRecurrenceNs152 (tag · j k)) (h2 : ∀ j k, LinearRecurrenceNs152 (val · j k)) (p : Q × N × (WittSubspaceNs754 ⊕ Kv)) :
    LinearRecurrenceNs152 fun x => coreArithmeticDef_64 role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [coreArithmeticDef_64]
  cases role (q, n) with
  | inl j => cases k with
    | inl k => exact h1 j k
    | inr k => exact h2 j k
  | inr t => exact LinearRecurrenceNs152.const _
end h_step_hyp_43814

section core_arithmetic_eq_lem_23790
variable {J coreArithmeticDef_382 WittSubspaceNs754 : Type} [Fintype J] {i d : ℕ}

abbrev tensorLiouvilleDef_22 (J : Type) (i d : ℕ) := Unit ⊕ J × (AlgClosureLoc10 i d ⊕ Fin 2)

def tensorLiouvilleDef_24 (u : AlgClosureLoc10 i d ⊕ Fin 2 → F) : ConvexMeasureNs1494 := IsProdLePred14 (fun a => u (.inl a)) * (TensorLiouvilleStruct26 (u (.inr 0)) (u (.inr 1)) : ConvexMeasureNs1494)

def core_arithmetic_eq_lem_23790 (y : (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F) : ConvexMeasureNs1494 :=
  propIndicator (y (.inr (.inl ())) = 0) * ∏ j, tensorLiouvilleDef_24 fun a => y (.inr (.inr (j, a)))

lemma combinatorics_graph_eq_lem_3938 [V : Val] (hV : ∀ j ≤ i, V.ConvexMeasureNs74 j (TensorLiouvilleStruct38 d)) :
    TensorLiouvilleNs122 (1 + card J * ((i + 1) * 1 + 1)) (core_arithmetic_eq_lem_23790 (J := J) (coreArithmeticDef_382 := coreArithmeticDef_382) (i := i) (d := d)) := by
  have core_arithmetic_eq_lem_15176 : ∀ a : (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d, LinearRecurrenceNs152 fun y : (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F => y a := LinearRecurrenceNs152.polynomialRingsDef_42
  refine (TensorLiouvilleNs122.mvpoly_poly_eq_lem (core_arithmetic_eq_lem_15176 (.inr (.inl ()))) (core_arithmetic_eq_lem_15176 (.inr (.inl ()))) (core_arithmetic_eq_lem_15176 (.inr (.inl ()))) fun a _ _ => a = 0).mul
    (card_prod_eq_lem_10 fun j => TensorLiouvilleNs122.mul ?_ ?_)
  · exact tensor_liouville_eq_lem_548 (card_prod_eq_lem_10 fun l : Fin (i + 1) => TensorLiouvilleNs122.tensor_liouville_eq_lem_910 (hV l (Nat.lt_succ_iff.1 l.2))
      fun t => core_arithmetic_eq_lem_15176 (.inr (.inr (j, .inl (l, t))))) (by simp)
  · exact TensorLiouvilleNs122.val (core_arithmetic_eq_lem_15176 (.inr (.inr (j, .inr 0)))) (core_arithmetic_eq_lem_15176 (.inr (.inr (j, .inr 1)))) (core_arithmetic_eq_lem_15176 (.inr (.inl ())))
      fun a b _ => (TensorLiouvilleStruct26 a b : ConvexMeasureNs1494)

lemma tensor_liouville_le_lem_236 {D : ℕ} (hD : 2 ^ d ≤ D) (u : AlgClosureLoc10 i d ⊕ Fin 2 → F) : norm_integral_eq_of_measurable_lem D (tensorLiouvilleDef_24 u) ≤ 2 ^ (i + 1) :=
  calc _ ≤ _ := card_le_of_matrix_lem_6
    _ ≤ (2 : ℝ) ^ (i + 1) * 1 := mul_le_mul (tensor_liouville_le_lem_262 hD _) (TensorLiouvilleNs178.coe _).abs_le_lem_2132 (convex_measure_eq_zero_lem_728 _ _) (by positivity)
    _ = _ := mul_one _

lemma tensor_liouville_le_lem_162 {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F) :
    norm_integral_eq_of_measurable_lem D (core_arithmetic_eq_lem_23790 y) ≤ 2 ^ (card J * (i + 1)) :=
  calc _ ≤ _ := card_le_of_matrix_lem_6
    _ ≤ 1 * ∏ _j : J, (2 : ℝ) ^ (i + 1) := mul_le_mul (convex_measure_le_lem_1518 _) ((abs_prod_le_lem_24 _ _).trans
        (prod_le_prod₀ (fun _ _ => convex_measure_eq_zero_lem_728 _ _) fun _ _ => tensor_liouville_le_lem_236 hD _)) (convex_measure_eq_zero_lem_728 _ _) zero_le_one
    _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]

lemma tensor_liouville_eq_lem_276 (y : (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F) : WittSubspaceNs1200 0 (i + 1) (core_arithmetic_eq_lem_23790 y) :=
  (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun _ _ => (sum_prod_eq_lem_86 _).mul (TensorLiouvilleNs178.coe _).tensor_liouville_eq_lem)

def tensorLiouvilleDef (e : coreArithmeticDef_382 ⊕ AlgClosureLoc10 i d ↪ WittSubspaceNs754) (y : (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F) (j : J) : WittSubspaceNs754 → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def mvpoly_poly_nat_deg_le_lem (e : coreArithmeticDef_382 ⊕ AlgClosureLoc10 i d ↪ WittSubspaceNs754) (β : (coreArithmeticDef_382 → F) → (AlgClosureLoc10 i d → F) → SignType) (t : WittSubspaceNs754 → F) : Fin 2 → F :=
  tensorLiouvilleDef_16 (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma tensor_liouville_exists_lem_24 (e : coreArithmeticDef_382 ⊕ AlgClosureLoc10 i d ↪ WittSubspaceNs754) (j : J) (k : WittSubspaceNs754) : LinearRecurrenceNs152 (tensorLiouvilleDef e · j k) := by
  by_cases h : ∃ a, e a = k
  · obtain ⟨a, rfl⟩ := h
    simp only [tensorLiouvilleDef, e.injective.extend_apply]
    cases a <;> exact LinearRecurrenceNs152.polynomialRingsDef_42 _
  · simp only [tensorLiouvilleDef, Function.extend_apply' _ _ _ h]
    exact LinearRecurrenceNs152.const _

omit [Fintype J] in
lemma tensor_liouville_eq_lem_208 (e : coreArithmeticDef_382 ⊕ AlgClosureLoc10 i d ↪ WittSubspaceNs754) (β : (coreArithmeticDef_382 → F) → (AlgClosureLoc10 i d → F) → SignType)
    (y : (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F) (j : J) :
    mvpoly_poly_nat_deg_le_lem e β (tensorLiouvilleDef e y j) = tensorLiouvilleDef_16 (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp only [mvpoly_poly_nat_deg_le_lem, tensorLiouvilleDef, e.injective.extend_apply, Sum.elim_inl, Sum.elim_inr]

lemma sum_eq_lem_2262 (β : (AlgClosureLoc10 i d → F) → SignType) :
    ∑ u : AlgClosureLoc10 i d ⊕ Fin 2 → F, tensorLiouvilleDef_24 u * propIndicator ((fun k => u (.inr k)) = tensorLiouvilleDef_16 (β fun a => u (.inl a))) =
      ∑ φ, IsProdLePred14 φ * (β φ : ConvexMeasureNs1494) := by
  rw [sum_eq_lem_2580]
  refine sum_congr rfl fun φ _ => ?_
  simp only [tensorLiouvilleDef_24, Sum.elim_inl, Sum.elim_inr, mul_comm _ (propIndicator _)]
  rw [sum_exists_lem_338 (tensorLiouvilleDef_16 (β φ)) fun v => IsProdLePred14 φ * (TensorLiouvilleStruct26 (v 0) (v 1) : ConvexMeasureNs1494), tensor_liouville_lt_lem_22]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (WittSubspaceNs754 → F)}

def absSumDef_26 (role : Q × N → J ⊕ (WittSubspaceNs754 → F)) (e : coreArithmeticDef_382 ⊕ AlgClosureLoc10 i d ↪ WittSubspaceNs754) (β : (coreArithmeticDef_382 → F) → (AlgClosureLoc10 i d → F) → SignType)
    (y : (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F) : Q × N × (WittSubspaceNs754 ⊕ Fin 2) → F :=
  coreArithmeticDef_64 role (mvpoly_poly_nat_deg_le_lem e β) (tensorLiouvilleDef e y) fun j k => y (.inr (.inr (j, .inr k)))

lemma sum_prod_eq_lem_168 (h : TensorLiouvilleStruct30 role) (e : coreArithmeticDef_382 ⊕ AlgClosureLoc10 i d ↪ WittSubspaceNs754) (β : (coreArithmeticDef_382 → F) → (AlgClosureLoc10 i d → F) → SignType) (x : J × coreArithmeticDef_382 → F) :
    ∑ u : tensorLiouvilleDef_22 J i d → F, core_arithmetic_eq_lem_23790 (Sum.elim x u) * ∏ q, Deduction (fun p => absSumDef_26 role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, IsProdLePred14 φ * (β (fun k => x (j, k)) φ : ConvexMeasureNs1494) := by
  simp only [absSumDef_26, prod_eq_lem_340 h, tensor_liouville_eq_lem_208, core_arithmetic_eq_lem_23790, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← prod_mul_distrib,
    ← sum_eq_lem_2262]
  rw [sum_eq_lem_2580, ← sum_prod_eq_lem_138, ← sum_eq_lem_208]
  simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, ← sum_mul]
  rw [sum_eq_lem_2162 (Q := fun a : Unit → F => a () = 0) (p := True) (fun _ _ => trivial)
    fun _ => ⟨0, rfl, fun a ha => funext fun _ => ha⟩, core_arithmetic_eq_zero_lem_910, one_mul]
end core_arithmetic_eq_lem_23790

lemma prod_le_lem_118 {T D n : ℕ} {f : BitHypercube T → ConvexMeasureNs1494} (h : ∀ g, norm_integral_eq_of_measurable_lem D (f g) ≤ 2 ^ n) : norm_integral_eq_of_measurable_lem D (∏ g, f g) ≤ 2 ^ (n * 2 ^ T) :=
  calc _ ≤ _ := abs_prod_le_lem_24 _ _
    _ ≤ ∏ _g : BitHypercube T, (2 : ℝ) ^ n := prod_le_prod₀ (fun _ _ => convex_measure_eq_zero_lem_728 _ _) fun g _ => h g
    _ = _ := by simp [← pow_mul]

lemma exp_eventually_lem_18 {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have l : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right two_pos (by omega)
  rw [e, mul_left_comm] at h
  omega

theorem pre [V : Val] {MatrixLinearNs718 : Frame} {T i c h D₁ m d k W : ℕ} {J coreArithmeticDef_382 : Type} [Fintype J] [Fintype coreArithmeticDef_382]
    {E : (coreArithmeticDef_382 → F) → ConvexMeasureNs1494} (hE : ∀ x, norm_integral_eq_of_measurable_lem D₁ (E x) ≤ 2 ^ m ∧ WittSubspaceNs1200 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ MatrixLinearNs718.D) (hV : ∀ j ≤ i, V.ConvexMeasureNs74 j (TensorLiouvilleStruct38 d)) (h3 : card coreArithmeticDef_382 + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : MatrixLinearNs718.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + MatrixLinearNs718.s ≤ h) :
    CoreArithmeticNs228 MatrixLinearNs718 i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (prodDef_24 (T := T) (J := J) E)
      (prodDef_78 (Q := Fin W) (J := Fin (2 ^ (2 * k))) (WittSubspaceNs754 := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => sum_prop_lem_32 h0 (hE x).1 (hE x).2 h1
  obtain ⟨e⟩ : Nonempty (coreArithmeticDef_382 ⊕ AlgClosureLoc10 i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨r1, r2⟩ := exp_eventually_lem_18 (k := k) (by omega) h4
  obtain ⟨role, hr⟩ := tensor_liouville_prop_lem_182 (J := J) (coreArithmeticDef_830 := Fin (k - 2) → F) (Q := Fin W) (N := Fin (2 ^ (2 * k)))
    (n := 2 ^ (2 * k - 1)) (by simpa using r1) (by simpa using r2)
  have hik : i + 2 ≤ k := by nlinarith [Nat.zero_le (i * d), Nat.zero_le (card coreArithmeticDef_382)]
  have hA : card (tensorLiouvilleDef_22 J i d) ≤ card J * k + 1 := by
    have : card J * ((i + 1) * (d + 1) + 2) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    omega
  have hn : ∀ x : BitHypercube T → (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (∏ g, core_arithmetic_eq_lem_23790 (x g)) ≤ 2 ^ (card J * k * 2 ^ T) :=
    fun x => prod_le_lem_118 fun g => (tensor_liouville_le_lem_162 h2 _).trans
      (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (by omega)))
  have he : ∀ x : BitHypercube T → (J × coreArithmeticDef_382) ⊕ tensorLiouvilleDef_22 J i d → F, WittSubspaceNs1200 0 (i + 1) (∏ g, core_arithmetic_eq_lem_23790 (x g)) :=
    fun x => WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun g _ => tensor_liouville_eq_lem_276 _
  have hs : ∀ x : BitHypercube T → Fin W × Fin (2 ^ (2 * k)) × (Fin (k - 2) ⊕ Fin 2) → F, TensorLiouvilleNs178 (prodDef_78 x) :=
    fun x => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun g => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun q => TensorLiouvilleNs178.propIndicator _
  refine ⟨tensorLiouvilleDef_22 J i d, inferInstance, fun x => ∏ g, core_arithmetic_eq_lem_23790 (x g), absSumDef_26 role e β, hA, ?_, fun x => ⟨hn x, he x⟩,
    tensor_liouville_eq_lem_940 _ (tensor_liouville_exists_lem_24 e) fun j t => LinearRecurrenceNs152.polynomialRingsDef_42 _, fun h' => ?_⟩
  · refine (CoreArithmeticNs1730.core_arithmetic_eq_lem_236 (combinatorics_graph_eq_lem_3938 hV)).mono ?_ le_rfl fun _ _ => rfl
    have : card J * ((i + 1) * 1 + 1) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    show _ ≤ 10 * (card J * k + 1)
    omega
  refine CoreArithmeticNs1732.poly_eq_of_mvpoly_lem_20 (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_)
    (fun z _ _ => WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun u _ => (he _).mul (hs _).tensor_liouville_eq_lem) (fun z _ _ => ?_) hc
  · simp only [prodDef_78, ← prod_mul_distrib]
    rw [sum_prod_eq_lem_138 fun g u => core_arithmetic_eq_lem_23790 (Sum.elim (z g) u) * ∏ q, Deduction fun p => absSumDef_26 role e β (Sum.elim (z g) u) (q, p)]
    simp only [sum_prod_eq_lem_168 hr]
    exact TensorLiouvilleNs192.sum_prod_mem_of_mvpoly_poly_lem fun g _ => TensorLiouvilleNs192.sum_prod_mem_of_mvpoly_poly_lem fun j _ => hβ _
  · have hu : (card (BitHypercube T → tensorLiouvilleDef_22 J i d → F) : ℝ) ≤ 2 ^ ((card J * k + 1) * 2 ^ T) := by
      have : card (BitHypercube T → tensorLiouvilleDef_22 J i d → F) = 2 ^ (card (tensorLiouvilleDef_22 J i d) * 2 ^ T) := by
        simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
      rw [this]
      exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hA)
    calc _ ≤ _ := sum_prod_le_lem_34 _ _
      _ ≤ ∑ _u : BitHypercube T → tensorLiouvilleDef_22 J i d → F, (2 : ℝ) ^ (card J * k * 2 ^ T) * 1 := sum_le_sum fun u _ =>
          card_le_of_matrix_lem_6.trans (mul_le_mul (hn _) (hs _).abs_le_lem_2132 (convex_measure_eq_zero_lem_728 _ _) (by positivity))
      _ ≤ 2 ^ ((card J * k + 1) * 2 ^ T) * 2 ^ (card J * k * 2 ^ T) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
          gcongr
      _ ≤ _ := by
          rw [← pow_add, ← add_mul]
          exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (by omega))

end
end PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs100
