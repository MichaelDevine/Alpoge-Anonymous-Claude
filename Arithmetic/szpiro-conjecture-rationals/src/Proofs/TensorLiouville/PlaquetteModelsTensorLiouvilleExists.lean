module

public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {ι : Type} {s b T : ℕ}

def IsTensorLiouvilleExistsPred52 (s b : ℕ) : ℕ := 24000 * (s + 2 ^ b) * (b + 1) ^ 3

lemma convex_measure_mem_of_tendsto_log_lem (J : Type) [Fintype J] {m : ℕ} (hm : 0 < m) :
    ∃ (n : ℕ) (grp : J → Fin n), n * m ≤ card J + m ∧ ∀ i, card {j // grp j = i} ≤ m := by
  have hn : card J ≤ (card J / m + 1) * m := by
    rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hm).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin (card J / m + 1) × Fin m) (by simpa)
  refine ⟨_, fun j => (e j).1, ?_, fun i => ?_⟩
  · have := Nat.div_mul_le_self (card J) m
    rw [add_mul, one_mul]; omega
  · have inj : Function.Injective fun j : {j // (e j).1 = i} => (e j.1).2 := fun j j' h =>
      Subtype.ext (e.injective (Prod.ext (j.2.trans j'.2.symm) h))
    simpa using Fintype.card_le_of_injective _ inj

lemma tensor_liouville_eq_lem_132 [Val] [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] (matrix_eq_zero_lem_168 : card J ≤ s)
    (h1 : card K1 = b) (h2 : card K2 = b + 2) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    (G : (K1 → F) → K2 → F) (ha : ∀ j k, LinearRecurrenceNs152 (a · j k)) (ho : ∀ j k, LinearRecurrenceNs152 (o · j k)) :
    TensorLiouvilleNs122 (IsTensorLiouvilleExistsPred52 s b) fun x => propIndicator (∀ j, o x j = G (a x j)) := by
  obtain ⟨n, grp, hn, hg⟩ := convex_measure_mem_of_tendsto_log_lem J (m := 2 ^ b) (by positivity)
  have one : ∀ i : Fin n, TensorLiouvilleNs122 (24000 * 2 ^ b * (b + 1) ^ 3) fun x =>
      propIndicator (∀ j : {j // grp j = i}, o x j.1 = G (a x j.1)) := fun i => by
    have hi := hg i
    refine tensor_liouville_eq_lem_548 (core_arithmetic_eq_lem_21078 (J := {j // grp j = i}) (σ := b + 1) (g := fun _ => G)
      (a := fun x j => a x j.1) (o := fun x j => o x j.1)
      (by rw [h1, pow_succ]; omega) (fun j => ha j.1) (fun j => ho j.1) fun _ _ => LinearRecurrenceNs152.const _) ?_
    rw [h1, h2]
    calc _ ≤ 1000 * (2 * 2 ^ b) * (3 * (b + 1)) * (2 * (b + 1)) ^ 2 := by gcongr <;> omega
      _ = _ := by ring
  refine (card_eq_lem_458 one).mono ?_ fun x => core_arithmetic_eq_lem_7614 ⟨fun H j => H _ ⟨j, rfl⟩, fun H _ j => H j.1⟩
  rw [Fintype.card_fin, IsTensorLiouvilleExistsPred52]
  calc _ = 24000 * (n * 2 ^ b) * (b + 1) ^ 3 := by ring
    _ ≤ _ := by gcongr; omega

structure Val.CoreArithmeticClosureNs (W V : Val) {K : Type} (dec : (K → F) → SignType × ℤ) (enc : SignType × ℤ → K → F) : Prop where
  convex_measure_prop_lem_1812 : ∀ t, W.ConvexMeasureNs74 (V.var t) dec
  core_arithmetic_eq_lem_8688 : ∀ t v, dec (enc (V.φ t v)) = V.φ t v

section
variable {V W : Val} {K N : Type} {dec : (K → F) → SignType × ℤ} {enc : SignType × ℤ → K → F}

def tensorLiouvilleDef_122 (nm : V.IsPolynomialRingsExistsPred124 → N → F) (f : @CoreArithmeticNs638 V) (v : @ArtinGaloisNs1916 V → F) : N ⊕ Fin V.a → F :=
  f.elim (fun _ => 0) fun c => Sum.elim (nm c.1) fun k => c.2.2 k (v (.inr k))

def tensorLiouvilleDef_112 [Nonempty V.IsPolynomialRingsExistsPred124] (nm : V.IsPolynomialRingsExistsPred124 → N → F) (enc : SignType × ℤ → K → F) (tag : N ⊕ Fin V.a → F) : K → F :=
  enc (V.φ (Function.invFun nm fun k => tag (.inl k)) fun k => tag (.inr k))

def injDef_146 (dec : (K → F) → SignType × ℤ) (f : @CoreArithmeticNs638 V) (v : @ArtinGaloisNs1916 V → F) (o : K → F) : ConvexMeasureNs1494 :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (dec o) else 1

lemma tensor_liouville_eq_of_inj_lem_4 [Nonempty V.IsPolynomialRingsExistsPred124] (h : W.CoreArithmeticClosureNs V dec enc) {nm : V.IsPolynomialRingsExistsPred124 → N → F} (hn : nm.Injective)
    (f : @CoreArithmeticNs638 V) (v : @ArtinGaloisNs1916 V → F) : injDef_146 dec f v (tensorLiouvilleDef_112 nm enc (tensorLiouvilleDef_122 nm f v)) = @CoreArithmeticNs638.ev V f v := by
  rcases f with s | c
  · rfl
  · simp only [injDef_146, tensorLiouvilleDef_112, tensorLiouvilleDef_122, CoreArithmeticNs638.ev, Sum.elim_inr, Sum.elim_inl, h.core_arithmetic_eq_lem_8688]
    rw [Function.leftInverse_invFun hn c.1]

lemma tensor_liouville_eq_lem_452 [Nonempty ι] (nm : V.IsPolynomialRingsExistsPred124 → N → F) (f : @CoreArithmeticNs638 V) (arg : @ArtinGaloisNs1916 V → ι) (k) :
    LinearRecurrenceNs152 fun x : ι → F => tensorLiouvilleDef_122 nm f (fun t => x (arg t)) k := by
  rcases f with s | c
  · exact LinearRecurrenceNs152.const _
  · rcases k with k | k
    exacts [LinearRecurrenceNs152.const _, (LinearRecurrenceNs152.polynomialRingsDef_42 _).map (c.2.2 k)]

lemma tensor_liouville_eq_lem_474 (h : W.CoreArithmeticClosureNs V dec enc) (f : @CoreArithmeticNs638 V) (arg : @ArtinGaloisNs1916 V → ι) (o : K → ι) :
    @TensorLiouvilleNs122 W ι 10 fun x => injDef_146 dec f (fun t => x (arg t)) fun k => x (o k) := by
  have : Nonempty ι := ⟨arg (.inl 0)⟩
  rcases f with s | c
  · refine (TensorLiouvilleNs122.val (LinearRecurrenceNs152.polynomialRingsDef_42 (arg (.inl 0))) (LinearRecurrenceNs152.polynomialRingsDef_42 (arg (.inl 1))) (LinearRecurrenceNs152.polynomialRingsDef_42 (arg (.inl 2)))
      fun p q r => (s ![p, q, r] : SignType)).mono (by omega) fun x => ?_
    simp only [injDef_146, Sum.elim_inl]
    congr 2; funext t; fin_cases t <;> rfl
  · exact tensor_liouville_eq_lem_526 _ 1 _ _ ((LinearRecurrenceNs152.polynomialRingsDef_42 (arg (.inl 0))).map c.2.1) (TensorLiouvilleNs122.tensor_liouville_eq_lem_910 (h.convex_measure_prop_lem_1812 c.1) fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (o k))

lemma prod_eq_of_inj_lem_2 [Fintype K] [Fintype N] [Nonempty V.IsPolynomialRingsExistsPred124] (h : W.CoreArithmeticClosureNs V dec enc) {nm : V.IsPolynomialRingsExistsPred124 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {C : Type} [Fintype C] (hC : card C ≤ s)
    (arg : C → @ArtinGaloisNs1916 V → ι) (rel : C → @CoreArithmeticNs638 V) :
    @TensorLiouvilleNs122 W ι (s * (b + 12) + IsTensorLiouvilleExistsPred52 s b) fun x => ∏ c, @CoreArithmeticNs638.ev V (rel c) fun t => x (arg c t) := by
  rcases isEmpty_or_nonempty C with _ | ⟨⟨c₀⟩⟩
  · exact tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun x => by simp
  have : Nonempty ι := ⟨arg c₀ (.inl 0)⟩
  have tensor_liouville_prop_lem_132 := @tensor_liouville_eq_lem_132 (ι ⊕ C × K) s b W _ C (N ⊕ Fin V.a) K _ _ _ hC (by simpa using h1) h2
    (fun x c => tensorLiouvilleDef_122 nm (rel c) fun t => x (.inl (arg c t))) (fun x c k => x (.inr (c, k))) (tensorLiouvilleDef_112 nm enc)
    (fun c => tensor_liouville_eq_lem_452 (ι := ι ⊕ C × K) nm (rel c) fun t => .inl (arg c t)) fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have read := card_prod_eq_lem_10 fun c => tensor_liouville_eq_lem_474 (ι := ι ⊕ C × K) h (rel c) (fun t => .inl (arg c t)) fun k => .inr (c, k)
  refine (tensor_liouville_prop_of_card_sum_lem (tensor_liouville_prop_lem_132.mul read)).mono ?_ fun x => ?_
  · rw [Fintype.card_prod, h2]
    calc _ = card C * (b + 12) + IsTensorLiouvilleExistsPred52 s b := by ring
      _ ≤ _ := by gcongr
  · simp only [Sum.elim_inl, Sum.elim_inr]
    let code : C × K → F := fun p => tensorLiouvilleDef_112 nm enc (tensorLiouvilleDef_122 nm (rel p.1) fun t => x (arg p.1 t)) p.2
    have h_step_hyp_39246 : ∀ u : C × K → F, (∀ c, (fun k => u (c, k)) =
        tensorLiouvilleDef_112 nm enc (tensorLiouvilleDef_122 nm (rel c) fun t => x (arg c t))) ↔ u = code := fun u => by
      simp only [funext_iff, Prod.forall, code]
    simp only [h_step_hyp_39246]
    rw [sum_exists_lem_338 code fun u => ∏ c, injDef_146 dec (rel c) (fun t => x (arg c t)) fun k => u (c, k)]
    exact prod_congr rfl fun c _ => tensor_liouville_eq_of_inj_lem_4 h hn _ _

lemma tensor_liouville_prop_of_inj_lem_2 [Fintype K] [Fintype N] [Nonempty V.IsPolynomialRingsExistsPred124] (h : W.CoreArithmeticClosureNs V dec enc) {nm : V.IsPolynomialRingsExistsPred124 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494}
    (H : @TensorLiouvilleNs180 V _ _ s Θ) : @TensorLiouvilleNs180 W _ _ (s * (b + 13) + IsTensorLiouvilleExistsPred52 s b) Θ := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := H
  refine tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 (prod_eq_lem_326 (prod_eq_of_inj_lem_2 h hn h1 h2 hC arg rel))) ?_ fun x => e x
  rw [show s * (b + 13) = s + s * (b + 12) by ring]; omega

lemma disjoint_exists_lem_48 [Nonempty V.IsPolynomialRingsExistsPred124] (h : card V.IsPolynomialRingsExistsPred124 * 2 ^ V.a ≤ 2 ^ b) :
    V.a ≤ b ∧ ∃ nm : V.IsPolynomialRingsExistsPred124 → Fin (b - V.a) → F, nm.Injective := by
  have hp : 0 < card V.IsPolynomialRingsExistsPred124 := Fintype.card_pos
  have ha : V.a ≤ b := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ hp).trans h)
  have hc : card V.IsPolynomialRingsExistsPred124 ≤ 2 ^ (b - V.a) := by
    refine Nat.le_of_mul_le_mul_right (h.trans_eq ?_) (by positivity : 0 < 2 ^ V.a)
    rw [← pow_add, Nat.sub_add_cancel ha]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := V.IsPolynomialRingsExistsPred124) (β := Fin (b - V.a) → F) (by simpa using hc)
  exact ⟨ha, e, e.injective⟩

theorem CoreArithmeticNs1730.tensor_liouville_prop_lem_32 [Fintype K] (h : W.CoreArithmeticClosureNs V dec enc) (h1 : card V.IsPolynomialRingsExistsPred124 * 2 ^ V.a ≤ 2 ^ b)
    (h2 : card K = b + 2) {α : ℕ} {I : Type} {Φ : I → (BitHypercube T → ι → F) → ConvexMeasureNs1494} (H : @CoreArithmeticNs1730 V _ _ _ s α Φ) :
    @CoreArithmeticNs1730 W _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, e⟩ := H
  refine ⟨D, _, Θ, d, hD, ?_, e⟩
  have size : s * (b + 13) + IsTensorLiouvilleExistsPred52 s b ≤ 10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3 := by
    have hb : b + 1 ≤ (b + 1) ^ 3 := Nat.le_self_pow (by omega) _
    have : s * (b + 13) ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    rw [IsTensorLiouvilleExistsPred52]; nlinarith [Nat.zero_le ((s + 2 ^ b) * (b + 1) ^ 3)]
  rcases isEmpty_or_nonempty V.IsPolynomialRingsExistsPred124 with hE | _
  · refine tensor_liouville_eq_lem_310 (TensorLiouvilleNs180.lift' (V := V) (V' := W) (fun t => hE.elim t) hΘ) (le_trans ?_ size) fun _ => rfl
    nlinarith [Nat.zero_le (IsTensorLiouvilleExistsPred52 s b), Nat.zero_le (s * b)]
  · obtain ⟨ha, nm, hn⟩ := disjoint_exists_lem_48 h1
    exact tensor_liouville_eq_lem_310 (tensor_liouville_prop_of_inj_lem_2 h hn (by simp; omega) h2 hΘ) size fun _ => rfl
end

def IsAbsEqZeroPred32 (b D : ℕ) (p : SignType × ℤ) : Fin (b + 2) → F :=
  Fin.cons (if p.1 = 0 then 0 else 1) (Fin.cons (if p.1 = 1 then 0 else 1) (normDef_18 b (p.2 + D).toNat))

lemma tensor_liouville_eq_zero_of_abs_lem {D : ℕ} (hD : 2 * D < 2 ^ b) {p : SignType × ℤ} (hp : |p.2| ≤ D) :
    ((if IsAbsEqZeroPred32 b D p 0 = 0 then 0 else if IsAbsEqZeroPred32 b D p 1 = 0 then 1 else -1 : SignType),
      (matrixDef_726 (fun k : Fin b => IsAbsEqZeroPred32 b D p k.succ.succ) : ℤ) - D) = p := by
  obtain ⟨σ, h⟩ := p
  have hh := abs_le.1 hp
  have e1 : IsAbsEqZeroPred32 b D (σ, h) 1 = if σ = 1 then 0 else 1 := rfl
  refine Prod.ext ?_ ?_
  · rw [e1]; rcases σ with _ | _ | _ <;> simp [IsAbsEqZeroPred32]
  · simp only [IsAbsEqZeroPred32, Fin.cons_succ]
    rw [abs_le_lem_134 (by simp only at hh; omega)]
    simp only at hh; omega

end
end PlacedTensorLiouville.PlaquetteModels
