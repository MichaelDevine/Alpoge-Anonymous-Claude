module
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2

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
  let e := Fintype.equivFin J
  refine ⟨card J / m + 1, fun j => ⟨(e j : ℕ) / m, Nat.lt_succ_of_le (Nat.div_le_div_right (e j).2.le)⟩,
    ?_, fun i => ?_⟩
  · rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine (Fintype.card_le_of_injective (fun j => (⟨(e j.1 : ℕ) % m, Nat.mod_lt _ hm⟩ : Fin m)) ?_).trans
    (Fintype.card_fin m).le
  rintro ⟨j, hj⟩ ⟨k, hk⟩ h
  have h1 : (e j : ℕ) / m = (e k : ℕ) / m := by simpa using congrArg Fin.val (hj.trans hk.symm)
  have h2 : (e j : ℕ) % m = (e k : ℕ) % m := by simpa using congrArg Fin.val h
  exact Subtype.ext (e.injective (Fin.ext (by
    rw [← Nat.div_add_mod (e j : ℕ) m, ← Nat.div_add_mod (e k : ℕ) m, h1, h2])))

lemma tensor_liouville_eq_lem_132 [Val] [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] (matrix_eq_zero_lem_168 : card J ≤ s)
    (h1 : card K1 = b) (h2 : card K2 = b + 2) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    (G : (K1 → F) → K2 → F) (ha : ∀ j k, LinearRecurrenceNs152 (a · j k)) (ho : ∀ j k, LinearRecurrenceNs152 (o · j k)) :
    TensorLiouvilleNs122 (IsTensorLiouvilleExistsPred52 s b) fun x => propIndicator (∀ j, o x j = G (a x j)) := by
  obtain ⟨n, grp, hn, hg⟩ := convex_measure_mem_of_tendsto_log_lem J (m := 2 ^ b) (by positivity)
  have hi : ∀ i : Fin n, TensorLiouvilleNs122 (1000 * 2 ^ (b + 1) * (b + (b + 2) + 1) * (b + 1 + 1) ^ 2)
      fun x => propIndicator (∀ j : {j // grp j = i}, o x j = G (a x j)) := fun i => by
    have hσ : card {j // grp j = i} + 2 ^ card K1 ≤ 2 ^ (b + 1) := by
      rw [h1, pow_succ]; have := hg i; omega
    refine tensor_liouville_eq_lem_548 (core_arithmetic_eq_lem_21078 hσ (a := fun x j => a x j) (o := fun x j => o x j) (g := fun _ => G)
      (fun j k => ha j k) (fun j k => ho j k)
      fun j k => ⟨Classical.arbitrary ι, fun _ => G j k, fun _ => rfl⟩) ?_
    rw [h1, h2]; gcongr; rw [pow_succ]; have := hg i; omega
  refine TensorLiouvilleNs122.mono (card_eq_lem_458 hi) ?_ fun x => ?_
  · have e1 : n * 2 ^ (b + 1) ≤ 2 * (s + 2 ^ b) := by rw [pow_succ]; nlinarith
    have e2 : (b + (b + 2) + 1) * (b + 1 + 1) ^ 2 ≤ 12 * (b + 1) ^ 3 := by
      nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2), Nat.zero_le b]
    calc Fintype.card (Fin n) * (1000 * 2 ^ (b + 1) * (b + (b + 2) + 1) * (b + 1 + 1) ^ 2)
        = 1000 * (n * 2 ^ (b + 1)) * ((b + (b + 2) + 1) * (b + 1 + 1) ^ 2) := by
          rw [Fintype.card_fin]; ring
      _ ≤ 1000 * (2 * (s + 2 ^ b)) * (12 * (b + 1) ^ 3) := by gcongr
      _ = IsTensorLiouvilleExistsPred52 s b := by unfold IsTensorLiouvilleExistsPred52; ring
  · congr 1; exact propext ⟨fun h j => h _ ⟨j, rfl⟩, fun h i j => h j⟩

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
  · simp only [injDef_146, tensorLiouvilleDef_112, tensorLiouvilleDef_122, CoreArithmeticNs638.ev, Sum.elim_inr, Sum.elim_inl]
    rw [Function.leftInverse_invFun hn c.1, h.core_arithmetic_eq_lem_8688]

lemma tensor_liouville_eq_lem_452 [Nonempty ι] (nm : V.IsPolynomialRingsExistsPred124 → N → F) (f : @CoreArithmeticNs638 V) (arg : @ArtinGaloisNs1916 V → ι) (k) :
    LinearRecurrenceNs152 fun x : ι → F => tensorLiouvilleDef_122 nm f (fun t => x (arg t)) k := by
  rcases f with s | c
  · exact ⟨Classical.arbitrary ι, fun _ => 0, fun _ => rfl⟩
  rcases k with n | k
  · exact ⟨Classical.arbitrary ι, fun _ => nm c.1 n, fun _ => rfl⟩
  · exact ⟨arg (.inr k), c.2.2 k, fun _ => rfl⟩

lemma tensor_liouville_eq_lem_474 (h : W.CoreArithmeticClosureNs V dec enc) (f : @CoreArithmeticNs638 V) (arg : @ArtinGaloisNs1916 V → ι) (o : K → ι) :
    @TensorLiouvilleNs122 W ι 10 fun x => injDef_146 dec f (fun t => x (arg t)) fun k => x (o k) := by
  let _ : Val := W
  have : Nonempty ι := ⟨arg (.inl 0)⟩
  have hl : ∀ t, LinearRecurrenceNs152 fun x : ι → F => x (arg t) := fun t => ⟨arg t, id, fun _ => rfl⟩
  rcases f with s | c
  · refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 (TensorLiouvilleNs122.val (hl (.inl 0)) (hl (.inl 1)) (hl (.inl 2))
      (fun a b c => ((s ![a, b, c] : SignType) : ConvexMeasureNs1494)) fun a b c => ⟨_, rfl⟩) fun x => ?_) (by norm_num)
    simp only [injDef_146, Sum.elim_inl]
    congr 2; funext t; fin_cases t <;> rfl
  · exact tensor_liouville_eq_lem_526 ι 1 _ _ ⟨arg (.inl 0), c.2.1, fun _ => rfl⟩
      (TensorLiouvilleNs122.tensor_liouville_eq_lem_910 (h.convex_measure_prop_lem_1812 c.1) (g := fun x k => x (o k)) fun k => ⟨o k, id, fun _ => rfl⟩)

lemma prod_eq_of_inj_lem_2 [Fintype K] [Fintype N] [Nonempty V.IsPolynomialRingsExistsPred124] (h : W.CoreArithmeticClosureNs V dec enc) {nm : V.IsPolynomialRingsExistsPred124 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {C : Type} [Fintype C] (hC : card C ≤ s)
    (arg : C → @ArtinGaloisNs1916 V → ι) (rel : C → @CoreArithmeticNs638 V) :
    @TensorLiouvilleNs122 W ι (s * (b + 12) + IsTensorLiouvilleExistsPred52 s b) fun x => ∏ c, @CoreArithmeticNs638.ev V (rel c) fun t => x (arg c t) := by
  let _ : Val := W
  rcases isEmpty_or_nonempty C with val_fld_5594 | ⟨⟨c0⟩⟩
  · exact tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun x => by simp
  have : Nonempty ι := ⟨arg c0 (.inl 0)⟩
  have hL := tensor_liouville_eq_lem_132 (ι := ι ⊕ C × K) (J := C) (K1 := N ⊕ Fin V.a) (K2 := K) hC
    (by rw [Fintype.card_sum, Fintype.card_fin, h1]) h2
    (a := fun y c k => tensorLiouvilleDef_122 nm (rel c) (fun t => y (.inl (arg c t))) k) (o := fun y c k => y (.inr (c, k)))
    (tensorLiouvilleDef_112 nm enc) (fun c k => tensor_liouville_eq_lem_452 nm (rel c) (fun t => Sum.inl (arg c t)) k)
    fun c k => ⟨.inr (c, k), id, fun _ => rfl⟩
  have hP := tensor_liouville_prop_of_card_sum_lem (B := C × K) (TensorLiouvilleNs122.sum_prod_eq_lem_80 (J := Option C) (s := fun j => Option.elim j (IsTensorLiouvilleExistsPred52 s b) fun _ => 10)
    (Φ := fun j y => Option.elim j (propIndicator (∀ c, (fun k => y (.inr (c, k))) =
        tensorLiouvilleDef_112 nm enc fun k => tensorLiouvilleDef_122 nm (rel c) (fun t => y (.inl (arg c t))) k))
      fun c => injDef_146 dec (rel c) (fun t => y (.inl (arg c t))) fun k => y (.inr (c, k)))
    fun j => by
      cases j with
      | none => exact hL
      | some c => exact tensor_liouville_eq_lem_474 h (rel c) (fun t => Sum.inl (arg c t)) fun k => Sum.inr (c, k))
  refine TensorLiouvilleNs122.mono hP ?_ fun x => ?_
  · simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_prod, h2]
    nlinarith
  · let sumDef_200 : C × K → F := fun p => tensorLiouvilleDef_112 nm enc (tensorLiouvilleDef_122 nm (rel p.1) fun t => x (arg p.1 t)) p.2
    simp only [Fintype.prod_option, Option.elim, Sum.elim_inl, Sum.elim_inr]
    calc _ = ∑ y : C × K → F, propIndicator (y = sumDef_200) *
          ∏ c, injDef_146 dec (rel c) (fun t => x (arg c t)) fun k => y (c, k) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          congr 1; apply core_arithmetic_eq_lem_7614; constructor
          · intro hy; funext ⟨c, k⟩; exact congrFun (hy c) k
          · rintro rfl c; rfl
      _ = _ := by rw [sum_exists_lem_338]; exact Finset.prod_congr rfl fun c _ => tensor_liouville_eq_of_inj_lem_4 h hn _ _

lemma tensor_liouville_prop_of_inj_lem_2 [Fintype K] [Fintype N] [Nonempty V.IsPolynomialRingsExistsPred124] (h : W.CoreArithmeticClosureNs V dec enc) {nm : V.IsPolynomialRingsExistsPred124 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494}
    (H : @TensorLiouvilleNs180 V _ _ s Θ) : @TensorLiouvilleNs180 W _ _ (s * (b + 13) + IsTensorLiouvilleExistsPred52 s b) Θ := by
  let _ : Val := W
  obtain ⟨A, ArtinGaloisNs2926, _, _, arg, rel, hA, h_le_hyp_2696, hΘ⟩ := H
  exact tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 (B := A) (prod_eq_lem_326 (prod_eq_of_inj_lem_2 h hn h1 h2 h_le_hyp_2696 arg rel))) (by nlinarith) hΘ

lemma disjoint_exists_lem_48 [Nonempty V.IsPolynomialRingsExistsPred124] (h : card V.IsPolynomialRingsExistsPred124 * 2 ^ V.a ≤ 2 ^ b) :
    V.a ≤ b ∧ ∃ nm : V.IsPolynomialRingsExistsPred124 → Fin (b - V.a) → F, nm.Injective := by
  have ha : V.a ≤ b := (Nat.pow_le_pow_iff_right (by norm_num)).mp
    ((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans h)
  refine ⟨ha, ?_⟩
  have hc : card V.IsPolynomialRingsExistsPred124 ≤ card (Fin (b - V.a) → F) := by
    rw [show 2 ^ b = 2 ^ (b - V.a) * 2 ^ V.a by rw [← pow_add, Nat.sub_add_cancel ha]] at h
    simpa [Fintype.card_fun] using Nat.le_of_mul_le_mul_right h (by positivity)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨e, e.injective⟩

theorem CoreArithmeticNs1730.tensor_liouville_prop_lem_32 [Fintype K] (h : W.CoreArithmeticClosureNs V dec enc) (h1 : card V.IsPolynomialRingsExistsPred124 * 2 ^ V.a ≤ 2 ^ b)
    (h2 : card K = b + 2) {α : ℕ} {I : Type} {Φ : I → (BitHypercube T → ι → F) → ConvexMeasureNs1494} (H : @CoreArithmeticNs1730 V _ _ _ s α Φ) :
    @CoreArithmeticNs1730 W _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  let _ : Val := W
  obtain ⟨D, _, Θ, d, hD, H', hΦ⟩ := H
  refine ⟨D, ‹_›, Θ, d, hD, ?_, hΦ⟩
  rcases isEmpty_or_nonempty V.IsPolynomialRingsExistsPred124 with hT | hT
  · refine tensor_liouville_eq_lem_310 (TensorLiouvilleNs180.lift' (V := V) (V' := W) (fun t => isEmptyElim t) H') ?_ fun _ => rfl
    have : s ≤ (s + 2 ^ b) * (b + 1) ^ 3 := (Nat.le_add_right s _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    rw [mul_assoc]; exact this.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  obtain ⟨ha, nm, hn⟩ := disjoint_exists_lem_48 h1
  refine tensor_liouville_eq_lem_310 (tensor_liouville_prop_of_inj_lem_2 h hn (by rw [Fintype.card_fin, Nat.sub_add_cancel ha]) h2 H') ?_ fun _ => rfl
  have e1 : b + 1 ≤ (b + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have e2 : s * (b + 13) ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
  calc s * (b + 13) + IsTensorLiouvilleExistsPred52 s b ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) + IsTensorLiouvilleExistsPred52 s b := by gcongr
    _ = 24013 * ((s + 2 ^ b) * (b + 1) ^ 3) := by unfold IsTensorLiouvilleExistsPred52; ring
    _ ≤ 10 ^ 5 * ((s + 2 ^ b) * (b + 1) ^ 3) := by gcongr; norm_num
    _ = _ := by ring
end

def IsAbsEqZeroPred32 (b D : ℕ) (p : SignType × ℤ) : Fin (b + 2) → F :=
  Fin.cons (if p.1 = 0 then 0 else 1) (Fin.cons (if p.1 = 1 then 0 else 1) (normDef_18 b (p.2 + D).toNat))

lemma tensor_liouville_eq_zero_of_abs_lem {D : ℕ} (hD : 2 * D < 2 ^ b) {p : SignType × ℤ} (hp : |p.2| ≤ D) :
    ((if IsAbsEqZeroPred32 b D p 0 = 0 then 0 else if IsAbsEqZeroPred32 b D p 1 = 0 then 1 else -1 : SignType),
      (matrixDef_726 (fun k : Fin b => IsAbsEqZeroPred32 b D p k.succ.succ) : ℤ) - D) = p := by
  obtain ⟨σ, h⟩ := p
  have hk : (fun k : Fin b => IsAbsEqZeroPred32 b D (σ, h) k.succ.succ) = normDef_18 b (h + D).toNat := by
    funext k; simp [IsAbsEqZeroPred32]
  have h1 := abs_le.mp hp
  have hlt : (h + D).toNat < 2 ^ b := by omega
  rw [hk, abs_le_lem_134 hlt]
  refine Prod.ext ?_ ?_
  · cases σ <;> simp [IsAbsEqZeroPred32]
  · simp only; omega

end
end PlacedTensorLiouville.PlaquetteModels
