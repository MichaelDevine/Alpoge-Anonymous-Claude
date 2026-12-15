module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs586CoreArithmetic924
public import Proofs.CoreArithmetic.CoreArithmeticNs586CoreArithmeticEqPart3

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {WittSubspaceNs754 Kv : Type} {η : ℕ}

abbrev MatrixLinearNs2282 (η : ℕ) := BitHypercube η × BitHypercube η
abbrev PolynomialRingsNs1906 (η : ℕ) := BitHypercube η × F × BitHypercube η
lemma core_arithmetic_eq_lem_25276 : card (MatrixLinearNs2282 η) = 2 ^ (2 * η) := by
  simp [two_mul, pow_add]
lemma card_zmod_eq_lem_16 : card (PolynomialRingsNs1906 η) = 2 * 2 ^ (2 * η) := by
  simp [two_mul, pow_add]; ring
def artinGaloisDef_450 (c : MatrixLinearNs2282 η → Bool ⊕ WittSubspaceNs754 → F) (m : MatrixLinearNs2282 η → BitHypercube η) (i : MatrixLinearNs2282 η) : PolynomialRingsNs1906 η := (i.1, coreArithmeticDef_256 c i, m i)
def matrix_linear_prop_of_val_lem_8 (c : MatrixLinearNs2282 η → Bool ⊕ WittSubspaceNs754 → F) (m : MatrixLinearNs2282 η → BitHypercube η) : PolynomialRingsNs1906 η → Option (Bool × Fin η) → F :=
  matrix_linear_eq_lem_120 (ConvexMeasureNs1594 c) (artinGaloisDef_450 c m) fun i => coreArithmeticDef_1540 (IsCoreArithmeticEqPred1324 i.2 (lead c Prod.fst i))

lemma core_arithmetic_eq_lem_18408 {c : MatrixLinearNs2282 η → Bool ⊕ WittSubspaceNs754 → F} {m : MatrixLinearNs2282 η → BitHypercube η} (h : WittSubspaceNs1054 c Prod.fst m) (i j : MatrixLinearNs2282 η) (a : ConvexMeasureNs1594 c i)
    (b : ConvexMeasureNs1594 c j) (e : artinGaloisDef_450 c m i = artinGaloisDef_450 c m j) : i = j := by
  simp only [artinGaloisDef_450, Prod.mk.injEq] at e
  exact h i j a b e.1 e.2.1 e.2.2

lemma core_arithmetic_eq_zero_lem_372 {V : Type} [Zero V] {c : MatrixLinearNs2282 η → Bool ⊕ WittSubspaceNs754 → F} {m : MatrixLinearNs2282 η → BitHypercube η} (h : convexMeasureDef_100 c)
    (hm : ∀ i, ConvexMeasureNs1594 c i → m (submoduleDef_14 c i) = m i) (hn : WittSubspaceNs1054 c Prod.fst m) (v : MatrixLinearNs2282 η → V) (u : PolynomialRingsNs1906 η → V) :
    ((∀ s, matrix_linear_prop_of_val_lem_8 c m s none ≠ 1 → u s = 0) ∧
      (∀ μ : BitHypercube η, IsCombinatoricsGraphExistsPred22 (fun n : BitHypercube η ⊕ F × BitHypercube η =>
          Sum.elim (fun _ => 0) (fun n => matrix_linear_prop_of_val_lem_8 c m (n.2, n.1, μ) none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (fun _ => 0) fun n t => matrix_linear_prop_of_val_lem_8 c m (n.2, n.1, μ) (some (true, t)))
        (Sum.elim (fun _ => 0) fun n => u (n.2, n.1, μ))) ∧
      ∀ a : BitHypercube η, IsCombinatoricsGraphExistsPred22 (fun n => Sum.elim (fun n => c (a, n) (.inl true)) (fun n => matrix_linear_prop_of_val_lem_8 c m (a, n) none) n = 1)
        (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => matrix_linear_prop_of_val_lem_8 c m (a, n) (some (false, t)))
        (Sum.elim (fun n => v (a, n)) fun n => u (a, n))) ↔
    u = matrix_linear_eq_lem_120 (ConvexMeasureNs1594 c) (artinGaloisDef_450 c m) v ∧ ∀ i, ConvexMeasureNs1594 c i → v i = v (submoduleDef_14 c i) := by
  have hν : ∀ i j, ConvexMeasureNs1594 c i → ConvexMeasureNs1594 c j → artinGaloisDef_450 c m i = artinGaloisDef_450 c m j → i = j := core_arithmetic_eq_lem_18408 hn
  have h_eq_hyp_4292 : ∀ s, matrix_linear_prop_of_val_lem_8 c m s none = 1 ↔ ∃ i, ConvexMeasureNs1594 c i ∧ artinGaloisDef_450 c m i = s := fun s =>
    core_arithmetic_iff_lem_66 (ac := ConvexMeasureNs1594 c) (ν := artinGaloisDef_450 c m) (v := fun i => coreArithmeticDef_1540 (IsCoreArithmeticEqPred1324 i.2 (lead c Prod.fst i))) (r := none)
      (fun _ => rfl) s
  have hat : ∀ i, ConvexMeasureNs1594 c i → matrix_linear_prop_of_val_lem_8 c m (artinGaloisDef_450 c m i) = coreArithmeticDef_1540 (IsCoreArithmeticEqPred1324 i.2 (lead c Prod.fst i)) := fun i a => core_arithmetic_exists_lem_282 hν a
  have hB := core_arithmetic_prop_lem_3090 (c := c) (G := BitHypercube η) (X := BitHypercube η) (MatrixLinearNs1586 := BitHypercube η) (V := V) h m Prod.fst Prod.fst
    (ta := fun _ _ => (0 : BitHypercube η))
    (fb := fun g n => matrix_linear_prop_of_val_lem_8 c m (n.2, n.1, g) none) (tb := fun g n t => matrix_linear_prop_of_val_lem_8 c m (n.2, n.1, g) (some (true, t)))
    (va := fun _ _ => (0 : V)) (vb := fun g n => u (n.2, n.1, g))
    (fun g n => by
      rw [h_eq_hyp_4292]
      constructor
      · rintro ⟨i, a, e⟩
        simp only [artinGaloisDef_450, Prod.ext_iff] at e
        exact ⟨i, a, e.2.2, Prod.ext e.2.1 e.1⟩
      · rintro ⟨i, a, rfl, rfl⟩
        exact ⟨i, a, rfl⟩)
    hm (fun i a => by funext t; show matrix_linear_prop_of_val_lem_8 c m (artinGaloisDef_450 c m i) _ = _; rw [hat i a]; rfl)
    (fun i j a b h1 h2 h3 => hn i j a b h3 h2 h1)
  have hA := core_arithmetic_eq_lem_25244 (ac := ConvexMeasureNs1594 c) (G := BitHypercube η) (A := BitHypercube η) (B := F × BitHypercube η) (T := BitHypercube η) (V := V)
    Prod.fst Prod.snd (fun i => (coreArithmeticDef_256 c i, m i))
    (fa := fun g n => c (g, n) (.inl true)) (fb := fun g n => matrix_linear_prop_of_val_lem_8 c m (g, n) none) (ta := fun _ => id)
    (tb := fun g n t => matrix_linear_prop_of_val_lem_8 c m (g, n) (some (false, t))) (va := fun g n => v (g, n)) (vb := fun g n => u (g, n))
    (fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩)
    (fun g n => by
      rw [h_eq_hyp_4292]
      constructor
      · rintro ⟨i, a, e⟩
        simp only [artinGaloisDef_450, Prod.ext_iff] at e
        exact ⟨i, a, e.1, Prod.ext e.2.1 e.2.2⟩
      · rintro ⟨i, a, rfl, rfl⟩
        exact ⟨i, a, rfl⟩)
    (fun i a => by funext t; show matrix_linear_prop_of_val_lem_8 c m (artinGaloisDef_450 c m i) _ = _; rw [hat i a]; rfl)
    (fun i j _ _ h1 h2 => Prod.ext h1 h2)
  rw [core_arithmetic_iff_lem_804 hν]
  constructor
  · rintro ⟨h0, hc, hg⟩
    have hC := hA.1 hg
    have hM := hB.1 hc
    refine ⟨⟨fun i a => (hC i a).symm, fun s hs => h0 s fun e => hs ((h_eq_hyp_4292 s).1 e)⟩, fun i a => ?_⟩
    calc v i = u (artinGaloisDef_450 c m i) := hC i a
      _ = u (artinGaloisDef_450 c m (submoduleDef_14 c i)) := hM i a
      _ = v (submoduleDef_14 c i) := (hC _ (core_arithmetic_ne_lem_54 h a)).symm
  · rintro ⟨⟨hu, h0⟩, hmt⟩
    refine ⟨fun s hs => h0 s fun e => hs ((h_eq_hyp_4292 s).2 e), hB.2 fun i a => ?_, hA.2 fun i a => (hu i a).symm⟩
    calc u (artinGaloisDef_450 c m i) = v i := hu i a
      _ = v (submoduleDef_14 c i) := hmt i a
      _ = u (artinGaloisDef_450 c m (submoduleDef_14 c i)) := (hu _ (core_arithmetic_ne_lem_54 h a)).symm

variable [Fintype WittSubspaceNs754] [Fintype Kv]

lemma core_arithmetic_eq_lem_8604 (hc : IsAbsExistsPred126) (WittSubspaceNs754 : Type) [Fintype WittSubspaceNs754] (η : ℕ) : ∃ col : (MatrixLinearNs2282 η → Bool ⊕ WittSubspaceNs754 → F) → MatrixLinearNs2282 η → BitHypercube η,
    (∀ c, convexMeasureDef_100 c → (∀ i, ConvexMeasureNs1594 c i → col c (submoduleDef_14 c i) = col c i) ∧ WittSubspaceNs1054 c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → MatrixLinearNs2282 η → Bool ⊕ WittSubspaceNs754 → F) (o : (ι → F) → PolynomialRingsNs1906 η → Option (Bool × Fin η) → F),
      (∀ j t, LinearRecurrenceNs152 (c · j t)) → (∀ s t, LinearRecurrenceNs152 (o · s t)) →
      TensorLiouvilleNs122 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card WittSubspaceNs754 + η + 1) ^ 5) fun x => propIndicator (o x = matrix_linear_prop_of_val_lem_8 (c x) (col (c x)) ∧ convexMeasureDef_100 (c x)) := by
  obtain ⟨col, h_exists_hyp_160, h_step_hyp_37732⟩ := core_arithmetic_eq_lem_12236 hc (MatrixLinearNs2282 η) WittSubspaceNs754 (Fin η) (σ := 2 * η) (η := η) core_arithmetic_eq_lem_25276.le (by omega)
  refine ⟨fun c => col c Prod.fst, fun c core_arithmetic_eq_lem_15176 => ?_, fun ι c o hc ho => ?_⟩
  · exact ⟨(h_step_hyp_37732 c _ core_arithmetic_eq_lem_15176).1, (h_step_hyp_37732 c _ core_arithmetic_eq_lem_15176).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2⟩
  have : Nonempty ι := by obtain ⟨i, -⟩ := hc (0, 0) (.inl true); exact ⟨i⟩
  have core_arithmetic_eq_lem_15176 : ∀ i, LinearRecurrenceNs152 fun y : ι ⊕ Bool × MatrixLinearNs2282 η × Fin η → F => y i := fun i => ⟨i, id, fun _ => rfl⟩
  have hk : ∀ a : F, LinearRecurrenceNs152 fun _ : ι ⊕ Bool × MatrixLinearNs2282 η × Fin η → F => a :=
    fun a => ⟨.inl (Classical.arbitrary ι), fun _ => a, fun _ => rfl⟩
  have hl : ∀ {f : (ι → F) → F}, LinearRecurrenceNs152 f → LinearRecurrenceNs152 fun y : ι ⊕ Bool × MatrixLinearNs2282 η × Fin η → F => f fun i => y (.inl i) := by
    rintro f ⟨i, φ, h⟩; exact ⟨.inl i, φ, fun y => h _⟩
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  have h1 := h_exists_hyp_160 (ι ⊕ Bool × MatrixLinearNs2282 η × Fin η) (fun y => c fun i => y (.inl i)) (fun _ j => j.1)
    (fun y j t => y (.inr (false, j, t)))
    (fun j t => hl (hc j t)) (fun _ _ => hk _) (fun _ _ => core_arithmetic_eq_lem_15176 _)
  have h2 := core_arithmetic_eq_lem_22788 (ι := ι ⊕ Bool × MatrixLinearNs2282 η × Fin η) (c := fun y => c fun i => y (.inl i)) (convexMeasureDef_462 := fun _ j t => j.1 t)
    (w := fun y j t => y (.inr (true, j, t)))
    (fun j t => hl (hc j t)) (fun _ _ => hk _) (fun _ _ => core_arithmetic_eq_lem_15176 _) (M := 3 * 2 ^ (2 * η)) (k := 2 * η + 2)
    (b := 9 * (card WittSubspaceNs754 + η + 1)) (by rw [core_arithmetic_eq_lem_25276]; omega) hM (by simp; omega)
  have h3 := core_arithmetic_eq_lem_7608 (ι := ι ⊕ Bool × MatrixLinearNs2282 η × Fin η) (act := fun y i => c (fun i => y (.inl i)) i (.inl true))
    (ν := fun y i => (i.1, c (fun i => y (.inl i)) i (.inl false), fun t => y (.inr (false, i, t))))
    (val := fun y i r => IsCoreArithmeticEqPred1324 i.2 (fun t => y (.inr (true, i, t))) r) injDef_120 (out := fun y => o fun i => y (.inl i))
    (fun i => hl (hc i _))
    (fun i t => core_arithmetic_eq_lem_24164 (g := fun _ => i.1) (m := fun y t => y (.inr (false, i, t))) (fun _ => hk _) (hl (hc i _))
      (fun _ => core_arithmetic_eq_lem_15176 _) t)
    (fun i r => core_arithmetic_eq_lem_14458 (fun _ => hk _) (fun _ => core_arithmetic_eq_lem_15176 _) r) (fun s t => hl (ho s t)) (M := 3 * 2 ^ (2 * η))
    (k := 2 * η + 2) (b := 9 * (card WittSubspaceNs754 + η + 1)) (by rw [core_arithmetic_eq_lem_25276, card_zmod_eq_lem_16]; omega) hM (by simp; omega)
  have := card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 h1 h2) h3)
    (fun x q => cond q.1 (lead (c x) Prod.fst q.2.1 q.2.2) (col (c x) Prod.fst q.2.1 q.2.2))
    (q := fun x => o x = matrix_linear_prop_of_val_lem_8 (c x) (col (c x) Prod.fst) ∧ convexMeasureDef_100 (c x)) fun x b => by
      constructor
      · rintro ⟨⟨e1, e2⟩, matrix_linear_eq_lem_9940⟩
        obtain ⟨hw, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_iff_lem_174.1 e2
        obtain rfl : b = fun q => cond q.1 (lead (c x) Prod.fst q.2.1 q.2.2) (col (c x) Prod.fst q.2.1 q.2.2) := by
          funext q
          obtain ⟨_ | _, j, t⟩ := q
          · exact congrFun (congrFun e1 j) t
          · exact congrFun (congrFun hw j) t
        have hn := (h_step_hyp_37732 (c x) _ core_arithmetic_eq_lem_15176).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
        exact ⟨rfl, (core_arithmetic_iff_of_inj_lem inj_eq_lem_226 fun i j a b e => core_arithmetic_eq_lem_18408 hn i j a b e).1 matrix_linear_eq_lem_9940, core_arithmetic_eq_lem_15176⟩
      · rintro ⟨rfl, e, core_arithmetic_eq_lem_15176⟩
        have hn := (h_step_hyp_37732 (c x) _ core_arithmetic_eq_lem_15176).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
        exact ⟨⟨rfl, core_arithmetic_iff_lem_174.2 ⟨rfl, core_arithmetic_eq_lem_15176⟩⟩, (core_arithmetic_iff_of_inj_lem inj_eq_lem_226 fun i j a b e => core_arithmetic_eq_lem_18408 hn i j a b e).2 e⟩
  refine tensor_liouville_eq_lem_548 this ?_
  rw [Fintype.card_prod, Fintype.card_prod, core_arithmetic_eq_lem_25276, Fintype.card_bool, Fintype.card_fin]
  generalize 2 ^ (2 * η) = N
  generalize card WittSubspaceNs754 = a
  have e1 : (a + η + 2 * η + 1) ^ 5 ≤ 243 * (a + η + 1) ^ 5 := by
    calc _ ≤ (3 * (a + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have e2 : (a + η + 1) ^ 3 ≤ (a + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have matrix_linear_eq_lem_9940 : η ≤ (a + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  nlinarith [Nat.mul_le_mul_left N e1, Nat.mul_le_mul_left N e2, Nat.mul_le_mul_left N matrix_linear_eq_lem_9940]

abbrev tensorLiouvilleDef_22 (η : ℕ) (Kv : Type) := PolynomialRingsNs1906 η × (Option (Bool × Fin η) ⊕ Kv)

def artin_galois_prop_lem_26 (x : MatrixLinearNs2282 η × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) ⊕ tensorLiouvilleDef_22 η Kv → F) (p : Bool × BitHypercube η) :
    (BitHypercube η ⊕ F × BitHypercube η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
  cond p.1
    (coreArithmeticDef_924 (Sum.elim (fun _ => 0) fun n => x (.inr ((n.2, n.1, p.2), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim (fun _ => 0) fun n t => x (.inr ((n.2, n.1, p.2), .inl (some (true, t)))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((n.2, n.1, p.2), .inr k))))
    (coreArithmeticDef_924 (Sum.elim (fun n => x (.inl ((p.2, n), .inl (.inl true)))) fun n => x (.inr ((p.2, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => x (.inr ((p.2, n), .inl (some (false, t)))))
      (Sum.elim (fun n k => x (.inl ((p.2, n), .inr k))) fun n k => x (.inr ((p.2, n), .inr k))))

lemma core_arithmetic_eq_lem_13400 (p n) : LinearRecurrenceNs152 fun x : MatrixLinearNs2282 η × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) ⊕ tensorLiouvilleDef_22 η Kv → F => artin_galois_prop_lem_26 x p n := by
  have core_arithmetic_eq_lem_15176 : ∀ i, LinearRecurrenceNs152 fun x : MatrixLinearNs2282 η × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) ⊕ tensorLiouvilleDef_22 η Kv → F => x i := fun i => ⟨i, id, fun _ => rfl⟩
  have hc : ∀ a : F, LinearRecurrenceNs152 fun _ : MatrixLinearNs2282 η × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) ⊕ tensorLiouvilleDef_22 η Kv → F => a :=
    fun a => ⟨.inl ((0, 0), .inl (.inl true)), fun _ => a, fun _ => rfl⟩
  obtain ⟨_ | _, μ⟩ := p <;> refine core_arithmetic_eq_lem_5202 ?_ ?_ ?_ ?_ n <;> rintro (_ | _) <;> (try intro) <;>
    first | exact hc _ | exact core_arithmetic_eq_lem_15176 _

lemma matrix_linear_le_lem_66 (hc : IsAbsExistsPred126) (WittSubspaceNs754 Kv : Type) [Fintype WittSubspaceNs754] [Fintype Kv] (η : ℕ) :
    ∃ L : (MatrixLinearNs2282 η × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) ⊕ tensorLiouvilleDef_22 η Kv → F) → ConvexMeasureNs1494,
      TensorLiouvilleNs122 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card WittSubspaceNs754 + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, TensorLiouvilleNs178 (L x)) ∧
      ∀ x, CoreArithmeticInjNs2 x = ∑ a, L (Sum.elim x a) * ∏ p, CoreArithmeticInjNs2 (artin_galois_prop_lem_26 (Sum.elim x a) p) := by
  obtain ⟨col, h_step_hyp_37732, h_exists_hyp_160⟩ := core_arithmetic_eq_lem_8604 hc WittSubspaceNs754 η
  have core_arithmetic_eq_lem_15176 : ∀ i, LinearRecurrenceNs152 fun y : MatrixLinearNs2282 η × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) ⊕ tensorLiouvilleDef_22 η Kv → F => y i := fun i => ⟨i, id, fun _ => rfl⟩
  refine ⟨fun y => propIndicator ((fun s o => y (.inr (s, .inl o))) = matrix_linear_prop_of_val_lem_8 (fun j k => y (.inl (j, .inl k)))
      (col fun j k => y (.inl (j, .inl k))) ∧ convexMeasureDef_100 fun j k => y (.inl (j, .inl k))) *
    propIndicator (∀ q : PolynomialRingsNs1906 η × Kv, y (.inr (q.1, .inl none)) ≠ 1 → y (.inr (q.1, .inr q.2)) = 0), ?_,
    fun _ => (TensorLiouvilleNs178.propIndicator _).mul (TensorLiouvilleNs178.propIndicator _), fun x => ?_⟩
  ·
    refine TensorLiouvilleNs122.mono (TensorLiouvilleNs122.mul (h_exists_hyp_160 _ (fun y j k => y (.inl (j, .inl k))) (fun y s o => y (.inr (s, .inl o)))
      (fun _ _ => core_arithmetic_eq_lem_15176 _) (fun _ _ => core_arithmetic_eq_lem_15176 _)) (card_eq_lem_458 fun q : PolynomialRingsNs1906 η × Kv => tensor_liouville_eq_lem_718 (core_arithmetic_eq_lem_15176 (.inr (q.1, .inl none)))
        (core_arithmetic_eq_lem_15176 (.inr (q.1, .inr q.2))) (core_arithmetic_eq_lem_15176 (.inr (q.1, .inl none))) fun a b _ => a ≠ 1 → b = 0)) ?_ fun _ => rfl
    rw [Fintype.card_prod, card_zmod_eq_lem_16]
    ring_nf
    rfl
  set c : MatrixLinearNs2282 η → Bool ⊕ WittSubspaceNs754 → F := fun j k => x (j, .inl k)
  set v : MatrixLinearNs2282 η → Kv → F := fun i k => x (i, .inr k)
  rw [core_arithmetic_eq_lem_22294]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, artin_galois_prop_lem_26, Bool.cond_true, Bool.cond_false, core_arithmetic_eq_lem_22440, prod_eq_lem_438,
    tensor_liouville_eq_zero_lem_10, Sum.elim_inl, Sum.elim_inr]
  refine (TensorLiouvilleNs80.sum_eq_lem_2570 (fun q => Sum.elim (matrix_linear_prop_of_val_lem_8 c (col c) q.1) (matrix_linear_eq_lem_120 (ConvexMeasureNs1594 c) (artinGaloisDef_450 c (col c)) v q.1) q.2)
    fun a => ?_).symm
  constructor
  · rintro ⟨⟨⟨hca, h_eq_hyp_6104⟩, h0⟩, hP⟩
    have h_step_hyp_29766 : ∀ s o, a (s, .inl o) = matrix_linear_prop_of_val_lem_8 c (col c) s o := fun s o => congrFun (congrFun hca s) o
    obtain ⟨hm, hn⟩ := h_step_hyp_37732 c h_eq_hyp_6104
    simp only [h_step_hyp_29766] at hP h0
    obtain ⟨hu, hmt⟩ := (core_arithmetic_eq_zero_lem_372 h_eq_hyp_6104 hm hn v fun s k => a (s, .inr k)).1
      ⟨fun s hs => funext fun k => h0 (s, k) hs, hP.1, hP.2⟩
    refine ⟨funext fun q => ?_, h_eq_hyp_6104, hmt⟩
    obtain ⟨s, o | k⟩ := q
    · exact h_step_hyp_29766 s o
    · exact congrFun (congrFun hu s) k
  · rintro ⟨rfl, h_eq_hyp_6104, hmt⟩
    obtain ⟨hm, hn⟩ := h_step_hyp_37732 c h_eq_hyp_6104
    obtain ⟨h0, hP⟩ := (core_arithmetic_eq_zero_lem_372 h_eq_hyp_6104 hm hn v (matrix_linear_eq_lem_120 (ConvexMeasureNs1594 c) (artinGaloisDef_450 c (col c)) v)).2 ⟨rfl, hmt⟩
    exact ⟨⟨⟨rfl, h_eq_hyp_6104⟩, fun q hq => congrFun (h0 q.1 hq) q.2⟩, hP⟩

theorem core_arithmetic_prop_lem_2492 (hc : IsAbsExistsPred126) (T η : ℕ) (Q J WittSubspaceNs754 Kv : Type) [Fintype Q] [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv]
    (matrix_eq_zero_lem_168 : card J ≤ 2 ^ (2 * η)) :
    CoreArithmeticNs3216 (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card WittSubspaceNs754 + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card WittSubspaceNs754 + η + 1)) (prodDef_10 (T := T) (Q := Q) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
      (prodDef_10 (Q := Q × Bool × BitHypercube η) (J := Fin 3 × BitHypercube η) (WittSubspaceNs754 := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  ·
    let r : (Q × J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F) → (Q × Bool × BitHypercube η) × (Fin 3 × BitHypercube η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
      fun _ k => isEmptyElim k.1.1
    have e : prodDef_10 (T := T) (Q := Q) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv) = fun x =>
        prodDef_10 (T := T) (Q := Q × Bool × BitHypercube η) (J := Fin 3 × BitHypercube η) (WittSubspaceNs754 := Fin η) (Kv := Kv) fun h => r (x h) := by
      funext x; simp [prodDef_10]
    rw [e]
    exact (CoreArithmeticNs3216.comp r fun k => isEmptyElim k.1.1).mono (Nat.zero_le _) le_rfl (Nat.zero_le _)
  obtain ⟨L, hL, hsg, h_step_hyp_41426⟩ := matrix_linear_le_lem_66 hc WittSubspaceNs754 Kv η
  have h1 := core_arithmetic_prop_lem_2296 (T := T) (Q := Q) (Kv := Kv) (J := J) (J' := MatrixLinearNs2282 η) (WittSubspaceNs754 := WittSubspaceNs754) (h_step_hyp_14048 := WittSubspaceNs754) (matrix_eq_zero_lem_168.trans core_arithmetic_eq_lem_25276.ge)
    le_rfl
  have h2 := prod_eq_of_sum_lem_58 (T := T) (Q := Q) (f := CoreArithmeticInjNs2 (J := MatrixLinearNs2282 η) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv)) (g := CoreArithmeticInjNs2) (r := artin_galois_prop_lem_26) hL hsg
    (fun p n => core_arithmetic_eq_lem_13400 p n) h_step_hyp_41426
  have h3 := core_arithmetic_prop_lem_2296 (T := T) (Q := Q × Bool × BitHypercube η) (Kv := Kv) (J := BitHypercube η ⊕ F × BitHypercube η) (J' := Fin 3 × BitHypercube η)
    (WittSubspaceNs754 := Fin η) (h_step_hyp_14048 := Fin η) (by simp; omega) le_rfl
  refine ((h1.trans h2).trans h3).mono ?_ le_rfl ?_
  all_goals
    have h_step_hyp_34302 : card (tensorLiouvilleDef_22 η Kv) = 2 * 2 ^ (2 * η) * (2 * η + 1 + card Kv) := by
      rw [Fintype.card_prod, card_zmod_eq_lem_16]; simp
    have hP : 1 ≤ card Q * 2 ^ (2 * η) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [h_step_hyp_34302] at *
    generalize 2 ^ (2 * η) = N at *
    generalize card Q = q at *
  · have hK : 1 ≤ (card WittSubspaceNs754 + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul hP hK]
  · nlinarith

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
