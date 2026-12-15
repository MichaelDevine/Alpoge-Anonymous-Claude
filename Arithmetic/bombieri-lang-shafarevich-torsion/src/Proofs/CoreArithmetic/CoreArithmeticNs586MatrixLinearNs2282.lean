module

public import Proofs.CoreArithmetic.CoreArithmeticNs586CoreArithmetic924
public import Proofs.CoreArithmetic.CoreArithmeticNs586CoreArithmeticEq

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
lemma core_arithmetic_eq_lem_25276 : card (MatrixLinearNs2282 η) = 2 ^ (2 * η) := by simp [two_mul, pow_add]
lemma card_zmod_eq_lem_16 : card (PolynomialRingsNs1906 η) = 2 * 2 ^ (2 * η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin, two_mul η, pow_add]
  ring
def artinGaloisDef_450 (c : MatrixLinearNs2282 η → Bool ⊕ WittSubspaceNs754 → F) (m : MatrixLinearNs2282 η → BitHypercube η) (i : MatrixLinearNs2282 η) : PolynomialRingsNs1906 η := (i.1, coreArithmeticDef_256 c i, m i)
def matrix_linear_prop_of_val_lem_8 (c : MatrixLinearNs2282 η → Bool ⊕ WittSubspaceNs754 → F) (m : MatrixLinearNs2282 η → BitHypercube η) : PolynomialRingsNs1906 η → Option (Bool × Fin η) → F :=
  matrix_linear_eq_lem_120 (ConvexMeasureNs1594 c) (artinGaloisDef_450 c m) fun i => coreArithmeticDef_1540 (IsCoreArithmeticEqPred1324 i.2 (lead c Prod.fst i))

lemma core_arithmetic_eq_lem_18408 {c : MatrixLinearNs2282 η → Bool ⊕ WittSubspaceNs754 → F} {m : MatrixLinearNs2282 η → BitHypercube η} (h : WittSubspaceNs1054 c Prod.fst m) (i j : MatrixLinearNs2282 η) (a : ConvexMeasureNs1594 c i)
    (b : ConvexMeasureNs1594 c j) (e : artinGaloisDef_450 c m i = artinGaloisDef_450 c m j) : i = j :=
  h i j a b (congrArg (·.1) e) (congrArg (·.2.1) e) (congrArg (·.2.2) e)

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
  have fl : ∀ s, matrix_linear_prop_of_val_lem_8 c m s none = 1 ↔ ∃ i, ConvexMeasureNs1594 c i ∧ artinGaloisDef_450 c m i = s := core_arithmetic_iff_lem_66 (r := none) fun _ => rfl
  have core_arithmetic_eq_lem_4396 : ∀ i, ConvexMeasureNs1594 c i → matrix_linear_prop_of_val_lem_8 c m (artinGaloisDef_450 c m i) = coreArithmeticDef_1540 (IsCoreArithmeticEqPred1324 i.2 (lead c Prod.fst i)) := fun i a =>
    core_arithmetic_exists_lem_282 (core_arithmetic_eq_lem_18408 hn) a
  rw [core_arithmetic_prop_lem_3090 h m Prod.fst Prod.fst, core_arithmetic_eq_lem_25244 (ac := ConvexMeasureNs1594 c) Prod.fst Prod.snd fun i => (coreArithmeticDef_256 c i, m i),
    core_arithmetic_iff_lem_804 (core_arithmetic_eq_lem_18408 hn)]
  · simp only [ne_eq, fl]
    constructor
    · rintro ⟨z, e1, e2⟩
      exact ⟨⟨fun i a => (e2 i a).symm, z⟩, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (core_arithmetic_ne_lem_54 h a)).symm)⟩
    · rintro ⟨⟨e2, z⟩, e1⟩
      exact ⟨z, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (core_arithmetic_ne_lem_54 h a)).symm), fun i a => (e2 i a).symm⟩
  · exact fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩
  · exact fun g n => (fl _).trans (by simp only [artinGaloisDef_450, Prod.ext_iff])
  · exact fun i a => funext fun t => congrFun (core_arithmetic_eq_lem_4396 i a) (some (false, t))
  · exact fun i j _ _ e e' => Prod.ext e e'
  · exact fun g n => (fl _).trans (exists_congr fun i => by simp only [artinGaloisDef_450, Prod.ext_iff]; tauto)
  · exact hm
  · exact fun i a => funext fun t => congrFun (core_arithmetic_eq_lem_4396 i a) (some (true, t))
  · exact fun i j a b e r g => hn i j a b g r e

variable [Fintype WittSubspaceNs754] [Fintype Kv]

lemma core_arithmetic_eq_lem_8604 (hc : IsAbsExistsPred126) (WittSubspaceNs754 : Type) [Fintype WittSubspaceNs754] (η : ℕ) : ∃ col : (MatrixLinearNs2282 η → Bool ⊕ WittSubspaceNs754 → F) → MatrixLinearNs2282 η → BitHypercube η,
    (∀ c, convexMeasureDef_100 c → (∀ i, ConvexMeasureNs1594 c i → col c (submoduleDef_14 c i) = col c i) ∧ WittSubspaceNs1054 c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → MatrixLinearNs2282 η → Bool ⊕ WittSubspaceNs754 → F) (o : (ι → F) → PolynomialRingsNs1906 η → Option (Bool × Fin η) → F),
      (∀ j t, LinearRecurrenceNs152 (c · j t)) → (∀ s t, LinearRecurrenceNs152 (o · s t)) →
      TensorLiouvilleNs122 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card WittSubspaceNs754 + η + 1) ^ 5) fun x => propIndicator (o x = matrix_linear_prop_of_val_lem_8 (c x) (col (c x)) ∧ convexMeasureDef_100 (c x)) := by
  have matrix_eq_zero_lem_168 : card (MatrixLinearNs2282 η) = 2 ^ (2 * η) := core_arithmetic_eq_lem_25276
  obtain ⟨col, h1, h2⟩ := core_arithmetic_eq_lem_12236 hc (MatrixLinearNs2282 η) WittSubspaceNs754 (Fin η) (σ := 2 * η) (η := η) matrix_eq_zero_lem_168.le (by omega)
  have h3 := fun c (h : convexMeasureDef_100 c) => (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
  refine ⟨fun c => col c Prod.fst, fun c h => ⟨(h2 c _ h).1, h3 c h⟩, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo (0, 0, 0) none).choose⟩
  have lb : ∀ b j t, LinearRecurrenceNs152 fun x : ι ⊕ Bool × MatrixLinearNs2282 η × Fin η → F => x (.inr (b, j, t)) := fun _ _ _ => .polynomialRingsDef_42 _
  have h_step_hyp_27024 : ∀ j t, LinearRecurrenceNs152 fun x : ι ⊕ Bool × MatrixLinearNs2282 η × Fin η → F => c (fun i => x (.inl i)) j t :=
    fun j t => (lc j t).core_arithmetic_eq_lem_22754 Sum.inl
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 (h1 _ _ (fun _ => Prod.fst) _ h_step_hyp_27024 (fun _ _ => .const _) (lb false))
    (core_arithmetic_eq_lem_22788 (M := 3 * 2 ^ (2 * η)) (b := 9 * (card WittSubspaceNs754 + η + 1)) (convexMeasureDef_462 := fun _ => Prod.fst) h_step_hyp_27024 (fun _ _ => .const _)
      (lb true) (core_arithmetic_eq_lem_25276.le.trans (by omega)) hM (by simp; omega)))
    (core_arithmetic_eq_lem_7608 (M := 3 * 2 ^ (2 * η)) (b := 9 * (card WittSubspaceNs754 + η + 1))
      (ν := fun x => artinGaloisDef_450 (c fun i => x (.inl i)) fun j t => x (.inr (false, j, t)))
      (val := fun x i => IsCoreArithmeticEqPred1324 i.2 fun t => x (.inr (true, i, t))) injDef_120 (fun j => h_step_hyp_27024 j (.inl true))
      (fun j => core_arithmetic_eq_lem_24164 (fun _ => .const _) (h_step_hyp_27024 j _) (lb false j)) (fun j => core_arithmetic_eq_lem_14458 (fun _ => .const _) (lb true j))
      (fun s t => (lo s t).core_arithmetic_eq_lem_22754 Sum.inl) ((congrArg₂ (· + ·) core_arithmetic_eq_lem_25276 card_zmod_eq_lem_16).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => cond p.1 (lead (c x) Prod.fst p.2.1 p.2.2) (col (c x) Prod.fst p.2.1 p.2.2)) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, core_arithmetic_iff_lem_174]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, matrix_linear_eq_lem_9940⟩
      rw [e1, core_arithmetic_iff_of_inj_lem inj_eq_lem_226 (core_arithmetic_eq_lem_18408 (h3 _ h))] at matrix_linear_eq_lem_9940
      refine ⟨funext ?_, ?_, h⟩
      · rintro ⟨_ | _, j, t⟩
        exacts [congrFun₂ e1 j t, congrFun₂ e2 j t]
      · simpa only [matrix_linear_prop_of_val_lem_8, ← e2] using matrix_linear_eq_lem_9940
    · rintro ⟨rfl, e, h⟩
      exact ⟨⟨rfl, rfl, h⟩, (core_arithmetic_iff_of_inj_lem inj_eq_lem_226 (core_arithmetic_eq_lem_18408 (h3 _ h))).2 e⟩
  · simp only [Fintype.card_prod (Bool), Fintype.card_prod (MatrixLinearNs2282 η), matrix_eq_zero_lem_168, Fintype.card_bool, Fintype.card_fin]
    have a1 : (card WittSubspaceNs754 + η + 2 * η + 1) ^ 5 ≤ (3 * (card WittSubspaceNs754 + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card WittSubspaceNs754 + η + 1) ^ 3 ≤ (card WittSubspaceNs754 + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card WittSubspaceNs754 + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card WittSubspaceNs754 + η + 1) ^ 5 = y, (card WittSubspaceNs754 + η + 1) ^ 3 = z, (card WittSubspaceNs754 + η + 2 * η + 1) ^ 5 = w,
      2 ^ (2 * η) = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]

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
  have : Nonempty (MatrixLinearNs2282 η × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) ⊕ tensorLiouvilleDef_22 η Kv) := ⟨.inr ((0, 0, 0), .inl none)⟩
  rcases p with ⟨_ | _, a⟩ <;> refine core_arithmetic_eq_lem_5202 ?_ ?_ ?_ ?_ n <;> rintro (j | j) <;> intros <;>
    first | exact .polynomialRingsDef_42 _ | exact .const _

lemma matrix_linear_le_lem_66 (hc : IsAbsExistsPred126) (WittSubspaceNs754 Kv : Type) [Fintype WittSubspaceNs754] [Fintype Kv] (η : ℕ) :
    ∃ L : (MatrixLinearNs2282 η × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) ⊕ tensorLiouvilleDef_22 η Kv → F) → ConvexMeasureNs1494,
      TensorLiouvilleNs122 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card WittSubspaceNs754 + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, TensorLiouvilleNs178 (L x)) ∧
      ∀ x, CoreArithmeticInjNs2 x = ∑ a, L (Sum.elim x a) * ∏ p, CoreArithmeticInjNs2 (artin_galois_prop_lem_26 (Sum.elim x a) p) := by
  obtain ⟨col, h1, h2⟩ := core_arithmetic_eq_lem_8604 hc WittSubspaceNs754 η
  refine ⟨_, tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_780 (h2 _ (fun x j t => x (.inl (j, .inl t))) (fun x s t => x (.inr (s, .inl t)))
    (fun _ _ => .polynomialRingsDef_42 _) fun _ _ => .polynomialRingsDef_42 _) (card_eq_lem_458 fun s : PolynomialRingsNs1906 η => card_eq_lem_458 fun k : Kv => tensor_liouville_eq_lem_718
      (.polynomialRingsDef_42 (.inr (s, .inl none))) (.polynomialRingsDef_42 (.inr (s, .inr k))) (.polynomialRingsDef_42 (.inr (s, .inr k))) fun a b _ => a ≠ 1 → b = 0))
    (by rw [card_zmod_eq_lem_16, mul_one]), fun x => TensorLiouvilleNs178.propIndicator _, fun x => ?_⟩
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, artin_galois_prop_lem_26, Bool.cond_true, Bool.cond_false, core_arithmetic_eq_lem_22440, prod_eq_lem_438,
    tensor_liouville_eq_zero_lem_10, core_arithmetic_eq_lem_22294 x, Sum.elim_inl, Sum.elim_inr]
  generalize hc : (fun j t => x (j, .inl t)) = c
  simp only [congrFun₂ hc]
  let v : MatrixLinearNs2282 η → Kv → F := fun i k => x (i, .inr k)
  refine (TensorLiouvilleNs80.sum_eq_lem_2570 (fun p => p.2.elim (matrix_linear_prop_of_val_lem_8 c (col c) p.1) (matrix_linear_eq_lem_120 (ConvexMeasureNs1594 c) (artinGaloisDef_450 c (col c)) v p.1)) fun a => ?_).symm
  have key := fun h : convexMeasureDef_100 c => core_arithmetic_eq_zero_lem_372 h (h1 c h).1 (h1 c h).2 v fun s k => a (s, .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z⟩, H⟩
    simp only [congrFun₂ e] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s n => funext fun k => z s k n, H⟩
    refine ⟨funext ?_, h, e2⟩
    rintro ⟨s, t | k⟩
    exacts [congrFun₂ e s t, congrFun₂ e1 s k]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H⟩ := (key h).2 ⟨rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun s k n => congrFun (z s n) k⟩, H⟩

theorem core_arithmetic_prop_lem_2492 (hc : IsAbsExistsPred126) (T η : ℕ) (Q J WittSubspaceNs754 Kv : Type) [Fintype Q] [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv]
    (matrix_eq_zero_lem_168 : card J ≤ 2 ^ (2 * η)) :
    CoreArithmeticNs3216 (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card WittSubspaceNs754 + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card WittSubspaceNs754 + η + 1)) (prodDef_10 (T := T) (Q := Q) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
      (prodDef_10 (Q := Q × Bool × BitHypercube η) (J := Fin 3 × BitHypercube η) (WittSubspaceNs754 := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with _ | _
  · exact ⟨Empty, inferInstance, _, fun _ p => isEmptyElim p.1.1, by simp, CoreArithmeticNs1730.core_arithmetic_eq_lem_236 tensor_liouville_eq_lem_76,
      fun x => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => TensorLiouvilleNs178.mvpoly_poly_eq_lem, fun p => isEmptyElim p.1.1, fun x => by simp [prodDef_10]⟩
  obtain ⟨L, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := matrix_linear_le_lem_66 hc WittSubspaceNs754 Kv η
  have H := ((core_arithmetic_prop_lem_2296 (T := T) (Q := Q) (Kv := Kv) (matrix_eq_zero_lem_168.trans core_arithmetic_eq_lem_25276.ge) (le_refl (card WittSubspaceNs754))).trans
    (prod_eq_of_sum_lem_58 artin_galois_prop_lem_26 l1 sqrtNormIntegralDef core_arithmetic_eq_lem_13400 core_arithmetic_le_lem_1308)).trans
    (core_arithmetic_prop_lem_2296 (Q := Q × Bool × BitHypercube η) (J' := Fin 3 × BitHypercube η) (h_step_hyp_14048 := Fin η) (by simp; omega) le_rfl)
  have hq : 1 ≤ card Q := Fintype.card_pos
  have hn : 1 ≤ 2 ^ (2 * η) := Nat.one_le_two_pow
  have hy : 1 ≤ (card WittSubspaceNs754 + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  refine H.mono ?_ le_rfl ?_
  · generalize (card WittSubspaceNs754 + η + 1) ^ 5 = y, 2 ^ (2 * η) = n, card Q = q, card Kv = v at *
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hq hn) hy, Nat.zero_le (q * n * v)]
  · rw [Fintype.card_prod, card_zmod_eq_lem_16]
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    generalize 2 ^ (2 * η) = n, card Q = q, card Kv = v, card WittSubspaceNs754 = τ at *
    nlinarith [Nat.mul_le_mul hq hn, Nat.zero_le (q * n * v), Nat.zero_le (q * n * τ), Nat.zero_le (q * n * η)]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
