module

public import Proofs.CoreArithmetic.CoreArithmeticNs2606CoreArithmeticIff
public import Proofs.CoreArithmetic.CoreArithmeticNs2606CombinatoricsGraphNs932

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2606
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x w s : ℕ} {p : TensorLiouvilleNs32} {ι : Type}

def coreArithmeticDef_1436 (y : Bool → CoreArithmeticNs1946 x w → F) (t : Bool × CoreArithmeticNs1946 x w → F) : Fin 4 → CoreArithmeticNs1946 x w → F :=
  ![y false, fun q => t (false, q), y true, fun q => t (true, q)]

def coreArithmeticDef_520 (S : MatrixLinearNs1734 D i p x w s) (c : Fin (x + 1)) (b : Bool) (θ : Unit × Fin w → F) (y : CoreArithmeticNs1946 x w → F)
    (f₁ : CoreArithmeticNs1946 c w → F) (t₁ : CoreArithmeticNs1946 (x + 1 - c) w → F) (t : Bool × CoreArithmeticNs1946 x w → F) : ConvexMeasureNs1494 :=
  cond b (S.P c 2 (fun k => θ ((), k)) y f₁ t₁) (∑ f₀, ∑ t₀, S.P c 0 (fun k => θ ((), k)) y f₀ t₀ *
    S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀)

def IsCoreArithmeticLePred424 (S : MatrixLinearNs1734 D i p x w s) (h b : Bool) (z y : CoreArithmeticNs1946 x w → F) (t : Bool × CoreArithmeticNs1946 x w → F) : ConvexMeasureNs1494 :=
  cond b (propIndicator (z = y)) (S.G h ![y, fun q => t (false, q), z, fun q => t (true, q)])

variable (S : MatrixLinearNs1734 D i p x w s)

lemma core_arithmetic_eq_lem_5938 [Nonempty ι] (hs : w ≤ s) (c : Fin (x + 1)) (b : Bool) {θ : (ι → F) → Unit × Fin w → F}
    {y : (ι → F) → CoreArithmeticNs1946 x w → F} {f₁ : (ι → F) → CoreArithmeticNs1946 c w → F} {t₁ : (ι → F) → CoreArithmeticNs1946 (x + 1 - c) w → F}
    {t : (ι → F) → Bool × CoreArithmeticNs1946 x w → F} (hθ : ∀ k, LinearRecurrenceNs152 (θ · k)) (hy : ∀ k, LinearRecurrenceNs152 (y · k)) (hf : ∀ k, LinearRecurrenceNs152 (f₁ · k))
    (ht₁ : ∀ k, LinearRecurrenceNs152 (t₁ · k)) (ht : ∀ k, LinearRecurrenceNs152 (t · k)) :
    CoreArithmeticNs3620 D i ((x + 4) * s) fun u => coreArithmeticDef_520 S c b (θ u) (y u) (f₁ u) (t₁ u) (t u) := by
  cases b
  swap
  · exact (S.prop_fld_486 c 2 (fun _ => hθ _) hy hf ht₁).mono (by nlinarith) fun _ => rfl
  let κ := (ι ⊕ CoreArithmeticNs1946 c w) ⊕ CoreArithmeticNs1946 (x + 1 - c) w
  let r : ι → κ := fun j => .inl (.inl j)
  have v0 : ∀ q : CoreArithmeticNs1946 c w, LinearRecurrenceNs152 fun u : κ → F => u (.inl (.inr q)) := fun _ => .polynomialRingsDef_42 _
  have v1 : ∀ q : CoreArithmeticNs1946 (x + 1 - c) w, LinearRecurrenceNs152 fun u : κ → F => u (.inr q) := fun _ => .polynomialRingsDef_42 _
  refine (((S.prop_fld_486 c 0 (fun k => (hθ ((), k)).core_arithmetic_eq_lem_22754 r) (fun k => (hy k).core_arithmetic_eq_lem_22754 r) v0 v1).mul
    (S.prop_fld_486 c 1 (fun k => (hθ ((), k)).core_arithmetic_eq_lem_22754 r) (fun k => (ht (false, k)).core_arithmetic_eq_lem_22754 r) v0 fun k => (ht₁ k).core_arithmetic_eq_lem_22754 r)).mul
    (S.prop_fld_486 c 3 (fun k => (hθ ((), k)).core_arithmetic_eq_lem_22754 r) (fun k => (ht (true, k)).core_arithmetic_eq_lem_22754 r) (fun k => (hf k).core_arithmetic_eq_lem_22754 r)
      v1)).core_arithmetic_prop_lem_8.core_arithmetic_prop_lem_8.mono ?_ fun _ => rfl
  have : (c + (x + 1 - c)) * w ≤ (x + 1) * s := Nat.mul_le_mul (by omega) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma core_arithmetic_eq_lem_5502 (hs : w ≤ s) (h b : Bool) {z y : (ι → F) → CoreArithmeticNs1946 x w → F} {t : (ι → F) → Bool × CoreArithmeticNs1946 x w → F}
    (hz : ∀ k, LinearRecurrenceNs152 (z · k)) (hy : ∀ k, LinearRecurrenceNs152 (y · k)) (ht : ∀ k, LinearRecurrenceNs152 (t · k)) :
    CoreArithmeticNs3620 D i ((x + 4) * s) fun u => IsCoreArithmeticLePred424 S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.core_arithmetic_eq_lem_3536 h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, ht _, hz _, ht _]
  · refine (CoreArithmeticNs3620.core_arithmetic_eq_lem_2 (core_arithmetic_eq_lem_4814 hz hy)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left x hs]

lemma sum_prod_eq_lem_140 (c : Fin (x + 1)) (y : Bool → CoreArithmeticNs1946 x w → F) (t : Bool × CoreArithmeticNs1946 x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, coreArithmeticDef_520 S c b θ (y b) f₁ t₁ t = hat S.P c (coreArithmeticDef_1436 y t) := by
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (.refl F)) _ _ fun θ => ?_
  simp only [Fintype.prod_bool, coreArithmeticDef_520, cond, mul_sum]
  refine Eq.trans (sum_congr rfl fun f₁ _ => sum_comm.trans (sum_congr rfl fun f₀ _ => sum_comm)) (sum_comm.trans ?_)
  refine sum_congr rfl fun f₀ _ => sum_congr rfl fun f₁ _ => sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  exact (mul_assoc ..).symm.trans (congrArg (· * _) (mul_comm ..))

lemma sum_prod_eq_lem_190 (h : Bool) (y : Bool → CoreArithmeticNs1946 x w → F) (t : Bool × CoreArithmeticNs1946 x w → F) :
    ∑ z, ∏ b, IsCoreArithmeticLePred424 S h b z (y b) t = S.G h (coreArithmeticDef_1436 y t) := by
  simp only [Fintype.prod_bool, IsCoreArithmeticLePred424, cond, sum_exists_lem_338]
  rfl

def IsSubmoduleIffPred (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩
def coreArithmeticDef_1318 (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := propIndicator (IsSubmoduleIffPred c q.1 = q.2)
def IsCoreArithmeticEqZeroPred40 (m : Bool × Fin (x + 2) → F) (σ : PolynomialRingsNs1658 x w → F) : Prop := ∀ q : PolynomialRingsNs1658 x w, m (q.1, q.2.1) = 0 → σ q = 0
def coreArithmeticDef_1942 (c : Fin (x + 1)) (q : CoreArithmeticNs1946 c w) : PolynomialRingsNs1658 x w := (true, ⟨IsSubmoduleIffPred c true, q⟩)
def sumDef_330 (c : Fin (x + 1)) (q : CoreArithmeticNs1946 (x + 1 - c) w) : PolynomialRingsNs1658 x w := (false, ⟨IsSubmoduleIffPred c false, q⟩)

lemma sum_eq_lem_1118 (c : Fin (x + 1)) (H : (CoreArithmeticNs1946 c w → F) → (CoreArithmeticNs1946 (x + 1 - c) w → F) → ConvexMeasureNs1494) :
    ∑ σ : PolynomialRingsNs1658 x w → F, propIndicator (IsCoreArithmeticEqZeroPred40 (coreArithmeticDef_1318 c) σ) * H (fun q => σ (coreArithmeticDef_1942 c q)) (fun q => σ (sumDef_330 c q)) =
      ∑ f, ∑ t, H f t := by
  have inj : (Sum.elim (coreArithmeticDef_1942 c) (sumDef_330 c) : _ → PolynomialRingsNs1658 x w).Injective := by
    rintro (q | q) (q' | q') h
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
  have := sum_exists_of_inj_lem_2 0 _ inj fun u => H (fun q => u (.inl q)) fun q => u (.inr q)
  rw [sum_eq_lem_2580] at this
  refine Eq.trans (sum_congr rfl fun σ _ => congrArg (· * _) (core_arithmetic_eq_lem_7614 (forall_congr' ?_))) this
  rintro ⟨h, c', q⟩
  refine imp_congr_left (core_arithmetic_iff_lem_908.trans (not_congr ⟨fun e => ?_, ?_⟩))
  · dsimp only at e
    subst e
    cases h
    exacts [⟨.inr q, rfl⟩, ⟨.inl q, rfl⟩]
  · rintro ⟨k | k, e⟩ <;> cases e <;> rfl
lemma core_arithmetic_le_of_sum_lem_20 (r : ConvexMeasureNs1494) : ∑ σ : PolynomialRingsNs1658 x w → F, propIndicator (IsCoreArithmeticEqZeroPred40 0 σ) * r = r := by
  simp only [IsCoreArithmeticEqZeroPred40, Pi.zero_apply, forall_const, ← funext_iff, sum_exists_lem_338]
lemma card_le_lem_810 : card (PolynomialRingsNs1658 x w) ≤ 2 * ((x + 2) * ((x + 2) * w)) := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ _ fun c _ => Nat.mul_le_mul_right w c.2.le).trans_eq (by simp))

def coreArithmeticDef_2350 : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  Sum.elim (fun c => Sum.elim (IsCoreArithmeticIffPred4 none fun _ : Unit => Fin.last x) (coreArithmeticDef_1318 c))
    fun h => Sum.elim (IsCoreArithmeticIffPred4 (some h) Fin.castSucc) 0
lemma core_arithmetic_eq_lem_10440 {A B : Type} {a a' : A → F} {b b' : B → F} (h : Sum.elim a b = Sum.elim a' b') : a = a' ∧ b = b' :=
  ⟨funext fun j => congrFun h (.inl j), funext fun j => congrFun h (.inr j)⟩
lemma inj_abs_eq_lem_26 : (coreArithmeticDef_2350 (x := x)).Injective := by
  rintro (c | h) (c' | h') k
  · have := core_arithmetic_iff_lem_48.1 ((congrFun (core_arithmetic_eq_lem_10440 k).2 (true, IsSubmoduleIffPred c true)).symm.trans (core_arithmetic_eq_zero_lem_194 rfl))
    exact congrArg _ (Fin.ext (congrArg Fin.val this).symm)
  · cases core_arithmetic_eq_lem_21176 (core_arithmetic_eq_lem_10440 k).1
  · cases core_arithmetic_eq_lem_21176 (core_arithmetic_eq_lem_10440 k).1
  · cases core_arithmetic_eq_lem_21176 (core_arithmetic_eq_lem_10440 k).1; rfl

def coreArithmeticDef_2914 (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F) (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : CoreArithmeticNs1946 x w → F) (σ : PolynomialRingsNs1658 x w → F) (t : Bool × CoreArithmeticNs1946 x w → F) : ConvexMeasureNs1494 :=
  propIndicator (IsCoreArithmeticEqZeroPred28 (fun j => u (.inl j)) θ) * propIndicator (IsCoreArithmeticEqZeroPred40 (fun j => u (.inr j)) σ) * IsCoreArithmeticExistsPred22 coreArithmeticDef_2350 u
    (Sum.elim (fun c => coreArithmeticDef_520 S c b (injSumDef_2 (fun _ => Fin.last x) θ) y (fun q => σ (coreArithmeticDef_1942 c q)) (fun q => σ (sumDef_330 c q)) t)
      fun h => IsCoreArithmeticLePred424 S h b (injSumDef_2 Fin.castSucc θ) y t)

lemma core_arithmetic_exists_lem_714 {b u θ y σ t} (h : coreArithmeticDef_2914 S b u θ y σ t ≠ 0) :
    IsCoreArithmeticEqZeroPred28 (fun j => u (.inl j)) θ ∧ IsCoreArithmeticEqZeroPred40 (fun j => u (.inr j)) σ ∧ ∃ m, u = coreArithmeticDef_2350 m :=
  ⟨prod_eq_lem_388 (left_ne_zero_of_mul (left_ne_zero_of_mul h)), prod_eq_lem_388 (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    core_arithmetic_exists_lem_708 (right_ne_zero_of_mul h)⟩

variable (y : Bool → CoreArithmeticNs1946 x w → F) (σ : Bool → PolynomialRingsNs1658 x w → F) (t : Bool × CoreArithmeticNs1946 x w → F)
lemma sum_prod_eq_lem_166 (c) : ∑ θ, ∏ b, coreArithmeticDef_2914 S b (coreArithmeticDef_2350 (.inl c)) θ (y b) (σ b) t =
    (∏ b, propIndicator (IsCoreArithmeticEqZeroPred40 (coreArithmeticDef_1318 c) (σ b))) *
      ∑ θ, ∏ b, coreArithmeticDef_520 S c b θ (y b) (fun q => σ b (coreArithmeticDef_1942 c q)) (fun q => σ b (sumDef_330 c q)) t := by
  rw [← sum_eq_of_inj_lem_20 (R := Fin (x + 1)) none (e := fun _ : Unit => Fin.last x) fun _ _ _ => rfl, mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [coreArithmeticDef_2914, core_arithmetic_exists_of_inj_lem_2 inj_abs_eq_lem_26, prod_mul_distrib, prod_eq_lem_438 (X := Bool) fun _ => IsCoreArithmeticEqZeroPred28 _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)
lemma sum_prod_eq_lem_36 (h) : ∑ θ, ∏ b, coreArithmeticDef_2914 S b (coreArithmeticDef_2350 (.inr h)) θ (y b) (σ b) t =
    (∏ b, propIndicator (IsCoreArithmeticEqZeroPred40 0 (σ b))) * S.G h (coreArithmeticDef_1436 y t) := by
  rw [← sum_prod_eq_lem_190, ← sum_eq_of_inj_lem_20 (some h) (Fin.castSucc_injective x), mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [coreArithmeticDef_2914, core_arithmetic_exists_of_inj_lem_2 inj_abs_eq_lem_26, prod_mul_distrib, prod_eq_lem_438 (X := Bool) fun _ => IsCoreArithmeticEqZeroPred28 _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)

lemma sum_prod_eq_lem_148 (m) : ∑ θ, ∑ σ, ∏ b, coreArithmeticDef_2914 S b (coreArithmeticDef_2350 m) θ (y b) σ t =
    m.elim (hat S.P · (coreArithmeticDef_1436 y t)) (S.G · (coreArithmeticDef_1436 y t)) := by
  rw [sum_comm]
  rcases m with c | h
  · simp only [sum_prod_eq_lem_166 S y (fun _ => _), prod_eq_lem_438, forall_const]
    rw [sum_eq_lem_1118 c fun f₁ t₁ => ∑ θ, ∏ b, coreArithmeticDef_520 S c b θ (y b) f₁ t₁ t, Sum.elim_inl, ← sum_prod_eq_lem_140]
    exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  · simp only [sum_prod_eq_lem_36 S y (fun _ => _), prod_eq_lem_438, forall_const, core_arithmetic_le_of_sum_lem_20, Sum.elim_inr]

abbrev prodDef_70 (x w : ℕ) (h : Bool) : Bool × (CoreArithmeticNs1946 x w ⊕ PolynomialRingsNs1658 x w) ⊕ Bool × CoreArithmeticNs1946 x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h

lemma prod_eq_lem_516 (h : Bool) (m : Bool × Fin (x + 2) → F) :
    CutOutInWeight (prodDef_70 x w h) 0 fun Y => ∏ b, propIndicator (IsCoreArithmeticEqZeroPred40 m fun q => Y (.inl (b, .inr q))) :=
  ((CutOutInWeight.sum_prod_mem_of_mvpoly_poly_lem fun b => CutOutInWeight.sum_prod_mem_of_mvpoly_poly_lem fun q : PolynomialRingsNs1658 x w => core_arithmetic_eq_lem_17646 (fun _ : Unit => .inl (b, .inr q)) _ (fun _ => rfl)
    fun u => propIndicator (m (q.1, q.2.1) = 0 → u () = 0)).mono (by simp)).congr fun Y => by simp only [prod_eq_lem_438, IsCoreArithmeticEqZeroPred40]

lemma sum_prod_eq_lem_116 (h : Bool) (c : Fin (x + 1)) : CutOutInWeight (prodDef_70 x w h) ((x + 1 - IsSubmoduleIffPred c h) * w + w) fun Y =>
    ∑ θ, ∏ b, coreArithmeticDef_520 S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (coreArithmeticDef_1942 c q))))
      (fun q => Y (.inl (b, .inr (sumDef_330 c q)))) fun q => Y (.inr q) := by
  refine (sum_eq_lem_2196 (b := (x + 1 - IsSubmoduleIffPred c h) * w) fun θ => ?_).mono (by simp)
  let P := fun v => S.P c v fun k => θ ((), k)
  have linear_recurrence_eq_lem_500 := core_arithmetic_eq_lem_13878 (sd := prodDef_70 x w h) (fun q => .inl (true, .inl q)) (fun q => .inl (true, .inr (coreArithmeticDef_1942 c q)))
    (fun q => .inl (true, .inr (sumDef_330 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (P 2)
  cases h
  · have linear_recurrence_eq_lem_486 := fun f₀ => core_arithmetic_eq_lem_20982 (sd := prodDef_70 x w false) (fun q => .inr (false, q))
      (fun q => .inl (false, .inr (sumDef_330 c q))) true (fun _ => rfl) (fun _ => rfl) fun X t₁ => P 1 X f₀ t₁
    have h_eq_hyp_420 := fun f₀ => core_arithmetic_eq_lem_13878 (sd := prodDef_70 x w false) (fun q => .inl (false, .inl q))
      (fun q => .inr (true, q)) (fun q => .inl (false, .inr (coreArithmeticDef_1942 c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₃ f₁ => ∑ t₀, P 0 X₀ f₀ t₀ * P 3 X₃ f₁ t₀
    refine ((linear_recurrence_eq_lem_500.mul (sum_eq_lem_2196 fun f₀ => (linear_recurrence_eq_lem_486 f₀).mul (h_eq_hyp_420 f₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [IsSubmoduleIffPred, Nat.cast_sub c.2.le]
    · refine (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_congr rfl fun f₀ _ => ?_))
      rw [mul_sum]
      exact sum_congr rfl fun t₀ _ => (mul_assoc ..).trans (mul_left_comm ..)
  · have linear_recurrence_eq_lem_320 := fun t₀ => core_arithmetic_eq_lem_20982 (sd := prodDef_70 x w true) (fun q => .inr (true, q))
      (fun q => .inl (false, .inr (coreArithmeticDef_1942 c q))) true (fun _ => rfl) (fun _ => rfl) fun X f₁ => P 3 X f₁ t₀
    have h_eq_hyp_1190 := fun t₀ => core_arithmetic_eq_lem_13878 (sd := prodDef_70 x w true) (fun q => .inl (false, .inl q))
      (fun q => .inr (false, q)) (fun q => .inl (false, .inr (sumDef_330 c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₁ t₁ => ∑ f₀, P 0 X₀ f₀ t₀ * P 1 X₁ f₀ t₁
    refine ((linear_recurrence_eq_lem_500.mul (sum_eq_lem_2196 fun t₀ => (h_eq_hyp_1190 t₀).mul (linear_recurrence_eq_lem_320 t₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [IsSubmoduleIffPred, Nat.cast_sub c.2.le]
    · exact (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_comm.trans (sum_congr rfl fun t₀ _ => (sum_mul ..).symm)))

lemma core_arithmetic_eq_lem_1716 (h : Bool) (G : (Fin 4 → CoreArithmeticNs1946 x w → F) → ConvexMeasureNs1494) : CutOutInWeight (prodDef_70 x w h) (x * w) fun Y =>
    G (coreArithmeticDef_1436 (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  have k := fun (T : (CoreArithmeticNs1946 x w → F) → (Bool × CoreArithmeticNs1946 x w → F) → (CoreArithmeticNs1946 x w → F) → ConvexMeasureNs1494) =>
    (core_arithmetic_eq_lem_1282 (sd := prodDef_70 x w h) (fun q => .inr (h, q)) true (fun _ => by simp) fun u =>
      core_arithmetic_eq_lem_20982 (fun q : Bool × CoreArithmeticNs1946 x w => .inl (q.1, .inl q.2)) (fun q => .inr (!h, q)) false (fun _ => rfl)
        (fun _ => by simp) (T u)).mono (b' := x * w) (by simp)
  cases h
  · exact k fun u y v => G ![fun q => y (false, q), u, fun q => y (true, q), v]
  · exact k fun u y v => G ![fun q => y (false, q), v, fun q => y (true, q), u]

lemma core_arithmetic_eq_lem_17580 [Nonempty ι] (hs : w ≤ s) (b : Bool) {u : (ι → F) → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F}
    {θ : (ι → F) → (Bool ⊕ Fin (x + 1)) × Fin w → F} {y : (ι → F) → CoreArithmeticNs1946 x w → F} {σ : (ι → F) → PolynomialRingsNs1658 x w → F}
    {t : (ι → F) → Bool × CoreArithmeticNs1946 x w → F} (hu : ∀ k, LinearRecurrenceNs152 (u · k)) (hθ : ∀ k, LinearRecurrenceNs152 (θ · k)) (hy : ∀ k, LinearRecurrenceNs152 (y · k))
    (hσ : ∀ k, LinearRecurrenceNs152 (σ · k)) (ht : ∀ k, LinearRecurrenceNs152 (t · k)) :
    CoreArithmeticNs3620 D i (1000 * (x + 2) ^ 2 * (s + 1)) fun z => coreArithmeticDef_2914 S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((core_arithmetic_eq_lem_19618 (fun j => hu (.inl j)) hθ).mul (CoreArithmeticNs3620.core_arithmetic_eq_lem_2 (card_eq_lem_458 fun q : PolynomialRingsNs1658 x w =>
    tensor_liouville_eq_lem_718 (hu (.inr (q.1, q.2.1))) (hσ q) (hσ q) fun a b _ => a = 0 → b = 0))).mul
    (core_arithmetic_eq_lem_22772 (s := (x + 4) * s) hu ?_)).mono ?_ fun _ => rfl
  · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [core_arithmetic_eq_lem_5938 S hs c b (fun _ => hθ _) hy (fun _ => hσ _) (fun _ => hσ _) ht,
      core_arithmetic_eq_lem_5502 S hs h b (fun _ => hθ _) hy ht]
  · have h1 := (card_le_lem_810 (x := x) (w := w)).trans (by gcongr : _ ≤ 2 * ((x + 2) * ((x + 2) * s)))
    have h2 := Nat.mul_le_mul_left (2 + (x + 1)) hs
    generalize card (PolynomialRingsNs1658 x w) = n at h1 ⊢
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]

lemma core_arithmetic_le_lem_3024 (c : Fin (x + 1)) (h : Bool) : wt (fun c' => coreArithmeticDef_1318 c (h, c')) ≤ 1 := by
  simp [wt, coreArithmeticDef_1318, core_arithmetic_iff_lem_48, filter_eq]

private lemma core_arithmetic_eq_lem_23038 {c θ y f₁ t₁ t} :
    coreArithmeticDef_520 S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
private lemma core_arithmetic_eq_lem_11668 {h z y t} : IsCoreArithmeticLePred424 S h true z y t = propIndicator (z = y) := (rfl)
private lemma core_arithmetic_le_lem_5838 {u θ y σ t t'} : coreArithmeticDef_2914 S true u θ y σ t = coreArithmeticDef_2914 S true u θ y σ t' := by
  simp only [coreArithmeticDef_2914, core_arithmetic_eq_lem_23038, core_arithmetic_eq_lem_11668]

include S in
theorem core_arithmetic_eq_lem_24824 (hs : w ≤ s) : IsCoreArithmeticExistsPred264 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have core_arithmetic_eq_lem_23790 := fun b => core_arithmetic_eq_lem_17580 S hs b (ι := (_ ⊕ _) ⊕ (_ ⊕ _) ⊕ _) (u := fun z j => z (.inl (.inl j)))
    (θ := fun z j => z (.inl (.inr j))) (y := fun z j => z (.inr (.inl (.inl j))))
    (σ := fun z j => z (.inr (.inl (.inr j)))) (t := fun z j => z (.inr (.inr j))) (fun _ => .polynomialRingsDef_42 _) (fun _ => .polynomialRingsDef_42 _)
    (fun _ => .polynomialRingsDef_42 _) (fun _ => .polynomialRingsDef_42 _) fun _ => .polynomialRingsDef_42 _
  refine ⟨_, fun b => (core_arithmetic_eq_lem_23790 b).1, fun b => (core_arithmetic_eq_lem_23790 b).2, fun u y t t' => ?_, fun b a m θ y σ t h => ?_, fun y t => ?_,
    fun h a m => ?_⟩
  · exact core_arithmetic_le_lem_5838 S
  · obtain ⟨h1, h2, n, e⟩ := core_arithmetic_exists_lem_714 S (u := Sum.elim a m) (θ := θ) (σ := σ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), fun h c k => h2 (h, ⟨c, k⟩), ?_⟩
    rcases n with c | h <;> obtain ⟨rfl, rfl⟩ := core_arithmetic_eq_lem_10440 e
    · simp [core_arithmetic_le_lem_3024, core_arithmetic_eq_zero_lem_686, core_arithmetic_eq_of_inj_lem_36 none fun (_ _ : Unit) _ => rfl]
    · refine ⟨fun _ => by simp [wt], ?_⟩
      simp [core_arithmetic_eq_of_inj_lem_36 _ (Fin.castSucc_injective x), inj_eq_lem_428]
  · have := S.det_eq_lem_342 (coreArithmeticDef_1436 y t)
    convert this using 1
    · simp [coreArithmeticDef_1436, funext_iff]
    · funext st
      simp only [Sum.elim_inl, Sum.elim_inr, mul_sum (s := univ (α := Bool × Fin (x + 2) → F))]
      refine (sum_eq_lem_2580 fun u => propIndicator (IsCoreArithmeticEqPred2872 (fun j => u (.inl j)) st) *
        ∑ θ, ∑ σ, ∏ b, coreArithmeticDef_2914 S b u θ (y b) σ t).symm.trans ?_
      rw [sum_eq_of_inj_lem_28 inj_abs_eq_lem_26 fun u h => ?_]
      · simp only [sum_prod_eq_lem_148, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        simp only [coreArithmeticDef_2350, Sum.elim_inl, Sum.elim_inr, core_arithmetic_iff_lem_82, sum_eq_lem_118]
      · obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
        obtain ⟨σ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
        exact (core_arithmetic_exists_lem_714 S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ n, Sum.elim a m = coreArithmeticDef_2350 n
    swap
    · refine CutOutInWeight.mvpoly_poly_eq_lem_20.congr fun Y => by_contra fun k => q ?_
      obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
      exact (core_arithmetic_exists_lem_714 S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
    obtain ⟨c | h', e⟩ := q <;> obtain ⟨rfl, rfl⟩ := core_arithmetic_eq_lem_10440 e
    · refine (((prod_eq_lem_516 h _).mul (sum_prod_eq_lem_116 S h c)).mono (le_of_eq ?_)).congr fun Y => sum_prod_eq_lem_166 S ..
      simp only [coreArithmeticDef_1318, core_arithmetic_iff_lem_48, sum_ite_eq, mem_univ, ite_true]
      ring
    · refine (((prod_eq_lem_516 h _).mul (core_arithmetic_eq_lem_1716 h (S.G h'))).mono ?_).congr fun Y => sum_prod_eq_lem_36 S ..
      simp

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2606
