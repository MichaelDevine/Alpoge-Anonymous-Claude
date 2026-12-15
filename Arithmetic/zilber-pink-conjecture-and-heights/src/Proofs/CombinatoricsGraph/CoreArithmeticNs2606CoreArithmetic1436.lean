module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2606CoreArithmeticIff
public import Proofs.CoreArithmetic.CoreArithmeticNs2606CombinatoricsGraphNs932Part2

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
  · have hΨ : CoreArithmeticNs3620 D i (s + s + s) fun v : (ι ⊕ CoreArithmeticNs1946 c w) ⊕ CoreArithmeticNs1946 (x + 1 - c) w → F =>
        S.P c 0 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (y fun j => v (.inl (.inl j)))
          (fun q => v (.inl (.inr q))) (fun q => v (.inr q)) *
        S.P c 1 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (fun q => t (fun j => v (.inl (.inl j))) (false, q))
          (fun q => v (.inl (.inr q))) (t₁ fun j => v (.inl (.inl j))) *
        S.P c 3 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (fun q => t (fun j => v (.inl (.inl j))) (true, q))
          (f₁ fun j => v (.inl (.inl j))) (fun q => v (.inr q)) :=
      ((S.prop_fld_486 c 0 (fun k => (hθ ((), k)).core_arithmetic_eq_lem_22754 _) (fun k => (hy k).core_arithmetic_eq_lem_22754 _) (fun q => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun q => LinearRecurrenceNs152.polynomialRingsDef_42 _).mul
        (S.prop_fld_486 c 1 (fun k => (hθ ((), k)).core_arithmetic_eq_lem_22754 _) (fun k => (ht (false, k)).core_arithmetic_eq_lem_22754 _) (fun q => LinearRecurrenceNs152.polynomialRingsDef_42 _)
          fun k => (ht₁ k).core_arithmetic_eq_lem_22754 _)).mul
        (S.prop_fld_486 c 3 (fun k => (hθ ((), k)).core_arithmetic_eq_lem_22754 _) (fun k => (ht (true, k)).core_arithmetic_eq_lem_22754 _) (fun k => (hf k).core_arithmetic_eq_lem_22754 _)
          fun q => LinearRecurrenceNs152.polynomialRingsDef_42 _)
    refine hΨ.core_arithmetic_prop_lem_8.core_arithmetic_prop_lem_8.mono ?_ fun u => rfl
    simp only [CoreArithmeticNs1946, Fintype.card_prod, Fintype.card_fin]
    have : c * w + (x + 1 - c) * w = (x + 1) * w := by rw [← add_mul]; congr 1; omega
    nlinarith [Nat.mul_le_mul_left (x + 1) hs]
  · exact (S.prop_fld_486 c 2 (fun k => hθ ((), k)) hy hf ht₁).mono (by nlinarith) fun u => rfl

lemma core_arithmetic_eq_lem_5502 (hs : w ≤ s) (h b : Bool) {z y : (ι → F) → CoreArithmeticNs1946 x w → F} {t : (ι → F) → Bool × CoreArithmeticNs1946 x w → F}
    (hz : ∀ k, LinearRecurrenceNs152 (z · k)) (hy : ∀ k, LinearRecurrenceNs152 (y · k)) (ht : ∀ k, LinearRecurrenceNs152 (t · k)) :
    CoreArithmeticNs3620 D i ((x + 4) * s) fun u => IsCoreArithmeticLePred424 S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.core_arithmetic_eq_lem_3536 h (X := fun u => ![y u, fun q => t u (false, q), z u, fun q => t u (true, q)]) fun v k => ?_).mono
      (by nlinarith) fun u => rfl
    fin_cases v
    exacts [hy k, ht (false, k), hz k, ht (true, k)]
  · exact (CoreArithmeticNs3620.core_arithmetic_eq_lem_2 (core_arithmetic_eq_lem_4814 hz hy)).mono (by simp only [CoreArithmeticNs1946, Fintype.card_prod, Fintype.card_fin]; nlinarith) fun u => rfl

lemma sum_prod_eq_lem_140 (c : Fin (x + 1)) (y : Bool → CoreArithmeticNs1946 x w → F) (t : Bool × CoreArithmeticNs1946 x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, coreArithmeticDef_520 S c b θ (y b) f₁ t₁ t = hat S.P c (coreArithmeticDef_1436 y t) := by
  simp only [hat, Fintype.prod_bool, coreArithmeticDef_520, Bool.cond_true, Bool.cond_false, Finset.mul_sum]
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (Equiv.refl F)) _ _ fun θ => ?_
  conv_lhs => enter [2, f₁]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
  show _ = S.P c 0 (fun k => θ ((), k)) (y false) f₀ t₀ * S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 2 (fun k => θ ((), k)) (y true) f₁ t₁ * S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀
  ring

lemma sum_prod_eq_lem_190 (h : Bool) (y : Bool → CoreArithmeticNs1946 x w → F) (t : Bool × CoreArithmeticNs1946 x w → F) :
    ∑ z, ∏ b, IsCoreArithmeticLePred424 S h b z (y b) t = S.G h (coreArithmeticDef_1436 y t) := by
  simp only [Fintype.prod_bool, IsCoreArithmeticLePred424, Bool.cond_true, Bool.cond_false, sum_exists_lem_338]
  rfl

def IsSubmoduleIffPred (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩
def coreArithmeticDef_1318 (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := propIndicator (IsSubmoduleIffPred c q.1 = q.2)
def IsCoreArithmeticEqZeroPred40 (m : Bool × Fin (x + 2) → F) (σ : PolynomialRingsNs1658 x w → F) : Prop := ∀ q : PolynomialRingsNs1658 x w, m (q.1, q.2.1) = 0 → σ q = 0
def coreArithmeticDef_1942 (c : Fin (x + 1)) (q : CoreArithmeticNs1946 c w) : PolynomialRingsNs1658 x w := (true, ⟨IsSubmoduleIffPred c true, q⟩)
def sumDef_330 (c : Fin (x + 1)) (q : CoreArithmeticNs1946 (x + 1 - c) w) : PolynomialRingsNs1658 x w := (false, ⟨IsSubmoduleIffPred c false, q⟩)

lemma sum_eq_lem_1118 (c : Fin (x + 1)) (H : (CoreArithmeticNs1946 c w → F) → (CoreArithmeticNs1946 (x + 1 - c) w → F) → ConvexMeasureNs1494) :
    ∑ σ : PolynomialRingsNs1658 x w → F, propIndicator (IsCoreArithmeticEqZeroPred40 (coreArithmeticDef_1318 c) σ) * H (fun q => σ (coreArithmeticDef_1942 c q)) (fun q => σ (sumDef_330 c q)) =
      ∑ f, ∑ t, H f t := by
  have hp : (Sum.elim (coreArithmeticDef_1942 (w := w) c) (sumDef_330 c)).Injective := by
    rintro (k | k) (k' | k') e <;> simp_all [coreArithmeticDef_1942, sumDef_330] <;> exact eq_of_heq (Sigma.mk.inj e).2
  have key : ∀ σ : PolynomialRingsNs1658 x w → F,
      IsCoreArithmeticEqZeroPred40 (coreArithmeticDef_1318 c) σ ↔ ∀ q, (¬ ∃ a, Sum.elim (coreArithmeticDef_1942 c) (sumDef_330 c) a = q) → σ q = 0 := by
    refine fun σ => forall_congr' fun q => imp_congr ?_ Iff.rfl
    rw [coreArithmeticDef_1318, core_arithmetic_iff_lem_908, not_iff_not]
    obtain ⟨h, c', k⟩ := q
    dsimp only
    constructor
    · rintro rfl
      cases h
      · exact ⟨.inr k, rfl⟩
      · exact ⟨.inl k, rfl⟩
    · rintro ⟨a | a, e⟩ <;> cases e <;> rfl
  calc _ = ∑ σ : PolynomialRingsNs1658 x w → F, propIndicator (∀ q, (¬ ∃ a, Sum.elim (coreArithmeticDef_1942 c) (sumDef_330 c) a = q) → σ q = 0) *
        (fun g : CoreArithmeticNs1946 c w ⊕ CoreArithmeticNs1946 (x + 1 - c) w → F => H (fun q => g (.inl q)) fun q => g (.inr q))
          fun a => σ (Sum.elim (coreArithmeticDef_1942 c) (sumDef_330 c) a) :=
        Finset.sum_congr rfl fun σ _ => by rw [core_arithmetic_eq_lem_7614 (key σ)]; rfl
    _ = ∑ g : CoreArithmeticNs1946 c w ⊕ CoreArithmeticNs1946 (x + 1 - c) w → F, H (fun q => g (.inl q)) fun q => g (.inr q) := 
        sum_exists_of_inj_lem_2 (0 : F) _ hp fun g : CoreArithmeticNs1946 c w ⊕ CoreArithmeticNs1946 (x + 1 - c) w → F => H (fun q => g (.inl q)) fun q => g (.inr q)
    _ = _ := by rw [sum_eq_lem_2580]; rfl
lemma core_arithmetic_le_of_sum_lem_20 (r : ConvexMeasureNs1494) : ∑ σ : PolynomialRingsNs1658 x w → F, propIndicator (IsCoreArithmeticEqZeroPred40 0 σ) * r = r := by
  calc ∑ σ : PolynomialRingsNs1658 x w → F, propIndicator (IsCoreArithmeticEqZeroPred40 0 σ) * r = ∑ σ : PolynomialRingsNs1658 x w → F, propIndicator (σ = 0) * r :=
        Finset.sum_congr rfl fun σ _ => by
          rw [core_arithmetic_eq_lem_7614 (show IsCoreArithmeticEqZeroPred40 0 σ ↔ σ = 0 from ⟨fun h => funext fun q => h q rfl, fun h q _ => by simp [h]⟩)]
    _ = r := sum_exists_lem_338 0 fun _ => r
lemma card_le_lem_810 : card (PolynomialRingsNs1658 x w) ≤ 2 * ((x + 2) * ((x + 2) * w)) := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma]
  gcongr
  calc ∑ c : Fin (x + 2), card (CoreArithmeticNs1946 c w) ≤ ∑ _c : Fin (x + 2), (x + 2) * w :=
        Finset.sum_le_sum fun c _ => by simp only [CoreArithmeticNs1946, Fintype.card_prod, Fintype.card_fin]; gcongr; exact c.2.le
    _ = _ := by simp

def coreArithmeticDef_2350 : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  Sum.elim (fun c => Sum.elim (IsCoreArithmeticIffPred4 none fun _ : Unit => Fin.last x) (coreArithmeticDef_1318 c))
    fun h => Sum.elim (IsCoreArithmeticIffPred4 (some h) Fin.castSucc) 0
lemma core_arithmetic_eq_lem_10440 {A B : Type} {a a' : A → F} {b b' : B → F} (h : Sum.elim a b = Sum.elim a' b') : a = a' ∧ b = b' := ⟨funext fun q => congrFun h (.inl q), funext fun q => congrFun h (.inr q)⟩
lemma inj_abs_eq_lem_26 : (coreArithmeticDef_2350 (x := x)).Injective := by
  rintro (c | h) (c' | h') e <;> simp only [coreArithmeticDef_2350, Sum.elim_inl, Sum.elim_inr] at e <;> obtain ⟨e1, e2⟩ := core_arithmetic_eq_lem_10440 e
  · have h1 := congrFun e2 (true, IsSubmoduleIffPred c true)
    simp only [coreArithmeticDef_1318, core_arithmetic_eq_zero_lem_910] at h1
    have h2 := core_arithmetic_iff_lem_48.1 h1.symm
    simp only [IsSubmoduleIffPred, Bool.cond_true, Fin.mk.injEq] at h2
    exact congrArg Sum.inl (Fin.ext h2.symm)
  · exact absurd (core_arithmetic_eq_lem_21176 e1) (by simp)
  · exact absurd (core_arithmetic_eq_lem_21176 e1) (by simp)
  · exact congrArg Sum.inr (Option.some_injective _ (core_arithmetic_eq_lem_21176 e1))

def coreArithmeticDef_2914 (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F) (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : CoreArithmeticNs1946 x w → F) (σ : PolynomialRingsNs1658 x w → F) (t : Bool × CoreArithmeticNs1946 x w → F) : ConvexMeasureNs1494 :=
  propIndicator (IsCoreArithmeticEqZeroPred28 (fun j => u (.inl j)) θ) * propIndicator (IsCoreArithmeticEqZeroPred40 (fun j => u (.inr j)) σ) * IsCoreArithmeticExistsPred22 coreArithmeticDef_2350 u
    (Sum.elim (fun c => coreArithmeticDef_520 S c b (injSumDef_2 (fun _ => Fin.last x) θ) y (fun q => σ (coreArithmeticDef_1942 c q)) (fun q => σ (sumDef_330 c q)) t)
      fun h => IsCoreArithmeticLePred424 S h b (injSumDef_2 Fin.castSucc θ) y t)

lemma core_arithmetic_exists_lem_714 {b u θ y σ t} (h : coreArithmeticDef_2914 S b u θ y σ t ≠ 0) :
    IsCoreArithmeticEqZeroPred28 (fun j => u (.inl j)) θ ∧ IsCoreArithmeticEqZeroPred40 (fun j => u (.inr j)) σ ∧ ∃ m, u = coreArithmeticDef_2350 m := by
  unfold coreArithmeticDef_2914 at h
  exact ⟨prod_eq_lem_388 (left_ne_zero_of_mul (left_ne_zero_of_mul h)), prod_eq_lem_388 (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    core_arithmetic_exists_lem_708 (right_ne_zero_of_mul h)⟩

variable (y : Bool → CoreArithmeticNs1946 x w → F) (σ : Bool → PolynomialRingsNs1658 x w → F) (t : Bool × CoreArithmeticNs1946 x w → F)
lemma sum_prod_eq_lem_166 (c) : ∑ θ, ∏ b, coreArithmeticDef_2914 S b (coreArithmeticDef_2350 (.inl c)) θ (y b) (σ b) t =
    (∏ b, propIndicator (IsCoreArithmeticEqZeroPred40 (coreArithmeticDef_1318 c) (σ b))) *
      ∑ θ, ∏ b, coreArithmeticDef_520 S c b θ (y b) (fun q => σ b (coreArithmeticDef_1942 c q)) (fun q => σ b (sumDef_330 c q)) t := by
  have he : (fun _ : Unit => Fin.last x).Injective := fun _ _ _ => rfl
  rw [← sum_eq_of_inj_lem_20 (w := w) none he fun z => ∏ b, coreArithmeticDef_520 S c b z (y b) (fun q => σ b (coreArithmeticDef_1942 c q)) (fun q => σ b (sumDef_330 c q)) t,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have e : ∀ b, coreArithmeticDef_2914 S b (coreArithmeticDef_2350 (.inl c)) θ (y b) (σ b) t = propIndicator (IsCoreArithmeticEqZeroPred28 (IsCoreArithmeticIffPred4 none fun _ : Unit => Fin.last x) θ) *
      propIndicator (IsCoreArithmeticEqZeroPred40 (coreArithmeticDef_1318 c) (σ b)) *
        coreArithmeticDef_520 S c b (injSumDef_2 (fun _ => Fin.last x) θ) (y b) (fun q => σ b (coreArithmeticDef_1942 c q)) (fun q => σ b (sumDef_330 c q)) t := by
    intro b; rw [coreArithmeticDef_2914, core_arithmetic_exists_of_inj_lem_2 inj_abs_eq_lem_26]; rfl
  have matrix_eq_zero_lem_168 : (propIndicator (IsCoreArithmeticEqZeroPred28 (IsCoreArithmeticIffPred4 none fun _ : Unit => Fin.last x) θ) : ConvexMeasureNs1494) =
      propIndicator (IsCoreArithmeticEqZeroPred28 (IsCoreArithmeticIffPred4 none fun _ : Unit => Fin.last x) θ) * propIndicator (IsCoreArithmeticEqZeroPred28 (IsCoreArithmeticIffPred4 none fun _ : Unit => Fin.last x) θ) := by
    rw [tensor_liouville_eq_zero_lem_10, and_self]
  simp only [e, Fintype.prod_bool]
  conv_rhs => rw [matrix_eq_zero_lem_168]
  ring
lemma sum_prod_eq_lem_36 (h) : ∑ θ, ∏ b, coreArithmeticDef_2914 S b (coreArithmeticDef_2350 (.inr h)) θ (y b) (σ b) t =
    (∏ b, propIndicator (IsCoreArithmeticEqZeroPred40 0 (σ b))) * S.G h (coreArithmeticDef_1436 y t) := by
  rw [← sum_prod_eq_lem_190, ← sum_eq_of_inj_lem_20 (w := w) (some h) (Fin.castSucc_injective x) fun z => ∏ b, IsCoreArithmeticLePred424 S h b z (y b) t,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have e : ∀ b, coreArithmeticDef_2914 S b (coreArithmeticDef_2350 (.inr h)) θ (y b) (σ b) t = propIndicator (IsCoreArithmeticEqZeroPred28 (IsCoreArithmeticIffPred4 (some h) Fin.castSucc) θ) *
      propIndicator (IsCoreArithmeticEqZeroPred40 0 (σ b)) * IsCoreArithmeticLePred424 S h b (injSumDef_2 Fin.castSucc θ) (y b) t := by
    intro b; rw [coreArithmeticDef_2914, core_arithmetic_exists_of_inj_lem_2 inj_abs_eq_lem_26]; rfl
  have matrix_eq_zero_lem_168 : (propIndicator (IsCoreArithmeticEqZeroPred28 (IsCoreArithmeticIffPred4 (some h) Fin.castSucc) θ) : ConvexMeasureNs1494) =
      propIndicator (IsCoreArithmeticEqZeroPred28 (IsCoreArithmeticIffPred4 (some h) Fin.castSucc) θ) * propIndicator (IsCoreArithmeticEqZeroPred28 (IsCoreArithmeticIffPred4 (some h) Fin.castSucc) θ) := by
    rw [tensor_liouville_eq_zero_lem_10, and_self]
  simp only [e, Fintype.prod_bool]
  conv_rhs => rw [matrix_eq_zero_lem_168]
  ring

lemma sum_prod_eq_lem_148 (m) : ∑ θ, ∑ σ, ∏ b, coreArithmeticDef_2914 S b (coreArithmeticDef_2350 m) θ (y b) σ t =
    m.elim (hat S.P · (coreArithmeticDef_1436 y t)) (S.G · (coreArithmeticDef_1436 y t)) := by
  rw [Finset.sum_comm]
  rcases m with c | h
  · have e : ∀ σ₀ : PolynomialRingsNs1658 x w → F, ∑ θ, ∏ b, coreArithmeticDef_2914 S b (coreArithmeticDef_2350 (.inl c)) θ (y b) σ₀ t = propIndicator (IsCoreArithmeticEqZeroPred40 (coreArithmeticDef_1318 c) σ₀) *
        ∑ θ, ∏ b, coreArithmeticDef_520 S c b θ (y b) (fun q => σ₀ (coreArithmeticDef_1942 c q)) (fun q => σ₀ (sumDef_330 c q)) t := fun σ₀ => by
      rw [sum_prod_eq_lem_166 S y (fun _ => σ₀) t c, Fintype.prod_bool, tensor_liouville_eq_zero_lem_10, and_self]
    rw [Finset.sum_congr rfl fun σ₀ _ => e σ₀, sum_eq_lem_1118 c fun f t₁ => ∑ θ, ∏ b, coreArithmeticDef_520 S c b θ (y b) f t₁ t,
      Sum.elim_inl, ← sum_prod_eq_lem_140]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  · have e : ∀ σ₀ : PolynomialRingsNs1658 x w → F, ∑ θ, ∏ b, coreArithmeticDef_2914 S b (coreArithmeticDef_2350 (.inr h)) θ (y b) σ₀ t =
        propIndicator (IsCoreArithmeticEqZeroPred40 0 σ₀) * S.G h (coreArithmeticDef_1436 y t) := fun σ₀ => by
      rw [sum_prod_eq_lem_36 S y (fun _ => σ₀) t h, Fintype.prod_bool, tensor_liouville_eq_zero_lem_10, and_self]
    rw [Finset.sum_congr rfl fun σ₀ _ => e σ₀, core_arithmetic_le_of_sum_lem_20, Sum.elim_inr]

abbrev prodDef_70 (x w : ℕ) (h : Bool) : Bool × (CoreArithmeticNs1946 x w ⊕ PolynomialRingsNs1658 x w) ⊕ Bool × CoreArithmeticNs1946 x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h

lemma prod_eq_lem_516 (h : Bool) (m : Bool × Fin (x + 2) → F) :
    CutOutInWeight (prodDef_70 x w h) 0 fun Y => ∏ b, propIndicator (IsCoreArithmeticEqZeroPred40 m fun q => Y (.inl (b, .inr q))) := by
  refine (CutOutInWeight.sum_prod_mem_of_mvpoly_poly_lem (b := fun _ => 0) fun b => ?_).mono (by simp)
  refine CutOutInWeight.congr ((CutOutInWeight.sum_prod_mem_of_mvpoly_poly_lem (b := fun _ => 0) fun q : PolynomialRingsNs1658 x w =>
    CutOutInWeight.core_arithmetic_eq_lem_236 (T := fun Y => propIndicator (m (q.1, q.2.1) = 0 → Y (.inl (b, .inr q)) = 0))
      (prodDef_70 x w h (.inl (b, .inr q))) fun Y Y' e => by simp only [e _ rfl]).mono (by simp)) fun Y => ?_
  rw [prod_eq_lem_438]; rfl

lemma sum_prod_eq_lem_116 (h : Bool) (c : Fin (x + 1)) : CutOutInWeight (prodDef_70 x w h) ((x + 1 - IsSubmoduleIffPred c h) * w + w) fun Y =>
    ∑ θ, ∏ b, coreArithmeticDef_520 S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (coreArithmeticDef_1942 c q))))
      (fun q => Y (.inl (b, .inr (sumDef_330 c q)))) fun q => Y (.inr q) := by
  refine (sum_eq_lem_2196 (b := (↑x + 1 - ↑↑(IsSubmoduleIffPred c h)) * ↑w) fun θ => ?_).mono (by simp)
  have B := core_arithmetic_eq_lem_13878 (sd := prodDef_70 x w h) (fun q => .inl (true, .inl q)) (fun q => .inl (true, .inr (coreArithmeticDef_1942 c q)))
    (fun q => .inl (true, .inr (sumDef_330 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun a b d => S.P c 2 (fun k => θ ((), k)) a b d
  cases h
  · have A := fun f₀ : CoreArithmeticNs1946 c w → F =>
      (core_arithmetic_eq_lem_20982 (sd := prodDef_70 x w false) (fun q => .inr (false, q)) (fun q => .inl (false, .inr (sumDef_330 c q))) true
        (fun _ => rfl) (fun _ => rfl) fun a d => S.P c 1 (fun k => θ ((), k)) a f₀ d).mul
      (core_arithmetic_eq_lem_13878 (sd := prodDef_70 x w false) (fun q => .inl (false, .inl q)) (fun q => .inr (true, q))
        (fun q => .inl (false, .inr (coreArithmeticDef_1942 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        fun a b d => ∑ t₀ : CoreArithmeticNs1946 (x + 1 - c) w → F, S.P c 0 (fun k => θ ((), k)) a f₀ t₀ * S.P c 3 (fun k => θ ((), k)) b d t₀)
    refine CutOutInWeight.congr (((sum_eq_lem_2196 A).mul B).mono ?_) fun Y => ?_
    · simp only [IsSubmoduleIffPred, Bool.cond_false, CoreArithmeticNs1946, Fintype.card_prod, Fintype.card_fin]
      push_cast [Nat.cast_sub (show (c : ℕ) ≤ x + 1 by omega)]
      exact le_of_eq (by ring)
    · simp only [Fintype.prod_bool, coreArithmeticDef_520, Bool.cond_true, Bool.cond_false, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun t₀ _ => by ring
  · have A := fun t₀ : CoreArithmeticNs1946 (x + 1 - c) w → F =>
      (core_arithmetic_eq_lem_20982 (sd := prodDef_70 x w true) (fun q => .inr (true, q)) (fun q => .inl (false, .inr (coreArithmeticDef_1942 c q))) true
        (fun _ => rfl) (fun _ => rfl) fun a d => S.P c 3 (fun k => θ ((), k)) a d t₀).mul
      (core_arithmetic_eq_lem_13878 (sd := prodDef_70 x w true) (fun q => .inl (false, .inl q)) (fun q => .inr (false, q))
        (fun q => .inl (false, .inr (sumDef_330 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        fun a b d => ∑ f₀ : CoreArithmeticNs1946 c w → F, S.P c 0 (fun k => θ ((), k)) a f₀ t₀ * S.P c 1 (fun k => θ ((), k)) b f₀ d)
    refine CutOutInWeight.congr (((sum_eq_lem_2196 A).mul B).mono ?_) fun Y => ?_
    · simp only [IsSubmoduleIffPred, Bool.cond_true, CoreArithmeticNs1946, Fintype.card_prod, Fintype.card_fin]
      push_cast [Nat.cast_sub (show (c : ℕ) ≤ x + 1 by omega)]
      exact le_of_eq (by ring)
    · simp only [Fintype.prod_bool, coreArithmeticDef_520, Bool.cond_true, Bool.cond_false, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun t₀ _ => by ring

lemma core_arithmetic_eq_lem_1716 (h : Bool) (G : (Fin 4 → CoreArithmeticNs1946 x w → F) → ConvexMeasureNs1494) : CutOutInWeight (prodDef_70 x w h) (x * w) fun Y =>
    G (coreArithmeticDef_1436 (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  refine (CutOutInWeight.congr (core_arithmetic_eq_lem_1282 (T := fun u Y => G (coreArithmeticDef_1436 (fun b q => Y (.inl (b, .inl q)))
      fun q => if q.1 = h then u q.2 else Y (.inr q))) (fun q : CoreArithmeticNs1946 x w => .inr (h, q)) true (by simp [prodDef_70])
      fun u => CutOutInWeight.core_arithmetic_eq_lem_236 false fun Y Y' e => ?_) fun Y => ?_).mono (by simp [CoreArithmeticNs1946])
  · have e1 : (fun b q => Y (.inl (b, .inl q))) = fun b q => Y' (.inl (b, .inl q)) :=
      funext₂ fun b q => e _ rfl
    have e2 : (fun q : Bool × CoreArithmeticNs1946 x w => if q.1 = h then u q.2 else Y (.inr q)) =
        fun q => if q.1 = h then u q.2 else Y' (.inr q) :=
      funext fun q => by
        by_cases hq : q.1 = h
        · simp [hq]
        · simp only [hq, ↓reduceIte]; exact e _ (by simp [prodDef_70, hq])
    simp only [e1, e2]
  · congr 2
    funext q
    split_ifs with hq
    · subst hq; rfl
    · rfl

lemma core_arithmetic_eq_lem_17580 [Nonempty ι] (hs : w ≤ s) (b : Bool) {u : (ι → F) → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F}
    {θ : (ι → F) → (Bool ⊕ Fin (x + 1)) × Fin w → F} {y : (ι → F) → CoreArithmeticNs1946 x w → F} {σ : (ι → F) → PolynomialRingsNs1658 x w → F}
    {t : (ι → F) → Bool × CoreArithmeticNs1946 x w → F} (hu : ∀ k, LinearRecurrenceNs152 (u · k)) (hθ : ∀ k, LinearRecurrenceNs152 (θ · k)) (hy : ∀ k, LinearRecurrenceNs152 (y · k))
    (hσ : ∀ k, LinearRecurrenceNs152 (σ · k)) (ht : ∀ k, LinearRecurrenceNs152 (t · k)) :
    CoreArithmeticNs3620 D i (1000 * (x + 2) ^ 2 * (s + 1)) fun z => coreArithmeticDef_2914 S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((core_arithmetic_eq_lem_19618 (a := fun z j => u z (.inl j)) (fun k => hu _) hθ).mul
    (CoreArithmeticNs3620.core_arithmetic_eq_lem_2 (card_eq_lem_458 fun q : PolynomialRingsNs1658 x w => tensor_liouville_eq_lem_718 (hu (.inr (q.1, q.2.1))) (hσ q) (hu (.inr (q.1, q.2.1)))
      fun a b _ => a = 0 → b = 0))).mul (core_arithmetic_eq_lem_22772 (s := (x + 4) * s) (tensorLiouvilleDef_48 := coreArithmeticDef_2350) hu fun m => ?_)).mono ?_ fun z => rfl
  · rcases m with c | h
    · exact core_arithmetic_eq_lem_5938 S hs c b (fun k => hθ (.inr (Fin.last x), k.2)) hy (fun k => hσ _) (fun k => hσ _) ht
    · exact core_arithmetic_eq_lem_5502 S hs h b (fun k => hθ (.inr k.1.castSucc, k.2)) hy ht
  · have := card_le_lem_810 (x := x) (w := w)
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod] at this ⊢
    generalize Fintype.card ((c : Fin (x + 2)) × CoreArithmeticNs1946 c w) = K at this ⊢
    nlinarith [Nat.mul_le_mul_left ((x + 2) * (x + 2)) hs, Nat.mul_le_mul_left (x + 3) hs, Nat.zero_le (x * x * s),
      Nat.zero_le (x * s), Nat.zero_le (x * x)]

lemma core_arithmetic_le_lem_3024 (c : Fin (x + 1)) (h : Bool) : wt (fun c' => coreArithmeticDef_1318 c (h, c')) ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, coreArithmeticDef_1318, core_arithmetic_iff_lem_48] at ha hb
  exact ha.symm.trans hb

private lemma core_arithmetic_eq_lem_23038 {c θ y f₁ t₁ t} :
    coreArithmeticDef_520 S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
private lemma core_arithmetic_eq_lem_11668 {h z y t} : IsCoreArithmeticLePred424 S h true z y t = propIndicator (z = y) := (rfl)
private lemma core_arithmetic_le_lem_5838 {u θ y σ t t'} : coreArithmeticDef_2914 S true u θ y σ t = coreArithmeticDef_2914 S true u θ y σ t' := by
  simp only [coreArithmeticDef_2914, core_arithmetic_eq_lem_23038, core_arithmetic_eq_lem_11668]

include S in
theorem core_arithmetic_eq_lem_24824 (hs : w ≤ s) : IsCoreArithmeticExistsPred264 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have G : ∀ b, CoreArithmeticNs3620 D i (1000 * (x + 2) ^ 2 * (s + 1)) fun v : (((Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2)) ⊕
      (Bool ⊕ Fin (x + 1)) × Fin w) ⊕ (CoreArithmeticNs1946 x w ⊕ PolynomialRingsNs1658 x w) ⊕ Bool × CoreArithmeticNs1946 x w → F =>
      coreArithmeticDef_2914 S b (fun j => v (.inl (.inl j))) (fun j => v (.inl (.inr j))) (fun q => v (.inr (.inl (.inl q))))
        (fun q => v (.inr (.inl (.inr q)))) fun q => v (.inr (.inr q)) :=
    fun b => core_arithmetic_eq_lem_17580 S hs b (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
      fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  refine ⟨fun b v => coreArithmeticDef_2914 S b (fun j => v (.inl (.inl j))) (fun j => v (.inl (.inr j))) (fun q => v (.inr (.inl (.inl q))))
    (fun q => v (.inr (.inl (.inr q)))) fun q => v (.inr (.inr q)), fun b => (G b).1, fun b v => (G b).2 v,
    fun u y t t' => core_arithmetic_le_lem_5838 S, fun b a m θ y σ t hA => ?_, fun y t => ?_, fun h a m => ?_⟩
  · change coreArithmeticDef_2914 S b (Sum.elim a m) θ y σ t ≠ 0 at hA
    obtain ⟨matrix_eq_zero_lem_168, hD, mvpolyPolyDef_182, hmo⟩ := core_arithmetic_exists_lem_714 S hA
    refine ⟨fun j k hj => matrix_eq_zero_lem_168 (j, k) (.inl hj), fun h c k hm => hD (h, ⟨c, k⟩) hm, ?_⟩
    rcases mvpolyPolyDef_182 with c | h <;> obtain ⟨rfl, rfl⟩ := core_arithmetic_eq_lem_10440 hmo
    · exact ⟨core_arithmetic_le_lem_3024 c, by rw [core_arithmetic_eq_zero_lem_686]; omega, by rw [core_arithmetic_eq_of_inj_lem_36 none (fun _ _ _ => rfl), core_arithmetic_eq_zero_lem_686]; simp⟩
    · exact ⟨fun _ => by simp [wt], by rw [inj_eq_lem_428], by rw [core_arithmetic_eq_of_inj_lem_36 (some h) (Fin.castSucc_injective x), inj_eq_lem_428]; simp⟩
  · have hI : (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) ↔ (coreArithmeticDef_1436 y t 0 = coreArithmeticDef_1436 y t 2 ∧ coreArithmeticDef_1436 y t 1 = coreArithmeticDef_1436 y t 3) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h1, funext h2⟩, fun ⟨h1, h2⟩ => ⟨h1, congrFun h2⟩⟩
    rw [propext hI]
    refine (congrArg (CoreArithmeticNs1322 D i p _) (funext fun st => ?_)).mpr (S.det_eq_lem_342 (coreArithmeticDef_1436 y t))
    calc _ = ∑ a, ∑ m, propIndicator (IsCoreArithmeticEqPred2872 a st) * ∑ θ, ∑ σ, ∏ b, coreArithmeticDef_2914 S b (Sum.elim a m) θ (y b) σ t :=
          Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; rfl
      _ = ∑ u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F,
          propIndicator (IsCoreArithmeticEqPred2872 (fun j => u (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, coreArithmeticDef_2914 S b u θ (y b) σ t :=
          (sum_eq_lem_2580 fun u => propIndicator (IsCoreArithmeticEqPred2872 (fun j => u (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, coreArithmeticDef_2914 S b u θ (y b) σ t).symm
      _ = ∑ mvpolyPolyDef_182, propIndicator (IsCoreArithmeticEqPred2872 (fun j => coreArithmeticDef_2350 mvpolyPolyDef_182 (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, coreArithmeticDef_2914 S b (coreArithmeticDef_2350 mvpolyPolyDef_182) θ (y b) σ t :=
          sum_eq_of_inj_lem_28 inj_abs_eq_lem_26 fun u hu => by
            obtain ⟨θ, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hu)
            obtain ⟨σ, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
            obtain ⟨-, -, mvpolyPolyDef_182, hmo⟩ := core_arithmetic_exists_lem_714 S (Finset.prod_ne_zero_iff.1 h2 true (Finset.mem_univ _))
            exact ⟨mvpolyPolyDef_182, hmo⟩
      _ = ∑ c, propIndicator (none = st) * hat S.P c (coreArithmeticDef_1436 y t) + ∑ h, propIndicator (some h = st) * S.G h (coreArithmeticDef_1436 y t) := by
          rw [Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun c _ => ?_
            rw [sum_prod_eq_lem_148]
            exact congrArg (· * _) (core_arithmetic_eq_lem_7614 (core_arithmetic_iff_lem_82 (t := none) (e := fun _ : Unit => Fin.last x)))
          · refine Finset.sum_congr rfl fun h _ => ?_
            rw [sum_prod_eq_lem_148]
            exact congrArg (· * _) (core_arithmetic_eq_lem_7614 (core_arithmetic_iff_lem_82 (t := some h) (e := Fin.castSucc)))
      _ = _ := sum_eq_lem_118 st _ _
  · by_cases hu : ∃ mvpolyPolyDef_182, Sum.elim a m = coreArithmeticDef_2350 mvpolyPolyDef_182
    · obtain ⟨c | h', hmo⟩ := hu <;> obtain ⟨rfl, rfl⟩ := core_arithmetic_eq_lem_10440 hmo
      · refine CutOutInWeight.congr (((prod_eq_lem_516 h (coreArithmeticDef_1318 c)).mul (sum_prod_eq_lem_116 S h c)).mono ?_) fun Y =>
          sum_prod_eq_lem_166 S (fun b q => Y (.inl (b, .inl q))) (fun b q => Y (.inl (b, .inr q))) (fun q => Y (.inr q)) c
        have e : (∑ c' : Fin (x + 2), if coreArithmeticDef_1318 c (h, c') = 1 then ((c' : ℕ) * w : ℝ) else 0) = (IsSubmoduleIffPred c h : ℕ) * w := by
          simp only [coreArithmeticDef_1318, core_arithmetic_iff_lem_48]
          rw [Finset.sum_ite_eq]
          simp
        rw [e]
        exact le_of_eq (by ring)
      · refine CutOutInWeight.congr (((prod_eq_lem_516 h 0).mul (core_arithmetic_eq_lem_1716 h (S.G h'))).mono ?_) fun Y =>
          sum_prod_eq_lem_36 S (fun b q => Y (.inl (b, .inl q))) (fun b q => Y (.inl (b, .inr q))) (fun q => Y (.inr q)) h'
        simp
    · refine CutOutInWeight.congr CutOutInWeight.mvpoly_poly_eq_lem_20 fun Y => Finset.sum_eq_zero fun θ _ => Finset.prod_eq_zero (Finset.mem_univ true) ?_
      by_contra coeff_ne_zero_of_val_lem
      exact hu (core_arithmetic_exists_lem_714 S coeff_ne_zero_of_val_lem).2.2

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2606
