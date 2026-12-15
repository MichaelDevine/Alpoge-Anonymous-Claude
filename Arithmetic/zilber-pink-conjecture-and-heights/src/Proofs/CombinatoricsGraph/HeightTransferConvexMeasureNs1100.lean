module

public import Proofs.CombinatoricsGraph.PlaquetteModelsArtinGaloisExistsPart2
public import Proofs.TensorLiouville.PlaquetteModelsTensorLiouvilleEqPart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.HeightTransfer
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev ConvexMeasureNs1100 (R : Type) (w : ℕ) := R ⊕ R × Fin w
abbrev PolynomialRingsNs1906 (R : Type) := Bool ⊕ Bool × Option R
abbrev coreArithmeticDef_830 (R : Type) (τ : ℕ) := Option (Bool × Option R) ⊕ Fin τ
abbrev coreArithmeticDef_2398 (R : Type) (τ w : ℕ) := (Bool ⊕ coreArithmeticDef_830 R τ) ⊕ Fin w
abbrev MatrixLinearNs1324 (τ : ℕ) (L : Type) := Option (Bool × Fin τ) ⊕ Bool × L
abbrev CombinatoricsGraphNs720 (R : Type) (k w : ℕ) (L : Type) := Bool × Fin 3 × Fin k ⊕ L ⊕ Bool × ConvexMeasureNs1100 R w

variable {R L : Type} [Fintype R] [Fintype L] {k τ w s : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3
    × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (ConvexMeasureNs1100 R w ⊕ Bool × L → F) → ConvexMeasureNs1494)

def coreArithmeticDef_106 (u : Bool × Fin 3 × Fin k → F) (b i) := matrixDef_726 fun j => u (b, i, j)
def IsCoreArithmeticLtPred24 (e : ℕ) (u : Bool × Fin 3 × Fin k → F) : Option (Bool × Bool) → F :=
  (·.elim (propIndicator (coreArithmeticDef_106 u false 0 < e)) fun p => propIndicator (cond p.2 (coreArithmeticDef_106 u false 1 < coreArithmeticDef_106 u p.1 2) (coreArithmeticDef_106 u p.1 2 <
    coreArithmeticDef_106 u false 1)))
def coreArithmeticDef_2874 (u : Bool × Fin 3 × Fin k → F) (s : Bool) (g : F) (i : Fin τ) : F :=
  if g = 1 then Function.extend e₁ (fun q => u (false, cond q.1 1 0, q.2)) 0 i
  else Function.extend e₁ (fun q => u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i
def artinGaloisDef_450 (c : Option (Bool × Fin τ) → F) (u : Bool × Fin 3 × Fin k → F) (m : Bool × ConvexMeasureNs1100 R w → F)
    (g : Option (Bool × Bool) → F) : PolynomialRingsNs1906 R → coreArithmeticDef_2398 R τ w → F := Sum.elim
  (fun b => Sum.elim (Sum.elim (cond · (c none) (propIndicator b)) (Sum.elim (propIndicator <| none = ·) fun i => c (b,
    i)))
    (Function.extend e₂ (fun p => u (b, p)) 0))
  fun p => Sum.elim
    (Sum.elim (cond · ((g (p.1, true) + g (p.1, false)) * p.2.elim 1 fun j => m (p.1, .inl j)) (g
      (p.1, true)))
      (Sum.elim (propIndicator <| some p = ·) (coreArithmeticDef_2874 e₁ u p.1 (g (p.1, true)))))
    (p.2.elim (Function.extend e₃ (fun j => m (p.1, .inl j)) 0) fun j i => m (p.1, .inr (j, i)))
def coreArithmeticDef_1732 (g g' : F) (m : ConvexMeasureNs1100 R w → F) (x : Bool × L → F) : ConvexMeasureNs1494 :=
  if g = 1 then A true (Sum.elim m x) else if g' = 1 then A false (Sum.elim m x)
  else propIndicator (m = 0 ∧ (fun i => x (false, i)) = fun i => x (true, i))
def IsCoreArithmeticPropPred34 (e : ℕ) (c : Option (Bool × Fin τ) → F) (y : PolynomialRingsNs1906 R × coreArithmeticDef_2398 R τ w → F) (u : Bool × Fin 3 ×
    Fin k → F)
    (m : Bool × ConvexMeasureNs1100 R w → F) : Prop :=
  (∀ p, y p = artinGaloisDef_450 e₁ e₂ e₃ c u m (IsCoreArithmeticLtPred24 e u) p.1 p.2) ∧ MatrixLinearNs1560 e (coreArithmeticDef_106 u true) (coreArithmeticDef_106 u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))
def coreArithmeticDef_22 (e : ℕ) (x : MatrixLinearNs1324 τ L ⊕ PolynomialRingsNs1906 R × coreArithmeticDef_2398 R τ w → F) (u : Bool × Fin 3 × Fin k → F) (v : L → F)
    (m : Bool × ConvexMeasureNs1100 R w → F) : ConvexMeasureNs1494 :=
  propIndicator (IsCoreArithmeticPropPred34 e₁ e₂ e₃ e (fun i => x (.inl (.inl i))) (fun p => x (.inr p)) u m) *
    ∏ s, coreArithmeticDef_1732 A (IsCoreArithmeticLtPred24 e u (s, true)) (IsCoreArithmeticLtPred24 e u (s, false)) (fun j => m (s, j))
      fun p => if p.1 = s then x (.inl (.inr p)) else v p.2
def CombinatoricsGraphNs1088 (e : ℕ) (x : MatrixLinearNs1324 τ L ⊕ PolynomialRingsNs1906 R × coreArithmeticDef_2398 R τ w → F) : ConvexMeasureNs1494 := ∑ u, ∑ v, ∑ m, coreArithmeticDef_22 e₁ e₂ e₃ A e x u v m

lemma core_arithmetic_eq_lem_10364 {ι : Type} [Nonempty ι] (hA : ∀ b, TensorLiouvilleNs122 s (A b)) {g g' : (ι → F) → F} {m : (ι → F) → ConvexMeasureNs1100
    R w → F}
    {x : (ι → F) → Bool × L → F} (hg : LinearRecurrenceNs152 g) (hg' : LinearRecurrenceNs152 g') (hm : ∀ j, LinearRecurrenceNs152 (m · j)) (hx : ∀ j, LinearRecurrenceNs152
      (x · j)) :
    TensorLiouvilleNs122 (10 * s + 10 * (10 * s + 10 * (card (ConvexMeasureNs1100 R w) + card L))) fun z => coreArithmeticDef_1732 A (g z) (g' z) (m z)
      (x z) := by
  have hy : ∀ i, LinearRecurrenceNs152 fun z => Sum.elim (m z) (x z) i := Sum.rec hm hx
  exact tensor_liouville_eq_lem_960 (core_arithmetic_eq_lem_6644 hg ((hA true).comp hy) (core_arithmetic_eq_lem_6644 hg' ((hA false).comp hy)
    (tensor_liouville_eq_lem_780 (core_arithmetic_eq_lem_4814 (K := ConvexMeasureNs1100 R w) hm fun _ => LinearRecurrenceNs152.const 0)
      (core_arithmetic_eq_lem_4814 (K := L) (fun i => hx (false, i)) fun i => hx (true, i))))) fun z => rfl

lemma core_arithmetic_eq_lem_19814 {ι : Type} {e : ℕ} (he : e < 2 ^ k) (r : Bool × Fin 3 × Fin k → ι) :
    CoreArithmeticNs2252 (card (Option (Bool × Bool)) * (5 * k + 1)) fun x : ι → F => IsCoreArithmeticLtPred24 e fun p => x (r p) := by
  letI := Val.witt_subspace_exists_lem_2
  have hc : ∀ {a b : (ι ⊕ Option (Bool × Bool) → F) → Fin k → F} (o), (∀ i, LinearRecurrenceNs152 (a · i)) →
      (∀ i, LinearRecurrenceNs152 (b · i)) → TensorLiouvilleNs122 (5 * k + 1) fun x => propIndicator (x (.inr o) = propIndicator (matrixDef_726 (a x) < matrixDef_726 (b x))) :=
    fun o ha hb => tensor_liouville_eq_lem_960 (TensorLiouvilleNs80.TensorLiouvilleStruct24 k ha hb (LinearRecurrenceNs152.const 0) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr o))) fun x =>
      core_arithmetic_eq_lem_7614 <| core_arithmetic_iff_lem_458.trans <| iff_congr Iff.rfl
        ⟨Or.inl, fun h => h.resolve_right fun h' => absurd h'.2 (by decide)⟩
  refine tensor_liouville_eq_lem_960 (card_eq_lem_458 fun o => ?_) fun x => core_arithmetic_eq_lem_7614 funext_iff
  rcases o with _ | ⟨b, _ | _⟩ <;> simp only [IsCoreArithmeticLtPred24, coreArithmeticDef_106, cond, Option.elim]
  · simpa only [abs_le_lem_134 he] using hc (a := fun x j => x (.inl (r (false, 0, j))))
      (b := fun _ => normDef_18 k e) none (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.const _
  all_goals exact hc _ (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _

lemma core_arithmetic_eq_lem_24668 {ι : Type} (rc : Option (Bool × Fin τ) → ι) (finrank_exists_lem_34 : Bool × Fin 3 × Fin k → ι) (core_arithmetic_eq_lem_13686 :
    Bool × ConvexMeasureNs1100 R w → ι)
    (polynomial_rings_eq_lem_3886 : Option (Bool × Bool) → ι) (o : ι) (p : PolynomialRingsNs1906 R × coreArithmeticDef_2398 R τ w) : TensorLiouvilleNs122 128 fun x : ι → F => propIndicator (x
      o =
      artinGaloisDef_450 e₁ e₂ e₃ (fun i => x (rc i)) (fun i => x (finrank_exists_lem_34 i)) (fun i => x (core_arithmetic_eq_lem_13686 i)) (fun i => x (polynomial_rings_eq_lem_3886 i))
        p.1 p.2) := by
  haveI : Nonempty ι := ⟨o⟩
  have hl : ∀ {f : (ι → F) → F}, LinearRecurrenceNs152 f → TensorLiouvilleNs122 128 fun x : ι → F => propIndicator (x o = f x) := fun hf =>
    core_arithmetic_eq_lem_21330 (LinearRecurrenceNs152.polynomialRingsDef_42 o) hf (LinearRecurrenceNs152.const 0) (LinearRecurrenceNs152.const 0) fun a b _ _ => a = b
  obtain ⟨b | ⟨b, _ | r⟩, ((_ | _) | t | i) | j⟩ := p
  all_goals try simp only [artinGaloisDef_450, coreArithmeticDef_2874, Sum.elim_inl, Sum.elim_inr, cond, Option.elim]
  all_goals first
    | exact hl (by first | exact LinearRecurrenceNs152.polynomialRingsDef_42 _ | exact LinearRecurrenceNs152.const _ | exact core_arithmetic_eq_lem_1482 _ _ _)
    | exact core_arithmetic_eq_lem_21330 (LinearRecurrenceNs152.polynomialRingsDef_42 o) (LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _) (by first | exact LinearRecurrenceNs152.polynomialRingsDef_42 _ | exact LinearRecurrenceNs152.const _)
        fun a b c e => a = (b + c) * e
    | exact core_arithmetic_eq_lem_21330 (LinearRecurrenceNs152.polynomialRingsDef_42 o) (LinearRecurrenceNs152.polynomialRingsDef_42 _) (core_arithmetic_eq_lem_1482 _ _ _) (core_arithmetic_eq_lem_1482 _ _ _)
        fun a b c e => a = if b = 1 then c else e

lemma core_arithmetic_lt_lem_158 {ι : Type} {e : ℕ} (he : e < 2 ^ k) (finrank_exists_lem_34 : Bool × Fin 3 × Fin k → ι) (g : ι) :
    ∃ Φ : (ι → F) → ConvexMeasureNs1494, TensorLiouvilleNs122 (200 * k + 100) Φ ∧ ∀ x, x g = propIndicator (coreArithmeticDef_106 (fun i => x (finrank_exists_lem_34 i)) false 0 < e) →
      Φ x = propIndicator (MatrixLinearNs1560 e (coreArithmeticDef_106 (fun i => x (finrank_exists_lem_34 i)) true) (coreArithmeticDef_106 (fun i => x (finrank_exists_lem_34 i)) false)) := by
  haveI : Nonempty ι := ⟨g⟩
  have h0 : matrixDef_726 (normDef_18 k 0) = 0 := abs_le_lem_134 (Nat.two_pow_pos k)
  have h1 : (1 : F).val = 1 := rfl
  have l : ∀ b i, ∀ j : Fin k, LinearRecurrenceNs152 fun x : ι → F => x (finrank_exists_lem_34 (b, i, j)) := fun _ _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have c : ∀ n, ∀ j : Fin k, LinearRecurrenceNs152 fun _ : ι → F => normDef_18 k n j := fun _ _ => LinearRecurrenceNs152.const _
  refine ⟨_, tensor_liouville_eq_lem_548 ((core_arithmetic_eq_lem_4814 (l false 0) (l true 0)).mul (core_arithmetic_eq_lem_6644 (LinearRecurrenceNs152.polynomialRingsDef_42 g)
    ((TensorLiouvilleStruct14 k (l true 1) (c 0) (l false 1) (LinearRecurrenceNs152.const 1)).core_arithmetic_eq_lem_264
      (TensorLiouvilleStruct14 k (l false 2) (c 0) (l true 2) (LinearRecurrenceNs152.const 1)))
    ((core_arithmetic_eq_lem_4814 (l false 0) (c e)).core_arithmetic_eq_lem_264 ((core_arithmetic_eq_lem_4814 (l false 1) (c 0)).core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_4814 (l true 2) (c 0))))))
    (by simp; omega), fun x hx => ?_⟩
  rw [core_arithmetic_eq_lem_15616, tensor_liouville_eq_zero_lem_10]
  refine core_arithmetic_eq_lem_7614 ?_
  simp only [hx, core_arithmetic_iff_lem_890, MatrixLinearNs1560, coreArithmeticDef_106, ← inj_eq_lem_192.eq_iff, abs_le_lem_134 he, h0, h1, add_zero]
  omega

lemma core_arithmetic_prop_lem_3148 (hA : ∀ b, TensorLiouvilleNs122 s (A b)) {e : ℕ} (he : e < 2 ^ k) :
    TensorLiouvilleNs122 (1000 * (s + card (PolynomialRingsNs1906 R × coreArithmeticDef_2398 R τ w) + card (CombinatoricsGraphNs720 R k w L) + 1)) (CombinatoricsGraphNs1088 e₁ e₂ e₃ A e) := by
  obtain ⟨Φ, hΦ, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_lt_lem_158 (ι := ((MatrixLinearNs1324 τ L ⊕ PolynomialRingsNs1906 R × coreArithmeticDef_2398 R τ w) ⊕ CombinatoricsGraphNs720 R k w L) ⊕
    Option (Bool × Bool)) he (fun i => .inl (.inr (.inl i))) (.inr none)
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 (tensor_liouville_prop_of_card_sum_lem (CoreArithmeticNs2252.use (core_arithmetic_eq_lem_19814 he fun p => .inr (.inl p)) (TensorLiouvilleNs122.mul (TensorLiouvilleNs122.mul
    (TensorLiouvilleNs122.mul (card_eq_lem_458 fun q => core_arithmetic_eq_lem_24668 e₁ e₂ e₃ (fun i => .inl (.inl (.inl (.inl i))))
      (fun i => .inl (.inr (.inl i))) (fun i => .inl (.inr (.inr (.inr i)))) .inr
      (.inl (.inl (.inr q))) q) hΦ) (card_eq_lem_458 fun q : Fin 3 × Fin k =>
      tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (.inl (.inl (.inl none))))) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (.inr (.inl (true, q)))))
        (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (.inr (.inl (false, q))))) fun a b c => a ≠ 1 → b = c))
    (card_prod_eq_lem_10 fun t => core_arithmetic_eq_lem_10364 A hA (m := fun z j => z (.inl (.inr (.inr (.inr (t, j))))))
      (x := fun z p => z (if p.1 = t then .inl (.inl (.inl (.inr p))) else
        .inl (.inr (.inr (.inl p.2)))))
      (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (some (t, true)))) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (some (t, false)))) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
      fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _))))
    fun x => ?_) ?_
  · simp only [CombinatoricsGraphNs1088, coreArithmeticDef_22, sum_eq_lem_2580, apply_ite, Sum.elim_inl, Sum.elim_inr]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun m _ => ?_
    rw [core_arithmetic_eq_lem_15176]
    · simp only [IsCoreArithmeticPropPred34, tensor_liouville_eq_zero_lem_10, and_assoc, imp_forall_iff, Sum.elim_inl, Sum.elim_inr]
    rfl
  · have hAx : card (CombinatoricsGraphNs720 R k w L) = 6 * k + card L + 2 * card (ConvexMeasureNs1100 R w) := by
      simp only [CombinatoricsGraphNs720, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    have h5 : card (Option (Bool × Bool)) = 5 := rfl
    have h3 : card (Fin 3 × Fin k) = 3 * k := by simp
    have h2 : card Bool = 2 := rfl
    rw [h5, h3, h2, hAx]
    omega

variable {D i : ℕ}
lemma core_arithmetic_le_lem_1020 (hA : ∀ b y, WittSubspaceNs1200 i (i + 1) (A b y) ∧ norm_integral_eq_of_measurable_lem D (A b y) ≤ 2 ^ (2 * s)) (g g' m x) :
    WittSubspaceNs1200 i (i + 1) (coreArithmeticDef_1732 A g g' m x) ∧ norm_integral_eq_of_measurable_lem D (coreArithmeticDef_1732 A g g' m x) ≤ 2 ^ (2 * s) := by
  unfold coreArithmeticDef_1732
  split_ifs
  exacts [hA _ _, hA _ _,
    ⟨(TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem, (convex_measure_le_lem_1518 _).trans (one_le_pow₀ (by norm_num))⟩]

lemma sum_le_lem_258 {B : Type} [Fintype B] {f : (B → F) → ConvexMeasureNs1494} {n : ℕ} (h : ∀ b, norm_integral_eq_of_measurable_lem D (f b) ≤ 2 ^ n) :
    norm_integral_eq_of_measurable_lem D (∑ b, f b) ≤ 2 ^ (card B + n) := by
  refine (sum_prod_le_lem_34 _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun b _ => h b).trans_eq ?_)
  simp [Fintype.card_fun, ZMod.card, pow_add, nsmul_eq_mul]
lemma prod_le_lem_148 {B : Type} [Fintype B] {f : B → ConvexMeasureNs1494} {n : ℕ} (h : ∀ b, norm_integral_eq_of_measurable_lem D (f b) ≤ 2 ^ n) :
    norm_integral_eq_of_measurable_lem D (∏ b, f b) ≤ 2 ^ (card B * n) := by
  refine (abs_prod_le_lem_24 _ _).trans
    ((Finset.prod_le_prod₀ (fun b _ => convex_measure_eq_zero_lem_728 _ _) fun b _ => h b).trans_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
lemma core_arithmetic_le_lem_2902 {p : Prop} {a : ConvexMeasureNs1494} : norm_integral_eq_of_measurable_lem D (propIndicator p * a) ≤ norm_integral_eq_of_measurable_lem D a := by
  exact card_le_of_matrix_lem_6.trans
    (by simpa using mul_le_mul_of_nonneg_right (convex_measure_le_lem_1518 (D := D) p) (convex_measure_eq_zero_lem_728 D a))

lemma core_arithmetic_le_lem_1768 (hA : ∀ b y, WittSubspaceNs1200 i (i + 1) (A b y) ∧ norm_integral_eq_of_measurable_lem D (A b y) ≤ 2 ^ (2 * s)) (e x) :
    WittSubspaceNs1200 i (i + 1) (CombinatoricsGraphNs1088 e₁ e₂ e₃ A e x) ∧ norm_integral_eq_of_measurable_lem D (CombinatoricsGraphNs1088 e₁ e₂ e₃ A e x) ≤ 2 ^ (card (CombinatoricsGraphNs720 R k w L) + 4 * s)
      := by
  unfold CombinatoricsGraphNs1088 coreArithmeticDef_22
  refine ⟨WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun u _ => WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun v _ => WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun m _ =>
    (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun b _ => (core_arithmetic_le_lem_1020 A hA _ _ _ _).1), ?_⟩
  refine (sum_le_lem_258 fun u => sum_le_lem_258 fun v => sum_le_lem_258 fun m => core_arithmetic_le_lem_2902.trans
    (prod_le_lem_148 fun b => (core_arithmetic_le_lem_1020 A hA _ _ _ _).2)).trans_eq ?_
  congr 1
  simp only [CombinatoricsGraphNs720, Fintype.card_sum, Fintype.card_bool]
  ring

end
end PlacedTensorLiouville.PlaquetteModels.HeightTransfer
