module

public import Proofs.CombinatoricsGraph.PlaquetteModelsArtinGaloisExists
public import Proofs.TensorLiouville.PlaquetteModelsTensorLiouvilleEq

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

variable {R L : Type} [Fintype R] [Fintype L] {k τ w s : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (ConvexMeasureNs1100 R w ⊕ Bool × L → F) → ConvexMeasureNs1494)

def coreArithmeticDef_106 (u : Bool × Fin 3 × Fin k → F) (b i) := matrixDef_726 fun j => u (b, i, j)
def IsCoreArithmeticLtPred24 (e : ℕ) (u : Bool × Fin 3 × Fin k → F) : Option (Bool × Bool) → F :=
  (·.elim (propIndicator (coreArithmeticDef_106 u false 0 < e)) fun p => propIndicator (cond p.2 (coreArithmeticDef_106 u false 1 < coreArithmeticDef_106 u p.1 2) (coreArithmeticDef_106 u p.1 2 < coreArithmeticDef_106 u false 1)))
def coreArithmeticDef_2874 (u : Bool × Fin 3 × Fin k → F) (s : Bool) (g : F) (i : Fin τ) : F :=
  if g = 1 then Function.extend e₁ (fun q => u (false, cond q.1 1 0, q.2)) 0 i
  else Function.extend e₁ (fun q => u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i
def artinGaloisDef_450 (c : Option (Bool × Fin τ) → F) (u : Bool × Fin 3 × Fin k → F) (m : Bool × ConvexMeasureNs1100 R w → F)
    (g : Option (Bool × Bool) → F) : PolynomialRingsNs1906 R → coreArithmeticDef_2398 R τ w → F := Sum.elim
  (fun b => Sum.elim (Sum.elim (cond · (c none) (propIndicator b)) (Sum.elim (propIndicator <| none = ·) fun i => c (b, i)))
    (Function.extend e₂ (fun p => u (b, p)) 0))
  fun p => Sum.elim
    (Sum.elim (cond · ((g (p.1, true) + g (p.1, false)) * p.2.elim 1 fun j => m (p.1, .inl j)) (g (p.1, true)))
      (Sum.elim (propIndicator <| some p = ·) (coreArithmeticDef_2874 e₁ u p.1 (g (p.1, true)))))
    (p.2.elim (Function.extend e₃ (fun j => m (p.1, .inl j)) 0) fun j i => m (p.1, .inr (j, i)))
def coreArithmeticDef_1732 (g g' : F) (m : ConvexMeasureNs1100 R w → F) (x : Bool × L → F) : ConvexMeasureNs1494 :=
  if g = 1 then A true (Sum.elim m x) else if g' = 1 then A false (Sum.elim m x)
  else propIndicator (m = 0 ∧ (fun i => x (false, i)) = fun i => x (true, i))
def IsCoreArithmeticPropPred34 (e : ℕ) (c : Option (Bool × Fin τ) → F) (y : PolynomialRingsNs1906 R × coreArithmeticDef_2398 R τ w → F) (u : Bool × Fin 3 × Fin k → F)
    (m : Bool × ConvexMeasureNs1100 R w → F) : Prop :=
  (∀ p, y p = artinGaloisDef_450 e₁ e₂ e₃ c u m (IsCoreArithmeticLtPred24 e u) p.1 p.2) ∧ MatrixLinearNs1560 e (coreArithmeticDef_106 u true) (coreArithmeticDef_106 u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))
def coreArithmeticDef_22 (e : ℕ) (x : MatrixLinearNs1324 τ L ⊕ PolynomialRingsNs1906 R × coreArithmeticDef_2398 R τ w → F) (u : Bool × Fin 3 × Fin k → F) (v : L → F)
    (m : Bool × ConvexMeasureNs1100 R w → F) : ConvexMeasureNs1494 :=
  propIndicator (IsCoreArithmeticPropPred34 e₁ e₂ e₃ e (fun i => x (.inl (.inl i))) (fun p => x (.inr p)) u m) *
    ∏ s, coreArithmeticDef_1732 A (IsCoreArithmeticLtPred24 e u (s, true)) (IsCoreArithmeticLtPred24 e u (s, false)) (fun j => m (s, j))
      fun p => if p.1 = s then x (.inl (.inr p)) else v p.2
def CombinatoricsGraphNs1088 (e : ℕ) (x : MatrixLinearNs1324 τ L ⊕ PolynomialRingsNs1906 R × coreArithmeticDef_2398 R τ w → F) : ConvexMeasureNs1494 := ∑ u, ∑ v, ∑ m, coreArithmeticDef_22 e₁ e₂ e₃ A e x u v m

lemma core_arithmetic_eq_lem_10364 {ι : Type} [Nonempty ι] (hA : ∀ b, TensorLiouvilleNs122 s (A b)) {g g' : (ι → F) → F} {m : (ι → F) → ConvexMeasureNs1100 R w → F}
    {x : (ι → F) → Bool × L → F} (hg : LinearRecurrenceNs152 g) (hg' : LinearRecurrenceNs152 g') (hm : ∀ j, LinearRecurrenceNs152 (m · j)) (hx : ∀ j, LinearRecurrenceNs152 (x · j)) :
    TensorLiouvilleNs122 (10 * s + 10 * (10 * s + 10 * (card (ConvexMeasureNs1100 R w) + card L))) fun z => coreArithmeticDef_1732 A (g z) (g' z) (m z) (x z) := by
  have host : ∀ b, TensorLiouvilleNs122 s fun z => A b (Sum.elim (m z) (x z)) := fun b =>
    (hA b).comp (by rintro (j | j); exacts [hm j, hx j])
  exact core_arithmetic_eq_lem_6644 hg (host _) (core_arithmetic_eq_lem_6644 hg' (host _) (tensor_liouville_eq_lem_780 (core_arithmetic_eq_lem_4814 hm fun _ => .const 0)
    (core_arithmetic_eq_lem_4814 (fun i => hx (false, i)) fun i => hx (true, i))))

lemma core_arithmetic_eq_lem_19814 {ι : Type} {e : ℕ} (he : e < 2 ^ k) (r : Bool × Fin 3 × Fin k → ι) :
    CoreArithmeticNs2252 (card (Option (Bool × Bool)) * (5 * k + 1)) fun x : ι → F => IsCoreArithmeticLtPred24 e fun p => x (r p) := by
  let _ := Val.witt_subspace_exists_lem_2
  have lt : ∀ {a b : (ι ⊕ Option (Bool × Bool) → F) → Fin k → F} o, (∀ i, LinearRecurrenceNs152 (a · i)) → (∀ i, LinearRecurrenceNs152 (b · i)) →
      TensorLiouvilleNs122 (5 * k + 1) fun x => propIndicator (x o = propIndicator (matrixDef_726 (a x) < matrixDef_726 (b x))) := fun o a b =>
    tensor_liouville_eq_lem_960 (TensorLiouvilleNs80.TensorLiouvilleStruct24 k a b (.const 0) (.polynomialRingsDef_42 o)) fun x => by simp [core_arithmetic_iff_lem_458]
  have IsSubmoduleAbsExistsPred58 : ∀ b i j, LinearRecurrenceNs152 fun x : ι ⊕ Option (Bool × Bool) → F => x (.inl (r (b, i, j))) := fun _ _ _ => .polynomialRingsDef_42 _
  refine tensor_liouville_eq_lem_960 (card_eq_lem_458 ?_) fun x => core_arithmetic_eq_lem_7614 funext_iff
  rintro (_ | ⟨s, _ | _⟩)
  exacts [tensor_liouville_eq_lem_960 (lt (b := fun _ => normDef_18 k e) _ (IsSubmoduleAbsExistsPred58 false 0) fun _ => .const _) fun x => by rw [abs_le_lem_134 he]; rfl,
    lt _ (IsSubmoduleAbsExistsPred58 s 2) (IsSubmoduleAbsExistsPred58 false 1), lt _ (IsSubmoduleAbsExistsPred58 false 1) (IsSubmoduleAbsExistsPred58 s 2)]

lemma core_arithmetic_eq_lem_24668 {ι : Type} (rc : Option (Bool × Fin τ) → ι) (finrank_exists_lem_34 : Bool × Fin 3 × Fin k → ι) (core_arithmetic_eq_lem_13686 : Bool × ConvexMeasureNs1100 R w → ι)
    (polynomial_rings_eq_lem_3886 : Option (Bool × Bool) → ι) (o : ι) (p : PolynomialRingsNs1906 R × coreArithmeticDef_2398 R τ w) : TensorLiouvilleNs122 128 fun x : ι → F => propIndicator (x o =
      artinGaloisDef_450 e₁ e₂ e₃ (fun i => x (rc i)) (fun i => x (finrank_exists_lem_34 i)) (fun i => x (core_arithmetic_eq_lem_13686 i)) (fun i => x (polynomial_rings_eq_lem_3886 i)) p.1 p.2) := by
  have : Nonempty ι := ⟨o⟩
  have c0 : LinearRecurrenceNs152 fun _ : ι → F => (0 : F) := .const _
  have v : ∀ {f : _ → F}, LinearRecurrenceNs152 f → TensorLiouvilleNs122 128 fun x => propIndicator (x o = f x) := fun h =>
    core_arithmetic_eq_lem_21330 (.polynomialRingsDef_42 o) h c0 c0 fun a b _ _ => a = b
  obtain ⟨b | ⟨s, t⟩, ((_ | _) | i | i) | i⟩ := p
  · exact v (.const _)
  · exact v (.polynomialRingsDef_42 _)
  · exact v (.const _)
  · exact v (.polynomialRingsDef_42 _)
  · exact v (core_arithmetic_eq_lem_1482 e₂ (fun p => finrank_exists_lem_34 (b, p)) i)
  · exact v (.polynomialRingsDef_42 _)
  · exact core_arithmetic_eq_lem_21330 (.polynomialRingsDef_42 _) (.polynomialRingsDef_42 _) (.polynomialRingsDef_42 _) (by cases t; exacts [.const _, .polynomialRingsDef_42 _]) fun a b c e => a = (b + c) * e
  · exact v (.const _)
  · exact core_arithmetic_eq_lem_21330 (.polynomialRingsDef_42 _) (.polynomialRingsDef_42 _) (core_arithmetic_eq_lem_1482 e₁ (fun q => finrank_exists_lem_34 (false, cond q.1 1 0, q.2)) i)
      (core_arithmetic_eq_lem_1482 e₁ (fun q => finrank_exists_lem_34 (cond q.1 (s, 2, q.2) (false, 0, q.2))) i) fun a b c e => a = if b = 1 then c else e
  · exact v (by cases t; exacts [core_arithmetic_eq_lem_1482 e₃ (fun j => core_arithmetic_eq_lem_13686 (s, .inl j)) i, .polynomialRingsDef_42 _])

lemma core_arithmetic_lt_lem_158 {ι : Type} {e : ℕ} (he : e < 2 ^ k) (finrank_exists_lem_34 : Bool × Fin 3 × Fin k → ι) (g : ι) :
    ∃ Φ : (ι → F) → ConvexMeasureNs1494, TensorLiouvilleNs122 (200 * k + 100) Φ ∧ ∀ x, x g = propIndicator (coreArithmeticDef_106 (fun i => x (finrank_exists_lem_34 i)) false 0 < e) →
      Φ x = propIndicator (MatrixLinearNs1560 e (coreArithmeticDef_106 (fun i => x (finrank_exists_lem_34 i)) true) (coreArithmeticDef_106 (fun i => x (finrank_exists_lem_34 i)) false)) := by
  have : Nonempty ι := ⟨g⟩
  have c0 : LinearRecurrenceNs152 fun _ : ι → F => (0 : F) := .const _
  have IsSubmoduleAbsExistsPred58 : ∀ b i j, LinearRecurrenceNs152 fun x : ι → F => x (finrank_exists_lem_34 (b, i, j)) := fun _ _ _ => .polynomialRingsDef_42 _
  refine ⟨_, tensor_liouville_eq_lem_548 ((core_arithmetic_eq_lem_4814 (IsSubmoduleAbsExistsPred58 false 0) (IsSubmoduleAbsExistsPred58 true 0)).mul (core_arithmetic_eq_lem_6644 (.polynomialRingsDef_42 g)
    (tensor_liouville_eq_lem_780 (TensorLiouvilleStruct14 k (IsSubmoduleAbsExistsPred58 true 1) (fun _ => c0) (IsSubmoduleAbsExistsPred58 false 1) (.const 1))
      (TensorLiouvilleStruct14 k (IsSubmoduleAbsExistsPred58 false 2) (fun _ => c0) (IsSubmoduleAbsExistsPred58 true 2) (.const 1)))
    (tensor_liouville_eq_lem_780 (core_arithmetic_eq_lem_4814 (IsSubmoduleAbsExistsPred58 false 0) fun i => .const (normDef_18 k e i))
      (tensor_liouville_eq_lem_780 (core_arithmetic_eq_lem_4814 (IsSubmoduleAbsExistsPred58 false 1) fun _ => c0) (core_arithmetic_eq_lem_4814 (IsSubmoduleAbsExistsPred58 true 2) fun _ => c0))))) (by simp; omega), fun x hx => ?_⟩
  have z : matrixDef_726 (fun _ : Fin k => (0 : F)) = 0 := by simp [Comp.inj_sum_eq_lem_4]
  rw [core_arithmetic_eq_lem_15616, tensor_liouville_eq_zero_lem_10, hx]
  refine core_arithmetic_eq_lem_7614 ?_
  simp only [← inj_eq_lem_192.eq_iff, z, abs_le_lem_134 he, MatrixLinearNs1560, coreArithmeticDef_106, core_arithmetic_iff_lem_890, ZMod.val_one]
  omega

lemma core_arithmetic_prop_lem_3148 (hA : ∀ b, TensorLiouvilleNs122 s (A b)) {e : ℕ} (he : e < 2 ^ k) :
    TensorLiouvilleNs122 (1000 * (s + card (PolynomialRingsNs1906 R × coreArithmeticDef_2398 R τ w) + card (CombinatoricsGraphNs720 R k w L) + 1)) (CombinatoricsGraphNs1088 e₁ e₂ e₃ A e) := by
  let ι := (MatrixLinearNs1324 τ L ⊕ PolynomialRingsNs1906 R × coreArithmeticDef_2398 R τ w) ⊕ CombinatoricsGraphNs720 R k w L
  let κ := ι ⊕ Option (Bool × Bool)
  let finrank_exists_lem_34 : Bool × Fin 3 × Fin k → κ := fun p => .inl (.inr (.inl p))
  obtain ⟨Φ, h1, h2⟩ := core_arithmetic_lt_lem_158 he finrank_exists_lem_34 (.inr none)
  have slots := card_eq_lem_458 fun p => core_arithmetic_eq_lem_24668 e₁ e₂ e₃ (ι := κ) (fun i => .inl (.inl (.inl (.inl i)))) finrank_exists_lem_34
    (fun p => .inl (.inr (.inr (.inr p)))) .inr (.inl (.inl (.inr p))) p
  have idle := card_eq_lem_458 fun p : Fin 3 × Fin k => tensor_liouville_eq_lem_718 (ι := κ) (.polynomialRingsDef_42 (.inl (.inl (.inl (.inl none)))))
    (.polynomialRingsDef_42 (finrank_exists_lem_34 (true, p))) (.polynomialRingsDef_42 (finrank_exists_lem_34 (false, p))) fun a b c => a ≠ 1 → b = c
  have core_arithmetic_prop_lem_2590 := card_prod_eq_lem_10 fun s : Bool => core_arithmetic_eq_lem_10364 A (ι := κ) hA (.polynomialRingsDef_42 (.inr (some (s, true))))
    (.polynomialRingsDef_42 (.inr (some (s, false)))) (m := fun x j => x (.inl (.inr (.inr (.inr (s, j)))))) (fun _ => .polynomialRingsDef_42 _)
    (x := fun x p => if p.1 = s then x (.inl (.inl (.inl (.inr p)))) else x (.inl (.inr (.inr (.inl p.2)))))
    fun p => by split_ifs <;> exact .polynomialRingsDef_42 _
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 (tensor_liouville_prop_of_card_sum_lem ((core_arithmetic_eq_lem_19814 he fun p => (.inr (.inl p) : ι)).use
    (((slots.mul h1).mul idle).mul core_arithmetic_prop_lem_2590))) fun x => ?_) (by simp; omega)
  simp only [sum_eq_lem_2580, CombinatoricsGraphNs1088, coreArithmeticDef_22]
  refine sum_congr rfl fun u _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [h2 _ rfl]
  simp only [Sum.elim_inl, Sum.elim_inr, finrank_exists_lem_34, tensor_liouville_eq_zero_lem_10, IsCoreArithmeticPropPred34, and_assoc, forall_comm (β := _ ≠ _)]

variable {D i : ℕ}
lemma core_arithmetic_le_lem_1020 (hA : ∀ b y, WittSubspaceNs1200 i (i + 1) (A b y) ∧ norm_integral_eq_of_measurable_lem D (A b y) ≤ 2 ^ (2 * s)) (g g' m x) :
    WittSubspaceNs1200 i (i + 1) (coreArithmeticDef_1732 A g g' m x) ∧ norm_integral_eq_of_measurable_lem D (coreArithmeticDef_1732 A g g' m x) ≤ 2 ^ (2 * s) := by
  unfold coreArithmeticDef_1732
  split_ifs
  exacts [hA .., hA .., ⟨(TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem, (convex_measure_le_lem_1518 _).trans (one_le_pow₀ one_le_two)⟩]

lemma sum_le_lem_258 {B : Type} [Fintype B] {f : (B → F) → ConvexMeasureNs1494} {n : ℕ} (h : ∀ b, norm_integral_eq_of_measurable_lem D (f b) ≤ 2 ^ n) :
    norm_integral_eq_of_measurable_lem D (∑ b, f b) ≤ 2 ^ (card B + n) :=
  (sum_prod_le_lem_34 _ _).trans ((sum_le_card_nsmul _ _ _ fun b _ => h b).trans_eq (by simp [pow_add]))
lemma prod_le_lem_148 {B : Type} [Fintype B] {f : B → ConvexMeasureNs1494} {n : ℕ} (h : ∀ b, norm_integral_eq_of_measurable_lem D (f b) ≤ 2 ^ n) :
    norm_integral_eq_of_measurable_lem D (∏ b, f b) ≤ 2 ^ (card B * n) :=
  (abs_prod_le_lem_24 _ _).trans ((prod_le_prod₀ (fun _ _ => convex_measure_eq_zero_lem_728 _ _) fun b _ => h b).trans_eq
    (by rw [prod_const, card_univ, ← pow_mul, mul_comm]))
lemma core_arithmetic_le_lem_2902 {p : Prop} {a : ConvexMeasureNs1494} : norm_integral_eq_of_measurable_lem D (propIndicator p * a) ≤ norm_integral_eq_of_measurable_lem D a :=
  card_le_of_matrix_lem_6.trans (mul_le_of_le_one_left (convex_measure_eq_zero_lem_728 _ _) (convex_measure_le_lem_1518 _))

lemma core_arithmetic_le_lem_1768 (hA : ∀ b y, WittSubspaceNs1200 i (i + 1) (A b y) ∧ norm_integral_eq_of_measurable_lem D (A b y) ≤ 2 ^ (2 * s)) (e x) :
    WittSubspaceNs1200 i (i + 1) (CombinatoricsGraphNs1088 e₁ e₂ e₃ A e x) ∧ norm_integral_eq_of_measurable_lem D (CombinatoricsGraphNs1088 e₁ e₂ e₃ A e x) ≤ 2 ^ (card (CombinatoricsGraphNs720 R k w L) + 4 * s) := by
  refine ⟨.core_arithmetic_prop_lem_8 fun _ _ => .core_arithmetic_prop_lem_8 fun _ _ => .core_arithmetic_prop_lem_8 fun _ _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul
    (.sum_prod_mem_of_mvpoly_poly_lem fun _ _ => (core_arithmetic_le_lem_1020 A hA ..).1), ?_⟩
  refine (sum_le_lem_258 fun _ => sum_le_lem_258 fun _ => sum_le_lem_258 fun _ =>
    core_arithmetic_le_lem_2902.trans (prod_le_lem_148 fun _ => (core_arithmetic_le_lem_1020 A hA ..).2)).trans_eq ?_
  congr 1
  simp only [Fintype.card_sum, Fintype.card_bool]
  omega

end
end PlacedTensorLiouville.PlaquetteModels.HeightTransfer
