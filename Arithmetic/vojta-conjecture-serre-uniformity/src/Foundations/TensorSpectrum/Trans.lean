module
public import Foundations.TensorSpectrum.TensorRestricts
public import Foundations.TensorSpectrum.Cone

@[expose] public section

namespace TensorSpectrum
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]

omit [Fintype X] in
lemma TensorRestricts.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : TensorRestricts S T) (h' : TensorRestricts T R) : TensorRestricts S R := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => ?_⟩
  simp only [hA, hB, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

omit [Fintype X] in
lemma TensorRestricts.core_arithmetic_prop_lem_12 {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : TensorRestricts S T := by
  classical
  refine ⟨fun v x y => a v x * if y = g v x then 1 else 0, fun x => ?_⟩
  rw [h, Fintype.sum_eq_single (fun v => g v (x v))]
  · simp
  · intro y hy
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Function.ne_iff.1 hy
    rw [prod_eq_zero (mem_univ v) (by simp [core_arithmetic_eq_lem_15176]), zero_mul]

omit [Fintype X] in
lemma TensorRestricts.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : TensorRestricts S T :=
  TensorRestricts.core_arithmetic_prop_lem_12 (fun _ _ => 1) g (by simpa using h)

lemma TensorRestricts.core_arithmetic_eq_lem_114 (S : (V → X) → K) : TensorRestricts S S := TensorRestricts.sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma TensorRestricts.core_arithmetic_eq_lem_236 {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : TensorRestricts S T :=
  TensorRestricts.core_arithmetic_prop_lem_12 (fun v x => if v = o then a x else 1) g (by simpa using h)

def tensorKronecker (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma TensorRestricts.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : TensorRestricts S T) (h' : TensorRestricts S' T') : TensorRestricts (tensorKronecker S S') (tensorKronecker T T') := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x y => A v x.1 y.1 * B v x.2 y.2, fun x => ?_⟩
  rw [← (Equiv.arrowProdEquivProdArrow V (fun _ => X) (fun _ => Y)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [tensorKronecker, hA, hB, sum_mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  ring

def val_iff_lem_392 (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

lemma TensorRestricts.sum_eq_lem_600 (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    TensorRestricts (fun z : V → Y => ∑ t, a (z o) t * G t z) (val_iff_lem_392 o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => by
      have : IsEmpty (V → X × Y) := ⟨fun f => hX.elim (f o).1⟩
      simp⟩
  refine ⟨fun v s y => (if v = o then a s y.1 else if y.1 = t0 then 1 else 0) *
    if y.2 = s then 1 else 0, fun x => ?_⟩
  symm
  refine (Fintype.sum_of_injective (fun t v => (if v = o then t else t0, x v)) ?_ _ _ ?_ ?_).symm
  · intro t t' h; simpa using congrFun h o
  · intro y hy
    by_contra coeff_ne_zero_of_val_lem
    refine hy ⟨(y o).1, funext fun v => ?_⟩
    have := prod_ne_zero_iff.1 (left_ne_zero_of_mul coeff_ne_zero_of_val_lem) v (mem_univ v)
    by_cases core_arithmetic_eq_lem_15176 : v = o
    · subst core_arithmetic_eq_lem_15176; ext <;> simp_all
    · ext <;> simp_all
  · intro t
    rw [prod_eq_single o (fun v _ core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176]) (by simp)]
    simp [val_iff_lem_392]

lemma TensorRestricts.core_arithmetic_prop_of_sum_lem_90 (o : V) (a : Y → X → K) {G : X → (V → Y) → K} {S : (V → Y) → K}
    (h : ∀ z, S z = ∑ t, a (z o) t * G t z) : TensorRestricts S (val_iff_lem_392 o G) := by
  rw [funext h]; exact TensorRestricts.sum_eq_lem_600 o a G

open Classical in
noncomputable def propIndicator (p : Prop) : K := if p then 1 else 0
lemma tensor_liouville_eq_lem_104 (p : Prop) [Decidable p] : (propIndicator p : K) = if p then 1 else 0 := by
  unfold propIndicator; congr
@[simp] lemma core_arithmetic_eq_zero_lem_910 : (propIndicator True : K) = 1 := by simp [propIndicator]
@[simp] lemma core_arithmetic_iff_lem_920 : (propIndicator False : K) = 0 := by simp [propIndicator]
lemma tensor_liouville_eq_zero_lem_10 (p q : Prop) : (propIndicator p * propIndicator q : K) = propIndicator (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma prod_eq_lem_438 (p : X → Prop) : (∏ i, propIndicator (p i) : K) = propIndicator (∀ i, p i) := by
  classical
  simp only [tensor_liouville_eq_lem_104, prod_boole]; congr 1; simp
@[simp] lemma sum_eq_lem_2570 (a : X) (f : X → K) : ∑ i, propIndicator (a = i) * f i = f a := by
  classical simp [tensor_liouville_eq_lem_104]
@[simp] lemma sum_exists_lem_338 (a : X) (f : X → K) : ∑ i, propIndicator (i = a) * f i = f a := by
  classical simp [tensor_liouville_eq_lem_104]

structure PlacedSiteTensor (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] PlacedSiteTensor.fin
abbrev mkPlacedTensor (f : (V → X) → K) : PlacedSiteTensor K V := ⟨X, f⟩
instance : Mul (PlacedSiteTensor K V) := ⟨fun S T => mkPlacedTensor (tensorKronecker S.f T.f)⟩
instance : One (PlacedSiteTensor K V) := ⟨mkPlacedTensor fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => TensorRestricts (PlacedSiteTensor.f S) (PlacedSiteTensor.f T)

structure IsSubadditiveTensorNorm (ψ : PlacedSiteTensor K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (mkPlacedTensor (F + G)) ≤ ψ (mkPlacedTensor F) + ψ (mkPlacedTensor G)
  zero : ∀ (X : Type) [Fintype X], ψ (mkPlacedTensor (0 : (V → X) → K)) = 0

variable {ψ φ : PlacedSiteTensor K V → ℝ}

lemma IsSubadditiveTensorNorm.tensor_liouville_le_lem_2 (h : IsSubadditiveTensorNorm ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : TensorRestricts S T) :
    ψ (mkPlacedTensor S) ≤ ψ (mkPlacedTensor T) := h.mono _ _ H
lemma IsSubadditiveTensorNorm.core_arithmetic_prop_lem_12 (h : IsSubadditiveTensorNorm ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (mkPlacedTensor S) ≤ ψ (mkPlacedTensor T) := h.tensor_liouville_le_lem_2 (TensorRestricts.sub' g H)

lemma IsSubadditiveTensorNorm.core_arithmetic_prop_lem_8 (h : IsSubadditiveTensorNorm ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (mkPlacedTensor (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (mkPlacedTensor (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; linarith [h.add X (F i) (∑ i ∈ s, F i)]

lemma IsSubadditiveTensorNorm.log_card_sum_le_lem_2 (h : IsSubadditiveTensorNorm ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (mkPlacedTensor (F i)) ≤ b) :
    ψ (mkPlacedTensor G) ≤ Fintype.card ι * b := by
  have : G = ∑ i, F i := funext fun x => by simp [hG]
  rw [this]
  refine (h.core_arithmetic_prop_lem_8 _ _).trans ((sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma IsSubadditiveTensorNorm.tensor_liouville_le_lem_6 (h : IsSubadditiveTensorNorm ψ) (T) : 0 ≤ ψ T := by
  rw [← h.zero T.X]
  exact h.mono _ _ (TensorRestricts.core_arithmetic_eq_lem_236 default (fun _ => 0) (fun _ x => x) fun x => by simp)

open Classical in
lemma core_arithmetic_eq_lem_25676 (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    TensorRestricts (fun x => if x = y then F y else 0) T := by
  refine TensorRestricts.core_arithmetic_prop_lem_12 (fun v s => (if v = default then F y * (T t)⁻¹ else 1) * if s = y v then 1 else 0)
    (fun v _ => t v) fun x => ?_
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true, prod_boole, forall_const,
    funext_iff]
  split_ifs <;> simp [ht]

lemma IsSubadditiveTensorNorm.IsMvpolyPolyCardExistsPred10 (h : IsSubadditiveTensorNorm ψ) (T : PlacedSiteTensor K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  refine h.log_card_sum_le_lem_2 (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y => ?_
  refine h.mono _ _ ?_
  convert core_arithmetic_eq_lem_25676 T.f y (1 : PlacedSiteTensor K V).f (fun _ => ()) one_ne_zero

lemma card_abs_eq_lem_2 : Cone (fun T : PlacedSiteTensor K V => (Fintype.card (V → T.X) : ℝ)) {ψ | IsSubadditiveTensorNorm ψ} where
  closed := by
    have : {ψ : PlacedSiteTensor K V → ℝ | IsSubadditiveTensorNorm ψ} = (⋂ (S) (T) (_ : S ≼ T), {ψ | ψ S ≤ ψ T}) ∩
        (⋂ (S : PlacedSiteTensor K V) (G), {ψ | ψ (mkPlacedTensor (S.f + G)) ≤ ψ S + ψ (mkPlacedTensor G)}) ∩
        ⋂ (S : PlacedSiteTensor K V), {ψ | ψ (mkPlacedTensor (0 : (V → S.X) → K)) = 0} := by
      ext ψ
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨h.mono, fun S G => h.add _ S.f G⟩, fun S => h.zero _⟩,
        fun h => ⟨h.1.1, fun X _ F G => h.1.2 (mkPlacedTensor F) G, fun X _ => h.2 (mkPlacedTensor (0 : (V → X) → K))⟩⟩
    rw [this]
    refine (IsClosed.inter ?_ ?_).inter ?_
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun X _ F G => by
      have := hf.add X F G; have := hg.add X F G; simp only [Pi.add_apply]; linarith,
    fun X _ => by simp [hf.zero, hg.zero]⟩
  smul f hf a ha := ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun X _ F G => by
      have := mul_le_mul_of_nonneg_left (hf.add X F G) ha
      simp only [Pi.smul_apply, smul_eq_mul]; linarith,
    fun X _ => by simp [hf.zero]⟩
  tr f hf S := ⟨fun A B h => hf.mono _ _ ((TensorRestricts.core_arithmetic_eq_lem_114 _).mul h),
    fun X _ F G => by
      have : tensorKronecker S.f (F + G) = tensorKronecker S.f F + tensorKronecker S.f G := funext fun z => by simp [tensorKronecker, mul_add]
      show f (mkPlacedTensor (tensorKronecker S.f (F + G))) ≤ _
      rw [this]; exact hf.add _ _ _,
    fun X _ => by
      have : tensorKronecker S.f (0 : (V → X) → K) = 0 := funext fun z => by simp [tensorKronecker]
      show f (mkPlacedTensor (tensorKronecker S.f (0 : (V → X) → K))) = _
      rw [this]; exact hf.zero _⟩
  comm f hf := by
    have : ∀ S T U, f (S * (T * U)) ≤ f (T * (S * U)) := fun S T U =>
      hf.mono _ _ (TensorRestricts.sub' (fun _ z => (z.2.1, z.1, z.2.2)) fun x => mul_left_comm _ _ _)
    exact fun S T U => le_antisymm (this _ _ _) (this _ _ _)
  one f hf S := le_antisymm (hf.mono _ _ (TensorRestricts.sub' (fun _ z => z.1) fun x => mul_one _))
    (hf.mono _ _ (TensorRestricts.sub' (fun _ z => (z, ())) fun x => (mul_one _).symm))
  IsMvpolyPolyCardExistsPred10 f hf U := ⟨hf.tensor_liouville_le_lem_6 U, hf.IsMvpolyPolyCardExistsPred10 U⟩

structure IsMultiplicativeSpectrumPoint (φ : PlacedSiteTensor K V → ℝ) : Prop extends IsSubadditiveTensorNorm φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem IsSubadditiveTensorNorm.coreArithmeticDef_62 (h : IsSubadditiveTensorNorm ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × PlacedSiteTensor K V × ℝ × PlacedSiteTensor K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, IsMultiplicativeSpectrumPoint φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨g, hg, g1, artinGaloisDef_1108⟩ := (card_abs_eq_lem_2.core_arithmetic_prop_lem_2 R).sumDef_10 (f := ψ) ⟨h, hR⟩ h1
  exact ⟨g, ⟨hg.1, g1, artinGaloisDef_1108⟩, fun r hr => by simpa [artinGaloisDef_1108, g1] using hg.2 r hr 1⟩

lemma IsMultiplicativeSpectrumPoint.mul' (h : IsMultiplicativeSpectrumPoint φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (mkPlacedTensor (tensorKronecker S T)) = φ (mkPlacedTensor S) * φ (mkPlacedTensor T) := h.mul (mkPlacedTensor S) (mkPlacedTensor T)

lemma IsMultiplicativeSpectrumPoint.matrix_linear_le_lem_14 (h : IsMultiplicativeSpectrumPoint φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (mkPlacedTensor T) := by
  rw [← h.one]
  exact h.mono _ _ (TensorRestricts.core_arithmetic_eq_lem_236 default (fun _ => (T t)⁻¹) (fun v _ => t v) fun x =>
    (inv_mul_cancel₀ ht).symm)

lemma IsMultiplicativeSpectrumPoint.log_height_finrank_log_le_lem (h : IsMultiplicativeSpectrumPoint φ) (o : V) (a : X → K) : φ (mkPlacedTensor fun z : V → X => a (z o)) ≤ 1 := by
  rw [← h.one]
  exact h.mono _ _ (TensorRestricts.core_arithmetic_eq_lem_236 o a (fun _ _ => ()) fun x => (mul_one _).symm)

def tensorPower (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma IsMultiplicativeSpectrumPoint.pow (h : IsMultiplicativeSpectrumPoint φ) (T : (V → X) → K) (n : ℕ) : φ (mkPlacedTensor (tensorPower n T)) = φ (mkPlacedTensor T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm (h.log_height_finrank_log_le_lem default fun _ => 1) (h.matrix_linear_le_lem_14 _ default (by simp [tensorPower]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    refine le_antisymm (h.mono _ _ (TensorRestricts.sub' (fun _ z => (z 0, Fin.tail z)) fun x => ?_))
      (h.mono _ _ (TensorRestricts.sub' (fun _ z => Fin.cons z.1 z.2) fun x => ?_)) <;>
    simp [tensorPower, tensorKronecker, Fin.prod_univ_succ, Fin.tail]

end TensorSpectrum
