module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart7
public import Proofs.CoreArithmetic.PlaquetteModelsConvexMeasureNs88
public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearEq
import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart2
import Proofs.MatrixLinear.PlaquetteModelsSumEqPred38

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

variable {ι κ κ' : Type} {T : ℕ}

structure CoreArithmeticNs3738 where
  tensor_liouville_eq_lem : ℕ
  cm : ℕ
  s : ℕ
  α : ℕ
  S : ℕ
instance : Add CoreArithmeticNs3738 := ⟨fun p q => ⟨p.tensor_liouville_eq_lem + q.tensor_liouville_eq_lem, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩⟩
def CoreArithmeticNs3738.Le (p q : CoreArithmeticNs3738) : Prop := p.tensor_liouville_eq_lem ≤ q.tensor_liouville_eq_lem ∧ p.cm ≤ q.cm ∧ p.s ≤ q.s ∧ p.α ≤ q.α ∧ p.S ≤ q.S

def core_arithmetic_eq_lem_224 {S : Type} (z : BitHypercube T → ι → F) (a b : BitHypercube T → S → F) : BitHypercube T → ι ⊕ Bool × S → F :=
  fun g => Sum.elim (z g) fun p => cond p.1 (b g p.2) (a g p.2)

def Box [Val] (MatrixLinearNs718 : Frame) (h i : ℕ) (p : CoreArithmeticNs3738) [Fintype ι] (f : (BitHypercube T → ι → F) → ConvexMeasureNs1494) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (B : (BitHypercube T → ι ⊕ Bool × S → F) → ConvexMeasureNs1494), card S ≤ p.S ∧ IsTensorLiouvilleEqPred28 p.s p.α B ∧
    (∀ x, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ WittSubspaceNs1200 0 (i + p.tensor_liouville_eq_lem) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + MatrixLinearNs718.s ≤ h →
      CoreArithmeticNs1732 MatrixLinearNs718 h i p.tensor_liouville_eq_lem c (fun z (a b : BitHypercube T → S → F) => f z * propIndicator (a = b)) fun z a b => B (core_arithmetic_eq_lem_224 z a b)

def CoreArithmeticNs3216 (s α a : ℕ) (f : (BitHypercube T → ι → F) → ConvexMeasureNs1494) (g : (BitHypercube T → κ → F) → ConvexMeasureNs1494) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (BitHypercube T → ι ⊕ A → F) → ConvexMeasureNs1494) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    @IsTensorLiouvilleEqPred28 Val.witt_subspace_exists_lem_2 _ _ s α L ∧ (∀ x, TensorLiouvilleNs178 (L x)) ∧ (∀ k, LinearRecurrenceNs152 (r · k)) ∧
    ∀ x, f x = ∑ u : BitHypercube T → A → F, L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

def prodDef_10 {Q J WittSubspaceNs754 Kv : Type} [Fintype Q] (x : BitHypercube T → Q × J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F) : ConvexMeasureNs1494 :=
  ∏ g, ∏ q, CoreArithmeticInjNs2 fun p => x g (q, p)
def prodDef_78 {Q J WittSubspaceNs754 Kv : Type} [Fintype Q] (x : BitHypercube T → Q × J × (WittSubspaceNs754 ⊕ Kv) → F) : ConvexMeasureNs1494 :=
  ∏ g, ∏ q, Deduction fun p => x g (q, p)
def coreArithmeticDef_1132 {J WittSubspaceNs754 Kv : Type} (x : BitHypercube T → J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F) : ConvexMeasureNs1494 :=
  CoreArithmeticInjNs2 (J := BitHypercube T × J) fun p => x p.1.1 (p.1.2, p.2)
def both (f : (BitHypercube T → ι → F) → ConvexMeasureNs1494) (g : (BitHypercube T → κ → F) → ConvexMeasureNs1494) (x : BitHypercube T → ι ⊕ κ → F) : ConvexMeasureNs1494 :=
  f (fun h i => x h (.inl i)) * g fun h i => x h (.inr i)

section
variable [V : Val] (MatrixLinearNs718 : Frame) (T h i : ℕ) (p : CoreArithmeticNs3738)
def ArtinGaloisNs42 (W N τ v : ℕ) : Prop := ∀ (Q J WittSubspaceNs754 Kv : Type) [Fintype Q] [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card WittSubspaceNs754 ≤ τ → card Kv ≤ v → Box MatrixLinearNs718 h i p (prodDef_10 (T := T) (Q := Q) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
def CoreArithmeticNs2008 (W N b : ℕ) : Prop := ∀ (Q J WittSubspaceNs754 Kv : Type) [Fintype Q] [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card WittSubspaceNs754 + card Kv ≤ b → Box MatrixLinearNs718 h i p (prodDef_78 (T := T) (Q := Q) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
def IsCoreArithmeticLePred434 (N τ v : ℕ) : Prop := ∀ (J WittSubspaceNs754 Kv : Type) [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv],
  card J ≤ N → card WittSubspaceNs754 ≤ τ → card Kv ≤ v → Box MatrixLinearNs718 h i p (coreArithmeticDef_1132 (T := T) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
end

def IsCoreArithmeticExistsPred48 (V : Val) (MatrixLinearNs718 : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  MatrixLinearNs718.Flat i₀ i₁ h ∧ MatrixLinearNs718.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧ ∃ C₀ C₀' β φ, IsAbsLePred90 (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.ConvexMeasureNs74 j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ MatrixLinearNs718.D

section
variable {s s' α α' a a' : ℕ} {f : (BitHypercube T → ι → F) → ConvexMeasureNs1494} {g : (BitHypercube T → κ → F) → ConvexMeasureNs1494} {k : (BitHypercube T → κ' → F) → ConvexMeasureNs1494}
lemma CoreArithmeticNs3216.mono (H : CoreArithmeticNs3216 s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') : CoreArithmeticNs3216 s' α' a' f g :=
  let ⟨A, _, L, r, hA, hL, H⟩ := H
  ⟨A, _, L, r, hA.trans h3, @CoreArithmeticNs1730.mono Val.witt_subspace_exists_lem_2 _ _ _ _ _ _ _ _ _ hL h1 h2 fun _ _ => rfl, H⟩
lemma CoreArithmeticNs3216.trans (H : CoreArithmeticNs3216 s α a f g) (H' : CoreArithmeticNs3216 s' α' a' g k) : CoreArithmeticNs3216 (s + s') (α + α') (a + a') f k := by
  let := Val.witt_subspace_exists_lem_2
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  let ρ : ι ⊕ A → ι ⊕ (A ⊕ A') := Sum.map id .inl
  let φ (x : ι ⊕ (A ⊕ A') → F) : κ ⊕ A' → F := Sum.elim (r (x ∘ ρ)) fun j => x (.inr (.inr j))
  have hφ : ∀ j, LinearRecurrenceNs152 (φ · j) := by
    rintro (j | j)
    exacts [(hr j).core_arithmetic_eq_lem_22754 ρ, .polynomialRingsDef_42 _]
  have h_eq_hyp_9594 (x : ι → F) (u : A → F) (u' : A' → F) : Sum.elim x (Sum.elim u u') ∘ ρ = Sum.elim x u := by
    ext (j | j) <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => x g ∘ ρ) * L' fun g => φ (x g), fun x => r' (φ x),
    by rw [Fintype.card_sum]; omega, (hL.core_arithmetic_eq_lem_22754 ρ).mul (hL'.comp φ hφ), fun x => (hs _).mul (hs' _),
    fun j => core_arithmetic_eq_lem_16572 (hr' j) hφ, fun x => ?_⟩
  simp only [e, e', tensor_liouville_eq_of_sum_lem, mul_sum, mul_assoc, φ, h_eq_hyp_9594, Sum.elim_inr]
lemma CoreArithmeticNs3216.comp (r : (ι → F) → κ → F) (hr : ∀ j, LinearRecurrenceNs152 (r · j)) : CoreArithmeticNs3216 0 0 0 (fun x => g fun h => r (x h)) g := by
  let := Val.witt_subspace_exists_lem_2
  refine ⟨Empty, inferInstance, fun _ => 1, fun x => r fun j => x (.inl j), by simp,
    (CoreArithmeticNs1730.core_arithmetic_eq_lem_236 tensor_liouville_eq_lem_76).mono le_rfl le_rfl fun _ _ => prod_const_one, fun _ => .mvpoly_poly_eq_lem, fun j => (hr j).core_arithmetic_eq_lem_22754 _, fun x => ?_⟩
  simp
variable [V : Val] [Fintype ι] [Fintype κ] {MatrixLinearNs718 : Frame} {h i i₁ : ℕ} {p q : CoreArithmeticNs3738}
private lemma Box.core_arithmetic_eq_lem_10632 (H : Box MatrixLinearNs718 h i p f) (e : p.Le q) (he : q.tensor_liouville_eq_lem = p.tensor_liouville_eq_lem) : Box MatrixLinearNs718 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := e
  have := Nat.mul_le_mul_right (2 ^ T) e1
  rw [Box, he]
  exact ⟨S, _, B, hS.trans matrix_linear_eq_lem_662, hB.mono e2 matrix_linear_eq_lem_9940 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (pow_le_pow_right₀ one_le_two this), (hn x).2⟩, fun c hc => hR c (by omega)⟩
lemma Box.mono (H : Box MatrixLinearNs718 h i p f) (e : p.Le q) (hF : MatrixLinearNs718.Flat i (i + q.tensor_liouville_eq_lem) h) : Box MatrixLinearNs718 h i q f := by
  refine Box.core_arithmetic_eq_lem_10632 (p := { p with tensor_liouville_eq_lem := q.tensor_liouville_eq_lem }) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le e.1
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by simp only; omega)⟩, fun c hc => ?_⟩
  simp only [hk]
  exact (hR c hc).trans (.core_arithmetic_eq_lem_36 (hF.core_arithmetic_prop_lem_12 (by omega) (by omega) (by omega)) fun _ _ _ => (hn _).2)
lemma Box.congr {f'} (H : Box MatrixLinearNs718 h i p f) (e : ∀ x, f' x = f x) : Box MatrixLinearNs718 h i p f' := by rwa [funext e]
lemma Box.convexMeasureDef_16 (H : @IsTensorLiouvilleEqPred28 Val.witt_subspace_exists_lem_2 _ _ s α f) (hf : ∀ x, TensorLiouvilleNs178 (f x)) : Box MatrixLinearNs718 h i ⟨0, 0, s, α, 0⟩ f :=
  ⟨Empty, inferInstance, fun x => f fun g j => x g (.inl j), by simp, (CoreArithmeticNs1730.core_arithmetic_prop_lem_3692 H).core_arithmetic_eq_lem_22754 _,
    fun x => ⟨by simpa using (hf _).abs_le_lem_2132, (hf _).tensor_liouville_eq_lem⟩, fun c _ =>
      (CoreArithmeticNs1732.core_arithmetic_eq_lem_114 _).congr (fun _ _ _ => rfl) fun z a b => by simp [core_arithmetic_eq_lem_224, Subsingleton.elim a b]⟩

section
variable {S S' : Type}
private def coreArithmeticDef_578 : ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
private lemma core_arithmetic_eq_lem_18898 (z : BitHypercube T → ι → F) (a b : BitHypercube T → S ⊕ S' → F) (g : BitHypercube T) :
    core_arithmetic_eq_lem_224 z a b g ∘ coreArithmeticDef_578 = core_arithmetic_eq_lem_224 z (coreArithmeticDef_1798 _ S S' a).1 (coreArithmeticDef_1798 _ S S' b).1 g := by
  ext (j | ⟨_ | _, s⟩) <;> rfl
omit V in
private lemma core_arithmetic_eq_lem_25266 (w : BitHypercube T → κ → F) (z : BitHypercube T → ι → F) (a b : BitHypercube T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p : Bool × S' => core_arithmetic_eq_lem_224 z a b g (.inr (p.1, .inr p.2))) =
      core_arithmetic_eq_lem_224 w (coreArithmeticDef_1798 _ S S' a).2 (coreArithmeticDef_1798 _ S S' b).2 := by
  ext g (j | ⟨_ | _, s⟩) <;> rfl
end

lemma Box.core_arithmetic_exists_lem_4 {S A : Type} [Fintype S] [Fintype A] {e m : ℕ} (L : (BitHypercube T → (ι ⊕ Bool × S) ⊕ A → F) → ConvexMeasureNs1494)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, LinearRecurrenceNs152 (r · j)) (hL : IsTensorLiouvilleEqPred28 s α L)
    (hn : ∀ x, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ WittSubspaceNs1200 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + MatrixLinearNs718.s ≤ h → CoreArithmeticNs1732 MatrixLinearNs718 h i e c (fun z (a b : BitHypercube T → S → F) => f z * propIndicator (a = b))
      fun z a b => ∑ u : BitHypercube T → A → F, L (fun g => Sum.elim (core_arithmetic_eq_lem_224 z a b g) (u g)) *
        g fun h => r (Sum.elim (core_arithmetic_eq_lem_224 z a b h) (u h))) (H' : Box MatrixLinearNs718 h (i + e) p g) :
    Box MatrixLinearNs718 h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS, hB, h_le_hyp_1628, hR⟩ := H'
  let ρ : (ι ⊕ Bool × S) ⊕ A → (ι ⊕ Bool × (S ⊕ S')) ⊕ A := Sum.map coreArithmeticDef_578 id
  let φ (x : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F) : κ ⊕ Bool × S' → F :=
    Sum.elim (r (x ∘ ρ)) fun p => x (.inl (.inr (p.1, .inr p.2)))
  have hφ : ∀ j, LinearRecurrenceNs152 (φ · j) := by
    rintro (j | j)
    exacts [(hr j).core_arithmetic_eq_lem_22754 ρ, .polynomialRingsDef_42 _]
  have h_eq_hyp_9594 (x : ι ⊕ Bool × (S ⊕ S') → F) (u : A → F) : Sum.elim x u ∘ ρ = Sum.elim (x ∘ coreArithmeticDef_578) u := by
    ext (j | j) <;> rfl
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : BitHypercube T → A → F,
    L (fun g => Sum.elim (x g) (u g) ∘ ρ) * B fun g => φ (Sum.elim (x g) (u g)), ?_, ?_, fun x => ⟨?_, ?_⟩,
    fun c hc => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left hS _
  · refine ((hL.core_arithmetic_eq_lem_22754 ρ).mul (hB.comp φ hφ)).core_arithmetic_prop_lem_8.mono (le_of_eq ?_) le_rfl fun _ _ => rfl
    change _ = s + card A + p.s
    omega
  · refine (sum_prod_le_lem_34 _ _).trans ((sum_le_lem_1158 (m := m + p.cm) fun u => ?_).trans (le_of_eq ?_))
    · rw [add_mul]
      exact matrix_linear_le_lem_518 (hn _).1 (h_le_hyp_1628 _).1
    · rw [add_right_comm]
      rfl
  · change WittSubspaceNs1200 0 (i + (e + p.tensor_liouville_eq_lem)) _
    rw [← add_assoc]
    exact WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun u _ => ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (h_le_hyp_1628 _).2
  change c + (m + card A + p.cm) * 2 ^ T + MatrixLinearNs718.s ≤ h at hc
  rw [add_mul] at hc
  have first := ((H c (by rw [add_mul] at hc; omega)).IsWittSubspaceLtPred2 (BitHypercube T → S' → F)).core_arithmetic_eq_lem_242 (coreArithmeticDef_1798 _ S S')
  have second := ((hR (c + (m + card A) * 2 ^ T) (by omega)).sum_eq_lem_44
    (fun z (a b : BitHypercube T → S → F) (u : BitHypercube T → A → F) => L fun g => Sum.elim (core_arithmetic_eq_lem_224 z a b g) (u g))
    (fun z a b u g => r (Sum.elim (core_arithmetic_eq_lem_224 z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => sum_le_lem_1158 fun _ => (hn _).1).core_arithmetic_eq_lem_242 (coreArithmeticDef_1798 _ S S')
  refine (first.trans (second.congr (fun z a b => ?_) fun _ _ _ => rfl)).congr (fun z a b => ?_) fun z a b => ?_
  · simp only [sum_mul, mul_assoc]
  · rw [core_arithmetic_eq_lem_1764, mul_assoc]
  · simp only [φ, h_eq_hyp_9594, core_arithmetic_eq_lem_18898, Sum.elim_inl, core_arithmetic_eq_lem_25266]
lemma Box.use (H : CoreArithmeticNs3216 s α a f g) (H' : Box MatrixLinearNs718 h i p g) : Box MatrixLinearNs718 h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  let ρ : ι ⊕ A → (ι ⊕ Bool × Empty) ⊕ A := Sum.map .inl id
  have h_eq_hyp_9594 (z : BitHypercube T → ι → F) (a b : BitHypercube T → Empty → F) (g : BitHypercube T) (u : A → F) :
      Sum.elim (core_arithmetic_eq_lem_224 z a b g) u ∘ ρ = Sum.elim (z g) u := by
    ext (j | j) <;> rfl
  refine (Box.core_arithmetic_exists_lem_4 (e := 0) (m := 0) (fun x => L fun g => x g ∘ ρ) (fun x => r (x ∘ ρ))
    (fun j => (hr j).core_arithmetic_eq_lem_22754 ρ) ((CoreArithmeticNs1730.core_arithmetic_prop_lem_3692 hL).core_arithmetic_eq_lem_22754 ρ)
    (fun x => ⟨by simpa using (hs _).abs_le_lem_2132, (hs _).tensor_liouville_eq_lem⟩)
    (fun c _ => (CoreArithmeticNs1732.core_arithmetic_eq_lem_114 _).congr (fun _ _ _ => rfl) fun z a b => ?_) H').core_arithmetic_eq_lem_10632 ?_ (add_comm _ _)
  · simp only [h_eq_hyp_9594, e z, Subsingleton.elim a b, core_arithmetic_eq_zero_lem_910, mul_one]
  · change 0 + p.tensor_liouville_eq_lem ≤ p.tensor_liouville_eq_lem + 0 ∧ 0 + card A + p.cm ≤ p.cm + a ∧ s + card A + p.s ≤ p.s + (s + a) ∧
      α + p.α ≤ p.α + α ∧ card Empty + p.S ≤ p.S + 0
    rw [Fintype.card_empty]
    omega
lemma Box.both (H : Box MatrixLinearNs718 h i p f) (H' : Box MatrixLinearNs718 h (i + p.tensor_liouville_eq_lem) q g) (hf : ∀ x, TensorLiouvilleNs178 (f x)) (hg : ∀ x, TensorLiouvilleNs178 (g x))
    (hF : MatrixLinearNs718.Flat i (i + (p.tensor_liouville_eq_lem + q.tensor_liouville_eq_lem)) h) : Box MatrixLinearNs718 h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  let ρ : ι ⊕ Bool × S → ((ι ⊕ κ) ⊕ Bool × S) ⊕ Empty := fun j => .inl (j.map .inl id)
  have h_eq_hyp_9594 (z : BitHypercube T → ι ⊕ κ → F) (a b : BitHypercube T → S → F) (u : BitHypercube T → Empty → F) :
      (fun g j => Sum.elim (core_arithmetic_eq_lem_224 z a b g) (u g) (ρ j)) = core_arithmetic_eq_lem_224 (fun g j => z g (.inl j)) a b := by
    ext g (j | j) <;> rfl
  refine (Box.core_arithmetic_exists_lem_4 (A := Empty) (fun x => B fun g j => x g (ρ j)) (fun x j => x (.inl (.inl (.inr j))))
    (fun j => .polynomialRingsDef_42 _) (hB.core_arithmetic_eq_lem_22754 ρ) (fun x => hn _) (fun c hc => ((hR c hc).core_arithmetic_eq_lem_140 (fun z g j => z g (.inl j))
      fun z => hg fun g j => z g (.inr j)).congr (fun z a b => ?_) fun z a b => ?_) H').core_arithmetic_eq_lem_10632 ?_ rfl
  · exact mul_right_comm _ _ _
  · simp only [h_eq_hyp_9594, Fintype.sum_unique]
    rfl
  · change p.tensor_liouville_eq_lem + q.tensor_liouville_eq_lem ≤ p.tensor_liouville_eq_lem + q.tensor_liouville_eq_lem ∧ p.cm + card Empty + q.cm ≤ p.cm + q.cm ∧
      p.s + card Empty + q.s ≤ p.s + q.s ∧ p.α + q.α ≤ p.α + q.α ∧ card S + q.S ≤ p.S + q.S
    rw [Fintype.card_empty]
    omega
lemma Box.IsWittSubspaceLtPred2 (H : Box MatrixLinearNs718 h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (BitHypercube T → ι ⊕ Bool × S → F) → ConvexMeasureNs1494, IsTensorLiouvilleEqPred28 (p.s + card S) p.α B ∧
    (∀ x, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ WittSubspaceNs1200 0 (i + p.tensor_liouville_eq_lem) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + MatrixLinearNs718.s ≤ h →
      CoreArithmeticNs1732 MatrixLinearNs718 h i p.tensor_liouville_eq_lem c (fun z (a b : BitHypercube T → S → F) => f z * propIndicator (a = b)) fun z a b => B (core_arithmetic_eq_lem_224 z a b) := by
  obtain ⟨S₀, _, B, h_eq_hyp_2056, hB, hn, hR⟩ := H
  obtain ⟨emb⟩ : Nonempty (S₀ ↪ S) := Function.Embedding.nonempty_of_card_le (h_eq_hyp_2056.trans hS)
  let R := {s // s ∉ Set.range emb}
  let e : S₀ ⊕ R ≃ S := (Equiv.sumCongr emb.toEquivRange (.refl R)).trans (.sumCompl _)
  let ρ : ι ⊕ Bool × S₀ → ι ⊕ Bool × S := Sum.map id (Prod.map id fun s => e (.inl s))
  let E : (BitHypercube T → S → F) ≃ (BitHypercube T → S₀ → F) × (BitHypercube T → R → F) :=
    (Equiv.piCongrRight fun _ => e.symm.arrowCongr (.refl F)).trans (coreArithmeticDef_1798 _ S₀ R)
  have h_eq_hyp_9594 (z : BitHypercube T → ι → F) (a b : BitHypercube T → S → F) :
      (fun g j => core_arithmetic_eq_lem_224 z a b g (ρ j)) = core_arithmetic_eq_lem_224 z (E a).1 (E b).1 := by
    ext g (j | ⟨_ | _, s⟩) <;> rfl
  refine ⟨fun x => B (fun g j => x g (ρ j)) * propIndicator ((fun g (s : R) => x g (.inr (false, e (.inr s)))) =
    fun g s => x g (.inr (true, e (.inr s)))), ?_, fun x => ⟨?_, (hn _).2.mul (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem⟩, fun c hc => ?_⟩
  · exact ((hB.core_arithmetic_eq_lem_22754 ρ).mul (core_arithmetic_eq_lem_22734 _ _)).mono (Nat.add_le_add_left (Fintype.card_subtype_le _) _) le_rfl
      fun _ _ => rfl
  · exact matrix_linear_le_lem_518 (m := 0) (hn _).1 (by simpa using convex_measure_le_lem_1518 _)
  · refine (((hR c hc).IsWittSubspaceLtPred2 (BitHypercube T → R → F)).core_arithmetic_eq_lem_242 E).congr (fun z a b => ?_) fun z a b => ?_
    · rw [mul_assoc, tensor_liouville_eq_zero_lem_10, ← Prod.ext_iff, E.apply_eq_iff_eq]
    · simp only [h_eq_hyp_9594]
      rfl
end

end
end PlacedTensorLiouville.PlaquetteModels
