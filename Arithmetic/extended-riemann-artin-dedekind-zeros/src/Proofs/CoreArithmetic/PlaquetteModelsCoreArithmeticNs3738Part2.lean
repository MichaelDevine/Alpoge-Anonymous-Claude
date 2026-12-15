module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart12
public import Proofs.CoreArithmetic.PlaquetteModelsConvexMeasureNs88Part2
public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearEqPart3
import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart9
import Proofs.MatrixLinear.PlaquetteModelsSumEqPred38Part2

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
  ∃ (S : Type) (_ : Fintype S) (B : (BitHypercube T → ι ⊕ Bool × S → F) → ConvexMeasureNs1494),
    card S ≤ p.S ∧ IsTensorLiouvilleEqPred28 p.s p.α B ∧
    (∀ x, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ WittSubspaceNs1200 0 (i + p.tensor_liouville_eq_lem) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + MatrixLinearNs718.s ≤ h →
      CoreArithmeticNs1732 MatrixLinearNs718 h i p.tensor_liouville_eq_lem c (fun z (a b : BitHypercube T → S → F) => f z * propIndicator (a = b))
        fun z a b => B (core_arithmetic_eq_lem_224 z a b)

def CoreArithmeticNs3216 (s α a : ℕ) (f : (BitHypercube T → ι → F) → ConvexMeasureNs1494) (g : (BitHypercube T → κ → F) → ConvexMeasureNs1494) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (BitHypercube T → ι ⊕ A → F) → ConvexMeasureNs1494) (r : (ι ⊕ A → F) → κ → F),
    card A ≤ a ∧
    @IsTensorLiouvilleEqPred28 Val.witt_subspace_exists_lem_2 _ _ s α L ∧ (∀ x, TensorLiouvilleNs178 (L x)) ∧ (∀ k, LinearRecurrenceNs152 (r · k)) ∧
    ∀ x, f x = ∑ u : BitHypercube T → A → F,
      L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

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
def ArtinGaloisNs42 (W N τ v : ℕ) : Prop :=
  ∀ (Q J WittSubspaceNs754 Kv : Type) [Fintype Q] [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card WittSubspaceNs754 ≤ τ → card Kv ≤ v →
    Box MatrixLinearNs718 h i p (prodDef_10 (T := T) (Q := Q) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
def CoreArithmeticNs2008 (W N b : ℕ) : Prop := ∀ (Q J WittSubspaceNs754 Kv : Type) [Fintype Q] [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card WittSubspaceNs754 + card Kv ≤ b →
    Box MatrixLinearNs718 h i p (prodDef_78 (T := T) (Q := Q) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
def IsCoreArithmeticLePred434 (N τ v : ℕ) : Prop := ∀ (J WittSubspaceNs754 Kv : Type) [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv],
  card J ≤ N → card WittSubspaceNs754 ≤ τ → card Kv ≤ v →
    Box MatrixLinearNs718 h i p (coreArithmeticDef_1132 (T := T) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
end

def IsCoreArithmeticExistsPred48 (V : Val) (MatrixLinearNs718 : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  MatrixLinearNs718.Flat i₀ i₁ h ∧ MatrixLinearNs718.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧
    ∃ C₀ C₀' β φ, IsAbsLePred90 (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.ConvexMeasureNs74 j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ MatrixLinearNs718.D

private lemma CoreArithmeticNs3738.core_arithmetic_eq_lem_282 (p q : CoreArithmeticNs3738) :
    p + q = ⟨p.tensor_liouville_eq_lem + q.tensor_liouville_eq_lem, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩ := rfl

section
variable {s s' α α' a a' : ℕ} {f : (BitHypercube T → ι → F) → ConvexMeasureNs1494} {g : (BitHypercube T → κ → F) → ConvexMeasureNs1494}
  {k : (BitHypercube T → κ' → F) → ConvexMeasureNs1494}
lemma CoreArithmeticNs3216.mono (H : CoreArithmeticNs3216 s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') :
    CoreArithmeticNs3216 s' α' a' f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  letI := Val.witt_subspace_exists_lem_2
  exact ⟨A, _, L, r, hA.trans h3, hL.mono h1 h2 fun _ _ => rfl, hs, hr, e⟩
lemma CoreArithmeticNs3216.trans (H : CoreArithmeticNs3216 s α a f g) (H' : CoreArithmeticNs3216 s' α' a' g k) :
    CoreArithmeticNs3216 (s + s') (α + α') (a + a') f k := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  letI := Val.witt_subspace_exists_lem_2
  have hφ : ∀ j, LinearRecurrenceNs152 ((fun y : ι ⊕ A ⊕ A' → F =>
      Sum.elim (r (y ∘ Sum.map id .inl)) ((y ∘ Sum.inr) ∘ Sum.inr)) · j) := fun
    | .inl j => (hr j).core_arithmetic_eq_lem_22754 _
    | .inr b => LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr (Sum.inr b) : ι ⊕ A ⊕ A')
  have hX : ∀ (x : ι → F) (u : A → F) (u' : A' → F),
      Sum.elim x (Sum.elim u u') ∘ Sum.map id .inl = Sum.elim x u := fun x u u' => by
    funext j; rcases j with _ | _ <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun z => L (fun g => z g ∘ Sum.map id .inl) *
      L' fun g => Sum.elim (r (z g ∘ Sum.map id .inl)) ((z g ∘ Sum.inr) ∘ Sum.inr),
    fun y => r' (Sum.elim (r (y ∘ Sum.map id .inl)) ((y ∘ Sum.inr) ∘ Sum.inr)),
    by rw [Fintype.card_sum]; omega, (hL.core_arithmetic_eq_lem_22754 _).mul (hL'.comp _ hφ), fun x => (hs _).mul (hs' _),
    fun j => core_arithmetic_eq_lem_16572 (hr' j) hφ, fun x => ?_⟩
  rw [e, tensor_liouville_eq_of_sum_lem]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [e', Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ => ?_
  simp only [hX, mul_assoc]
  rfl
lemma CoreArithmeticNs3216.comp (r : (ι → F) → κ → F) (hr : ∀ j, LinearRecurrenceNs152 (r · j)) :
    CoreArithmeticNs3216 0 0 0 (fun x => g fun h => r (x h)) g := by
  letI := Val.witt_subspace_exists_lem_2
  refine ⟨Empty, inferInstance, fun x => ∏ g : BitHypercube T, (1 : ConvexMeasureNs1494), fun y => r (y ∘ Sum.inl), by simp,
    CoreArithmeticNs1730.core_arithmetic_eq_lem_236 tensor_liouville_eq_lem_76, fun _ => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => TensorLiouvilleNs178.mvpoly_poly_eq_lem, fun k => (hr k).core_arithmetic_eq_lem_22754 _, fun x => ?_⟩
  simp [Fintype.sum_unique]
variable [V : Val] [Fintype ι] [Fintype κ] {MatrixLinearNs718 : Frame} {h i i₁ : ℕ} {p q : CoreArithmeticNs3738}
private lemma Box.core_arithmetic_eq_lem_10632 (H : Box MatrixLinearNs718 h i p f) (e : p.Le q) (he : q.tensor_liouville_eq_lem = p.tensor_liouville_eq_lem) : Box MatrixLinearNs718 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  have hc : p.cm * 2 ^ T ≤ q.cm * 2 ^ T := Nat.mul_le_mul_right _ e.2.1
  exact ⟨S, _, B, hS.trans e.2.2.2.2, hB.mono e.2.2.1 e.2.2.2.1 fun _ _ => rfl, fun x =>
    ⟨(hn x).1.trans (pow_le_pow_right₀ (by norm_num) hc), he ▸ (hn x).2⟩,
    fun c hc' => he ▸ hR c (by omega)⟩
lemma Box.mono (H : Box MatrixLinearNs718 h i p f) (e : p.Le q) (hF : MatrixLinearNs718.Flat i (i + q.tensor_liouville_eq_lem) h) :
    Box MatrixLinearNs718 h i q f := by
  have e1 := e.1
  refine Box.core_arithmetic_eq_lem_10632 (p := {p with tensor_liouville_eq_lem := q.tensor_liouville_eq_lem}) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by dsimp only; omega)⟩,
    fun c hc => ?_⟩
  have hk : q.tensor_liouville_eq_lem = p.tensor_liouville_eq_lem + (q.tensor_liouville_eq_lem - p.tensor_liouville_eq_lem) := by omega
  show CoreArithmeticNs1732 MatrixLinearNs718 h i q.tensor_liouville_eq_lem c _ _
  rw [hk]
  exact (hR c hc).trans (CoreArithmeticNs1732.core_arithmetic_eq_lem_36 (hF.core_arithmetic_prop_lem_12 (by omega) (by omega) (by omega)) fun z a b => (hn _).2)
lemma Box.congr {f'} (H : Box MatrixLinearNs718 h i p f) (e : ∀ x, f' x = f x) : Box MatrixLinearNs718 h i p f' := by
  rwa [show f' = f from funext e]
lemma Box.convexMeasureDef_16 (H : @IsTensorLiouvilleEqPred28 Val.witt_subspace_exists_lem_2 _ _ s α f) (hf : ∀ x, TensorLiouvilleNs178 (f x)) :
    Box MatrixLinearNs718 h i ⟨0, 0, s, α, 0⟩ f := by
  refine ⟨Empty, inferInstance, fun z => f fun g i => z g (.inl i), by simp, (CoreArithmeticNs1730.core_arithmetic_prop_lem_3692 H).core_arithmetic_eq_lem_22754 _,
    fun x => ⟨by simpa using (hf _).abs_le_lem_2132, (hf _).tensor_liouville_eq_lem⟩, fun c _ =>
      (CoreArithmeticNs1732.core_arithmetic_eq_lem_114 (fun z (a b : BitHypercube T → Empty → F) => f z)).congr
        (fun z a b => by simp [Subsingleton.elim a b]) fun _ _ _ => rfl⟩

section
variable {S S' : Type}
private def coreArithmeticDef_578 : ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
private lemma core_arithmetic_eq_lem_18898 (z : BitHypercube T → ι → F) (a b : BitHypercube T → S ⊕ S' → F) (g : BitHypercube T) :
    core_arithmetic_eq_lem_224 z a b g ∘ coreArithmeticDef_578 = core_arithmetic_eq_lem_224 z (coreArithmeticDef_1798 _ S S' a).1 (coreArithmeticDef_1798 _ S S' b).1 g := by
  funext j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
omit V in
private lemma core_arithmetic_eq_lem_25266 (w : BitHypercube T → κ → F) (z : BitHypercube T → ι → F) (a b : BitHypercube T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p : Bool × S' => core_arithmetic_eq_lem_224 z a b g (.inr (p.1, .inr p.2))) =
      core_arithmetic_eq_lem_224 w (coreArithmeticDef_1798 _ S S' a).2 (coreArithmeticDef_1798 _ S S' b).2 := by
  funext g j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
end

lemma Box.core_arithmetic_exists_lem_4 {S A : Type} [Fintype S] [Fintype A] {e m : ℕ}
    (L : (BitHypercube T → (ι ⊕ Bool × S) ⊕ A → F) → ConvexMeasureNs1494)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, LinearRecurrenceNs152 (r · j)) (hL : IsTensorLiouvilleEqPred28 s α L)
    (hn : ∀ x, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ WittSubspaceNs1200 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + MatrixLinearNs718.s ≤ h →
      CoreArithmeticNs1732 MatrixLinearNs718 h i e c (fun z (a b : BitHypercube T → S → F) => f z * propIndicator (a = b))
      fun z a b => ∑ u : BitHypercube T → A → F, L (fun g => Sum.elim (core_arithmetic_eq_lem_224 z a b g) (u g)) *
        g fun h => r (Sum.elim (core_arithmetic_eq_lem_224 z a b h) (u h))) (H' : Box MatrixLinearNs718 h (i + e) p g) :
    Box MatrixLinearNs718 h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS', hB, hn', hR⟩ := H'
  have hφ : ∀ j, LinearRecurrenceNs152 ((fun y : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F =>
      Sum.elim (r (y ∘ Sum.map coreArithmeticDef_578 id)) fun q : Bool × S' => y (.inl (.inr (q.1, .inr q.2))))
        · j) := fun
    | .inl j => (hr j).core_arithmetic_eq_lem_22754 _
    | .inr q => LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inl (.inr (q.1, .inr q.2)) : (ι ⊕ Bool × (S ⊕ S')) ⊕ A)
  have e1 : (m + card A + p.cm) * 2 ^ T = m * 2 ^ T + card A * 2 ^ T + p.cm * 2 ^ T := by ring
  have e2 : (m + card A) * 2 ^ T = m * 2 ^ T + card A * 2 ^ T := by ring
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : BitHypercube T → A → F,
      L (fun g => Sum.elim (x g) (u g) ∘ Sum.map coreArithmeticDef_578 id) *
      B fun g => Sum.elim (r (Sum.elim (x g) (u g) ∘ Sum.map coreArithmeticDef_578 id))
        fun q => x g (.inr (q.1, .inr q.2)),
    by simp only [CoreArithmeticNs3738.core_arithmetic_eq_lem_282, Fintype.card_sum]; omega,
    ((hL.core_arithmetic_eq_lem_22754 _).mul (hB.comp _ hφ)).core_arithmetic_prop_lem_8.mono (by simp only [CoreArithmeticNs3738.core_arithmetic_eq_lem_282]; omega)
      (by simp only [CoreArithmeticNs3738.core_arithmetic_eq_lem_282]; omega) fun _ _ => rfl,
    fun x => ⟨?_, WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun u _ => ((hn _).2.mono le_rfl (by simp only [CoreArithmeticNs3738.core_arithmetic_eq_lem_282]; omega)).mul
      ((hn' _).2.mono le_rfl (by simp only [CoreArithmeticNs3738.core_arithmetic_eq_lem_282]; omega))⟩, fun c hc => ?_⟩
  · refine (sum_prod_le_lem_34 _ _).trans ((sum_le_lem_1158 (m := m + p.cm) fun u =>
      (matrix_linear_le_lem_518 (hn _).1 (hn' _).1).trans_eq (by rw [add_mul])).trans_eq ?_)
    simp only [CoreArithmeticNs3738.core_arithmetic_eq_lem_282]
    rw [Nat.add_right_comm m]
  have hc' : c + (m + card A + p.cm) * 2 ^ T + MatrixLinearNs718.s ≤ h := by simpa only [CoreArithmeticNs3738.core_arithmetic_eq_lem_282] using hc
  have h1 := ((H c (by omega)).IsWittSubspaceLtPred2 (BitHypercube T → S' → F)).core_arithmetic_eq_lem_242 (coreArithmeticDef_1798 (BitHypercube T) S S')
  have h2 := ((hR (c + (m + card A) * 2 ^ T) (by omega)).sum_eq_lem_44
    (fun z (a b : BitHypercube T → S → F) (u : BitHypercube T → A → F) => L fun g => Sum.elim (core_arithmetic_eq_lem_224 z a b g) (u g))
    (fun z a b u g => r (Sum.elim (core_arithmetic_eq_lem_224 z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => sum_le_lem_1158 fun _ => (hn _).1).core_arithmetic_eq_lem_242 (coreArithmeticDef_1798 (BitHypercube T) S S')
  refine (h1.trans (h2.congr (fun z a b => by simp only [Finset.sum_mul, mul_assoc])
    fun _ _ _ => rfl)).congr
    (fun z a b => by rw [core_arithmetic_eq_lem_1764, mul_assoc]) fun z a b => ?_
  have hX : ∀ g (u : A → F), Sum.elim (core_arithmetic_eq_lem_224 z a b g) u ∘ Sum.map coreArithmeticDef_578 id =
      Sum.elim (core_arithmetic_eq_lem_224 z (coreArithmeticDef_1798 _ S S' a).1 (coreArithmeticDef_1798 _ S S' b).1 g) u := fun g u => by
    funext j; rcases j with (_ | ⟨_ | _, _⟩) | _ <;> rfl
  simp only [hX]
  rfl
lemma Box.use (H : CoreArithmeticNs3216 s α a f g) (H' : Box MatrixLinearNs718 h i p g) :
    Box MatrixLinearNs718 h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine Box.core_arithmetic_eq_lem_10632 (Box.core_arithmetic_exists_lem_4 (S := Empty) (e := 0) (m := 0)
    (fun x => L fun g => x g ∘ Sum.map Sum.inl id)
    (fun y => r (y ∘ Sum.map Sum.inl id)) (fun j => (hr j).core_arithmetic_eq_lem_22754 _) ((CoreArithmeticNs1730.core_arithmetic_prop_lem_3692 hL).core_arithmetic_eq_lem_22754 _)
    (fun x => ⟨by simpa using (hs _).abs_le_lem_2132, (hs _).tensor_liouville_eq_lem⟩)
    (fun c _ => (CoreArithmeticNs1732.core_arithmetic_eq_lem_114 _).congr (fun z a b => ?_) fun _ _ _ => rfl) H') ?_ ?_
  · have hX : ∀ g (u : A → F), Sum.elim (core_arithmetic_eq_lem_224 z a b g) u ∘ Sum.map Sum.inl id = Sum.elim (z g) u :=
        fun g u => by
      funext j; rcases j with _ | _ <;> rfl
    simp only [hX]
    rw [e, Subsingleton.elim a b]
    simp
  · simp only [CoreArithmeticNs3738.Le, CoreArithmeticNs3738.core_arithmetic_eq_lem_282, Fintype.card_empty]; omega
  · simp only [CoreArithmeticNs3738.core_arithmetic_eq_lem_282]; omega
lemma Box.both (H : Box MatrixLinearNs718 h i p f) (H' : Box MatrixLinearNs718 h (i + p.tensor_liouville_eq_lem) q g) (hf : ∀ x, TensorLiouvilleNs178 (f x))
    (hg : ∀ x, TensorLiouvilleNs178 (g x)) (hF : MatrixLinearNs718.Flat i (i + (p.tensor_liouville_eq_lem + q.tensor_liouville_eq_lem)) h) :
    Box MatrixLinearNs718 h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  refine Box.core_arithmetic_eq_lem_10632 (Box.core_arithmetic_exists_lem_4 (A := Empty) (S := S) (e := p.tensor_liouville_eq_lem) (m := p.cm)
    (fun x => B fun g => (x g ∘ Sum.inl) ∘ Sum.map Sum.inl id) (fun y k => y (.inl (.inl (.inr k))))
    (fun k => LinearRecurrenceNs152.polynomialRingsDef_42 _) (hB.core_arithmetic_eq_lem_22754 _) (fun x => hn _)
    (fun c hc => ((hR c hc).core_arithmetic_eq_lem_140 (fun z g i => z g (.inl i))
      (M := fun z => g fun g' k => z g' (.inr k))
      fun _ => hg _).congr (fun z a b => ?_) fun z a b => ?_) H') ?_ ?_
  all_goals first
    | (simp only [PlaquetteModels.both]; exact mul_right_comm _ _ _)
    | (simp only [CoreArithmeticNs3738.Le, CoreArithmeticNs3738.core_arithmetic_eq_lem_282, Fintype.card_empty]; omega)
    | (simp only [CoreArithmeticNs3738.core_arithmetic_eq_lem_282]; done)
    | (rw [Fintype.sum_unique]; congr 2; funext g j; rcases j with _ | _ <;> rfl)
lemma Box.IsWittSubspaceLtPred2 (H : Box MatrixLinearNs718 h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (BitHypercube T → ι ⊕ Bool × S → F) → ConvexMeasureNs1494, IsTensorLiouvilleEqPred28 (p.s + card S) p.α B ∧
    (∀ x, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ WittSubspaceNs1200 0 (i + p.tensor_liouville_eq_lem) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + MatrixLinearNs718.s ≤ h →
      CoreArithmeticNs1732 MatrixLinearNs718 h i p.tensor_liouville_eq_lem c (fun z (a b : BitHypercube T → S → F) => f z * propIndicator (a = b))
        fun z a b => B (core_arithmetic_eq_lem_224 z a b) := by
  obtain ⟨S₀, _, B, h_eq_hyp_2056, hB, hn, hR⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (h_eq_hyp_2056.trans hS)
  let E : (BitHypercube T → S → F) ≃ (BitHypercube T → S₀ → F) × (BitHypercube T → {s // s ∉ Set.range em} → F) :=
    (Equiv.piCongrRight fun _ => Equiv.arrowCongr ((Equiv.sumCongr em.toEquivRange
      (Equiv.refl _)).trans (Equiv.sumCompl _)).symm (Equiv.refl F)).trans (coreArithmeticDef_1798 _ _ _)
  refine ⟨fun x => B (fun g => x g ∘ Sum.map id (Prod.map id em)) *
      propIndicator ((fun g (s : {s // s ∉ Set.range em}) => x g (.inr (false, s.1))) =
        fun g s => x g (.inr (true, s.1))),
    ((hB.core_arithmetic_eq_lem_22754 _).mul (core_arithmetic_eq_lem_22734 _ _)).mono
      (by have := Fintype.card_subtype_le (· ∉ Set.range em); omega) le_rfl fun _ _ => rfl,
    fun x => ⟨(matrix_linear_le_lem_518 (hn _).1 ((convex_measure_le_lem_1518 _).trans_eq (pow_zero (2 : ℝ)).symm)).trans_eq
      (by rw [add_zero]), (hn _).2.mul (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem⟩,
    fun c hc => (((hR c hc).IsWittSubspaceLtPred2 (BitHypercube T → {s // s ∉ Set.range em} → F)).core_arithmetic_eq_lem_242 E).congr
      (fun z a b => ?_) fun z a b => ?_⟩
  · simp only [E, Equiv.trans_apply]
    rw [mul_assoc, ← core_arithmetic_eq_lem_1764, EmbeddingLike.apply_eq_iff_eq]
  · dsimp only
    congr 2
    funext g j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
end

end
end PlacedTensorLiouville.PlaquetteModels
