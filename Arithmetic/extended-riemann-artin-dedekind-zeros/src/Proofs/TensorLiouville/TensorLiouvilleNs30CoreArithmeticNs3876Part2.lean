module
public import Proofs.CombinatoricsGraph.TensorLiouvilleNs30ConvexMeasure4Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs30
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G IsCoreArithmeticEqPred2670 MatrixLinearNs1586 L Y X : Type} [Fintype H] [Fintype G] [Fintype IsCoreArithmeticEqPred2670] [Fintype MatrixLinearNs1586] [Fintype L] [Fintype Y]
  {J z lo hi κ : ℕ}

def CoreArithmeticNs3876 (Y : Type) [Fintype Y] (fl : G → Equiv.Perm H) (toX : (H × L → F) → X) (t : X → ℤ) : Prop :=
  ∃ A : H → (L → F) → ((Bool × G) × Y → F) → SignType, ∀ y, t (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A v (fun l => y (v, l)) (fun p => u (convexMeasureDef_4 fl v p.1, p.2)) : ℤ)

lemma tensor_liouville_eq_lem_814 {Λ : Type} {M : ℕ} {core_arithmetic_le_lem_2850 : DecidableEq H} {core_arithmetic_le_lem_3670 : Fintype (H × G)}
    {core_arithmetic_le_lem_3792 : DecidableEq (H × G)} {fl : G → Equiv.Perm H} {t : (H → Λ) → ℤ}
    (h : @HasBoundedEdgeChannelSignFactorization H (H × G) _ core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 (fun _ => Λ) (fun p c => cond c (fl p.2 p.1) p.1) (fun _ => M) t)
    (hM : card Y = M) (deriv_eq_lem_876 : (L → F) → Λ) : CoreArithmeticNs3876 Y fl (fun y v => deriv_eq_lem_876 fun l => y (v, l)) t := by
  obtain rfl : core_arithmetic_le_lem_3670 = instFintypeProd H G := Subsingleton.elim _ _
  obtain ⟨A, h1, h2⟩ := h
  have zmodDef_270 : (Y → F) ≃ Fin (2 ^ M) := Fintype.equivFinOfCardEq (by simp [hM])
  refine ⟨fun v l w => A v (deriv_eq_lem_876 l) fun p => zmodDef_270 fun q => w ((decide (p.1 ≠ v), p.2), q), fun y => ?_⟩
  rw [h2]
  symm
  convert Fintype.sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => zmodDef_270)) _ _ fun u => ?_
  refine Finset.prod_congr rfl fun v _ => congrArg _ (h1 v _ _ _ fun ⟨a, g⟩ ⟨b, hb⟩ => ?_)
  show zmodDef_270 _ = zmodDef_270 _
  congr 2; funext q
  by_cases ha : a = v
  · simp [convexMeasureDef_4, ha]
  · cases b
    · exact absurd hb ha
    · simp only [Bool.cond_true] at hb
      subst hb
      simp [convexMeasureDef_4, ha]

lemma abs_lt_lem_388 (j : ℕ) (s : SignType) (a : ℤ) : mono j (s, a) = ((s : ℤ) : ConvexMeasureNs1494) * mono j (1, a) := by
  rw [mono, mono, AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single, zero_add]; simp
lemma tensor_liouville_eq_lem_570 (j : ℕ) (s : SignType) : mono j (s, 0) = ((s : ℤ) : ConvexMeasureNs1494) := by
  rw [mono, AddMonoidAlgebra.intCast_def, Finsupp.single_zero]; rfl
def TensorLiouvilleStruct26 (p : Prop) : SignType := if p then 1 else 0
lemma tensor_liouville_lt_lem_32 (j : ℕ) (p : Prop) : mono j (TensorLiouvilleStruct26 p, 0) = propIndicator p := by
  rw [tensor_liouville_eq_lem_570, TensorLiouvilleStruct26, propIndicator]; split_ifs <;> simp
lemma tensor_liouville_prop_lem_154 {α β γ : Type} (Q : γ → Prop) {f : α → β} {g : α → γ} {e : β → γ} (hg : ∀ a, Q (g a))
    (he : ∀ b, Q (e b)) (b : β) : Q (Function.extend f g e b) := by
  rw [Function.extend_def]; split_ifs; exacts [hg _, he _]

variable (B : WittSubspaceNs122 X J z) (lo hi) (I : X → Prop) (toX : (H × L → F) → X) (nm : ComplexAnalyticNs18 J z ↪ (MatrixLinearNs1586 → F)) (v₀ : H)
  (A : Fin J → H → (L → F) → ((Bool × G) × Y → F) → SignType)

def TensorLiouvilleStruct (u : (CoreArithmeticNs2402 ⊕ MatrixLinearNs1586) ⊕ H × L → F) : SignType × ℤ :=
  if u (.inl fail) = 1 then Function.extend (IsTensorLiouvilleLtPred2 nm) (Sum.elim (fun _ => (1, 0)) fun o =>
    o.elim (TensorLiouvilleStruct26 (I (toX fun p => u (.inr p))), 0) fun d => B.IsCombinatoricsGraphIffPred lo hi d.1 d.2 (toX fun p => u (.inr p)))
    (fun _ => (0, 0)) fun k => u (.inl k) else (1, 0)
def AbsStruct92 (v : H) (u : (CoreArithmeticNs2402 ⊕ MatrixLinearNs1586) ⊕ L ⊕ (Bool × G) × Y → F) : SignType × ℤ :=
  Function.extend (IsTensorLiouvilleLtPred2 nm) (Sum.elim
    (fun j => (A j v (fun l => u (.inr (.inl l))) fun p => u (.inr (.inr p)), if v = v₀ then -B.h j else 0))
    fun _ => (TensorLiouvilleStruct26 (∀ p, u (.inr (.inr p)) = 0), 0)) (fun _ => (0, 0)) fun k => u (.inl k)

lemma abs_le_lem_1688 {D : ℕ} (h1 : lo ≤ D) (h2 : hi + z ≤ D) (u) : |(TensorLiouvilleStruct lo hi B I toX nm u).2| ≤ D := by
  unfold TensorLiouvilleStruct; split_ifs
  · refine tensor_liouville_prop_lem_154 (fun q : SignType × ℤ => |q.2| ≤ D) ?_ (fun _ => by simp) _
    rintro (j | _ | ⟨c, k⟩)
    · simp
    · simp
    · have := k.2; fin_cases c <;> simp [WittSubspaceNs122.IsCombinatoricsGraphIffPred] <;> rw [abs_le] <;> constructor <;> omega
  · simp
lemma abs_le_lem_108 {D : ℕ} (h : ∀ j, |B.h j| ≤ D) (v u) : |(AbsStruct92 B nm v₀ A v u).2| ≤ D := by
  refine tensor_liouville_prop_lem_154 (fun q : SignType × ℤ => |q.2| ≤ D) ?_ (fun _ => by simp) _
  rintro (j | _)
  · dsimp only [Sum.elim_inl]; split_ifs
    · simpa using h j
    · simp
  · simp

def tensorLiouvilleDef_152 (j : ℕ) : CombinatoricsGraphNs932 H G MatrixLinearNs1586 L Y where
  MatrixLinearNs2504 u := mono j (TensorLiouvilleStruct lo hi B I toX nm u)
  zmodDef_386 v u := mono j (AbsStruct92 B nm v₀ A v u)
  good c y h := by simp [TensorLiouvilleStruct, h, tensor_liouville_eq_lem_570]

variable (fl : G → Equiv.Perm H) (hA : ∀ j y, B.t j (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A j v (fun l => y (v, l)) (fun p => u (convexMeasureDef_4 fl v p.1, p.2)) : ℤ))

include hA in
lemma sum_eq_lem_2268 (j : ℕ) (st : ComplexAnalyticNs18 J z) (y : H × L → F) :
    ∑ u, (tensorLiouvilleDef_152 lo hi B I toX nm v₀ A j).core_arithmetic_eq_lem_17920 fl (IsTensorLiouvilleLtPred2 nm st) y u = B.term lo hi j I (toX y) st := by
  have hinj := inj_eq_lem_188 nm
  rcases st with i | o
  · have hf : ¬ IsTensorLiouvilleLtPred2 nm (.inl i) fail = 1 := by rw [tensor_liouville_iff_lem_36]; simp [complex_analytic_mem_lem]
    simp only [CombinatoricsGraphNs932.core_arithmetic_eq_lem_17920, tensorLiouvilleDef_152, TensorLiouvilleStruct, AbsStruct92, Sum.elim_inl, Sum.elim_inr, hf, ↓reduceIte, hinj.extend_apply]
    rw [tensor_liouville_eq_lem_570]
    simp_rw [abs_lt_lem_388 _ (A i _ _ _)]
    simp_rw [Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single v₀ (fun v _ core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176, tensor_liouville_eq_lem_570]) (by simp)]
    simp [WittSubspaceNs122.term, ← Finset.sum_mul, hA]
  · have hf : IsTensorLiouvilleLtPred2 nm (.inr o) fail = 1 := by rw [tensor_liouville_iff_lem_36]; simp [complex_analytic_mem_lem]
    simp only [CombinatoricsGraphNs932.core_arithmetic_eq_lem_17920, tensorLiouvilleDef_152, TensorLiouvilleStruct, AbsStruct92, Sum.elim_inl, Sum.elim_inr, hf, ↓reduceIte, hinj.extend_apply, tensor_liouville_lt_lem_32]
    rw [← Finset.mul_sum]
    have h1 : ∑ u : (H × G) × Y → F, ∏ v, (propIndicator (∀ p : (Bool × G) × Y, u (convexMeasureDef_4 fl v p.1, p.2) = 0) : ConvexMeasureNs1494) = 1 := by
      simp_rw [prod_eq_lem_438]
      rw [sum_eq_lem_2162 (p := True) (fun _ _ => trivial) fun _ => ⟨0, fun _ _ => rfl, fun u hu => ?_⟩, core_arithmetic_eq_zero_lem_910]
      funext ⟨⟨a, g⟩, w⟩
      exact hu a ((false, g), w)
    rw [h1, mul_one]
    rcases o with _ | d
    · exact tensor_liouville_lt_lem_32 _ _
    · rfl

lemma sum_eq_zero_lem_266 (j : ℕ) {c : CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F} (hc : ¬ ∃ st, IsTensorLiouvilleLtPred2 nm st = c) (y : H × L → F) :
    ∑ u, (tensorLiouvilleDef_152 lo hi B I toX nm v₀ A j).core_arithmetic_eq_lem_17920 fl c y u = 0 := by
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [CombinatoricsGraphNs932.core_arithmetic_eq_lem_17920, Finset.prod_eq_zero (Finset.mem_univ v₀), mul_zero]
  simp only [tensorLiouvilleDef_152, AbsStruct92, Sum.elim_inl]
  rw [Function.extend_apply' _ _ _ hc, tensor_liouville_eq_lem_570]; simp

include hA in
lemma tensor_liouville_eq_lem_954 (j : ℕ) (s : tensorLiouvilleDef_140) (x : IsCoreArithmeticEqPred2670 → H × L → F) :
    (tensorLiouvilleDef_152 lo hi B I toX nm v₀ A j).core_arithmetic_eq_lem_23790 fl κ s x = B.abs_sum_exists_of_deg_lem lo hi j κ I (fun b => toX (x b)) s := by
  rw [CombinatoricsGraphNs932.core_arithmetic_eq_lem_23790, prod_prop_of_sum_lem_2 nm s _ fun b c hc => sum_eq_zero_lem_266 (hc := hc) ..]
  exact Finset.sum_congr rfl fun st _ => congrArg _ (Finset.prod_congr rfl fun b _ => sum_eq_lem_2268 (hA := hA) ..)

end
end PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs30
