module

public import Proofs.CombinatoricsGraph.TensorLiouvilleNs30ConvexMeasure4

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
  obtain ⟨A, h1, h2⟩ := h
  let zmodDef_270 : (Y → F) ≃ Fin (2 ^ M) := Fintype.equivFinOfCardEq (by simp [hM])
  refine ⟨fun v x w => A v (deriv_eq_lem_876 x) fun p => zmodDef_270 fun k => w ((decide (p.1 ≠ v), p.2), k), fun y => ?_⟩
  rw [h2]
  refine (sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => zmodDef_270)) (by simp) fun u _ => ?_).symm
  refine prod_congr rfl fun v _ => congrArg _ (h1 v _ _ _ ?_)
  rintro ⟨a, i⟩ ⟨b, hb⟩
  refine congrArg zmodDef_270 (funext fun k => congrArg u (Prod.ext (Prod.ext ?_ rfl) rfl))
  by_cases ha : a = v
  · simp [convexMeasureDef_4, ha]
  · cases b
    · exact absurd hb ha
    · have : fl i a = v := hb
      subst this
      simp [convexMeasureDef_4, ha]

lemma abs_lt_lem_388 (j : ℕ) (s : SignType) (a : ℤ) : mono j (s, a) = ((s : ℤ) : ConvexMeasureNs1494) * mono j (1, a) := by
  rcases s with _ | _ | _ <;> simp [mono]
lemma tensor_liouville_eq_lem_570 (j : ℕ) (s : SignType) : mono j (s, 0) = ((s : ℤ) : ConvexMeasureNs1494) := by
  rw [abs_lt_lem_388]; simp [mono, ← AddMonoidAlgebra.one_def]
def TensorLiouvilleStruct26 (p : Prop) : SignType := if p then 1 else 0
lemma tensor_liouville_lt_lem_32 (j : ℕ) (p : Prop) : mono j (TensorLiouvilleStruct26 p, 0) = propIndicator p := by
  by_cases h : p <;> simp [tensor_liouville_eq_lem_570, TensorLiouvilleStruct26, h]
lemma tensor_liouville_prop_lem_154 {α β γ : Type} (Q : γ → Prop) {f : α → β} {g : α → γ} {e : β → γ} (hg : ∀ a, Q (g a))
    (he : ∀ b, Q (e b)) (b : β) : Q (Function.extend f g e b) := by
  rw [Function.extend_def]
  split_ifs
  exacts [hg _, he _]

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
  rw [TensorLiouvilleStruct]
  split_ifs
  · refine tensor_liouville_prop_lem_154 (fun p : SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
    rintro (j | _ | ⟨c, k⟩)
    · simp
    · simp
    · have := k.2
      fin_cases c <;> simp [WittSubspaceNs122.IsCombinatoricsGraphIffPred, abs_le] <;> omega
  · simp
lemma abs_le_lem_108 {D : ℕ} (h : ∀ j, |B.h j| ≤ D) (v u) : |(AbsStruct92 B nm v₀ A v u).2| ≤ D := by
  refine tensor_liouville_prop_lem_154 (fun p : SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
  rintro (j | o)
  · simp only [Sum.elim_inl]
    split_ifs <;> simp [h]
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
  simp only [CombinatoricsGraphNs932.core_arithmetic_eq_lem_17920, tensorLiouvilleDef_152, TensorLiouvilleStruct, AbsStruct92, Sum.elim_inl, Sum.elim_inr, (inj_eq_lem_188 nm).extend_apply, tensor_liouville_iff_lem_36, ← mul_sum]
  rcases st with a | o
  · have : ¬ complex_analytic_mem_lem (J := J) (z := z) (.inl a) (.inr true) := fun h => h a rfl
    simp only [this, ite_false, tensor_liouville_eq_lem_570, Sum.elim_inl, WittSubspaceNs122.term, hA]
    push_cast
    rw [SignType.coe_one, one_mul, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_congr rfl fun v _ => abs_lt_lem_388 _ _ _, prod_mul_distrib,
      prod_eq_single (f := fun v => mono j (1, _)) v₀ (fun v _ core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176, tensor_liouville_eq_lem_570]) (by simp)]
    simp
  · have : complex_analytic_mem_lem (J := J) (z := z) (.inr o) (.inr true) := nofun
    simp only [this, ite_true, Sum.elim_inr, tensor_liouville_lt_lem_32, prod_eq_lem_438]
    have key : ∀ u : (H × G) × Y → F, (∀ v (p : (Bool × G) × Y), u (convexMeasureDef_4 fl v p.1, p.2) = 0) ↔ u = 0 := fun u =>
      ⟨fun h => funext fun q => h q.1.1 ((false, q.1.2), q.2), fun h _ _ => by simp [h]⟩
    simp only [key]
    rw [sum_eq_lem_2162 (p := True) (by simp) (by simp), core_arithmetic_eq_zero_lem_910, mul_one]
    rcases o with _ | d
    exacts [tensor_liouville_lt_lem_32 _ _, rfl]

lemma sum_eq_zero_lem_266 (j : ℕ) {c : CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F} (hc : ¬ ∃ st, IsTensorLiouvilleLtPred2 nm st = c) (y : H × L → F) :
    ∑ u, (tensorLiouvilleDef_152 lo hi B I toX nm v₀ A j).core_arithmetic_eq_lem_17920 fl c y u = 0 := by
  refine sum_eq_zero fun u _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ v₀) ?_)
  simp only [tensorLiouvilleDef_152, AbsStruct92, Sum.elim_inl]
  rw [Function.extend_apply' _ _ _ hc]
  simp [mono]

include hA in
lemma tensor_liouville_eq_lem_954 (j : ℕ) (s : tensorLiouvilleDef_140) (x : IsCoreArithmeticEqPred2670 → H × L → F) :
    (tensorLiouvilleDef_152 lo hi B I toX nm v₀ A j).core_arithmetic_eq_lem_23790 fl κ s x = B.abs_sum_exists_of_deg_lem lo hi j κ I (fun b => toX (x b)) s := by
  rw [CombinatoricsGraphNs932.core_arithmetic_eq_lem_23790, prod_prop_of_sum_lem_2 nm s (fun b c => ∑ u, (tensorLiouvilleDef_152 lo hi B I toX nm v₀ A j).core_arithmetic_eq_lem_17920 fl c (x b) u)
    fun b c hc => sum_eq_zero_lem_266 lo hi B I toX nm v₀ A fl j hc _]
  simp only [sum_eq_lem_2268 lo hi B I toX nm v₀ A fl hA, WittSubspaceNs122.abs_sum_exists_of_deg_lem]

end
end PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs30
