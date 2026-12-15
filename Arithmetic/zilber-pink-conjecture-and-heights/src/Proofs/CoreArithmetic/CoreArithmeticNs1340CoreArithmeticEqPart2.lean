module

public import Proofs.CoreArithmetic.CoreArithmeticNs1340CoreArithmeticLePart4

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1340
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B]
  [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  {D : ConvexMeasureNs2180 B}

theorem core_arithmetic_eq_lem_13362 (t : CoreArithmeticNs3194 D Z' W') {S : ConvexMeasureNs1988 B Z' W' V X'} {T : ConvexMeasureNs1988 B Z W V X}
    (e : Z' ≃ Z) (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) :
    ∃ t' : CoreArithmeticNs3194 D Z W, (∀ b, t'.core_arithmetic_eq_lem_36 b = t.core_arithmetic_eq_lem_36 b) ∧ (∀ i, t'.matrixLinearDef_886 i = t.matrixLinearDef_886 i) ∧
      TensorRestricts (t.coreArithmeticDef_350 S) (t'.coreArithmeticDef_350 T) := by
  classical
  refine ⟨⟨t.MatrixLinearNs380, t.AbelianHeightsNs490, t.Dc, fun b l z => k (t.u b l (e.symm z)),
    fun b l z => t.θ b l (e.symm z), t.η⟩, fun _ => rfl, fun _ => rfl,
    TensorRestricts.sub' (fun | .inl v => g v | .inr _ => id) fun x => ?_⟩
  refine sum_congr rfl fun l _ => if_congr Iff.rfl (congrArg (_ * ·) ?_) rfl
  refine (Fintype.sum_equiv (.piCongrRight fun _ => e.symm) _ _ fun z => ?_).symm
  simp only [h, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.apply_symm_apply] <;> rfl

variable {MatrixLinearNs380 AbelianHeightsNs490 : Type} {Dc : D.J → Type} [Fintype MatrixLinearNs380] [Nonempty MatrixLinearNs380] [Fintype AbelianHeightsNs490] [Nonempty AbelianHeightsNs490]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)] {n : ℕ}

def artinGaloisDef_14 (l : B → Fin n → MatrixLinearNs380) (x : ∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) :
    ∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p
  | .inl p => x (.inl p)
  | .inr j => fun i =>
    (l (D.convexMeasureDef_774 j) i, x (.inl (.inr (.inr (.inl j)))) i, x (.inl (.inr (.inr (.inr j)))) i)

open Classical in
theorem core_arithmetic_eq_lem_25828 (T : ConvexMeasureNs1988 B Z W V X) (z : B → Fin n → Z × MatrixLinearNs380) (w : B → Fin n → W)
    (x : ∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) : (IsAbsEqPred4 D MatrixLinearNs380 AbelianHeightsNs490 Dc T).tensorPower n z w x =
      if x = artinGaloisDef_14 (fun b i => (z b i).2) x ∧
          ∀ a, D.val_fld_1856 a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2 then
        T.tensorPower n (fun b i => (z b i).1) w fun v => x (.inl (.inl v)) else 0 := by
  classical
  simp only [ConvexMeasureNs1988.tensorPower, IsAbsEqPred4]
  rw [Fintype.prod_ite_zero]
  congr 1
  refine propext ⟨fun h => ⟨funext fun p => ?_, fun a ha => funext fun i => (h i).1 a ha⟩,
    fun h i => ⟨fun a ha => congrFun (h.2 a ha) i, fun j => congrFun (congrFun h.1 (.inr j)) i⟩⟩
  rcases p with p | j
  exacts [rfl, funext fun i => (h i).2 j]

open Classical in
def coreArithmeticDef_1472 (u : B → (Fin n → Z × MatrixLinearNs380) → Fin n → W) (θ : B → (Fin n → Z × MatrixLinearNs380) → ℚ)
    (φ : D.J → (∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) → ℚ)
    (x₀ : ∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) :
    CoreArithmeticNs3194 D (Fin n → Z) (Fin n → W) where
  MatrixLinearNs380 := Fin n → MatrixLinearNs380
  AbelianHeightsNs490 := Fin n → AbelianHeightsNs490
  Dc j := Fin n → Dc j
  u b l z := u b fun i => (z i, l i)
  θ b l z := θ b fun i => (z i, l i)
  η j l c m := φ j (Function.update x₀ (.inr j) fun i => (l i, c i, m i))

def absDef_296 (u : B → (Fin n → Z × MatrixLinearNs380) → Fin n → W) (θ : B → (Fin n → Z × MatrixLinearNs380) → ℚ)
    (φ : D.J → (∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) → ℚ)
    (x₀ : ∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) :
    ∀ p, (Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X (.inl p)) →
      matrix_linear_mem_lem_2650 (fun v => Fin n → X v) (coreArithmeticDef_1472 u θ φ x₀).CoreArithmeticStruct234 p
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr (.inl _)) => id
  | .inr (.inr (.inr _)) => id

def coreArithmeticDef_1770 : (B → Fin n → MatrixLinearNs380) × (B → Fin n → Z) ≃ (B → Fin n → Z × MatrixLinearNs380) where
  toFun p b i := (p.2 b i, p.1 b i)
  invFun z := (fun b i => (z b i).2, fun b i => (z b i).1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem core_arithmetic_eq_lem_11506 {P₀ : Type} (T : ConvexMeasureNs1988 B Z W V X) (pl : V ⊕ D.A ⊕ D.J ⊕ D.J → P₀)
    (u : B → (Fin n → Z × MatrixLinearNs380) → Fin n → W) (θ : B → (Fin n → Z × MatrixLinearNs380) → ℚ)
    {φ : D.J → (∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) → ℚ} (hφ : IsCoreArithmeticEqPred1020 (Sum.map pl id) φ)
    (x₀ x : ∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) :
    coreArithmeticDef_2140 (Sum.map pl id) φ (((IsAbsEqPred4 D MatrixLinearNs380 AbelianHeightsNs490 Dc T).tensorPower n).abelian_heights_le_lem u θ) x =
      (coreArithmeticDef_1472 u θ φ x₀).coreArithmeticDef_350 (T.tensorPower n) fun p => absDef_296 u θ φ x₀ p (x (.inl p)) := by
  classical
  have hf : ∀ (l : B → Fin n → MatrixLinearNs380) (x' : ∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p),
      (∀ p, x' (.inl p) = x (.inl p)) → artinGaloisDef_14 l x' = artinGaloisDef_14 l x := fun l x' h =>
    funext fun p => by rcases p with p | j <;> simp [artinGaloisDef_14, h]
  have hη : ∀ (l : B → Fin n → MatrixLinearNs380) j, (coreArithmeticDef_1472 u θ φ x₀).η j (l (D.convexMeasureDef_774 j))
      (x (.inl (.inr (.inr (.inl j))))) (x (.inl (.inr (.inr (.inr j))))) = φ j (artinGaloisDef_14 l x) := by
    refine fun l j => hφ j _ _ fun p hp => ?_
    rcases p with p | j'
    · simp at hp
    · simp at hp
      subst hp
      simp [artinGaloisDef_14]
  simp only [coreArithmeticDef_2140, ConvexMeasureNs1988.abelian_heights_le_lem, CoreArithmeticNs3194.coreArithmeticDef_350, mul_sum, Finset.ite_sum_zero]
  rw [sum_comm]
  refine Eq.trans ?_ (Fintype.sum_prod_type' _)
  refine Fintype.sum_equiv coreArithmeticDef_1770.symm _ _ fun z => ?_
  have h1 : ∀ p, (Sum.map pl id p).isLeft → artinGaloisDef_14 (fun b i => (z b i).2) x p = x p := by
    rintro (p | j) hp
    exacts [rfl, by simp at hp]
  rw [sum_eq_single (artinGaloisDef_14 (fun b i => (z b i).2) x), ite_cond_eq_true _ _ (eq_true h1), core_arithmetic_eq_lem_25828]
  · by_cases hc : ∀ a, D.val_fld_1856 a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2
    · rw [ite_cond_eq_true, ite_cond_eq_true]
      · refine congrArg₂ (· * ·) (prod_congr rfl fun j _ => ?_) ?_
        · exact (hη (fun b i => (z b i).2) j).symm
        · rfl
      all_goals first | exact eq_true hc | (apply eq_true; exact ⟨(hf _ _ fun _ => rfl).symm, hc⟩)
    · rw [ite_cond_eq_false, ite_cond_eq_false, mul_zero, mul_zero]
      all_goals first | exact eq_false hc | (apply eq_false; exact fun h => hc h.2)
  · intro x' _ hx'
    by_cases hC : ∀ p, (Sum.map pl id p).isLeft → x' p = x p
    · rw [ite_cond_eq_true _ _ (eq_true hC), core_arithmetic_eq_lem_25828, ite_cond_eq_false, mul_zero, mul_zero]
      apply eq_false
      exact fun h => hx' (h.1.trans (hf _ _ fun p => hC (.inl p) rfl))
    · exact ite_cond_eq_false _ _ (eq_false hC)
  · simp

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1340
