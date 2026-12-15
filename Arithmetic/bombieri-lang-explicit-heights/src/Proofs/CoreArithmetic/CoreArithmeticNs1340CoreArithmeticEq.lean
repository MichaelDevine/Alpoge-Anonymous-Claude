module

public import Proofs.CoreArithmetic.CoreArithmeticNs1340CoreArithmeticLePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1340
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  {D : ConvexMeasureNs2180 B}

theorem core_arithmetic_eq_lem_13362 (t : CoreArithmeticNs3194 D Z' W') {S : ConvexMeasureNs1988 B Z' W' V X'} {T : ConvexMeasureNs1988 B Z W V X} (e : Z' ≃ Z)
    (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) :
    ∃ t' : CoreArithmeticNs3194 D Z W, (∀ b, t'.core_arithmetic_eq_lem_36 b = t.core_arithmetic_eq_lem_36 b) ∧ (∀ i, t'.matrixLinearDef_886 i = t.matrixLinearDef_886 i) ∧
      TensorRestricts (t.coreArithmeticDef_350 S) (t'.coreArithmeticDef_350 T) := by
  let t' : CoreArithmeticNs3194 D Z W :=
    { MatrixLinearNs380 := t.MatrixLinearNs380, AbelianHeightsNs490 := t.AbelianHeightsNs490, Dc := t.Dc, η := t.η
      u := fun b l z => k (t.u b l (e.symm z))
      θ := fun b l z => t.θ b l (e.symm z) }
  let r : ∀ p, matrix_linear_mem_lem_2650 X' t.CoreArithmeticStruct234 p → matrix_linear_mem_lem_2650 X t'.CoreArithmeticStruct234 p := fun p => match p with
    | .inl v => g v
    | .inr _ => id
  refine ⟨t', fun _ => rfl, fun _ => rfl, TensorRestricts.sub' r fun x => ?_⟩
  refine sum_congr rfl fun l _ => if_congr Iff.rfl (congrArg _ ?_) rfl
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => ?_
  simp only [h, t', r, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
  rfl

variable {MatrixLinearNs380 AbelianHeightsNs490 : Type} {Dc : D.J → Type} [Fintype MatrixLinearNs380] [Nonempty MatrixLinearNs380] [Fintype AbelianHeightsNs490] [Nonempty AbelianHeightsNs490]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)] {n : ℕ}

def artinGaloisDef_14 (l : B → Fin n → MatrixLinearNs380) (x : ∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) : ∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p
  | .inl p => x (.inl p)
  | .inr j => fun i => (l (D.convexMeasureDef_774 j) i, x (.inl (.inr (.inr (.inl j)))) i, x (.inl (.inr (.inr (.inr j)))) i)

open Classical in
theorem core_arithmetic_eq_lem_25828 (T : ConvexMeasureNs1988 B Z W V X) (z : B → Fin n → Z × MatrixLinearNs380) (w : B → Fin n → W)
    (x : ∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) : (IsAbsEqPred4 D MatrixLinearNs380 AbelianHeightsNs490 Dc T).tensorPower n z w x =
      if x = artinGaloisDef_14 (fun b i => (z b i).2) x ∧
          ∀ a, D.val_fld_1856 a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2 then
        T.tensorPower n (fun b i => (z b i).1) w fun v => x (.inl (.inl v)) else 0 := by
  simp only [ConvexMeasureNs1988.tensorPower, IsAbsEqPred4, Fintype.prod_ite_zero]
  refine ite_congr (propext ⟨fun h => ⟨funext ?_, fun a ha => funext fun i => (h i).1 a ha⟩,
    fun h i => ⟨fun a ha => congrFun (h.2 a ha) i, fun j => congrFun (congrFun h.1 (.inr j)) i⟩⟩)
    (fun _ => rfl) fun _ => rfl
  rintro (p | j)
  · rfl
  · exact funext fun i => (h i).2 j

open Classical in
def coreArithmeticDef_1472 (u : B → (Fin n → Z × MatrixLinearNs380) → Fin n → W) (θ : B → (Fin n → Z × MatrixLinearNs380) → ℚ)
    (φ : D.J → (∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) → ℚ) (x₀ : ∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) :
    CoreArithmeticNs3194 D (Fin n → Z) (Fin n → W) where
  MatrixLinearNs380 := Fin n → MatrixLinearNs380
  AbelianHeightsNs490 := Fin n → AbelianHeightsNs490
  Dc j := Fin n → Dc j
  u b l z := u b fun i => (z i, l i)
  θ b l z := θ b fun i => (z i, l i)
  η j l c m := φ j (Function.update x₀ (.inr j) fun i => (l i, c i, m i))

def absDef_296 (u : B → (Fin n → Z × MatrixLinearNs380) → Fin n → W) (θ : B → (Fin n → Z × MatrixLinearNs380) → ℚ)
    (φ : D.J → (∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) → ℚ) (x₀ : ∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) :
    ∀ p, (Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X (.inl p)) → matrix_linear_mem_lem_2650 (fun v => Fin n → X v) (coreArithmeticDef_1472 u θ φ x₀).CoreArithmeticStruct234 p
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr (.inl _)) => id
  | .inr (.inr (.inr _)) => id

def coreArithmeticDef_1770 : (B → Fin n → MatrixLinearNs380) × (B → Fin n → Z) ≃ (B → Fin n → Z × MatrixLinearNs380) where
  toFun p b i := (p.2 b i, p.1 b i)
  invFun z := (fun b i => (z b i).2, fun b i => (z b i).1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sum_eq_lem_28 {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (f : ι → ℚ) :
    (if c then ∑ z, f z else 0) = ∑ z, if c then f z else 0 := by
  split_ifs <;> simp

theorem core_arithmetic_eq_lem_11506 {P₀ : Type} (T : ConvexMeasureNs1988 B Z W V X) (pl : V ⊕ D.A ⊕ D.J ⊕ D.J → P₀)
    (u : B → (Fin n → Z × MatrixLinearNs380) → Fin n → W) (θ : B → (Fin n → Z × MatrixLinearNs380) → ℚ)
    {φ : D.J → (∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) → ℚ} (hφ : IsCoreArithmeticEqPred1020 (Sum.map pl id) φ)
    (x₀ x : ∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) :
    coreArithmeticDef_2140 (Sum.map pl id) φ (((IsAbsEqPred4 D MatrixLinearNs380 AbelianHeightsNs490 Dc T).tensorPower n).abelian_heights_le_lem u θ) x =
      (coreArithmeticDef_1472 u θ φ x₀).coreArithmeticDef_350 (T.tensorPower n) fun p => absDef_296 u θ φ x₀ p (x (.inl p)) := by
  classical
  have tensorLiouvilleDef_128 : ∀ (l : B → Fin n → MatrixLinearNs380) (x' : ∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p),
      (∀ p, (Sum.map pl id p).isLeft → x' p = x p) → x' = artinGaloisDef_14 l x' → x' = artinGaloisDef_14 l x := fun l x' h1 h2 => by
    have h3 : ∀ p, x' (.inl p) = x (.inl p) := fun p => h1 _ rfl
    rw [h2]
    funext p
    rcases p with p | j
    · exact h3 p
    · simp only [artinGaloisDef_14, h3]
  have hnew : ∀ (l : B → Fin n → MatrixLinearNs380) p, (Sum.map pl id p).isLeft → artinGaloisDef_14 l x p = x p := fun l p hp => by
    rcases p with p | j
    · rfl
    · simp at hp
  have hφ' : ∀ (l : B → Fin n → MatrixLinearNs380) j, φ j (artinGaloisDef_14 l x) = (coreArithmeticDef_1472 u θ φ x₀).η j (l (D.convexMeasureDef_774 j))
      (x (.inl (.inr (.inr (.inl j))))) (x (.inl (.inr (.inr (.inr j))))) := fun l j => hφ j _ _ fun p hp => by
    rcases p with p | j'
    · simp at hp
    · obtain rfl : j' = j := by simpa using hp
      rw [Function.update_self]
      rfl
  simp only [coreArithmeticDef_2140, ConvexMeasureNs1988.abelian_heights_le_lem, mul_sum, CoreArithmeticNs3194.coreArithmeticDef_350]
  simp only [sum_eq_lem_28]
  rw [sum_comm, ← (coreArithmeticDef_1770 (B := B) (Z := Z) (MatrixLinearNs380 := MatrixLinearNs380) (n := n)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (artinGaloisDef_14 l x) _ (by simp), ite_eq_left (hnew l), core_arithmetic_eq_lem_25828, mul_ite, mul_ite, mul_zero, mul_zero]
  · refine @if_ctx_congr _ _ _ _ (_) _ _ _ _ ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩ (fun _ => ?_) fun _ => rfl
    · funext p
      rcases p with p | j <;> rfl
    · rw [prod_congr rfl fun j _ => hφ' l j]
      rfl
  · intro x' _ hx
    split_ifs with h1
    · rw [core_arithmetic_eq_lem_25828, ite_eq_right fun h => hx (tensorLiouvilleDef_128 l x' h1 h.1), mul_zero, mul_zero]
    · rfl

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1340
