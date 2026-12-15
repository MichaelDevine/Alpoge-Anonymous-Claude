module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1594Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

structure ConvexMeasureNs1812 (T : Type) [Preorder T] where
  o : T
  sh : ℝ → T → T
  mono_le_lem_8 : ∀ ϑ, Monotone (sh ϑ)
  convex_measure_le_lem_3572 : ∀ ϑ h_step_hyp_49074 l, sh h_step_hyp_49074 (sh ϑ l) ≤ sh (ϑ + h_step_hyp_49074) l ∧ sh (ϑ + h_step_hyp_49074) l ≤ sh h_step_hyp_49074 (sh ϑ l)
  convex_measure_le_lem_3750 : ∀ l, sh 0 l ≤ l
  matrix_eq_zero_lem_258 : ∀ ϑ, 0 ≤ ϑ → ∀ l, l ≤ sh ϑ l
  r : ℝ → ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ], Matrix ρ κ ℤ → (κ → T) → ℝ
  convex_measure_eq_zero_of_matrix_lem_6 : ∀ φ {ρ κ} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) l, r φ v l = 0
  matrix_card_eq_lem_6 : ∀ φ φ', φ ≤ φ' → ∀ {ρ κ} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => sh (-φ) o) = r φ v l + Fintype.card ρ * (φ' - φ)
  convex_measure_eq_of_matrix_lem_54 : ∀ φ ϑ {ρ κ} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r (φ - ϑ) v (fun i => sh ϑ (l i)) = r φ v l
  matrix_eq_lem_1958 : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (v' : Matrix ρ' κ' ℤ) l', r φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r φ v l + r φ v' l'
  convex_measure_le_of_matrix_lem_16 : ∀ φ {ρ κ κ'} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) l (q : Matrix κ κ' ℤ) l',
    (∀ i i', q i i' ≠ 0 → l' i' ≤ l i) → r φ (v * q) l' ≤ r φ v l
  convex_measure_le_of_matrix_lem_12 : ∀ φ {ρ ρ' κ} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) l,
    r φ (p * v) l ≤ r φ v l
  matrix_le_lem_154 : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) l',
    r φ v l + r φ v' l' ≤ r φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')
  tendsto_eq_lem_422 : ∀ l, Tendsto (fun φ => r φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0)

def ConvexMeasureNs1682.convexMeasureDef_204 {R : Type} [CommRing R] (N : ConvexMeasureNs1682.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.toCoreArithmeticNs170.Sub ι :=
  (N.shift (-φ) ι ⟨_, N.matrix_mem_lem_52 ι⟩).1
structure ConvexMeasureNs1682.ArtinGaloisNs2378 {R : Type} [CommRing R] (N : ConvexMeasureNs1682.{u} R) : Prop where
  chain : ∀ s, 0 ≤ s → ∀ ι [Fintype ι] (A : N.L ι), A ≤ N.shift s ι A
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ N.L ι,
    Tendsto (fun φ : ℝ => N.rel A (N.convexMeasureDef_204 (-φ) ι) + N.rel (N.convexMeasureDef_204 φ ι) A) atTop (𝓝 0)

structure ConvexMeasureNs1682.MatrixLinearNs62 {R : Type} [CommRing R] (N N' : ConvexMeasureNs1682.{u} R) where
  e : ∀ (ι : Type) [Fintype ι], N.L ι ≃o N'.L ι
  rel : ∀ ι [Fintype ι] (A B : N.L ι), N'.rel (e ι A).1 (e ι B).1 = N.rel A.1 B.1
  o : ∀ ι [Fintype ι], e ι ⟨_, N.matrix_mem_lem_52 ι⟩ = ⟨_, N'.matrix_mem_lem_52 ι⟩
  shift : ∀ s ι [Fintype ι] A, e ι (N.shift s ι A) = N'.shift s ι (e ι A)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (h : A.1.map t ∈ N.L κ), CoreArithmeticEvalNs t →
    (e κ ⟨_, h⟩).1 = (e ι A).1.map t
  convex_measure_prop_of_matrix_lem_4 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (B : N.L κ),
    (e ι ⟨_, N.core_arithmetic_prop_of_matrix_lem_134 t A.1 A.2 B.1 B.2⟩).1 = (e ι A).1 ⊓ (e κ B).1.tensorLiouvilleDef_10 t
  convex_measure_eq_lem_4092 : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : N.L ι) (B : N.L κ),
    (e (ι ⊕ κ) ⟨_, N.prop_fld_1266 A.1 A.2 B.1 B.2⟩).1 = (e ι A).1.convex_measure_eq_lem_4092 (e κ B).1

namespace ConvexMeasureNs1812
variable {T : Type} [Preorder T] (τ : ConvexMeasureNs1812 T)

structure CoreArithmeticNs866 where
  N : CoreArithmeticNs3872.{0} ℤ
  U : T → N.toCoreArithmeticNs170.Sub Unit
  mono : Monotone U
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.rel (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l)

structure ConvexMeasureNs462 where
  N : ConvexMeasureNs1682.{0} ℤ
  core_arithmetic_prop_of_prime_lem_8 : N.ArtinGaloisNs2378
  U : T → N.toCoreArithmeticNs170.Sub Unit
  mono : Monotone U
  prop_fld_522 : ∀ φ, U (τ.sh (-φ) τ.o) = N.convexMeasureDef_204 φ Unit
  gen : N.GeneralPosition fun p : T × ℝ => U p.1 ⊔ N.convexMeasureDef_204 p.2 Unit
  shift : ∀ ϑ φ l, (N.shift ϑ Unit ⟨_, gen.1 (l, φ)⟩).1 = U (τ.sh ϑ l) ⊔ N.convexMeasureDef_204 (φ - ϑ) Unit
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v (fun i => U (l i)) ⊔ N.convexMeasureDef_204 φ ρ) = τ.r φ v l - Fintype.card ρ * φ

structure Real where
  C : Closed2
  U : T → C.Sub Unit
  mem : ∀ l, U l ∈ C.C Unit
  mono : Monotone U
  prop_fld_522 : U τ.o = C.o
  prop_fld_1348 : ∀ ϑ l, U (τ.sh ϑ l) = C.tensorPower (-ϑ) (U l)
  gen : C.toConvexMeasureNs1682.GeneralPosition fun p : T × ℝ => C.coreArithmeticDef_804 p.2 (U p.1)
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (C.coreArithmeticDef_804 φ (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => U (l i))) = τ.r φ v l - Fintype.card ρ * φ

end ConvexMeasureNs1812

end PlacedTensorLiouville
