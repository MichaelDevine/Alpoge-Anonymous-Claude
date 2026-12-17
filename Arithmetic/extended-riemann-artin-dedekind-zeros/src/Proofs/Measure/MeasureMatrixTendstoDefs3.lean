module

public import Proofs.Measure.MeasureIntegrableMatrixDefs2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

structure AuxNs5589 (T : Type) [Preorder T] where
  o : T
  sh : ℝ → T → T
  aux_sym_449 : ∀ ϑ, Monotone (sh ϑ)
  aux_sym_9039 : ∀ ϑ h_step_43419 l, sh h_step_43419 (sh ϑ l) ≤ sh (ϑ + h_step_43419) l ∧ sh (ϑ + h_step_43419) l ≤ sh h_step_43419 (sh ϑ l)
  aux_sym_9410 : ∀ l, sh 0 l ≤ l
  aux_sym_9354 : ∀ ϑ, 0 ≤ ϑ → ∀ l, l ≤ sh ϑ l
  r : ℝ → ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ], Matrix ρ κ ℤ → (κ → T) → ℝ
  aux_sym_5478 : ∀ φ {ρ κ} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) l, r φ v l = 0
  aux_sym_9589 : ∀ φ φ', φ ≤ φ' → ∀ {ρ κ} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => sh (-φ) o) = r φ v l + Fintype.card ρ * (φ' - φ)
  aux_sym_3003 : ∀ φ ϑ {ρ κ} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r (φ - ϑ) v (fun i => sh ϑ (l i)) = r φ v l
  aux_sym_7079 : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (v' : Matrix ρ' κ' ℤ) l', r φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r φ v l + r φ v' l'
  aux_sym_4459 : ∀ φ {ρ κ κ'} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) l (q : Matrix κ κ' ℤ) l',
    (∀ i i', q i i' ≠ 0 → l' i' ≤ l i) → r φ (v * q) l' ≤ r φ v l
  aux_sym_4239 : ∀ φ {ρ ρ' κ} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) l,
    r φ (p * v) l ≤ r φ v l
  aux_sym_6062 : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) l',
    r φ v l + r φ v' l' ≤ r φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')
  aux_sym_7486 : ∀ l, Tendsto (fun φ => r φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0)

def AuxStruct262.auxDef_3261 {R : Type} [CommRing R] (N : AuxStruct262.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.toAuxStruct26.Sub ι :=
  (N.shift (-φ) ι ⟨_, N.aux_sym_2712 ι⟩).1
structure AuxStruct262.AuxNs5212 {R : Type} [CommRing R] (N : AuxStruct262.{u} R) : Prop where
  chain : ∀ s, 0 ≤ s → ∀ ι [Fintype ι] (A : N.L ι), A ≤ N.shift s ι A
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ N.L ι,
    Tendsto (fun φ : ℝ => N.rel A (N.auxDef_3261 (-φ) ι) + N.rel (N.auxDef_3261 φ ι) A) atTop (𝓝 0)

structure AuxStruct262.AuxNs199 {R : Type} [CommRing R] (N N' : AuxStruct262.{u} R) where
  e : ∀ (ι : Type) [Fintype ι], N.L ι ≃o N'.L ι
  rel : ∀ ι [Fintype ι] (A B : N.L ι), N'.rel (e ι A).1 (e ι B).1 = N.rel A.1 B.1
  o : ∀ ι [Fintype ι], e ι ⟨_, N.aux_sym_2712 ι⟩ = ⟨_, N'.aux_sym_2712 ι⟩
  shift : ∀ s ι [Fintype ι] A, e ι (N.shift s ι A) = N'.shift s ι (e ι A)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (h : A.1.map t ∈ N.L κ), AuxNs3403 t →
    (e κ ⟨_, h⟩).1 = (e ι A).1.map t
  aux_sym_1331 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (B : N.L κ),
    (e ι ⟨_, N.aux_sym_10104 t A.1 A.2 B.1 B.2⟩).1 = (e ι A).1 ⊓ (e κ B).1.aux_sym_254 t
  aux_sym_6126 : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : N.L ι) (B : N.L κ),
    (e (ι ⊕ κ) ⟨_, N.fld_1620 A.1 A.2 B.1 B.2⟩).1 = (e ι A).1.aux_sym_6126 (e κ B).1

namespace AuxNs5589
variable {T : Type} [Preorder T] (τ : AuxNs5589 T)

structure AuxNs1614 where
  N : AuxStruct328.{0} ℤ
  U : T → N.toAuxStruct26.Sub Unit
  mono : Monotone U
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.rel (AuxStruct26.Sub.aux_decl_369 v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l)

structure AuxNs1572 where
  N : AuxStruct262.{0} ℤ
  aux_sym_939 : N.AuxNs5212
  U : T → N.toAuxStruct26.Sub Unit
  mono : Monotone U
  fld_718 : ∀ φ, U (τ.sh (-φ) τ.o) = N.auxDef_3261 φ Unit
  gen : N.AuxStruct27 fun p : T × ℝ => U p.1 ⊔ N.auxDef_3261 p.2 Unit
  shift : ∀ ϑ φ l, (N.shift ϑ Unit ⟨_, gen.1 (l, φ)⟩).1 = U (τ.sh ϑ l) ⊔ N.auxDef_3261 (φ - ϑ) Unit
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v (fun i => U (l i)) ⊔ N.auxDef_3261 φ ρ) = τ.r φ v l - Fintype.card ρ * φ

structure Real where
  C : aux_sym_223
  U : T → C.Sub Unit
  mem : ∀ l, U l ∈ C.C Unit
  mono : Monotone U
  fld_718 : U τ.o = C.o
  aux_sym_6494 : ∀ ϑ l, U (τ.sh ϑ l) = C.aux_sym_9569 (-ϑ) (U l)
  gen : C.toAuxStruct262.AuxStruct27 fun p : T × ℝ => C.aux_sym_3054 p.2 (U p.1)
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    C.toAuxStruct262.aux_sym_10069 (C.aux_sym_3054 φ (AuxStruct26.Sub.aux_decl_369 v fun i => U (l i))) = τ.r φ v l - Fintype.card ρ * φ

end AuxNs5589

end aux_sym_4249
