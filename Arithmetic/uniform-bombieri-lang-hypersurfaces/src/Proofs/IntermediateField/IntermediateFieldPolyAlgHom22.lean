import Proofs.General.AuxModule88
import Proofs.MvPolynomial.MvpolyPolyFinset16
import Proofs.IntermediateField.IntermediateFieldFilterEnnreal
import Proofs.IntermediateField.IntermediateFieldMvpolyCard
set_option autoImplicit false
open IntermediateField AuxNs AuxNs5292 AuxNs3136 aux_sym_1217.aux_sym_7037
open Fintype (card)
open scoped Classical
noncomputable section
namespace AuxNs6474

@[irreducible] def A : ℕ → ℕ → ℕ
  | 0 => fun x => AuxNs3482.T 99 x
  | j + 1 => fun x => (A j)^[x + 99] x
def AuxStruct196 (g : ℕ) (a : aux_sym_4014) : Prop := aux_sym_6190 g fun _ : Unit => a
def aux_sym_789 (g : ℕ) : IntermediateField ℚ aux_sym_4014 := adjoin ℚ {a | AuxStruct196 g a}
def aux_sym_1601 {Ω τ : Type} [Field Ω] [Fintype τ] (y : τ → Ω) (g : ℕ) (u : Ω) : Prop := card τ ≤ g ∧ aux_sym_9536 g y u
def aux_sym_9845 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (s : Set Ω) : IntermediateField aux_sym_4014 Ω :=
  (algebraicClosure (adjoin aux_sym_4014 s) Ω).restrictScalars aux_sym_4014
def aux_sym_92 (K : Type) {Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (u v : Ω) : ℕ := (minpoly K⟮u⟯ v).natDegree

structure AuxNs462 (Ω τ : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (G : ℕ) where
  y : τ → Ω
  ind : AlgebraicIndependent aux_sym_4014 y
  O : ValuationSubring Ω
  aux_sym_2745 : ∀ c, algebraMap aux_sym_4014 Ω c ∈ O
  val : Ω → aux_sym_4014
  spec : ∀ u c, O.valuation (u - algebraMap aux_sym_4014 Ω c) < 1 → val u = c
  pt : ∀ t, O.valuation (y t - algebraMap aux_sym_4014 Ω (val (y t))) < 1
  gen : ¬ aux_sym_6190 G fun t => val (y t)
def aux_sym_7508 (P : ∀ (Ω τ : Type) [Field Ω] [Algebra aux_sym_4014 Ω] [Fintype τ] (G : ℕ), AuxNs462 Ω τ G → Prop) : Prop :=
  ∀ (Ω τ : Type) [Field Ω] [Algebra aux_sym_4014 Ω] [IsAlgClosed Ω] [Fintype τ] (G : ℕ) (M : AuxNs462 Ω τ G), P Ω τ G M

section
variable {Ω τ : Type} [Field Ω] [Algebra aux_sym_4014 Ω] [Fintype τ] {G : ℕ} (M : AuxNs462 Ω τ G)
def AuxNs462.AuxNs346 (u : Ω) : Prop := M.O.valuation (u - algebraMap aux_sym_4014 Ω (M.val u)) < 1
def AuxNs462.ht (u : Ω) : ℝ := aux_decl_69 (M.val u)
end

end AuxNs6474
