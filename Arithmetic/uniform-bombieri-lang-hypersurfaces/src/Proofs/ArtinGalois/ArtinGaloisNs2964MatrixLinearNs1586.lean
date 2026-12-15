import Proofs.CoreArithmetic.Grp
import Proofs.WittSubspace.ArtinGaloisNs2964PolynomialRingsNs10
import Proofs.ArtinGalois.TensorLiouvilleNs102
import Proofs.ArtinGalois.BMvpolyPolyStruct108Part2
set_option autoImplicit false
open IntermediateField PolynomialRingsNs ArtinGaloisNs2408 TensorLiouvilleNs102 MatrixLinearNs360.EffectiveForm
open Fintype (card)
open scoped Classical
noncomputable section
namespace ArtinGaloisNs2964

@[irreducible] def A : ℕ → ℕ → ℕ
  | 0 => fun x => PolynomialRingsNs1172.T 99 x
  | j + 1 => fun x => (A j)^[x + 99] x
def MatrixLinearNs1586 (g : ℕ) (a : AlgebraicNumbers) : Prop := Exceptional g fun _ : Unit => a
def ArtinGaloisNs220 (g : ℕ) : IntermediateField ℚ AlgebraicNumbers := adjoin ℚ {a | MatrixLinearNs1586 g a}
def MatrixLinearNs466 {Ω τ : Type} [Field Ω] [Fintype τ] (y : τ → Ω) (g : ℕ) (u : Ω) : Prop := card τ ≤ g ∧ AlgOfSize g y u
def tac_step_34 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (s : Set Ω) : IntermediateField AlgebraicNumbers Ω :=
  (algebraicClosure (adjoin AlgebraicNumbers s) Ω).restrictScalars AlgebraicNumbers
def matrix_linear_le_lem_12 (K : Type) {Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (u v : Ω) : ℕ := (minpoly K⟮u⟯ v).natDegree

structure TensorLiouvilleNs16 (Ω τ : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (G : ℕ) where
  y : τ → Ω
  ind : AlgebraicIndependent AlgebraicNumbers y
  O : ValuationSubring Ω
  IsAbelianHeightsLePred24 : ∀ c, algebraMap AlgebraicNumbers Ω c ∈ O
  val : Ω → AlgebraicNumbers
  spec : ∀ u c, O.valuation (u - algebraMap AlgebraicNumbers Ω c) < 1 → val u = c
  pt : ∀ t, O.valuation (y t - algebraMap AlgebraicNumbers Ω (val (y t))) < 1
  gen : ¬ Exceptional G fun t => val (y t)
def ArtinGaloisNs2186 (P : ∀ (Ω τ : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] [Fintype τ] (G : ℕ), TensorLiouvilleNs16 Ω τ G → Prop) : Prop :=
  ∀ (Ω τ : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] [IsAlgClosed Ω] [Fintype τ] (G : ℕ) (M : TensorLiouvilleNs16 Ω τ G), P Ω τ G M

section
variable {Ω τ : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] [Fintype τ] {G : ℕ} (M : TensorLiouvilleNs16 Ω τ G)
def TensorLiouvilleNs16.ConvexMeasureNs74 (u : Ω) : Prop := M.O.valuation (u - algebraMap AlgebraicNumbers Ω (M.val u)) < 1
def TensorLiouvilleNs16.ht (u : Ω) : ℝ := log_height_finrank_eq_lem (M.val u)
end

end ArtinGaloisNs2964
