import Proofs.Matrix.MatrixFinrankSubmodule41

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639
open Matrix
open W (auxDef_194)
open aux_sym_6671.Lie (aux_sym_1028)
def linearMapDef_39 : Prop := auxDef_959 fun {n} L K _ I => ∀ h_step_11544, ∀ a ∈ I, ∀ h h_step_36266, AuxNs85 L I h_step_11544 a h h_step_36266 → ∀ b ∈ h_step_11544, ∃ x ∈ aux_sym_2728 L I a, ∀ (m : ℕ)
  (ρ : aux_sym_3583 n K →ₗ[K] aux_sym_5046 m K), (∀ u v, ρ (aux_sym_1028 L K u v) = ρ u * ρ v - ρ v * ρ u) → (ρ b).charpoly = (ρ x).charpoly
def linearMapPrimeDef : Prop := ∀ (D : AuxStruct54) (l : ℕ) [Fact l.Prime] (ε : aux_sym_5046 D.n (auxDef_8242 l)) h_step_11544, ∀ a ∈ LinearMap.range ε.mulVecLin, ∀ h h_step_36266, ∀ y ∈ D.X,
  auxDef_194 D → (¬ ∃ g m, Nonempty (aux_sym_2281.aux_sym_280 D.L D.y₀ g m)) → AuxNs369 D ε → AuxNs85 D.L (LinearMap.range ε.mulVecLin) h_step_11544 a h h_step_36266 →
  ringHomComplexListDef D y ε h_step_11544 → Pair D.L (LinearMap.range ε.mulVecLin) a h_step_36266
end aux_sym_6671.aux_sym_2639
