import Proofs.Matrix.MatrixDetSubgroup6
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixDetLinIndep8
import Proofs.Matrix.MatrixSubmoduleLinearMapLe11
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.R
open Matrix Complex aux_sym_6671.L
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toR aux_sym_345 matrixDef_73 aux_sym_2941 aux_sym_2528 aux_lem_18853 aux_lem_15994)
open aux_sym_9078.AuxNs6879 (aux_sym_267)
open W (aux_sym_1830 AuxNs173 aux_sym_4831 aux_sym_1372 aux_sym_816 AuxNs5263 auxDef_194 matrixDef_334)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364)
open AuxStruct23 (aux_sym_304)
variable {D : AuxStruct54} {g B : ℕ} {q : ℚ} {l : aux_sym_5046 D.n ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {x y : aux_sym_3583 D.n ℝ} {B₀ : aux_sym_2504 D.L D.y₀}
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
end
section
variable (h : aux_sym_8690 D l r τ B q) (hB : AuxNs564 D.L D.y₀ D.y₀ B₀) {𝒥 : aux_sym_3583 D.n ℝ → ℂ} {p b : ℕ} {C : ℂ} (P : aux_sym_7951 l τ B₀ p b 𝒥 C)
  (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l))
include hB
include P hy
end
theorem aux_lem_29531 (k : aux_sym_8323) (aux_sym_3555 : aux_sym_4729.aux_sym_10314.auxDef_12687) (nu : AuxNs3008) (aux_sym_4711 : AuxNs2779) (aux_sym_7392 : AuxNs600) (sp : AuxNs2074) (aux_sym_5344 : AuxNs2640) (aux_sym_3546 : AuxNs1788) : aux_sym_6529.AuxNs877 := fun n g =>
  ⟨1, one_pos, fun D l r τ B q p b 𝒥 C n1 s1 h a _ C0 e => by
    rw [one_mul, one_mul, pow_one]
    refine ⟨⟨a, aux_sym_5811 h k⟩, ⟨C, C0, e⟩, fun γ m δ c1 c2 aux_sym_10146 x hx => ?_⟩
    replace h := aux_lem_769 h (Nat.le_add_right B (aux_sym_9261 D.L ℤ).det.natAbs)
    have aux_sym_5336 : |(aux_sym_9261 D.L ℤ).det| ≤ (B + (aux_sym_9261 D.L ℤ).det.natAbs : ℕ) := by push_cast; omega
    obtain ⟨B₀, hB⟩ := aux_sym_10665.P.aux_sym_288 (D := D)
    obtain ⟨C', P⟩ := exists_of_det_norm_lem h hB k a C0 e
    obtain ⟨y, hy, Z, -, s⟩ := (aux_le_lem_6313 aux_sym_5344 aux_sym_3546 n g q).aux_lem_214 D l r τ _ n1 s1 aux_sym_5336 h x hx
    obtain ⟨_, _, _, -, t⟩ := (aux_lem_11906 aux_sym_3555 nu aux_sym_4711 aux_sym_7392 sp n g q).aux_lem_214 D l r τ _ n1 s1 aux_sym_5336 h
    obtain ⟨_, _, -, t1, t2⟩ := (t Z _ le_rfl).2 y hy s
    exact aux_decl_23 h hB P hy t1.1 t2.1 ⟨(γ, δ), m, c1, c2, aux_sym_10146⟩ hx⟩
end aux_sym_6671.aux_sym_10278.R
