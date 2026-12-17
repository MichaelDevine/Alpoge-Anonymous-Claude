import Proofs.Matrix.MatrixDetRingHom39
import Proofs.Matrix.MatrixSubgroupFinsetEq3
import Proofs.MvPolynomial.MvpolyPolyMatrixIff11
import Proofs.General.AuxLemmas46
import Proofs.Matrix.MatrixDetTraceLe3

set_option autoImplicit false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 3
set_option pp.maxSteps 90
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix Complex
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 toR aux_sym_2941 aux_lem_18853 aux_lem_15994 aux_sym_9137 aux_sym_9136)
open W (aux_sym_1372 aux_sym_816 aux_sym_4831 aux_sym_2804 auxDef_194)
open aux_sym_10665 (aux_decl_156 aux_sym_364)
open aux_sym_10665.P (aux_eq_lem_10405)
open R (aux_sym_3178 aux_eq_lem_11820)
open H (aux_sym_1524 aux_sym_3093 G aux_sym_1963 aux_sym_3392 aux_lt_lem_1105 aux_sym_5029)
open N (complexDef_122)
open aux_sym_6529.AuxNs5161 (aux_iff_lem_1079 aux_decl_416)
open scoped N.aux_sym_10325
variable {D : AuxStruct54} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {x y : aux_sym_3583 D.n ℝ} {𝒥 f : aux_sym_3583 D.n ℝ → ℂ}
  {Γ : Subgroup (aux_sym_5527 D.n)} {S : Matrix (aux_sym_6975 g) (Fin g) ℝ}

theorem aux_eq_lem_8227 {n : ℕ} (v : aux_sym_3583 n ℝ) : aux_sym_816 1 v = v := (congrArg (· *ᵥ v) L.aux_eq_lem_4667).trans (one_mulVec v)
theorem aux_sym_773 (m : y ∈ D.X) : y ∈ aux_sym_4831 D (aux_sym_1372 1) := ⟨m, aux_eq_lem_8227 y⟩
theorem aux_lem_612 {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℂ) (c : ℂ) (n : ℕ) : ‖c‖ * ‖v‖ ^ n ≤ ‖fun i => c * v i ^ n‖ := by
  obtain ⟨i, h⟩ := Finite.exists_max fun i => ‖v i‖
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rw [norm_mul, norm_pow]
  gcongr
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h
theorem aux_lem_30744 {l : aux_sym_5046 D.n ℚ} {B' : ℕ} (h : aux_sym_8690 D l r τ B q) (a : B ≤ B') : aux_sym_8690 D l r τ B' q :=
  ⟨⟨h.inv.1, h.inv.2.1, aux_sym_6529.aux_sym_7990.aux_lem_9774 h.inv.2.2.1 a, fun k => (h.inv.2.2.2.1 k).imp fun _ b => ⟨b.1, b.2.1.trans a, b.2.2⟩,
    h.inv.2.2.2.2⟩, h.lie, h.aux_sym_5619.imp fun _ => Exists.imp fun _ b => ⟨b.1, fun A m => (b.2.1 A m).imp_left (le_trans' (Nat.cast_le.2 a)),
    b.2.2⟩, fun y m v e => (h.aux_sym_752 y m v e).imp_right fun b z => (b z).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 a) (aux_sym_6529.aux_sym_7990.aux_le_lem_9115 m.1 v))⟩
theorem of_subgroup_lem_25 {Γ' : Subgroup (aux_sym_5527 D.n)} {Y' : ℕ} (L : AuxNs5727 D Γ Y) (L' : AuxNs5727 D Γ' Y') : AuxNs5727 D (Γ ⊓ Γ') (Y * Y') :=
  ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L'.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul L.2.2 L'.2.2)⟩
theorem aux_sym_5190 (aux_sym_10261 : aux_sym_9078.auxDef_369) (aux_sym_3555 : aux_sym_9078.auxDef_12687) : aux_sym_9078.auxDef_1590 := aux_sym_9078.aux_lem_16403 aux_sym_10261 aux_sym_3555 aux_sym_9078.aux_lem_1878
theorem aux_eq_lem_13806 (up : auxDef_9595) (s : auxDef_194 D) (h : aux_sym_8690 D 1 r τ B q) {N : ℕ} (n : 0 < N) : ∃ Γ Y, AuxNs5727 D Γ Y ∧ ∀ γ ∈ Γ, ∃ δ : aux_sym_9078.aux_sym_5458 g,
    aux_sym_9078.AuxNs1940 N δ.1 1 ∧ ∀ y ∈ D.X, τ (aux_sym_47 γ y) = aux_sym_9078.aux_sym_47 δ.1 (τ y) := by
  obtain ⟨c, up⟩ := up D.n g q
  have l : B ≤ B + (aux_sym_9261 D.L ℤ).det.natAbs := Nat.le_add_right _ _
  exact (up D 1 r τ (B + (aux_sym_9261 D.L ℤ).det.natAbs) le_rfl s ((Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 (Nat.le_add_left _ _))) (aux_lem_30744 h l) rfl N n).imp fun _ a => ⟨_, a⟩

variable (h : aux_sym_8690 D 1 r τ B q)
include h
theorem aux_sym_1584 (m : y ∈ D.X) : τ y ∈ aux_sym_5808 g := R.aux_sym_178 h (aux_sym_773 m)
variable (aux_sym_5344 : aux_sym_4578 D 1 τ p b 𝒥)
include aux_sym_5344
theorem of_complex_lem_496 {u : aux_sym_3628 g → ℂ} (a : aux_sym_9078.matrixComplexDerivDef_4 u) : D.aux_sym_8435 fun y => u (τ y) := by
  choose f f1 f2 using aux_sym_5344.aux_sym_5811.2
  choose φ p1 p2 using f1
  have e : ∀ y ∈ D.X, τ y = of fun i j => φ i j (D.co D.y₀ y) := fun y m => Matrix.ext fun i j => (f2 i j y (aux_sym_773 m)).trans (p2 i j y m)
  exact ⟨_, DifferentiableOn.comp a (differentiableOn_pi.2 fun i => differentiableOn_pi.2 (p1 i))
    (Set.forall_mem_image.2 fun y m => Set.mem_of_eq_of_mem (e y m).symm (aux_sym_1584 h m)), fun y m => congrArg u (e y m)⟩

end aux_sym_6671.aux_sym_10278.U
