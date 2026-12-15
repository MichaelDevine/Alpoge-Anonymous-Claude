import Proofs.CoreArithmetic.CoreArithmeticNs1428CoreArithmeticStruct68

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1428
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

variable {T : Arithmetic2.WittSubspaceNs848} {s : CoreArithmeticNs3364} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem _root_.PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisJoinNs.CoreArithmeticNs186.matrix_eq_of_norm_lem {v : Option T.V} {x : ArtinGaloisJoinNs (CoreArithmeticNs1098 T)}
    (hx : x.CoreArithmeticNs186 (fun a => CoreArithmeticNs1098.MatrixLinearNs106 T m a ∧ CoreArithmeticNs1098.absDef_152 T v a)) :
    x.CoreArithmeticNs186 (CoreArithmeticNs1098.MatrixLinearNs106 T m) :=
  hx.mono fun _ h => h.1

theorem CoreArithmeticNs910.core_arithmetic_le_lem_912 (L : CoreArithmeticNs910 T s m dp w ε) (v : Option T.V)
    (x : ArtinGaloisJoinNs (CoreArithmeticNs1098 T))
    (hx : x.CoreArithmeticNs186 (fun a => CoreArithmeticNs1098.MatrixLinearNs106 T m a ∧ CoreArithmeticNs1098.absDef_152 T v a))
    (hw : absDef_456 x ≤ w) :
    -((3 * (absDef_456 x : ℝ) - 2) * ε) ≤ L.slope v (x.eval L.value) := by
  induction x with
  | atom a =>
    have := L.prop_fld_1258 v a hx.1 hx.2
    simp only [absDef_456, ArtinGaloisJoinNs.eval, Nat.cast_one]
    linarith
  | sup x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : absDef_456 x + absDef_456 y ≤ w := hw
    have := L.artin_galois_le_lem_590 v (x ⊓ y) ⟨hx.matrix_eq_of_norm_lem, hy.matrix_eq_of_norm_lem⟩ hw'
    have := L.prop_fld_1362 v x y
    have := L.prop_fld_632 x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [absDef_456, ArtinGaloisJoinNs.eval, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156] at *
    push_cast
    linarith
  | inf x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : absDef_456 x + absDef_456 y ≤ w := hw
    have := L.artin_galois_le_lem_590 v (x ⊔ y) ⟨hx.matrix_eq_of_norm_lem, hy.matrix_eq_of_norm_lem⟩ hw'
    have := L.prop_fld_1362 v x y
    have := L.prop_fld_632 x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [absDef_456, ArtinGaloisJoinNs.eval, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768] at *
    push_cast
    linarith

theorem CoreArithmeticNs910.core_arithmetic_le_lem_6534 (L : CoreArithmeticNs910 T s m dp w ε) (hε : 0 ≤ ε) (v : Option T.V)
    (x x' : ArtinGaloisJoinNs (CoreArithmeticNs1098 T))
    (hx : x.CoreArithmeticNs186 (fun a => CoreArithmeticNs1098.MatrixLinearNs106 T m a ∧ CoreArithmeticNs1098.absDef_152 T v a))
    (hx' : x'.CoreArithmeticNs186 (fun a => CoreArithmeticNs1098.MatrixLinearNs106 T m a ∧ CoreArithmeticNs1098.absDef_152 T v a))
    (hw : absDef_456 x + absDef_456 x' ≤ w) :
    L.val_fld_2466 (x.eval L.value) (x'.eval L.value) ≤ 3 * w * ε := by
  have hsup := L.artin_galois_le_lem_590 v (x ⊔ x') ⟨hx.matrix_eq_of_norm_lem, hx'.matrix_eq_of_norm_lem⟩ hw
  have hinf := L.artin_galois_le_lem_590 v (x ⊓ x') ⟨hx.matrix_eq_of_norm_lem, hx'.matrix_eq_of_norm_lem⟩ hw
  have := L.prop_fld_1362 v x x'
  have := L.core_arithmetic_le_lem_912 v x hx (by omega)
  have := L.core_arithmetic_le_lem_912 v x' hx' (by omega)
  have : ((absDef_456 x : ℝ) + absDef_456 x') * ε ≤ w * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  simp only [ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156] at hsup hinf
  nlinarith

end ExplicitBounds.CoreArithmeticNs1428
