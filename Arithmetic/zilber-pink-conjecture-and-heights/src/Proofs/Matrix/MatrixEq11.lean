import Proofs.IntermediateField.IntermediateFieldPolyMatrix28
import Proofs.Measure.MeasurableMeasureMatrixLe3
import Proofs.Polynomial.PolyMatrixRingHom14
import Proofs.Polynomial.PolyMatrixTraceEq8
import Proofs.Measure.MeasurableMeasureIntegrableLe85
import Proofs.Matrix.MatrixFinrankSubmodule51
import Proofs.General.AuxLeLemmas198
import Proofs.Matrix.MatrixDetSubmoduleEq28

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_10314.AuxNs1065
open Matrix aux_sym_6671 aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_6529.Std
open W (aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415)

theorem aux_decl_411 {m n : ℕ} {ι : Matrix (Fin m) (Fin n) ℚ} {a b : Matrix (Fin m) (Fin m) ℚ} {a' b' : Matrix (Fin n) (Fin n) ℚ} (h : a * ι = ι * a')
    (k : b * ι = ι * b') : (1 + a + (1 + b)) * ι = ι * (1 + a' + (1 + b')) := by
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h, k]
theorem aux_decl_78 {m : ℕ} (a b : Matrix (Fin m) (Fin m) ℚ) : (1 + a + (1 + b)).map (Rat.cast : ℚ → ℝ) = 1 + a.map Rat.cast + (1 + b.map Rat.cast) :=
  show (Rat.castHom ℝ).mapMatrix _ = _ by simp only [map_add, map_one]; rfl
theorem aux_decl_340 {n R : ℕ} (l : n ≤ R) (r : 65536 ≤ R) : 8192 * (n + 1) ^ 2 ≤ R ^ 4 :=
  calc _ ≤ 8192 * (2 * R) ^ 2 := by gcongr; omega
    _ = 32768 * 1 * R ^ 2 := by ring
    _ ≤ R * R * R ^ 2 := by gcongr <;> omega
    _ = R ^ 4 := by ring
theorem aux_sym_8571 (aux_sym_6806 : aux_sym_8323) (sp : AuxNs915.aux_sym_9833) (aux_sym_10091 : aux_sym_6529.submoduleDef_12) {η : ℝ} (aux_sym_5940 : 0 < η) {D₀ : AuxStruct54} {y₀ t₀} (C : aux_sym_10278.AuxNs200 D₀ y₀ t₀) {n R : ℕ} (b : aux_sym_4729.aux_sym_6058 R)
    (s : ((aux_sym_1100 D₀ y₀ t₀).aux_decl_400 ((aux_sym_10453 n).aux_decl_400 (aux_sym_9554 η))).p R) (D : AuxStruct54) (ι X t) (a : auxDef_194 D) (l : D.n ≤ n) (u : aux_sym_8415 D₀ D ι X X) (v : W.aux_sym_2678 D ι t₀ t) :
    aux_sym_6959 (A 1 (A 1 R)) η D (aux_sym_816 ι y₀) fun i => aux_sym_1372 (t i) := by
  obtain ⟨_, _, -, aux_sym_10091⟩ := aux_sym_10091 D₀ y₀ t₀ C n
  obtain ⟨-, ⟨hy, -⟩, aux_sym_8407, aux_sym_6691⟩ := aux_sym_10091 D ι X t a l u v
  have r : 65536 ≤ R := b
  have r1 : R ≤ A 1 R := AuxNs4961.aux_sym_151 le_rfl
  have l' : D.n ≤ R := l.trans s.2.1
  have m := AuxNs915.AuxNs755.aux_sym_7690 D₀ D ι X X _ (1 + t₀ 0 + (1 + t₀ 1)) (1 + t 0 + (1 + t 1)) u (aux_decl_411 (v 0).1 (v 1).1)
    (fun ω k => (aux_decl_411 ((v 0).2 ω k).symm ((v 1).2 ω k).symm).symm) (AuxNs915.aux_lem_31432 t₀ b (aux_iff_lem_965.1 s.1.1.1).2.1.1 fun k i j =>
        ⟨(s.1.2.2 k i j).2, (Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 (s.1.2.2 k i j).1)⟩)
  rw [show aux_sym_1372 (1 + t 0 + (1 + t 1)) = 1 + aux_sym_1372 (t 0) + (1 + aux_sym_1372 (t 1)) from aux_decl_78 _ _] at m
  exact sp D _ _ η _ _ (AuxNs915.AuxNs4493.aux_sym_6833 aux_sym_6806 _ _ (le_trans (aux_decl_340 l' r) (show R ^ 4 ≤ A 1 R from AuxNs4961.aux_sym_9569 (j := 0) b le_rfl (le_trans (by norm_num) r))))
    (fun i => let k := aux_eq_lem_12178 (aux_sym_6691 i).1 (aux_sym_6691 i).2.1; ⟨k.1, k.2, (aux_sym_6691 i).2.2.1, hy⟩) aux_sym_8407 m ((inv_mul_cancel₀ aux_sym_5940.ne').ge.trans
      (mul_le_mul_of_nonneg_right (((le_abs_self _).trans s.2.2).trans (Nat.cast_le.2 r1)) aux_sym_5940.le)) (AuxNs915.aux_le_lem_10473 (by omega))
theorem aux_sym_4865 (cn : aux_sym_10665.auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (tr : aux_sym_10769) (aux_sym_6806 : aux_sym_8323) (gp : auxDef_144) (ha : auxDef_4686) (aux_sym_8905 : finsetCardDef_78) : AuxNs915.aux_sym_9833 :=
  AuxNs915.aux_sym_4865 cn aux_sym_1771 tr aux_sym_6806 gp ha AuxNs915.aux_sym_7138 AuxNs915.aux_sym_1457 (aux_sym_10278.AuxNs4493.aux_decl_255 aux_sym_6806 gp aux_sym_8905)

end aux_sym_4729.aux_sym_10314.AuxNs1065
