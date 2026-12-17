module
public import Proofs.Measure.MeasurePolySubmoduleLe
import Proofs.Polynomial.PolyMatrixDet45
import Proofs.Polynomial.PolyMatrixDetEq22

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

namespace AuxNs4727
variable (𝔟 h_step_20252 : AuxNs4727 M)
theorem aux_eq_lem_8431 (S : M.Sub Unit) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (const S).aux_sym_3864 g q = aux_sym_3244 fun _ => S := AuxNs777.aux_eq_lem_8431 hg S q
section
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem aux_mono_lem_112 (q : ℕ) : Monotone fun e => ((𝔟.b e).aux_sym_254 (matrixDef_277 g e)).map (trunc K q e) :=
  AuxNs777.aux_mono_lem_33 (AuxNs777.aux_sym_7565 𝔟 hg) q
theorem aux_eq_lem_8157 (q : ℕ) : aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_3864 g q) = q * 𝔟.aux_sym_332 := AuxNs777.aux_eq_lem_8157 𝔟 hg q
theorem aux_eq_lem_3651 : (𝔟.aux_sym_3864 g 1).map (aux_sym_271 K 1 0) = 𝔟.aux_sym_347 (aux_sym_1536 g) := AuxNs777.aux_eq_lem_3651 𝔟 hg
theorem aux_eq_lem_2829 {q q' : ℕ} (h : q ≤ q') : (𝔟.aux_sym_3864 g q').map (trunc K q q') = 𝔟.aux_sym_3864 g q := by
  simpa only [AuxNs777.aux_sym_2515 𝔟 hg] using AuxNs777.aux_eq_lem_16079 _ h
theorem aux_eq_lem_10961 (q i : ℕ) : (𝔟.aux_sym_3864 g (q + i)).aux_sym_254 (polyMatrixCoeffDef_3 (X ^ i) q (q + i)) = 𝔟.aux_sym_3864 g q := by
  simpa only [AuxNs777.aux_sym_2515 𝔟 hg] using AuxNs777.aux_eq_lem_14024 _ q i
theorem aux_lem_29262 (r : K[X]) (q : ℕ) : (𝔟.aux_sym_3864 g q).map (polyMatrixCoeffDef_3 r q q) ≤ 𝔟.aux_sym_3864 g q := by
  simpa only [AuxNs777.aux_sym_2515 𝔟 hg] using AuxNs777.le_of_poly_lem_79 _ r q
end
theorem le_of_matrix_lem_142 {𝔟 h_step_20252 : AuxNs4727 M} (h : 𝔟 ≤ h_step_20252) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    𝔟.aux_sym_3864 g q ≤ h_step_20252.aux_sym_3864 g q :=
  iSup_mono fun e => AuxStruct26.Sub.aux_lem_91 _ (AuxStruct26.Sub.aux_lem_427 _ (aux_iff_lem_16.1 h e))
theorem tendsto_nhds_lem_122 {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (aux_sym_6434 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ)
    (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => aux_sym_3844.aux_sym_6360 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).aux_sym_254 (matrixDef_76 (g v) (q v) _)) -
      aux_sym_3844.aux_sym_6360 (𝔟.b e)) atTop (𝓝 (∑ v, aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_3864 (g v) (q v) ⊓ Λ v))) :=
  AuxNs777.tendsto_nhds_lem_122 𝔟 q hg aux_sym_6434 Λ
section
variable {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
  (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A)
include hφ
theorem _root_.aux_sym_4249.aux_sym_10033.aux_eq_lem_8930 (ι : Type) [Fintype ι] (A : M.Sub ι) : aux_sym_3844.aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_3844.aux_sym_6360 A :=
  AuxNs777.aux_eq_lem_8930 φ hφ A
theorem aux_eq_lem_14799 (p : K × K) : (𝔟.hom φ).aux_sym_347 p = φ.app Unit (𝔟.aux_sym_347 p) :=
  (iSup_congr fun _ => (φ.aux_sym_2216 _ _).symm).trans (AuxNs777.i_sup_eq_lem_71 φ hφ _).symm
theorem eq_of_matrix_lem_504 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (𝔟.hom φ).aux_sym_3864 g q = φ.app (Fin q) (𝔟.aux_sym_3864 g q) := by
  exact (iSup_congr fun e => by rw [φ.aux_sym_2216, φ.matrix_fld_24]; rfl).trans (AuxNs777.i_sup_eq_lem_71 φ hφ _).symm
theorem aux_iff_lem_2053 : (𝔟.hom φ).aux_sym_332 = 𝔟.aux_sym_332 ∧ ((𝔟.hom φ).AuxNs586 ↔ 𝔟.AuxNs586) ∧ (𝔟.hom φ).aux_sym_92 = 𝔟.aux_sym_92 :=
  AuxNs777.aux_iff_lem_2049 fun e => AuxNs777.aux_eq_lem_8930 φ hφ (𝔟.b e)
end
theorem aux_eq_lem_2935 (γ : GL (Fin 2) K) (p : K × K) :
    (𝔟.aux_sym_1354 γ).aux_sym_347 p = 𝔟.aux_sym_347 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  iSup_congr fun e => by
    change ((𝔟.b e).map (matrixDef_277 (γ : Matrix (Fin 2) (Fin 2) K) e)).map _ = _
    rw [AuxStruct26.Sub.aux_eq_lem_195, of_matrix_lem_360]
theorem eq_of_matrix_lem_812 (γ : GL (Fin 2) K) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    (𝔟.aux_sym_1354 γ).aux_sym_3864 (g * γ) q = 𝔟.aux_sym_3864 g q :=
  iSup_congr fun e => by
    change (((𝔟.b e).map (matrixDef_277 (γ : Matrix (Fin 2) (Fin 2) K) e)).aux_sym_254 _).map _ = _
    rw [eq_of_matrix_lem_552, ← AuxStruct26.Sub.aux_eq_lem_255, AuxNs777.eq_of_matrix_det_lem_26 (det_ne_zero_of_matrix_lem_22 γ.det_ne_zero e)]
theorem aux_iff_lem_93 (γ : GL (Fin 2) K) :
    (𝔟.aux_sym_1354 γ).aux_sym_332 = 𝔟.aux_sym_332 ∧ ((𝔟.aux_sym_1354 γ).AuxNs586 ↔ 𝔟.AuxNs586) ∧ (𝔟.aux_sym_1354 γ).aux_sym_92 = 𝔟.aux_sym_92 :=
  AuxNs777.aux_iff_lem_2049 fun e =>
    AuxNs777.eq_of_matrix_lem_640 (AuxNs777.eq_of_matrix_det_lem_51 (det_ne_zero_of_matrix_lem_22 γ.det_ne_zero e)) _
theorem aux_eq_lem_13029 (Λ : AuxNs1460 K) (p : K × K) (hp : p ≠ 0) : (𝔟.pull Λ).aux_sym_347 p = 𝔟.aux_sym_347 (Λ.φ p.1, Λ.φ p.2) :=
  AuxNs777.aux_eq_lem_13029 𝔟 Λ hp
theorem aux_lem_3952 (Λ : AuxNs1460 K) :
    (𝔟.pull Λ).aux_sym_332 = 𝔟.aux_sym_332 ∧ ((𝔟.pull Λ).AuxNs586 ↔ 𝔟.AuxNs586) ∧ (𝔟.pull Λ).aux_sym_92 = Λ.q * 𝔟.aux_sym_92 :=
  ⟨AuxNs777.aux_eq_lem_5849 𝔟 Λ, AuxNs777.aux_iff_lem_494 𝔟 Λ, AuxNs777.aux_lem_3952 𝔟 Λ⟩
theorem aux_eq_lem_2784 (Λ : AuxNs1460 K) (s : OnePoint K) (n : ℕ) :
    (𝔟.pull Λ).aux_sym_3864 (aux_sym_439 s) n = AuxStruct302.pull Λ.q (𝔟.aux_sym_3864 (aux_sym_439 (Λ.up 1 s))) n := by
  rw [AuxNs777.aux_eq_lem_2784 𝔟 Λ (by rw [det_eq_lem_43]; exact one_ne_zero), AuxNs777.aux_eq_lem_7872]
end AuxNs4727
end aux_sym_10033
end aux_sym_4249
