module

public import Proofs.Polynomial.PolyMatrixFinset15
public import Proofs.Polynomial.PolyMatrixIdealLe
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq13
public import Proofs.Matrix.MatrixSubmoduleEnnreal3
public import Proofs.Polynomial.PolyMatrixDetEq31
public import Proofs.Polynomial.PolyMatrixEnnrealLe3
public import Proofs.Polynomial.PolyMatrixFinsetEq

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs2610

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial AuxNs2875
open scoped ENNReal

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem poly_zmod_le_lem (ℓ : Nat.Primes) {𝔟 : AuxNs4727 A.M} (h_step_1602 : 𝔟.AuxNs586) {b i : ℕ}
    (hb : 1 ≤ b) (aux_sym_6026 : b ≤ i) (hi : i ≤ 2 * F.aux_sym_7579) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℕ,
      (A.pl ℓ).T.rel (AuxStruct26.Sub.aux_decl_151 fun v => A.aux_sym_2528 ℓ (𝔟.aux_sym_3864 (F.E.g v) b))
          ((A.aux_sym_2528 ℓ (𝔟.b e)).map (F.matrixDef_120 b e) ⊔
            AuxStruct26.Sub.aux_decl_151 fun v => (A.aux_sym_2528 ℓ (𝔟.aux_sym_3864 (F.E.g v) b)).map
              (polyMatrixCoeffDef_3 (((F.polyFinsetProdDef_3 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) ≤
        ENNReal.ofReal (𝔟.aux_sym_332 * ((b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ)) +
          ENNReal.ofReal (∑ v, F.auxDef_12490 ℓ v * aux_sym_9833.aux_sym_61 ℓ 𝔟 (F.node v : ZMod ℓ) b) + ENNReal.ofReal ε := by
  classical
  have hρ : 0 ≤ 𝔟.aux_sym_332 := aux_le_lem_4858 h_step_1602
  have h_step_39651 : ∀ m, 0 ≤ F.auxDef_12490 ℓ m := fun m => by unfold AuxNs5834.auxDef_12490; positivity
  have h_step_26621 : ∀ m : Fin k, 0 ≤ aux_sym_9833.aux_sym_61 ℓ 𝔟 (F.node m : ZMod ℓ) b := fun m => aux_sym_9833.aux_lem_29087 ℓ h_step_1602 _ _
  choose f' c hc0 h_step_8070 hqf using fun m => poly_coeff_ne_zero_lem_3 F ℓ aux_sym_6026 hi m
  have hk : 0 < k := by have := F.two_le; omega
  have hS0 : 0 < ∑ m, (F.auxDef_12490 ℓ m + 1) :=
    Finset.sum_pos (fun m _ => by linarith [h_step_39651 m]) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨δ, hδ, h_step_21803⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ∑ m, (F.auxDef_12490 ℓ m + 1) = ε :=
    ⟨ε / ∑ m, (F.auxDef_12490 ℓ m + 1), div_pos hε hS0, div_mul_cancel₀ ε hS0.ne'⟩
  have aux_sym_398 : ∀ᶠ e' in Filter.atTop, ∀ m : Fin k,
      b * 𝔟.aux_sym_332 - aux_sym_9833.aux_sym_61 ℓ 𝔟 (F.node m : ZMod ℓ) b - δ < (A.pl ℓ).T.aux_sym_332 (auxDef_11742 F ℓ 𝔟 b e' m) :=
    Filter.eventually_all.2 fun m =>
      (zmod_tendsto_lem F ℓ h_step_1602 b m).eventually (lt_mem_nhds (by linarith))
  obtain ⟨E, hE⟩ := Filter.eventually_atTop.1 aux_sym_398
  have h_step_266 := hE E le_rfl
  refine ⟨E + k * b, ?_⟩
  have hJC : ∀ v, auxDef_12528 F ℓ 𝔟 b v ∈ (A.pl ℓ).T.C (Fin b) := fun v => (A.fld_288 ℓ _).1.1
  have hB : auxDef_1100 F ℓ 𝔟 b (E + k * b) ⊔ auxDef_14229 F ℓ 𝔟 b i ∈ (A.pl ℓ).T.C (Fin b × Fin k) :=
    ((A.pl ℓ).T.C _).supClosed ((A.pl ℓ).T.matrix_fld_28 _ _ (A.fld_288 ℓ _).1.1)
      (aux_mem_lem_1040 _ _ fun v => (A.pl ℓ).T.matrix_fld_28 _ _ (hJC v))
  have h_step_29197 := sup_le (aux_le_lem_8636 F ℓ 𝔟 b (E + k * b)) (aux_le_lem_10247 F ℓ 𝔟 b i)
  have hsplit := sum_le_lem_222 (A.pl ℓ).T (auxDef_12528 F ℓ 𝔟 b) hJC hB h_step_29197 _
    (fun m => aux_le_lem_8820 F ℓ 𝔟 aux_sym_6026 (e' := E) (e := E + k * b) le_rfl m)
  have aux_sym_10268 : ∀ m : Fin k, (A.pl ℓ).T.rel (auxDef_12528 F ℓ 𝔟 b m)
      ((auxDef_11742 F ℓ 𝔟 b E m ⊔ (auxDef_12528 F ℓ 𝔟 b m).map (polyMatrixCoeffDef_3 (polyFinsetProdDef_12 F b i m) b b)).map
        (polyMatrixCoeffDef_3 (polyFinsetProdDef_13 F b m) b b)) ≤
      ENNReal.ofReal (padicValInt ℓ ((polyFinsetProdDef_13 F b m).coeff 0) * (b * 𝔟.aux_sym_332)) +
        ENNReal.ofReal (F.auxDef_12490 ℓ m * (aux_sym_9833.aux_sym_61 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ)) := by
    intro m
    refine (ennreal_nnreal_le_of_poly_lem F ℓ h_step_1602 m ((A.pl ℓ).T.matrix_fld_28 _ _ (A.fld_288 ℓ _).1.1)
      (aux_le_lem_6544 F ℓ 𝔟 b E m) (polyFinsetProdDef_13 F b m) (polyFinsetProdDef_12 F b i m) (f' m) (coeff_ne_zero_lem_12 F b m)
      (hc0 m) (hqf m)).trans (add_le_add le_rfl ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := h_step_266 m
    have h3 : 0 ≤ aux_sym_9833.aux_sym_61 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ := by linarith [h_step_26621 m]
    calc ((padicValInt ℓ (c m) : ℕ) : ℝ) * (b * 𝔟.aux_sym_332 - (A.pl ℓ).T.aux_sym_332 (auxDef_11742 F ℓ 𝔟 b E m))
        ≤ ((padicValInt ℓ (c m) : ℕ) : ℝ) * (aux_sym_9833.aux_sym_61 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ F.auxDef_12490 ℓ m * (aux_sym_9833.aux_sym_61 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) :=
          mul_le_mul_of_nonneg_right (h_step_8070 m) h3
  have h_step_39682 : ∑ m, (padicValInt ℓ ((polyFinsetProdDef_13 F b m).coeff 0) : ℝ) * (b * 𝔟.aux_sym_332) =
      𝔟.aux_sym_332 * ((b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ) := by
    rw [← Finset.sum_mul, coeff_sum_lem_2 F ℓ b]
    ring
  have h_step_10244 : ∑ m, F.auxDef_12490 ℓ m * (aux_sym_9833.aux_sym_61 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) ≤
      (∑ v, F.auxDef_12490 ℓ v * aux_sym_9833.aux_sym_61 ℓ 𝔟 (F.node v : ZMod ℓ) b) + ε := by
    have hle : δ * ∑ m, F.auxDef_12490 ℓ m ≤ ε := by
      rw [← h_step_21803]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => by linarith) hδ.le
    have heq : ∑ m, F.auxDef_12490 ℓ m * (aux_sym_9833.aux_sym_61 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) =
        (∑ v, F.auxDef_12490 ℓ v * aux_sym_9833.aux_sym_61 ℓ 𝔟 (F.node v : ZMod ℓ) b) + δ * ∑ m, F.auxDef_12490 ℓ m := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    linarith
  show (A.pl ℓ).T.rel (AuxStruct26.Sub.aux_decl_151 (auxDef_12528 F ℓ 𝔟 b)) (auxDef_1100 F ℓ 𝔟 b (E + k * b) ⊔ auxDef_14229 F ℓ 𝔟 b i) ≤ _
  refine (hsplit.trans (Finset.sum_le_sum fun m _ => aux_sym_10268 m)).trans ?_
  rw [Finset.sum_add_distrib,
    ← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) hρ)),
    ← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (h_step_39651 m) (by linarith [h_step_26621 m])),
    h_step_39682, add_assoc]
  exact add_le_add le_rfl ((ENNReal.ofReal_le_ofReal h_step_10244).trans ENNReal.ofReal_add_le)

end aux_sym_10207.aux_sym_4778.AuxNs2610
