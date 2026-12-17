module
public import Proofs.Polynomial.PolyMatrixSubmoduleEq7
public import Proofs.Measure.MeasurePolyMatrixEq16
import Proofs.Matrix.MatrixSubmoduleRingHom6

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5370
open aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ}

def aux_sym_5829 (D : AuxStruct29 M k) (v : Fin k) (a : ℤ) : Submodule K M.W := aux_sym_241 ((D.z v).step a)

private theorem aux_eq_lem_9460 (a : K) : aux_sym_439 (a : OnePoint K) = !![1, -a; 0, 1] := rfl

variable {D : AuxStruct29 M k} {b : Fin k → K}
theorem aux_lem_22130 (v : Fin k) : Antitone (aux_sym_5829 D v) := fun _ _ h => aux_lem_11169 ((D.z v).anti (Int.cast_le.2 h))
theorem aux_eq_lem_9518 (v : Fin k) (a : ℤ) (ha : (D.R v : ℤ) < a) : aux_sym_5829 D v a = ⊥ := by
  have hle := AuxStruct26.Sub.aux_iff_lem_16.1 ((D.z v).anti (by exact_mod_cast ha : (D.R v : ℝ) + 1 ≤ a))
  rw [(D.int v).2.2] at hle
  refine eq_bot_iff.2 fun x hx => ?_
  simpa [Submodule.mem_bot, funext_iff] using hle (aux_iff_lem_2040.1 hx)

variable (hg : ∀ v, D.g v = aux_sym_439 (b v : OnePoint K))
include hg
theorem aux_injective_lem_197 : Function.Injective b := by
  intro v w h
  by_contra hvw
  simpa [hg, aux_eq_lem_9460, h] using D.aux_sym_6434 hvw
theorem aux_eq_lem_12027 : D.aux_sym_6066 = polyProdDef_2 b fun v => 2 * D.R v := by
  refine Finset.prod_congr rfl fun v _ => ?_
  simp [hg v, aux_eq_lem_9460, polyMatrixDef_9, sub_eq_add_neg]
theorem aux_iff_lem_427 {e : ℕ} {x : Fin e → M.W} : x ∈ (D.aux_decl_973 e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ aux_sym_5829 D v (D.R v - (j : ℕ))) ∧ aux_sym_47 M.W (matrixDef_277 (aux_sym_439 (b v : OnePoint K)) e) u = x := by
  rw [AuxStruct29.aux_decl_973, ← Finset.inf_univ_eq_iInf, AuxStruct26.Sub.eq_of_finset_lem_127, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
  refine forall_congr' fun v => ?_
  rw [← hg v, AuxStruct26.Sub.aux_sym_206]
  refine exists_congr fun u => and_congr_left' ?_
  simp only [aux_iff_lem_857, aux_sym_5829, aux_iff_lem_2040]
  push_cast
  rfl

theorem aux_lem_22632 {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.aux_decl_973 e).1) {c : ℤ} (hc : c + e ≤ D.aux_sym_5734 + 1) :
    aux_sym_4509 b (aux_sym_5829 D) c ((aux_sym_5331 (polyProdDef_2 b D.R))⁻¹ • aux_sym_240 K e x) := by
  refine ⟨fun v => ?_, fun s hs => mem_of_submodule_lem_105 (aux_lem_242 (eval_ne_zero_lem_11 D.R hs))
    (by rw [aux_eq_lem_552]; exact sum_mem fun i _ => mem_of_submodule_lem_70 (mem_of_poly_lem_28 s _) trivial), ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (aux_iff_lem_427 hg).1 hx v
    obtain ⟨q, aux_sym_2439, h_step_8840⟩ := poly_eval_ne_zero_lem_4 D.R (aux_injective_lem_197 hg) v
    rw [sum_eq_lem_313, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    have e1 : (aux_sym_5331 (polyProdDef_2 b D.R))⁻¹ * aux_sym_5331 ((X - C (b v)) ^ (j : ℕ)) =
        aux_sym_3790 (b v) ^ (-((D.R v : ℤ) - (j : ℕ))) * (aux_sym_5331 q)⁻¹ := by
      rw [h_step_8840, map_mul, map_pow, map_pow, aux_eq_lem_2693, neg_sub, zpow_sub₀ (aux_ne_zero_lem_234 _), zpow_natCast, zpow_natCast]
      field_simp
    rw [smul_tmul', smul_eq_mul, e1, ← smul_eq_mul, ← smul_tmul']
    exact aux_mem_lem_782 _ (aux_lem_242 aux_sym_2439) (hu j)
  · rw [smul_smul, aux_eq_lem_552, Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, inv_mul_eq_div]
    refine mem_of_submodule_lem_70 (mem_of_poly_lem_14 c (aux_ne_zero_lem_532 b D.R) ?_) trivial
    rw [natDegree_X_pow, poly_sum_eq_lem_3]
    simp only [AuxStruct29.aux_sym_5734] at hc
    omega

theorem aux_mem_lem_812 {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.aux_decl_973 e).1) {c : ℤ} (hc : c + e ≤ D.aux_sym_5734 + 1) :
    aux_sym_240 K e x ∈ gen b (aux_sym_5829 D) c := by
  exact (Submodule.smul_mem_iff _ (inv_ne_zero (aux_lem_23658 (aux_ne_zero_lem_532 _ _)))).1
    (Submodule.subset_span (s := {w | aux_sym_4509 b (aux_sym_5829 D) c w}) (aux_lem_22632 hg hx hc))

theorem aux_mem_lem_506 {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.aux_decl_813 e e').1) {c : ℤ}
    (hc : c + e ≤ D.aux_sym_5734 + 1) : aux_sym_240 K e' x ∈ gen b (aux_sym_5829 D) c := by
  rw [AuxStruct29.aux_decl_813, aux_sym_3844.i_sup_eq_lem_2] at hx
  refine Submodule.iSup_induction _ (motive := fun x => aux_sym_240 K e' x ∈ gen b (aux_sym_5829 D) c) hx (fun i y hy => ?_)
    (by simp) (fun _ _ hy hy' => by simpa using add_mem hy hy')
  obtain ⟨x0, hx0, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  rw [eq_of_poly_lem_151 (by rw [natDegree_X_pow]; omega)]
  exact Submodule.smul_mem _ _ (aux_mem_lem_812 hg hx0 hc)

theorem aux_mem_lem_422 {e : ℕ} {y : Fin e → M.W} (hy : y ∈ (D.aux_sym_10797 e e).1) {c : ℤ} (hc : c + e ≤ D.aux_sym_5734 + 1) :
    aux_sym_240 K e y ∈ gen b (aux_sym_5829 D) c := by
  have h := aux_mem_lem_506 hg ((min_le_left _ _).trans (Nat.le_add_right e (2 * D.aux_sym_5734))) hy
    (c := c) (by push_cast; omega)
  rw [eq_of_poly_lem_151 (le_of_eq (by rw [aux_eq_lem_12027 hg, poly_sum_eq_lem_3, AuxStruct29.aux_sym_5734, Finset.mul_sum]))] at h
  exact (Submodule.smul_mem_iff _ (aux_lem_23658 (aux_eq_lem_12027 hg ▸ aux_ne_zero_lem_532 _ _))).1 h

theorem mem_of_sum_lem_12 {e : ℕ} (v : Fin k) {u : Fin e → M.W} {w} (hw : w ∈ aux_sym_2064 (b v) (aux_sym_5829 D v))
    (h : ∑ j : Fin e, aux_sym_5331 ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j = aux_sym_5331 (polyProdDef_2 b D.R) • w) (j : Fin e) :
    u j ∈ aux_sym_5829 D v (D.R v - (j : ℕ)) := by
  by_contra hj
  obtain ⟨φ, h_step_46656, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hj inferInstance
  have h_step_1004 : ∀ y ∈ aux_sym_5829 D v (D.R v - (j : ℕ)), φ y = 0 := fun y hy => by
    simpa [hφ] using Submodule.mem_map_of_mem (f := φ) hy
  have hO := aux_mem_lem_1867 (aux_lem_22130 v) h_step_1004 hw
  obtain ⟨q, -, h_step_8840⟩ := poly_eval_ne_zero_lem_4 D.R (aux_injective_lem_197 hg) v
  have aux_sym_8282 := congrArg (co φ) h
  rw [sum_eq_lem_158, LinearMap.map_smul, h_step_8840, map_mul, map_pow, aux_eq_lem_2693, smul_eq_mul] at aux_sym_8282
  have hR : aux_sym_3790 (b v) ^ D.R v = aux_sym_3790 (b v) ^ ((j : ℕ) + 1) * aux_sym_3790 (b v) ^ (((D.R v : ℤ) - (j : ℕ)) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (aux_ne_zero_lem_234 _)]; congr 1; push_cast; ring
  refine h_step_46656 (eq_zero_of_sum_lem_14 (fun i => φ (u i)) j (of_poly_lem_278 (mul_mem (mem_of_poly_lem_28 _ q) hO) ?_))
  rw [aux_sym_8282, hR]; ring

variable [IsAlgClosed K]
theorem aux_eq_lem_14792 {c : ℤ} {w} (hw : aux_sym_4509 b (aux_sym_5829 D) c w) {e : ℕ} (he : (D.aux_sym_5734 : ℤ) < c + e) :
    ∃ x ∈ (D.aux_decl_973 e).1, aux_sym_240 K e x = aux_sym_5331 (polyProdDef_2 b D.R) • w := by
  have hP := aux_lem_23658 (aux_ne_zero_lem_532 b D.R)
  have hreg : ∀ s : K, aux_sym_5331 (polyProdDef_2 b D.R) • w ∈ aux_decl_951 (s : OnePoint K) (⊤ : Submodule K M.W) := fun s => by
    by_cases hs : ∃ v, s = b v
    · obtain ⟨v, rfl⟩ := hs
      obtain ⟨q, -, h_step_8840⟩ := poly_eval_ne_zero_lem_4 D.R (aux_injective_lem_197 hg) v
      rw [h_step_8840, map_mul, map_pow, aux_eq_lem_2693, mul_comm, mul_smul]
      exact mem_of_submodule_lem_105 (mem_of_poly_lem_28 _ _) (submodule_mem_lem_32 (aux_eq_lem_9518 v) (hw.node v))
    · exact mem_of_submodule_lem_105 (mem_of_poly_lem_28 _ _) (hw.off s (not_exists.1 hs))
  obtain ⟨e0, y, hy⟩ := aux_lem_17536 hreg
  have hinf : (RatFunc.X ^ c * (aux_sym_5331 (polyProdDef_2 b D.R))⁻¹) • aux_sym_240 K e0 y ∈ aux_decl_951 OnePoint.infty (⊤ : Submodule K M.W) := by
    rw [← hy, mul_smul, inv_smul_smul₀ hP]; exact hw.infty
  obtain ⟨x, hx⟩ := eq_of_poly_submodule_lem y (aux_ne_zero_lem_532 b D.R) (by rw [poly_sum_eq_lem_3]; exact he) hinf
  refine ⟨x, (aux_iff_lem_427 hg).2 fun v => ?_, hx.trans hy.symm⟩
  have h_step_14939 : aux_sym_47 M.W (matrixDef_277 (aux_sym_439 (b v : OnePoint K)) e)
      (aux_sym_47 M.W (matrixDef_277 (aux_sym_439 ((-b v : K) : OnePoint K)) e) x) = x := by
    rw [aux_sym_2966, ← eq_of_matrix_lem_552, show aux_sym_439 ((-b v : K) : OnePoint K) * aux_sym_439 (b v : OnePoint K) = 1 by
      simp [aux_eq_lem_9460, Matrix.one_fin_two], matrix_eq_lem_212, aux_sym_324]
  refine ⟨_, fun j => mem_of_sum_lem_12 hg v (hw.node v) ?_ j, h_step_14939⟩
  rw [← sum_eq_lem_313, h_step_14939, hx, hy]

theorem aux_mem_lem_2401 {c : ℤ} {w} (hw : w ∈ gen b (aux_sym_5829 D) c) {s : K} {x : M.W} (hx : AuxNs4091 s w x) :
    x ∈ aux_sym_241 ((D.aux_sym_228.aux_sym_347 (s, 1)).step c) := by
  have hle : gen b (aux_sym_5829 D) c ≤ clear (D.aux_sym_7152 (D.aux_sym_204 c)).sat.mul := by
    refine Submodule.span_le.2 fun w' hw' => ?_
    obtain ⟨y, hy, hy'⟩ := aux_eq_lem_14792 hg hw' (e := D.aux_sym_204 c) (by simp only [AuxStruct29.aux_sym_204, Int.ceil_intCast]; omega)
    exact ⟨polyProdDef_2 b D.R, aux_ne_zero_lem_532 _ _, D.aux_sym_204 c, y, AuxStruct26.Sub.aux_iff_lem_16.1 (D.aux_le_lem_2179 le_rfl) hy, hy'.symm⟩
  rw [AuxStruct209.aux_sym_347, AuxNs639.aux_sym_1662]
  exact aux_lem_6036 (D.aux_sym_7152 (D.aux_sym_204 c)) (hle hw) hx

theorem aux_lem_7490 {c : ℤ} {s : K} {x : M.W} (hx : x ∈ aux_sym_241 ((D.aux_sym_228.aux_sym_347 (s, 1)).step c)) :
    ∃ w ∈ gen b (aux_sym_5829 D) c, AuxNs4091 s w x := by
  rw [AuxStruct209.aux_sym_347, AuxNs639.aux_sym_1662] at hx
  change x ∈ aux_sym_241 ((D.aux_sym_7152 (D.aux_sym_204 c)).aux_sym_347 (s, 1)) at hx
  rw [AuxStruct29.aux_eq_lem_8791 _ _ (by simp : ((s, 1) : K × K) ≠ 0), aux_iff_lem_2040, AuxStruct26.Sub.aux_sym_206] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  refine ⟨aux_sym_240 K (D.aux_sym_204 c) y, ?_, ?_⟩
  · by_cases h : c + (D.aux_sym_204 c : ℤ) ≤ D.aux_sym_5734 + 1
    · exact aux_mem_lem_422 hg hy h
    · have h0 : D.aux_sym_204 c = 0 := by simp only [AuxStruct29.aux_sym_204, Int.ceil_intCast] at h ⊢; omega
      rw [aux_eq_lem_552, Finset.sum_eq_zero  fun i _ => absurd i.isLt (by omega)]
      exact zero_mem _
  · simpa only [hxy] using aux_lem_24255 s (D.aux_sym_204 c) y

end aux_sym_4249.aux_sym_1256.AuxNs5370
