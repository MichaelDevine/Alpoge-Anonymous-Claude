module

public import Proofs.Polynomial.PolyMatrixSubmodule3
public import Proofs.Measure.MeasurePolyMatrixEq3
import Proofs.Matrix.MatrixLinearMapRingHom11

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5370
open aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ}

def aux_sym_5829 (D : AuxStruct29 M k) (v : Fin k) (a : ℤ) : Submodule K M.W := aux_sym_241 ((D.z v).step a)

variable {D : AuxStruct29 M k} {b : Fin k → K}
theorem aux_lem_22130 (v : Fin k) : Antitone (aux_sym_5829 D v) := fun _ _ h => aux_lem_11169 ((D.z v).anti (Int.cast_le.2 h))
theorem aux_eq_lem_9518 (v : Fin k) (a : ℤ) (ha : (D.R v : ℤ) < a) : aux_sym_5829 D v a = ⊥ := by
  have h : (D.z v).step a ≤ ⊥ := (D.int v).2.2 ▸ (D.z v).anti (by exact_mod_cast ha)
  exact bot_unique fun x hx => congrFun (show (fun _ : Unit => x) = 0 from h hx) ()

variable (hg : ∀ v, D.g v = aux_sym_439 (b v : OnePoint K))
include hg
theorem aux_injective_lem_197 : Function.Injective b := fun v w h => by_contra fun aux_sym_8036 => by
  simpa [hg, aux_sym_439, h] using D.aux_sym_6434 aux_sym_8036
theorem aux_eq_lem_12027 : D.aux_sym_6066 = polyProdDef_2 b fun v => 2 * D.R v :=
  Finset.prod_congr rfl fun v _ => by simp [hg, polyMatrixDef_9, aux_sym_439, sub_eq_add_neg]
theorem aux_iff_lem_427 {e : ℕ} {x : Fin e → M.W} : x ∈ (D.aux_decl_973 e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ aux_sym_5829 D v (D.R v - (j : ℕ))) ∧ aux_sym_47 M.W (matrixDef_277 (aux_sym_439 (b v : OnePoint K)) e) u = x := by
  rw [AuxStruct29.aux_decl_973, ← Finset.inf_univ_eq_iInf, AuxStruct26.Sub.iff_of_finset_lem_65]
  simp only [Finset.mem_univ, forall_const, AuxStruct26.Sub.aux_sym_206, aux_iff_lem_857, hg, aux_sym_5829, aux_iff_lem_2040, Int.cast_sub, Int.cast_natCast]

theorem aux_lem_22632 {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.aux_decl_973 e).1) {c : ℤ} (hc : c + e ≤ D.aux_sym_5734 + 1) :
    aux_sym_4509 b (aux_sym_5829 D) c ((aux_sym_5331 (polyProdDef_2 b D.R))⁻¹ • aux_sym_240 K e x) := by
  refine ⟨fun v => ?_, fun s hs => mem_of_submodule_lem_105 (aux_lem_242 (eval_ne_zero_lem_11 _ hs)) (submodule_mem_lem_34 (aux_lem_24255 s e x)),
    ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (aux_iff_lem_427 hg).1 hx v
    obtain ⟨q, hq, e⟩ := poly_eval_ne_zero_lem_4 D.R (aux_injective_lem_197 hg) v
    rw [sum_eq_lem_313, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    convert aux_mem_lem_782 _ (aux_lem_242 hq) (hu j) using 1
    rw [smul_tmul', smul_tmul', e, map_mul, map_pow, map_pow, aux_eq_lem_2693, neg_sub, zpow_sub₀ (aux_ne_zero_lem_234 _),
      zpow_natCast, zpow_natCast, smul_eq_mul, smul_eq_mul]
    congr 1; ring
  · rw [aux_eq_lem_552, smul_smul, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv]
    refine mem_of_submodule_lem_70 (mem_of_poly_lem_14 c (aux_ne_zero_lem_532 _ _) ?_) trivial
    rw [natDegree_X_pow, poly_sum_eq_lem_3]
    have := j.2
    rw [AuxStruct29.aux_sym_5734] at hc
    omega

theorem aux_mem_lem_812 {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.aux_decl_973 e).1) {c : ℤ} (hc : c + e ≤ D.aux_sym_5734 + 1) :
    aux_sym_240 K e x ∈ gen b (aux_sym_5829 D) c :=
  (Submodule.smul_mem_iff _ (inv_ne_zero (aux_lem_23658 (aux_ne_zero_lem_532 b D.R)))).1
    (Submodule.subset_span (aux_lem_22632 hg hx hc))

theorem aux_mem_lem_506 {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.aux_decl_813 e e').1) {c : ℤ}
    (hc : c + e ≤ D.aux_sym_5734 + 1) : aux_sym_240 K e' x ∈ gen b (aux_sym_5829 D) c := by
  have aux_sym_5952 : (D.aux_decl_813 e e').1 ≤ ((gen b (aux_sym_5829 D) c).restrictScalars K).comap (aux_sym_240 K e') := by
    rw [AuxStruct29.aux_decl_813, ← Finset.sup_univ_eq_iSup, AuxStruct26.Sub.eq_of_finset_lem_355]
    refine Finset.sup_le fun i _ => ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hi : e + (X ^ (i : ℕ) : K[X]).natDegree ≤ e' := by
      have := i.2
      rw [natDegree_X_pow]; omega
    rw [Submodule.mem_comap, eq_of_poly_lem_151 hi]
    exact Submodule.smul_mem (gen b (aux_sym_5829 D) c) _ (aux_mem_lem_812 hg hγ hc)
  exact aux_sym_5952 hx

theorem aux_mem_lem_422 {e : ℕ} {y : Fin e → M.W} (hy : y ∈ (D.aux_sym_10797 e e).1) {c : ℤ} (hc : c + e ≤ D.aux_sym_5734 + 1) :
    aux_sym_240 K e y ∈ gen b (aux_sym_5829 D) c := by
  have h := aux_mem_lem_506 hg (c := c) (by omega) (AuxStruct26.Sub.iff_of_matrix_lem.1 hy) (by omega)
  rw [aux_eq_lem_12027 hg, eq_of_poly_lem_151 (by simp [poly_sum_eq_lem_3, AuxStruct29.aux_sym_5734, Finset.mul_sum])] at h
  exact (Submodule.smul_mem_iff _ (aux_lem_23658 (aux_ne_zero_lem_532 _ _))).1 h

theorem mem_of_sum_lem_12 {e : ℕ} (v : Fin k) {u : Fin e → M.W} {w} (hw : w ∈ aux_sym_2064 (b v) (aux_sym_5829 D v))
    (h : ∑ j : Fin e, aux_sym_5331 ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j = aux_sym_5331 (polyProdDef_2 b D.R) • w) (j : Fin e) :
    u j ∈ aux_sym_5829 D v (D.R v - (j : ℕ)) := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
  obtain ⟨q, -, e⟩ := poly_eval_ne_zero_lem_4 D.R (aux_injective_lem_197 hg) v
  have hr := aux_mem_lem_1867 (aux_lem_22130 v) ((Submodule.mem_dualAnnihilator φ).1 hφ) hw
  refine eq_zero_of_sum_lem_14 (c := b v) (fun j => φ (u j)) j
    (of_poly_lem_278 (mul_mem (mem_of_poly_lem_28 (b v) q) hr) ?_)
  have hu : aux_sym_3790 (b v) ^ D.R v = aux_sym_3790 (b v) ^ ((j : ℕ) + 1) * aux_sym_3790 (b v) ^ ((D.R v : ℤ) - (j : ℕ) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (aux_ne_zero_lem_234 _)]
    congr 1; push_cast; ring
  rw [← sum_eq_lem_158, h, map_smul, e, map_mul, map_pow, aux_eq_lem_2693, hu, smul_eq_mul]
  ring

variable [IsAlgClosed K]
theorem aux_eq_lem_14792 {c : ℤ} {w} (hw : aux_sym_4509 b (aux_sym_5829 D) c w) {e : ℕ} (he : (D.aux_sym_5734 : ℤ) < c + e) :
    ∃ x ∈ (D.aux_decl_973 e).1, aux_sym_240 K e x = aux_sym_5331 (polyProdDef_2 b D.R) • w := by
  have hP := aux_lem_23658 (aux_ne_zero_lem_532 b D.R)
  obtain ⟨e', y, hy⟩ := aux_lem_17536 (w := aux_sym_5331 (polyProdDef_2 b D.R) • w) fun s => by
    by_cases hs : ∀ v, s ≠ b v
    · exact mem_of_submodule_lem_105 (mem_of_poly_lem_28 s _) (hw.off s hs)
    · obtain ⟨v, rfl⟩ : ∃ v, s = b v := by simpa using hs
      obtain ⟨q, -, e⟩ := poly_eval_ne_zero_lem_4 D.R (aux_injective_lem_197 hg) v
      rw [e, mul_comm, map_mul, mul_smul, map_pow, aux_eq_lem_2693]
      exact mem_of_submodule_lem_105 (mem_of_poly_lem_28 _ q) (submodule_mem_lem_32  (aux_eq_lem_9518 v) (hw.node v))
  obtain ⟨x, hx⟩ := eq_of_poly_submodule_lem y (aux_ne_zero_lem_532 b D.R) (c := c) (e := e) (by rwa [poly_sum_eq_lem_3])
    (by rw [← hy, mul_smul, inv_smul_smul₀ hP]; exact hw.infty)
  refine ⟨x, (aux_iff_lem_427 hg).2 fun v => ?_, hx.trans hy.symm⟩
  have hd : IsUnit (matrixDef_277 (aux_sym_439 (b v : OnePoint K)) e).det :=
    (det_ne_zero_of_matrix_lem_22 (by rw [det_eq_lem_43]; exact one_ne_zero) e).isUnit
  have hu : aux_sym_47 M.W (matrixDef_277 (aux_sym_439 (b v : OnePoint K)) e)
      (aux_sym_47 M.W (matrixDef_277 (aux_sym_439 (b v : OnePoint K)) e)⁻¹ x) = x := by
    rw [aux_sym_2966, Matrix.mul_nonsing_inv _ hd, aux_sym_324]
  exact ⟨_, mem_of_sum_lem_12 hg v (hw.node v) (by rw [← sum_eq_lem_313, hu, hx, hy]), hu⟩

theorem aux_mem_lem_2401 {c : ℤ} {w} (hw : w ∈ gen b (aux_sym_5829 D) c) {s : K} {x : M.W} (hx : AuxNs4091 s w x) :
    x ∈ aux_sym_241 ((D.aux_sym_228.aux_sym_347 (s, 1)).step c) := by
  refine aux_lem_6036 (D.aux_sym_7152 (D.aux_sym_204 c)) ((Submodule.span_le (p := clear _)).2 (fun w hw => ?_) hw) hx
  obtain ⟨y, hy, e⟩ := aux_eq_lem_14792 hg hw (e := D.aux_sym_204 c) (by rw [AuxStruct29.aux_sym_204, Int.ceil_intCast]; omega)
  exact ⟨_, aux_ne_zero_lem_532 b D.R, _, y, D.aux_le_lem_2179 le_rfl hy, e.symm⟩

theorem aux_lem_7490 {c : ℤ} {s : K} {x : M.W} (hx : x ∈ aux_sym_241 ((D.aux_sym_228.aux_sym_347 (s, 1)).step c)) :
    ∃ w ∈ gen b (aux_sym_5829 D) c, AuxNs4091 s w x := by
  rw [D.aux_eq_lem_9634, D.aux_eq_lem_8791 _ (by simp)] at hx
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨_, ?_, (show _ = x from congrFun e ()) ▸ aux_lem_24255 s _ y⟩
  rcases le_or_gt (c + D.aux_sym_204 c) (D.aux_sym_5734 + 1) with hc | hc
  · exact aux_mem_lem_422 hg hy hc
  · have h₀ : D.aux_sym_204 c = 0 := by rw [AuxStruct29.aux_sym_204, Int.ceil_intCast] at hc ⊢; omega
    have : IsEmpty (Fin (D.aux_sym_204 c)) := h₀ ▸ Fin.isEmpty
    simp [aux_eq_lem_552]

end aux_sym_4249.aux_sym_1256.AuxNs5370
