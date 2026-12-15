import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2726Iff160

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs2726.A

open Submodule Matrix

noncomputable section

variable {ι κ : Type} {L L' : List (CoreArithmeticNs2252 ι)} {α D D' : ℕ} {f g : CoreArithmeticNs2252 ι}

theorem matrix_zmod_mem_lem : 1 ∈ W L := subset_span (.inl (.inl rfl))
theorem matrix_linear_mem_of_submodule_matrix_lem_6 (i : ι) : (fun x => x i) ∈ W L := subset_span (.inl (.inr ⟨i, rfl⟩))
theorem submodule_le_lem_226 (h : f ∈ L) : f ∈ W L := subset_span (.inr h)
theorem abs_le_of_submodule_lem {V : Submodule ℝ (CoreArithmeticNs2252 ι)} (h1 : 1 ∈ V) (h2 : ∀ i, (fun x => x i) ∈ V) (h3 : ∀ f ∈ L, f ∈ V) : W L ≤ V :=
  span_le.2 (by rintro _ ((rfl | ⟨i, rfl⟩) | h); exacts [h1, h2 i, h3 _ h])
theorem up (h : D ≤ D') : W L ^ D ≤ W L ^ D' := pow_le_pow_right' (one_le.2 matrix_zmod_mem_lem) h
theorem core_arithmetic_prop_lem_12 (h : L ⊆ L') : W L ^ D ≤ W L' ^ D := pow_le_pow_left' (abs_le_of_submodule_lem matrix_zmod_mem_lem matrix_linear_mem_of_submodule_matrix_lem_6 fun _ hf => submodule_le_lem_226 (h hf)) D
theorem matrix_linear_mem_lem_932 (c : ℝ) : (fun _ => c) ∈ W L ^ D := up D.zero_le ((pow_zero (W L)).ge (algebraMap_mem c))
theorem matrix_linear_mem_lem_20 (hf : f ∈ W L ^ D) (hg : g ∈ W L ^ D') : f * g ∈ W L ^ (D + D') := pow_add (W L) D D' ▸ mul_mem_mul hf hg

def pre (T : (κ → ℝ) → ι → ℝ) : CoreArithmeticNs2252 ι →ₐ[ℝ] CoreArithmeticNs2252 κ := AlgHom.pi fun x => Pi.evalAlgHom ℝ _ (T x)

theorem matrix_linear_le_lem_1936 (e : ι → κ) (h : f ∈ W L ^ D) : pull e f ∈ W (L.map (pull e)) ^ D :=
  have h1 : W L ≤ comap (pre (· ∘ e)).toLinearMap (W (L.map (pull e))) :=
    abs_le_of_submodule_lem matrix_zmod_mem_lem (fun i => matrix_linear_mem_of_submodule_matrix_lem_6 (e i)) fun _ hf => submodule_le_lem_226 (List.mem_map_of_mem hf)
  ((Submodule.map_pow (W L) (pre (· ∘ e)) D).trans_le (pow_le_pow_left' (map_le_iff_le_comap.2 h1) D))
    (mem_map_of_mem h)

variable [Fintype ι] [DecidableEq ι]

theorem deriv_abs_sum_eq_lem (f : CoreArithmeticNs2252 ι) (x ξ : ι → ℝ) : ∑ j, ξ j * matrix_eq_lem_36 j f x = fderiv ℝ f x ξ := by
  conv_rhs => rw [pi_eq_sum_univ' ξ, map_sum]
  simp only [map_smul, smul_eq_mul, matrix_eq_lem_36]

theorem convex_measure_eq_lem_2280 [Fintype κ] [DecidableEq κ] (e : ι → κ) : ∀ {L : List (CoreArithmeticNs2252 ι)}, Chain2 α L → Chain2 α (L.map (pull e))
  | [], _ => trivial
  | φ :: L, ⟨h1, h2, h3⟩ => by
    let T := (LinearMap.funLeft ℝ ℝ e).toContinuousLinearMap
    refine ⟨convex_measure_eq_lem_2280 e h1, fun k => (h2 k).comp T.contDiff, fun k => ?_⟩
    rw [← List.map_cons]
    refine Set.mem_of_eq_of_mem (funext fun x => ?_)
      (sum_mem fun j (_ : j ∈ Finset.univ) => smul_mem _ (T (Pi.single k 1) j) (matrix_linear_le_lem_1936 e (h3 j)))
    rw [Finset.sum_apply]
    exact (DFunLike.congr_fun (((h2 1).differentiable one_ne_zero _).hasFDerivAt.comp x T.hasFDerivAt).fderiv _).trans
      (deriv_abs_sum_eq_lem φ _ _).symm

omit [DecidableEq ι] in
theorem CoreArithmeticNs3798.d (h : CoreArithmeticNs3798 f) (x : ι → ℝ) : DifferentiableAt ℝ f x := (h 1).differentiable one_ne_zero x
theorem diff_matrix_eq_lem_2 (hf : CoreArithmeticNs3798 f) (hg : CoreArithmeticNs3798 g) (j : ι) : matrix_eq_lem_36 j (f + g) = matrix_eq_lem_36 j f + matrix_eq_lem_36 j g :=
  funext fun x => DFunLike.congr_fun (fderiv_add (CoreArithmeticNs3798.d hf x) (CoreArithmeticNs3798.d hg x)) _
theorem deriv_eq_zero_lem_112 (hf : CoreArithmeticNs3798 f) (hg : CoreArithmeticNs3798 g) (j : ι) : matrix_eq_lem_36 j (f * g) = f * matrix_eq_lem_36 j g + g * matrix_eq_lem_36 j f :=
  funext fun x => DFunLike.congr_fun (fderiv_mul (CoreArithmeticNs3798.d hf x) (CoreArithmeticNs3798.d hg x)) _
omit [Fintype ι] in
theorem matrix_linear_eq_zero_lem_1282 (c : ℝ) (j : ι) : matrix_eq_lem_36 j (fun _ => c) = 0 := funext fun x => by simp [matrix_eq_lem_36]

theorem core_arithmetic_eq_lem_22208 (h : IsMatrixLinearMemPred44 α L) (hf : f ∈ W L ^ D) : CoreArithmeticNs3798 f ∧ ∀ j, matrix_eq_lem_36 j f ∈ W L ^ (D + α) := by
  have h1 : ∀ g ∈ W L, CoreArithmeticNs3798 g ∧ ∀ j, matrix_eq_lem_36 j g ∈ W L ^ α := fun g hg => by
    induction hg using span_induction with
    | mem g hg =>
      obtain (rfl | ⟨i, rfl⟩) | hg := hg
      exacts [⟨fun _ => contDiff_const, fun j => (matrix_linear_eq_zero_lem_1282 1 j).symm ▸ zero_mem _⟩, ⟨fun _ => contDiff_apply .., fun j =>
        Set.mem_of_eq_of_mem (funext fun x => DFunLike.congr_fun (hasFDerivAt_apply i x).fderiv _) (matrix_linear_mem_lem_932 _)⟩, h g hg]
    | zero => exact ⟨fun _ => contDiff_const, fun j => (matrix_linear_eq_zero_lem_1282 0 j).symm ▸ zero_mem _⟩
    | add x y _ _ a b => exact ⟨fun k => (a.1 k).add (b.1 k), fun j => diff_matrix_eq_lem_2 a.1 b.1 j ▸ add_mem (a.2 j) (b.2 j)⟩
    | smul c x _ a => exact ⟨fun k => (a.1 k).const_smul c, fun j => Set.mem_of_eq_of_mem
        (funext fun y => DFunLike.congr_fun (fderiv_const_smul (CoreArithmeticNs3798.d a.1 y) c) _) (smul_mem _ c (a.2 j))⟩
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap c => exact ⟨fun _ => contDiff_const, fun j => (matrix_linear_eq_zero_lem_1282 c j).symm ▸ zero_mem _⟩
  | add x y i _ _ a b => exact ⟨fun k => (a.1 k).add (b.1 k), fun j => diff_matrix_eq_lem_2 a.1 b.1 j ▸ add_mem (a.2 j) (b.2 j)⟩
  | mem_mul m hm i x hx a => exact ⟨fun k => ((h1 m hm).1 k).mul (a.1 k), fun j => deriv_eq_zero_lem_112 (h1 m hm).1 a.1 j ▸ add_mem
      (up (by omega) (matrix_linear_mem_lem_20 ((pow_one (W L)).ge hm) (a.2 j))) (up (by omega) (matrix_linear_mem_lem_20 hx ((h1 m hm).2 j)))⟩

theorem mvpoly_poly_exists_lem_2 (h : IsMatrixLinearMemPred44 α L) (H : ι → CoreArithmeticNs2252 ι) (a : ι) (hH : ∀ i, i ≠ a → H i ∈ W L ^ D) : ∃ v : ι → CoreArithmeticNs2252 ι,
    (∀ j, v j ∈ W L ^ (Fintype.card ι * (D + α))) ∧ (∀ i, i ≠ a → val_iff_lem_160 v (H i) = 0) ∧
      ∀ f x, (MatrixLinearNs2330 (Function.update H a f) x ↔ val_iff_lem_160 v f x ≠ 0) := by
  let M : Matrix ι ι (CoreArithmeticNs2252 ι) := of fun i j => matrix_eq_lem_36 j (H i)
  have e : ∀ f, val_iff_lem_160 (Mᵀ.adjugate a) f = (M.updateRow a fun j => matrix_eq_lem_36 j f).det := fun f =>
    (congrFun (cramer_eq_adjugate_mulVec Mᵀ _) a).symm.trans (cramer_transpose_apply ..)
  refine ⟨Mᵀ.adjugate a, fun j => ?_, fun i hi => (e _).trans (det_updateRow_eq_zero hi), fun f x => ?_⟩
  · rw [← adjugate_transpose, transpose_apply, adjugate_apply, det_apply]
    refine sum_mem fun σ _ => zsmul_mem (up (by simp) (SetLike.prod_mem_graded (fun n => W L ^ n)
      (fun _ => D + α) _ fun i _ => ?_)) _
    rw [updateRow_apply, Pi.single_apply]
    split_ifs with h1
    exacts [matrix_linear_mem_lem_932 1, matrix_linear_mem_lem_932 0, (core_arithmetic_eq_lem_22208 h (hH _ h1)).2 i]
  rw [e, ← Pi.evalRingHom_apply (fun _ => ℝ) x (det _), RingHom.map_det, Ne, ← exists_mulVec_eq_zero_iff, not_exists]
  refine forall_congr' fun ξ => ?_
  rw [not_and', not_not, funext_iff (f := _ *ᵥ _)]
  refine imp_congr_left (forall_congr' fun i => Eq.congr_left ((deriv_abs_sum_eq_lem ..).symm.trans
    (Finset.sum_congr rfl fun j _ => ?_)))
  by_cases h1 : i = a <;> simp [updateRow_apply, h1, M, mul_comm]

theorem matrix_linear_eq_lem_5176 : ArtinGaloisStruct436 := by
  refine ⟨fun ι _ _ L α D => ⟨fun _ => up, fun _ => ⟨core_arithmetic_prop_lem_12 (List.subset_append_left ..), core_arithmetic_prop_lem_12 (List.subset_append_right ..)⟩,
    fun _ e _ => matrix_linear_le_lem_1936 e, fun φ f hf => ?_, fun G hG => ?_, fun v f x => (Finset.sum_apply ..).trans (deriv_abs_sum_eq_lem ..),
    fun h => ⟨?_, fun _ h' => ?_, fun L' h' => ?_, fun _ _ _ e => convex_measure_eq_lem_2280 e h⟩, fun h => ⟨fun _ => core_arithmetic_eq_lem_22208 h, mvpoly_poly_exists_lem_2 h⟩⟩,
    fun A B P Q r h ⟨a, ha⟩ => ?_, fun a b x y => ⟨?_, fun h h' => ?_, fun h => ?_⟩⟩
  · obtain ⟨f', h1, rfl⟩ := ((pow_le_pow_left' (abs_le_of_submodule_lem (L := φ :: L) (V := map _ _) ⟨1, matrix_zmod_mem_lem, rfl⟩
      (fun i => ⟨_, matrix_linear_mem_of_submodule_matrix_lem_6 (some i), rfl⟩)
      (List.forall_mem_cons.2 ⟨⟨_, matrix_linear_mem_of_submodule_matrix_lem_6 none, rfl⟩, fun g hg => ⟨_, submodule_le_lem_226 (List.mem_map_of_mem hg), rfl⟩⟩)) D).trans_eq
        (Submodule.map_pow (W (L.map (pull some))) (pre fun x o => o.elim (φ x) x) D).symm) hf
    exact ⟨f', h1, fun _ => rfl⟩
  · exact Set.mem_of_eq_of_mem (funext fun x => by simp [MvPolynomial.eval_eq]) (sum_mem fun d (hd : d ∈ G.support) =>
      smul_mem _ (G.coeff d) (up ((MvPolynomial.le_totalDegree hd).trans hG) (SetLike.prod_mem_graded (fun n => W L ^ n)
        d _ fun i (_ : i ∈ d.support) => pow_mem_pow _ (matrix_linear_mem_of_submodule_matrix_lem_6 i) _)))
  · induction L with
    | nil => exact List.forall_mem_nil _
    | cons φ L ih => exact List.forall_mem_cons.2 ⟨h.2, fun g hg => ⟨(ih h.1 g hg).1, fun j =>
        core_arithmetic_prop_lem_12 (List.subset_cons_self ..) ((ih h.1 g hg).2 j)⟩⟩
  · induction L with
    | nil => trivial
    | cons φ L ih => exact ⟨ih h.1, h.2.1, fun j => up h' (h.2.2 j)⟩
  · induction L with
    | nil => exact h'
    | cons φ L ih => exact ⟨ih h.1, h.2.1, fun j => core_arithmetic_prop_lem_12 (List.cons_subset_cons φ (List.subset_append_left L L')) (h.2.2 j)⟩
  · classical
    obtain ⟨b, hb, hm⟩ := Q.exists_max_image (fun b => (P.filter (r · b)).card) ((h a ha).imp fun _ h => h.1)
    refine ⟨b, hb, _, ⟨Finset.filter_subset _ _, ?_⟩, fun a ha => (Finset.mem_filter.1 ha).2⟩
    exact_mod_cast (Finset.card_le_card fun a ha => Finset.mem_biUnion.2 ((h a ha).imp fun b h =>
      ⟨h.1, Finset.mem_filter.2 ⟨ha, h.2⟩⟩)).trans (Finset.card_biUnion_le_card_mul _ _ _ hm)
  · induction a with
    | zero => rw [Nat.zero_add]; rfl
    | succ a ih => rw [Nat.succ_add]; exact congrArg (2 ^ ·) ih
  · refine (monotone_nat_of_le_succ (f := (absDef_436 · x)) (fun _ => Nat.lt_two_pow_self.le) h).trans ?_
    clear h
    induction b with
    | zero => exact h'
    | succ b ih => exact Nat.pow_le_pow_right two_pos ih
  · induction x, h using Nat.le_induction with
    | base => norm_num
    | succ x h ih =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
      ring_nf; omega

end

end MatrixLinearNs2726.A
