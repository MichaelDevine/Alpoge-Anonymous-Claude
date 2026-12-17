import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe7
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly42

namespace AuxNs
open MvPolynomial NumberField Height Filter
variable {N : ℕ}

structure AuxNs139 (f : aux_sym_328 aux_sym_7787 N) where
  two_le : 2 ≤ f.d
  x : ℕ → Fin (N + 1) → aux_sym_7787
  step : ∀ n, x (n + 1) = f.aux_sym_387 (x n)
  fld_458 : ∀ m n, m ≠ n → ∀ c : aux_sym_7787, x m ≠ c • x n

namespace AuxNs139
variable {f : aux_sym_328 aux_sym_7787 N} (o : AuxNs139 f)

theorem aux_sym_9418 (m n : ℕ) : o.x (m + n) = (f.pow n).aux_sym_387 (o.x m) := by
  rw [aux_sym_328.aux_eq_lem_9012]
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, o.step, ih, Function.iterate_succ_apply']

theorem aux_lem_23551 : ∃ K : Subfield aux_sym_7787, NumberField K ∧ (∀ n i, o.x n i ∈ K) ∧ ∀ i α, (f.F i).coeff α ∈ K := by
  classical
  obtain ⟨K, h1, h2⟩ := aux_lem_7612 (Finset.univ.image (o.x 0) ∪ Finset.univ.biUnion fun i => (f.F i).coeffs)
  have h3 : ∀ i α, (f.F i).coeff α ∈ K := fun i α => by
    by_cases h : (f.F i).coeff α = 0
    · exact h ▸ K.zero_mem
    · exact h2 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, coeff_mem_coeffs α h⟩))
  refine ⟨K, h1, fun n => ?_, h3⟩
  induction n with
  | zero => exact fun i => h2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  | succ n ih => exact fun i => o.step n ▸ eval_mem (fun α _ => h3 i α) ih

theorem aux_sym_1741 (K : Subfield aux_sym_7787) [NumberField K] (hx : ∀ n i, o.x n i ∈ K) (hF : ∀ i α, (f.F i).coeff α ∈ K) :
    ∃ a b : ℝ, 0 < a ∧ (∀ n, logHeight (fun i => aux_decl_44 K (o.x n i)) ≤ b * f.d ^ n) ∧
      ∀ᶠ n in atTop, a * f.d ^ n ≤ logHeight fun i => aux_decl_44 K (o.x n i) := by
  choose F e1 e2 using fun i => aux_lem_477 K (f.F i) (hF i)
  obtain ⟨C, hC⟩ := eval_le_of_mvpoly_aeval_lem (k := aux_sym_7787) F f.d (fun i => e2 i _ (f.hom i)) fun y h => f.aux_sym_8135 y fun i => by
    rw [← e1, eval_map]; exact h i
  have h1 : ∀ n, K.subtype ∘ (fun i => aux_decl_44 K (o.x n i)) = o.x n := fun n => funext fun i => eq_of_subfield_lem_4 (hx n i)
  refine eventually_filter_le_lem_79 (fun n i => aux_decl_44 K (o.x n i)) f.d o.two_le C (fun n => ?_) fun m n h c e =>
    o.fld_458 m n h c (by rw [← h1 m, ← h1 n, e]; rfl)
  rw [show (fun i => aux_decl_44 K (o.x (n + 1) i)) = fun i => eval (fun j => aux_decl_44 K (o.x n j)) (F i) from funext fun i =>
    K.subtype.injective (by rw [map_eval, h1, e1]; exact (eq_of_subfield_lem_4 (hx _ i)).trans (congrFun (o.step n) i))]
  exact hC _

theorem aux_sym_9675 (p : Fin (N + 1) → aux_sym_7787) : ∀ᶠ n in atTop, ∀ c : aux_sym_7787, o.x n ≠ c • p := by
  by_cases h : ∃ (m : ℕ) (c : aux_sym_7787), o.x m = c • p
  · obtain ⟨m, c, h⟩ := h
    have hc : c ≠ 0 := fun e => o.fld_458 m (m + 1) (by omega) 0 (by rw [h, e, zero_smul, zero_smul])
    filter_upwards [eventually_gt_atTop m] with n hn c' e
    exact o.fld_458 n m hn.ne' (c' / c) (by rw [e, h, smul_smul, div_mul_cancel₀ _ hc])
  · exact Eventually.of_forall fun n c e => h ⟨n, c, e⟩

end AuxNs139
end AuxNs
