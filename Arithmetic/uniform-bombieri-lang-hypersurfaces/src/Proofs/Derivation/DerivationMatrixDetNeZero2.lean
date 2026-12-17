module
public import Proofs.Derivation.DerivationMvpolyMatrix27

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs958
open Matrix Module aux_sym_5167.V.aux_sym_6479

theorem det_ne_zero_of_matrix_lem_3 {F ι μ : Type} [Field F] [Fintype ι] [Fintype μ] [DecidableEq μ]
    (X : Matrix ι μ F) (hX : ∀ x, X *ᵥ x = 0 → x = 0) : ∃ f : μ → ι, (X.submatrix f id).det ≠ 0 := by
  have hinj : Function.Injective X.mulVecLin :=
    (injective_iff_map_eq_zero X.mulVecLin).mpr fun x hx => hX x hx
  have hrank : finrank F (Submodule.span F (Set.range X.row)) = finrank F (μ → F) := by
    rw [← rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj]
  have htop : Submodule.span F (Set.range X.row) = ⊤ := Submodule.eq_top_of_finrank_eq hrank
  obtain ⟨κ', a, -, h_step_26873, hli⟩ := exists_linearIndependent' F X.row
  let b : Basis κ' F (μ → F) := Basis.mk hli (h_step_26873.trans htop).ge
  let e : κ' ≃ μ := b.indexEquiv (Pi.basisFun F μ)
  refine ⟨a ∘ e.symm, ?_⟩
  have h_step_21558 : LinearIndependent F fun i => (X.submatrix (a ∘ e.symm) id) i := hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h_step_21558)).ne_zero

variable {K : Type} [Field K] [CharZero K]

theorem sum_eq_of_derivation_lem_32 {τ : Type} (t : Finset τ) (f : τ → Derivation ℚ K K) (x : K) :
    (∑ k ∈ t, f k) x = ∑ k ∈ t, f k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

def aux_decl_119 {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) : Fin r → Derivation ℚ K K :=
  fun a => ∑ c, B a c • v c

theorem sum_eq_of_derivation_matrix_lem_3 {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) (a : Fin r) (x : K) :
    aux_decl_119 B v a x = ∑ c, B a c * v c x := by
  simp only [aux_decl_119, sum_eq_of_derivation_lem_32, Derivation.smul_apply, smul_eq_mul]

theorem eq_of_derivation_matrix_lem_3 {r : ℕ} (A B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) :
    aux_decl_119 A (aux_decl_119 B v) = aux_decl_119 (A * B) v := by
  funext a
  simp only [aux_decl_119, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem eq_of_derivation_lem_169 {r : ℕ} (v : Fin r → Derivation ℚ K K) : aux_decl_119 1 v = v := by
  funext a
  simp [aux_decl_119, Matrix.one_apply, ite_smul]

theorem submodule_le_of_derivation_matrix_lem {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) :
    Submodule.span K (Set.range (aux_decl_119 B v)) ≤ Submodule.span K (Set.range v) := by
  rw [Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

theorem submodule_eq_of_derivation_matrix_lem {r : ℕ} (A B : Matrix (Fin r) (Fin r) K) (hAB : A * B = 1) (v : Fin r → Derivation ℚ K K) :
    Submodule.span K (Set.range (aux_decl_119 B v)) = Submodule.span K (Set.range v) := by
  refine le_antisymm (submodule_le_of_derivation_matrix_lem B v) ?_
  have h := submodule_le_of_derivation_matrix_lem A (aux_decl_119 B v)
  rwa [eq_of_derivation_matrix_lem_3, hAB, eq_of_derivation_lem_169] at h

theorem eq_of_derivation_lem_681 (f g : K) (u w : Derivation ℚ K K) :
    ⁅f • u, g • w⁆ = (f * g) • ⁅u, w⁆ + (f * u g) • w - (g * w f) • u := by
  ext x
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz,
    Derivation.add_apply, Derivation.sub_apply]
  ring

theorem submodule_mem_of_derivation_lem {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (aux_sym_6589 : ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span K (Set.range v)) {u w : Derivation ℚ K K}
    (hu : u ∈ Submodule.span K (Set.range v)) (hw : w ∈ Submodule.span K (Set.range v)) :
    ⁅u, w⁆ ∈ Submodule.span K (Set.range v) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hu
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
  rw [sum_lie]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [lie_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [eq_of_derivation_lem_681]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (aux_sym_6589 a b))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

end aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs958

namespace aux_sym_5167.V.aux_sym_6479.AuxNs5464
open Matrix Module aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.AuxNs370 aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs958

theorem aux_lem_2692 : auxDef_2877 := by
  intro expansion 𝒮 X r v aux_sym_6589
  classical
  obtain ⟨⟨hκ, hli⟩, h_step_42392⟩ := aux_sym_6589
  have h_step_35907 : AuxNs5957.AuxNs1177 X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  let M : Matrix (Fin X.s) (Fin r) X.K := Matrix.of fun j a => v a (X.T j)
  have hM : ∀ x, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    let E : Derivation ℚ X.K X.K := ∑ a, x a • v a
    have h_step_34158 : ∀ y, E y = ∑ a, x a * v a y := fun y => by
      simp only [E, sum_eq_of_derivation_lem_32, Derivation.smul_apply, smul_eq_mul]
    have h_step_12634 : ∀ y ∈ X.κ, E y = 0 := fun y hy => by
      rw [h_step_34158]
      exact Finset.sum_eq_zero fun a _ => by rw [hκ a y hy, mul_zero]
    have hE : E = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis h_step_35907 E h_step_12634]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun hx j
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj
      rw [h_step_34158, show ∑ a, x a * v a (X.T j) = ∑ a, v a (X.T j) * x a from
        Finset.sum_congr rfl fun a _ => mul_comm _ _, hj, zero_smul]
    funext a
    exact Fintype.linearIndependent_iff.1 hli x hE a
  obtain ⟨f, hf⟩ := det_ne_zero_of_matrix_lem_3 M hM
  let A : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a b => v a (X.T (f b))
  have hA : IsUnit A.det := by
    have h_step_32240 : A = (M.submatrix f id)ᵀ := by
      ext a b
      rfl
    rw [h_step_32240, det_transpose]
    exact isUnit_iff_ne_zero.2 hf
  let v' := aux_decl_119 A⁻¹ v
  have h_step_11367 : ∀ a b, v' a (X.T (f b)) = if a = b then 1 else 0 := by
    intro a b
    rw [sum_eq_of_derivation_matrix_lem_3]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    exact h1
  have h_step_36023 : ∀ (β : Fin r → X.K) b, (∑ c, β c • v' c) (X.T (f b)) = β b := by
    intro β b
    simp only [sum_eq_of_derivation_lem_32, Derivation.smul_apply, smul_eq_mul, h_step_11367, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h_step_26873 : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) :=
    submodule_eq_of_derivation_matrix_lem A A⁻¹ (Matrix.mul_nonsing_inv A hA) v
  have aux_sym_6647 : ∀ E ∈ Submodule.span X.K (Set.range v'), (∀ b, E (X.T (f b)) = 0) → E = 0 := by
    intro E hE hT
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hE
    have hβ : β = 0 := funext fun b => (h_step_36023 β b).symm.trans (hT b)
    simp [hβ]
  have hmem : ∀ a, v' a ∈ Submodule.span X.K (Set.range v) := fun a =>
    h_step_26873 ▸ Submodule.subset_span ⟨a, rfl⟩
  refine ⟨v', ⟨fun a x hx => ?_, ?_⟩, h_step_26873, fun a b => aux_sym_6647 _ ?_ fun d => ?_⟩
  · rw [sum_eq_of_derivation_matrix_lem_3]
    exact Finset.sum_eq_zero fun c _ => by rw [hκ c x hx, mul_zero]
  · rw [Fintype.linearIndependent_iff]
    intro g hg b
    rw [← h_step_36023 g b, hg, Derivation.zero_apply]
  · rw [h_step_26873]
    exact submodule_mem_of_derivation_lem v h_step_42392 (hmem a) (hmem b)
  · rw [Derivation.commutator_apply, h_step_11367, h_step_11367]
    split_ifs <;> simp

theorem aux_lem_4695 : derivationSubmoduleFinsetDef_3 := by
  intro 𝒮 X Φ r v v' μ aux_sym_6589 h_step_26873 h_step_54498
  classical
  obtain ⟨e, he, hs⟩ := h_step_54498
  have hg : ∀ a, ∃ c : Fin r → X.K, ∑ b, c b • v' b = v a := fun a =>
    (Submodule.mem_span_range_iff_exists_fun X.K).1 (h_step_26873 ▸ Submodule.subset_span ⟨a, rfl⟩)
  choose g hg using hg
  have aux_sym_6395 : (Matrix.of g).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hc0
    have hsum : ∑ a, c a • v a = 0 := by
      calc ∑ a, c a • v a = ∑ b, (c ᵥ* Matrix.of g) b • v' b := by
            simp only [← hg, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.sum_smul]
            exact Finset.sum_comm
        _ = 0 := by simp [hc]
    funext a
    exact Fintype.linearIndependent_iff.1 aux_sym_6589.2 c hsum a
  refine ⟨e * (Matrix.of g).map X.ι, ?_, fun a => ?_⟩
  · have aux_sym_5060 : ((Matrix.of g).map X.ι).det = X.ι (Matrix.of g).det := (RingHom.map_det X.ι _).symm
    rw [det_mul, aux_sym_5060]
    exact mul_ne_zero he ((map_ne_zero X.ι).2 aux_sym_6395)
  · have h_step_55675 : (fun f => (e * (Matrix.of g).map X.ι) *ᵥ X.aux_sym_7139 v' f) = fun f => e *ᵥ X.aux_sym_7139 v f := by
      funext f
      rw [← Matrix.mulVec_mulVec]
      congr 1
      funext a
      simp only [AuxNs1544.aux_sym_7139, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]
      rw [← hg a, sum_eq_of_derivation_lem_32, Finset.sum_div, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc, map_mul]
    rw [h_step_55675]
    exact hs a

end aux_sym_5167.V.aux_sym_6479.AuxNs5464
