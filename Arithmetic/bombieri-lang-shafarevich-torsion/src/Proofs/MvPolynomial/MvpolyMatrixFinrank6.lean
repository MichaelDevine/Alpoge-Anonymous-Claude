import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.NumberField.NumberFieldMvpolyMatrixEq9
set_option autoImplicit false

attribute [local irreducible] AuxNs3482.aux_sym_8248

namespace AuxNs6005.AuxNs5381
end AuxNs6005.AuxNs5381
namespace AuxNs3345.AuxNs5381
open AuxNs6005 AuxNs6005.AuxNs5381
variable [AuxNs51]
open MvPolynomial Height Matrix
open AuxNs (aux_sym_7787)
noncomputable section

theorem aux_sym_378 : AuxNs3345.M.aux_sym_556 := by
  intro α ι V _ _ _ v φ u U hU aux_sym_6589 hu hφ
  classical
  have h_step_23455 : (0 : ℝ) ≤ U := by linarith
  let b := Module.Basis.ofVectorSpace auxDef_177 aux_sym_7787
  let aux_sym_7763 : Module.Basis.ofVectorSpaceIndex auxDef_177 aux_sym_7787 → ι → auxDef_177 := fun j l => b.repr (u l) j
  let s := Finset.univ.biUnion fun l => (b.repr (u l)).support
  have hsub : ∀ l, (b.repr (u l)).support ⊆ s := fun l j hj => Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hj⟩
  have h_step_31253 : u = ∑ j ∈ s, b j • (fun l => ((aux_sym_7763 j l : auxDef_177) : aux_sym_7787)) := by
    funext l
    rw [Finset.sum_apply]
    refine (b.linearCombination_repr (u l)).symm.trans ?_
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (hsub l) (fun i a => a • b i) (fun j _ => zero_smul auxDef_177 (b j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (aux_sym_6292 _ _).trans (mul_comm _ _)
  obtain ⟨j, hj⟩ : ∃ j, φ (fun l => ((aux_sym_7763 j l : auxDef_177) : aux_sym_7787)) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hφ
    rw [h_step_31253, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, h j, smul_zero]
  have hwe : ∀ a, ∑ l, aux_sym_7763 j l * v a l = 0 := fun a => by
    have := congrArg (fun x => b.repr x j) (hu a)
    simp only [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [show u l * ((v a l : auxDef_177) : aux_sym_7787) = v a l • u l by rw [aux_sym_6292, mul_comm],
      map_smul, Finsupp.smul_apply, smul_eq_mul]
    simp only [aux_sym_7763]
    ring
  have hws : ∀ l, u l = 0 → aux_sym_7763 j l = 0 := fun l hl => by
    simp only [aux_sym_7763, hl, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hsplit : ∀ f : ι → auxDef_177, (∀ l, u l = 0 → f l = 0) → ∑ l : {l // u l ≠ 0}, f l.1 = ∑ l, f l :=
    fun f hf => by
      have h0 : ∑ l : {x // ¬ u x ≠ 0}, f l.1 = 0 := Finset.sum_eq_zero fun l _ => hf l.1 (not_not.1 l.2)
      have := Fintype.sum_subtype_add_sum_subtype (fun l => u l ≠ 0) f
      rw [h0, add_zero] at this
      exact this
  let N : Submodule auxDef_177 (ι → aux_sym_7787) := (LinearMap.ker φ).restrictScalars auxDef_177
  let E : ({l // u l ≠ 0} → auxDef_177) →ₗ[auxDef_177] (ι → aux_sym_7787) :=
    { toFun := fun x l => if h : u l ≠ 0 then ((x ⟨l, h⟩ : auxDef_177) : aux_sym_7787) else 0
      map_add' := fun x y => by
        funext l
        rcases eq_or_ne (u l) 0 with h | h <;> simp [h]
      map_smul' := fun c x => by
        funext l
        rcases eq_or_ne (u l) 0 with h | h <;> simp [h, aux_sym_6292] }
  let φ' := N.mkQ ∘ₗ E
  have hφ' : ∀ x, φ' x ≠ 0 ↔ φ (E x) ≠ 0 := fun x => by
    simp only [φ', N, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, ne_eq,
      Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem, LinearMap.mem_ker]
  let R : α → {l // u l ≠ 0} → auxDef_177 := fun a l => v a l.1
  have hR : ∀ a, aux_sym_10004.aux_sym_2211 (R a) ≤ (Fintype.card ι : ℝ) * U := fun a => by
    refine (div_le_div_of_nonneg_right (sum_aux_5 _) aux_decl_271.le).trans ?_
    rw [Finset.sum_div]
    calc ∑ l, logHeight₁ (R a l) / Module.finrank ℚ auxDef_177 ≤ ∑ _l : {l // u l ≠ 0}, U :=
          Finset.sum_le_sum fun l _ => by rw [← aux_sym_9289]; exact aux_sym_6589 a l.1
      _ = Fintype.card {l // u l ≠ 0} * U := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card ι * U := mul_le_mul_of_nonneg_right (by exact_mod_cast Fintype.card_subtype_le _) h_step_23455
  have hE : E (fun l => aux_sym_7763 j l.1) = fun l => ((aux_sym_7763 j l : auxDef_177) : aux_sym_7787) := by
    funext l
    change (if h : u l ≠ 0 then ((aux_sym_7763 j l : auxDef_177) : aux_sym_7787) else 0) = _
    rcases eq_or_ne (u l) 0 with h | h
    · rw [dif_neg (not_not.2 h), hws l h, ZeroMemClass.coe_zero]
    · rw [dif_pos h]
  obtain ⟨y, hy0, hy1, hy2⟩ := aux_sym_10004.small R (mul_nonneg (Nat.cast_nonneg _) h_step_23455) hR φ'
    ⟨fun l => aux_sym_7763 j l.1, by rw [hφ', hE]; exact hj, fun a => by
      simp only [dotProduct, R]
      have hs := hsplit (fun l => v a l * aux_sym_7763 j l) (fun l hl => by simp [hws l hl])
      try simp only at hs
      rw [hs, ← hwe a]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _⟩
  have h_step_48803 : y ≠ 0 := fun h => hy0 (by rw [h, map_zero])
  obtain ⟨m, hm⟩ := Function.ne_iff.1 h_step_48803
  replace hm : y m ≠ 0 := by simpa using hm
  have hcs : (Fintype.card {l // u l ≠ 0} : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_subtype_le _
  have hT : ((2 * Fintype.card ι * Fintype.card ι : ℕ) : ℝ) ≤ (AuxNs3482.T 10 (Fintype.card ι) : ℕ) := by
    exact_mod_cast aux_le_lem_345 _
  push_cast at hT
  have aux_sym_7917 : aux_sym_10004.aux_sym_2211 y ≤ (AuxNs3482.T 10 (Fintype.card ι) : ℕ) * U := by
    have aux_sym_1930 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h_step_35424 : (0 : ℝ) ≤ Fintype.card {l // u l ≠ 0} := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_right hcs (mul_nonneg aux_sym_1930 h_step_23455)
    have e2 : (Fintype.card {l // u l ≠ 0} : ℝ) ^ 2 ≤ Fintype.card ι * Fintype.card ι := by nlinarith
    have aux_sym_7858 : (Fintype.card ι : ℝ) * Fintype.card ι ≤ Fintype.card ι * Fintype.card ι * U :=
      le_mul_of_one_le_right (mul_nonneg aux_sym_1930 aux_sym_1930) hU
    have aux_sym_755 := mul_le_mul_of_nonneg_right hT h_step_23455
    nlinarith
  refine ⟨fun l => if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0, ?_, fun a => ?_, ?_, fun l hl => ?_⟩
  · intro l
    dsimp only
    rcases eq_or_ne (u l) 0 with h | h
    · rw [dif_neg (not_not.2 h), aux_sym_9289, logHeight₁_zero, zero_div]
      exact mul_nonneg (Nat.cast_nonneg _) h_step_23455
    · rw [dif_pos h]
      exact (aux_sym_2075 y _ _).trans aux_sym_7917
  · have hs := hsplit (fun l => (if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0) * v a l)
      (fun l hl => by simp [hl])
    try simp only at hs
    dsimp only
    rw [← hs]
    have h1 := hy1 a
    simp only [dotProduct, R] at h1
    calc ∑ l : {l // u l ≠ 0}, (if h : u l.1 ≠ 0 then y ⟨l.1, h⟩ / y m else 0) * v a l.1
          = ∑ l : {l // u l ≠ 0}, (v a l.1 * y l) / y m :=
            Finset.sum_congr rfl fun l _ => by rw [dif_pos l.2, Subtype.coe_eta]; ring
      _ = (∑ l : {l // u l ≠ 0}, v a l.1 * y l) / y m := (Finset.sum_div _ _ _).symm
      _ = 0 := by rw [h1, zero_div]
  · have h_step_42058 : (fun l => (((if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0 : auxDef_177)) : aux_sym_7787)) =
        ((y m : auxDef_177) : aux_sym_7787)⁻¹ • E y := by
      funext l
      rcases eq_or_ne (u l) 0 with h | h
      · change _ = ((y m : auxDef_177) : aux_sym_7787)⁻¹ * (if h : u l ≠ 0 then ((y ⟨l, h⟩ : auxDef_177) : aux_sym_7787) else 0)
        rw [dif_neg (not_not.2 h), dif_neg (not_not.2 h), ZeroMemClass.coe_zero, mul_zero]
      · change _ = ((y m : auxDef_177) : aux_sym_7787)⁻¹ * (if h : u l ≠ 0 then ((y ⟨l, h⟩ : auxDef_177) : aux_sym_7787) else 0)
        rw [dif_pos h, dif_pos h, aux_decl_1007, div_eq_inv_mul]
    rw [h_step_42058, map_smul]
    exact smul_ne_zero (inv_ne_zero (aux_sym_10958 hm)) ((hφ' y).1 hy0)
  · simp [hl]

end
end AuxNs3345.AuxNs5381

