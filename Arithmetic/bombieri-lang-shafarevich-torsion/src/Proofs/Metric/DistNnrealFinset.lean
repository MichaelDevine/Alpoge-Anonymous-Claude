import Proofs.General.AuxLemmas118
import Proofs.Measure.MeasureFinsetCardEq
import Proofs.Measure.MeasurableMeasureFinset2
import Proofs.Measure.MeasureFilterContinuousEq
import Proofs.Measure.MeasureInnerProdTendstoLe

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355
open aux_sym_4249.aux_sym_1256 (aux_sym_352 AuxNs2429)

namespace AuxNs2321
variable {Γ : Type}
theorem aux_lem_5038 {E₁ E₂ E₃ E₄ : aux_sym_1797 → Γ} (h : Indep (aux_sym_352 E₄ E₃) (aux_sym_352 E₂ E₁)) (h_step_9818 : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : AuxNs2429 E₃ E₁) : AuxNs2429 (aux_sym_352 (aux_sym_352 E₄ E₃) (aux_sym_352 E₂ E₁)) (aux_sym_352 (aux_sym_352 E₄ E₁) (aux_sym_352 E₂ E₃)) := by
  have all : ∀ a b c d : Γ, aux_sym_297 (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      aux_sym_297 (fun ω => E₄ ω = a) * aux_sym_297 (fun ω => E₁ ω = b) * (aux_sym_297 (fun ω => E₂ ω = c) * aux_sym_297 fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, h_step_9818.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_ ((all a d c b).symm.trans (aux_sym_1256.aux_sym_1069.aux_eq_lem_4678 fun ω => by tauto)))
  ring

theorem aux_eq_lem_7773 (g : aux_sym_4202) (E : aux_sym_1797 → Γ) : aux_decl_574 g⁻¹ (aux_decl_574 g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end AuxNs2321
open AuxNs2321

theorem aux_lem_23855 : auxDef_1321 := by
  intro K _ W Γ E x δ loc fix aux_sym_10485
  have aux_sym_1626 : ∀ a b : aux_sym_4202, aux_decl_574 a E = aux_decl_574 b E → a • x = b • x := fun a b e => by
    have := fix (b⁻¹ * a) ((congrArg (aux_decl_574 b⁻¹) e).trans (aux_eq_lem_7773 b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have aux_sym_6434 : ∀ a b : aux_sym_4202, Indep (aux_decl_574 a E) (aux_decl_574 b E) → dist (b • x) (a • x) ≤ δ := fun a b h => by
    have h' := h.aux_decl_574 b⁻¹
    rw [aux_eq_lem_7773] at h'
    have := aux_sym_10485 (b⁻¹ * a) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h => ?_, fun g g' h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := aux_sym_1256.aux_sym_1069.finset_exists_lem_9 loc (loc.aux_decl_574 h)
    obtain ⟨g, I', aux_sym_9193, aux_sym_8974⟩ := aux_sym_1256.finset_exists_lem_3 I ∅
    rw [Finset.union_empty] at aux_sym_9193
    have hg := aux_sym_8974.finset_lem (Finset.disjoint_empty_left _) (Z := E) (by rwa [Finset.empty_union])
    rw [Finset.empty_union] at hg
    have d₁ := aux_sym_10485 g (aux_sym_1256.of_finset_lem_76 hg hE aux_sym_9193)
    have d₂ := aux_sym_6434 g h (aux_sym_1256.of_finset_lem_76 hg hh aux_sym_9193)
    linarith [dist_triangle_right x (h • x) (g • x)]
  · have h' : Indep (aux_sym_352 (aux_decl_574 (g' * g) E) (aux_decl_574 g' E)) (aux_sym_352 (aux_decl_574 g E) E) := h
    have h_step_1492 : dist x (g' • x) ≤ δ :=
      aux_sym_10485 g' (h'.mono (aux_sym_1256.aux_sym_1069.aux_sym_2975 _ _) (aux_sym_1256.aux_sym_1069.aux_sym_2975 _ _))
    have h_step_40609 : dist (g • x) ((g' * g) • x) ≤ δ :=
      aux_sym_6434 _ g (h'.mono (aux_sym_1256.aux_sym_1069.aux_sym_10186 _ _) (aux_sym_1256.aux_sym_1069.aux_sym_10186 _ _))
    obtain ⟨γ, hγ⟩ := aux_sym_1256.conj' (h'.1.aux_sym_352 h'.2.1) (((loc.aux_decl_574 (g' * g)).aux_sym_352 loc).aux_sym_352 ((loc.aux_decl_574 g).aux_sym_352 (loc.aux_decl_574 g')))
      (aux_lem_5038 h' (h₂₁.aux_decl_574 g') h₂₁ (aux_sym_1256.aux_sym_1069.aux_lem_28442 loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (aux_sym_1626 _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans (aux_sym_1626 _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := aux_sym_1626 _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : aux_sym_4202) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.aux_eq_lem_10995
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) = dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
      rw [← _root_.dist_smul γ (x ⊞₂ g • x), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (x ⊞₂ z) (g' • x ⊞₂ z) ≤ δ := fun z =>
      (dist_lem_19 _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (y ⊞₂ g • x) (y ⊞₂ (g' * g) • x) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((dist_lem_19 _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans h_step_1492
    have q := aux_sym_1413 (x ⊞₂ g • x) (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) (g' • x ⊞₂ (g' * g) • x)
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]

end aux_sym_5167.aux_sym_10058.AuxNs4887
