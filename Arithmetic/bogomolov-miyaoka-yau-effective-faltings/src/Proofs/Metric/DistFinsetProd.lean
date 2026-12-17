import Proofs.Metric.DistNnrealFinset
import Proofs.Metric.DistFinset4

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355 AuxNs2321
open aux_sym_4249.aux_sym_1256 (aux_sym_352 aux_sym_9859)
open aux_sym_4249.aux_sym_1256.aux_sym_1069 (aux_sym_10186 aux_sym_2975 aux_lem_22342)

theorem aux_lem_13940 : auxDef_5961 := by
  intro exchange K _ W Γ E I₀ x δ ind fix aux_sym_10485
  classical
  have loc := ind.1
  have aux_sym_1626 : ∀ a b : aux_sym_4202, AuxNs5301 I₀ a → AuxNs5301 I₀ b → aux_decl_574 a E = aux_decl_574 b E → a • x = b • x := fun a b aux_sym_5702 aux_sym_1352 e => by
    have := fix (b⁻¹ * a) (aux_sym_1352.aux_decl_130.mul aux_sym_5702) ((congrArg (aux_decl_574 b⁻¹) e).trans (aux_eq_lem_7773 b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have aux_sym_6434 : ∀ a b : aux_sym_4202, AuxNs5301 I₀ a → AuxNs5301 I₀ b → Indep (aux_decl_574 a E) (aux_sym_352 (aux_decl_574 b E) (aux_sym_9859 I₀)) →
      dist (b • x) (a • x) ≤ δ := fun a b aux_sym_5702 aux_sym_1352 h => by
    have h' : Indep (aux_decl_574 (b⁻¹ * a) E) (aux_sym_352 (aux_decl_574 b⁻¹ (aux_decl_574 b E)) (aux_decl_574 b⁻¹ (aux_sym_9859 I₀))) := h.aux_decl_574 b⁻¹
    rw [aux_eq_lem_7773, aux_sym_1352.aux_decl_130] at h'
    have := aux_sym_10485 (b⁻¹ * a) (aux_sym_1352.aux_decl_130.mul aux_sym_5702) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h aux_sym_2565 => ?_, fun g g' aux_sym_9338 h_step_43756 h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := aux_sym_1256.aux_sym_1069.finset_exists_lem_9 loc (loc.aux_decl_574 h)
    obtain ⟨g, I', aux_sym_9193, aux_sym_8974⟩ := aux_sym_1256.finset_exists_lem_3 (I \ I₀) I₀
    rw [Finset.disjoint_union_right] at aux_sym_9193
    have sub : (I : Set aux_sym_247) ⊆ (I₀ ∪ I \ I₀ : Finset aux_sym_247) :=
      Finset.coe_subset.2 fun n hn => by
        rw [Finset.union_sdiff_self_eq_union]
        exact Finset.mem_union_right _ hn
    obtain ⟨aux_sym_9338, free⟩ := exchange E I₀ _ I' g (Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, aux_sym_9193.2.symm⟩) aux_sym_9193.1
      (hE.mono sub) aux_sym_8974 ind
    have copy : ∀ E' : aux_sym_1797 → Γ, DependsOn E' (I : Set aux_sym_247) → Indep (aux_decl_574 g E) (aux_sym_352 E' (aux_sym_9859 I₀)) := fun E' d =>
      free.mono (aux_lem_22342 _) fun _ _ e => Prod.ext (aux_lem_31701 (d.mono sub) _ _ e) (aux_lem_31701
        ((aux_sym_1256.aux_sym_1069.of_finset_lem_354 I₀).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)
    exact (dist_triangle_right _ _ _).trans
      ((add_le_add (aux_sym_10485 g aux_sym_9338 (copy E hE)) (aux_sym_6434 g h aux_sym_9338 aux_sym_2565 (copy _ hh))).trans_eq (two_mul δ).symm)
  · have h' : Indep (aux_sym_352 (aux_decl_574 (g' * g) E) (aux_decl_574 g' E)) (aux_sym_352 (aux_sym_352 (aux_decl_574 g E) E) (aux_sym_9859 I₀)) := h
    have h_step_1492 : dist x (g' • x) ≤ δ := aux_sym_10485 g' h_step_43756 (h'.mono (aux_sym_2975 _ _) fun _ _ e =>
      Prod.ext (congrArg (·.1.2) e :) (congrArg (·.2) e :))
    have h_step_40609 : dist (g • x) ((g' * g) • x) ≤ δ := aux_sym_6434 _ g (h_step_43756.mul aux_sym_9338) aux_sym_9338 (h'.mono (aux_sym_10186 _ _) fun _ _ e =>
      Prod.ext (congrArg (·.1.1) e :) (congrArg (·.2) e :))
    have two : Indep (aux_decl_574 g E) E := h₂₁.mono (aux_lem_22342 _) (aux_sym_10186 _ _)
    have four := (h'.aux_lem_58 (h₂₁.aux_lem_58 ind).1).1
    have aux_sym_10913 : Indep (aux_sym_352 (aux_sym_352 (aux_decl_574 (g' * g) E) E) (aux_sym_352 (aux_decl_574 g E) (aux_decl_574 g' E))) (aux_sym_9859 I₀) :=
      four.mono (fun _ _ e => Prod.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.2) e))
        (Prod.ext (congrArg (·.2.1) e) (congrArg (·.1.2) e))) (aux_lem_22342 _)
    obtain ⟨γ, hγ⟩ := aux_sym_1256.conj' (four.1.aux_sym_352 four.2.1) (aux_sym_10913.1.aux_sym_352 aux_sym_10913.2.1)
      (aux_sym_1256.aux_sym_1069.aux_lem_3397 four aux_sym_10913 (aux_lem_5038 (h'.mono (aux_lem_22342 _) (aux_sym_10186 _ _)) (two.aux_decl_574 g')
        two (aux_sym_1256.aux_sym_1069.aux_lem_28442 loc g')) fun _ => rfl)
    have h_step_45020 : AuxNs5301 I₀ γ := funext fun ω => congrArg (·.2) (congrFun hγ ω)
    have e₄ : γ • (g' * g) • x = (g' * g) • x := (mul_smul γ _ x).symm.trans
      (aux_sym_1626 _ _ (h_step_45020.mul (h_step_43756.mul aux_sym_9338)) (h_step_43756.mul aux_sym_9338) (funext fun ω => congrArg (·.1.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (h_step_45020.mul h_step_43756) (funext fun ω => congrArg (·.1.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x :=
      (mul_smul γ _ x).symm.trans (aux_sym_1626 _ _ (h_step_45020.mul aux_sym_9338) aux_sym_9338 (funext fun ω => congrArg (·.1.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := aux_sym_1626 _ _ h_step_45020 h_step_43756 (funext fun ω => congrArg (·.1.2.2) (congrFun hγ ω))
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
