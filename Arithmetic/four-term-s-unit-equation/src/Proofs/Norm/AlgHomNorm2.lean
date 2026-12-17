import Proofs.Scheme.SchemeDerivationAlgHom
import Proofs.Norm.NormLe

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

theorem AuxNs1951 : auxDef_14044 := by
  intro K F _ _ _ _ _ _ D a la h2 hR v j k k' m hm aux_sym_6589 hj hA hB h12 aux_sym_4030 v0
  haveI := hR.aux_sym_8914
  obtain ⟨C, hx, hz, hp, hz', h_step_38535⟩ := hR.aux_decl_285 h2
  rcases le_or_gt ‖v‖ m with hvm | hvm
  · refine ⟨0, aux_lem_12193 ?_⟩
    rw [map_zero, zero_mul, zero_mul, sub_zero]
    exact ((hR.1.le 0 2).2.aux_sym_8363).trans ((one_le_div (norm_pos_iff.2 v0)).2 hvm)
  have hv1 := aux_sym_6589.le
  have hj1 : ‖j‖ ≤ 1 := hj.trans hv1
  have hT : ∀ (R : aux_sym_22 K (a 1)) x, R.ρ x (aux_decl_268 K (a 1)) ≠ 0 := fun R x e =>
    R.aux_sym_2812 x (by rw [e]; exact (R.G x).C.zero_mem)
  have hA' : aux_sym_6 ((C.z - 1) ^ 2 + aux_sym_5653 j hj1 * (C.z - 1) - (aux_sym_5653 v hv1 * (1 + aux_decl_268 K (a 1))) ^ 2) <
      aux_sym_6 (aux_sym_5653 v hv1 : aux_sym_3833 K (a 1)) ^ 2 := by
    rw [norm_eq_lem_38]
    have e : (((C.z - 1) ^ 2 + aux_sym_5653 j hj1 * (C.z - 1) - (aux_sym_5653 v hv1 * (1 + aux_decl_268 K (a 1))) ^ 2 : aux_sym_3833 K (a 1)) : F) =
        aux_sym_2891 a ^ 2 + algebraMap K F j * aux_sym_2891 a - (algebraMap K F v * (1 + a 1)) ^ 2 := by
      rw [aux_sym_2891, ← hz]; push_cast [alg_hom_eq_of_norm_lem_2, aux_eq_lem_5010]; all_goals ring
    exact (congrArg (aux_sym_344 K (a 1)) e).trans_lt (AuxStruct24.aux_sym_344 h2 (pow_pos (norm_pos_iff.2 v0) 2) hA)
  have hB' : aux_sym_6 ((C.x - aux_decl_268 K (a 1)) ^ 2 + aux_sym_5653 j hj1 * (C.x - aux_decl_268 K (a 1)) * aux_decl_268 K (a 1) -
      (aux_sym_5653 v hv1 * (1 + aux_decl_268 K (a 1))) ^ 2) < aux_sym_6 (aux_sym_5653 v hv1 : aux_sym_3833 K (a 1)) ^ 2 := by
    rw [norm_eq_lem_38]
    have e : (((C.x - aux_decl_268 K (a 1)) ^ 2 + aux_sym_5653 j hj1 * (C.x - aux_decl_268 K (a 1)) * aux_decl_268 K (a 1) -
        (aux_sym_5653 v hv1 * (1 + aux_decl_268 K (a 1))) ^ 2 : aux_sym_3833 K (a 1)) : F) =
        auxDef_11174 a ^ 2 + algebraMap K F j * auxDef_11174 a * a 1 - (algebraMap K F v * (1 + a 1)) ^ 2 := by
      rw [auxDef_11174, ← hx]; push_cast [alg_hom_eq_of_norm_lem_2, aux_eq_lem_5010]; all_goals ring
    exact (congrArg (aux_sym_344 K (a 1)) e).trans_lt (AuxStruct24.aux_sym_344 h2 (pow_pos (norm_pos_iff.2 v0) 2) hB)
  have aux_sym_5848 : aux_sym_6 ((aux_sym_5653 v hv1 * (1 + aux_decl_268 K (a 1))) ^ 2 : aux_sym_3833 K (a 1)) ≤ aux_sym_6 (aux_sym_5653 v hv1 : aux_sym_3833 K (a 1)) ^ 2 := by
    rw [aux_lem_21375]; exact pow_le_pow_left₀ (aux_sym_3290 _) (aux_le_lem_6500 _ _) 2
  have h_step_9721 : aux_sym_6 (aux_sym_5653 j hj1 : aux_sym_3833 K (a 1)) ≤ aux_sym_6 (aux_sym_5653 v hv1 : aux_sym_3833 K (a 1)) := by rw [norm_eq_lem_38, norm_eq_lem_38]; exact hj
  have aux_sym_8567 : aux_sym_6 (C.z - 1) ≤ aux_sym_6 (aux_sym_5653 v hv1 : aux_sym_3833 K (a 1)) := aux_le_lem_3943 h_step_9721 aux_sym_5848 hA' (aux_sym_3290 _)
  have h_step_35152 : aux_sym_6 (C.x - aux_decl_268 K (a 1)) ≤ aux_sym_6 (aux_sym_5653 v hv1 : aux_sym_3833 K (a 1)) :=
    aux_le_lem_3943 (f := C.x - aux_decl_268 K (a 1)) (c := aux_sym_5653 j hj1 * aux_decl_268 K (a 1)) (w := (aux_sym_5653 v hv1 * (1 + aux_decl_268 K (a 1))) ^ 2)
      ((aux_le_lem_6500 _ _).trans h_step_9721) aux_sym_5848 ((congrArg aux_sym_6 (by ring)).trans_lt hB') (aux_sym_3290 _)
  have h_step_30469 : aux_sym_6 (aux_sym_5653 v hv1 : aux_sym_3833 K (a 1)) < 1 := by rw [norm_eq_lem_38]; exact aux_sym_6589
  have aux_sym_2867 : ∀ (R : aux_sym_22 K (a 1)) x, R.ρ x C.x = R.ρ x (aux_decl_268 K (a 1)) := fun R x =>
    sub_eq_zero.1 (by rw [← map_sub]; exact R.z (h_step_35152.trans_lt h_step_30469) x)
  have h_step_29049 : ∀ (R : aux_sym_22 K (a 1)) x, R.ρ x C.z = 1 := fun R x => by
    have := R.z (aux_sym_8567.trans_lt h_step_30469) x
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this
  have h_step_43000 : aux_sym_6 (C.x * aux_decl_268 K (a 1)) = 1 := by
    have := C.aux_decl_445 (u := C.x * aux_decl_268 K (a 1)) (g := 1) (fun R x => by
      rw [map_mul, aux_sym_2867]; exact mul_ne_zero (hT R x) (hT R x))
    rwa [mul_one, aux_eq_lem_4886] at this
  have nz : aux_sym_6 C.z = 1 := by
    have := C.aux_decl_445 (u := C.z) (g := 1) (fun R x => by rw [h_step_29049]; exact one_ne_zero)
    rwa [mul_one, aux_eq_lem_4886] at this
  have aux_sym_5336 : ‖k‖ ≤ 1 := by
    have b : aux_sym_344 K (a 1) (algebraMap K F k * (a 0 * a 1)) ≤ 1 := by
      have e : algebraMap K F k * (a 0 * a 1) =
          aux_sym_9366 D a la 0 1 - (aux_sym_9366 D a la 0 1 - algebraMap K F k * a 0 * a 1) := by ring
      rw [e]
      exact aux_sym_6682 (hR.1.le 0 1).2.aux_sym_8363 ((h12.aux_sym_3087 h2).trans (max_le (hvm.trans aux_sym_6589).le zero_le_one))
    rw [aux_eq_lem_8588] at b
    have e2 : aux_sym_344 K (a 1) (a 0 * a 1) = 1 := by rw [← hx]; exact h_step_43000
    rw [e2, mul_one] at b
    exact b
  have h_step_12024 : ‖k'‖ ≤ 1 := by
    have b : aux_sym_344 K (a 1) (algebraMap K F k' * a 2) ≤ 1 := by
      have e : algebraMap K F k' * a 2 = aux_sym_9366 D a la 2 3 - (aux_sym_9366 D a la 2 3 - algebraMap K F k' * a 2) := by ring
      rw [e]
      exact aux_sym_6682 (hR.1.le 2 3).2.aux_sym_8363 ((aux_sym_4030.aux_sym_3087 h2).trans (max_le (hvm.trans aux_sym_6589).le zero_le_one))
    rw [aux_eq_lem_8588] at b
    have e2 : aux_sym_344 K (a 1) (a 2) = 1 := by rw [← hz]; exact nz
    rw [e2, mul_one] at b
    exact b
  have h_step_16002 : aux_sym_6 (aux_decl_268 K (a 1) * C.x' - C.x * C.t' - aux_sym_5653 k aux_sym_5336 * C.x * aux_decl_268 K (a 1)) ≤ m := by
    have e : ((aux_decl_268 K (a 1) * C.x' - C.x * C.t' - aux_sym_5653 k aux_sym_5336 * C.x * aux_decl_268 K (a 1) : aux_sym_3833 K (a 1)) : F) =
        aux_sym_9366 D a la 0 1 - algebraMap K F k * a 0 * a 1 := by
      rw [← h_step_38535, ← hx]; push_cast [alg_hom_eq_of_norm_lem_2, aux_eq_lem_5010]; all_goals ring
    exact (congrArg (aux_sym_344 K (a 1)) e).trans_le ((h12.aux_sym_3087 h2).trans (max_le le_rfl hm.le))
  have h_step_48105 : aux_sym_6 (C.z' - aux_sym_5653 k' h_step_12024 * C.z) ≤ m := by
    have e : ((C.z' - aux_sym_5653 k' h_step_12024 * C.z : aux_sym_3833 K (a 1)) : F) = aux_sym_9366 D a la 2 3 - algebraMap K F k' * a 2 := by
      rw [← hz', ← hz]; push_cast [alg_hom_eq_of_norm_lem_2]; all_goals ring
    exact (congrArg (aux_sym_344 K (a 1)) e).trans_le ((aux_sym_4030.aux_sym_3087 h2).trans (max_le le_rfl hm.le))
  obtain ⟨γ, h_step_16219, hγ⟩ := C.aux_le_lem_6293 (of_norm_lem_8 v hv1) (of_norm_lem_8 j hj1) (of_norm_lem_8 k aux_sym_5336) (of_norm_lem_8 k' h_step_12024)
    (aux_ne_zero_lem_888 (by rw [norm_eq_lem_38]; exact norm_pos_iff.2 v0)) h_step_9721 hm.le hA' hB' h_step_16002 h_step_48105
  obtain ⟨h_step_18614, h_step_29846⟩ := h_step_16219
  refine ⟨h_step_18614 + k - k', aux_lem_12193 ?_⟩
  rw [norm_eq_lem_38] at hγ
  have e : ((C.p - (γ + aux_sym_5653 k aux_sym_5336 - aux_sym_5653 k' h_step_12024) * C.x * C.z : aux_sym_3833 K (a 1)) : F) =
      aux_sym_9366 D a la 0 2 - algebraMap K F (h_step_18614 + k - k') * a 0 * a 2 := by
    rw [← hp, ← hx, ← hz]; push_cast [alg_hom_eq_of_norm_lem_2, h_step_29846, map_add, map_sub]; all_goals ring
  rw [← e]
  exact hγ

end aux_sym_5167.AuxNs1900
