import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3
import Proofs.Measure.MeasureTendstoEventuallyLe14
import Proofs.Measure.MeasureIntegralEventually2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_5167.E.AuxStruct286 (aux_sym_6278 aux_sym_387)
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178)
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

private theorem aux_eq_lem_7804 {A : AuxStruct6} (g : aux_sym_4202) (T : A.M.Sub Unit) :
    A.toAuxStruct53.aux_sym_192 g (aux_sym_6440.aux_sym_294 T) = aux_sym_6440.aux_sym_294 (A.aux_decl_657 g T) := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [A.toAuxStruct53.aux_sym_4406]
  simp only [aux_sym_6440.aux_sym_4019]
  split_ifs <;> simp [AuxStruct6.aux_decl_657]

private theorem aux_eq_lem_11134 {A : AuxStruct6} (g : aux_sym_4202) (y : A.M.F) :
    A.toAuxStruct53.aux_sym_192 g y.aux_sym_2728 = (A.toAuxStruct53.aux_sym_192 g y).aux_sym_2728 := by
  show A.toAuxStruct53.aux_sym_192 g (y.aux_sym_366 (-y.aux_sym_181)) =
    (A.toAuxStruct53.aux_sym_192 g y).aux_sym_366 (-(A.toAuxStruct53.aux_sym_192 g y).aux_sym_181)
  rw [A.toAuxStruct53.aux_eq_lem_2644, A.toAuxStruct53.aux_eq_lem_14757]

private theorem aux_eq_lem_15954 {A : AuxStruct6} (g : aux_sym_4202) (S : A.M.Sub Unit) : A.aux_decl_657 g (A.aux_decl_657 g⁻¹ S) = S := by
  simp only [AuxStruct6.aux_decl_657]
  rw [← A.aux_sym_47.mul g g⁻¹ Unit S, mul_inv_cancel, A.aux_sym_47.one]

theorem aux_lem_18784 : auxDef_11262 := by
  intro A C J c aux_sym_1384 eL eg q Λ p g x x' S K aux_sym_8248 hS hK hp aux_sym_5952 hc hx' hU hL hg
  have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
  have aux_sym_10652 : A.aux_decl_657 g (A.aux_decl_657 g⁻¹ S) = S := aux_eq_lem_15954 g S
  have h_step_31219 : A.AuxNs457 (A.aux_decl_657 g⁻¹ S) := hS.aux_sym_47 g⁻¹
  have aux_sym_8421 := (aux_sym_8248.aux_sym_9525 q p S K hS hK).2
  have h_step_13797 := hU (S ⊔ K) (Or.inl rfl)
  have h_step_50460 := hU (S ⊓ K) (Or.inr rfl)
  have h_step_55577 := hL K
  have h_step_52725 := hL (A.aux_decl_657 g⁻¹ S)
  have h_step_23497 := (aux_sym_8248.inv q g p).1 _ h_step_31219
  have h_step_6515 := (aux_sym_8248.inv q g Λ).1 _ h_step_31219
  rw [aux_sym_10652] at h_step_23497 h_step_6515
  have hgp : (A.aux_sym_68 q).aux_sym_10069 (g • p) = 0 := by rw [(A.aux_eq_lem_12039 q g p).1]; exact hp
  have t2 := (aux_sym_8248.aux_sym_10973 q (g • p) p hgp hp).1 S
  have h_step_41731 := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728 = aux_sym_6129 (aux_sym_6440.aux_sym_294 T) x - val T * x.aux_sym_181 := fun T => by
    rw [aux_sym_6440.aux_eq_lem_6867 hm, aux_sym_6440.aux_eq_lem_8348]
  have h_step_29712 : aux_sym_6129 (aux_sym_6440.aux_sym_294 (A.aux_decl_657 g⁻¹ S)).aux_sym_2728 x.aux_sym_2728 = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (g • x) - val S * x.aux_sym_181 := by
    rw [← A.toAuxStruct53.aux_eq_lem_13580 g, aux_eq_lem_11134, aux_eq_lem_11134, aux_eq_lem_7804, aux_sym_10652, aux_sym_6440.aux_eq_lem_6867 hm, aux_sym_6440.aux_eq_lem_8348,
      A.toAuxStruct53.aux_eq_lem_14757]
    rfl
  have aux_sym_6393 := aux_sym_6440.aux_le_lem_5400 (le_sup_right : K ≤ S ⊔ K) hc
  have aux_sym_6622 := aux_sym_6440.aux_le_lem_8477 (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := dist_le_lem_5 (aux_sym_6440.aux_sym_294 S) x' x
  have aux_sym_6544 := dist_le_lem_5 (aux_sym_6440.aux_sym_294 (S ⊓ K)) x x'
  have aux_sym_1186 := dist_le_lem_5 (aux_sym_6440.aux_sym_294 S) x (g • x)
  have aux_sym_8407 := aux_sym_4249.aux_sym_1256.AuxNs6519.aux_le_lem_3759 hm S
  have aux_sym_6691 := aux_sym_4249.aux_sym_1256.AuxNs6519.aux_le_lem_3759 hm (S ⊓ K)
  have d1 : aux_sym_2804 (aux_sym_6440.aux_sym_294 S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg aux_sym_8407
  have d2 : aux_sym_2804 (aux_sym_6440.aux_sym_294 (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg aux_sym_6691
  have d3 : aux_sym_2804 (aux_sym_6440.aux_sym_294 S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg aux_sym_8407
  have aux_sym_3024 : val (S ⊔ K) * x.aux_sym_181 + val (S ⊓ K) * x.aux_sym_181 = val S * x.aux_sym_181 + val K * x.aux_sym_181 := by
    rw [← add_mul, ← add_mul, AuxStruct315.aux_sym_4634]
  have hrel := AuxStruct315.aux_eq_lem_12754 S K
  have hB : aux_sym_6129 (aux_sym_6440.aux_sym_294 (S ⊔ K)).aux_sym_2728 x.aux_sym_2728 + aux_sym_6129 (aux_sym_6440.aux_sym_294 (S ⊓ K)).aux_sym_2728 x.aux_sym_2728 - aux_sym_6129 (aux_sym_6440.aux_sym_294 K).aux_sym_2728 x.aux_sym_2728 -
      aux_sym_6129 (aux_sym_6440.aux_sym_294 (A.aux_decl_657 g⁻¹ S)).aux_sym_2728 x.aux_sym_2728 ≤ c * AuxStruct315.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, h_step_29712, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB aux_sym_5952
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
