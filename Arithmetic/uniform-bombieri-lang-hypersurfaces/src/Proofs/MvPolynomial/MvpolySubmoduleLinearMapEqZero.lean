import Proofs.Measure.MeasureMvpolyTrace
import Proofs.WittVector.WittMvpolyFinrankLt

noncomputable section
namespace aux_sym_5167.AuxNs6095
open MvPolynomial
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_sym_7328)
open aux_sym_4249.AuxNs4096.aux_sym_9450

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private theorem eq_zero_of_finset_lem_59 {I : aux_sym_87 dep} (h : aux_sym_377 p (aux_sym_5845 Finset.univ) I ≤ 0) :
    I = 0 := by
  by_contra hI
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hpos : ∀ v : aux_sym_384 dep, 0 < aux_sym_5845 Finset.univ v.1.1 * aux_sym_3308 p v := fun v => by
    simp only [aux_sym_5845, Finset.mem_univ, ↓reduceIte, one_mul, aux_sym_3308]
    exact div_pos (pow_pos hp _) (pow_pos hp _)
  have hsum : 0 < ∑ v ∈ I.support, (I v : ℝ) * (aux_sym_5845 Finset.univ v.1.1 * aux_sym_3308 p v) :=
    Finset.sum_pos (fun v aux_sym_6589 => mul_pos
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 aux_sym_6589))) (hpos v))
      (Finsupp.support_nonempty_iff.2 hI)
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] at h
  linarith

private theorem finset_mem_lem_3 {z : ι → ℤ} {F : AuxStruct4 (aux_sym_7328 p) dep}
    (h : ev (aux_sym_7328 p) dep (wittDef_21 p (aux_sym_7328 p) z) F = 0) :
    F ∈ submoduleComapDef dep (aux_sym_7328 p) (wittDef_21 p (aux_sym_7328 p) z) (aux_sym_5845 Finset.univ) 0 := by
  rw [aux_iff_lem_394]
  intro I hI
  rw [eq_zero_of_finset_lem_59 hI, aux_lem_13119, Module.End.one_apply, h]

theorem aux_lem_7878 : linearMapPrimeFinsetDef := by
  intro p _ ι _ _ dep π E hD N x z ws T _ h_step_16365 hz
  set S := ⨆ w ∈ ws, (submoduleDef_87 p dep (aux_sym_7328 p) (aux_sym_5845 T) x).map (LinearMap.mulLeft (aux_sym_7328 p) (E w)) with hS
  suffices h : π N (E z) ∈ S.map (π N) by
    obtain ⟨s, hs, hs'⟩ := h
    have hk : E z - s ∈ submoduleDef_126 p dep (aux_sym_7328 p) 1 N := by
      rw [← hD.ker N h_step_16365, LinearMap.mem_ker, map_sub, hs', sub_self]
    simpa using Submodule.add_mem_sup hs hk
  simp only [hS, Submodule.map_iSup, hD.aux_sym_10041 N h_step_16365]
  set b := ⨆ w ∈ ws, aux_decl_558 p dep (aux_sym_7328 p) N (submoduleComapDef dep (aux_sym_7328 p) (wittDef_21 p (aux_sym_7328 p) w) (aux_sym_5845 T) x)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := b), Submodule.mem_dualAnnihilator]
  intro v aux_sym_6589
  have hw : ∀ w ∈ ws, v.1 ∈ submoduleComapDef dep (aux_sym_7328 p) (wittDef_21 p (aux_sym_7328 p) w) (aux_sym_5845 T) x := fun w hw => by
    have hle : aux_decl_558 p dep (aux_sym_7328 p) N (submoduleComapDef dep (aux_sym_7328 p) (wittDef_21 p (aux_sym_7328 p) w) (aux_sym_5845 T) x) ≤ b :=
      le_iSup₂_of_le w hw le_rfl
    have := Submodule.dualCoannihilator_anti hle aux_sym_6589
    rwa [aux_decl_558, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.mem_comap] at this
  have aux_sym_3753 :
      E z ∈ (submoduleDef_87 p dep (aux_sym_7328 p) (aux_sym_5845 Finset.univ) 0).map (LinearMap.mulLeft (aux_sym_7328 p) (E z)) := by
    classical
    refine ⟨1, ?_, mul_one _⟩
    rw [SetLike.mem_coe, submoduleDef_87, ← C_1, mem_restrictSupport_iff]
    intro a ha
    simp only [support_C, one_ne_zero, ↓reduceIte, Finset.coe_singleton,
      Set.mem_singleton_iff] at ha
    subst ha
    change aux_sym_10383 p (aux_sym_5845 Finset.univ) 0 ≤ 0
    rw [aux_sym_10383, map_zero]
  have h_step_35436 := Submodule.mem_map_of_mem (f := π N) aux_sym_3753
  rw [hD.aux_sym_10041 N h_step_16365, aux_decl_558, Submodule.mem_dualAnnihilator] at h_step_35436
  exact h_step_35436 v (finset_mem_lem_3 (hz v.1 v.2 hw))

end aux_sym_5167.AuxNs6095
