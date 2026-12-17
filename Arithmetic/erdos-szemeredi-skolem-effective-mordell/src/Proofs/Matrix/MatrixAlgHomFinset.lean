module
public import Proofs.Matrix.MatrixDetLinearMapEq3
public import Proofs.General.AuxLemmas604

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open AuxNs60 Matrix

public theorem aux_lem_4209 : algHomPrimeSumDef := by
  intro p _ k E T T' _ _ _ _ _ _ _ 𝒮 M M' φ η η' u v s P₀ P δ' h_step_43885 hcol hc hη aux_sym_5513 h_step_615 l f e
  obtain ⟨δ, h_step_16134, ϖ, hδ, hϖ, hP⟩ := hcol
  have : Nontrivial T := φ.aux_sym_9295.domain_nontrivial
  have : CharP T p := charP_of_injective_algebraMap' k p
  have : CharP T' p := charP_of_injective_algebraMap' k p
  have : CharP M'.Total p := charP_of_injective_algebraMap M'.aux_sym_3970.injective p
  set W := algebraMap 𝒮.Base M.fld_850 (𝒮.jacobian f) with hW
  set x : 𝒮.Coord → M.fld_850 := fun i => algebraMap 𝒮.Base M.fld_850 (𝒮.frame f i) with hx
  set w := φ.aux_sym_9295 (M.aux_sym_3970.base W) ^ p with hw
  have h_step_31253 : ∀ b, w * δ' b = φ.aux_sym_9295 ((M.aux_sym_9004 f).ringHomSumDef_5 p M.aux_sym_3970.base δ b) +
      ∑ i, δ' (x i) * φ.aux_sym_9295 ((M.aux_sym_9004 f).ringHomDef_48 p M.aux_sym_3970.base i b) := fun b => by
    simpa using (aux_lem_3967 p M.fld_850 T 𝒮.Coord x W (M.aux_sym_9004 f) M.aux_sym_3970.base δ hδ).2.2.2.2 T'
      φ.aux_sym_9295 1 δ' aux_sym_5513 b
  have hT := aux_sym_166 p 𝒮.dim 𝒮.order 𝒮.aux_sym_10907 𝒮.AuxStruct121 M.fld_850 M.Lift T M.Total M'.fld_850 M'.Lift T'
    M'.Total (Option 𝒮.Coord) M.aux_sym_3970 M'.aux_sym_3970 φ (fun i => i.elim (M.aux_sym_3970.base W ^ p) fun _ => 0)
    (fun i => i.elim ((M.aux_sym_9004 f).ringHomSumDef_5 p M.aux_sym_3970.base δ) ((M.aux_sym_9004 f).ringHomDef_48 p M.aux_sym_3970.base))
    (fun i => i.elim (h_step_16134 f) (ϖ f)) 1 δ' h_step_43885 (fun i => i.elim 1 fun j => δ' (x j)) w
    (fun i => by cases i; exacts [(hϖ f).1, (hϖ f).2 _]) h_step_615 (by simp [Fintype.sum_option, hw])
    (fun b => by simp [Fintype.sum_option, h_step_31253 b])
  choose z hz using hT
  have key : ∀ a, aux_sym_2944 M' l (φ.push (h_step_16134 f a)) + ∑ i, δ' (x i) * aux_sym_2944 M' l (φ.push (ϖ f i a)) =
      w * ∑ c, φ.matrix c a ^ p * aux_sym_2944 M' l (h_step_43885 c) := by
    intro a
    have h := congrArg (linearMapDef_70 M' l) (hz a)
    simp only [map_add, map_sum, map_smul, aux_eq_lem_7516, aux_eq_zero_lem_2024, smul_eq_mul,
      Fintype.sum_option, Option.elim, one_mul, add_zero] at h
    exact h.symm
  have h_step_40667 : M.aux_sym_3970.base W = M.coord (𝒮.red (𝒮.jacobian f)) := M.alg_hom_fld_30 _
  have aux_sym_10077 : ∀ c, ∑ a, φ.matrix c a * φ.aux_sym_9295 (M.aux_sym_3970.base (η e a)) = s * M'.aux_sym_3970.base (η' e c) :=
    fun c => congrFun (hη e) c
  set C := u ^ 𝒮.rank * v ^ (𝒮.rank + 1)
  calc φ.aux_sym_9295 (P₀ l f e) + ∑ i, φ.aux_sym_9295 (P l f e i) * δ' (x i)
      = ∑ a, C * φ.aux_sym_9295 (M.aux_sym_3970.base (η e a)) ^ p *
          (aux_sym_2944 M' l (φ.push (h_step_16134 f a)) + ∑ i, δ' (x i) * aux_sym_2944 M' l (φ.push (ϖ f i a))) := by
        simp only [(hP l f e).1, (hP l f e).2, sumDef_46, map_sum, map_mul, map_pow, aux_eq_lem_5591 M hc,
          Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := Finset.univ (α := 𝒮.Coord))]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = C * w * ∑ c, (∑ a, φ.matrix c a * φ.aux_sym_9295 (M.aux_sym_3970.base (η e a))) ^ p * aux_sym_2944 M' l (h_step_43885 c) := by
        simp only [key, sum_pow_char, mul_pow, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [aux_sym_10077, mul_pow, sumDef_46, Finset.mul_sum, hw, h_step_40667]
        exact Finset.sum_congr rfl fun _ _ => by ring

end aux_sym_5167.aux_sym_6953.AuxNs6656
