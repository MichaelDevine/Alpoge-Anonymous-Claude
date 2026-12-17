module

public import Proofs.Matrix.MatrixTendstoEventually19
import Proofs.Matrix.MatrixTendstoNhdsLe6

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

open AuxNs1448 in
theorem matrix_card_le_of_eventually_lem (F : Flat) {S C : Type} {𝒰 : Filter S} [𝒰.NeBot] {𝒜 : S → Type}
    [∀ σ, Fintype (𝒜 σ)] (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ)) {u : C → ∀ σ, aux_sym_340 (𝒜 σ)}
    (hu : AuxNs641 𝒰 u) {c₀ : C} (h₀ : ∀ᶠ σ in 𝒰, (u c₀ σ).AuxNs5089) {h s : ℝ} (hh : 0 < h) (hs : h < s)
    {aux_sym_2058 aux_sym_4713 : aux_sym_9784 C Unit} (aux_sym_4628 : AuxNs1708 F 𝒰 h u (fun _ σ => aux_sym_340.aux_decl_189 (𝒜 σ)) aux_sym_2058)
    (aux_sym_4240 : AuxNs1708 F 𝒰 s u (fun _ σ => aux_sym_340.aux_decl_189 (𝒜 σ)) aux_sym_4713)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    (Fintype.card ρ : ℝ) ≤ aux_sym_4713.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v +
      (Fintype.card ρ : ℝ) ^ (1 - h / s) *
        ((aux_sym_2058.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) -
          aux_sym_2058.N (fun _ : ρ => ⟨(), 0⟩) a v) ^ (h / s) := by
  classical
  have hs0 : 0 < s := hh.trans hs
  have hD := aux_sym_2058.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
    (Matrix.fromRows 1 0) (by rintro (i | i) j hq <;> simp_all [Matrix.one_apply])
  rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at hD
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [Real.zero_rpow (sub_pos.2 ((div_lt_one hs0).2 hs)).ne']
  refine aux_le_lem_102 (div_pos hh hs0) fun p hp => ?_
  have hp0 : 0 < p := (sub_nonneg.2 (NNReal.coe_le_coe.2 hD)).trans_lt hp
  refine le_of_exp_log_lem_5 (h_step_8200 := aux_sym_2058.N (fun _ : ρ => ⟨(), 0⟩) a v) hh hs0
    (Nat.cast_pos.2 Fintype.card_pos) hp0 fun n => ?_
  have hR : Tendsto (fun σ => ∑ i, (u (a i).c σ).aux_sym_6549) 𝒰 (𝓝 0) := by
    simpa using tendsto_finsetSum _ fun i _ => hu (a i).c
  have hG := (hR.const_mul Real.pi).const_add s
  rw [mul_zero, add_zero] at hG
  have h_step_14586 := aux_sym_4628 (fun _ : ρ => ⟨(), 0⟩) a v
  have aux_sym_10729 := aux_sym_4628 (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)
  have AuxStruct50 := aux_sym_4240 (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v
  have e (x : ℝ) : s * (h / s * x) = h * x := by field_simp
  simp only [mul_zero, neg_zero, e] at h_step_14586 aux_sym_10729 AuxStruct50
  refine le_of_tendsto_of_tendsto (((tendsto_const_nhds.div hG hs0.ne').rexp).mul
    ((tendsto_const_nhds.div hG hs0.ne').rexp)) (tendsto_nhds_lem_279 hh hs0 _ p n hR hG AuxStruct50 h_step_14586) ?_
  filter_upwards [hA, h₀, (aux_sym_10729.sub h_step_14586).eventually (gt_mem_nhds hp)] with σ hA h₀ hY
  exact exp_log_le_of_matrix_lem_5 F (fun i => (u (a i).c σ).up (h * (a i).h)) v hh hs.le
    (sum_nonneg fun i _ => aux_sym_340.aux_le_lem_8747 _)
    (fun i => single_le_sum (f := fun i => (u (a i).c σ).aux_sym_6549) (fun i _ => aux_sym_340.aux_le_lem_8747 _)
      (mem_univ i))
    le_rfl hp0 rfl rfl (by rintro (i | i); exacts [aux_sym_340.aux_sym_7606.aux_sym_169 _, h₀.2.up (mul_zero h).ge])
    (sub_lt_iff_lt_add'.1 hY).le n

end aux_sym_4249.AuxNs65
