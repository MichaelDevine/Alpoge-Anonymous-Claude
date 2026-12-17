module

public import Proofs.Matrix.MatrixTendstoEventuallyLe8
import Proofs.Matrix.MatrixTendstoNhdsLe

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

open AuxNs1448 in
theorem matrix_card_le_of_eventually_lem (F : Flat) {S C : Type} {𝒰 : Filter S} [𝒰.NeBot] {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ)) {u : C → ∀ σ, aux_sym_340 (𝒜 σ)} (hu : AuxNs641 𝒰 u) {c₀ : C}
    (h₀ : ∀ᶠ σ in 𝒰, (u c₀ σ).AuxNs5089) {h s : ℝ} (hh : 0 < h) (hs : h < s) {aux_sym_2058 aux_sym_4713 : aux_sym_9784 C Unit}
    (aux_sym_4628 : AuxNs1708 F 𝒰 h u (fun _ σ => aux_sym_340.aux_decl_189 (𝒜 σ)) aux_sym_2058) (aux_sym_4240 : AuxNs1708 F 𝒰 s u (fun _ σ => aux_sym_340.aux_decl_189 (𝒜 σ)) aux_sym_4713)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    (Fintype.card ρ : ℝ) ≤ aux_sym_4713.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v +
      (Fintype.card ρ : ℝ) ^ (1 - h / s) *
        ((aux_sym_2058.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) -
          aux_sym_2058.N (fun _ : ρ => ⟨(), 0⟩) a v) ^ (h / s) := by
  classical
  have hs0 := hh.trans hs
  have hD : (0 : ℝ) ≤ aux_sym_2058.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) -
      aux_sym_2058.N (fun _ : ρ => ⟨(), 0⟩) a v := by
    have := aux_sym_2058.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
      (Matrix.fromRows 1 0) (by
        rintro (i | r) i' hi
        · obtain rfl : i = i' := not_not.1 fun aux_sym_8036 => hi (Matrix.one_apply_ne aux_sym_8036)
          exact le_rfl
        · exact absurd rfl hi)
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at this
    exact sub_nonneg.2 (NNReal.coe_le_coe.2 this)
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    exact add_nonneg (NNReal.coe_nonneg _) (mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hD _))
  refine aux_le_lem_102 (div_pos hh hs0) fun p hp => ?_
  have hp0 := hD.trans_lt hp
  have hB := aux_sym_4628 (fun _ : ρ => ⟨(), 0⟩) a v
  have hY := aux_sym_4628 (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)
  have hBs := aux_sym_4240 (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v
  have hw : ∀ x : ℝ, s * (h / s * x) = h * x := fun x => by field_simp
  simp only [hw] at hBs
  have hR : Tendsto (fun σ => ∑ i, (u (a i).c σ).aux_sym_6549) 𝒰 (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ => hu (a i).c
  have hG : Tendsto (fun σ => s + Real.pi * ∑ i, (u (a i).c σ).aux_sym_6549) 𝒰 (𝓝 s) := by
    simpa using (hR.const_mul Real.pi).const_add s
  refine le_of_exp_log_lem_5 (h_step_8200 := aux_sym_2058.N (fun _ : ρ => ⟨(), 0⟩) a v) hh hs0 (by exact_mod_cast Fintype.card_pos) hp0
    fun n => ?_
  refine le_of_tendsto_of_tendsto (((tendsto_const_nhds.div hG hs0.ne').rexp).mul
    (tendsto_const_nhds.div hG hs0.ne').rexp) (tendsto_nhds_lem_279 hh hs0 _ p n hR hG hBs hB) ?_
  filter_upwards [hA, h₀, (hY.sub hB).eventually_lt_const hp] with σ hσ aux_sym_7039 hlt
  refine exp_log_le_of_matrix_lem_5 F (fun i => (u (a i).c σ).up (h * (a i).h)) v hh hs.le
    (sum_nonneg fun i _ => aux_sym_340.aux_le_lem_8747 _)
    (fun i => single_le_sum (f := fun i => (u (a i).c σ).aux_sym_6549) (fun i _ => aux_sym_340.aux_le_lem_8747 _) (mem_univ i)) le_rfl hp0
    (by simp) (by simp) ?_ (sub_lt_iff_lt_add'.1 hlt).le n
  rintro (i | r)
  exacts [aux_sym_340.aux_sym_7606.aux_sym_169 _, aux_sym_7039.2.up (mul_zero h).ge]

end aux_sym_4249.AuxNs65
