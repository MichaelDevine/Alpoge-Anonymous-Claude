import Proofs.Matrix.MatrixComplexNormIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : AuxStruct54} {y b : aux_sym_3583 D.n ℝ} {w : aux_sym_3583 D.n ℂ}

theorem aux_lem_6194 : N.aux_sym_8136 := fun D => ⟨fun y h => by
  have p := aux_sym_10142 h
  have k : ∀ x ∈ D.X, ∃ b ∈ aux_sym_3452 D.L y, aux_sym_4184 D.L y b = x := fun x m => (aux_lem_2630 p).1.le ((aux_eq_lem_12938 h).ge m)
  have c : Continuous D.pm := by
    have : Continuous D.aux_sym_905 := continuous_lem_83.comp (linearMapComplexDef_12 _).continuous_of_finiteDimensional
    unfold AuxStruct54.pm
    fun_prop
  refine ⟨fun x m => ?_, fun x m => ?_⟩ <;> obtain ⟨b, q, rfl⟩ := k x m
  · have a := ContinuousAt.comp (f := fun x => D.pm x * D.pm y + (1 - D.pm x) * (1 - D.pm y))
      (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (det_ne_zero_lem_32 p q).isUnit.unit)) (by fun_prop)
    exact (((Continuous.matrix_mulVec continuous_fst continuous_snd).continuousAt.comp
      (a.prodMk (c.matrix_mulVec continuous_const).continuousAt)).const_smul I).continuousWithinAt
  rw [aux_eq_lem_4620 p q]
  refine ⟨aux_eq_lem_6000 (aux_eq_lem_15311 q.1), aux_lem_22097 h q, det_ne_zero_lem_32 p q, fun O o => ?_⟩
  obtain ⟨O', o', s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 o
  have r : Filter.Tendsto (fun (ξ : aux_sym_3583 D.n ℂ) i => (ξ i).re) (𝓝 (Lie.aux_sym_6817 D.L y b)) (𝓝 b) :=
    Continuous.tendsto' (by fun_prop) _ _ (aux_eq_lem_8471 y b)
  filter_upwards [nhdsWithin_le_nhds (r ((continuous_lem_189 q).preimage_mem_nhds o')), nhdsWithin_le_nhds (r (nhds_mem_lem_5 p q)),
    self_mem_nhdsWithin] with ξ a1 a2 a3
  obtain ⟨u, v⟩ := aux_eq_lem_3078 (aux_eq_lem_8586 p a3)
  exact ⟨_, s ⟨a1, (aux_lem_22097 h (a2 u)).1⟩, (aux_eq_lem_4620 p (a2 u)).trans v⟩, exp_mem_lem_10 D⟩


end aux_sym_6671.L
