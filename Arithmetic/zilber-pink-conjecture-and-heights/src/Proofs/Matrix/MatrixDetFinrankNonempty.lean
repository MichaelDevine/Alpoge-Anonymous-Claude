import Proofs.IntermediateField.IntermediateFieldMatrixDetEq6
import Proofs.NumberField.NumberFieldMvpolyPoly133
import Proofs.Matrix.MatrixDetTrace35

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Top.U
open Matrix Module aux_sym_6671.L aux_sym_6671.Lie

theorem aux_nonempty_lem_68 (l1 : aux_sym_9078.AuxNs382) (on : aux_sym_2281.auxDef_3747) {n g m : ℕ} {L : MatrixSumStruct n} {J y : aux_sym_3583 n ℝ} (c : aux_sym_2281.aux_sym_280 L J g m) (h : y ∈ aux_sym_94 L J) :
    Nonempty (aux_sym_2281.aux_sym_280 L y g m) := by
  obtain ⟨τ, a, b⟩ := on g n m L J c (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩) y h
  exact ⟨{ c with τ₀ := τ, mem := a.1, aux_sym_822 := (((l1 g).1 τ a.1).2.2.2.2 _).2 b.symm }⟩
theorem aux_lem_25063 (l1 : aux_sym_9078.AuxNs382) (on : aux_sym_2281.auxDef_3747) (hc : aux_sym_8163) (aux_sym_6069 : auxDef_10986) (aux_sym_5928 : auxDef_10081) (aux_sym_10417 : matrixDef_312) (aux_sym_7269 : auxDef_10264) (ext : matrixSubmoduleDef_14) (mv : auxDef_899)
    (aux_sym_4565 : aux_sym_10278.auxDef_5371) : aux_sym_2639.auxDef_407 := fun D s aux_sym_6833 => by
  obtain ⟨J, x, E', r, A, aux_sym_8320, P, y⟩ := aux_sym_6069 _ _ _ D.mem
    ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
  have x' := connectedComponentIn_subset _ _ x
  have aux_sym_4502 : D.X = aux_sym_94 D.L J := connectedComponentIn_eq x
  obtain ⟨aux_sym_9461, aux_sym_2268⟩ := not_or.1 fun h => aux_sym_6833 (let ⟨g, m, ⟨c⟩⟩ := (aux_sym_5928 _ _ _ x' _ _ _ P aux_sym_8320).1 h
    ⟨g, m, aux_nonempty_lem_68 l1 on c (aux_sym_4502.le (mem_connectedComponentIn D.mem))⟩)
  obtain ⟨σ, z⟩ := aux_ne_zero_lem_798 P x' aux_sym_9461
  have t : Aᵀ = A ∧ 2 ≤ r := by
    rcases (aux_sym_10417 r A (Set.range P.μ) P.aux_sym_1814.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, z⟩).resolve_left aux_sym_2268 with h | h | h
    · exact (eq_of_matrix_lem_81 h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega
    · exact (eq_of_matrix_lem_81 h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega
    · exact ⟨(eq_of_matrix_lem_81 h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
  obtain ⟨k, hk⟩ := aux_sym_7533 hc ext mv r
  obtain ⟨p, E, p1, p2, cm, sp, e⟩ := aux_sym_7269 {E'} (D.n + k + 3) (by simpa using aux_sym_8320)
  obtain ⟨le, e⟩ := e E' (Finset.mem_singleton_self _)
  have := aux_sym_8320.1
  have aux_sym_1305 : 0 < finrank ℚ E' := finrank_pos
  obtain ⟨D', φ, a, l, f, P', F, w⟩ := hk (D := ⟨_, _, J, x'⟩) P aux_sym_8320 cm le (le_trans (Nat.mul_le_mul_right _ (by omega)) e)
  obtain ⟨σ', u⟩ := (w σ).2 _ aux_lem_1788
  have i := matrix_injective_lem_2 a.1
  refine ⟨D', _, (aux_sym_9261 D'.L ℤ).det.natAbs, ⟨f, E, auxDef_14120 P' cm ⟨F, t.1, t.2, σ', u ▸ z⟩, fun _ σ ν v => (w σ).2 ν (aux_lem_14815 (w σ).1 v),
    p, p1, p2, fun ν n1 aux_sym_6544 g g1 g2 => sp ν n1 aux_sym_6544 g g1 (g2.trans (le_add_right (le_add_right
      ((LinearMap.finrank_range_le _).trans_eq (finrank_fin_fun ℚ)))))⟩,
    aux_sym_4565 D' ⟨fun h => z (funext fun i => ?_), (aux_lem_20427 P' D'.mem).2⟩ (ne_of_finrank_lem P' D'.mem cm F (by nlinarith))
      ⟨_, mem_connectedComponentIn D'.mem, E, r, A, P', cm, F, t⟩,
    ⟨1, one_pos, le_rfl, fun i j => by simp⟩, (LinearMap.finrank_range_of_inj i).trans (finrank_fin_fun ℚ), l.lie,
    fun y h => (congrArg (· ∈ D'.X) (add_zero _)).mp (l.mem y (aux_sym_4502.le h)), by simp, f.2.trans (Submodule.span_mono ?_)⟩
  · have := P'.aux_sym_4448 σ' i
    rw [show aux_sym_135 D'.y₀ = 0 from funext fun k => Complex.ofReal_eq_zero.2 (congrFun h k), aux_sym_1028, aux_eq_zero_lem_1359, zero_mulVec, u] at this
    simpa using (smul_eq_zero.1 this.symm).resolve_right (aux_sym_4373.aux_sym_82 P' σ' i)
  · rintro _ ⟨ω, c, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨ω, v, c, rfl⟩
end aux_sym_6671.Top.U
