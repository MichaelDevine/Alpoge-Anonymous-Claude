import Proofs.Matrix.MatrixFinrankSubmoduleEq15
import Proofs.Matrix.MatrixComplexFinsetMem2

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_604
open aux_sym_9078 Matrix aux_sym_2832.AuxNs5361 aux_sym_2832.LT.AuxNs4376 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g₁ r₁ g r : ℕ}

theorem aux_le_lem_9829 (𝔩 : Lie G) (T : aux_sym_3628 G) : aux_sym_5355 𝔩 T ≤ G ^ 2 := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix, sq])
theorem aux_le_lem_2017 {𝔩 𝔨 : Lie G} (h : 𝔩 ≤ 𝔨) (T : aux_sym_3628 G) : aux_sym_5355 𝔩 T ≤ aux_sym_5355 𝔨 T :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

theorem aux_lem_19579 (l : aux_sym_3875) {s : aux_sym_3628 (g₁ + r₁)} {T₀ T : aux_sym_3628 (g + r)} {𝔩 : Lie (g + r)} (hs : s ∈ aux_sym_10858 g₁ r₁) (n0 : aux_sym_5787 𝔩 T₀)
    (w : T ∈ aux_sym_179 𝔩 T₀) : sd (aux_sym_2836 (aux_sym_2836 s T₀) T) ≤ sd (aux_sym_2836 s T₀) + aux_sym_5355 (𝔩 ⊓ aux_decl_364 T) T := by
  have h0 := (aux_iff_lem_1123 s T₀).2 ⟨hs, n0.1⟩
  have h := (aux_iff_lem_1123 _ T).2 ⟨h0, w.1⟩
  have n1 := ((l.fld_256 _ _ _ _ n0).2.1 T w).1
  obtain ⟨a1, -, a2, a3, -⟩ := (l.fld_1691 g r).2.2 T w.1
  obtain ⟨aux_sym_8407, -, -, aux_sym_5404, -⟩ := (l.fld_1691 g r).2.2 T₀ n0.1
  have aux_sym_10678 := (a3 𝔩 n0.2.1).1 n1
  have key := eq_of_linear_map_complex_lem_26 l.aux_sym_8447 h (fun A B => B ∈ aux_decl_364 T ∧ ∃ A' B₀, A = aux_sym_5776 A' B₀ ∧ B₀ ∈ 𝔩.normalizer ∧ B - B₀ ∈ 𝔩)
    ⟨zero_mem _, 0, 0, aux_eq_zero_lem_1452.symm, zero_mem _, by simp⟩ (by
      rintro _ B _ B' ⟨x1, A, C, rfl, aux_sym_9368, aux_sym_9616⟩ ⟨aux_sym_2778, A', C', rfl, y2, h_step_28263⟩
      refine ⟨⟨add_mem x1 aux_sym_2778, _, _, aux_eq_lem_11550 .., add_mem aux_sym_9368 y2, add_sub_add_comm B B' C C' ▸ add_mem aux_sym_9616 h_step_28263⟩,
        LieSubalgebra.lie_mem _ x1 aux_sym_2778, _, _, aux_eq_lem_844 .., LieSubalgebra.lie_mem _ aux_sym_9368 y2, ?_⟩
      have := sub_mem ((𝔩.mem_normalizer_iff _).1 aux_sym_9368 _ h_step_28263) ((𝔩.mem_normalizer_iff _).1 (aux_sym_10678 aux_sym_2778) _ aux_sym_9616)
      convert this using 1
      simp only [Ring.lie_def]
      noncomm_ring) (by
      rintro c _ B ⟨x1, A, C, rfl, aux_sym_9368, aux_sym_9616⟩
      exact ⟨LieSubalgebra.smul_mem _ c x1, _, _, aux_eq_lem_7029 .., LieSubalgebra.smul_mem _ c aux_sym_9368, smul_sub c B C ▸ 𝔩.smul_mem c aux_sym_9616⟩)
    fun f => ⟨aux_lem_3956.1 a1.2.2 f, _, _, by rw [aux_eq_lem_13227 l.aux_sym_8447 s T₀ h0, aux_eq_lem_6203 _ f.map_zero],
      (aux_sym_5404 𝔩 n0.2.1).1 n0 (aux_lem_3956.1 aux_sym_8407.2.2 f), Matrix.map_sub f f.map_sub (aux_sym_8744 T) (aux_sym_8744 T₀) ▸ aux_lem_3956.1 w.2 f⟩
  obtain ⟨𝔨, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_sym_9769 l _ _ _ _ _ h0 T w.1
  refine aux_sym_3657.le.trans (Nat.add_le_add_left ((((l.fld_256 _ _ _ _ aux_sym_5336).2.2.2.1 _ ((l.fld_256 _ _ _ _ n1).2.2.2.1 _
    (a2 _ a1).1).1).2.2.2.1.1 fun T' h' => ⟨h'.1, aux_lem_3956.2 fun f => ?_⟩).trans (aux_le_lem_2017 inf_le_right T)) _)
  have c := aux_sym_5555.le h'
  have d := aux_lem_3956.1 (sub_mem c.2.2 ((l.fld_1691 _ _).2.2 _ h).1.2.2) f
  rw [aux_eq_lem_13227 l.aux_sym_8447 _ T' c.1, aux_eq_lem_13227 l.aux_sym_8447 _ T h, aux_eq_lem_1984, sub_self, aux_eq_lem_6203 _ f.map_zero,
    Matrix.map_zero _ f.map_zero] at d
  obtain ⟨_, B, ⟨x1, A, C, rfl, -, aux_sym_9616⟩, e⟩ := key _ d
  obtain ⟨e1, rfl⟩ := aux_eq_lem_10105 e
  obtain ⟨-, rfl⟩ := aux_eq_lem_10105 (aux_eq_zero_lem_1452.trans e1)
  rw [sub_zero] at aux_sym_9616
  exact ⟨aux_sym_9616, x1⟩

theorem aux_lem_6572 (l : aux_sym_3875) : AuxStruct134 := by
  intro g r j 𝔩 τ₀ p n h
  induction j with
  | zero => exact (aux_le_lem_9829 _ _).trans (by simp)
  | succ j ih =>
    rcases j with _ | j
    · exact (aux_le_lem_9829 _ _).trans (by simp)
    have a := (l.fld_256 _ _ _ _ n).2.1 _ (h (Fin.last j).castSucc)
    have := aux_lem_19579 l (aux_mem_lem_1202 j (Fin.init (Fin.init p)) fun _ => (h _).1) a.1 (a.2.1.ge (h (Fin.last (j + 1))))
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    exact this.trans (Nat.add_le_add_right (ih (Fin.init p) fun _ => h _) _)

end aux_sym_2832.aux_sym_604
