module

public import Proofs.Matrix.MatrixTendstoEventually14
public import Proofs.Matrix.MatrixTendstoFilterEq

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs113

variable {F F' : Flat} {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)}

theorem aux_eq_lem_15105 (x : aux_sym_1917 auxDef_9505) : aux_decl_870 x 0 = aux_sym_1917.aux_sym_256 := if_pos le_rfl

theorem eq_of_finset_lem_222 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) : aux_sym_9948 I x ^ 2 = aux_sym_1917.aux_sym_4755 I x x :=
  Real.sq_sqrt (aux_sym_4642 I x)

theorem of_exp_lem_25 (h : AuxNs2945 F r) (hx : AuxNs2717 I x)
    (one : ∀ y ≥ (0 : ℝ), r.aux_sym_62 ⟨aux_sym_1917.aux_sym_256, 0⟩ ⟨aux_decl_870 x y, 0⟩ = Real.exp (y ^ 2 * aux_sym_9948 I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.aux_sym_322 (fun _ : Unit => ⟨aux_sym_1917.aux_sym_256, 0⟩)
      (fun o : Bool => if o then ⟨aux_decl_870 x y, β⟩ else ⟨aux_sym_1917.aux_sym_256, 0⟩) = auxDef_10958 (y * aux_sym_9948 I x) β 0) :
    TendstoNhdsExpStruct F I x := by
  refine ⟨fun y hy => ?_, fun y hy β => ?_⟩
  · rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨aux_sym_1917.aux_sym_256, 0⟩) (fun _ : Unit => ⟨aux_decl_870 x y, 0⟩) 1
      (fun _ => of_finset_lem_146 I) fun _ => hx.aux_decl_870 y).congr fun j => ?_
    simp only [neg_zero, aux_lem_32589, aux_eq_lem_8255]
    exact aux_eq_lem_4100 one_pos aux_lem_11482 (aux_lem_25646 _)
  · rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨aux_sym_1917.aux_sym_256, 0⟩)
      (fun o : Bool => if o then ⟨aux_decl_870 x y, β⟩ else ⟨aux_sym_1917.aux_sym_256, 0⟩) (fun _ _ => 1)
      (fun _ => of_finset_lem_146 I) fun o => by cases o; exacts [of_finset_lem_146 I, hx.aux_decl_870 y]).congr
      fun j => eq_of_matrix_lem_440 one_pos
        (fun _ => by simpa [aux_lem_32589, aux_sym_340.AuxNs5089] using aux_lem_11482) (fun o => ?_) _
    cases o
    · simpa [aux_lem_32589, aux_sym_340.AuxNs5089] using aux_lem_11482
    · exact aux_lem_25646 _

theorem aux_lem_5036 (h0 : AuxNs2687 r) (hx : AuxNs2717 I x) :
    AuxNs1711 r (fun _ : Bool => aux_decl_870 x) (fun _ : Bool => aux_decl_870 x) fun _ _ => aux_sym_1917.aux_sym_4755 I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.of_finset_lem_24

theorem aux_lem_32738 (h : AuxNs2945 F r) (h0 : AuxNs2687 r) (hx : AuxNs2717 I x) : TendstoNhdsExpStruct F I x :=
  have e := aux_lem_5036 h0 hx
  have z : ∀ _ : Bool, aux_decl_870 x 0 = aux_sym_1917.aux_sym_256 := fun _ => aux_eq_lem_15105 x
  of_exp_lem_25 h hx (fun y hy => by rw [e.aux_eq_lem_117 z z true hy, eq_of_finset_lem_222]; simp)
    fun y hy β => e.aux_lem_22118 z z true hy β 0

theorem aux_lem_20191 (hm : AuxNs563 F F') (h : AuxNs2945 F r) (h0 : AuxNs2687 r) (hx : AuxNs2717 I x) :
    TendstoNhdsExpStruct F' I x :=
  have e := aux_lem_5036 h0 hx
  have z : ∀ _ : Bool, aux_decl_870 x 0 = aux_sym_1917.aux_sym_256 := fun _ => aux_eq_lem_15105 x
  of_exp_lem_25 (h.aux_sym_159 hm) hx
    (fun y hy => by rw [aux_eq_lem_6814, e.exp_eq_lem_105 z z true hy, eq_of_finset_lem_222]; simp)
    fun y hy β => Eq.trans (congrArg NNReal.toReal <| (r.matrix_eq_lem_252 _ _ _).trans <| by
      congr 1 <;> funext o <;> cases o <;> first | rfl | simp [Tag.aux_sym_191])
      (e.aux_lem_30087 z z true hy β 0)

theorem aux_le_lem_4168 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : auxDef_1027 σ b ≤ 1 - auxDef_1027 σ (-b) := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hS : MeasurableSet {z : ℝ | -b ≤ σ * z} :=
    measurableSet_le measurable_const (measurable_const.mul measurable_id)
  have h1 : (gaussianReal 0 1).real {-b / σ} = 0 := by simp [Measure.real]
  unfold auxDef_1027
  conv_lhs => rw [← hm]
  rw [map_measureReal_apply (f := fun x : ℝ => -x) (by fun_prop)
    (measurableSet_le measurable_const (by fun_prop) : MeasurableSet {z : ℝ | b ≤ σ * z}),
    ← probReal_compl_eq_one_sub hS]
  refine (measureReal_mono (s₂ := {z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) fun z hz => ?_).trans
    ((measureReal_union_le _ _).trans (by rw [h1, add_zero]))
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff,
    Set.mem_singleton_iff, not_le, mul_neg] at hz ⊢
  rcases (show σ * z ≤ -b by linarith).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ((eq_div_iff hσ.ne').2 (by rw [mul_comm]; exact h))

end aux_sym_4249.AuxNs65.AuxNs113
