module

public import Proofs.Matrix.MatrixTendstoEventually6
public import Proofs.Matrix.MatrixTendstoEventuallyEq

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs113

variable {F F' : Flat} {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)}

theorem aux_eq_lem_15105 (x : aux_sym_1917 auxDef_9505) : aux_decl_870 x 0 = aux_sym_1917.aux_sym_256 := ite_eq_left le_rfl

theorem eq_of_finset_lem_222 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) : aux_sym_9948 I x ^ 2 = aux_sym_1917.aux_sym_4755 I x x :=
  Real.sq_sqrt (aux_sym_4642 I x)

theorem of_exp_lem_25 (h : AuxNs2945 F r) (hx : AuxNs2717 I x)
    (one : ∀ y ≥ (0 : ℝ), r.aux_sym_62 ⟨aux_sym_1917.aux_sym_256, 0⟩ ⟨aux_decl_870 x y, 0⟩ = Real.exp (y ^ 2 * aux_sym_9948 I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.aux_sym_322 (fun _ : Unit => ⟨aux_sym_1917.aux_sym_256, 0⟩)
      (fun o : Bool => if o then ⟨aux_decl_870 x y, β⟩ else ⟨aux_sym_1917.aux_sym_256, 0⟩) = auxDef_10958 (y * aux_sym_9948 I x) β 0) :
    TendstoNhdsExpStruct F I x where
  one y hy := by
    rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨aux_sym_1917.aux_sym_256, 0⟩) (fun _ : Unit => ⟨aux_decl_870 x y, 0⟩) 1 (fun _ => of_finset_lem_146 I)
      fun _ => hx.aux_decl_870 y).congr fun j => ?_
    simp only [neg_zero, aux_lem_32589]
    rw [aux_eq_lem_8255]
    exact aux_eq_lem_4100 one_pos aux_lem_11482 (aux_lem_25646 _)
  two y hy β := by
    rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨aux_sym_1917.aux_sym_256, 0⟩) (fun o : Bool => if o then ⟨aux_decl_870 x y, β⟩ else ⟨aux_sym_1917.aux_sym_256, 0⟩)
      (fun _ _ => 1) (fun _ => of_finset_lem_146 I) fun o => ?_).congr fun j => eq_of_matrix_lem_440 one_pos (fun _ => ?_)
        (fun o => ?_) _
    · cases o
      exacts [of_finset_lem_146 I, hx.aux_decl_870 y]
    · rw [neg_zero, aux_lem_32589]
      exact aux_lem_11482
    · cases o
      · change ((aux_sym_10296 I j aux_sym_1917.aux_sym_256).up 0).AuxNs5089
        rw [aux_lem_32589]
        exact aux_lem_11482
      · exact aux_lem_25646 _

theorem aux_lem_5036 (h0 : AuxNs2687 r) (hx : AuxNs2717 I x) :
    AuxNs1711 r (fun _ : Bool => aux_decl_870 x) (fun _ : Bool => aux_decl_870 x) fun _ _ => aux_sym_1917.aux_sym_4755 I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.of_finset_lem_24

theorem aux_lem_32738 (h : AuxNs2945 F r) (h0 : AuxNs2687 r) (hx : AuxNs2717 I x) : TendstoNhdsExpStruct F I x := by
  have hf := aux_lem_5036 h0 hx
  refine of_exp_lem_25 h hx (fun y hy => ?_) fun y hy β => ?_
  · rw [hf.aux_eq_lem_117 (fun _ => aux_eq_lem_15105 x) (fun _ => aux_eq_lem_15105 x) true hy, eq_of_finset_lem_222, sub_zero, zero_add]
  · exact hf.aux_lem_22118 (fun _ => aux_eq_lem_15105 x) (fun _ => aux_eq_lem_15105 x) true hy β 0

theorem aux_lem_20191 (hm : AuxNs563 F F') (h : AuxNs2945 F r) (h0 : AuxNs2687 r) (hx : AuxNs2717 I x) : TendstoNhdsExpStruct F' I x := by
  have hf := aux_lem_5036 h0 hx
  refine of_exp_lem_25 (h.aux_sym_159 hm) hx (fun y hy => ?_) fun y hy β => ?_
  · rw [aux_eq_lem_6814, hf.exp_eq_lem_105 (fun _ => aux_eq_lem_15105 x) (fun _ => aux_eq_lem_15105 x) true hy, eq_of_finset_lem_222, sub_zero, zero_add]
  · refine Eq.trans ?_ (hf.aux_lem_30087 (fun _ => aux_eq_lem_15105 x) (fun _ => aux_eq_lem_15105 x) true hy β 0)
    refine congrArg NNReal.toReal ((r.matrix_eq_lem_252 _ _ _).trans ?_)
    congr 1
    · funext o
      cases o <;> rfl
    · funext _
      simp [Tag.aux_sym_191]

theorem aux_le_lem_4168 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : auxDef_1027 σ b ≤ 1 - auxDef_1027 σ (-b) := by
  have hmeas : MeasurableSet {z : ℝ | -b ≤ σ * z} := measurableSet_le measurable_const (by fun_prop)
  have hneg : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hsym : auxDef_1027 σ b = (gaussianReal 0 1).real {z | σ * z ≤ -b} := by
    rw [← hneg, map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const), auxDef_1027]
    congr 1
    ext z
    simp
  have hsub : {z | σ * z ≤ -b} ⊆ {z | -b ≤ σ * z}ᶜ ∪ {-b / σ} := fun z hz => by
    by_cases h : -b ≤ σ * z
    · exact Or.inr (eq_div_of_mul_eq hσ.ne' (by rw [mul_comm]; exact le_antisymm hz h))
    · exact Or.inl h
  have hatom : (gaussianReal 0 1).real {-b / σ} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [Measure.real, measure_singleton, ENNReal.toReal_zero]
  calc auxDef_1027 σ b ≤ (gaussianReal 0 1).real ({z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) := hsym ▸ measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real {z | -b ≤ σ * z}ᶜ + (gaussianReal 0 1).real {-b / σ} := measureReal_union_le _ _
    _ = 1 - auxDef_1027 σ (-b) := by rw [probReal_compl_eq_one_sub hmeas, hatom, add_zero, auxDef_1027]

end aux_sym_4249.AuxNs65.AuxNs113
