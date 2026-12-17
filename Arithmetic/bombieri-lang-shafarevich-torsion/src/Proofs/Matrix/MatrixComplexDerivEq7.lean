import Proofs.Matrix.MatrixComplexDerivEq8
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace aux_sym_7646.aux_sym_8701.aux_sym_4884
variable {n r : ℕ}

theorem aux_decl_204 {θ : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, ContDiffAt ℝ ∞ (θ i) (aux_decl_365 z i)) (i i' : Fin r) (j k : Fin n) (a : ℂ) :
    fderiv ℝ (fun z => aux_sym_7426 θ z (finProdFinEquiv (i, j))) z (Pi.single (finProdFinEquiv (i', k)) a) =
      if i = i' then fderiv ℝ (fun z => θ i z j) (aux_decl_365 z i) (Pi.single k a) else 0 := by
  have e : (fun z => aux_sym_7426 θ z (finProdFinEquiv (i, j))) = (fun z => θ i z j) ∘ aux_sym_1102 ℝ i :=
    funext fun z => congrFun (aux_eq_lem_333 (fun i => θ i (aux_decl_365 z i)) i) j
  have q : DifferentiableAt ℝ (fun z => θ i z j) (aux_sym_1102 ℝ i z) := differentiableAt_pi.1 ((h i).differentiableAt (by simp)) j
  rw [e, (q.hasFDerivAt.comp z (aux_sym_1102 ℝ i).hasFDerivAt).fderiv]
  show fderiv ℝ (fun z => θ i z j) (aux_decl_365 z i) (aux_decl_365 (Pi.single _ a) i) = _
  rw [eq_of_complex_lem_752]
  by_cases t : i = i' <;> simp [t]

@[reducible] def aux_sym_13 (r : ℕ) (X : AuxNs6851 n) : ChartedSpace (E (r * n)) (Fin r → X.M) where
  atlas := Set.range fun y : Fin r → X.M => mk (.refl _) fun i => chartAt (E n) (y i)
  chartAt y := mk (.refl _) fun i => chartAt (E n) (y i)
  mem_chart_source y := (aux_lem_32716 _ _).aux_sym_208.2 fun i => mem_chart_source _ (y i)
  chart_mem_atlas y := ⟨y, rfl⟩

theorem aux_sym_3103 (X : AuxNs6851 n) {Y : Type} [TopologicalSpace Y] {π : Y ≃ₜ (Fin r → X.M)} [ChartedSpace (E (r * n)) Y]
    (aux_sym_6106 : ∀ y, aux_sym_5976 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)) (y : Y) :
    ∃ c θ, complexDerivDef_28 c ∧ y ∈ c.source ∧ complexEventuallyNhdsDef_26 (auxDef_9352 (fun y => aux_sym_2926 fun i => X.g (π y i)) c) θ (c y) := by
  choose c θ hc hm hp using fun i => X.aux_sym_3103 (π y i)
  have h := aux_lem_32716 π c
  refine ⟨mk π c, aux_sym_7426 θ, aux_sym_5811 aux_sym_6106 h hc, h.aux_sym_208.2 hm, (h.ev (h.aux_sym_208.2 hm) hp).mono ?_⟩
  rintro _ ⟨x, hx, rfl, q⟩
  have e : auxDef_9352 (fun y => aux_sym_2926 fun i => X.g (π y i)) (mk π c) (mk π c x) = aux_sym_2926 fun i => auxDef_9352 X.g (c i) (c i (π x i)) := by
    unfold auxDef_9352
    rw [(aux_eq_lem_12503 aux_sym_6106 h hc hx).1, (mk π c).left_inv hx, aux_eq_lem_785]
    exact congrArg aux_sym_2926 (funext fun i => by rw [(c i).left_inv (h.aux_sym_208.1 hx i)])
  rw [e]
  simp only [← h.at hx] at q ⊢
  refine ⟨aux_lem_16189 fun i => (q i).1, fun a b => ?_⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨i', k⟩, rfl⟩ := finProdFinEquiv.surjective b
  simp only [aux_decl_11, aux_sym_874, aux_decl_204 fun i => (q i).1, aux_eq_lem_14455]
  by_cases t : i = i'
  · subst t
    simp only [if_true]
    exact (q i).2 j k
  · simp [t, Ne.symm t]

theorem aux_sym_6106 (r : ℕ) (X : AuxNs6851 n) (y : Fin r → X.M) :
    aux_sym_5976 (.refl _) (fun i => chartAt (E n) (Homeomorph.refl (Fin r → X.M) y i)) (@chartAt (E (r * n)) _ _ _ (aux_sym_13 r X) y) :=
  aux_lem_32716 (.refl _) fun i => chartAt (E n) (y i)

def aux_sym_9569 (r : ℕ) (X : AuxNs6851 n) : AuxNs6851 (r * n) :=
  letI := aux_sym_13 r X
  { M := Fin r → X.M
    ch := aux_sym_13 r X
    aux_sym_5811 := fun y => aux_sym_5811 (π := .refl _) (aux_sym_6106 r X) (aux_sym_6106 r X y) fun i => X.aux_sym_5811 (y i)
    g := fun y => aux_sym_2926 fun i => X.g (Homeomorph.refl (Fin r → X.M) y i)
    pos := fun _ => aux_lem_31683 fun _ => X.pos _
    aux_sym_3103 := aux_sym_3103 X (π := .refl _) (aux_sym_6106 r X) }
end aux_sym_7646.aux_sym_8701.aux_sym_4884

namespace aux_sym_7646.aux_sym_8701
theorem aux_lem_10309 : AuxStruct12 → auxDef_1661 := fun _ _ r X =>
  ⟨aux_sym_4884.aux_sym_9569 r X, .refl (Fin r → X.M), fun y => ⟨(aux_sym_4884.aux_sym_6106 r X y).1, (aux_sym_4884.aux_sym_6106 r X y).2⟩, fun y w => aux_sym_4884.sum_eq_lem_682 (fun i => X.g (y i)) w⟩
end aux_sym_7646.aux_sym_8701
