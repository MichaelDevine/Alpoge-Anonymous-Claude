import Proofs.MvPolynomial.MvpolyMatrixDet30

noncomputable section

open Matrix Topology aux_sym_4033 Filter MeasureTheory

namespace aux_sym_7646.aux_sym_8701.AuxNs6787

variable {n N k : ℕ} {J ι : Type} [Fintype ι] [DecidableEq ι]

def aux_sym_2220 (k : ℕ) (φ : ι ≃ Fin n) : E k × (ι → ℂ) →L[ℂ] E n × E k := LinearMap.toContinuousLinearMap
  { toFun := fun q => (q.2 ∘ φ.symm, q.1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

omit [DecidableEq ι] in
theorem aux_injective_lem_341 (φ : ι ≃ Fin n) : Function.Injective (aux_sym_2220 k φ) := fun a b h =>
  Prod.ext (congrArg Prod.snd h) (funext fun i => by simpa using congrFun (show a.2 ∘ φ.symm = b.2 ∘ φ.symm from congrArg Prod.fst h) (φ i))

theorem complex_deriv_eq_lem_28 (φ : ι ≃ Fin n) (Q : E n × E k → E N) (y : E k) (z : ι → ℂ) (h : DifferentiableAt ℂ Q (z ∘ φ.symm, y)) (a : ι) :
    fderiv ℂ (Q ∘ aux_sym_2220 k φ) (y, z) (0, Pi.single a 1) = aux_decl_36 (fun w => Q (w, y)) (z ∘ φ.symm) (φ a) := by
  have e : (Pi.single a (1 : ℂ) : ι → ℂ) ∘ φ.symm = Pi.single (φ a) 1 := by
    ext i
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  rw [(HasFDerivAt.comp (y, z) (f := aux_sym_2220 k φ) h.hasFDerivAt (aux_sym_2220 k φ).hasFDerivAt).fderiv, aux_decl_36, ← e]
  exact (DFunLike.congr_fun (HasFDerivAt.comp (z ∘ φ.symm) (f := fun w => (w, y)) h.hasFDerivAt (hasFDerivAt_prodMk_left _ y)).fderiv (Pi.single a 1 ∘ φ.symm)).symm

omit [DecidableEq ι] in
theorem integral_complex_eq_of_ennreal_lem (φ : ι ≃ Fin n) (B : Set (E n)) (f : E n → ENNReal) : ∫⁻ w in B, f w = ∫⁻ z in {z : ι → ℂ | z ∘ φ.symm ∈ B}, f (z ∘ φ.symm) :=
  ((volume_preserving_arrowCongr' φ (MeasurableEquiv.refl ℂ) (MeasurePreserving.id _)).setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _) f B).symm

theorem aux_sym_7565 (gc : continuousDef_27) {d : ℕ} {G : E k → J → aux_sym_7951 N} {Ω D O l L} {Q : E n × E k → E N} (g : AuxNs1349 G Ω D O l L Q) {t : E k} {Z : AuxNs6851 n} {ε : Z.M → aux_sym_5046 N}
    (pj : AuxNs244 d (G t) Z ε) {B : Set (E n)} (hB : ∀ w ∈ B, (w, t) ∈ D ×ˢ O) (ne : B.Nonempty) : ∃ c : AuxStruct121 n Z.M, complexDerivDef_28 c ∧
      {x | ∃ w ∈ B, ε x = aux_sym_3763 (Q (w, t))} = c.source ∩ c ⁻¹' B ∧ ∀ x ∈ c.source, aux_sym_5591 (G t) ε c (fun w => Q (w, t)) x := by
  obtain ⟨w, hw⟩ := ne
  obtain ⟨A, -, f, -, h⟩ := gc n N k d J G Ω D O l L Q g ⟨w, (hB w hw).1⟩
  obtain ⟨c, c1, -, c2⟩ := h t (hB w hw).2 pj.form Z.M ε pj.lines
  refine ⟨c, (pj.aux_sym_5811 c).2 fun x hx => ⟨_, (c2 x hx).2.2⟩, Set.Subset.antisymm ?_ fun x hx => ⟨_, hx.2, (c2 x hx.1).2.1⟩, fun x hx => (c2 x hx).2.2⟩
  rintro x ⟨w, hw, e⟩
  have m : w ∈ c.target := c1 ▸ (hB w hw).1
  have := (c2 _ (c.map_target m)).2.1
  rw [c.right_inv m, ← e] at this
  obtain rfl := pj.lines.1.injective this
  exact ⟨c.map_target m, by rwa [Set.mem_preimage, c.right_inv m]⟩

end aux_sym_7646.aux_sym_8701.AuxNs6787
