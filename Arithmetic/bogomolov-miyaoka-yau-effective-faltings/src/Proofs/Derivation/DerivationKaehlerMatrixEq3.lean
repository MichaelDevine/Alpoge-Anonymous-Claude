import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs4293

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def ev {p : ℕ} (D : Fin p → Derivation L K K) : Module.Dual K (⋀[K]^p Ω[K⁄L]) :=
  exteriorPower.alternatingMapToDual K Ω[K⁄L] p fun a => (D a).liftKaehlerDifferential

lemma eq_of_derivation_lem_255 {p : ℕ} (D : Fin p → Derivation L K K) (y : Fin p → K) :
    ev D (aux_sym_5167.V.aux_sym_956.wedgeD_2 L p y) = aux_sym_14 D y := by
  rw [ev, aux_sym_5167.V.aux_sym_956.wedgeD_2, exteriorPower.alternatingMapToDual_apply_ιMulti, aux_sym_14,
    ← Matrix.det_transpose]
  congr 1
  ext i j
  simp

lemma sum_eq_of_derivation_lem_30 {t p : ℕ} (D : Fin p → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) :
    ev D (aux_sym_198 L c y) = ∑ a, c a * aux_sym_14 D (y a) := by
  simp [aux_sym_198, map_sum, map_smul, eq_of_derivation_lem_255]

lemma aux_sym_3218 {p : ℕ} (ω : ⋀[K]^p Ω[K⁄L]) :
    ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K), ω = aux_sym_198 L c y := by
  have h_step_26873 := exteriorPower.ιMulti_span_of_span (R := K) (n := p)
    (hs := KaehlerDifferential.span_range_derivation L K)
  have hω : ω ∈ Submodule.span K (exteriorPower.ιMulti K p ''
      {a | Set.range a ⊆ Set.range (KaehlerDifferential.D L K)}) := by
    rw [h_step_26873]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    choose y hy using fun i => ha ⟨i, rfl⟩
    have : a = fun i => KaehlerDifferential.D L K (y i) := funext fun i => (hy i).symm
    subst this
    exact ⟨1, fun _ => 1, fun _ => y, by simp [aux_sym_198, aux_sym_5167.V.aux_sym_956.wedgeD_2]⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp [aux_sym_198]⟩
  | add x w _ _ hx hw =>
    obtain ⟨t, c, y, rfl⟩ := hx
    obtain ⟨t', c', y', rfl⟩ := hw
    refine ⟨t + t', Fin.append c c', Fin.append y y', ?_⟩
    simp [aux_sym_198, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  | smul r x _ hx =>
    obtain ⟨t, c, y, rfl⟩ := hx
    exact ⟨t, fun a => r * c a, y, by simp [aux_sym_198, Finset.smul_sum, mul_smul]⟩

def aux_decl_147 {n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : AuxNs1177 D z) :
    Module.Basis (Fin n) K Ω[K⁄L] :=
  Module.Basis.mk (v := fun i => KaehlerDifferential.D L K (z i))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have := congrArg (D k).liftKaehlerDifferential hg
      simpa [map_sum, h.1] using this)
    (by
      refine le_trans (le_of_eq (KaehlerDifferential.span_range_derivation L K).symm) ?_
      rw [Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      rw [h.2 w]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

lemma kaehler_eq_of_derivation_lem_2 {n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : AuxNs1177 D z)
    (w : K) (k : Fin n) : (aux_decl_147 h).repr (KaehlerDifferential.D L K w) k = D k w := by
  have e : KaehlerDifferential.D L K w = ∑ i, D i w • aux_decl_147 h i := by
    rw [h.2 w]; simp [aux_decl_147]
  rw [e, Module.Basis.repr_sum_self]

lemma aux_lem_31750 {t p n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : AuxNs1177 D z)
    (c : Fin t → K) (y : Fin t → Fin p → K) (s : Set.powersetCard (Fin n) p) :
    ((aux_decl_147 h).exteriorPower p).repr (aux_sym_198 L c y) s =
      ∑ a, c a * aux_sym_14 (D ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)) (y a) := by
  rw [exteriorPower.basis_repr_apply]
  simp only [aux_sym_198, map_sum, map_smul, smul_eq_mul, aux_sym_5167.V.aux_sym_956.wedgeD_2,
    exteriorPower.ιMultiDual_apply_ιMulti, Module.Basis.coord_apply, kaehler_eq_of_derivation_lem_2, aux_sym_14]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.det_transpose]
  rfl

end AuxNs4293

theorem AuxNs4293 : derivationSumDef_9 := by
  intro L K _ _ _ _ p
  refine ⟨fun ω => AuxNs4293.aux_sym_3218 ω,
    fun t t' c y c' y' => ⟨fun hf D => ?_, fun n D z h aux_sym_5952 => ?_⟩⟩
  · have := congrArg (AuxNs4293.ev D) hf
    simpa [AuxNs4293.sum_eq_of_derivation_lem_30] using this
  · refine ((AuxNs4293.aux_decl_147 h).exteriorPower p).ext_elem_iff.mpr fun s => ?_
    rw [AuxNs4293.aux_lem_31750, AuxNs4293.aux_lem_31750]
    exact aux_sym_5952 _ (Set.powersetCard.ofFinEmbEquiv.symm s).injective

end aux_sym_5167.AuxNs4944
