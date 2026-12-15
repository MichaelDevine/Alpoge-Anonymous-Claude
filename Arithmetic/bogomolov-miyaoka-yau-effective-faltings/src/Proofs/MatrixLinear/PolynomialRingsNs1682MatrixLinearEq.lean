import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace MatrixLinearNs1730

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def ev {p : ℕ} (D : Fin p → Derivation L K K) : Module.Dual K (⋀[K]^p Ω[K⁄L]) :=
  exteriorPower.alternatingMapToDual K Ω[K⁄L] p fun a => (D a).liftKaehlerDifferential

lemma matrix_linear_eq_lem_5000 {p : ℕ} (D : Fin p → Derivation L K K) (y : Fin p → K) :
    ev D (Arithmetic2.V.SchemeSetting.wedgeD L p y) = mvpolyPolyMvpolyDef D y := by
  rw [ev, Arithmetic2.V.SchemeSetting.wedgeD, exteriorPower.alternatingMapToDual_apply_ιMulti, mvpolyPolyMvpolyDef,
    ← Matrix.det_transpose]
  congr 1
  ext i j
  simp

lemma sum_eq_lem_2294 {t p : ℕ} (D : Fin p → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) :
    ev D (sum_eq_lem_32 L c y) = ∑ a, c a * mvpolyPolyMvpolyDef D (y a) := by
  simp [sum_eq_lem_32, map_sum, map_smul, matrix_linear_eq_lem_5000]

lemma sum_exists_lem_64 {p : ℕ} (ω : ⋀[K]^p Ω[K⁄L]) :
    ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K), ω = sum_eq_lem_32 L c y := by
  have h_mem_hyp_2074 := exteriorPower.ιMulti_span_of_span (R := K) (n := p)
    (hs := KaehlerDifferential.span_range_derivation L K)
  have hω : ω ∈ Submodule.span K (exteriorPower.ιMulti K p ''
      {a | Set.range a ⊆ Set.range (KaehlerDifferential.D L K)}) := by
    rw [h_mem_hyp_2074]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    choose y hy using fun i => ha ⟨i, rfl⟩
    have : a = fun i => KaehlerDifferential.D L K (y i) := funext fun i => (hy i).symm
    subst this
    exact ⟨1, fun _ => 1, fun _ => y, by simp [sum_eq_lem_32, Arithmetic2.V.SchemeSetting.wedgeD]⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp [sum_eq_lem_32]⟩
  | add x w _ _ hx hw =>
    obtain ⟨t, c, y, rfl⟩ := hx
    obtain ⟨t', c', y', rfl⟩ := hw
    refine ⟨t + t', Fin.append c c', Fin.append y y', ?_⟩
    simp [sum_eq_lem_32, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  | smul r x _ hx =>
    obtain ⟨t, c, y, rfl⟩ := hx
    exact ⟨t, fun a => r * c a, y, by simp [sum_eq_lem_32, Finset.smul_sum, mul_smul]⟩

def finrankDef {n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : TorusFourierNs6 D z) :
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

lemma matrix_linear_eq_lem_6058 {n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : TorusFourierNs6 D z)
    (w : K) (k : Fin n) : (finrankDef h).repr (KaehlerDifferential.D L K w) k = D k w := by
  have e : KaehlerDifferential.D L K w = ∑ i, D i w • finrankDef h i := by
    rw [h.2 w]; simp [finrankDef]
  rw [e, Module.Basis.repr_sum_self]

lemma coeff_eq_of_nat_deg_lem_62 {t p n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : TorusFourierNs6 D z)
    (c : Fin t → K) (y : Fin t → Fin p → K) (s : Set.powersetCard (Fin n) p) :
    ((finrankDef h).exteriorPower p).repr (sum_eq_lem_32 L c y) s =
      ∑ a, c a * mvpolyPolyMvpolyDef (D ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)) (y a) := by
  rw [exteriorPower.basis_repr_apply]
  simp only [sum_eq_lem_32, map_sum, map_smul, smul_eq_mul, Arithmetic2.V.SchemeSetting.wedgeD,
    exteriorPower.ιMultiDual_apply_ιMulti, Module.Basis.coord_apply, matrix_linear_eq_lem_6058, mvpolyPolyMvpolyDef]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.det_transpose]
  rfl

end MatrixLinearNs1730

theorem MatrixLinearNs1730 : MvpolyPolyStruct206 := by
  intro L K _ _ _ _ p
  refine ⟨fun ω => MatrixLinearNs1730.sum_exists_lem_64 ω,
    fun t t' c y c' y' => ⟨fun hf D => ?_, fun n D z h matrix_eq_zero_lem_168 => ?_⟩⟩
  · have := congrArg (MatrixLinearNs1730.ev D) hf
    simpa [MatrixLinearNs1730.sum_eq_lem_2294] using this
  · refine ((MatrixLinearNs1730.finrankDef h).exteriorPower p).ext_elem_iff.mpr fun s => ?_
    rw [MatrixLinearNs1730.coeff_eq_of_nat_deg_lem_62, MatrixLinearNs1730.coeff_eq_of_nat_deg_lem_62]
    exact matrix_eq_zero_lem_168 _ (Set.powersetCard.ofFinEmbEquiv.symm s).injective

end Arithmetic2.PolynomialRingsNs1682
