module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceMem8
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLt
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq12
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq15

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {hT : AuxStruct81} {s : AuxNs1294} {d : ℕ} {Ω : Type}

theorem AuxNs1083.aux_lem_28477 (V : AuxNs1083 hT s d Ω) {b : AuxNs1848 s V.AuxNs109}
    (hb : ∀ o, (V.C o).AuxNs1843 (V.f o) (b.ringHomDef_94 (V.aux_sym_42 o))) (A B : s.σ.Γ)
    (hAB : ∀ o, ∃ l ∉ (V.X o).S, (V.C o).pair l = (A, B)) :
    ∃ P : AuxNs484 V.AuxNs109, ∀ o, (P.ringHomDef_94 (V.aux_sym_42 o)).AuxNs5487 (b.ringHomDef_94 (V.aux_sym_42 o)) A B s.auxDef_6500 ∧
      ∀ l ∉ (V.X o).S, (V.C o).pair l = (A, B) → FinitePlace.mk l (V.aux_sym_42 o b.U) ≤ 1 →
        ∀ z ∈ (P.ringHomDef_94 (V.aux_sym_42 o)).aux_sym_69 (b.ringHomDef_94 (V.aux_sym_42 o)) A s.auxDef_6500, FinitePlace.mk l z ≤ 1 := by
  have key : ∀ o, AuxNs5820 (s.σ.auxDef_1669 * s.σ.auxDef_1669) ((V.C o).aux_sym_8730 A B) ∧
      IsCoprime ((V.C o).aux_sym_8730 A B) ((V.C o).aux_sym_8326 A) := by
    intro o
    obtain ⟨l, hl, hp⟩ := hAB o
    have h := (V.C o).aux_lem_14495 (V.admissible o) hl
    rw [hp] at h
    obtain ⟨m, n, -, hmn, hm, hn⟩ := h.coprime
    refine ⟨h.monic, ?_⟩
    rw [← Polynomial.isCoprime_map (algebraMap (V.X o).F (V.X o).aux_sym_354), ← hm, ← hn]
    obtain ⟨u, v, huv⟩ := hmn
    exact ⟨u.map _, v.map _, by rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huv,
      Polynomial.map_one]⟩
  obtain ⟨P, hP⟩ := V.aux_exists_lem_190 A B (fun o => (key o).1) (fun o => (key o).2)
  refine ⟨P, fun o => ⟨AuxNs3311.AuxNs3973.aux_sym_4513 (hP o) (hb o) (key o).1, fun l hl hp hU z hz => ?_⟩⟩
  have hf : ∀ i, V.f o i ∈ (V.X o).aux_decl_422 l hl i.1.1 := fun i => by
    rw [← (V.C o).aux_eq_lem_15319 (V.admissible o) hl hT]
    exact AuxNs6782.aux_iff_lem_59.1 ((V.reduced o i.1).mem i.2) l
  have hcan : (V.C o).AuxNs3973 ((V.C o).pair l).1 ((V.C o).pair l).2 (P.ringHomDef_94 (V.aux_sym_42 o)) := by
    rw [hp]
    exact hP o
  have hle := AuxNs3311.AuxNs3973.aux_lem_507 (V.admissible o) hl hcan (hb o) hf hU
  rw [hp] at hle
  exact hle z hz

end aux_sym_5167.aux_sym_3096
