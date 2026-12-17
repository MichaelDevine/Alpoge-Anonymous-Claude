module
public import Proofs.Galois.GaloisNumberFieldMatrixDefs2
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

namespace NumberFieldMatrixNs8

theorem matrix_eq_lem_312 {R : Type} [CommRing R] {M : AuxStruct26 R} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] (t : Matrix κ ι R) (u : Matrix κ' ι' R) (A : M.Sub ι) (B : M.Sub ι') :
    (A.aux_sym_6126 B).map (Matrix.fromBlocks t 0 0 u) = (A.map t).aux_sym_6126 (B.map u) := by
  ext y
  simp only [AuxStruct26.Sub.aux_sym_206, AuxStruct26.Sub.aux_iff_lem_1132]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨⟨_, hx1, ?_⟩, ⟨_, hx2, ?_⟩⟩
    · funext k
      rw [aux_sym_5362]
      simp only [Sum.elim_inl, aux_sym_2933, Pi.add_apply, Pi.zero_apply, add_zero]
    · funext k
      rw [aux_sym_5362]
      simp only [Sum.elim_inr, aux_sym_2933, Pi.add_apply, Pi.zero_apply, zero_add]
  · rintro ⟨⟨a, ha, hay⟩, ⟨c, hc, h_step_52055⟩⟩
    refine ⟨Sum.elim a c, ⟨ha, hc⟩, ?_⟩
    funext k
    cases k with
    | inl k =>
      rw [aux_sym_5362]
      simp only [Sum.elim_inl, aux_sym_2933, Pi.add_apply, Pi.zero_apply, add_zero]
      exact congrFun hay k
    | inr k =>
      rw [aux_sym_5362]
      simp only [Sum.elim_inr, aux_sym_2933, Pi.add_apply, Pi.zero_apply, zero_add]
      exact congrFun h_step_52055 k

theorem aux_sym_4279 (K : Type) [CommRing K] {κ ι : Type} (f : κ → ι) : aux_sym_9362 K (aux_sym_10991 ℤ f) = aux_sym_10991 K f := by
  ext k i
  simp only [aux_sym_9362, aux_sym_10991, Matrix.map_apply]
  split_ifs <;> simp

theorem aux_eq_lem_5336 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) {κ ι : Type} (f : κ → ι) : aux_decl_305 b (aux_sym_10991 L f) = aux_sym_10991 ℚ (Prod.map f id) := by
  ext p q
  simp only [aux_decl_305, aux_sym_10991]
  by_cases h1 : q.1 = f p.1 <;> by_cases h2 : q.2 = p.2 <;>
    simp [h1, h2, Prod.ext_iff, Finsupp.single_apply]

theorem aux_eq_lem_13249 (A : aux_sym_279) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (f : κ ≃ ι) (Z : A.M.Sub ι) :
    A.red P (Z.map (aux_sym_10991 ℚ f)) = (A.red P Z).map (aux_sym_10991 _ f) := by
  have h1 := (A.aux_sym_8319 P (aux_sym_10991 ℤ f) Z).1
  have h2 := (A.aux_sym_8319 P (aux_sym_10991 ℤ f.symm) (Z.map (aux_sym_10991 ℚ f))).1
  simp only [aux_sym_4279] at h1 h2
  rw [AuxStruct26.Sub.aux_eq_lem_195, aux_eq_lem_16193, Equiv.self_comp_symm, aux_eq_lem_6557, AuxStruct26.Sub.aux_lem_78] at h2
  refine le_antisymm ?_ h1
  have h3 := AuxStruct26.Sub.aux_lem_91 (aux_sym_10991 _ f) h2
  rwa [AuxStruct26.Sub.aux_eq_lem_195, aux_eq_lem_16193, Equiv.symm_comp_self, aux_eq_lem_6557, AuxStruct26.Sub.aux_lem_78] at h3

end NumberFieldMatrixNs8

namespace AuxNs3692
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : aux_sym_279} (aux_sym_6979 : AuxNs3692 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* aux_sym_7243 P)

theorem aux_lem_14319 {κ' : Type} [Fintype κ'] [DecidableEq κ'] (S : aux_sym_6979.W.M.Sub κ) (S' : aux_sym_6979.W.M.Sub κ') :
    aux_sym_6979.e (κ ⊕ κ') (S.aux_sym_6126 S') =
      ((aux_sym_6979.e κ S).aux_sym_6126 (aux_sym_6979.e κ' S')).map (aux_sym_10991 ℚ (Equiv.sumProdDistrib κ κ' D)) := by
  rw [AuxStruct26.Sub.eq_of_matrix_lem_882 (s := aux_sym_10991 ℚ (Equiv.sumProdDistrib κ κ' D).symm)
    (by rw [aux_eq_lem_16193, Equiv.symm_comp_self, aux_eq_lem_6557])
    (by rw [aux_eq_lem_16193, Equiv.self_comp_symm, aux_eq_lem_6557])]
  rw [AuxStruct26.Sub.aux_eq_lem_12568, map_inf, aux_sym_6979.matrix_fld_15, aux_sym_6979.matrix_fld_15, NumberFieldMatrixNs8.aux_eq_lem_5336, NumberFieldMatrixNs8.aux_eq_lem_5336]
  ext x
  simp only [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_iff_lem_1132]
  exact Iff.rfl

theorem matrix_lem_137 {κ' : Type} [Fintype κ'] [DecidableEq κ'] :
    matrixDef_116 ω ι (κ ⊕ κ') * aux_sym_10991 (aux_sym_7243 P) (Equiv.sumProdDistrib κ κ' D) =
      Matrix.fromBlocks (matrixDef_116 ω ι κ) 0 0 (matrixDef_116 ω ι κ') := by
  ext i q
  rw [Matrix.mul_apply, Finset.sum_eq_single ((Equiv.sumProdDistrib κ κ' D).symm q)]
  · simp only [aux_sym_10991, Equiv.apply_symm_apply, if_true, mul_one]
    rcases i with k | k <;> rcases q with ⟨k', d⟩ | ⟨k', d⟩ <;>
      simp [matrixDef_116, Matrix.fromBlocks]
  · intro p _ hp
    simp only [aux_sym_10991]
    rw [if_neg, mul_zero]
    intro h
    exact hp (by rw [h, Equiv.symm_apply_apply])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem aux_eq_lem_16614 (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (S : aux_sym_6979.W.M.Sub κ) (S' : aux_sym_6979.W.M.Sub κ') :
    aux_sym_6979.ringHomDef_154 ω ι (S.aux_sym_6126 S') = (aux_sym_6979.ringHomDef_154 ω ι S).aux_sym_6126 (aux_sym_6979.ringHomDef_154 ω ι S') := by
  simp only [AuxNs3692.ringHomDef_154]
  rw [aux_sym_6979.aux_lem_14319 S S', NumberFieldMatrixNs8.aux_eq_lem_13249, A.aux_sym_1430, AuxStruct26.Sub.aux_eq_lem_195, matrix_lem_137 ω ι,
    NumberFieldMatrixNs8.matrix_eq_lem_312]

end AuxNs3692

end aux_sym_9833.Field
