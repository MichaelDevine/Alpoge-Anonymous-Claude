module
public import Proofs.Matrix.MatrixDetIdealDefs
public import Proofs.Matrix.MatrixIdealEnnreal
public import Proofs.Galois.GaloisNumberFieldMatrix39
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3
public import Proofs.Measure.MeasureMatrixDetEq11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

section Stable
variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : aux_sym_223}
  {ω : Module.Basis D ℤ O} {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem aux_lem_28661 {A B : T.Sub (κ × D)} (hA : auxDef_13445 T ω A) (hB : auxDef_13445 T ω B) :
    auxDef_13445 T ω (A ⊓ B) := fun a =>
  le_inf ((AuxStruct26.Sub.aux_lem_91 _ inf_le_left).trans (hA a)) ((AuxStruct26.Sub.aux_lem_91 _ inf_le_right).trans (hB a))

theorem aux_lem_6335 {A B : T.Sub (κ × D)} (hA : auxDef_13445 T ω A) (hB : auxDef_13445 T ω B) :
    auxDef_13445 T ω (A ⊔ B) := fun a => by
  have e : matrixDef_268 T ω a (A ⊔ B) = matrixDef_268 T ω a A ⊔ matrixDef_268 T ω a B := AuxStruct26.Sub.of_matrix_lem_4 _ _ _
  rw [e]
  exact sup_le_sup (hA a) (hB a)

theorem of_matrix_lem_53 [DecidableEq D] (t : Matrix κ' κ O) {A : T.Sub (κ × D)} (hA : auxDef_13445 T ω A) :
    auxDef_13445 T ω (matrixDef_296 T ω t A) := fun a => by
  have hc : (a • (1 : Matrix κ' κ' O)) * t = t * (a • (1 : Matrix κ κ O)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  unfold matrixDef_268 matrixDef_296
  rw [AuxStruct26.Sub.aux_eq_lem_195, ← aux_lem_30819, hc, aux_lem_30819, ← AuxStruct26.Sub.aux_eq_lem_195]
  exact AuxStruct26.Sub.aux_lem_91 _ (hA a)

end Stable

theorem le_of_matrix_lem_50 {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) :
    (T.o.pow ι).map t ≤ T.o.pow κ := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  rw [AuxStruct26.Sub.aux_lem_614] at hx ⊢
  intro k
  convert Submodule.sum_mem T.o.1 (fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem T.o.1 (t k i) (hx i)) using 1
  funext
  simp [aux_sym_9294, Finset.sum_apply]

namespace AuxNs521
variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : aux_sym_223} {ω : Module.Basis D ℤ O}
  {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} {𝔓 : Ideal O}
  {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (aux_sym_10660 : AuxNs521 T ω P 𝔓 u f)

theorem aux_lem_28158 (A : aux_sym_10660.T'.Sub κ) : auxDef_13445 T ω (aux_sym_10660.J κ A) := (aux_sym_10660.fld_1459 _).1 ⟨A, rfl⟩

theorem aux_eq_lem_4761 {S : T.Sub (κ × D)} (hS : auxDef_13445 T ω S) : aux_sym_10660.J κ (aux_sym_10660.auxDef_13705 S) = S := by
  obtain ⟨A, hA⟩ := (aux_sym_10660.fld_1459 S).2 hS
  have h : ∃ A, aux_sym_10660.J κ A = S := ⟨A, hA⟩
  unfold auxDef_13705
  rw [dif_pos h]
  exact h.choose_spec

theorem aux_eq_lem_5474 (A B : aux_sym_10660.T'.Sub κ) : aux_sym_10660.J κ (A ⊓ B) = aux_sym_10660.J κ A ⊓ aux_sym_10660.J κ B := by
  have hC := aux_sym_10660.aux_eq_lem_4761 (aux_lem_28661 (aux_sym_10660.aux_lem_28158 A) (aux_sym_10660.aux_lem_28158 B))
  have key : A ⊓ B = aux_sym_10660.auxDef_13705 (aux_sym_10660.J κ A ⊓ aux_sym_10660.J κ B) := by
    apply le_antisymm
    · apply (aux_sym_10660.J κ).le_iff_le.1
      rw [hC]
      exact le_inf ((aux_sym_10660.J κ).monotone inf_le_left) ((aux_sym_10660.J κ).monotone inf_le_right)
    · apply le_inf
      · apply (aux_sym_10660.J κ).le_iff_le.1
        rw [hC]
        exact inf_le_left
      · apply (aux_sym_10660.J κ).le_iff_le.1
        rw [hC]
        exact inf_le_right
  rw [key, hC]

theorem aux_eq_lem_3854 (A B : aux_sym_10660.T'.Sub κ) : aux_sym_10660.J κ (A ⊔ B) = aux_sym_10660.J κ A ⊔ aux_sym_10660.J κ B := by
  have hC := aux_sym_10660.aux_eq_lem_4761 (aux_lem_6335 (aux_sym_10660.aux_lem_28158 A) (aux_sym_10660.aux_lem_28158 B))
  have key : A ⊔ B = aux_sym_10660.auxDef_13705 (aux_sym_10660.J κ A ⊔ aux_sym_10660.J κ B) := by
    apply le_antisymm
    · apply sup_le
      · apply (aux_sym_10660.J κ).le_iff_le.1
        rw [hC]
        exact le_sup_left
      · apply (aux_sym_10660.J κ).le_iff_le.1
        rw [hC]
        exact le_sup_right
    · apply (aux_sym_10660.J κ).le_iff_le.1
      rw [hC]
      exact sup_le ((aux_sym_10660.J κ).monotone le_sup_left) ((aux_sym_10660.J κ).monotone le_sup_right)
  rw [key, hC]

end AuxNs521

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem aux_lem_16573 (ℓ : Nat.Primes) : (h.A.pl ℓ).T.AuxNs4 ℓ := fun S hS q hq => h.A.aux_sym_3447 ℓ S hS q hq

theorem matrix_eq_lem_77 {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 L) :
    (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (a : L) • (1 : Matrix κ κ L) := by
  ext i j
  by_cases hij : i = j <;> simp [toF, Matrix.one_apply, hij]

theorem aux_le_lem_6595 {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) (c : L) :
    S.map (c • (1 : Matrix κ κ L)) ≤ S := by
  rw [AuxStruct26.Sub.aux_iff_lem_16, AuxStruct26.Sub.eq_of_matrix_lem_4, Submodule.map_le_iff_le_comap]
  intro x hx
  rw [Submodule.mem_comap, aux_sym_4249.aux_eq_lem_12521, aux_sym_4249.aux_sym_324]
  exact S.1.smul_mem c hx

theorem aux_eq_lem_256 {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) {c : L} (hc : c ≠ 0) :
    S.map (c • (1 : Matrix κ κ L)) = S := by
  refine le_antisymm (h.aux_le_lem_6595 S c) ?_
  calc S = (S.map (c⁻¹ • (1 : Matrix κ κ L))).map (c • (1 : Matrix κ κ L)) := by
        rw [AuxStruct26.Sub.aux_eq_lem_195, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul,
          AuxStruct26.Sub.aux_lem_78]
    _ ≤ S.map (c • (1 : Matrix κ κ L)) := AuxStruct26.Sub.aux_lem_91 _ (h.aux_le_lem_6595 S _)

theorem eq_of_matrix_lem_608 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    h.e κ' (S.map (toF t)) = (h.e κ S).map (aux_sym_9362 ℚ (aux_decl_305 h.ω t)) := by
  rw [h.e_map, eq_of_matrix_lem_641 h.ω h.b h.b_eq]

theorem eq_of_matrix_lem_52 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ') :
    h.e κ (S.aux_sym_254 (toF t)) = (h.e κ' S).aux_sym_254 (aux_sym_9362 ℚ (aux_decl_305 h.ω t)) := by
  rw [h.matrix_fld_15, eq_of_matrix_lem_641 h.ω h.b h.b_eq]

theorem aux_lem_20121 (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    auxDef_13445 (h.A.pl ℓ).T h.ω (h.A.aux_sym_2528 ℓ (h.e κ S)) := fun a => by
  unfold matrixDef_268 matrixDef_296
  calc (h.A.aux_sym_2528 ℓ (h.e κ S)).map (aux_decl_305 h.ω (a • (1 : Matrix κ κ (𝓞 L))))
      ≤ h.A.aux_sym_2528 ℓ ((h.e κ S).map (aux_sym_9362 ℚ (aux_decl_305 h.ω (a • (1 : Matrix κ κ (𝓞 L)))))) := h.A.aux_sym_6195 ℓ _ _
    _ = h.A.aux_sym_2528 ℓ (h.e κ (S.map (toF (a • (1 : Matrix κ κ (𝓞 L)))))) := by rw [h.eq_of_matrix_lem_608]
    _ ≤ h.A.aux_sym_2528 ℓ (h.e κ S) := by
        apply (h.A.aux_sym_2528 ℓ).monotone
        apply OrderHomClass.mono
        rw [matrix_eq_lem_77]
        exact h.aux_le_lem_6595 S _

theorem aux_eq_lem_13989 (ℓ : Nat.Primes) {U U' : h.W.M.Sub Unit} (hU : U ∈ h.W.aux_decl_72) (hU' : U' ∈ h.W.aux_decl_72) :
    h.A.aux_sym_2528 ℓ (h.e Unit U ⊔ h.e Unit U') = h.A.aux_sym_2528 ℓ (h.e Unit U) ⊔ h.A.aux_sym_2528 ℓ (h.e Unit U') := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  obtain ⟨x', a', hx', rfl⟩ := hU'
  rw [h.fld_1952 x a hx, h.fld_1952 x' a' hx', h.aux_sym_2495, h.aux_sym_2495, h.A.aux_eq_lem_6194, h.A.aux_eq_lem_6194]
  have hs : AuxStruct26.Sub.aux_decl_151 (fun _ : h.D => (h.A.F x).step a) ⊔ AuxStruct26.Sub.aux_decl_151 (fun _ : h.D => (h.A.F x').step a') =
      AuxStruct26.Sub.aux_decl_151 (fun _ : h.D => (h.A.F x).step a ⊔ (h.A.F x').step a') :=
    (AuxStruct26.Sub.aux_eq_lem_14642 (fun _ : h.D => (h.A.F x).step a) (fun _ : h.D => (h.A.F x').step a')).symm
  rw [hs, h.A.aux_eq_lem_6194, h.exact ℓ _ ⟨x, a, hx, rfl⟩ _ ⟨x', a', hx', rfl⟩]
  exact AuxStruct26.Sub.aux_eq_lem_14642 (fun _ : h.D => h.A.aux_sym_2528 ℓ ((h.A.F x).step a)) (fun _ : h.D => h.A.aux_sym_2528 ℓ ((h.A.F x').step a'))

end Ext

end aux_sym_9833.Field
