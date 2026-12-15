module
public import Proofs.WittSubspace.FieldArtinGaloisStable
public import Proofs.WittSubspace.FieldMatrixDvdIdeal
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs50
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

section Stable
variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Closed2}
  {ω : Module.Basis D ℤ O} {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem artin_galois_prop_lem_2694 {A B : T.Sub (κ × D)} (hA : IsMatrixLePred38 T ω A) (hB : IsMatrixLePred38 T ω B) :
    IsMatrixLePred38 T ω (A ⊓ B) := fun a =>
  le_inf ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_left).trans (hA a)) ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_right).trans (hB a))

theorem artin_galois_prop_lem_618 {A B : T.Sub (κ × D)} (hA : IsMatrixLePred38 T ω A) (hB : IsMatrixLePred38 T ω B) :
    IsMatrixLePred38 T ω (A ⊔ B) := fun a => by
  have e : matrixDef_708 T ω a (A ⊔ B) = matrixDef_708 T ω a A ⊔ matrixDef_708 T ω a B := CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 _ _ _
  rw [e]
  exact sup_le_sup (hA a) (hB a)

theorem artin_galois_prop_of_matrix_lem_4 [DecidableEq D] (t : Matrix κ' κ O) {A : T.Sub (κ × D)} (hA : IsMatrixLePred38 T ω A) :
    IsMatrixLePred38 T ω (matrixMatrixDef_244 T ω t A) := fun a => by
  have hc : (a • (1 : Matrix κ' κ' O)) * t = t * (a • (1 : Matrix κ κ O)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  unfold matrixDef_708 matrixMatrixDef_244
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_linear_prop_lem_2382, hc, matrix_linear_prop_lem_2382, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (hA a)

end Stable

theorem artin_galois_le_of_matrix_lem {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) :
    (T.o.pow ι).map t ≤ T.o.pow κ := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  rw [CoreArithmeticNs170.Sub.submodule_iff_lem_6] at hx ⊢
  intro k
  convert Submodule.sum_mem T.o.1 (fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem T.o.1 (t k i) (hx i)) using 1
  funext
  simp [matrix_sum_iff_lem_12, Finset.sum_apply]

namespace ArtinGaloisStableNs
variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Closed2} {ω : Module.Basis D ℤ O}
  {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} {𝔓 : Ideal O}
  {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (val_fld_6550 : ArtinGaloisStableNs T ω P 𝔓 u f)

theorem artin_galois_eq_lem_8930 (A : val_fld_6550.T'.Sub κ) : IsMatrixLePred38 T ω (val_fld_6550.J κ A) := (val_fld_6550.prop_fld_1138 _).1 ⟨A, rfl⟩

theorem artin_galois_eq_lem_2880 {S : T.Sub (κ × D)} (hS : IsMatrixLePred38 T ω S) : val_fld_6550.J κ (val_fld_6550.IsIdealPrimeIffPred4 S) = S := by
  obtain ⟨A, hA⟩ := (val_fld_6550.prop_fld_1138 S).2 hS
  have h : ∃ A, val_fld_6550.J κ A = S := ⟨A, hA⟩
  unfold IsIdealPrimeIffPred4
  rw [dif_pos h]
  exact h.choose_spec

theorem artin_galois_eq_lem_3382 (A B : val_fld_6550.T'.Sub κ) : val_fld_6550.J κ (A ⊓ B) = val_fld_6550.J κ A ⊓ val_fld_6550.J κ B := by
  have hC := val_fld_6550.artin_galois_eq_lem_2880 (artin_galois_prop_lem_2694 (val_fld_6550.artin_galois_eq_lem_8930 A) (val_fld_6550.artin_galois_eq_lem_8930 B))
  have key : A ⊓ B = val_fld_6550.IsIdealPrimeIffPred4 (val_fld_6550.J κ A ⊓ val_fld_6550.J κ B) := by
    apply le_antisymm
    · apply (val_fld_6550.J κ).le_iff_le.1
      rw [hC]
      exact le_inf ((val_fld_6550.J κ).monotone inf_le_left) ((val_fld_6550.J κ).monotone inf_le_right)
    · apply le_inf
      · apply (val_fld_6550.J κ).le_iff_le.1
        rw [hC]
        exact inf_le_left
      · apply (val_fld_6550.J κ).le_iff_le.1
        rw [hC]
        exact inf_le_right
  rw [key, hC]

theorem artin_galois_eq_lem_2328 (A B : val_fld_6550.T'.Sub κ) : val_fld_6550.J κ (A ⊔ B) = val_fld_6550.J κ A ⊔ val_fld_6550.J κ B := by
  have hC := val_fld_6550.artin_galois_eq_lem_2880 (artin_galois_prop_lem_618 (val_fld_6550.artin_galois_eq_lem_8930 A) (val_fld_6550.artin_galois_eq_lem_8930 B))
  have key : A ⊔ B = val_fld_6550.IsIdealPrimeIffPred4 (val_fld_6550.J κ A ⊔ val_fld_6550.J κ B) := by
    apply le_antisymm
    · apply sup_le
      · apply (val_fld_6550.J κ).le_iff_le.1
        rw [hC]
        exact le_sup_left
      · apply (val_fld_6550.J κ).le_iff_le.1
        rw [hC]
        exact le_sup_right
    · apply (val_fld_6550.J κ).le_iff_le.1
      rw [hC]
      exact sup_le ((val_fld_6550.J κ).monotone le_sup_left) ((val_fld_6550.J κ).monotone le_sup_right)
  rw [key, hC]

end ArtinGaloisStableNs

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem matrix_eq_of_prime_lem_10 (ℓ : Nat.Primes) : (h.A.pl ℓ).T.MatrixLinearNs ℓ := fun S hS q hq => h.A.coeffAbsSumDef ℓ S hS q hq

theorem matrix_eq_lem_678 {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 L) :
    (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (a : L) • (1 : Matrix κ κ L) := by
  ext i j
  by_cases hij : i = j <;> simp [toF, Matrix.one_apply, hij]

theorem core_arithmetic_le_lem_4274 {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) (c : L) :
    S.map (c • (1 : Matrix κ κ L)) ≤ S := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_12, Submodule.map_le_iff_le_comap]
  intro x hx
  rw [Submodule.mem_comap, PlacedTensorLiouville.convex_measure_eq_lem_5700, PlacedTensorLiouville.core_arithmetic_eq_lem_248]
  exact S.1.smul_mem c hx

theorem matrix_linear_eq_lem_216 {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) {c : L} (hc : c ≠ 0) :
    S.map (c • (1 : Matrix κ κ L)) = S := by
  refine le_antisymm (h.core_arithmetic_le_lem_4274 S c) ?_
  calc S = (S.map (c⁻¹ • (1 : Matrix κ κ L))).map (c • (1 : Matrix κ κ L)) := by
        rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul,
          CoreArithmeticNs170.Sub.matrix_eq_lem]
    _ ≤ S.map (c • (1 : Matrix κ κ L)) := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (h.core_arithmetic_le_lem_4274 S _)

theorem artin_galois_eq_of_matrix_lem_72 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    h.e κ' (S.map (toF t)) = (h.e κ S).map (matrixMatrixDef_262 ℚ (matrixDef_8 h.ω t)) := by
  rw [h.e_map, sum_eq_of_matrix_lem_196 h.ω h.b h.b_eq]

theorem artin_galois_eq_of_matrix_lem_6 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ') :
    h.e κ (S.tensorLiouvilleDef_10 (toF t)) = (h.e κ' S).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_8 h.ω t)) := by
  rw [h.matrix_fld_14, sum_eq_of_matrix_lem_196 h.ω h.b h.b_eq]

theorem artin_galois_prop_of_prime_lem_58 (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    IsMatrixLePred38 (h.A.pl ℓ).T h.ω (h.A.IsPolynomialRingsExistsPred102 ℓ (h.e κ S)) := fun a => by
  unfold matrixDef_708 matrixMatrixDef_244
  calc (h.A.IsPolynomialRingsExistsPred102 ℓ (h.e κ S)).map (matrixDef_8 h.ω (a • (1 : Matrix κ κ (𝓞 L))))
      ≤ h.A.IsPolynomialRingsExistsPred102 ℓ ((h.e κ S).map (matrixMatrixDef_262 ℚ (matrixDef_8 h.ω (a • (1 : Matrix κ κ (𝓞 L)))))) := h.A.convex_measure_eq_of_matrix_lem_88 ℓ _ _
    _ = h.A.IsPolynomialRingsExistsPred102 ℓ (h.e κ (S.map (toF (a • (1 : Matrix κ κ (𝓞 L)))))) := by rw [h.artin_galois_eq_of_matrix_lem_72]
    _ ≤ h.A.IsPolynomialRingsExistsPred102 ℓ (h.e κ S) := by
        apply (h.A.IsPolynomialRingsExistsPred102 ℓ).monotone
        apply OrderHomClass.mono
        rw [matrix_eq_lem_678]
        exact h.core_arithmetic_le_lem_4274 S _

theorem artin_galois_eq_of_prime_lem_126 (ℓ : Nat.Primes) {U U' : h.W.M.Sub Unit} (hU : U ∈ h.W.IsAbsExistsPred4) (hU' : U' ∈ h.W.IsAbsExistsPred4) :
    h.A.IsPolynomialRingsExistsPred102 ℓ (h.e Unit U ⊔ h.e Unit U') = h.A.IsPolynomialRingsExistsPred102 ℓ (h.e Unit U) ⊔ h.A.IsPolynomialRingsExistsPred102 ℓ (h.e Unit U') := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  obtain ⟨x', a', hx', rfl⟩ := hU'
  rw [h.prop_fld_1536 x a hx, h.prop_fld_1536 x' a' hx', h.matrix_linear_eq_lem_2918, h.matrix_linear_eq_lem_2918, h.A.witt_subspace_eq_lem_1292, h.A.witt_subspace_eq_lem_1292]
  have hs : CoreArithmeticNs170.Sub.coreArithmeticDef_34 (fun _ : h.D => (h.A.F x).step a) ⊔ CoreArithmeticNs170.Sub.coreArithmeticDef_34 (fun _ : h.D => (h.A.F x').step a') =
      CoreArithmeticNs170.Sub.coreArithmeticDef_34 (fun _ : h.D => (h.A.F x).step a ⊔ (h.A.F x').step a') :=
    (CoreArithmeticNs170.Sub.submodule_eq_lem_424 (fun _ : h.D => (h.A.F x).step a) (fun _ : h.D => (h.A.F x').step a')).symm
  rw [hs, h.A.witt_subspace_eq_lem_1292, h.exact ℓ _ ⟨x, a, hx, rfl⟩ _ ⟨x', a', hx', rfl⟩]
  exact CoreArithmeticNs170.Sub.submodule_eq_lem_424 (fun _ : h.D => h.A.IsPolynomialRingsExistsPred102 ℓ ((h.A.F x).step a)) (fun _ : h.D => h.A.IsPolynomialRingsExistsPred102 ℓ ((h.A.F x').step a'))

end Ext

end AnalyticZeroFree.Field
