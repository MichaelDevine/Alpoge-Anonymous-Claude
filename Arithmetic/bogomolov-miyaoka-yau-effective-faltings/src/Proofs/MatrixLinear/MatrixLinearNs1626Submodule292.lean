import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs1626

open Module
open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

def submoduleDef_292 (hL : LinearRecurrenceNs64) (P : Place k F) (n : ℤ) : Submodule k F where
  carrier := {f | P.suppSumProdDef n f}
  add_mem' ha hb := hL.artinGaloisDef_482 k F P n _ _ ha hb
  zero_mem' := P.matrix_linear_le_lem_2294 n
  smul_mem' c f hf := by
    rw [Algebra.smul_def]
    simpa using P.matrix_linear_le_lem_176 hL.val_eq_lem_308 (P.artin_galois_eq_lem_1500 hL.val_fld_270 c) hf

theorem matrix_linear_iff_lem_400 (hL : LinearRecurrenceNs64) (P : Place k F) (n : ℤ) (f : F) :
    f ∈ submoduleDef_292 hL P n ↔ P.suppSumProdDef n f := Iff.rfl

theorem matrix_linear_ne_zero_lem_504 (hL : LinearRecurrenceNs64) (P : Place k F) {n : ℤ} {a b : F} (ha0 : a ≠ 0)
    (ha : P.nat_deg_exists_lem a = n) (hb : P.suppSumProdDef (n + 1) b) : a + b ≠ 0 ∧ P.nat_deg_exists_lem (a + b) = n := by
  have hsum : P.suppSumProdDef n (a + b) :=
    hL.artinGaloisDef_482 k F P n _ _ (Or.inr ha.ge) (P.sum_mem_lem_1812 (by omega) hb)
  have coeff_ne_zero_of_val_lem : a + b ≠ 0 := by
    intro h
    have hab : a = -b := eq_neg_of_add_eq_zero_left h
    rcases P.matrix_linear_eq_lem_9004 hL.val_eq_lem_308 hb with h1 | h1
    · exact ha0 (hab.trans h1)
    · rw [← hab] at h1
      omega
  refine ⟨coeff_ne_zero_of_val_lem, ?_⟩
  rcases hsum with h | h
  · exact absurd h coeff_ne_zero_of_val_lem
  by_contra hlt
  have h2 : P.suppSumProdDef (n + 1) (a + b) := Or.inr (by omega)
  have h3 : P.suppSumProdDef (n + 1) a := by simpa using P.matrix_linear_eq_lem_4472 hL.val_eq_lem_308 hL.artinGaloisDef_482 h2 hb
  rcases h3 with h3 | h3
  · exact ha0 h3
  · omega

theorem matrix_linear_eq_zero_lem_1506 (hL : LinearRecurrenceNs64) (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1) (a : k) (i : ℤ) :
    P.mvpoly_poly_tot_deg_exists_lem z i (algebraMap k F a) = if i = 0 then a else 0 := by
  have hmem : i ∈ Finset.Ico (min i 0) (max i 0 + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  refine (hL.val_fld_2580 k F P z (algebraMap k F a) 0 (min i 0) (max i 0 + 1)
    (fun j => if j = 0 then a else 0) hz (P.matrix_linear_le_lem_2294 0) (by omega) ?_).2 i hmem
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h0
    exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h0

theorem matrix_linear_eq_lem_7530 (hL : LinearRecurrenceNs64) (Φ : Frame k F) (P : Place k F) {g : F} (hg : g ≠ 0)
    (hD : Φ.D g = 1) (h1 : 1 ≤ P.nat_deg_exists_lem g) (hK : Φ.K P = 0) : P.nat_deg_exists_lem g = 1 := by
  have : CharZero k := MatrixLinearNs232.val_fld_5046 (k := k) (F := F)
  have hz := P.matrix_linear_exists_lem_1188 hL.val_fld_3306
  obtain ⟨hDz, h_val_ne_zero_hyp_18⟩ := Φ.matrix_linear_ne_zero_lem_864 hL.val_fld_270 hL.val_fld_2444 hL.val_fld_2134 hL.val_fld_2682 P hz
  have h_step_hyp_49348 : P.nat_deg_exists_lem (Φ.D P.polynomial_rings_exists_lem_18) = 0 := by omega
  have hE := (hL.val_fld_568 k F P P.polynomial_rings_exists_lem_18 (Φ.D.restrictScalars ℤ) 0 hz
    (by intro c; simp)).2 g (P.nat_deg_exists_lem g - 1)
  simp only [Derivation.coe_restrictScalars, hD, h_step_hyp_49348, Derivation.zero_apply, zero_add] at hE
  have h_card_eq_hyp_50 : P.nat_deg_exists_lem g - 1 + 1 - P.nat_deg_exists_lem g = 0 := by ring
  rw [h_card_eq_hyp_50, Finset.Icc_self, Finset.sum_singleton, ← map_one (algebraMap k F),
    matrix_linear_eq_zero_lem_1506 hL P hz] at hE
  have hm : P.nat_deg_exists_lem g - 1 - 0 + 1 = P.nat_deg_exists_lem g := by ring
  rw [hm] at hE
  by_contra coeff_ne_zero_of_val_lem
  have hne' : P.nat_deg_exists_lem g - 1 ≠ 0 := by omega
  simp only [hne', ↓reduceIte] at hE
  have hc1 := (hL.val_fld_4136 k F P P.polynomial_rings_exists_lem_18 (Φ.D P.polynomial_rings_exists_lem_18) hz hDz).2
  rw [h_step_hyp_49348] at hc1
  have norm_le_lem_26 := (hL.val_fld_4136 k F P P.polynomial_rings_exists_lem_18 g hz hg).2
  have hc3 : ((P.nat_deg_exists_lem g : ℤ) : k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero hc1 hc3) norm_le_lem_26 hE.symm

theorem mvpoly_poly_eq_zero_lem_108 (hL : LinearRecurrenceNs64) {U : Submodule k F} {E : SchemesCurvesNs8 k F} (hU : WittSubspaceNs64 U E)
    (S : Finset (Place k F)) (V : Submodule k F) (hV : ¬ U ≤ V) :
    ∃ u ∈ U, u ∉ V ∧ ∀ P ∈ S, P.nat_deg_exists_lem u = -E P := by
  have : IsAlgClosed k := MatrixLinearNs232.val_fld_182 (k := k) (F := F)
  let p : Option S → Submodule k U := fun o => match o with
    | none => V.comap U.subtype
    | some P => (submoduleDef_292 hL P.1 (-E P.1 + 1)).comap U.subtype
  have hp : ∀ o, p o ≠ ⊤ := by
    intro o
    cases o with
    | none =>
      intro h
      apply hV
      intro u hu
      have hmem : (⟨u, hu⟩ : U) ∈ p none := h ▸ Submodule.mem_top
      simpa [p] using hmem
    | some P =>
      intro h
      obtain ⟨u, hu, hu0, h_step_hyp_30152⟩ := hU.2 P.1
      have hmem : (⟨u, hu⟩ : U) ∈ p (some P) := h ▸ Submodule.mem_top
      simp only [p, Submodule.mem_comap, Submodule.subtype_apply, matrix_linear_iff_lem_400] at hmem
      rcases hmem with h0 | h0
      · exact hu0 h0
      · omega
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x.1, x.2, fun h => hx none (by simpa [p] using h), fun P hP => ?_⟩
  have h1 := hx (some ⟨P, hP⟩)
  have h2 : P.suppSumProdDef (-E P) x.1 := (hL.val_fld_2362 k F E x.1).1 (hU.1 x.2) P
  simp only [p, Submodule.mem_comap, Submodule.subtype_apply, matrix_linear_iff_lem_400, Place.suppSumProdDef,
    not_or, not_le] at h1
  rcases h2 with h2 | h2
  · exact absurd h2 h1.1
  · omega

end Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs1626
