import Proofs.ArtinGalois.ArtinGaloisNs312ArtinGalois2016
import Proofs.CoreArithmetic.CoreArithmeticNs2478SumMem1812

noncomputable section
namespace Arithmetic2.EffectiveForm.ArtinGaloisNs312
open CoreArithmeticNs3662 IntermediateField CoreArithmeticNs2478
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (L : LinearRecurrenceNs64)

omit [MatrixLinearNs232 k K] in
theorem artin_galois_eq_lem_9260 (a b : ℤ) (D1 D2 : SchemesCurvesNs8 k K) :
    SchemesCurvesNs8.deg_ne_lem (a • D1 + b • D2) = a * D1.deg_ne_lem + b * D2.deg_ne_lem := by
  unfold SchemesCurvesNs8.deg_ne_lem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum_smul_index' (fun _ => rfl)]
  simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum]

omit [MatrixLinearNs232 k K] in
theorem witt_subspace_le_lem_98 (D : SchemesCurvesNs8 k K) (h : 0 ≤ D) : 0 ≤ D.deg_ne_lem :=
  Finset.sum_nonneg fun P _ => by simpa using Finsupp.le_def.mp h P

include L

theorem abs_eq_lem_1306 {P : Place k K} {a : ℤ} {f : K} (h : P.suppSumProdDef a f) (m : ℕ) :
    P.suppSumProdDef (m * a) (f ^ m) := by
  induction m with
  | zero => simpa using artin_galois_eq_lem_1500 L P 1
  | succ m ih =>
    rw [pow_succ]
    have := matrix_linear_le_lem_176 L ih h
    push_cast
    convert this using 2; ring

theorem artin_galois_le_of_finrank_lem_4 {x y : K} (hP : IsMatrixLinearEqPred566) (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) (n : ℕ) (hN : Module.finrank k⟮x⟯ K ≤ n)
    (hy : mvpolyPolyDef_1002 k y ≤ n) : genus k K ≤ n ^ 2 := by
  have hPl := hP k K
  obtain ⟨hrk, hpos⟩ := hPl.rank x hxc
  obtain ⟨WittSubspaceNs304, h_le_hyp_11428, h_step_hyp_58422, hxE⟩ := (hPl.le x (mvpolyPolyDef_1002 k x)).mp le_rfl
  obtain ⟨IsCoreArithmeticExistsPred460, h_step_hyp_51432, h_step_hyp_7816, h_submodule_mem_hyp_62⟩ := (hPl.le y (mvpolyPolyDef_1002 k y)).mp le_rfl
  have h_le_hyp_3012 : mvpolyPolyDef_1002 k x ≤ WittSubspaceNs304.deg_ne_lem.toNat :=
    (hPl.le x _).mpr ⟨WittSubspaceNs304, h_le_hyp_11428, Int.self_le_toNat _, hxE⟩
  set N := Module.finrank k⟮x⟯ K with h_step_hyp_57466
  set g := genus k K with hg
  have h_le_hyp_11788 : 0 ≤ IsCoreArithmeticExistsPred460.deg_ne_lem := witt_subspace_le_lem_98 IsCoreArithmeticExistsPred460 h_step_hyp_51432
  let E : SchemesCurvesNs8 k K := ((2 * g : ℕ) : ℤ) • WittSubspaceNs304 + ((N : ℤ) - 1) • IsCoreArithmeticExistsPred460
  have h_step_hyp_35106 : E.deg_ne_lem = ((2 * g : ℕ) : ℤ) * WittSubspaceNs304.deg_ne_lem + ((N : ℤ) - 1) * IsCoreArithmeticExistsPred460.deg_ne_lem := artin_galois_eq_lem_9260 _ _ _ _
  have h_step_hyp_12922 : ∀ P, E P = ((2 * g : ℕ) : ℤ) * WittSubspaceNs304 P + ((N : ℤ) - 1) * IsCoreArithmeticExistsPred460 P := by
    intro P; simp [E]
  have hmem : ∀ p : Fin (2 * g + 1) × Fin N, x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) ∈ matrixDef_200 k E := by
    intro p
    rw [L.val_fld_2362 k K]
    intro P
    have hx := (L.val_fld_2362 k K WittSubspaceNs304 x).mp hxE P
    have hy' := (L.val_fld_2362 k K IsCoreArithmeticExistsPred460 y).mp h_submodule_mem_hyp_62 P
    have h1 := matrix_linear_le_lem_176 L (abs_eq_lem_1306 L hx p.1) (abs_eq_lem_1306 L hy' p.2)
    apply sum_mem_lem_1812 L h1
    have a1 : 0 ≤ WittSubspaceNs304 P := by simpa using Finsupp.le_def.mp h_le_hyp_11428 P
    have a2 : 0 ≤ IsCoreArithmeticExistsPred460 P := by simpa using Finsupp.le_def.mp h_step_hyp_51432 P
    have mvpoly_poly_eq_lem_1986 : ((p.1 : ℕ) : ℤ) ≤ ((2 * g : ℕ) : ℤ) := by have := p.1.2; omega
    have polynomial_rings_eq_lem_4406 : ((p.2 : ℕ) : ℤ) ≤ (N : ℤ) - 1 := by have := p.2.2; omega
    rw [h_step_hyp_12922]
    nlinarith
  have hli := (finrank_lin_indep_eq_lem_2 L hxc htop).comp (fun p : Fin (2 * g + 1) × Fin N => ((p.1 : ℕ), p.2))
    (by intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) h.2)
  haveI := L.val_fld_3990 k K E
  have h_lin_indep_hyp_58 : LinearIndependent k (fun p : Fin (2 * g + 1) × Fin N =>
      (⟨x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ), hmem p⟩ : matrixDef_200 k E)) :=
    LinearIndependent.of_comp (matrixDef_200 k E).subtype hli
  have hcard := h_lin_indep_hyp_58.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have c0 : (N : ℤ) ≤ WittSubspaceNs304.deg_ne_lem := by omega
  have combinatoricsGraphDef_634 : (1 : ℤ) ≤ N := by omega
  have h_eq_hyp_6070 : 2 * (g : ℤ) - 2 < E.deg_ne_lem := by
    rw [h_step_hyp_35106]; push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) g) (by linarith : (0 : ℤ) ≤ WittSubspaceNs304.deg_ne_lem - 1),
      mul_nonneg (by linarith : (0 : ℤ) ≤ (N : ℤ) - 1) h_le_hyp_11788]
  have h_eq_hyp_1778 := L.val_fld_3828 k K E h_eq_hyp_6070
  rw [h_step_hyp_35106] at h_eq_hyp_1778
  have c1 : (WittSubspaceNs304.deg_ne_lem : ℤ) ≤ N := by omega
  have c2 : (N : ℤ) ≤ n := by exact_mod_cast hN
  have matrix_linear_eq_lem_12938 : (IsCoreArithmeticExistsPred460.deg_ne_lem : ℤ) ≤ n := by omega
  have combinatoricsGraphDef_290 : ((2 * g + 1) * N : ℕ) ≤ Module.finrank k (matrixDef_200 k E) := hcard
  zify at combinatoricsGraphDef_290
  push_cast at h_eq_hyp_1778 combinatoricsGraphDef_290 ⊢
  nlinarith

end Arithmetic2.EffectiveForm.ArtinGaloisNs312
