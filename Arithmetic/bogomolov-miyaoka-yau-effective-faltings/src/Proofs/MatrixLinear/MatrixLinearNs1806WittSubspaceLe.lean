import Proofs.ArtinGalois.ArtinGaloisNs312ArtinGaloisEq

noncomputable section
namespace Arithmetic2.EffectiveForm.MatrixLinearNs1806
open CoreArithmeticNs3662 IntermediateField CoreArithmeticNs2478 ArtinGaloisNs312
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (L : LinearRecurrenceNs64)

omit [MatrixLinearNs232 k K] in
theorem witt_subspace_le_lem_1044 (A B : SchemesCurvesNs8 k K) : (A + B).deg_ne_lem = A.deg_ne_lem + B.deg_ne_lem := by
  unfold SchemesCurvesNs8.deg_ne_lem; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

omit [MatrixLinearNs232 k K] in
theorem finrank_le_of_submodule_lem_40 {S T : Submodule k K} [FiniteDimensional k T] (h : S ≤ T) :
    Module.finrank k S ≤ Module.finrank k T :=
  LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion h)
    (Submodule.inclusion_injective h)

include L

theorem artin_galois_eq_lem_56 {x y : K} (hP : IsMatrixLinearEqPred566) (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) (n : ℕ) (hN : Module.finrank k⟮x⟯ K ≤ n)
    (hy : mvpolyPolyDef_1002 k y ≤ n) (f : K) (D : ℕ) (hD : mvpolyPolyDef_1002 k f + (n + 1) ^ 2 ≤ D) :
    ∃ c c' : Fin (D + 1) × Fin (Module.finrank k⟮x⟯ K) → k,
      (∑ p, c' p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) ≠ 0 ∧
      f = (∑ p, c p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) /
        ∑ p, c' p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
  have hPl := hP k K
  obtain ⟨hrk, hpos⟩ := hPl.rank x hxc
  set N := Module.finrank k⟮x⟯ K with h_step_hyp_57466
  have hN1 : 0 < N := by omega
  let v : Fin (D + 1) × Fin N → K := fun p => x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)
  by_cases hf : f = 0
  · refine ⟨0, fun p => if p = (0, ⟨0, hN1⟩) then 1 else 0, ?_, ?_⟩
    · simp
    · simp [hf]
  obtain ⟨WittSubspaceNs304, h_le_hyp_11428, h_step_hyp_58422, hxE⟩ := (hPl.le x (mvpolyPolyDef_1002 k x)).mp le_rfl
  obtain ⟨IsCoreArithmeticExistsPred460, h_step_hyp_51432, h_step_hyp_7816, h_submodule_mem_hyp_62⟩ := (hPl.le y (mvpolyPolyDef_1002 k y)).mp le_rfl
  obtain ⟨IsPolynomialRingsExistsPred180, h_step_hyp_1502, h_step_hyp_55114, hfE⟩ := (hPl.le f (mvpolyPolyDef_1002 k f)).mp le_rfl
  have h_eq_hyp_8444 := witt_subspace_le_lem_98 WittSubspaceNs304 h_le_hyp_11428
  have h_eq_hyp_6790 := witt_subspace_le_lem_98 IsCoreArithmeticExistsPred460 h_step_hyp_51432
  have h_eq_hyp_9206 := witt_subspace_le_lem_98 IsPolynomialRingsExistsPred180 h_step_hyp_1502
  let E : SchemesCurvesNs8 k K := (D : ℤ) • WittSubspaceNs304 + ((N : ℤ) - 1) • IsCoreArithmeticExistsPred460 + IsPolynomialRingsExistsPred180
  have h_step_hyp_35106 : E.deg_ne_lem = (D : ℤ) * WittSubspaceNs304.deg_ne_lem + ((N : ℤ) - 1) * IsCoreArithmeticExistsPred460.deg_ne_lem + IsPolynomialRingsExistsPred180.deg_ne_lem := by
    simp only [E]; rw [witt_subspace_le_lem_1044, artin_galois_eq_lem_9260]
  have h_step_hyp_12922 : ∀ P, E P = (D : ℤ) * WittSubspaceNs304 P + ((N : ℤ) - 1) * IsCoreArithmeticExistsPred460 P + IsPolynomialRingsExistsPred180 P := by
    intro P; simp [E]
  have a3 : ∀ P, 0 ≤ IsPolynomialRingsExistsPred180 P := fun P => by simpa using Finsupp.le_def.mp h_step_hyp_1502 P
  have mono : ∀ (p : Fin (D + 1) × Fin N) (P : Place k K),
      P.suppSumProdDef (-((D : ℤ) * WittSubspaceNs304 P + ((N : ℤ) - 1) * IsCoreArithmeticExistsPred460 P)) (v p) := by
    intro p P
    have hx := (L.val_fld_2362 k K WittSubspaceNs304 x).mp hxE P
    have hy' := (L.val_fld_2362 k K IsCoreArithmeticExistsPred460 y).mp h_submodule_mem_hyp_62 P
    have h1 := matrix_linear_le_lem_176 L (abs_eq_lem_1306 L hx p.1) (abs_eq_lem_1306 L hy' p.2)
    apply sum_mem_lem_1812 L h1
    have a1 : 0 ≤ WittSubspaceNs304 P := by simpa using Finsupp.le_def.mp h_le_hyp_11428 P
    have a2 : 0 ≤ IsCoreArithmeticExistsPred460 P := by simpa using Finsupp.le_def.mp h_step_hyp_51432 P
    have mvpoly_poly_eq_lem_1986 : ((p.1 : ℕ) : ℤ) ≤ D := by have := p.1.2; omega
    have polynomial_rings_eq_lem_4406 : ((p.2 : ℕ) : ℤ) ≤ (N : ℤ) - 1 := by have := p.2.2; omega
    nlinarith
  let V := Submodule.span k (Set.range v)
  have h_step_hyp_38376 : V ≤ matrixDef_200 k E := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, L.val_fld_2362 k K]
    intro P
    exact sum_mem_lem_1812 L (mono p P) (by rw [h_step_hyp_12922]; linarith [a3 P])
  let W := V.map (LinearMap.mulLeft k f)
  have h_le_hyp_7008 : W ≤ matrixDef_200 k E := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, L.val_fld_2362 k K]
    intro P
    have := matrix_linear_le_lem_176 L ((L.val_fld_2362 k K IsPolynomialRingsExistsPred180 f).mp hfE P) (mono p P)
    exact sum_mem_lem_1812 L this (by rw [h_step_hyp_12922]; linarith)
  haveI := L.val_fld_3990 k K E
  have hli : LinearIndependent k v := (finrank_lin_indep_eq_lem_2 L hxc htop).comp
    (fun p : Fin (D + 1) × Fin N => ((p.1 : ℕ), p.2))
    (by intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) h.2)
  have hV : Module.finrank k V = (D + 1) * N := by
    rw [finrank_span_eq_card hli]; simp
  haveI : FiniteDimensional k V := Submodule.finiteDimensional_of_le h_step_hyp_38376
  have hW : Module.finrank k W = (D + 1) * N := by
    rw [← hV]
    exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ (mul_right_injective₀ hf) V)).symm
  haveI : FiniteDimensional k W := Submodule.finiteDimensional_of_le h_le_hyp_7008
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hsup : Module.finrank k ↥(V ⊔ W) ≤ Module.finrank k (matrixDef_200 k E) :=
    finrank_le_of_submodule_lem_40 (sup_le h_step_hyp_38376 h_le_hyp_7008)
  have h_step_hyp_4904 : 0 ≤ E.deg_ne_lem := by
    rw [h_step_hyp_35106]
    have : (0 : ℤ) ≤ (N : ℤ) - 1 := by omega
    positivity
  have hdim := L.val_fld_3262 k K E h_step_hyp_4904
  have hinf : V ⊓ W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hsum
    rw [h_step_hyp_35106] at hdim
    have c1 : WittSubspaceNs304.deg_ne_lem ≤ N := by omega
    have c2 : IsCoreArithmeticExistsPred460.deg_ne_lem ≤ n := by omega
    have matrix_linear_eq_lem_12938 : (N : ℤ) ≤ n := by exact_mod_cast hN
    have combinatoricsGraphDef_634 : IsPolynomialRingsExistsPred180.deg_ne_lem + ((n : ℤ) + 1) ^ 2 ≤ D := by
      have : (mvpolyPolyDef_1002 k f : ℤ) + ((n : ℤ) + 1) ^ 2 ≤ D := by exact_mod_cast hD
      linarith
    have combinatoricsGraphDef_290 : (((D + 1) * N : ℕ) : ℤ) + ((D + 1) * N : ℕ) ≤ Module.finrank k (matrixDef_200 k E) := by
      have := hsup; omega
    push_cast at combinatoricsGraphDef_290
    nlinarith
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hwV, h_le_hyp_4532⟩ := Submodule.mem_inf.mp hw
  obtain ⟨u, hu, hfu⟩ := Submodule.mem_map.mp h_le_hyp_4532
  rw [LinearMap.mulLeft_apply] at hfu
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hfu; exact hw0 hfu.symm
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hwV
  refine ⟨c, c', ?_, ?_⟩
  · show ∑ p, c' p • v p ≠ 0
    rw [hc']; exact hu0
  · show f = (∑ p, c p • v p) / ∑ p, c' p • v p
    rw [hc, hc', ← hfu, mul_div_cancel_right₀ f hu0]

end Arithmetic2.EffectiveForm.MatrixLinearNs1806
