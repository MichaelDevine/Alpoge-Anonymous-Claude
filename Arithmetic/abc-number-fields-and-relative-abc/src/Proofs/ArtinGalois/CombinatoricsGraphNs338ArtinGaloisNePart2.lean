import Proofs.WittSubspace.RelativeFormDefsOrderPart2
import Proofs.WittSubspace.Subspace2ExtensionWittSubspaceStruct230

namespace Arithmetic2.RelativeForm.CombinatoricsGraphNs338
open NumberField Module IntermediateField
open AbcStatement (ht)

theorem artin_galois_ne_zero_lem_180 {K : Type} [Field K] [NumberField K] (x : K) : ht x =
    Arithmetic2.Roth.Subspace2.affineHeight ![x, 1] := by
  have h1 : (![x, 1] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  rw [ht, Arithmetic2.Roth.Subspace2.affineHeight, Arithmetic2.Roth.Subspace2.witt_subspace_eq_lem_2532 h1,
      Height.logHeight₁_eq_log_mulHeight₁,
    Height.mulHeight₁_eq_mulHeight]

theorem artin_galois_eq_lem_7158 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (φ : K →+* L)
    (x : K) :
    ht (φ x) = ht x := by
  have core_arithmetic_eq_lem_15176 : (fun i => φ ((![x, 1] : Fin 2 → K) i)) = ![φ x, 1] := by
    funext i
    fin_cases i <;> simp
  rw [artin_galois_ne_zero_lem_180, artin_galois_ne_zero_lem_180, ← core_arithmetic_eq_lem_15176, Arithmetic2.Roth.Subspace2.witt_subspace_eq_lem_3334 K L φ 2 ![x, 1]]

theorem artin_galois_eq_lem_8290 {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    [Field L] [NumberField L] [Algebra k L] (x : F) (r : L)
    (hr : ((minpoly k x).map (algebraMap k L)).IsRoot r) : ht r = ht x := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hmem : r ∈ (minpoly k x).aroots L := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hx))]
    exact hr
  set φ := (algHomAdjoinIntegralEquiv k hx).symm ⟨r, hmem⟩
  have hφ : φ (AdjoinSimple.gen k x) = r := algHomAdjoinIntegralEquiv_symm_apply_gen k hx _
  have zmodDef_48 : (k⟮x⟯).val (AdjoinSimple.gen k x) = x := rfl
  rw [← hφ]
  refine (artin_galois_eq_lem_7158 (φ : k⟮x⟯ →+* L) (AdjoinSimple.gen k x)).trans ?_
  calc ht (AdjoinSimple.gen k x) = ht ((k⟮x⟯).val (AdjoinSimple.gen k x)) :=
        (artin_galois_eq_lem_7158 ((k⟮x⟯).val : k⟮x⟯ →+* F) _).symm
    _ = ht x := by rw [zmodDef_48]

end Arithmetic2.RelativeForm.CombinatoricsGraphNs338
