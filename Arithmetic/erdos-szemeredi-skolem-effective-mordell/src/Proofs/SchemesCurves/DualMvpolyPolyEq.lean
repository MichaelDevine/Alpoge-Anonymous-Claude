module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual

namespace SchemesCurvesNs56

theorem mvpoly_poly_eq_lem_860 {K F : Type} [Field K] [Field F] [Algebra ArtinGaloisStruct462 K] [Algebra ArtinGaloisStruct462 F] (ι : K →ₐ[ArtinGaloisStruct462] F)
    {n : ℕ} (z : K) (c y : Fin n → K)
    (h : KaehlerDifferential.D ArtinGaloisStruct462 K z = ∑ l, c l • KaehlerDifferential.D ArtinGaloisStruct462 K (y l)) :
    KaehlerDifferential.D ArtinGaloisStruct462 F (ι z) = ∑ l, ι (c l) • KaehlerDifferential.D ArtinGaloisStruct462 F (ι (y l)) := by
  letI : Algebra K F := ι.toRingHom.toAlgebra
  haveI : IsScalarTower ArtinGaloisStruct462 K F := IsScalarTower.of_algebraMap_eq fun r => (ι.commutes r).symm
  have := congrArg (KaehlerDifferential.map ArtinGaloisStruct462 ArtinGaloisStruct462 K F) h
  rw [KaehlerDifferential.map_D, map_sum] at this
  simp only [LinearMap.map_smul, KaehlerDifferential.map_D] at this
  refine this.trans (Finset.sum_congr rfl fun l _ => ?_)
  exact (algebraMap_smul F (c l) _).symm

end SchemesCurvesNs56

open SchemesCurvesNs56 in
public theorem sum_exists_lem_252 : IsCoreArithmeticEqPred1032 := by
  intro hB _ J _ E _ _ F _ _ i g G e φ ψ x f hx sumDef_264
  classical
  have hD : ∀ j, ∃ D : Fin g → Derivation ArtinGaloisStruct462 (E j) (E j), ∀ z,
      KaehlerDifferential.D ArtinGaloisStruct462 (E j) z = ∑ l, D l z • KaehlerDifferential.D ArtinGaloisStruct462 (E j) (x j l) :=
    fun j => ((hB ArtinGaloisStruct462 (E j) g (x j)).2.2 (hx j)).2.2
  choose D hD using hD
  let a : ∀ j, Matrix (Fin g) (Fin g) (E j) := fun j k l => D j l (f j k)
  have hφ : ∀ j, φ j = ψ j * (a j).det := by
    intro j
    have h1 := (hB ArtinGaloisStruct462 (E j) g (x j)).1 (ψ j) (f j) (a j) (fun k => hD j (f j k))
    obtain ⟨c, -, hu⟩ := ((hB ArtinGaloisStruct462 (E j) g (x j)).2.2 (hx j)).1 (sum_eq_lem_32 ArtinGaloisStruct462 (φ j) (x j))
    rw [hu (φ j) rfl, hu (ψ j * (a j).det) (by rw [sumDef_264 j, h1])]
  let B : J → Matrix (Fin g) (Fin g) F := fun j => (i j).toRingHom.mapMatrix (a j)
  let σ : Fin G ≃ Fin g × J := e.trans (Equiv.prodComm _ _)
  let x'' : J × Fin g → F := fun q => i q.1 (x q.1 q.2)
  let f'' : J × Fin g → F := fun q => i q.1 (f q.1 q.2)
  let A : Matrix (Fin G) (Fin G) F := (Matrix.blockDiagonal B).submatrix σ σ
  have key : ∀ q : J × Fin g, KaehlerDifferential.D ArtinGaloisStruct462 F (f'' q) =
      ∑ l, B q.1 q.2 l • KaehlerDifferential.D ArtinGaloisStruct462 F (x'' (q.1, l)) := fun q =>
    mvpoly_poly_eq_lem_860 (i q.1) (f q.1 q.2) (a q.1 q.2) (x q.1) (hD q.1 (f q.1 q.2))
  have hrel : ∀ n, KaehlerDifferential.D ArtinGaloisStruct462 F (f'' (e n)) =
      ∑ m, A n m • KaehlerDifferential.D ArtinGaloisStruct462 F (x'' (e m)) := by
    intro n
    have h1 : ∑ m, A n m • KaehlerDifferential.D ArtinGaloisStruct462 F (x'' (e m)) =
        ∑ p : Fin g × J, Matrix.blockDiagonal B (σ n) p • KaehlerDifferential.D ArtinGaloisStruct462 F (x'' (p.2, p.1)) :=
      Fintype.sum_equiv σ _ _ fun m => rfl
    rw [h1, Fintype.sum_prod_type, key]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.blockDiagonal_apply, ite_smul, zero_smul, σ, Equiv.trans_apply,
      Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have diff_det_eq_of_matrix_lem_6 : A.det = ∏ j, i j (a j).det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
    exact Finset.prod_congr rfl fun j _ => ((i j).toRingHom.map_det (a j)).symm
  have hF := (hB ArtinGaloisStruct462 F G fun n => x'' (e n)).1 (∏ j, i j (ψ j)) (fun n => f'' (e n)) A hrel
  change sum_eq_lem_32 ArtinGaloisStruct462 (∏ j, i j (φ j)) (fun n => x'' (e n)) = sum_eq_lem_32 ArtinGaloisStruct462 (∏ j, i j (ψ j)) fun n => f'' (e n)
  rw [hF, diff_det_eq_of_matrix_lem_6, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [hφ j, map_mul]

end Arithmetic2.AbelianHeights.Dual
