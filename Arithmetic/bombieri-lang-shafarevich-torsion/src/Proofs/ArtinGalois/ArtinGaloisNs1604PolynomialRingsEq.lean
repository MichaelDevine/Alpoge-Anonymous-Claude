import Proofs.MatrixLinear.UniformBoundsDerivDvd
import Proofs.MatrixLinear.ArtinGaloisNs1604MatrixLinearNs1910

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ArtinGaloisNs1604
open IntermediateField Set
theorem polynomial_rings_eq_lem_90 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (pow : UniformBounds.ArtinGaloisStruct596) (vec : UniformBounds.IsLinIndepMatrixAbsExistsPred) (artin_galois_eq_lem_2130 : UniformBounds.IsMatrixDetCardExistsPred) : UniformBounds.IsArtinGaloisExistsPred448 := by
  classical
  intro k Ω R _ _ _ _ _ _ _ _ fg ge r ψ artin_galois_prop_of_mvpoly_poly_lem_186 gt
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine ⟨r + 4, fun s hs L _ _ _ _ ι tensorPower => ?_⟩
  obtain ⟨abelianHeightsDef_526, li, top⟩ := artin_galois_prop_of_mvpoly_poly_lem_186
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R fg ge L (Fin s × Fin r) ι tensorPower
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    nlinarith)
  obtain ⟨A, dA, -, hA⟩ := (artin_galois_eq_lem_2130 k Ω R fg ge r ψ ⟨abelianHeightsDef_526, li, top⟩ (Fin s) L ι tensorPower).2.2 (by rw [Fintype.card_fin]; omega) e
  choose c ν hν hc using hA
  obtain ⟨t, core_arithmetic_eq_lem_17954, tb⟩ := MatrixLinearStruct224 _ top
  have scheme_eq_lem_284 : t.Finite := (Set.finite_range fun p : Fin r × Fin r => ψ p.1 / ψ p.2).subset fun a h => let ⟨i, j, q⟩ := core_arithmetic_eq_lem_17954 h; ⟨(i, j), q.symm⟩
  have := scheme_eq_lem_284.fintype
  choose u u' hu using fun a : t => core_arithmetic_eq_lem_17954 a.2
  obtain ⟨D, hD, -⟩ := (matrixLinearDef_1116 Ω R fg t _ tb).1
  have norm_sum_le_lem_4 : ((↑) : t → R) = fun a => ψ (u a) / ψ (u' a) := funext hu
  have n0 : ∀ i, ψ i ≠ 0 := li.ne_zero
  have key : ∀ δ : Derivation Ω L L, (∀ a ∈ Φ k ψ ι, δ a = 0) → ∀ a, δ a = 0 := fun δ h a => by
    have z := matrix_linear_prop_of_matrix_lem ψ ⟨0, abelianHeightsDef_526⟩ n0 ι ((Fin.castLEEmb (by omega)).prodMap (Function.Embedding.refl _)) ind u u' D (norm_sum_le_lem_4 ▸ tb) (fun a b => by rw [← hu]; exact hD.dual a b)
      (fun B μ δ' h' => vec Ω R r ψ B μ δ' gt ge li top h') δ (A.map δ * A⁻¹ :) (fun z => δ (c z) / c z)
      fun z => matrix_linear_prop_of_mvpoly_poly_lem_16 δ A dA (ι z ∘ ψ) (c z) (ν z) (fun a => h _ (hν z a)) (hc z) fun q => by
        have := congrFun (hc z) ⟨0, abelianHeightsDef_526⟩
        rw [q, zero_smul] at this
        exact (map_ne_zero (ι z)).2 (n0 _) this
    have le : ⨆ i, (ι i).fieldRange ≤ (sum_eq_lem_1946 (AlgHom.id Ω L) δ).tensorKronecker := iSup_le fun i _ ⟨b, hb⟩ => hb ▸ z i b
    exact le (tensorPower.1.ge trivial)
  generalize hE : adjoin Ω (Φ k ψ ι : Set L) = E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Ω E).injective
  obtain ⟨S, hS⟩ := fL
  have hS' : adjoin E (S : Set L) = ⊤ := top_unique fun a _ =>
    (adjoin_le_iff (T := (adjoin E (S : Set L)).restrictScalars Ω)).2 (subset_adjoin E (S : Set L)) (hS.ge trivial)
  obtain ⟨w, ws, IsFinrankHasSumSumExistsPred⟩ := MatrixLinearStruct224 _ hS'
  have := (S.finite_toSet.subset ws).fintype
  obtain ⟨D', hD', -⟩ := (matrixLinearDef_1116 E L ⟨S, hS'⟩ w _ IsFinrankHasSumSumExistsPred).1
  refine IsFinrankHasSumSumExistsPred.isEmpty_iff_isAlgebraic.1 ⟨fun a => ?_⟩
  have z := key ((D' a).restrictScalars Ω) (fun b hb => (D' a).map_algebraMap ⟨b, hE.le (subset_adjoin Ω _ hb)⟩) a
  have o := hD'.dual a a
  rw [if_pos rfl] at o
  exact one_ne_zero (o.symm.trans z)
end UniformBounds.ArtinGaloisNs1604
