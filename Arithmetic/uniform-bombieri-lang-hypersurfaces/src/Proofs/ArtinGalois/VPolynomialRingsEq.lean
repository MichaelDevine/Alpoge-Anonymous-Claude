import Proofs.PolynomialRings.VArtinGaloisNs2734
import Proofs.MatrixLinear.VDetExists6
import Proofs.MatrixLinear.ArtinGaloisNs1604MatrixLinearNs1910

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.MatrixLinearNs338.V
open IntermediateField GT ArtinGaloisNs3042 Set UniformBounds UniformBounds.ArtinGaloisNs1604
open Fintype (card)
theorem polynomial_rings_eq_lem_90 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (pow : UniformBounds.ArtinGaloisStruct596) (vec : UniformBounds.IsLinIndepMatrixAbsExistsPred) (artin_galois_eq_lem_2130 : UniformBounds.IsMatrixDetCardExistsPred) : UniformBounds.IsSubmodulePropPred4 fun k Ω R _ _ _ _ _ r ψ => GeneralType Ω R → ∀ s ≥ r + 4, IsMatrixLinearPropPred30 k Ω R (Fin s × Fin r) fun L _ _ _ _ ι =>
    Algebra.IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) L := by
  classical
  intro k Ω R _ _ _ _ _ _ _ _ fg ge r ψ artin_galois_prop_of_mvpoly_poly_lem_186 gt s hs L _ _ _ _ ι tensorPower
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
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
theorem core_arithmetic_le_lem_602 (core_arithmetic_eq_lem_24382 : UniformPoints2.W.IsProdLePred8) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] {s s' : ℕ} {z : σ → K} (h : UniformPoints2.V.MatrixLinearNs466 k s z) (l : s ≤ s') : UniformPoints2.V.MatrixLinearNs466 k s' z :=
  let ⟨a, b, c, θ, d, e⟩ := h; ⟨a.trans l, b, c.trans l, θ, d, ((core_arithmetic_eq_lem_24382 k K _ _ z ![θ] s s').2.1 e).1 l⟩
theorem combinatorics_graph_eq_lem_5914 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (rel : UniformBounds.MvpolyPolyStruct108) (pow : UniformBounds.ArtinGaloisStruct596) (artin_galois_exists_lem_598 : UniformBounds.IsTotDegExistsPred4) (polynomial_rings_eq_lem_3206 : UniformBounds.IsMatrixLinearEqPred1966) (artin_galois_eq_lem_2130 : UniformBounds.IsMatrixDetCardExistsPred) (vec : UniformBounds.IsLinIndepMatrixAbsExistsPred) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (core_arithmetic_eq_lem_24382 : UniformPoints2.W.IsProdLePred8) (abelian_heights_lt_lem_46 : UniformPoints2.V.IsFinrankLePred58) (rev : UniformPoints2.V.IsMvpolyPolyTotDegExistsPred14)
    (linear_recurrence_exists_of_abs_lem : UniformPoints2.V.MatrixAbsStruct2) : UniformPoints2.V.IsPolynomialRingsEqPred1350 := by
  obtain ⟨MatrixLinearNs1104, d1, d2⟩ := abelian_heights_lt_lem_46
  obtain ⟨ComplexAnalyticNs34, v1, v2⟩ := rev
  obtain ⟨CP, p1, p2⟩ := linear_recurrence_exists_of_abs_lem
  intro k _ _ s hb Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_hyp_28236 tb polynomial_rings_iff_lem_218 ge gt sz
  obtain ⟨m, hm, m1, r, ψ, bi, hψ, hg⟩ := hb Ω R τ κ t y D h_step_hyp_28236 tb polynomial_rings_iff_lem_218 ge gt
  have := UniformBounds.submoduleDef_248 k Ω
  have cd : card τ + card κ ≤ s := Fintype.card_sum.symm.trans_le sz.1
  have hr : r ≤ MatrixLinearNs1104 (s + m) := (artinGaloisDef_56 (matrix_linear_eq_lem_10882 Ω R polynomial_rings_iff_lem_218.fg κ y D polynomial_rings_iff_lem_218 m).1 bi.2.1 hψ).trans
    (d2 _ Ω R polynomial_rings_iff_lem_218.fg κ y D polynomial_rings_iff_lem_218 (core_arithmetic_le_lem_602 core_arithmetic_eq_lem_24382 (p2 s k Ω R τ κ t y D h_step_hyp_28236 tb polynomial_rings_iff_lem_218 ge gt sz).1 (Nat.le_add_right _ _)) m (Nat.le_add_left _ _)).1
  obtain ⟨i, hi, h⟩ := fin matrixLinearDef_1116 rel pow artin_galois_exists_lem_598 polynomial_rings_eq_lem_3206 artin_galois_eq_lem_2130 h_step_hyp_28236 tb polynomial_rings_iff_lem_218.fg polynomial_rings_iff_lem_218.tb ge hm (range_comp_subset_range _ _) bi hg (N₀ := s + m + (s + card τ + 1) * m + r + 4) (Nat.le_add_left _ _)
    (fun N => ComplexAnalyticNs34 (CP (N * N) + CP (N * N) * MatrixLinearNs1104 (CP (N * N) + N))) fun N hN A _ F e B _ _ _ _ j pj => by
      have := UniformBounds.submoduleDef_248 k F
      refine ⟨polynomial_rings_eq_lem_90 matrixLinearDef_1116 pow vec artin_galois_eq_lem_2130 F Ω R polynomial_rings_iff_lem_218.fg ge r ψ bi gt N (by omega) B j pj, fun D' f' u core_arithmetic_eq_lem_19620 hu => ?_⟩
      have : Nonempty (Fin N × Fin r) := ⟨⟨0, by omega⟩, ⟨0, bi.1⟩⟩
      have s1 := (p2 (N * N) k Ω R τ κ t y D h_step_hyp_28236 tb polynomial_rings_iff_lem_218 ge gt (core_arithmetic_le_lem_602 core_arithmetic_eq_lem_24382 sz (le_trans (by omega) (Nat.le_mul_self N)))).2 (Fin N × Fin r)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.mul_le_mul_left _ (by omega)) A
      rw [← e] at s1
      replace s1 : UniformPoints2.V.MatrixLinearNs466 F (CP (N * N)) (Z (fun i : ↥Aᶜ => t i) y j) := s1 B j pj
      generalize Z (fun i : ↥Aᶜ => t i) y j = z at s1 f' hu ⊢
      generalize CP (N * N) = P at s1 ⊢
      have s2 : ∀ i, UniformPoints2.W.AbelianHeightsNs490 F z (MatrixLinearNs1104 (P + N)) ![u i] := fun i => by
        obtain ⟨g, g', a, a', q⟩ := hu i
        have l : ∀ O : ValuationSubring B, ht z O ^ ((s + card τ + 1) * m) ≤ ht z O ^ (P + N) := fun O => pow_le_pow_right' (artin_galois_le_lem_100 _ _) (by omega)
        exact q ▸ (d2 _ F B f'.fg _ z D' f' (core_arithmetic_le_lem_602 core_arithmetic_eq_lem_24382 s1 (Nat.le_add_right P N)) m (by omega)).2 g g' (fun O o => (a O o).mono (l O)) fun O o => (a' O o).mono (l O)
      obtain ⟨p, θ, χ, a1, a2, a3, ⟨φ, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩, polynomial_rings_exists_lem_148⟩ := v2 (P + P * MatrixLinearNs1104 (P + N)) F B _ z u (core_arithmetic_le_lem_602 core_arithmetic_eq_lem_24382 s1 (Nat.le_add_right _ _)) core_arithmetic_eq_lem_19620
        (((core_arithmetic_eq_lem_24382 F B _ _ z u _ _).2.1 ((core_arithmetic_eq_lem_24382 F B _ _ z u _ 0).2.2.1 s2).1).1 ((Nat.mul_le_mul_right _ s1.1).trans (Nat.le_add_left _ _)))
      exact ⟨p, θ, φ, χ, fun q => a1 (core_arithmetic_eq_lem_19620.1 (q.trans (map_zero _).symm)), a2, a3, polynomial_rings_le_lem_1128, fun O o => ⟨polynomial_rings_le_lem_1056 O o, polynomial_rings_exists_lem_148 O o⟩⟩
  exact ⟨_, Nat.mul_pos (lt_of_lt_of_le (by omega) (polynomial_rings_le_lem_384 _ hm _ _ _)) bi.1, core_arithmetic_lt_lem_330 p1 d1 v1 cd hm m1 hr hi, h⟩
end UniformPoints2.MatrixLinearNs338.V
