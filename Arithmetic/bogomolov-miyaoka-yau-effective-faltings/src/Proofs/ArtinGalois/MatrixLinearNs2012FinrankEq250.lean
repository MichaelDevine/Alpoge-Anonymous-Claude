import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134
import Proofs.SchemesCurves.SchemesCurvesNs522PolynomialRingsIff

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V Module IntermediateField Filter
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SchemesCurvesNs522

namespace ArtinGaloisNs2606

section
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]

theorem finrank_eq_lem_250 (h : ConvexMeasureNs280) (n : ℕ) (hn : 2 * genus K L ≤ n) :
    ∃ x : L, Transcendental K x ∧ finrank K⟮x⟯ L = n + 1 := by
  classical
  obtain ⟨t, ht, -⟩ := CoreArithmeticNs2252.ex (k := K) (F := L)
  obtain ⟨P, -⟩ := prime_spectrum_ideal_prop_lem ht 0
  have a := (h K L).1 (Finsupp.single P (n : ℤ)) (by rw [Finsupp.degree_single]; omega)
  have b := (h K L).1 (Finsupp.single P (n + 1 : ℤ)) (by rw [Finsupp.degree_single]; omega)
  rw [Finsupp.degree_single] at a b
  have le : matrixDef_200 (Finsupp.single P (n : ℤ)) ≤ matrixDef_200 (Finsupp.single P (n + 1 : ℤ)) :=
    artin_galois_le_lem_3462 (Finsupp.single_le_single.2 (by omega))
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := SetLike.exists_of_lt (le.lt_of_ne fun e => by
    rw [tensorLiouvilleDef_12, ← e, ← tensorLiouvilleDef_12] at b
    omega)
  have x0 : x ≠ 0 := fun e => core_arithmetic_le_lem_5742 (e ▸ zero_mem _)
  rw [artin_galois_iff_lem_798 x0] at x1 core_arithmetic_le_lem_5742
  have off : ∀ Q ≠ P, 0 ≤ Q.nat_deg_exists_lem x := fun Q q => by simpa [Finsupp.single_eq_of_ne q] using x1 Q
  have o : P.nat_deg_exists_lem x = -(n + 1) := by
    have := x1 P
    rw [Finsupp.single_eq_same] at this
    by_contra c
    refine core_arithmetic_le_lem_5742 fun Q => ?_
    rcases eq_or_ne Q P with rfl | q
    · rw [Finsupp.single_eq_same]; omega
    · simpa [Finsupp.single_eq_of_ne q] using off Q q
  have tr : Transcendental K x := artin_galois_iff_lem_116.2 fun ⟨c, e⟩ => by
    rw [← e, P.artin_galois_ne_zero_lem_566] at o
    omega
  have e : (val_iff_lem_160 K x)⁻ = Finsupp.single P (n + 1 : ℤ) := Finsupp.ext fun Q => by
    change (val_iff_lem_160 K x Q)⁻ = _
    rw [supp_eq_lem_4]
    rcases eq_or_ne Q P with rfl | q
    · rw [Finsupp.single_eq_same, o, negPart_neg, posPart_eq_self.2 (by omega)]
    · rw [Finsupp.single_eq_of_ne q, negPart_eq_zero.2 (off Q q)]
  have := finrank_deg_eq_lem_2 tr
  rw [e, Finsupp.degree_single] at this
  exact ⟨x, tr, by omega⟩

theorem prod_eq_zero_of_coeff_lem (h : ConvexMeasureNs280) : ∃ x y : L, Transcendental K x ∧ finrank K⟮x⟯ L ≤ 2 * genus K L + 2 ∧
    (val_iff_lem_160 K y)⁻.degree ≤ (2 * genus K L + 2 : ℕ) ∧ K⟮x, y⟯ = ⊤ := by
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := finrank_eq_lem_250 (K := K) (L := L) h _ le_rfl
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := finrank_eq_lem_250 (K := K) (L := L) h _ (Nat.le_succ _)
  refine ⟨x, y, x1, by omega, by rw [finrank_deg_eq_lem_2 core_arithmetic_le_lem_1694, y2], finrank_eq_one_iff_eq_top.1 ?_⟩
  have a := finrank_dvd_of_le_left (adjoin.mono K {x} {x, y} (by simp))
  have b := finrank_dvd_of_le_left (adjoin.mono K {y} {x, y} (by simp))
  rw [core_arithmetic_le_lem_5742] at a
  rw [y2] at b
  exact Nat.dvd_one.1 ((Nat.dvd_add_right a).1 b)

end

theorem artin_galois_prop_lem_1954 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {x : Ω} (tr : Transcendental K x)
    (F : IntermediateField K⟮x⟯ Ω) [FiniteDimensional K⟮x⟯ F] : CoreArithmeticNs2252 K (F.restrictScalars K) := by
  let L : IntermediateField K Ω := F.restrictScalars K
  let t : L := ⟨x, F.algebraMap_mem (AdjoinSimple.gen K x)⟩
  have tt : Transcendental K t := (transcendental_algebraMap_iff (algebraMap L Ω).injective).1 tr
  have e0 : K⟮t⟯.map L.val = K⟮x⟯ := by rw [adjoin_map]; simp [t]
  exact ⟨t, tt, Module.Finite.of_equiv_equiv (A₁ := K⟮x⟯) (B₁ := F)
    ((K⟮t⟯.equivMap L.val).trans (equivOfEq e0)).symm.toRingEquiv (RingEquiv.refl _) (by
      ext a
      obtain ⟨a, rfl⟩ := ((K⟮t⟯.equivMap L.val).trans (equivOfEq e0)).surjective a
      exact congrArg (fun z : K⟮t⟯ => ((z : L) : Ω)) (AlgEquiv.symm_apply_apply _ a))⟩

end ArtinGaloisNs2606

open ArtinGaloisNs2606 in
theorem artin_galois_eq_lem_7144 (h : WittSubspaceStruct248) : MatrixLinearNs2012.Core := by
  classical
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hψ _ _ _ _ g hg
  choose x y x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 top using fun k => prod_eq_zero_of_coeff_lem (K := E k) (L := L k) h.IsAbsExistsPred204
  simp only [hg] at core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694
  have tr := (core_arithmetic_eq_lem_13762.val_fld_2288 𝒰 E L K Ω e ℓ he hl hψ x x1).1
  have alg : ∀ (n : ℕ) (w : ∀ k, L k), (∀ᶠ k in 𝒰, (val_iff_lem_160 (E k) (w k))⁻.degree ≤ n) → IsAlgebraic K⟮ℓ x⟯ (ℓ w) := by
    intro n w hw
    by_cases ev : ∀ᶠ k in 𝒰, w k ∈ Set.range (algebraMap (E k) (L k))
    · have : ∀ k, ∃ a, w k ∈ Set.range (algebraMap (E k) (L k)) → algebraMap (E k) (L k) a = w k := fun k => by
        by_cases c : w k ∈ Set.range (algebraMap (E k) (L k))
        · exact c.imp fun _ a _ => a
        · exact ⟨0, fun c' => (c c').elim⟩
      choose a ha using this
      rw [← (SchemesCurvesNs528.polynomial_rings_iff_of_mvpoly_poly_lem hl).2 (ev.mono ha), ← hψ]
      exact (isAlgebraic_algebraMap _).tower_top _
    rw [← Ultrafilter.eventually_not] at ev
    let N := max n (2 * g + 2)
    have : ∀ k, ∃ G : MvPolynomial (Fin 2) (E k), (G ≠ 0 ∧ G.totalDegree ≤ 2 * N) ∧ ((∀ j,
        Transcendental (E k) (![x, w] j k) ∧ FiniteDimensional (E k)⟮![x, w] j k⟯ (L k) ∧
        finrank (E k)⟮![x, w] j k⟯ (L k) ≤ N) → MvPolynomial.aeval (fun j => ![x, w] j k) G = 0) := fun k => by
      by_cases c : ∀ j, Transcendental (E k) (![x, w] j k) ∧ FiniteDimensional (E k)⟮![x, w] j k⟯ (L k) ∧
        finrank (E k)⟮![x, w] j k⟯ (L k) ≤ N
      · obtain ⟨G, a1, a2, a3⟩ := core_arithmetic_eq_lem_13762.val_fld_1840 _ _ _ _ c
        exact ⟨G, ⟨a1, a2⟩, fun _ => a3⟩
      · exact ⟨1, ⟨one_ne_zero, by simp⟩, fun c' => (c c').elim⟩
    choose G g1 g2 using this
    obtain ⟨G', a1, -, -, polynomial_rings_le_lem_1128⟩ := core_arithmetic_eq_lem_13762.val_fld_606 𝒰 E L K Ω e ℓ he hl hψ _ G g1
    refine ((core_arithmetic_eq_lem_13762.val_fld_1536 K Ω 0 (fun i => ℓ (![x, w] i)) G').2 0 tr).1 a1 ((polynomial_rings_le_lem_1128 _).trans ((hl.2 _).2 ?_)) 1
    filter_upwards [ev, hw] with k a b
    have t := artin_galois_iff_lem_116.2 a
    rw [finrank_deg_eq_lem_2 t, Nat.cast_le] at b
    exact g2 k (Fin.forall_fin_two.2 ⟨⟨x1 k, separable_exists_lem_6 (x1 k), (core_arithmetic_le_lem_5742 k).trans (le_max_right _ _)⟩, t, separable_exists_lem_6 t,
      b.trans (le_max_left _ _)⟩)
  have ay := alg _ y (.of_forall core_arithmetic_le_lem_1694)
  let F : IntermediateField K⟮ℓ x⟯ Ω := K⟮ℓ x⟯⟮ℓ y⟯
  have fin : FiniteDimensional K⟮ℓ x⟯ F := adjoin.finiteDimensional ay.isIntegral
  have hx : ℓ x ∈ F.restrictScalars K := F.algebraMap_mem (AdjoinSimple.gen K (ℓ x))
  have cl : ∀ z, IsAlgebraic K⟮ℓ x⟯ z → z ∈ F.restrictScalars K := fun z hz => by
    refine (sup_le (adjoin_simple_le_iff.2 hx) (adjoin_le_iff.2 (Set.range_subset_iff.2 ?_)) : _ ≤ F.restrictScalars K)
      (core_arithmetic_eq_lem_13762.val_fld_2592 𝒰 E L K Ω e ℓ he hl hψ x (2 * g + 2) 2 ![x, y]
        (fun k => ⟨x1 k, separable_exists_lem_6 (x1 k), core_arithmetic_le_lem_5742 k, top_le_iff.1 ((top k).ge.trans (adjoin.mono _ _ _ ?_))⟩)
        (Fin.forall_fin_two.2 ⟨isAlgebraic_algebraMap (AdjoinSimple.gen K (ℓ x)), ay⟩) z hz)
    · exact Fin.forall_fin_two.2 ⟨hx, mem_adjoin_simple_self K⟮ℓ x⟯ (ℓ y)⟩
    · exact Set.pair_subset ⟨0, rfl⟩ ⟨1, rfl⟩
  exact ⟨F.restrictScalars K, artin_galois_prop_lem_1954 tr F, fun z hz => cl z ((show IsAlgebraic F z from hz).restrictScalars _),
    fun n w hw => cl _ (alg n w hw)⟩

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
