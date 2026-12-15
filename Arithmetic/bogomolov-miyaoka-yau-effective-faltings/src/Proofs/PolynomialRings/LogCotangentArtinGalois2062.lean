module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.PolynomialRings.PolynomialRingsNs174MvpolyPolyEq
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe
public import Proofs.PolynomialRings.PolynomialRingsNs1982MatrixLinearEq
public import Proofs.ArtinGalois.ArtinGaloisNs278MvpolyPolyCard
public import Proofs.CombinatoricsGraph.PolynomialRingsNs174Coeff2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs1216

namespace PolynomialRingsNs174

private theorem artin_galois_prop_lem_2062 {τ K : Type} [CommRing K] {e : ℕ} {x : K} (y : τ → K)
    (h : Exceptional e fun _ : Unit => x) : AlgOfSize e y x := by
  obtain ⟨p, hp, hb, hz⟩ := h
  refine ⟨rename (fun _ : Unit => (none : Option τ)) p, fun h0 => hp ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h0, map_zero])
  · rw [aeval_rename]
    exact hz

private theorem artin_galois_eq_lem_1952 {τ Ω : Type} [Field Ω] [CharZero Ω] {y : τ → Ω}
    (hy : AlgebraicIndependent ℚ y) {e : ℕ} {x : Ω} (hx : AlgOfSize e y x) (halg : IsAlgebraic ℚ x)
        :
    Exceptional e fun _ : Unit => x := by
  obtain ⟨p, hp, hb, hz⟩ := GeneratedCotangent.EffectiveForm.ArtinGaloisNs278.mvpoly_poly_ne_zero_lem_40 hy hx halg
  exact ⟨p, hp, hb, hz⟩

private theorem polynomial_rings_prop_lem (S : MatrixLinearNs708) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.E
    Ω] (e : S.E) :
    IsAlgebraic ℚ (algebraMap S.E Ω e) := by
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  exact (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
theorem polynomial_rings_eq_lem_1848 {G G' : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) (h_eq_hyp_9156 : PolynomialRingsNs788
    G G')
    (val_fld_1746 : PolynomialRingsNs394 G) (h_ne_zero_hyp_832 : PolynomialRingsNs1600 G) (S : MatrixLinearNs708) {g : ℕ} {θ : S.k} (hA : S.PolynomialRingsNs20 g θ)
        {n : ℕ}
    {u : S.G.CoreArithmeticNs62 S.E} {y : Fin (S.r + 1) → S.E} {b : Fin (S.r + 1)} (hn : n ≠ 0) (hng : n ≤ g)
        (h_eq_hyp_2426 : n • u = 0)
    (huy : u.ConvexMeasureNs74 y) (hyb : y b = 1) (l : Fin (S.r + 1)) : Exceptional (G' g) fun _ : Unit => y l :=
        by
  classical
  have hS := hA.1
  have hR : PolynomialRingsNs10.WittSubspaceNs60 G := hT.1.2.1
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h_step_hyp_53530 : S.r + 1 ≤ g := by obtain ⟨_, hD, -⟩ := hS; exact hD.2.2.2.1
  have hx : S.ω.IsAbelianHeightsEqZeroPred8 b y := ⟨hA.2.1 b, hyb, fun i => huy.mvpoly_poly_iff_lem_6 S.homogeneous i⟩
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, h_le_hyp_11988, hξ, -, hbasis, hsize, hspec, h_eq_hyp_1274⟩ :=
    PolynomialRingsNs1982.IdealPrimeStruct24 hG h_eq_hyp_9156 S hS
      (σ := (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1)) S.k))
      (fun i => i.elim) hx (fun i => i.elim) le_rfl
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  have hS' : S.PolynomialRingsNs1340 m θ := hS.mono hgm
  have hy : AlgebraicIndependent ℚ fun t : T => ξ t := (S.artin_galois_iff_lem_510 _).1 hbasis.1
  have h_le_hyp_8048 : m ≤ G m := (hG.core_arithmetic_le_lem_36 m).le
  obtain ⟨P, hP⟩ : ∃ P : S.G.CoreArithmeticNs62 Ω, P.ConvexMeasureNs74 ξ :=
    CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous hξ.2.2 ⟨b, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have h_finrank_hyp_70 : T.card ≤ m := (T.card_le_univ.trans (by simp)).trans (h_step_hyp_53530.trans hgm)
  obtain ⟨o₁, z, -, h_step_hyp_37784, hzs⟩ := val_fld_1746 S m θ hS' Ω T (fun t : T => ξ t) 0 (fun _ => P) (fun _ => ξ)
    (fun _ => (n : ℤ)) (by simpa using h_finrank_hyp_70)
    hbasis.1 (fun _ => ⟨hP, by simp only [Int.natAbs_natCast]; omega, hsize⟩)
  rw [Fin.sum_univ_one, natCast_zsmul] at h_step_hyp_37784
  obtain ⟨o₂, c, hc, hc0, hcs⟩ := S.polynomial_rings_exists_lem_668 hR hS' hy hP hP hsize hsize
  rw [sub_self] at hc0
  obtain ⟨e, he⟩ := polynomial_rings_eq_lem_1312 S hc0 hc.2.1
  have : IsEmpty (∅ : Finset (Fin (S.r + 1))) := ⟨fun t => Finset.notMem_empty _ t.2⟩
  have h_eq_hyp_6796 : S.PolynomialRingsNs1212 (G m) (0 : S.G.CoreArithmeticNs62 Ω) o₂ c ∅ := by
    refine ⟨hc, hc0, algebraicIndependent_empty_type, fun l => artin_galois_prop_lem_2062 _ ?_⟩
    refine artin_galois_eq_lem_1952 hy (hcs l) ?_
    rw [← he l]
    exact polynomial_rings_prop_lem S (e l)
  have h_le_hyp_7904 : G (G m) ≤ G^[50] m := hG.core_arithmetic_le_lem_2330 (i := 2) (by norm_num) le_rfl
  have hgen : General (G (G m)) ξ T y := by
    refine polynomial_rings_prop_of_mvpoly_poly_lem_750 hspec hbasis.1 fun H hH coeff_ne_zero_of_val_lem => ?_
    have h := h_eq_hyp_1274 (rename some H) ((hH.rename _).mono h_le_hyp_7904) (by rw [aeval_rename]; exact coeff_ne_zero_of_val_lem)
    rwa [aeval_rename] at h
  obtain ⟨q, hq, hq'⟩ := mvpoly_poly_eq_lem_2052 S hspec (a := X) (P := P) (p := u) (by simpa using hP)
    (by simpa using huy) n
  have hloc : n • u ∈ S.abelianHeightsDef_224 (0 : S.G.CoreArithmeticNs62 Ω) := by rw [h_eq_hyp_2426]; exact polynomial_rings_mem_lem_366 S
  have hcard : Fintype.card (Fin (S.r + 1)) ≤ G m := by simp only [Fintype.card_fin]; omega
  have h0 := h_ne_zero_hyp_832 S (G m) Ω Ω (0 : S.G.CoreArithmeticNs62 Ω) o₂ c ∅ (by omega) h_eq_hyp_6796 (Fin (S.r + 1)) ξ T y hcard
    hbasis.1
    hgen (n • P) (n • u) q z hq hq' h_step_hyp_37784 hzs hloc
  have h_le_hyp_10786 : n • P = 0 := polynomial_rings_eq_zero_lem_498 S h0
  have halg := polynomial_rings_prop_lem_482 S hP hξ hn h_le_hyp_10786 l
  obtain ⟨t, ht⟩ : ∃ t, algebraMap S.E Ω t = ξ l :=
    RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one S.E (ξ l)
    (IsAlgClosed.degree_eq_one_of_irreducible S.E (minpoly.irreducible halg.isIntegral)))
  have polynomial_rings_le_lem_1006 : y l = t := by
    have h := hspec (X l - C t) (by rw [map_sub, aeval_X, aeval_C, ht, sub_self])
    rwa [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
  obtain ⟨p, hp, hpb, hpz⟩ :=
    artin_galois_eq_lem_1952 hy (hsize l) (by rw [← ht]; exact polynomial_rings_prop_lem S t)
  refine ⟨p, hp, hpb.mono ((hG.core_arithmetic_le_lem_262 50 m).trans h_le_hyp_11988), ?_⟩
  rw [polynomial_rings_le_lem_1006]
  apply (algebraMap S.E Ω).injective
  rw [map_zero, ← hpz, ← ht, ← aeval_algebraMap_apply]
  rfl

end PolynomialRingsNs174

open PolynomialRingsNs174 in
theorem polynomial_rings_eq_lem_6556 : PolynomialRingsNs174 := by
  intro G G' G'' matrix_eq_zero_lem_168 hJ' hT h_eq_hyp_9156 val_fld_1746 h_ne_zero_hyp_832 S g θ hA
  have hG' : CoreArithmeticNs3170 G' := hJ'.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨V, hVc, hV⟩ := combinatorics_graph_eq_of_card_lem_16 hG' (G' g) S.E
  have h3 : G'^[3] g ≤ G'' g := by
    have h1 : 3 ≤ G'^[99] g :=
      le_trans (by norm_num) ((hG'.core_arithmetic_le_lem_2840 g).trans (hG'.core_arithmetic_le_lem_2330 (by norm_num) le_rfl))
    exact (hG'.core_arithmetic_le_lem_3712 h1).trans (by simpa using hJ'.2 g)
  have h1 : G' g ≤ G'' g := (hG'.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl).trans h3
  refine ⟨V, ⟨hVc.trans h3, fun t ht => ((hV t).1 ht).mono h1⟩, ?_⟩
  intro n u y b hn hng h_eq_hyp_2426 huy hyb l
  exact (hV _).2 (polynomial_rings_eq_lem_1848 matrix_eq_zero_lem_168.1 hT h_eq_hyp_9156 val_fld_1746 h_ne_zero_hyp_832 S hA hn hng h_eq_hyp_2426 huy hyb l)

end Corollaries.LogCotangent
