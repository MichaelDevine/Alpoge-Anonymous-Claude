module
public import Proofs.ArtinGalois.PolynomialRingsNs1904SubmoduleMem298
public import Proofs.WittSubspace.PolynomialRingsNs1904WittSubspaceEqPart3
public import Proofs.CombinatoricsGraph.PolynomialRingsNs1904CombinatoricsGraphEq
public import Proofs.ArtinGalois.PolynomialRingsNs1904ArtinGaloisDvd
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRingsEqPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : AlgOfSize a y x)
    (hab : a ≤ b) : AlgOfSize b y x :=
  h.imp fun _ hH => ⟨hH.1, (combinatorics_graph_eq_lem_6106 _ Unit a b _ 0).1 hab hH.2.1, hH.2.2⟩

private theorem artin_galois_prop_lem_1888 {E : ArtinGaloisNs758} {a b : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : E.ConvexMeasureNs1988 a w) (hab : a ≤ b) :
    E.ConvexMeasureNs1988 b w :=
  ⟨h.1.trans hab, h.2.1.trans hab, fun l => artin_galois_prop_lem_3028 (h.2.2 l) hab⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : PolynomialRingsNs1488 a q)
    (hab : a ≤ b) : PolynomialRingsNs1488 b q :=
  ⟨h.1.trans hab, fun k => (combinatorics_graph_eq_lem_6106 _ Unit a b _ 0).1 hab (h.2 k)⟩

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) {b : ℕ} (hb : 1 ≤ b) : AlgOfSize b y 0 := by
  refine ⟨X none, X_ne_zero _, (combinatorics_graph_eq_lem_6106 _ Unit 1 b _ 0).1 hb ((combinatorics_graph_eq_lem_6106 _ Unit 1 1 0 0).2.2.1 none), ?_⟩
  simp

private theorem matrix_linear_prop_lem_456 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_mem_hyp_2498 : PolynomialRingsNs10.CoreArithmeticNs1630 G) (E : ArtinGaloisNs758) {b n : ℕ} {x : E.K}
    (hx : AlgOfSize b E.y x) (hn : n ≤ b) : AlgOfSize (G^[2] b) E.y ((n : E.K) * x) := by
  have hn' : AlgOfSize (G b) E.y ((n : ℤ) : E.K) :=
    (h_mem_hyp_2498 E b x x hx hx).2.2.2.2.2 n (by simpa using hn.trans Nat.lt_two_pow_self.le)
  rw [Int.cast_natCast] at hn'
  exact (h_mem_hyp_2498 E (G b) _ _ hn' (artin_galois_prop_lem_3028 hx (hG.core_arithmetic_le_lem_36 b).le)).2.1

private theorem mvpoly_poly_eq_zero_lem_218 {x : WittSubspaceStruct322 g} {b c k : ℕ} (core_arithmetic_exists_lem_758 : 0 < k) (hk : k ^ b ≤ 2 ^ c)
    {q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℤ)} (hqm : q.Monic) (hqb : PolynomialRingsNs1488 b q)
    (hq : q.eval₂ (eval₂Hom (Int.castRingHom (WittSubspaceStruct322 g)) (wittSubspaceDef_198 M)) x = 0) :
    ∃ q' : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℤ), q'.Monic ∧ PolynomialRingsNs1488 (b + c) q' ∧
      q'.eval₂ (eval₂Hom (Int.castRingHom (WittSubspaceStruct322 g)) (wittSubspaceDef_198 M)) ((k : WittSubspaceStruct322 g) * x) = 0 := by
  refine ⟨q.scaleRoots (k : MvPolynomial (CoreArithmeticNs3768 g M) ℤ), (Polynomial.monic_scaleRoots_iff _).mpr hqm,
    ⟨?_, fun i => ?_⟩, ?_⟩
  · rw [Polynomial.natDegree_scaleRoots]
    exact hqb.1.trans (Nat.le_add_right _ _)
  · rw [Polynomial.coeff_scaleRoots, ← map_natCast (C : ℤ →+* MvPolynomial (CoreArithmeticNs3768 g M) ℤ), ← map_pow]
    refine (combinatorics_graph_eq_lem_6106 _ Unit b c _ _).2.2.2.2.2.2.1 (hqb.2 i) ((combinatorics_graph_eq_lem_6106 _ Unit c c 0 0).2.2.2.1 _ ?_)
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.pow_le_pow_right core_arithmetic_exists_lem_758 ((Nat.sub_le _ _).trans hqb.1)).trans hk
  · simpa using Polynomial.scaleRoots_eval₂_eq_zero (eval₂Hom (Int.castRingHom (WittSubspaceStruct322 g)) (wittSubspaceDef_198 M))
      (s := (k : MvPolynomial (CoreArithmeticNs3768 g M) ℤ)) hq

private theorem sum_lt_lem_68 {α : Type} [AddCommMonoid α] (f : ℕ → α) (a b : ℕ) :
    ∑ d ∈ Finset.range a, (if d < b then f d else 0) = ∑ d ∈ Finset.range (min a b), f d := by
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp [lt_min_iff]

private theorem matrix_linear_prop_lem_2582 {L : Type} [Field L] [Algebra ℚ L] {R S : Subalgebra ℚ L}
    (h : ∀ a ∈ S, IsIntegral R a) {x : L} (hx : IsIntegral S x) : IsIntegral R x := by
  let f : S →+* integralClosure R L := (algebraMap S L).codRestrict (integralClosure R L) fun a => h a a.2
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hx
  exact isIntegral_trans x ⟨p.map f, matrix_linear_eq_lem_7668.map _, by rwa [Polynomial.eval₂_map]⟩

private theorem polynomial_rings_prop_lem_1866 {L : Type} [Field L] [Algebra ℚ L] {R : Subalgebra ℚ L} {x : L} (hx : x ∈ R) :
    IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

private theorem witt_subspace_mem_lem_544 {S : Subalgebra ℚ (WittSubspaceStruct322 g)} {x : WittSubspaceStruct322 g} {n : ℕ}
    (hn : 0 < n) (h : (n : WittSubspaceStruct322 g) * x ∈ S) : x ∈ S := by
  have hn' : (n : WittSubspaceStruct322 g) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (WittSubspaceStruct322 g))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn.ne')
  have h' := S.smul_mem h ((n : ℚ)⁻¹)
  rwa [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ hn'] at h'

private theorem witt_subspace_prop_lem_802 :
    Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M)) ≤ matrixLinearDef_674 g M :=
  Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨matrixSumMatrixDef_10 M a, matrix_linear_mem_lem_1004 M a, rfl⟩)

private theorem witt_subspace_prop_lem_734 {r : combinatoricsGraphDef_64 g}
    (hr : r ∈ Algebra.adjoin ℚ (Set.range (matrixSumMatrixDef_10 (g := g) M))) :
    algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) r ∈ Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M)) := by
  set f := IsScalarTower.toAlgHom ℚ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
  have h : f r ∈ (Algebra.adjoin ℚ (Set.range (matrixSumMatrixDef_10 (g := g) M))).map f :=
    Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_mono ?_ h
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, rfl⟩

private theorem witt_subspace_prop_of_submodule_lem_8 {s : Finset (combinatoricsGraphDef_64 g)}
    (hs : (IsAbsMemPred30 g M : Set (combinatoricsGraphDef_64 g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (matrixSumMatrixDef_10 (g := g) M))) (s : Set (combinatoricsGraphDef_64 g)))
    (N : Submodule (Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M))) (WittSubspaceStruct322 g))
    (hN : ∀ F ∈ s, algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F ∈ N) {y : WittSubspaceStruct322 g}
    (hy : y ∈ matrixLinearDef_674 g M) : y ∈ N := by
  obtain ⟨F, hF, rfl⟩ := Subalgebra.mem_map.mp hy
  have hF' : F ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (matrixSumMatrixDef_10 (g := g) M))) (s : Set _) := by
    rw [← SetLike.mem_coe, ← hs]; exact hF
  clear hF hy
  induction hF' using Submodule.span_induction with
  | mem x hx => exact hN x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact N.smul_mem (⟨_, witt_subspace_prop_lem_734 a.2⟩ : Algebra.adjoin ℚ _) hx

private theorem witt_subspace_prop_lem_174 (hfin : IsSubmoduleExistsPred54 g M) {x : WittSubspaceStruct322 g}
    (hx : x ∈ matrixLinearDef_674 g M) : IsIntegral (Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M))) x := by
  classical
  obtain ⟨s, hs⟩ := hfin
  set h_eq_hyp_4540 := Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M))
  set f := IsScalarTower.toAlgHom ℚ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
  set N : Submodule h_eq_hyp_4540 (WittSubspaceStruct322 g) := Submodule.span h_eq_hyp_4540 (f '' (s : Set (combinatoricsGraphDef_64 g)))
  have hsub₁ : ∀ y ∈ matrixLinearDef_674 g M, y ∈ N := fun y hy =>
    witt_subspace_prop_of_submodule_lem_8 hs N (fun F hF => Submodule.subset_span ⟨F, hF, rfl⟩) hy
  have h_mem_hyp_3648 : ∀ y ∈ N, y ∈ matrixLinearDef_674 g M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hFs, rfl⟩ := hx
      exact Subalgebra.mem_map.mpr ⟨F, by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span hFs, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def]
      exact mul_mem (witt_subspace_prop_lem_802 a.2) hx
  refine isIntegral_of_smul_mem_submodule N ?_ ⟨s.image f, by rw [Finset.coe_image]⟩ x
    fun n hn => hsub₁ _ (mul_mem hx (h_mem_hyp_3648 n hn))
  exact fun h => one_ne_zero ((Submodule.mem_bot _).mp (h ▸ hsub₁ 1 (one_mem _)))

private theorem linear_recurrence_mem_lem_58 (o : Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M))) :
    polynomialRingsDef_1114 g M o ∈ matrixLinearDef_674 g M := by
  rcases o with _ | a | f | E
  · exact Subalgebra.mem_map.mpr ⟨_, matrix_linear_mem_lem_1524 M, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, matrix_linear_mem_lem_1004 M a, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, matrix_linear_mem_lem_1772 M f, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, matrix_linear_mem_lem_2110 M E, rfl⟩

private theorem mvpoly_poly_eq_lem_2422 (P : PolynomialRingsNs1208 g M) (q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℤ))
    (y : P.η) : aeval P.wittSubspaceDef_824 (q.eval₂ (rename Sum.inl).toRingHom (X (.inr y) : MvPolynomial P.WittSubspaceNs16 ℤ)) =
      q.eval₂ (eval₂Hom (Int.castRingHom (WittSubspaceStruct322 g)) (wittSubspaceDef_198 M)) (P.gen y) := by
  have hφ : ((aeval P.wittSubspaceDef_824 : MvPolynomial P.WittSubspaceNs16 ℤ →ₐ[ℤ] WittSubspaceStruct322 g) : MvPolynomial P.WittSubspaceNs16 ℤ →+* WittSubspaceStruct322 g).comp
      (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (WittSubspaceStruct322 g)) (wittSubspaceDef_198 M) :=
    MvPolynomial.ringHom_ext (fun c => by simp) (fun a => by simp [PolynomialRingsNs1208.wittSubspaceDef_824])
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, hφ, AlgHom.coe_toRingHom, aeval_X]
  rfl

theorem matrix_linear_prop_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : IsWittSubspaceEqPred448 G) (hF : IsWittSubspaceMemPred6) (h_step_hyp_58940 : IsWittSubspaceExistsPred62 g M)
    {s : ℕ} (hs : g + M ≤ s) (hw : WittSubspaceStruct272 s (wittSubspaceDef_970 g M)) : ∃ P : PolynomialRingsNs1208 g M, PolynomialRingsNs894 P (G^[12] s) := by
  classical
  obtain ⟨τ, hτ, y, hy, h_card_le_hyp_136, h_step_hyp_22222, hsize⟩ := hw
  let E : ArtinGaloisNs758 := ArtinGaloisNs758.mk (CoreArithmeticStruct348 g) τ y hy
  let ψ : WittSubspaceStruct322 g →+* E.K := coreArithmeticDef_1292 g
  have h_step_hyp_36556 : ∀ o, AlgOfSize s E.y (ψ (polynomialRingsDef_1114 g M o)) := fun o => by
    rw [show ψ (polynomialRingsDef_1114 g M o) = wittSubspaceDef_970 g M (.inl o) from polynomial_rings_eq_lem_5312 o]
    exact hsize _
  have h_mem_hyp_2498 : PolynomialRingsNs10.CoreArithmeticNs1630 G := hT.1.1.1
  have hle : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => hG.core_arithmetic_le_lem_2330 h le_rfl
  have hsG : ∀ i, s ≤ G^[i] s := fun i => hG.core_arithmetic_le_lem_262 i s
  have hfin : IsSubmoduleExistsPred54 g M := h_step_hyp_58940.2.2.2.1
  have h_step_hyp_61690 : card (Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M))) ≤ s :=
    (Fintype.card_le_of_injective _ Sum.inl_injective).trans h_step_hyp_22222
  have h_step_hyp_55248 : card (CoreArithmeticNs3768 g M) ≤ s :=
    (Fintype.card_le_of_injective (fun a => (some (Sum.inl a) : Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕
      (Fin g → CoreArithmeticNs3768 g M)))) fun a b h => by simpa using h).trans h_step_hyp_61690
  have h_eq_hyp_3116 : card (Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M)) ≤ s :=
    (Fintype.card_le_of_injective (fun o => (some (Sum.inr o) : Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕
      (Fin g → CoreArithmeticNs3768 g M)))) fun a b h => by simpa using h).trans h_step_hyp_61690
  have hw0 : E.ConvexMeasureNs1988 s fun o => ψ (polynomialRingsDef_1114 g M o) := ⟨h_card_le_hyp_136, h_step_hyp_61690, h_step_hyp_36556⟩
  have hθ : ∀ b, s ≤ b → E.ConvexMeasureNs1988 b fun a => ψ (wittSubspaceDef_198 M a) := fun b hb =>
    artin_galois_prop_lem_1888 ⟨h_card_le_hyp_136, h_step_hyp_55248, fun a => h_step_hyp_36556 (some (.inl a))⟩ hb
  have h_step_hyp_41944 : Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M)) ≤ polynomialRingsDef_278 g M :=
    Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact Algebra.subset_adjoin ⟨some (.inl a), rfl⟩)
  have h_supp_subset_hyp_20 : polynomialRingsDef_278 g M ≤ matrixLinearDef_674 g M :=
    Algebra.adjoin_le (Set.range_subset_iff.mpr linear_recurrence_mem_lem_58)
  have h_step_hyp_18980 : ∀ x, IsIntegral (polynomialRingsDef_278 g M) x →
      IsIntegral (Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M))) x := fun x hx =>
    matrix_linear_prop_lem_2582 (fun a ha => witt_subspace_prop_lem_174 hfin (h_supp_subset_hyp_20 ha)) hx
  obtain ⟨z, h_step_hyp_25096, h_mem_hyp_2268, h_mem_hyp_2074⟩ := submodule_mem_lem_298 hT.2.2.2.2.2.2.2 E ψ hw0
  choose D xs hxs hsum using fun i => sum_exists_lem_48 (h_mem_hyp_2268 i).1 (h_mem_hyp_2268 i).2
  have h_le_hyp_9928 := fun i => combinatorics_graph_eq_zero_of_sum_lem_18 hT.1 hG E ψ (hs.trans (hG.core_arithmetic_le_lem_36 s).le) (artin_galois_prop_lem_1888 hw0 (hG.core_arithmetic_le_lem_36 s).le)
    (h_mem_hyp_2268 i).1 (h_step_hyp_25096.2.2 i) (fun d => ⟨(hxs i d).1, (hxs i d).2.1⟩) (hsum i)
  let K := G^[4] (G s)
  have h_le_hyp_8200 : ∀ i, ∀ d < D i, K ≤ d → xs i d = 0 := fun i => (h_le_hyp_9928 i).1
  have h_lt_hyp_688 : ∀ i, ∀ d < D i, AlgOfSize K E.y (ψ (xs i d)) := fun i => (h_le_hyp_9928 i).2
  have hK : K ≤ G^[5] s := le_rfl
  have hsK : s ≤ K := hsG 5
  let fr : Fin (G s) → Fin K → WittSubspaceStruct322 g := fun i d => if (d : ℕ) < D i then xs i d else 0
  have h_step_hyp_27316 : ∀ i (d : Fin K), WittSubspaceNs854 d (fr i d) := fun i d => by
    simp only [fr]
    split_ifs
    · exact (hxs i d).1
    · simpa using (hxs i d).1.witt_subspace_prop_lem 0
  have h_mem_hyp_3672 : ∀ i d, fr i d ∈ polynomialRingsDef_1098 g M := fun i d => by
    simp only [fr]
    split_ifs
    exacts [(hxs i d).2.1, zero_mem _]
  have h_step_hyp_47794 : ∀ i d, IsIntegral (polynomialRingsDef_278 g M) (fr i d) := fun i d => by
    simp only [fr]
    split_ifs
    exacts [(hxs i d).2.2, isIntegral_zero]
  have h_step_hyp_53288 : ∀ i d, AlgOfSize K E.y (ψ (fr i d)) := fun i d => by
    simp only [fr]
    split_ifs with h
    · exact h_lt_hyp_688 i d h
    · rw [map_zero]
      exact matrix_linear_le_lem_1434 _ (le_trans (by omega : 1 ≤ s + 2) ((hG.witt_subspace_le_lem_236 s).trans (hG.core_arithmetic_le_lem_262 4 (G s))))
  have h_step_hyp_50732 : ∀ i, z i = ∑ d : Fin K, fr i d := fun i => by
    have h1 : ∑ d : Fin K, fr i d = ∑ d ∈ Finset.range K, (if d < D i then xs i d else 0) :=
      Fin.sum_univ_eq_sum_range (fun d => if d < D i then xs i d else 0) K
    rw [h1, sum_lt_lem_68, min_comm, ← sum_lt_lem_68, hsum i]
    refine Finset.sum_congr rfl fun d hd => ?_
    split_ifs with h
    · rfl
    · exact h_le_hyp_8200 i d (Finset.mem_range.mp hd) (not_lt.mp h)
  choose m hm0 h_step_hyp_34698 q hqm hqb h_mem_hyp_3014 using fun i d =>
    artin_galois_prop_lem_464 hT.1 hG E ψ (hθ K hsK) (h_step_hyp_53288 i d) (h_step_hyp_18980 _ (h_step_hyp_47794 i d))
  let h_step_hyp_62924 : Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M) → WittSubspaceStruct322 g := fun o => polynomialRingsDef_1114 g M (some (.inr o))
  choose h_step_hyp_52440 h_le_hyp_9282 h_step_hyp_19918 h_step_hyp_21458 h_step_hyp_57118 h_step_hyp_33246 h_step_hyp_25942 using fun o =>
    artin_galois_prop_lem_464 hT.1 hG E ψ (hθ s le_rfl) (h_step_hyp_36556 (some (.inr o)))
      (witt_subspace_prop_lem_174 hfin (linear_recurrence_mem_lem_58 (some (.inr o))))
  let n := ∏ o, h_step_hyp_52440 o
  have core_arithmetic_le_lem_1142 : 0 < n := Finset.prod_pos fun o _ => h_le_hyp_9282 o
  have hnle : n ≤ G^[4] s :=
    (Finset.prod_le_pow_card _ _ _ fun o _ => h_step_hyp_19918 o).trans
      ((Nat.pow_le_pow_right ((hG.core_arithmetic_le_lem_36 _).trans_le' (Nat.zero_le _)) (by rw [Finset.card_univ]; exact h_eq_hyp_3116)).trans
        (hG.artin_galois_le_of_nat_deg_lem (i := 3) (b := s) le_rfl (hsG 3)))
  have h_exists_hyp_40 : ∀ o, ∃ q' : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℤ), q'.Monic ∧
      PolynomialRingsNs1488 (G^[12] s) q' ∧
      q'.eval₂ (eval₂Hom (Int.castRingHom (WittSubspaceStruct322 g)) (wittSubspaceDef_198 M)) ((n : WittSubspaceStruct322 g) * h_step_hyp_62924 o) = 0 := by
    intro o
    obtain ⟨k, hk⟩ : h_step_hyp_52440 o ∣ n := Finset.dvd_prod_of_mem h_step_hyp_52440 (Finset.mem_univ o)
    have core_arithmetic_exists_lem_758 : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk; omega
    have hkle : k ≤ n := by rw [hk]; exact Nat.le_mul_of_pos_left k (h_le_hyp_9282 o)
    have h_step_hyp_40026 : k ^ G^[3] s ≤ 2 ^ G^[5] s :=
      (Nat.pow_le_pow_left (hkle.trans hnle) _).trans ((Nat.pow_le_pow_right (by omega) (hle (by norm_num))).trans
        ((hG.artin_galois_le_of_nat_deg_lem le_rfl le_rfl).trans Nat.lt_two_pow_self.le))
    obtain ⟨q', h1, h2, h3⟩ := mvpoly_poly_eq_zero_lem_218 core_arithmetic_exists_lem_758 h_step_hyp_40026 (h_step_hyp_57118 o) (h_step_hyp_33246 o) (h_step_hyp_25942 o)
    refine ⟨q', h1, witt_subspace_prop_of_mvpoly_poly_lem_18 h2 ((hG.log_le_lem_14 (hle (by norm_num)) le_rfl).trans (hle (by norm_num))), ?_⟩
    rw [show (n : WittSubspaceStruct322 g) * h_step_hyp_62924 o = (k : WittSubspaceStruct322 g) * ((h_step_hyp_52440 o : WittSubspaceStruct322 g) * h_step_hyp_62924 o) by
      rw [hk]; push_cast; ring]
    exact h3
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : algebraMap ℂ (WittSubspaceStruct322 g) (matrixLinearDef_1310 M) = polynomialRingsDef_1114 g M none :=
    IsScalarTower.algebraMap_apply ℂ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) _
  let gen : Unit ⊕ ((Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M)) ⊕ (Fin (G s) × Fin K)) → WittSubspaceStruct322 g :=
    Sum.elim (fun _ => algebraMap ℂ (WittSubspaceStruct322 g) (matrixLinearDef_1310 M))
      (Sum.elim (fun o => (n : WittSubspaceStruct322 g) * h_step_hyp_62924 o) fun p => (m p.1 p.2 : WittSubspaceStruct322 g) * fr p.1 p.2)
  let wt : Unit ⊕ ((Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M)) ⊕ (Fin (G s) × Fin K)) → ℕ :=
    Sum.elim (fun _ => 0) (Sum.elim (Sum.elim (fun _ => abelianHeightsDef_282 g) fun _ => g + 2) fun p => (p.2 : ℕ))
  have h_exists_hyp_96 : ∀ l, ∃ q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℤ), q.Monic ∧ PolynomialRingsNs1488 (G^[12] s) q ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (WittSubspaceStruct322 g)) (wittSubspaceDef_198 M)) (gen l) = 0 := by
    rintro (_ | o | ⟨i, d⟩)
    · have hM : 0 < M := h_step_hyp_58940.2.1
      have hN : 8 * M ^ 2 ≠ 0 := by positivity
      refine ⟨Polynomial.X ^ (8 * M ^ 2) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hN, ⟨?_, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.natDegree_X_pow_sub_C]
        have hMs : M ≤ G^[1] s := (by omega : M ≤ s).trans (hsG 1)
        have h_dvd_hyp_98 : 8 ≤ G^[2] s := (by norm_num : 8 ≤ 1000).trans (hG.core_arithmetic_le_lem_2840 s)
        have h_le_hyp_6800 : M * M ≤ G^[2] s := hG.tensor_liouville_le_lem_8 hMs hMs
        rw [sq]
        exact (hG.tensor_liouville_le_lem_8 h_dvd_hyp_98 h_le_hyp_6800).trans (hle (by norm_num))
      · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        have hC : ∀ c : ℤ, c.natAbs ≤ 1 → Bounded2 (G^[12] s) (C c : MvPolynomial (CoreArithmeticNs3768 g M) ℤ) :=
          fun c hc => (combinatorics_graph_eq_lem_6106 _ Unit (G^[12] s) 0 0 0).2.2.2.1 c (hc.trans Nat.one_le_two_pow)
        split_ifs
        · simpa using hC 0 (by norm_num)
        · simpa using hC 1 (by norm_num)
        · simpa using hC (-1) (by norm_num)
        · simpa using hC 0 (by norm_num)
      · have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN).pow_eq_one
        push_cast at h
        simp [gen, matrixLinearDef_1310, ← map_pow, h]
    · exact h_exists_hyp_40 o
    · exact ⟨q i d, hqm i d, witt_subspace_prop_of_mvpoly_poly_lem_18 (hqb i d)
        ((hG.core_arithmetic_le_lem_6198 3 hK).trans (hle (by norm_num))), h_mem_hyp_3014 i d⟩
  have h_step_hyp_16746 : ∀ l, WittSubspaceNs854 (wt l) (gen l) := by
    rintro (_ | (f | E') | ⟨i, d⟩)
    · change WittSubspaceNs854 0 (algebraMap ℂ (WittSubspaceStruct322 g) (matrixLinearDef_1310 M))
      rw [IsScalarTower.algebraMap_apply ℂ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)]
      exact witt_subspace_prop_lem_36 (matrix_linear_eq_lem_11614 _)
    · have h := (witt_subspace_prop_lem_36 (witt_subspace_eq_lem_2404 M f)).witt_subspace_prop_lem (n : ℤ)
      rw [Int.cast_natCast] at h
      exact h
    · have h := (witt_subspace_prop_lem_36 (matrix_linear_prop_lem_2076 M E')).witt_subspace_prop_lem (n : ℤ)
      rw [Int.cast_natCast] at h
      exact h
    · have h := (h_step_hyp_27316 i d).witt_subspace_prop_lem (m i d : ℤ)
      rw [Int.cast_natCast] at h
      exact h
  have h_mem_hyp_236 : ∀ l, gen l ∈ polynomialRingsDef_1098 g M := by
    rintro (_ | o | ⟨i, d⟩)
    · change algebraMap ℂ (WittSubspaceStruct322 g) (matrixLinearDef_1310 M) ∈ _
      rw [witt_subspace_prop_of_mvpoly_poly_lem_138]
      exact Subfield.subset_closure ⟨none, rfl⟩
    · exact mul_mem (natCast_mem _ n) (Subfield.subset_closure ⟨some (.inr o), rfl⟩)
    · exact mul_mem (natCast_mem _ _) (h_mem_hyp_3672 i d)
  have h_mem_hyp_2500 : ∀ x ∈ polynomialRingsDef_1098 g M, x ∈ matrixLinearDef_302 g M := fun x hx =>
    (Subfield.closure_le.mpr (Set.range_subset_iff.mpr fun o =>
      matrix_linear_subset_lem_82 g M (linear_recurrence_mem_lem_58 o))) hx
  set A := Algebra.adjoin ℚ (Set.range (Sum.elim (wittSubspaceDef_198 M) gen))
  have h_mem_hyp_664 : ∀ o, polynomialRingsDef_1114 g M o ∈ A := by
    rintro (_ | a | o)
    · rw [← witt_subspace_prop_of_mvpoly_poly_lem_138]
      exact Algebra.subset_adjoin ⟨.inr (.inl ()), rfl⟩
    · exact Algebra.subset_adjoin ⟨.inl a, rfl⟩
    · exact witt_subspace_mem_lem_544 core_arithmetic_le_lem_1142 (Algebra.subset_adjoin ⟨.inr (.inr (.inl o)), rfl⟩)
  have hRA : polynomialRingsDef_278 g M ≤ A := Algebra.adjoin_le (Set.range_subset_iff.mpr h_mem_hyp_664)
  have h_mem_hyp_1534 : ∀ i, z i ∈ A := fun i => by
    rw [h_step_hyp_50732 i]
    exact Subalgebra.sum_mem _ fun d _ =>
      witt_subspace_mem_lem_544 (hm0 i d) (Algebra.subset_adjoin ⟨.inr (.inr (.inr (i, d))), rfl⟩)
  have h_mem_hyp_788 : ∀ x ∈ polynomialRingsDef_1098 g M, IsIntegral (polynomialRingsDef_278 g M) x → x ∈ A := by
    intro x hx hi
    have h := h_mem_hyp_2074 x hx hi
    clear hx hi
    induction h using Submodule.span_induction with
    | mem x hx' =>
      obtain ⟨i, rfl⟩ := hx'
      exact h_mem_hyp_1534 i
    | zero => exact zero_mem _
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | smul a _ _ h =>
      rw [Subalgebra.smul_def]
      exact mul_mem (hRA a.2) h
  have h_le_hyp_2928 : matrixLinearDef_674 g M ≤ A := by
    intro x hx
    have h := hF g M h_step_hyp_58940 x (matrix_linear_subset_lem_82 g M hx)
    have hr : (Set.range fun o => wittSubspaceDef_970 g M (.inl o)) = (coreArithmeticDef_1292 g) '' Set.range (polynomialRingsDef_1114 g M) := by
      ext t
      constructor
      · rintro ⟨o, rfl⟩
        exact ⟨_, ⟨o, rfl⟩, polynomial_rings_eq_lem_5312 o⟩
      · rintro ⟨_, ⟨o, rfl⟩, rfl⟩
        exact ⟨o, (polynomial_rings_eq_lem_5312 o).symm⟩
    rw [hr, ← RingHom.map_field_closure] at h
    obtain ⟨x', hx', hxx⟩ := Subfield.mem_map.mp h
    rw [(coreArithmeticDef_1292 g).injective hxx] at hx'
    exact h_mem_hyp_788 x hx' (matrix_linear_prop_lem_2582 (fun a ha => polynomial_rings_prop_lem_1866 (h_step_hyp_41944 ha))
      (witt_subspace_prop_lem_174 hfin hx))
  have h_step_hyp_19786 : ∀ l, IsIntegral (polynomialRingsDef_278 g M) (gen l) := by
    rintro (_ | o | ⟨i, d⟩)
    · change IsIntegral _ (algebraMap ℂ (WittSubspaceStruct322 g) (matrixLinearDef_1310 M))
      rw [witt_subspace_prop_of_mvpoly_poly_lem_138]
      exact polynomial_rings_prop_lem_1866 (Algebra.subset_adjoin ⟨none, rfl⟩)
    · exact polynomial_rings_prop_lem_1866 (mul_mem (natCast_mem _ n) (Algebra.subset_adjoin ⟨some (.inr o), rfl⟩))
    · exact (polynomial_rings_prop_lem_1866 (natCast_mem _ _)).mul (h_step_hyp_47794 i d)
  have hAF : ∀ a ∈ A, a ∈ polynomialRingsDef_1098 g M := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rcases l with a | l
      exacts [Subfield.subset_closure ⟨some (.inl a), rfl⟩, h_mem_hyp_236 l]
    | algebraMap r =>
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ r
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  have hAI : ∀ a ∈ A, IsIntegral (polynomialRingsDef_278 g M) a := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rcases l with a | l
      exacts [polynomial_rings_prop_lem_1866 (Algebra.subset_adjoin ⟨some (.inl a), rfl⟩), h_step_hyp_19786 l]
    | algebraMap r => exact polynomial_rings_prop_lem_1866 (Subalgebra.algebraMap_mem _ r)
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  have hnormal : IsIntegrallyClosed A := by
    rw [isIntegrallyClosed_iff (FractionRing A)]
    intro x hx
    let phi : FractionRing A →+* WittSubspaceStruct322 g :=
      IsFractionRing.lift (g := algebraMap A (WittSubspaceStruct322 g)) Subtype.val_injective
    have hφ : ∀ a : A, phi (algebraMap A (FractionRing A) a) = a := fun a => IsFractionRing.lift_algebraMap _ _
    have hcomp : phi.comp (algebraMap A (FractionRing A)) = algebraMap A (WittSubspaceStruct322 g) := RingHom.ext hφ
    have hxA : IsIntegral A (phi x) := by
      obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hx
      refine ⟨p, matrix_linear_eq_lem_7668, ?_⟩
      have h := congrArg phi hp
      rwa [Polynomial.hom_eval₂, hcomp, map_zero] at h
    have hxF : phi x ∈ polynomialRingsDef_1098 g M := by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      rw [map_div₀, hφ, hφ]
      exact div_mem (hAF _ a.2) (hAF _ b.2)
    refine ⟨⟨phi x, h_mem_hyp_788 _ hxF (matrix_linear_prop_lem_2582 hAI hxA)⟩, phi.injective ?_⟩
    rw [hφ]
  refine ⟨{
    η := Unit ⊕ ((Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M)) ⊕ (Fin (G s) × Fin K))
    val_fld_2348 := inferInstance
    val_fld_6522 := inferInstance
    wt := wt
    gen := gen
    root := .inl ()
    polynomial_rings_eq_lem_1064 := rfl
    prop_fld_2038 := rfl
    prop_fld_2058 := h_step_hyp_16746
    prop_fld_2066 := fun l => h_mem_hyp_2500 _ (h_mem_hyp_236 l)
    integral := fun l => (h_exists_hyp_96 l).imp fun _ h => ⟨h.1, h.2.2⟩
    prop_fld_858 := h_le_hyp_2928
    normal := hnormal }, ?_⟩
  refine ⟨hs.trans (hsG 12), ⟨τ, hτ, y, hy, h_card_le_hyp_136.trans (hsG 12), ?_, ?_⟩, ?_, ?_, ?_⟩
  ·
    have hX : 1000 ≤ G^[6] s := (hG.core_arithmetic_le_lem_2840 s).trans (hle (by norm_num))
    have hGK : G s * K ≤ G^[6] s := hG.tensor_liouville_le_lem_8 (i := 5) (hle (i := 1) (j := 5) (by norm_num)) hK
    have h5 : s ≤ G^[6] s := hsG 6
    have h_step_hyp_30444 : G^[6] s * G^[6] s ≤ G^[12] s := (hG.tensor_liouville_le_lem_8 le_rfl le_rfl).trans (hle (by norm_num))
    have h_step_hyp_12606 : 5 * G^[6] s ≤ G^[6] s * G^[6] s := Nat.mul_le_mul_right _ (by omega)
    simp only [PolynomialRingsNs1208.WittSubspaceNs16, card_sum, card_prod, card_fin, card_unit] at h_eq_hyp_3116 h_step_hyp_55248 h_step_hyp_22222 ⊢
    linarith
  · rintro ((a | (_ | o | ⟨i, d⟩)) | l)
    · exact artin_galois_prop_lem_3028 (h_step_hyp_36556 (some (.inl a))) (hsG 12)
    · change AlgOfSize _ E.y (ψ (algebraMap ℂ (WittSubspaceStruct322 g) (matrixLinearDef_1310 M)))
      rw [witt_subspace_prop_of_mvpoly_poly_lem_138]
      exact artin_galois_prop_lem_3028 (h_step_hyp_36556 none) (hsG 12)
    · change AlgOfSize _ E.y (ψ ((n : WittSubspaceStruct322 g) * h_step_hyp_62924 o))
      rw [map_mul, map_natCast]
      exact artin_galois_prop_lem_3028 (matrix_linear_prop_lem_456 hG h_mem_hyp_2498 E (artin_galois_prop_lem_3028 (h_step_hyp_36556 (some (.inr o))) (hsG 4)) hnle)
        ((hG.core_arithmetic_le_lem_6198 2 le_rfl).trans (hle (by norm_num)))
    · change AlgOfSize _ E.y (ψ ((m i d : WittSubspaceStruct322 g) * fr i d))
      rw [map_mul, map_natCast]
      exact artin_galois_prop_lem_3028 (matrix_linear_prop_lem_456 hG h_mem_hyp_2498 E (artin_galois_prop_lem_3028 (h_step_hyp_53288 i d) (hG.core_arithmetic_le_lem_262 3 K))
        (h_step_hyp_34698 i d)) (((hG.core_arithmetic_le_lem_6198 2 (le_refl (G^[3] K))).trans (hG.core_arithmetic_le_lem_6198 5 hK)).trans
          (hle (by norm_num)))
    · exact artin_galois_prop_lem_3028 (hsize l) (hsG 12)
  · rintro (_ | (f | E') | ⟨i, d⟩)
    · exact Nat.zero_le _
    · change abelianHeightsDef_282 g ≤ _
      have hg : g ≤ s := by omega
      have h1 : abelianHeightsDef_282 g ≤ (s + 2) * (s + 2) := by
        have := Nat.div_le_self (g * (g + 1)) 2
        simp only [abelianHeightsDef_282]
        nlinarith
      exact h1.trans ((hG.tensor_liouville_le_lem_8 (i := 1) (hG.witt_subspace_le_lem_236 s) (hG.witt_subspace_le_lem_236 s)).trans (hle (by norm_num)))
    · change g + 2 ≤ _
      exact (by omega : g + 2 ≤ s + 2).trans ((hG.witt_subspace_le_lem_236 s).trans (hle (by norm_num : 1 ≤ 12)))
    · exact d.2.le.trans (hK.trans (hle (by norm_num)))
  · intro l
    obtain ⟨q', h1, h2, h3⟩ := h_exists_hyp_96 l
    refine ⟨q', h1, h2, RingHom.mem_ker.2 ?_⟩
    rw [mvpoly_poly_eq_lem_2422]
    exact h3
  · exact ⟨n, core_arithmetic_le_lem_1142, hnle.trans (hle (by norm_num)), fun f => ⟨.inr (.inl (.inl f)), rfl⟩,
      fun E' => ⟨.inr (.inl (.inr E')), rfl⟩⟩

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
