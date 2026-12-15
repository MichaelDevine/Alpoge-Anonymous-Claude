module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.PolynomialRings.PolynomialRingsNs1326PolynomialRingsPoly
public import Proofs.ArtinGalois.LogCotangentWittSubspaceEqPart2
public import Proofs.PolynomialRings.ArtinGaloisNs1264ArtinGaloisIff

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1326
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem sum_mem_lem_572 {S : MatrixLinearNs708} {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M]
    [IsScalarTower S.k S.E M] {H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)} {ι : Type} (s : Finset ι) (f : ι → S.G.CoreArithmeticNs62 M)
    {a₀ : S.G.CoreArithmeticNs62 M} (h₀ : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) a₀)
    (hf : ∀ i ∈ s, S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) (f i)) :
    S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) (∑ i ∈ s, f i) := by
  have h0 : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) (0 : S.G.CoreArithmeticNs62 M) := by
    simpa using ArtinGaloisNs2970.PolynomialRingsNs1662.polynomial_rings_prop_lem_1926 S H h₀ h₀
  refine Finset.sum_induction f (fun a => S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) a) (fun a b ha hb => ?_) h0 hf
  simpa using ArtinGaloisNs2970.PolynomialRingsNs1662.polynomial_rings_prop_lem_1926 S H ha
    (ArtinGaloisNs2970.PolynomialRingsNs1662.polynomial_rings_prop_lem_1926 S H h0 hb)

theorem separable_sum_mem_of_ncard_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) (h_mem_hyp_1024 : IsPolynomialRingsEqPred1504 G) (S : MatrixLinearNs708) {g : ℕ} {θ : S.k}
    (hS : S.PolynomialRingsNs1340 g θ) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.CoreArithmeticNs62 K₀} {h_eq_hyp_7248 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀} {T₀ : Finset (Fin (S.r + 1))}
    (IsConvexMeasureExistsPred82 : S.PolynomialRingsNs1212 g Z h_eq_hyp_7248 ζ T₀) (h_step_hyp_21332 : S.abelianHeightsDef_224 Z = Set.univ) {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.CoreArithmeticNs62 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L}
    {T : Finset (Fin (S.r + 1))} (hδ : S.PolynomialRingsNs1212 g δ o b T) {H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)}
    (hH : S.abelianHeightsDef_224 δ = H) (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Algebra K₀ Ω] [IsScalarTower S.E K₀ Ω] [IsScalarTower S.k K₀ Ω] :
    ∃ (n : ℕ) (Ψ : S.G.CoreArithmeticNs62 Ω) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → Ω), 0 < n ∧ n ≤ G^[5] g ∧
      S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E))
        (n • S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z - Ψ) ∧
      (∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.CoreArithmeticNs62 S.E), s ∈ H →
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k)
            (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z + S.const Ω s →
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ) ∧
      S.ω.IsAbelianHeightsEqZeroPred8 o' y ∧ Ψ.ConvexMeasureNs74 y ∧ ∀ l, AlgOfSize (G^[3 * n + 10] g) (fun t : T₀ => algebraMap K₀ Ω (ζ t)) (y l) := by
  classical
  obtain ⟨_, hD, -⟩ := id hS
  have h_step_hyp_53530 : S.r + 1 ≤ g := hD.2.2.2.1
  have h_step_hyp_56674 : PolynomialRingsNs10.WittSubspaceNs60 G := hT.1.2.1
  have h_step_hyp_58122 : PolynomialRingsNs10.IsMvpolyPolyExistsPred G := hT.1.2.2.2.2.2.2.2.2.1
  set h_eq_hyp_9424 := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z
  set x : Fin (S.r + 1) → Ω := fun l => algebraMap K₀ Ω (ζ l) with h_step_hyp_6264
  have hx : h_eq_hyp_9424.ConvexMeasureNs74 x := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) IsConvexMeasureExistsPred82.2.1
  have hxo : x h_eq_hyp_7248 = 1 := by simp [h_step_hyp_6264, IsConvexMeasureExistsPred82.1.2.1]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ p : MvPolynomial (Fin (S.r + 1)) ℤ, aeval x p = algebraMap K₀ Ω (aeval ζ p) := fun p =>
    (ArtinGaloisNs2970.polynomial_rings_eq_of_mvpoly_poly_lem_440 (algebraMap K₀ Ω) ζ p).symm
  obtain ⟨R, K₁, _, _, _, κ, hR, polynomial_rings_eq_lem_5442⟩ := h_mem_hyp_1024 S g θ hS K₀ Z h_eq_hyp_7248 ζ T₀ IsConvexMeasureExistsPred82 h_step_hyp_21332 L δ o b T hδ
  have hlc : ∀ l, aeval x (R l).leadingCoeff ≠ 0 := fun l => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
    exact (map_ne_zero _).2 (hR l).2
  obtain ⟨witt_subspace_prop_of_mvpoly_poly_lem_138, hex⟩ := polynomial_rings_eq_lem_5442 Ω h_eq_hyp_9424 x hx hxo
  have h_step_hyp_40788 : ∀ l, (R l).map (aeval x).toRingHom ≠ 0 := fun l h0 => by
    have hlm := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval x).toRingHom (hlc l)
    rw [h0, Polynomial.leadingCoeff_zero] at hlm
    exact hlc l hlm.symm
  set A : Set (S.G.CoreArithmeticNs62 Ω) :=
    {η | κ.Specialises S.E η ∧ δ.Specialises S.E (h_eq_hyp_9424 - η) ∧ ∃ y, η.ConvexMeasureNs74 y ∧ y h_eq_hyp_7248 = 1}
  set U : Finset (Fin (S.r + 1) → Ω) :=
    Fintype.piFinset fun l => ((R l).map (aeval x).toRingHom).roots.toFinset with hU
  have hyU : ∀ η ∈ A, ∀ y, η.ConvexMeasureNs74 y → y h_eq_hyp_7248 = 1 → y ∈ U := by
    rintro η ⟨hκη, h_step_hyp_53792, -⟩ y hy hyo
    rw [Fintype.mem_piFinset]
    intro l
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (h_step_hyp_40788 l), Polynomial.IsRoot, Polynomial.eval_map]
    exact witt_subspace_prop_of_mvpoly_poly_lem_138 η y hκη h_step_hyp_53792 hy hyo l
  have matrix_linear_eq_lem_10524 : ∀ η ∈ A, ∃ y, η.ConvexMeasureNs74 y ∧ y h_eq_hyp_7248 = 1 := fun η hη => hη.2.2
  choose! ideal_norm_ideal_iff_lem h_mem_hyp_4048 h_step_hyp_20336 using matrix_linear_eq_lem_10524
  have hmaps : Set.MapsTo ideal_norm_ideal_iff_lem A U := fun η hη => hyU η hη _ (h_mem_hyp_4048 η hη) (h_step_hyp_20336 η hη)
  have hinj : Set.InjOn ideal_norm_ideal_iff_lem A := fun η hη η' val_fld_128 e =>
    PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext (h_mem_hyp_4048 η hη) (e ▸ h_mem_hyp_4048 η' val_fld_128)
  have h_step_hyp_352 : A.Finite := Set.Finite.of_injOn hmaps hinj U.finite_toSet
  set Af := h_step_hyp_352.toFinset
  set Ψ := ∑ η ∈ Af, η
  have h_card_hyp_82 : Af.card ≤ (G g) ^ (S.r + 1) := by
    calc Af.card = A.ncard := (Set.ncard_eq_toFinset_card A h_step_hyp_352).symm
      _ ≤ (U : Set (Fin (S.r + 1) → Ω)).ncard := Set.ncard_le_ncard_of_injOn ideal_norm_ideal_iff_lem hmaps hinj U.finite_toSet
      _ = U.card := Set.ncard_coe_finset U
      _ ≤ (G g) ^ (S.r + 1) := by
        rw [hU, Fintype.card_piFinset]
        refine (Finset.prod_le_pow_card _ _ _ fun l _ =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
            (Polynomial.natDegree_map_le.trans (hR l).1.1))).trans ?_
        simp
  have deriv_coeff_nat_deg_le_lem_6 : (G g) ^ (S.r + 1) ≤ G^[5] g := by
    have h1 : g ≤ G g := (hG.core_arithmetic_le_lem_36 g).le
    calc (G g) ^ (S.r + 1) ≤ (G g + 2) ^ (G g + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G g) := hG.2 _
      _ = G^[2] g := rfl
      _ ≤ G^[5] g := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  obtain ⟨h_eq_hyp_66, y₀, h_le_hyp_5262, prop_fld_1244, hy0, h_ne_zero_hyp_262⟩ := hex inferInstance hlc
  have val_fld_4128 : h_eq_hyp_66 ∈ Af := h_step_hyp_352.mem_toFinset.2 ⟨h_le_hyp_5262, prop_fld_1244, y₀, hy0, h_ne_zero_hyp_262⟩
  have hn : 0 < Af.card := Finset.card_pos.2 ⟨h_eq_hyp_66, val_fld_4128⟩
  have h_step_hyp_63454 : ∀ η ∈ Af, S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) (h_eq_hyp_9424 - η) := fun η hη => by
    have h1 := (S.matrix_linear_iff_lem_322 δ (h_eq_hyp_9424 - η)).2 (h_step_hyp_352.mem_toFinset.1 hη).2.1
    rwa [hH] at h1
  have polynomial_rings_eq_lem_148 : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) (Af.card • h_eq_hyp_9424 - Ψ) := by
    have e : Af.card • h_eq_hyp_9424 - Ψ = ∑ η ∈ Af, (h_eq_hyp_9424 - η) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const]
    rw [e]
    exact sum_mem_lem_572 Af _ (h_step_hyp_63454 h_eq_hyp_66 val_fld_4128) h_step_hyp_63454
  have hinv : ∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.CoreArithmeticNs62 S.E), s ∈ H →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_eq_hyp_9424 = h_eq_hyp_9424 + S.const Ω s →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ := by
    intro σ s hs h_step_hyp_32206
    set φ : Ω →ₐ[S.k] Ω := (σ : Ω →ₐ[S.E] Ω).restrictScalars S.k
    have hspec : ∀ P : S.G.CoreArithmeticNs62 Ω, P.Specialises S.E (S.G.map S.homogeneous φ P) := fun P =>
      PolynomialRingsNs1216.CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 (AlgHom.id S.E Ω) Function.injective_id (σ : Ω →ₐ[S.E] Ω) P.1.rep
        (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P) (S.G.polynomial_rings_eq_lem_3870 S.homogeneous φ (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P))
    have hφA : ∀ η ∈ Af, S.G.map S.homogeneous φ η ∈ Af := by
      intro η hη
      obtain ⟨hκη, h_step_hyp_53792, y, hy, hyo⟩ := h_step_hyp_352.mem_toFinset.1 hη
      rw [h_step_hyp_352.mem_toFinset]
      have h_closed_hyp_62 : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) (S.G.map S.homogeneous φ (h_eq_hyp_9424 - η)) := by
        have h1 := (S.matrix_linear_iff_lem_322 δ _).2 (h_step_hyp_53792.trans (hspec (h_eq_hyp_9424 - η)))
        rwa [hH] at h1
      have h_closed_hyp_28 := ArtinGaloisNs1264.polynomial_rings_prop_lem_1886 S H h_closed_hyp_62 (H.neg_mem hs)
      have e : S.G.map S.homogeneous φ (h_eq_hyp_9424 - η) + S.const Ω (-s) = h_eq_hyp_9424 - S.G.map S.homogeneous φ η := by
        rw [map_sub, h_step_hyp_32206, map_neg]
        abel
      rw [e] at h_closed_hyp_28
      refine ⟨hκη.trans (hspec η), (S.matrix_linear_iff_lem_322 δ _).1 (by rw [hH]; exact h_closed_hyp_28),
        fun l => φ (y l), S.G.polynomial_rings_eq_lem_3870 S.homogeneous φ hy, by simp [hyo]⟩
    have h_step_hyp_6472 : Af.image (S.G.map S.homogeneous φ) = Af :=
      Finset.eq_of_subset_of_card_le (fun a ha => by
          obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 ha
          exact hφA η hη)
        (by rw [Finset.card_image_of_injective _ (S.G.matrix_linear_eq_lem_104 S.homogeneous φ)])
    calc S.G.map S.homogeneous φ Ψ = ∑ η ∈ Af, S.G.map S.homogeneous φ η := map_sum _ _ _
      _ = ∑ η ∈ Af.image (S.G.map S.homogeneous φ), η :=
          (Finset.sum_image (f := fun a => a) fun a _ a' _ e => S.G.matrix_linear_eq_lem_104 S.homogeneous φ e).symm
      _ = Ψ := by rw [h_step_hyp_6472]
  set sqrtDef_16 : T₀ → Ω := fun t => algebraMap K₀ Ω (ζ t)
  have hind : AlgebraicIndependent ℚ sqrtDef_16 := by
    have h1 : AlgebraicIndependent S.E sqrtDef_16 :=
      IsConvexMeasureExistsPred82.2.2.1.map' (f := IsScalarTower.toAlgHom S.E K₀ Ω) (IsScalarTower.toAlgHom S.E K₀ Ω).toRingHom.injective
    exact (MatrixLinearNs708.artin_galois_iff_lem_510 S sqrtDef_16).1 h1
  let MatrixLinearNs2122 : ArtinGaloisNs758 := { K := Ω, τ := T₀, y := sqrtDef_16, indep := hind }
  have hxs : ∀ l, AlgOfSize g sqrtDef_16 (x l) := fun l => by
    obtain ⟨P, hP0, hPb, hPz⟩ := IsConvexMeasureExistsPred82.2.2.2 l
    refine ⟨P, hP0, hPb, ?_⟩
    have e : (fun o : Option T₀ => o.elim (x l) sqrtDef_16) =
        fun o => algebraMap K₀ Ω (o.elim (ζ l) fun t : T₀ => ζ t) := by
      funext o
      cases o <;> rfl
    change aeval (fun o : Option T₀ => o.elim (x l) sqrtDef_16) P = 0
    rw [e]
    exact (ArtinGaloisNs2970.polynomial_rings_eq_of_mvpoly_poly_lem_440 (algebraMap K₀ Ω) _ P).symm.trans (by rw [hPz, map_zero])
  have hb1 : Bounded2 (G g) (1 : MvPolynomial (Fin (S.r + 1)) ℤ) := by
    have := (combinatorics_graph_eq_lem_6106 (Fin (S.r + 1)) (Fin (S.r + 1)) (G g) (G g) 0 0).2.2.2.1 1
      (by simp [Nat.one_le_two_pow])
    simpa using this
  have h_step_hyp_40776 : ∀ l i, AlgOfSize (G (G g)) sqrtDef_16 (((R l).map (aeval x).toRingHom).coeff i) := fun l i => by
    rw [Polynomial.coeff_map]
    exact (h_step_hyp_56674 MatrixLinearNs2122 (G g) (Fin (S.r + 1))).1 x _ (fun j => (hxs j).mono (hG.core_arithmetic_le_lem_36 g).le)
      ⟨(R l).coeff i, 1, (hR l).1.2 i, hb1, by simp, by simp⟩
  have h_mem_hyp_3986 : ∀ η ∈ Af, ∀ l, AlgOfSize (G^[4] g) sqrtDef_16 (ideal_norm_ideal_iff_lem η l) := fun η hη l => by
    have val_fld_128 := h_step_hyp_352.mem_toFinset.1 hη
    have hr : ((R l).map (aeval x).toRingHom).eval (ideal_norm_ideal_iff_lem η l) = 0 := by
      rw [Polynomial.eval_map]
      exact witt_subspace_prop_of_mvpoly_poly_lem_138 η _ val_fld_128.1 val_fld_128.2.1 (h_mem_hyp_4048 η val_fld_128) (h_step_hyp_20336 η val_fld_128) l
    have IsPolyCoeffNatDegLePred6 : ((R l).map (aeval x).toRingHom).natDegree ≤ G (G g) :=
      Polynomial.natDegree_map_le.trans ((hR l).1.1.trans (hG.core_arithmetic_le_lem_36 (G g)).le)
    have h1 := polynomial_rings_prop_of_poly_coeff_lem_8 h_step_hyp_58122 MatrixLinearNs2122 (h_step_hyp_40788 l) IsPolyCoeffNatDegLePred6 (h_step_hyp_40776 l) hr
    refine h1.mono ?_
    have hm : 2 * G (G g) + 2 ≤ G (G (G g)) :=
      le_trans (by nlinarith) ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ G (G g) + 2)).trans (hG.2 _))
    exact hG.1 hm
  have val_fld_1558 : S.PolynomialRingsNs1340 (G^[4] g) θ := hS.mono (hG.core_arithmetic_le_lem_262 4 g)
  obtain ⟨o', z, hz, h_step_hyp_42100, hzs⟩ := MatrixLinearNs708.sum_exists_lem_128 S h_step_hyp_56674 hG val_fld_1558 hind hn
    (fun i => (Af.equivFin.symm i : S.G.CoreArithmeticNs62 Ω)) (fun i => ideal_norm_ideal_iff_lem (Af.equivFin.symm i))
    (fun i => h_mem_hyp_4048 _ (h_step_hyp_352.mem_toFinset.1 (Af.equivFin.symm i).2))
    (fun i l => h_mem_hyp_3986 _ (Af.equivFin.symm i).2 l)
  have h_sum_mem_hyp_84 : ∑ i, (Af.equivFin.symm i : S.G.CoreArithmeticNs62 Ω) = Ψ := by
    rw [Equiv.sum_comp Af.equivFin.symm (fun a : Af => (a : S.G.CoreArithmeticNs62 Ω))]
    exact Finset.sum_coe_sort Af id
  rw [h_sum_mem_hyp_84] at h_step_hyp_42100
  refine ⟨Af.card, Ψ, o', z, hn, h_card_hyp_82.trans deriv_coeff_nat_deg_le_lem_6, polynomial_rings_eq_lem_148, hinv, hz, h_step_hyp_42100, fun l => (hzs l).mono ?_⟩
  rw [← Function.iterate_add_apply]
  exact hG.core_arithmetic_le_lem_2330 (by omega) le_rfl

end Corollaries.LogCotangent.PolynomialRingsNs1326
