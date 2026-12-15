import Proofs.PolynomialRings.CPolynomialRingsEq
import Proofs.MatrixLinear.ESumEq1946
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm ProjectiveVarieties.E ProjectiveVarieties.B ProjectiveVarieties.E.ArtinGaloisNs2688
open ProjectiveVarieties.E.MatrixLinearNs878 (sumDef_8 abs_eq_lem_1280 artin_galois_eq_lem_6632)
open Fintype (card)
namespace ProjectiveVarieties.C
theorem AbelianHeightsNs24.witt_subspace_eq_lem_6 {N c : ℕ} {A B J : Type} [CommRing A] [CommRing B] [Fintype J] (ψ : A →+* B) (G : J → CombinatoricsGraphNs8 N A) :
    (∀ q : _ → CombinatoricsGraphNs8 N A, map ψ (∑ j, q j * sumDef_8 c G j) = ∑ j, map ψ (q j) * sumDef_8 c (complexAnalyticDef_134 ψ G) j) ∧ (∀ l (e : ℕ), map ψ (X l ^ e : CombinatoricsGraphNs8 N A) = X l ^ e) ∧ ∀ n e, matrixCoeffSumDef (sumDef_8 c (complexAnalyticDef_134 ψ G)) n e = (matrixCoeffSumDef (sumDef_8 c G) n e).map ψ := by
  have e : ∀ j, sumDef_8 c (complexAnalyticDef_134 ψ G) j = map ψ (sumDef_8 c G j) := fun j => (abs_eq_lem_1280 ψ G j).symm
  exact ⟨fun q => by simp only [map_sum, map_mul, e], fun l e => by rw [map_pow, map_X], fun n k => Matrix.ext fun α p => by
    simp only [Matrix.map_apply, matrixCoeffSumDef, Matrix.of_apply, ← coeff_map, map_mul, map_monomial, map_one, e]⟩
theorem AbelianHeightsNs24.hom (o : PolynomialRingsStruct340) {N c d q : ℕ} {A : Type} [CommRing A] {G : Fin q → CombinatoricsGraphNs8 N A} (h : ∀ j, (G j).IsHomogeneous d) (j) : (sumDef_8 c G j).IsHomogeneous (sum_eq_lem_1946 c d j) := by
  obtain j | j := j
  · rw [sumDef_8, sum_eq_lem_1946, Sum.elim_inl, Sum.elim_inl]
    exact h j
  · rw [sumDef_8, sum_eq_lem_1946, Sum.elim_inr, Sum.elim_inr]
    exact (o.gen N A _ _).2.2.1 d c h _ _
theorem AbelianHeightsNs24.artinGaloisDef_56 (o : PolynomialRingsStruct340) {N c : ℕ} {A J : Type} [CommRing A] [Fintype J] {G : J → CombinatoricsGraphNs8 N A} : ConvexMeasureNs60 c G ↔ ∀ (k : Type) [Field k] (φ : A →+* k) x, ¬ ArtinGaloisNs2186 (gen (sumDef_8 c G)) φ x := by
  refine forall₄_congr fun k _ φ x => ?_
  rw [((o.gen N A _ _).1 k φ x).1, ((o.gen N A _ _).1 k φ x).1, Sum.forall, Prod.forall, ← and_assoc, not_and]
  simp only [sumDef_8, Sum.elim_inl, Sum.elim_inr, not_forall, ne_eq]
theorem AbelianHeightsNs24.mvpoly_poly_eq_lem (o : PolynomialRingsStruct340) (N c e : ℕ) (K L J : Type) [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → CombinatoricsGraphNs8 N K) :
    (∀ Z, IsAbelianHeightsEqPred1146 Z c e G → IsAbelianHeightsEqPred1146 (φ '' Z) c e (complexAnalyticDef_134 φ G)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O → IsAbelianHeightsEqPred1146 Z c e (complexAnalyticDef_134 φ G) → IsPolynomialRingsExistsPred106 c O G := by
  have i : ∀ {Z} {f : CombinatoricsGraphNs8 N K}, ArtinGaloisNs846 Z e f → ArtinGaloisNs846 (φ '' Z) e (map φ f) := fun {_ f} a =>
    ⟨(Finset.sup_mono (support_map_subset φ f)).trans a.1, fun α => ⟨_, a.2 α, (coeff_map φ f α).symm⟩⟩
  refine ⟨fun Z h => ⟨fun j => i (h.1 j), fun l => (h.2 l).elim fun q a => ⟨fun j => map φ (q j), fun j => i (a.1 j), ?_⟩⟩, fun O Z artin_galois_le_lem_2234 h => ?_⟩
  · exact ((witt_subspace_eq_lem_6 (c := c) φ G).2.1 l e).symm.trans ((congrArg (map φ) a.2).trans ((witt_subspace_eq_lem_6 φ G).1 q))
  let ψ : O →+* L := φ.comp O.subtype
  replace artin_galois_le_lem_2234 : Z ⊆ Set.range ψ := fun x a => (artin_galois_le_lem_2234 a).elim fun y b => ⟨⟨y, b.1⟩, b.2⟩
  choose G₀ e0 using fun j => artin_galois_eq_lem_6632 ψ fun α => artin_galois_le_lem_2234 ((h.1 j).2 α)
  refine ⟨G₀, funext fun j => map_injective φ φ.injective ((map_map O.subtype φ (G₀ j)).trans (e0 j)), (artinGaloisDef_56 o).2 fun k _ χ x on => ?_⟩
  obtain ⟨l, xl⟩ := Function.ne_iff.1 on.1
  rw [← show complexAnalyticDef_134 ψ G₀ = complexAnalyticDef_134 φ G from funext e0] at h
  obtain ⟨q, a, b⟩ := h.2 l
  choose q₀ eq using fun j => artin_galois_eq_lem_6632 ψ fun α => artin_galois_le_lem_2234 ((a j).2 α)
  obtain rfl : (fun j => map ψ (q₀ j)) = q := funext eq
  have u : X l ^ e = ∑ j, q₀ j * sumDef_8 c G₀ j := map_injective ψ (φ.injective.comp O.subtype_injective)
    (((witt_subspace_eq_lem_6 (c := c) ψ G₀).2.1 l e).trans (b.trans ((witt_subspace_eq_lem_6 ψ G₀).1 q₀).symm))
  have := on.2 _ (u.symm ▸ sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j)) : X l ^ e ∈ gen (sumDef_8 c G₀))
  rw [eval₂_pow, eval₂_X] at this
  exact pow_ne_zero e xl this
open AbelianHeightsNs24 in
theorem abelian_heights_eq_lem_2140 : PolynomialRingsStruct340 → IsAbelianHeightsExistsPred66 := by
  refine fun o => ⟨mvpoly_poly_eq_lem o, ?_⟩
  obtain ⟨f, hf, combinatoricsGraphDef_40⟩ := o.val_fld_5150
  obtain ⟨g, hg, matrixLinearDef_1370⟩ := o.val_fld_1962
  obtain ⟨C₀, hC, k⟩ := computable_eq_lem_48 o.val_fld_2690 hf hg
  refine ⟨C₀, hC, fun σ N c d q M K _ _ G sz M0 hG go => ?_⟩
  obtain ⟨e, u, p, m, he, -, hp, hm, hc⟩ := k σ
  generalize C₀ σ = C' at hc ⊢
  have primeSpectrumIdealPrimeDef_4 : ∀ j : Fin q ⊕ (Fin c → Fin q) × (Fin c → Fin N), sum_eq_lem_1946 c d j ≤ σ * σ + σ := Sum.forall.2 ⟨fun _ => (by omega : d ≤ _),
    fun _ => (Nat.mul_le_mul (by omega : c ≤ σ) (by omega : d - 1 ≤ σ)).trans le_self_add⟩
  have v6 : ∀ x ≤ e + 1, ∀ y ≤ σ, x ^ y ≤ p := fun x a y b => hp ▸ (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  have h_step_hyp_39770 : ∀ x ≤ e, card (CoreArithmeticNs2062 N x) ≤ p := fun x a => (mvpolyPolySuppDef_10 _ fun α h => coeff_deg_sum_le_lem ⟨α, h⟩).trans (v6 _ (by omega) _ (by rw [Fintype.card_fin]; omega))
  have complexAnalyticDef_38 : card (CoreArithmeticNs2062 N e) + card (Σ j : Fin q ⊕ (Fin c → Fin q) × (Fin c → Fin N), CoreArithmeticNs2062 N (e - sum_eq_lem_1946 c d j)) ≤ m := by
    rw [Fintype.card_sigma, hm]
    refine add_le_add ((h_step_hyp_39770 e le_rfl).trans le_add_self) ((Finset.sum_le_card_nsmul _ _ _ fun j _ => h_step_hyp_39770 _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_right p ?_))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact add_le_add (by omega) (Nat.mul_le_mul (v6 _ (by omega) _ (by omega)) (v6 _ (by omega) _ (by omega)))
  obtain ⟨H, hH⟩ := Finite.exists_le fun a : _ × _ => Real.exp (Height.logHeight₁ (matrixCoeffSumDef (sumDef_8 c G) (fun j => e - sum_eq_lem_1946 c d j) e a.1 a.2))
  obtain ⟨B, e2, r2⟩ := matrixLinearDef_1370 m _ _ K (matrixCoeffSumDef (sumDef_8 c G) (fun j => e - sum_eq_lem_1946 c d j) e) M (max 1 H) complexAnalyticDef_38 M0 (le_max_left _ _)
    (fun i j => MatrixLinearNs352.mono (o.val_fld_6696 K _).1 ((hH (i, j)).trans (le_max_right _ _))) fun O h => by
    obtain ⟨G₀, rfl, rk⟩ := go O h
    rw [(witt_subspace_eq_lem_6 _ G₀).2.2]
    refine IsTensorLiouvilleLtPred O _ ?_
    rw [← (witt_subspace_eq_lem_6 _ G₀).2.2]
    have hm := hom (c := c) o (G := complexAnalyticDef_134 (IsLocalRing.residue O) G₀) fun j => (IsHomogeneous.of_map (φ := G₀ j) O.subtype_injective (hG j)).map _
    replace rk := (((o.gen N O _ _).2.2.2 _ (IsLocalRing.residue O)).2.2.1 c).1 rk
    exact witt_subspace_eq_zero_of_sum_lem_4 _ _ fun α => (((o.gen N _ _ _).2.1 _ hm).2.2 _ (combinatoricsGraphDef_40 _ N (by omega) _ _ _ _ (fun j => ⟨hm j, primeSpectrumIdealPrimeDef_4 j⟩) ((AbelianHeightsNs24.artinGaloisDef_56 o).1 rk) e (by omega) _
      (isHomogeneous_monomial _ (mvpolyPolyDef_182.1 α.2))) e (isHomogeneous_monomial _ (mvpolyPolyDef_182.1 α.2))).imp fun _ x => ⟨fun j => (x.1 j).1, x.2⟩
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_eq_zero_lem_982 (c := C') (Sum.elim (fun a : Fin q × CoreArithmeticNs2062 N d => (G a.1).coeff a.2.1) (Function.uncurry B)) (by
      have x1 := Nat.mul_le_mul (by omega : q ≤ m) ((h_step_hyp_39770 d (by omega)).trans (by omega : p ≤ m))
      have core_arithmetic_le_lem_5742 := Nat.mul_le_mul (le_add_self.trans complexAnalyticDef_38) (le_self_add.trans complexAnalyticDef_38)
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod (Sigma _), Fintype.card_fin q]
      omega)
  refine ⟨e, by omega, y, ⟨fun j => ⟨(hG j).totalDegree_le.trans (by omega), fun α => or_iff_not_imp_left.2 fun n =>
    core_arithmetic_le_lem_1694 (.inl (j, ⟨α, mvpolyPolyDef_182.2 (by_contra fun z => n ((hG j).coeff_eq_zero z))⟩))⟩, fun l => ⟨_, fun j => ⟨(coeff_sum_mem_lem_80 _).totalDegree_le.trans
      (Nat.sub_le _ _), fun γ => (coeff_deg_sum_mem_lem _ γ).imp_right fun ⟨β, q⟩ => q ▸ core_arithmetic_le_lem_1694 (.inr (⟨j, β⟩, _))⟩, X_pow_eq_monomial.trans (IsSubmoduleMatrixMatrixIffPred _ _ (fun j => ⟨hom o hG j,
        Nat.sub_add_cancel ((primeSpectrumIdealPrimeDef_4 j).trans (by omega))⟩) e2 ⟨.single l e, mvpolyPolyDef_182.2 (Finsupp.degree_single _ _)⟩)⟩⟩, fun O h i => ?_⟩
  obtain z | ⟨a | a, z⟩ := y2 i
  · exact z ▸ O.zero_mem
  · obtain ⟨G₀, rfl, -⟩ := go O h
    exact Set.mem_of_eq_of_mem (z.symm.trans (coeff_map O.subtype (G₀ a.1) _)) ((G₀ a.1).coeff a.2.1).2
  · exact Set.mem_of_eq_of_mem z.symm ((r2 _ _).2 O h)
end ProjectiveVarieties.C
