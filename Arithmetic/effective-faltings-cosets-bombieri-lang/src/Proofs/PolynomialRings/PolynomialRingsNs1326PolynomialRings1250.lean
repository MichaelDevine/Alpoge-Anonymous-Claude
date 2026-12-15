module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs594ArtinGaloisEq
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsNe
public import Proofs.ArtinGalois.LogCotangentPolynomialRingsLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1326
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem polynomial_rings_prop_lem_1250 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {v : σ → A}
    (h : Exceptional e v) : Exceptional e fun i => f (v i) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, hb, (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 f.toIntAlgHom v H).trans (by rw [hz, map_zero])⟩

private theorem artin_galois_prop_lem_2062 {τ F : Type} [CommRing F] {m : ℕ} {y : τ → F} {x : F}
    (h : Exceptional m fun _ : Unit => x) : AlgOfSize m y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (fun _ : Unit => (none : Option τ)) := fun _ _ _ => rfl
  refine ⟨rename (fun _ : Unit => (none : Option τ)) H,
    fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero])), hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_874 {σ A B : Type} [CommRing A] [CommRing B] [Algebra A B] (v : σ → A)
    (p : MvPolynomial σ ℤ) : aeval (fun i => algebraMap A B (v i)) p = algebraMap A B (aeval v p) :=
  MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (algebraMap A B).toIntAlgHom v p

private theorem mvpoly_poly_eq_lem_1168 {n κ E A : Type} [CommRing E] [CommRing A] [Algebra E A] (c : κ → E)
    (y : n ⊕ Unit → A) (F : MvPolynomial (n ⊕ κ) ℤ) :
    aeval y (aeval (Sum.elim (fun l => X (Sum.inl l)) fun i => C (c i) : n ⊕ κ → MvPolynomial (n ⊕ Unit) E) F) =
      aeval (Sum.elim (fun l => y (Sum.inl l)) fun i => algebraMap E A (c i)) F := by
  refine (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (aeval y : MvPolynomial (n ⊕ Unit) E →ₐ[E] A).toRingHom.toIntAlgHom
    _ F).symm.trans ?_
  refine congrArg (fun f => (aeval f : MvPolynomial (n ⊕ κ) ℤ →ₐ[ℤ] A) F) ?_
  funext j
  rcases j with l | i <;> simp

theorem polynomial_rings_prop_of_mvpoly_poly_lem_108 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) (h_eq_hyp_2758 : PolynomialRingsNs1250 G) (S : MatrixLinearNs708) {g m : ℕ}
    (hgm : g ≤ m) (hr : S.r + 1 ≤ m) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.CoreArithmeticNs62 K₀} {h_eq_hyp_7248 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀}
    {T₀ : Finset (Fin (S.r + 1))} (IsConvexMeasureExistsPred82 : S.PolynomialRingsNs1212 g Z h_eq_hyp_7248 ζ T₀) {κ : Type} (c : κ → S.E)
    (hc : ∀ i, Exceptional m fun _ : Unit => c i)
    (F : MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ) (hF : Bounded2 m F)
    (hF0 : aeval (Sum.elim ζ fun i => algebraMap S.E K₀ (c i)) F ≠ 0) :
    ∃ (q : S.G.CoreArithmeticNs62 S.E) (x : Fin (S.r + 1) → S.E), S.ω.IsAbelianHeightsEqZeroPred8 h_eq_hyp_7248 x ∧ q.ConvexMeasureNs74 x ∧
      (∀ l, Exceptional (G^[6] m) fun _ : Unit => x l) ∧ aeval (Sum.elim x c) F ≠ 0 := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  have h_measurable_hyp_90 : ∀ b, b ≤ G b := ArtinGaloisNs2970.polynomial_rings_le_lem_804 hG
  set v₀ : Fin (S.r + 1) ⊕ κ → K₀ := Sum.elim ζ fun i => algebraMap S.E K₀ (c i) with hv₀
  set inv₀ : K₀ := (aeval v₀ F)⁻¹ with h_step_hyp_24514
  let v : Fin (S.r + 1) ⊕ Unit → K₀ := Sum.elim ζ fun _ => inv₀
  let t : T₀ → AlgebraicClosure K₀ := fun s => algebraMap K₀ (AlgebraicClosure K₀) (ζ s)
  let w : Fin (S.r + 1) ⊕ Unit → AlgebraicClosure K₀ := fun j => algebraMap K₀ (AlgebraicClosure K₀) (v j)
  obtain ⟨hind, h_mem_hyp_2968, hsize⟩ :=
    ArtinGaloisNs594.artin_galois_prop_lem_1616 S (Ω := AlgebraicClosure K₀) IsConvexMeasureExistsPred82.2.2.1 IsConvexMeasureExistsPred82.2.2.2
  let E : ArtinGaloisNs758 := ArtinGaloisNs758.mk (AlgebraicClosure K₀) (Empty ⊕ T₀)
    (ArtinGaloisNs594.IsArtinGaloisEqPred1892 S (Ω := AlgebraicClosure K₀) ζ T₀) hind
  have hinv : AlgOfSize (G m) (ArtinGaloisNs594.IsArtinGaloisEqPred1892 S (Ω := AlgebraicClosure K₀) ζ T₀)
      (algebraMap K₀ (AlgebraicClosure K₀) inv₀) := by
    refine (hT.1.2.1 E m (Fin (S.r + 1) ⊕ κ)).1 (fun j => algebraMap K₀ (AlgebraicClosure K₀) (v₀ j)) _
      (fun j => ?_) ⟨1, F, mvpoly_poly_eq_lem_34 m, hF, ?_, ?_⟩
    · rcases j with l | i
      · exact (hsize l).mono hgm
      · change AlgOfSize m _ (algebraMap K₀ (AlgebraicClosure K₀) (algebraMap S.E K₀ (c i)))
        rw [← IsScalarTower.algebraMap_apply]
        exact artin_galois_prop_lem_2062 (polynomial_rings_prop_lem_1250 (algebraMap S.E (AlgebraicClosure K₀)) (hc i))
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_874]
      exact (map_ne_zero _).2 hF0
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_874, map_one, ← map_mul, h_step_hyp_24514, mul_inv_cancel₀ hF0, map_one]
  have hw : ∀ j, AlgOfSize (G m) (ArtinGaloisNs594.IsArtinGaloisEqPred1892 S (Ω := AlgebraicClosure K₀) ζ T₀) (w j) := by
    rintro (l | ⟨⟩)
    · exact (hsize l).mono (hgm.trans (h_measurable_hyp_90 m))
    · exact hinv
  have hcard : Fintype.card Empty + Fintype.card T₀ + Fintype.card (Fin (S.r + 1) ⊕ Unit) ≤ G m := by
    have h1 : T₀.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T₀
    have h2 : 2 * m + 2 ≤ G m := le_trans (by nlinarith)
      ((Nat.pow_le_pow_right (by omega : 0 < m + 2) (by omega : 2 ≤ m + 2)).trans (hG.2 m))
    simp only [Fintype.card_empty, Fintype.card_coe, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  obtain ⟨a, ha0, h_tot_deg_le_hyp_24, ha⟩ := h_eq_hyp_2758 (G m) (AlgebraicClosure K₀) S.E Empty T₀ (Fin (S.r + 1) ⊕ Unit)
    (fun i => i.elim) t w hcard hind h_mem_hyp_2968 hw
  obtain ⟨cg, hcg, h_step_hyp_33110⟩ := MatrixLinearNs708.polynomial_rings_ne_zero_of_mvpoly_poly_lem_86 ha0 h_tot_deg_le_hyp_24
  obtain ⟨w', h_step_hyp_9588, mvpoly_poly_submodule_exists_lem_6⟩ := ha (G (G m)) cg (hG.1 (h_measurable_hyp_90 m)) hcg h_step_hyp_33110
  have hspec : ∀ q : MvPolynomial (Fin (S.r + 1) ⊕ Unit) S.E, aeval v q = 0 → aeval w' q = 0 := fun q hq => by
    have h := mvpoly_poly_submodule_exists_lem_6 (rename Sum.inr q) (by
      rw [aeval_rename]
      exact (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (IsScalarTower.toAlgHom S.E K₀ (AlgebraicClosure K₀)) v q).trans
        (by rw [hq, map_zero]))
    rw [aeval_rename] at h
    exact h
  obtain ⟨hΛ, h_step_hyp_19058, hρ⟩ := IsConvexMeasureExistsPred82.1
  have hxo : w' (Sum.inl h_eq_hyp_7248) = 1 := by
    have h := hspec (X (Sum.inl h_eq_hyp_7248) - 1) (by simp [v, h_step_hyp_19058])
    rw [map_sub, aeval_X, map_one] at h
    exact sub_eq_zero.1 h
  have h_lt_hyp_2280 : ∀ i, aeval (fun l => w' (Sum.inl l)) (S.ρ i) = 0 := fun i => by
    have h := hspec (rename Sum.inl (map (algebraMap S.k S.E) (S.ρ i))) (by
      rw [aeval_rename, aeval_map_algebraMap]
      exact hρ i)
    rw [aeval_rename, aeval_map_algebraMap] at h
    exact h
  obtain ⟨q, hq⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous h_lt_hyp_2280
    ⟨h_eq_hyp_7248, hΛ, show w' (Sum.inl h_eq_hyp_7248) ≠ 0 by rw [hxo]; exact one_ne_zero⟩
  refine ⟨q, fun l => w' (Sum.inl l), ⟨hΛ, hxo, h_lt_hyp_2280⟩, hq, fun l => ?_, ?_⟩
  · have h3 : G^[3] m ≤ G^[6] m := Function.monotone_iterate_of_id_le h_measurable_hyp_90 (by norm_num) m
    exact (ArtinGaloisNs594.artin_galois_eq_lem_9264 (h_step_hyp_9588 (Sum.inl l))).mono h3
  ·
    let P : MvPolynomial (Fin (S.r + 1) ⊕ Unit) S.E :=
      aeval (Sum.elim (fun l => X (Sum.inl l)) fun i => C (c i)) F
    have h := hspec (P * X (Sum.inr ()) - 1) (by
      rw [map_sub, map_mul, aeval_X, map_one, mvpoly_poly_eq_lem_1168]
      exact sub_eq_zero.2 (mul_inv_cancel₀ hF0))
    rw [map_sub, map_mul, aeval_X, map_one, mvpoly_poly_eq_lem_1168, sub_eq_zero] at h
    intro h0
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    rw [show (Sum.elim (fun l => w' (Sum.inl l)) fun i => c i) = Sum.elim (fun l => w' (Sum.inl l)) c from rfl,
      h0, zero_mul] at h
    exact zero_ne_one h

end Corollaries.LogCotangent.PolynomialRingsNs1326
