module
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs2970
theorem combinatorics_graph_mem_of_poly_coeff_lem {L : Type} [Field L] (O : ValuationSubring L) (p : Polynomial L)
    (hp : ∀ k, p.coeff k ∈ O) (hl : p.leadingCoeff⁻¹ ∈ O) (h0 : p.leadingCoeff ≠ 0) {z : L} (hz : p.eval z = 0) : z ∈ O := by
  obtain ⟨q, hq⟩ : ∃ q : Polynomial O, q.map (algebraMap O L) = p :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  have hqz : Polynomial.aeval z q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq]
    exact hz
  have hint := isIntegral_leadingCoeff_smul q z hqz
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hlc : (q.leadingCoeff : L) = p.leadingCoeff := by
    rw [← hq, Polynomial.leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  have hzeq : z = p.leadingCoeff⁻¹ * (w : L) := by
    have : (w : L) = q.leadingCoeff • z := hw
    rw [this, Algebra.smul_def]
    change z = p.leadingCoeff⁻¹ * ((q.leadingCoeff : L) * z)
    rw [hlc, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  rw [hzeq]
  exact O.mul_mem _ _ hl w.2

theorem polynomial_rings_eq_of_mvpoly_poly_lem_440 {A B σ : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : σ → A)
    (p : MvPolynomial σ ℤ) : f (aeval x p) = aeval (fun i => f (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem polynomial_rings_prop_lem_1250 {S : MatrixLinearNs708} (τ : S.E ≃ₐ[S.k] S.E) {m : ℕ} {e : S.E}
    (h : Exceptional m fun _ : Unit => e) : Exceptional m fun _ : Unit => τ e := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h1 := polynomial_rings_eq_of_mvpoly_poly_lem_440 (τ : S.E →+* S.E) (fun _ : Unit => e) H
  rw [hz, map_zero] at h1
  exact h1.symm

private theorem combinatorics_graph_eq_zero_of_mvpoly_poly_lem_2 {E : Type} [Field E] [CharZero E] {m : ℕ} {H : MvPolynomial Unit ℤ}
    (hH : H ≠ 0) (hb : Bounded2 m H) :
    ∃ Z : Finset E, Z.card ≤ m ∧ ∀ e : E, aeval (fun _ : Unit => e) H = 0 → e ∈ Z := by
  classical
  set p : Polynomial ℤ := MvPolynomial.pUnitAlgEquiv ℤ H with hp
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ e : E, aeval (fun _ : Unit => e) H = Polynomial.aeval e p := by
    intro e
    have h : (Polynomial.aeval e).comp (MvPolynomial.pUnitAlgEquiv ℤ).toAlgHom =
        MvPolynomial.aeval (fun _ : Unit => e) :=
      MvPolynomial.algHom_ext fun _ => by simp [MvPolynomial.pUnitAlgEquiv]
    exact (AlgHom.congr_fun h H).symm
  have hp0 : p ≠ 0 := fun h => hH ((MvPolynomial.pUnitAlgEquiv ℤ).injective (by rw [map_zero]; exact h))
  have IsPolyCoeffNatDegLePred6 : p.natDegree ≤ m := by
    have hs : p = ∑ d ∈ H.support, Polynomial.C (H.coeff d) * Polynomial.X ^ (d ()) := by
      rw [hp]
      conv_lhs => rw [H.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [show MvPolynomial.pUnitAlgEquiv ℤ (MvPolynomial.monomial d (H.coeff d)) =
          MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) (MvPolynomial.monomial d (H.coeff d)) from rfl,
        MvPolynomial.eval₂_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_unique]
    rw [hs]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_trans ?_ ((MvPolynomial.le_totalDegree hd).trans hb.1))
    simp [Finsupp.sum_fintype]
  set q := p.map (Int.castRingHom E)
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom E).injective_int).2 hp0
  refine ⟨q.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' q).trans
    (Polynomial.natDegree_map_le.trans IsPolyCoeffNatDegLePred6)), fun e he => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots polynomial_rings_eq_lem_1442, Polynomial.IsRoot, Polynomial.eval_map, ← algebraMap_int_eq,
    ← Polynomial.aeval_def, ← matrix_linear_eq_of_mvpoly_poly_lem_12]
  exact he

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_142 {S : MatrixLinearNs708} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (P : S.G.CoreArithmeticNs62 Ω) {s : S.G.CoreArithmeticNs62 S.E} {artinGaloisDef_1116 : Fin (S.r + 1) → S.E} (hs : s.ConvexMeasureNs74 artinGaloisDef_1116)
    {m : ℕ} (core_arithmetic_eq_lem_9086 : ∀ l, Exceptional m fun _ : Unit => artinGaloisDef_1116 l) (h_eq_hyp_7248 : Fin (S.r + 1))
    (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) {d : ℕ} (hd : ∀ l, (R l).natDegree ≤ d)
    (matrix_linear_mem_lem_1702 : ∀ τ : S.E ≃ₐ[S.k] S.E, ∃ x, (P - S.const Ω (S.arithmeticAction τ s)).ConvexMeasureNs74 x ∧ x h_eq_hyp_7248 = 1 ∧
      ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ U : Finset (Fin (S.r + 1) → Ω), U.card ≤ m ^ (S.r + 1) * d ^ (S.r + 1) ∧
      ∀ (τ : S.E ≃ₐ[S.k] S.E) (y : Fin (S.r + 1) → Ω),
        (∀ x, (P - S.const Ω (S.arithmeticAction τ s)).ConvexMeasureNs74 x → x h_eq_hyp_7248 = 1 → ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0) →
        y ∈ U := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  choose H h_ne_zero_hyp_280 h_step_hyp_60686 h_step_hyp_24646 using core_arithmetic_eq_lem_9086
  choose PolynomialRingsNs988 hZc h_exists_hyp_214 using fun l => combinatorics_graph_eq_zero_of_mvpoly_poly_lem_2 (E := S.E) (h_ne_zero_hyp_280 l) (h_step_hyp_60686 l)
  choose x hx hxo hxl using matrix_linear_mem_lem_1702
  let Y : (Fin (S.r + 1) → S.E) → Finset (Fin (S.r + 1) → Ω) := fun z =>
    if h : ∃ τ : S.E ≃ₐ[S.k] S.E, (fun l => τ (artinGaloisDef_1116 l)) = z then
      Fintype.piFinset fun l => ((R l).map (aeval (x (Classical.choose h))).toRingHom).roots.toFinset
    else ∅
  refine ⟨(Fintype.piFinset PolynomialRingsNs988).biUnion Y, Finset.card_biUnion_le.trans ?_, fun τ y witt_subspace_prop_of_mvpoly_poly_lem_138 => ?_⟩
  · have hY : ∀ z, (Y z).card ≤ d ^ (S.r + 1) := fun z => by
      simp only [Y]
      split_ifs with h
      · rw [Fintype.card_piFinset]
        calc ∏ l, _ ≤ ∏ _l : Fin (S.r + 1), d := Finset.prod_le_prod' fun l _ =>
              (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
                (Polynomial.natDegree_map_le.trans (hd l)))
          _ = d ^ (S.r + 1) := by simp
      · simp
    have IsConvexMeasureExistsPred82 : (Fintype.piFinset PolynomialRingsNs988).card ≤ m ^ (S.r + 1) := by
      rw [Fintype.card_piFinset]
      calc ∏ l, (PolynomialRingsNs988 l).card ≤ ∏ _l : Fin (S.r + 1), m := Finset.prod_le_prod' fun l _ => hZc l
        _ = m ^ (S.r + 1) := by simp
    calc ∑ z ∈ Fintype.piFinset PolynomialRingsNs988, (Y z).card ≤ ∑ _z ∈ Fintype.piFinset PolynomialRingsNs988, d ^ (S.r + 1) :=
          Finset.sum_le_sum fun z _ => hY z
      _ = (Fintype.piFinset PolynomialRingsNs988).card * d ^ (S.r + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m ^ (S.r + 1) * d ^ (S.r + 1) := Nat.mul_le_mul_right _ IsConvexMeasureExistsPred82
  · have hz : (fun l => τ (artinGaloisDef_1116 l)) ∈ Fintype.piFinset PolynomialRingsNs988 := Fintype.mem_piFinset.2 fun l => h_exists_hyp_214 l _ (by
      have h1 := polynomial_rings_eq_of_mvpoly_poly_lem_440 (τ : S.E →+* S.E) (fun _ : Unit => artinGaloisDef_1116 l) (H l)
      rw [h_step_hyp_24646 l, map_zero] at h1
      exact h1.symm)
    refine Finset.mem_biUnion.2 ⟨_, hz, ?_⟩
    have h : ∃ τ' : S.E ≃ₐ[S.k] S.E, (fun l => τ' (artinGaloisDef_1116 l)) = fun l => τ (artinGaloisDef_1116 l) := ⟨τ, rfl⟩
    simp only [Y, dif_pos h]
    have hτ' : S.arithmeticAction (Classical.choose h) s = S.arithmeticAction τ s := by
      have h1 : (S.arithmeticAction (Classical.choose h) s).ConvexMeasureNs74 fun l => (Classical.choose h) (artinGaloisDef_1116 l) :=
        S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ hs
      rw [Classical.choose_spec h] at h1
      exact PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext h1 (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ hs)
    rw [Fintype.mem_piFinset]
    intro l
    have hlm := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval (x (Classical.choose h))).toRingHom
      (hxl (Classical.choose h) l)
    have coeff_ne_zero_of_val_lem : (R l).map (aeval (x (Classical.choose h))).toRingHom ≠ 0 := fun h0 =>
      hxl (Classical.choose h) l (by rw [h0, Polynomial.leadingCoeff_zero] at hlm; exact hlm.symm)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots coeff_ne_zero_of_val_lem, Polynomial.IsRoot, Polynomial.eval_map]
    have hx' := hx (Classical.choose h)
    rw [hτ'] at hx'
    exact witt_subspace_prop_of_mvpoly_poly_lem_138 _ hx' (hxo _) l

theorem polynomial_rings_le_lem_1388 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g r : ℕ} (hr : r + 1 ≤ g) :
    (G^[4] g) ^ (r + 1) * (G^[2] g) ^ (r + 1) ≤ G^[20] g := by
  set M := G^[4] g with h_step_hyp_22732
  have h_le_hyp_15442 : g ≤ M := hG.core_arithmetic_le_lem_262 4 g
  have h2 : G^[2] g ≤ M := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  have hM : M ^ (r + 1) ≤ G M :=
    ((Nat.pow_le_pow_left (by omega : M ≤ M + 2) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 M)
  have h5 : G M = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  calc M ^ (r + 1) * (G^[2] g) ^ (r + 1) ≤ G M * G M := Nat.mul_le_mul hM ((Nat.pow_le_pow_left h2 _).trans hM)
    _ ≤ (G M + 2) ^ 2 := by nlinarith
    _ ≤ (G M + 2) ^ (G M + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G M) := hG.2 _
    _ = G^[6] g := by rw [h5, ← Function.iterate_succ_apply' G 5 g]
    _ ≤ G^[20] g := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl

end ArtinGaloisNs2970

end Corollaries.LogCotangent
