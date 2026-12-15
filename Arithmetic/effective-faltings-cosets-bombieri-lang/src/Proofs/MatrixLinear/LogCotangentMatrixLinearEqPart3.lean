module
public import Proofs.CombinatoricsGraph.LogCotangentMvpolyPolyMem
public import Proofs.CombinatoricsGraph.LogCotangentCombinatoricsGraphAbs
public import Proofs.PolynomialRings.LogCotangentConvexMeasureStruct
public import Proofs.ArtinGalois.LogCotangentArtinGaloisIff
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsFinrank

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs564

theorem matrix_linear_eq_lem_13058 : PolynomialRingsNs564 := by
  intro G G' matrix_eq_zero_lem_168 hT hN _ g ι τ E Ω _ _ _ _ _ _ _ _ v w hcard core_arithmetic_eq_lem_15176 hw
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have h_eq_hyp_746 : PolynomialRingsNs10.CoreArithmeticNs134 G := hT.1
  obtain ⟨-, h_step_hyp_56674, -, -, -, h_step_hyp_60506, -, -, -, -, hInt, -⟩ := hT.1
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, h_eq_hyp_6982, coreArithmeticDef_306, h_eq_hyp_9614, coreArithmeticDef_976, matrix_linear_eq_zero_lem_1566, matrixDef_610⟩ := polynomial_rings_prop_of_finrank_lem matrix_eq_zero_lem_168 g
  have h_measurable_hyp_90 : ∀ {a b : ℕ}, a ≤ b → G a ≤ G b := fun h => hG.1 h
  have mono : ∀ {a b : ℕ} {x : Ω}, a ≤ b → AlgOfSize a v x → AlgOfSize b v x :=
    fun hab h => ArtinGaloisNs594.abelian_heights_prop_lem_178 h hab
  have hι : Fintype.card ι ≤ g := by omega
  have hτ : Fintype.card τ ≤ g := by omega
  have h_step_hyp_46874 : AlgebraicIndependent ℚ v := (artin_galois_iff_lem_510 v).1 core_arithmetic_eq_lem_15176
  let B : ArtinGaloisNs758 := { K := Ω, τ := τ, y := v, indep := h_step_hyp_46874 }
  let c : Empty → Ω := Empty.elim
  have h_le_hyp_632 : ∀ m, g ≤ m → B.ConvexMeasureNs1988 m c := fun m hm => ⟨by simp only [B]; omega, by simp, fun l => l.elim⟩
  have h_le_hyp_1010 : ∀ m, g ≤ m → B.ConvexMeasureNs1988 m w := fun m hm => ⟨by simp only [B]; omega, by omega, fun l => mono hm (hw l)⟩
  obtain ⟨r, h_prime_hyp, h_step_hyp_22172, h_step_hyp_39210, h_step_hyp_55032⟩ := hN B g Empty ι c w (h_le_hyp_632 g le_rfl) (h_le_hyp_1010 g le_rfl)
  set y : Fin r → Ω := fun k => ∑ i, (h_prime_hyp k i : Ω) * w i
  have hr : r ≤ G g := by simpa using h_step_hyp_22172.2.1
  have h_step_hyp_55972 : AlgebraicIndependent ℚ y := artin_galois_prop_lem_1870 h_step_hyp_39210
  have h_submodule_mem_hyp_62 : AlgebraicIndependent E y := (artin_galois_iff_lem_510 y).2 h_step_hyp_55972
  obtain ⟨ρ, hρ⟩ := artin_galois_eq_lem_3728 E Ω
  have h_mem_hyp_2074 : ∀ k, ∃ a : ι → Ω, (∀ j, a j ∈ gen c ∧ AlgOfSize (G (G g)) v (a j)) ∧ y k = ∑ j, a j * w j := by
    intro k
    refine h_step_hyp_60506 B (G g) Empty ι c w (y k) (h_le_hyp_632 _ mvpoly_poly_eq_lem_1986) (h_le_hyp_1010 _ mvpoly_poly_eq_lem_1986) (h_step_hyp_22172.2.2 k) ?_
    have e : y k = ∑ i, ((h_prime_hyp k i : gen c)) • w i := by
      simp [y, Algebra.smul_def]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  choose a ha hya using h_mem_hyp_2074
  let ℓ : Fin r → ι → E := fun k j => ρ ⟨a k j, (ha k j).1⟩
  have hℓ : ∀ k, y k = ∑ i, algebraMap E Ω (ℓ k i) * w i := fun k => by
    rw [hya k]
    simp [ℓ, hρ]
  have h_step_hyp_62176 : ∀ k i, AlgOfSize (G (G g)) v (algebraMap E Ω (ℓ k i)) := fun k i => by
    simpa [ℓ, hρ] using (ha k i).2
  have h_step_hyp_60868 : ∀ p : MvPolynomial (Fin r) (gen c), aeval (R := E) y (MvPolynomial.map ρ p) = aeval y p := by
    intro p
    rw [aeval_def, aeval_def, eval₂_map]
    congr 1
    exact RingHom.ext hρ
  have h_step_hyp_14956 : ∀ (W : Polynomial (MvPolynomial (Fin r) (gen c))) (x : Ω),
      (W.map (MvPolynomial.map ρ)).eval₂ (aeval (R := E) y).toRingHom x = W.eval₂ (aeval y).toRingHom x := by
    intro W x
    rw [Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext h_step_hyp_60868
  have h_step_hyp_40434 : G g ≤ G (G g) := h_measurable_hyp_90 mvpoly_poly_eq_lem_1986
  have h_step_hyp_20246 : B.ConvexMeasureNs1988 (G (G g)) y := ⟨by simp only [B]; omega, by simp; omega,
    fun k => mono (h_measurable_hyp_90 mvpoly_poly_eq_lem_1986) (h_step_hyp_22172.2.2 k)⟩
  have hint : ∀ i, ∃ W : Polynomial (MvPolynomial (Fin r) E), W.Monic ∧ W.natDegree ≤ IsCoeffNatDegTotDegLePred G g ∧
      W.eval₂ (aeval y).toRingHom (w i) = 0 := by
    intro i
    obtain ⟨W, h_step_hyp_59764, h_nat_deg_eq_hyp, -, h_prod_ne_zero_hyp_6⟩ := hInt B (G (G g)) Empty (Fin r) c y (w i) (h_le_hyp_632 _ (mvpoly_poly_eq_lem_1986.trans (h_measurable_hyp_90 mvpoly_poly_eq_lem_1986)))
      h_step_hyp_20246 (mono (mvpoly_poly_eq_lem_1986.trans (h_measurable_hyp_90 mvpoly_poly_eq_lem_1986)) (hw i)) (h_step_hyp_55032 i)
    exact ⟨W.map (MvPolynomial.map ρ), h_step_hyp_59764.map _, Polynomial.natDegree_map_le.trans h_nat_deg_eq_hyp,
      (h_step_hyp_14956 W (w i)).trans h_prod_ne_zero_hyp_6⟩
  let u : (ι → ℕ) → Ω := fun t => ∑ i, (t i : Ω) * w i
  have h_step_hyp_15126 : ∀ t, IsIntegral (Algebra.adjoin (gen c) (Set.range y)) (u t) := fun t =>
    IsIntegral.sum _ fun i _ => by rw [← nsmul_eq_mul]; exact (h_step_hyp_55032 i).nsmul _
  let : Algebra (MvPolynomial (Fin r) E) Ω := (aeval (R := E) y).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin r) E) Ω) :=
    algebraicIndependent_iff_injective_aeval.1 h_submodule_mem_hyp_62
  have : Module.IsTorsionFree (MvPolynomial (Fin r) E) Ω := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have h_step_hyp_17118 : ∀ t, IsIntegral (MvPolynomial (Fin r) E) (u t) := by
    intro t
    obtain ⟨p, hm, hp⟩ := h_step_hyp_15126 t
    refine ⟨(p.map h_step_hyp_39210.aevalEquiv.symm.toRingHom).map (MvPolynomial.map ρ), (hm.map _).map _, ?_⟩
    rw [show algebraMap (MvPolynomial (Fin r) E) Ω = (aeval (R := E) y).toRingHom from rfl, h_step_hyp_14956,
      Polynomial.eval₂_map]
    convert hp
    ext s
    exact congrArg Subtype.val (h_step_hyp_39210.aevalEquiv.apply_symm_apply s)
  let P : (ι → ℕ) → Polynomial (MvPolynomial (Fin r) E) := fun t => minpoly (MvPolynomial (Fin r) E) (u t)
  have hP : ∀ t, (P t).Monic ∧ (P t).eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 ∧
      ∀ Q : Polynomial (MvPolynomial (Fin r) E), Q.eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 →
        P t ∣ Q := fun t =>
    ⟨minpoly.monic (h_step_hyp_17118 t), by
      have := minpoly.aeval (MvPolynomial (Fin r) E) (u t)
      rw [Polynomial.aeval_def] at this
      exact this,
      fun Q hQ => minpoly.isIntegrallyClosed_dvd (h_step_hyp_17118 t) (by rw [Polynomial.aeval_def]; exact hQ)⟩
  have prod_prop_lem : ∀ t : ι → ℕ, (∀ i, t i ≤ fourCycleEndpoints G g) → (mvpolyPolyAbsDef_2 ℓ (P t) t).totalDegree ≤ 2 * cardAbsDef G g ∧
      ∀ β, Exceptional (cardDef_50 G g) fun _ : Unit => (mvpolyPolyAbsDef_2 ℓ (P t) t).coeff β := by
    intro t ht
    have prop_fld_212 : fourCycleEndpoints G g + 1 + Fintype.card ι ≤ fourCycleEndpoints G g * g + IsCoeffNatDegTotDegLePred G g := by
      have h1 : g < G g := by have := hG.2 g; nlinarith [Nat.lt_pow_self (show 1 < g + 2 by omega) (n := g + 2)]
      rcases Nat.eq_zero_or_pos g with h0 | h0
      · subst h0
        have : fourCycleEndpoints G 0 = 1 := by simp [fourCycleEndpoints]
        have h2 : G 0 < G (G 0) := by have := hG.2 (G 0); nlinarith [Nat.lt_pow_self (show 1 < G 0 + 2 by omega) (n := G 0 + 2)]
        omega
      · have : fourCycleEndpoints G g ≤ fourCycleEndpoints G g * g := Nat.le_mul_of_pos_right _ h0
        omega
    have hb : Bounded2 (fourCycleEndpoints G g + 1 + Fintype.card ι) (∑ i, C (t i : ℤ) * X i : MvPolynomial ι ℤ) := by
      have := PolynomialRingsNs330.card_sum_mem_of_mvpoly_poly_lem_10 (g := fourCycleEndpoints G g + 1) Finset.univ (fun i => (C (t i : ℤ) * X i : MvPolynomial ι ℤ))
        fun i _ => PolynomialRingsNs330.polynomial_rings_prop_of_mvpoly_poly_lem_300 (ArtinGaloisNs1558.mvpoly_poly_tot_deg_le_lem_60 _ (by
          simpa using (ht i).trans (Nat.lt_two_pow_self).le)) (ArtinGaloisNs1558.mvpoly_poly_inj_le_lem_8 i)
      simpa using this
    have hq : QuotOfSize (fourCycleEndpoints G g * g + IsCoeffNatDegTotDegLePred G g) w (u t) :=
      ⟨_, 1, ArtinGaloisNs1558.witt_subspace_prop_of_mvpoly_poly_lem_190 prop_fld_212 hb, ArtinGaloisNs1558.mvpoly_poly_tot_deg_le_lem_60 1 (by simpa using Nat.one_le_two_pow), by simp, by simp [u]⟩
    have hu : AlgOfSize (polynomialRingsDef_208 G g) v (u t) := (h_step_hyp_56674 B _ ι).1 w (u t) (fun l => mono polynomial_rings_exists_lem_690 (hw l)) hq
    have h_step_hyp_47628 : B.ConvexMeasureNs1988 (polynomialRingsDef_208 G g) y := ⟨by simp only [B]; omega, by simp; omega,
      fun k => mono (by omega) (h_step_hyp_22172.2.2 k)⟩
    obtain ⟨Q, h_eq_hyp_5318, h_step_hyp_19510, matrix_linear_eq_lem_12664, h_ne_zero_hyp_604⟩ := hInt B (polynomialRingsDef_208 G g) Empty (Fin r) c y (u t) (h_le_hyp_632 _ (by omega)) h_step_hyp_47628 hu
      (h_step_hyp_15126 t)
    obtain ⟨h_eq_hyp_4996, hPc, hPs⟩ := coeff_nat_deg_le_of_mvpoly_poly_lem_10 h_eq_hyp_746 hG B (σ := Fin r) (m := polynomialRingsDef_804 G g) (P := P t)
      (Q := Q.map (MvPolynomial.map ρ)) (hP t).1 (h_eq_hyp_5318.map _) ((hP t).2.2 _ (by rw [h_step_hyp_14956]; exact h_ne_zero_hyp_604))
      (by simp only [B]; omega) (by simp; omega) (Polynomial.natDegree_map_le.trans h_step_hyp_19510)
      (fun k => by rw [Polynomial.coeff_map]; exact (ArtinGaloisNs594.tot_deg_le_of_mvpoly_poly_lem_354 _ _).trans (matrix_linear_eq_lem_12664 k).1)
      (fun k α => by rw [Polynomial.coeff_map, MvPolynomial.coeff_map, hρ]; exact (matrix_linear_eq_lem_12664 k).2 α)
    obtain ⟨IsPolyCoeffNatDegLePred6, log_height_finrank_log_le_lem_8⟩ := tot_deg_le_of_mvpoly_poly_lem_166 h_step_hyp_56674 B ℓ (P t) t (m := cardAbsDef G g) (by omega) (by omega)
      (fun i => (ht i).trans h_eq_hyp_6982) (by omega) (fun k => (hPc k).trans coreArithmeticDef_306) (fun k i => mono h_eq_hyp_9614 (h_step_hyp_62176 k i)) hPs
    exact ⟨IsPolyCoeffNatDegLePred6, fun β => artin_galois_eq_lem_1952 core_arithmetic_eq_lem_15176 (log_height_finrank_log_le_lem_8 β)⟩
  have hD1 : 1 ≤ IsCoeffNatDegTotDegLePred G g := polynomial_rings_eq_lem_3516
  have h_card_le_hyp_252 : IsCoeffNatDegTotDegLePred G g ^ Fintype.card ι ≤ fourCycleEndpoints G g := Nat.pow_le_pow_right hD1 hι
  let box : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (IsCoeffNatDegTotDegLePred G g ^ Fintype.card ι + 1)
  have h_mem_hyp_784 : ∀ t ∈ box, ∀ i, t i ≤ fourCycleEndpoints G g := fun t ht i =>
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 ht i))).trans h_card_le_hyp_252
  let d := 2 * cardAbsDef G g
  let IsWittSubspaceLePred4 : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (d + 1)
  let V : Finset E := insert 0 (box.biUnion fun t =>
    IsWittSubspaceLePred4.image fun e => (mvpolyPolyAbsDef_2 ℓ (P t) t).coeff (Finsupp.equivFunOnFinite.symm e))
  let s : Finset (MvPolynomial ι E) := box.image fun t => mvpolyPolyAbsDef_2 ℓ (P t) t
  have h_le_hyp_11490 : 1 ≤ G' g := by omega
  have h_card_le_hyp_220 : box.card ≤ (fourCycleEndpoints G g + 1) ^ g := by
    simp only [box, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hι)
  have h_card_le_hyp_24 : IsWittSubspaceLePred4.card ≤ (2 * cardAbsDef G g + 1) ^ g := by
    simp only [IsWittSubspaceLePred4, d, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ]
    exact Nat.pow_le_pow_right (by omega) hι
  have h_le_hyp_2962 : 1 ≤ (2 * cardAbsDef G g + 1) ^ g := Nat.one_le_pow _ _ (by omega)
  refine ⟨V, s, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ =>
      Finset.card_image_le)) 1) ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul h_card_le_hyp_220 h_card_le_hyp_24) 1) matrixDef_610
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ArtinGaloisNs594.abelian_heights_prop_lem_178 ⟨X (), X_ne_zero _, ArtinGaloisNs1558.mvpoly_poly_inj_le_lem_8 (), by simp⟩ h_le_hyp_11490
    · obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
      exact ArtinGaloisNs594.abelian_heights_prop_lem_178 ((prod_prop_lem t (h_mem_hyp_784 t ht)).2 _) coreArithmeticDef_976
  · exact Finset.card_image_le.trans (h_card_le_hyp_220.trans (le_trans (Nat.le_mul_of_pos_right _ h_le_hyp_2962) (by omega)))
  · intro q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨(prod_prop_lem t (h_mem_hyp_784 t ht)).1.trans matrix_linear_eq_zero_lem_1566, fun α => ?_⟩
    by_cases hα : α ∈ (mvpolyPolyAbsDef_2 ℓ (P t) t).support
    · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ⟨α, ?_, by simp⟩⟩)
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
      exact (Finsupp.le_degree i α).trans ((le_totalDegree hα).trans (prod_prop_lem t (h_mem_hyp_784 t ht)).1)
    · rw [notMem_support_iff.1 hα]
      exact Finset.mem_insert_self _ _
  · intro L _ _ x
    constructor
    · intro hx
      refine combinatorics_graph_prop_of_mvpoly_poly_lem_124 hℓ hint P hP fun t ht => hx _ (Finset.mem_image_of_mem _ ?_)
      exact Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (ht i))
    · intro mvpoly_poly_submodule_exists_lem_6 q hq
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
      refine mvpoly_poly_submodule_exists_lem_6 _ ?_
      rw [sum_eq_of_mvpoly_poly_lem_72]
      have e : (fun k => ∑ i, algebraMap E Ω (ℓ k i) * w i) = y := funext fun k => (hℓ k).symm
      rw [e]
      exact (hP t).2.1

end Corollaries.LogCotangent
