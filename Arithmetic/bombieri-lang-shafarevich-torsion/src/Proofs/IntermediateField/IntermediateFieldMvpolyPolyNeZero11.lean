import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly16

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.C.AuxNs5764

open Polynomial

noncomputable section

variable {r : ℕ}

theorem aux_lem_31946 (t : Fin r → ℂ) (S : Finset (aux_sym_3604 t)) :
    ∃ hq : MvPolynomial (Fin r) ℚ, MvPolynomial.aeval t hq ≠ 0 ∧
      ∀ c ∈ S, ∃ p : MvPolynomial (Fin r) ℚ,
        (c : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p := by
  have key : ∀ c : aux_sym_3604 t, ∃ aux_sym_9366 : MvPolynomial (Fin r) ℚ × MvPolynomial (Fin r) ℚ,
      MvPolynomial.aeval t aux_sym_9366.2 ≠ 0 ∧
        (c : ℂ) * MvPolynomial.aeval t aux_sym_9366.2 = MvPolynomial.aeval t aux_sym_9366.1 := by
    intro c
    have hc := c.2
    change (c : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range t) at hc
    rw [IntermediateField.mem_adjoin_iff_div] at hc
    obtain ⟨u, hu, v, aux_sym_6589, huv⟩ := hc
    rw [Algebra.adjoin_range_eq_range_aeval] at hu aux_sym_6589
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hu
    obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).1 aux_sym_6589
    by_cases aux_sym_2439 : MvPolynomial.aeval t q = 0
    · exact ⟨(0, 1), by simp, by simp [huv, aux_sym_2439]⟩
    · exact ⟨(p, q), aux_sym_2439, by rw [huv]; exact div_mul_cancel₀ _ aux_sym_2439⟩
  choose aux_sym_9366 hpq using key
  refine ⟨∏ c ∈ S, (aux_sym_9366 c).2, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun c _ => (hpq c).1
  · intro c hc
    obtain ⟨e, he⟩ : (aux_sym_9366 c).2 ∣ ∏ c ∈ S, (aux_sym_9366 c).2 := Finset.dvd_prod_of_mem _ hc
    refine ⟨(aux_sym_9366 c).1 * e, ?_⟩
    rw [he, map_mul, map_mul, ← mul_assoc, (hpq c).2]

theorem aux_lem_593 (t : Fin r → ℂ) (hq : MvPolynomial (Fin r) ℚ)
    (h0 : MvPolynomial.aeval t hq ≠ 0) : ∃ a : Fin r → ℚ, MvPolynomial.eval a hq ≠ 0 := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have h1 : hq = 0 := MvPolynomial.funext fun a => by simp [aux_sym_8036 a]
  exact h0 (by simp [h1])

theorem aux_lem_28184 (a : Fin r → ℚ) (p : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.aeval (fun i => ((a i : ℚ) : aux_sym_4014)) p = algebraMap ℚ aux_sym_4014 (MvPolynomial.eval a p) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  congr 1

instance h_step_12006 : Algebra.IsAlgebraic ℚ aux_sym_4014 := algebraicClosure.isAlgebraic ℚ ℂ

theorem of_complex_lem_449 (t : Fin r → ℂ) (ht : AlgebraicIndependent ℚ t) : AlgebraicIndependent aux_sym_4014 t :=
  ht.extendScalars aux_sym_4014

theorem aux_sym_216 (t : Fin r → ℂ) (aux_sym_8993 : AlgebraicIndependent aux_sym_4014 t) (hq : MvPolynomial (Fin r) ℚ)
    (a : Fin r → ℚ) (aux_sym_9449 : MvPolynomial.aeval t hq ≠ 0) (ha0 : MvPolynomial.eval a hq ≠ 0)
    {n : ℕ} (z : Fin n → ℂ) (f : Fin n → (aux_sym_3604 t)[X]) (h_step_16576 : ∀ j, (f j).Monic)
    (aux_sym_5102 : ∀ j, aeval (z j) (f j) = 0)
    (h_step_36023 : ∀ j k, ∃ p : MvPolynomial (Fin r) ℚ,
      ((f j).coeff k : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p) :
    ∃ z' : Fin n → aux_sym_4014, (∀ j, ∃ g : ℚ[X], g.Monic ∧ g.natDegree = (f j).natDegree ∧
        aeval (z' j : ℂ) g = 0) ∧
      ∀ P : MvPolynomial (Fin r ⊕ Fin n) aux_sym_4014, MvPolynomial.aeval (Sum.elim t z) P = 0 →
        MvPolynomial.aeval (Sum.elim (fun i => ((a i : ℚ) : ℂ)) (fun j => (z' j : ℂ))) P = 0 := by
  classical
  set h : MvPolynomial (Fin r) aux_sym_4014 := MvPolynomial.map (algebraMap ℚ aux_sym_4014) hq with h_def
  let M : Submonoid (MvPolynomial (Fin r) aux_sym_4014) := Submonoid.powers h
  let L := Localization M
  let aux_sym_7642 : MvPolynomial (Fin r) aux_sym_4014 →+* ℂ :=
    (MvPolynomial.aeval t : MvPolynomial (Fin r) aux_sym_4014 →ₐ[aux_sym_4014] ℂ).toRingHom
  let aux_sym_1756 : MvPolynomial (Fin r) aux_sym_4014 →+* aux_sym_4014 :=
    (MvPolynomial.aeval (fun i => ((a i : ℚ) : aux_sym_4014)) : MvPolynomial (Fin r) aux_sym_4014 →ₐ[aux_sym_4014] aux_sym_4014).toRingHom
  have h_step_15228 : aux_sym_7642 h = MvPolynomial.aeval t hq := MvPolynomial.aeval_map_algebraMap aux_sym_4014 t hq
  have h_step_30681 : ∀ p : MvPolynomial (Fin r) ℚ,
      aux_sym_7642 (MvPolynomial.map (algebraMap ℚ aux_sym_4014) p) = MvPolynomial.aeval t p :=
    fun p => MvPolynomial.aeval_map_algebraMap aux_sym_4014 t p
  have h_step_967 : ∀ p : MvPolynomial (Fin r) ℚ,
      aux_sym_1756 (MvPolynomial.map (algebraMap ℚ aux_sym_4014) p) = algebraMap ℚ aux_sym_4014 (MvPolynomial.eval a p) := by
    intro p
    change MvPolynomial.aeval _ (MvPolynomial.map (algebraMap ℚ aux_sym_4014) p) = _
    rw [MvPolynomial.aeval_map_algebraMap, aux_lem_28184]
  have h_step_35634 : aux_sym_1756 h ≠ 0 := by
    rw [h_def, h_step_967]
    exact (_root_.map_ne_zero _).2 ha0
  have h_step_1985 : Function.Injective aux_sym_7642 := aux_sym_8993
  have h_step_3958 : ∀ y : M, IsUnit (aux_sym_7642 y) := by
    rintro ⟨y, k, rfl⟩
    simp only [map_pow]
    exact (isUnit_iff_ne_zero.2 (h_step_15228 ▸ aux_sym_9449)).pow k
  have h_step_33724 : ∀ y : M, IsUnit (aux_sym_1756 y) := by
    rintro ⟨y, k, rfl⟩
    simp only [map_pow]
    exact (isUnit_iff_ne_zero.2 h_step_35634).pow k
  let ι : L →+* ℂ := IsLocalization.lift h_step_3958
  let φ : L →+* aux_sym_4014 := IsLocalization.lift h_step_33724
  have hι : ∀ p, ι (algebraMap (MvPolynomial (Fin r) aux_sym_4014) L p) = aux_sym_7642 p := IsLocalization.lift_eq h_step_3958
  have hφ : ∀ p, φ (algebraMap (MvPolynomial (Fin r) aux_sym_4014) L p) = aux_sym_1756 p := IsLocalization.lift_eq h_step_33724
  have h_step_25634 : Function.Injective ι := by
    refine (IsLocalization.lift_injective_iff h_step_3958).2 fun p q => ⟨fun e => ?_, fun e => ?_⟩
    · have e2 := congrArg ι e
      rwa [hι, hι] at e2
    · rw [h_step_1985 e]
  letI : Algebra L ℂ := ι.toAlgebra
  have hlift : ∀ j, ∃ q : L[X], q.Monic ∧ q.natDegree = (f j).natDegree ∧
      q.map ι = (f j).map (algebraMap (aux_sym_3604 t) ℂ) ∧
      ∀ k, ∃ p : MvPolynomial (Fin r) ℚ,
        q.coeff k * algebraMap (MvPolynomial (Fin r) aux_sym_4014) L h = algebraMap (MvPolynomial (Fin r) aux_sym_4014) L (MvPolynomial.map (algebraMap ℚ aux_sym_4014) p) := by
    intro j
    have hl : (f j).map (algebraMap (aux_sym_3604 t) ℂ) ∈ Polynomial.lifts ι := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      obtain ⟨p, hp⟩ := h_step_36023 j k
      refine ⟨IsLocalization.mk' L (MvPolynomial.map (algebraMap ℚ aux_sym_4014) p) (⟨h, Submonoid.mem_powers h⟩ : M), ?_⟩
      have e1 := congrArg ι (IsLocalization.mk'_spec L (MvPolynomial.map (algebraMap ℚ aux_sym_4014) p)
        (⟨h, Submonoid.mem_powers h⟩ : M))
      simp only [map_mul, hι, h_step_30681, h_step_15228] at e1
      rw [← hp] at e1
      rw [coeff_map]
      exact mul_right_cancel₀ aux_sym_9449 e1
    obtain ⟨q, hqm, h_step_8192, h_step_20772⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((h_step_16576 j).map _)
    refine ⟨q, h_step_20772, by rw [h_step_8192, (h_step_16576 j).natDegree_map], hqm, fun k => ?_⟩
    obtain ⟨p, hp⟩ := h_step_36023 j k
    refine ⟨p, h_step_25634 ?_⟩
    simp only [map_mul, hι, h_step_30681, h_step_15228]
    rw [← hp, ← coeff_map, hqm, coeff_map]
    rfl
  choose qs h_step_20772 h_step_32603 h_step_8780 h_step_50824 using hlift
  have hint : ∀ j, IsIntegral L (z j) := by
    intro j
    refine ⟨qs j, h_step_20772 j, ?_⟩
    change eval₂ ι (z j) (qs j) = 0
    rw [← eval_map, h_step_8780 j, eval_map, ← aeval_def]
    exact aux_sym_5102 j
  let A : Subalgebra L ℂ := Algebra.adjoin L (Set.range z)
  haveI : Algebra.IsIntegral L A := Algebra.IsIntegral.adjoin (by rintro _ ⟨j, rfl⟩; exact hint j)
  have h_step_52779 : Function.Injective (algebraMap L A) := fun l l' e =>
    h_step_25634 (congrArg Subtype.val e)
  have h_step_22458 : Function.Surjective φ := fun q => ⟨algebraMap (MvPolynomial (Fin r) aux_sym_4014) L (MvPolynomial.C q), by
    rw [hφ]; simp [aux_sym_1756]⟩
  haveI hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ h_step_22458
  obtain ⟨Q, h_step_39640, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) (RingHom.ker φ)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 h_step_52779]; exact bot_le)
  haveI := h_step_39640
  let aux_sym_5078 : aux_sym_4014 →+* L := (algebraMap (MvPolynomial (Fin r) aux_sym_4014) L).comp MvPolynomial.C
  have hφc : ∀ q, φ (aux_sym_5078 q) = q := fun q => by
    change φ (algebraMap (MvPolynomial (Fin r) aux_sym_4014) L (MvPolynomial.C q)) = q
    rw [hφ]; simp [aux_sym_1756]
  let ψ : aux_sym_4014 →+* A ⧸ Q := (Ideal.Quotient.mk Q).comp ((algebraMap L A).comp aux_sym_5078)
  have h_step_8001 : ∀ l : L, Ideal.Quotient.mk Q (algebraMap L A l) = ψ (φ l) := by
    intro l
    change _ = Ideal.Quotient.mk Q (algebraMap L A (aux_sym_5078 (φ l)))
    rw [Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_comap, ← Ideal.under_def, hQ, RingHom.mem_ker, map_sub, hφc, sub_self]
  letI : Algebra aux_sym_4014 (A ⧸ Q) := ψ.toAlgebra
  haveI : Algebra.IsIntegral aux_sym_4014 (A ⧸ Q) := ⟨fun u => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨p, hp, h_step_40064⟩ := Algebra.IsIntegral.isIntegral (R := L) v
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hc : (algebraMap aux_sym_4014 (A ⧸ Q)).comp φ = (Ideal.Quotient.mk Q).comp (algebraMap L A) :=
      RingHom.ext fun l => (h_step_8001 l).symm
    rw [eval₂_map, hc, ← hom_eval₂, h_step_40064, map_zero]⟩
  have hbij : Function.Bijective ψ := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := aux_sym_4014)
  let e := RingEquiv.ofBijective ψ hbij
  let s : A →+* aux_sym_4014 := e.symm.toRingHom.comp (Ideal.Quotient.mk Q)
  have hs : ∀ u, ψ (s u) = Ideal.Quotient.mk Q u := fun u => e.apply_symm_apply _
  have hsL : ∀ l, s (algebraMap L A l) = φ l := fun l => hbij.1 (by rw [hs, h_step_8001])
  let aux_sym_2648 : Fin n → A := fun j => ⟨z j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  refine ⟨fun j => s (aux_sym_2648 j), fun j => ?_, fun P hP => ?_⟩
  ·
    have h_step_18726 : aeval (aux_sym_2648 j) (qs j) = 0 := by
      apply Subtype.val_injective
      change A.val (aeval (aux_sym_2648 j) (qs j)) = 0
      rw [← aeval_algHom_apply]
      change eval₂ ι (z j) (qs j) = 0
      rw [← eval_map, h_step_8780 j, eval_map, ← aeval_def]
      exact aux_sym_5102 j
    have aux_sym_10234 : ((qs j).map φ).eval (s (aux_sym_2648 j)) = 0 := by
      have aux_sym_7858 := congrArg s h_step_18726
      rw [map_zero, aeval_def, hom_eval₂, show s.comp (algebraMap L A) = φ from RingHom.ext hsL] at aux_sym_7858
      rw [eval_map]
      exact aux_sym_7858
    have hl : (qs j).map φ ∈ Polynomial.lifts (algebraMap ℚ aux_sym_4014) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      obtain ⟨p, hp⟩ := h_step_50824 j k
      have e1 := congrArg φ hp
      simp only [map_mul, hφ, h_def, h_step_967] at e1
      refine ⟨MvPolynomial.eval a p / MvPolynomial.eval a hq, ?_⟩
      rw [coeff_map, map_div₀, ← e1, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 ha0)]
    obtain ⟨g, hgm, hgd, h_step_1142⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((h_step_20772 j).map φ)
    refine ⟨g, h_step_1142, by rw [hgd, (h_step_20772 j).natDegree_map, h_step_32603 j], ?_⟩
    rw [show ((s (aux_sym_2648 j) : aux_sym_4014) : ℂ) = algebraMap aux_sym_4014 ℂ (s (aux_sym_2648 j)) from rfl, aeval_algebraMap_apply,
      aeval_def, ← eval_map, hgm, aux_sym_10234, map_zero]
  ·
    let aux_sym_10311 : aux_sym_4014 →+* A := (algebraMap L A).comp aux_sym_5078
    let v : Fin r ⊕ Fin n → A :=
      Sum.elim (fun i => algebraMap L A (algebraMap (MvPolynomial (Fin r) aux_sym_4014) L (MvPolynomial.X i))) aux_sym_2648
    have e0 : MvPolynomial.eval₂ aux_sym_10311 v P = 0 := by
      apply Subtype.val_injective
      change A.val.toRingHom (MvPolynomial.eval₂ aux_sym_10311 v P) = 0
      rw [MvPolynomial.eval₂_comp_left, ← hP, MvPolynomial.aeval_def]
      congr 1
      · ext q
        change ι (algebraMap (MvPolynomial (Fin r) aux_sym_4014) L (MvPolynomial.C q)) = _
        rw [hι]
        simp [aux_sym_7642]
      · funext i
        cases i with
        | inl i =>
          change ι (algebraMap (MvPolynomial (Fin r) aux_sym_4014) L (MvPolynomial.X i)) = _
          rw [hι]
          simp [aux_sym_7642]
        | inr j => rfl
    have e1 := congrArg s e0
    rw [MvPolynomial.eval₂_comp_left, map_zero] at e1
    have aux_sym_9897 : s.comp aux_sym_10311 = RingHom.id aux_sym_4014 := RingHom.ext fun q => by
      change s (algebraMap L A (aux_sym_5078 q)) = q
      rw [hsL, hφc]
    rw [aux_sym_9897] at e1
    have e2 := congrArg (algebraMap aux_sym_4014 ℂ) e1
    rw [MvPolynomial.eval₂_comp_left, map_zero] at e2
    rw [← e2, MvPolynomial.aeval_def]
    congr 1
    funext i
    cases i with
    | inl i =>
      change ((a i : ℚ) : ℂ) = algebraMap aux_sym_4014 ℂ (s (algebraMap L A (algebraMap (MvPolynomial (Fin r) aux_sym_4014) L (MvPolynomial.X i))))
      rw [hsL, hφ]
      simp [aux_sym_1756]
    | inr j => rfl

def mvpolyPolyAlgHomDef_26 (r : ℕ) (b : ℚ[X]) : MvPolynomial (Fin r ⊕ Fin 3) aux_sym_4014 :=
  Polynomial.aeval (MvPolynomial.X (Sum.inr 0)) (b.map (algebraMap ℚ aux_sym_4014)) *
    MvPolynomial.X (Sum.inr 2) - 1

theorem mvpoly_aeval_eq_of_poly_lem_10 (b : ℚ[X]) (v : Fin r ⊕ Fin 3 → ℂ) :
    MvPolynomial.aeval v (mvpolyPolyAlgHomDef_26 r b) = aeval (v (Sum.inr 0)) b * v (Sum.inr 2) - 1 := by
  rw [mvpolyPolyAlgHomDef_26, map_sub, map_mul, map_one, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply,
    MvPolynomial.aeval_X, Polynomial.aeval_map_algebraMap]

end

end aux_sym_1422.C.AuxNs5764

namespace aux_sym_1422.C

open Polynomial

theorem aux_lem_2668 : aux_sym_8862 := by
  intro r t ht m x y hx hy hdx hdy b hb
  classical
  have aux_sym_8993 := AuxNs5764.of_complex_lem_449 t ht
  set w : ℂ := (aeval x b)⁻¹ with h_step_1823
  have hxi : IsIntegral (aux_sym_3604 t) x := hx.isIntegral
  have hβ : IsAlgebraic (aux_sym_3604 t) (aeval x b) := by
    rw [← Polynomial.aeval_map_algebraMap (aux_sym_3604 t)]
    exact (adjoin_le_integralClosure hxi (Polynomial.aeval_mem_adjoin_singleton _ x)).isAlgebraic
  have hw : IsAlgebraic (aux_sym_3604 t) w := hβ.inv
  let z : Fin 3 → ℂ := ![x, y, w]
  have hz : ∀ j, IsIntegral (aux_sym_3604 t) (z j) := by
    intro j
    fin_cases j
    · exact hxi
    · exact hy.isIntegral
    · exact hw.isIntegral
  let f : Fin 3 → (aux_sym_3604 t)[X] := fun j => minpoly (aux_sym_3604 t) (z j)
  obtain ⟨hq, aux_sym_9449, hS⟩ := AuxNs5764.aux_lem_31946 t
    (Finset.univ.biUnion fun j => (Finset.range ((f j).natDegree + 1)).image (f j).coeff)
  obtain ⟨a, ha0⟩ := AuxNs5764.aux_lem_593 t hq aux_sym_9449
  have h_step_36023 : ∀ j k, ∃ p : MvPolynomial (Fin r) ℚ,
      ((f j).coeff k : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p := by
    intro j k
    by_cases hk : k ≤ (f j).natDegree
    · exact hS _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
        Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), rfl⟩⟩)
    · refine ⟨0, ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk)]
      simp
  obtain ⟨z', aux_sym_8921, hP⟩ := AuxNs5764.aux_sym_216 t aux_sym_8993 hq a aux_sym_9449 ha0 z f
    (fun j => minpoly.monic (hz j)) (fun j => minpoly.aeval _ _) h_step_36023
  have h_step_13311 : ∀ j, (minpoly ℚ (z' j : ℂ)).natDegree ≤ (f j).natDegree := by
    intro j
    obtain ⟨g, h_step_1142, hgd, hg0⟩ := aux_sym_8921 j
    rw [← hgd]
    exact natDegree_le_natDegree (minpoly.min ℚ _ h_step_1142 hg0)
  refine ⟨a, z' 0, z' 1, ?_, (h_step_13311 0).trans hdx, (h_step_13311 1).trans hdy, fun P hP0 => ?_⟩
  · intro aux_sym_989
    have e := hP (AuxNs5764.mvpolyPolyAlgHomDef_26 r b) (by
      rw [AuxNs5764.mvpoly_aeval_eq_of_poly_lem_10]
      simp [z, w, hb])
    rw [AuxNs5764.mvpoly_aeval_eq_of_poly_lem_10] at e
    simp [aux_sym_989] at e
  · have aux_sym_6589 : Sum.elim t z ∘ Sum.map id Fin.castSucc = Sum.elim t ![x, y] := by
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    have hv' : (Sum.elim (fun i => ((a i : ℚ) : ℂ)) fun j => (z' j : ℂ)) ∘ Sum.map id Fin.castSucc =
        Sum.elim (fun i => ((a i : ℚ) : ℂ)) ![(z' 0 : ℂ), (z' 1 : ℂ)] := by
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    have e := hP (MvPolynomial.rename (Sum.map id Fin.castSucc) P)
      (by rw [MvPolynomial.aeval_rename, aux_sym_6589]; exact hP0)
    rwa [MvPolynomial.aeval_rename, hv'] at e

theorem aux_lem_17308 : polyComplexDef := aux_lem_19066 aux_lem_2668

end aux_sym_1422.C
