import Proofs.PolynomialRings.KPrimeIff40
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.K
open MvPolynomial Module Set
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}

omit [Fintype ι] in
theorem tot_deg_le_of_mvpoly_poly_lem_290 {q : σ → MvPolynomial ι k} (hq : ∀ a, (q a).totalDegree ≤ T) (χ : MvPolynomial σ k) :
    (aeval q χ).totalDegree ≤ χ.totalDegree * T := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun a _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hq a))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (le_totalDegree hd)
omit [Fintype ι] in
theorem artin_galois_exists_lem_590 [IsAlgClosed Ω] {y' : σ → Ω'} {y : σ → Ω} (h : polyIdealPrimeDef k y' ≤ polyIdealPrimeDef k y) : ∃ (O : ValuationSubring Ω') (r : Ω' → Ω),
    Over k O ∧ ArtinGaloisNs3042.PolynomialRingsNs1896.ArtinGaloisNs1788 k O r ∧ ∀ a, y' a ∈ O ∧ r (y' a) = y a := by
  classical
  let φ := (aeval y' : MvPolynomial σ k →ₐ[k] Ω').toRingHom
  obtain ⟨ξ, hξ⟩ : ∃ ξ : φ.range →+* Ω, ∀ P, ξ (φ.rangeRestrict P) = aeval y P :=
    ⟨φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨(aeval y : _ →ₐ[k] Ω).toRingHom, fun P hP =>
      h (prime_iff_lem_40.2 (congrArg Subtype.val (RingHom.mem_ker.1 hP)))⟩, fun P => RingHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩
  obtain ⟨O, hle, ρ, h1, h2⟩ := ArtinGaloisNs3042.val_iff_lem_320 φ.range ξ
  have e : ∀ (P : MvPolynomial σ k) {a} (_ : aeval y' P = a), ∃ ha : a ∈ O, ρ ⟨a, ha⟩ = aeval y P := by
    rintro P _ rfl
    exact ⟨hle ⟨P, rfl⟩, (h1 (φ.rangeRestrict P)).trans (hξ P)⟩
  exact ⟨O, fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0, fun c => (e _ (aeval_C _ c)).1, ArtinGaloisNs3042.PolynomialRingsNs1896.artin_galois_prop_of_val_lem_36 _ ρ
    (fun c => (e _ (aeval_C _ c)).2.trans (aeval_C _ c)) h2 fun a ha => dif_pos ha, fun a => ⟨(e _ (aeval_X _ a)).1,
      (dif_pos (e _ (aeval_X _ a)).1).trans ((e _ (aeval_X _ a)).2.trans (aeval_X _ a))⟩⟩
theorem core_arithmetic_prop_lem_2 [CharZero k] [IsAlgClosed Ω] (hT : 2 ≤ T) (hS : PolynomialRingsLemmasNs S T) {z' : ι → Ω'} (hz : Top S z') {z : ι → Ω}
    (hn : ¬ polyIdealPrimeDef k z' ≤ polyIdealPrimeDef k z) : ∃ r ∈ polyIdealPrimeDef k z', r ∉ polyIdealPrimeDef k z ∧ r.totalDegree ≤ T ^ (2 * Fintype.card ι) := by
  obtain ⟨I, -, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := sum_exists_lem (k := k) z' (J := ∅) algebraicIndependent_empty_type
  obtain ⟨c, hc⟩ := mvpoly_poly_exists_lem_94 (k := k) ((fun i : I => z' i) ∘ (Fintype.equivFin I).symm) z' fun i => by
    rw [WittSubspaceNs1056, (Equiv.surjective _).range_comp]; exact core_arithmetic_le_lem_2850 i
  obtain ⟨lin, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ : ∃ lin : (ι → k) → MvPolynomial ι k, (∀ c, (lin c).totalDegree ≤ 1) ∧
      (∀ c (x : ι → Ω), aeval x (lin c) = ∑ i, c i • x i) ∧ ∀ c, ∑ i, c i • z' i = aeval z' (lin c) :=
    ⟨fun c => ∑ i, c i • X i, fun c => totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le _ _).trans (totalDegree_X i).le,
      fun c x => by simp, fun c => by simp⟩
  simp only [core_arithmetic_le_lem_1308] at hc
  have int : ∀ i, IsIntegral (Algebra.adjoin k (range fun a => aeval z' (lin (c a)))) (z' i) := fun i => artin_galois_prop_lem_2150 hc
    (isIntegral_algebraMap (x := (⟨z' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (range z'))))
  have val_eq_of_prime_lem_22 : AlgebraicIndependent k fun a => aeval z' (lin (c a)) := ideal_iff_of_mvpoly_poly_lem_4.2 ((Nat.cast_le.2 (Fintype.card_fin _).le).trans
    ((ideal_iff_of_mvpoly_poly_lem_4.1 core_arithmetic_le_lem_4728).trans (finrank_le_lem_280 (t := fun a => aeval z' (lin (c a))) fun i => (int i.1).isAlgebraic)))
  obtain ⟨d, hd⟩ := ArtinGaloisNs3042.D.val_ne_lem_10 (k := k) _ ((finite_of_encard_le_coe (ArtinGaloisNs3042.D.ncard_abs_le_lem_64 z' (fun a => lin (c a)) (mvpoly_poly_abs_eq_lem val_eq_of_prime_lem_22)
    int Ω fun a => aeval z (lin (c a)))).insert z)
  obtain ⟨Y, sumDef_200, core_arithmetic_le_lem_1694, y2⟩ : ∃ Y : Option (Fin (Fintype.card I)) → MvPolynomial ι k, (∀ o, (Y o).totalDegree ≤ 1) ∧ Y none = lin d ∧
    ∀ a, lin (c a) = Y (some a) := ⟨fun o => lin (o.elim d c), fun _ => l1 _, rfl, fun _ => rfl⟩
  simp only [y2] at hc val_eq_of_prime_lem_22 hd
  obtain ⟨R, -, r2, matrix_linear_le_lem_238⟩ := mvpoly_poly_irred_iff_lem_2 (by omega) hS Y (fun o => (sumDef_200 o).trans (by omega)) hz val_eq_of_prime_lem_22 fun i => by
    simp only [← y2]; exact (int i).isAlgebraic
  refine ⟨aeval Y R, prime_iff_lem_40.2 ((comp_aeval_apply Y (aeval z') R).trans ((matrix_linear_le_lem_238 R).2 dvd_rfl)), fun h => hn ?_,
    (tot_deg_le_of_mvpoly_poly_lem_290 sumDef_200 R).trans ((mul_one _).trans_le (r2.trans (artin_galois_le_of_nat_deg_lem hT _)))⟩
  obtain ⟨O, r, o, hr, e⟩ := artin_galois_exists_lem_590 (k := k) (y' := fun o => aeval z' (Y o)) (y := fun o => aeval z (Y o)) fun P hP =>
    Ideal.mem_of_dvd _ ((matrix_linear_le_lem_238 P).1 (prime_iff_lem_40.1 hP)) (prime_iff_lem_40.2 ((comp_aeval_apply Y (aeval z) R).symm.trans (prime_iff_lem_40.1 h)))
  have ev := hr.aeval o (artin_galois_mem_lem_910 (hc O o) fun a => (e (some a)).1)
  have le : polyIdealPrimeDef k z' ≤ polyIdealPrimeDef k (r ∘ z') := fun P hP =>
    prime_iff_lem_40.2 (by rw [ev, prime_iff_lem_40.1 hP, ← map_zero (aeval (R := k) z'), ← ev, map_zero])
  have e0 := (ev (Y none)).trans (e none).2
  rw [core_arithmetic_le_lem_1694, sqrtNormIntegralDef, sqrtNormIntegralDef] at e0
  rwa [hd (Or.inr ⟨le, fun a => (ev (Y (some a))).trans (e (some a)).2⟩) (Or.inl rfl) e0] at le
theorem card_eq_lem_244 : CoreArithmeticNs3954 := fun ι _ => ⟨2 * Fintype.card ι + 2 * Fintype.card ι, fun T S Ω _ _ z hT hS hz => by
  obtain ⟨s, r, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := card_dvd_lem (matrix_linear_iff_lem.1 hz) (fun r => r.totalDegree ≤ T ^ (2 * Fintype.card ι)) fun Q hQ hn => by
    obtain ⟨L, _, _, _, z', rfl⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem hQ.1.1
    rw [← ArtinGaloisNs3042.PolynomialRingsNs1896.ideal_mem_lem_218 (IsScalarTower.toAlgHom ArtinGaloisStruct462 Ω (AlgebraicClosure Ω)) z] at hn ⊢
    exact core_arithmetic_prop_lem_2 hT hS (matrix_linear_iff_lem.2 hQ) hn
  refine ⟨_, (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ s2).trans ?_), mt prime_iff_lem_40.2 witt_subspace_eq_lem_2272,
    fun a ha h => witt_subspace_eq_lem_3180 _ (RingHom.ker_isPrime _) (Ideal.span_le.2 ha) (mt prime_iff_lem_40.1 h)⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (card_le_of_mvpoly_poly_lem_4 hT hS s s1)⟩

end
end ArtinGaloisNs2890.K
