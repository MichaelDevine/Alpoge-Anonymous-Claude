import Proofs.IntermediateField.IntermediateFieldMvpolyIdealIff5
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.K
open MvPolynomial Module Set
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_sym_407 Over aux_sym_9734)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}

omit [Fintype ι] in
theorem mvpoly_aeval_le_lem_32 {q : σ → MvPolynomial ι k} (hq : ∀ a, (q a).totalDegree ≤ T) (χ : MvPolynomial σ k) :
    (aeval q χ).totalDegree ≤ χ.totalDegree * T := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun a _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hq a))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (le_totalDegree hd)
omit [Fintype ι] in
theorem aux_lem_19153 [IsAlgClosed Ω] {y' : σ → Ω'} {y : σ → Ω} (h : aux_sym_407 k y' ≤ aux_sym_407 k y) : ∃ (O : ValuationSubring Ω') (r : Ω' → Ω),
    Over k O ∧ aux_sym_10583.aux_sym_9015.AuxNs3959 k O r ∧ ∀ a, y' a ∈ O ∧ r (y' a) = y a := by
  classical
  let φ := (aeval y' : MvPolynomial σ k →ₐ[k] Ω').toRingHom
  obtain ⟨ξ, hξ⟩ : ∃ ξ : φ.range →+* Ω, ∀ P, ξ (φ.rangeRestrict P) = aeval y P :=
    ⟨φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨(aeval y : _ →ₐ[k] Ω).toRingHom, fun P hP =>
      h (aeval_iff_lem_7.2 (congrArg Subtype.val (RingHom.mem_ker.1 hP)))⟩, fun P => RingHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩
  obtain ⟨O, hle, ρ, h1, h2⟩ := aux_sym_10583.ring_hom_iff_of_subring_lem φ.range ξ
  have e : ∀ (P : MvPolynomial σ k) {a} (_ : aeval y' P = a), ∃ ha : a ∈ O, ρ ⟨a, ha⟩ = aeval y P := by
    rintro P _ rfl
    exact ⟨hle ⟨P, rfl⟩, (h1 (φ.rangeRestrict P)).trans (hξ P)⟩
  exact ⟨O, fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0, fun c => (e _ (aeval_C _ c)).1, aux_sym_10583.aux_sym_9015.of_ring_hom_alg_hom_lem_35 _ ρ
    (fun c => (e _ (aeval_C _ c)).2.trans (aeval_C _ c)) h2 fun a ha => dif_pos ha, fun a => ⟨(e _ (aeval_X _ a)).1,
      (dif_pos (e _ (aeval_X _ a)).1).trans ((e _ (aeval_X _ a)).2.trans (aeval_X _ a))⟩⟩
theorem aux_sym_23 [CharZero k] [IsAlgClosed Ω] (hT : 2 ≤ T) (hS : AuxNs6552 S T) {z' : ι → Ω'} (hz : Top S z') {z : ι → Ω}
    (hn : ¬ aux_sym_407 k z' ≤ aux_sym_407 k z) : ∃ r ∈ aux_sym_407 k z', r ∉ aux_sym_407 k z ∧ r.totalDegree ≤ T ^ (2 * Fintype.card ι) := by
  obtain ⟨I, -, aux_sym_7635, aux_sym_4725⟩ := aux_lem_44 (k := k) z' (J := ∅) algebraicIndependent_empty_type
  obtain ⟨c, hc⟩ := aux_sym_3263 (k := k) ((fun i : I => z' i) ∘ (Fintype.equivFin I).symm) z' fun i => by
    rw [aux_sym_9507, (Equiv.surjective _).range_comp]; exact aux_sym_4725 i
  obtain ⟨lin, l1, aux_sym_1247, aux_sym_2187⟩ : ∃ lin : (ι → k) → MvPolynomial ι k, (∀ c, (lin c).totalDegree ≤ 1) ∧
      (∀ c (x : ι → Ω), aeval x (lin c) = ∑ i, c i • x i) ∧ ∀ c, ∑ i, c i • z' i = aeval z' (lin c) :=
    ⟨fun c => ∑ i, c i • X i, fun c => totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le _ _).trans (totalDegree_X i).le,
      fun c x => by simp, fun c => by simp⟩
  simp only [aux_sym_2187] at hc
  have int : ∀ i, IsIntegral (Algebra.adjoin k (range fun a => aeval z' (lin (c a)))) (z' i) := fun i => aux_lem_23021 hc
    (isIntegral_algebraMap (x := (⟨z' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (range z'))))
  have aux_sym_6253 : AlgebraicIndependent k fun a => aeval z' (lin (c a)) := aux_iff_lem_877.2 ((Nat.cast_le.2 (Fintype.card_fin _).le).trans
    ((aux_iff_lem_877.1 aux_sym_7635).trans (aux_sym_8621 (t := fun a => aeval z' (lin (c a))) fun i => (int i.1).isAlgebraic)))
  obtain ⟨d, hd⟩ := aux_sym_10583.D.aux_sym_6958 (k := k) _ ((finite_of_encard_le_coe (aux_sym_10583.D.aux_le_lem_10039 z' (fun a => lin (c a)) (aux_lem_415 aux_sym_6253)
    int Ω fun a => aeval z (lin (c a)))).insert z)
  obtain ⟨Y, aux_sym_3129, aux_sym_2778, y2⟩ : ∃ Y : Option (Fin (Fintype.card I)) → MvPolynomial ι k, (∀ o, (Y o).totalDegree ≤ 1) ∧ Y none = lin d ∧
    ∀ a, lin (c a) = Y (some a) := ⟨fun o => lin (o.elim d c), fun _ => l1 _, rfl, fun _ => rfl⟩
  simp only [y2] at hc aux_sym_6253 hd
  obtain ⟨R, -, r2, aux_sym_1252⟩ := mvpoly_card_iff_lem (by omega) hS Y (fun o => (aux_sym_3129 o).trans (by omega)) hz aux_sym_6253 fun i => by
    simp only [← y2]; exact (int i).isAlgebraic
  refine ⟨aeval Y R, aeval_iff_lem_7.2 ((comp_aeval_apply Y (aeval z') R).trans ((aux_sym_1252 R).2 dvd_rfl)), fun h => hn ?_,
    (mvpoly_aeval_le_lem_32 aux_sym_3129 R).trans ((mul_one _).trans_le (r2.trans (aux_sym_32 hT _)))⟩
  obtain ⟨O, r, o, hr, e⟩ := aux_lem_19153 (k := k) (y' := fun o => aeval z' (Y o)) (y := fun o => aeval z (Y o)) fun P hP =>
    Ideal.mem_of_dvd _ ((aux_sym_1252 P).1 (aeval_iff_lem_7.1 hP)) (aeval_iff_lem_7.2 ((comp_aeval_apply Y (aeval z) R).symm.trans (aeval_iff_lem_7.1 h)))
  have ev := hr.aeval o (aux_mem_lem_1821 (hc O o) fun a => (e (some a)).1)
  have le : aux_sym_407 k z' ≤ aux_sym_407 k (r ∘ z') := fun P hP =>
    aeval_iff_lem_7.2 (by rw [ev, aeval_iff_lem_7.1 hP, ← map_zero (aeval (R := k) z'), ← ev, map_zero])
  have e0 := (ev (Y none)).trans (e none).2
  rw [aux_sym_2778, aux_sym_1247, aux_sym_1247] at e0
  rwa [hd (Or.inr ⟨le, fun a => (ev (Y (some a))).trans (e (some a)).2⟩) (Or.inl rfl) e0] at le
theorem aux_lem_11762 : aux_sym_10825 := fun ι _ => ⟨2 * Fintype.card ι + 2 * Fintype.card ι, fun T S Ω _ _ z hT hS hz => by
  obtain ⟨s, r, s1, s2, aux_sym_7098, aux_sym_9858⟩ := aux_lem_1681 (aux_iff_lem_2.1 hz) (fun r => r.totalDegree ≤ T ^ (2 * Fintype.card ι)) fun Q hQ hn => by
    obtain ⟨L, _, _, _, z', rfl⟩ := aux_sym_10583.D.aux_sym_296 hQ.1.1
    rw [← aux_sym_10583.aux_sym_9015.aux_lem_29514 (IsScalarTower.toAlgHom aux_sym_7787 Ω (AlgebraicClosure Ω)) z] at hn ⊢
    exact aux_sym_23 hT hS (aux_iff_lem_2.2 hQ) hn
  refine ⟨_, (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ s2).trans ?_), mt aeval_iff_lem_7.2 aux_sym_7098,
    fun a ha h => aux_sym_9858 _ (RingHom.ker_isPrime _) (Ideal.span_le.2 ha) (mt aeval_iff_lem_7.1 h)⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (card_le_of_mvpoly_ideal_lem hT hS s s1)⟩

end
end aux_sym_10004.K
