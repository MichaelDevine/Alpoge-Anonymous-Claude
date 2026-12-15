module
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsNs958

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Arithmetic2.AbelianHeights Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_828 {σ : Type} {b b' : ℕ} (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : Bounded2 b P) :
    Bounded2 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem mvpoly_poly_supp_eq_lem_18 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (l : σ) : Bounded2 b (X l : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X l).le.trans hb, ?_⟩
  simp [support_X, Nat.one_le_two_pow]

private theorem mvpoly_poly_supp_le_lem_146 {σ : Type} (b : ℕ) : Bounded2 b (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, support_C]
  simp [Nat.one_le_two_pow]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1006 {σ : Type} {b b' : ℕ} (N : ℕ) {P : MvPolynomial σ ℤ} (hP : Bounded2 b P)
    (hb : b ≤ b') (hN : N * 2 ^ b ≤ 2 ^ b') : Bounded2 b' (C (N : ℤ) * P) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hP.1.trans hb), ?_⟩
  calc ∑ a ∈ (C (N : ℤ) * P).support, ((C (N : ℤ) * P).coeff a).natAbs
      = ∑ a ∈ P.support, ((C (N : ℤ) * P).coeff a).natAbs := by
        refine Finset.sum_subset (fun a ha => ?_) (fun a _ ha => ?_)
        · rw [mem_support_iff, coeff_C_mul] at ha
          rw [mem_support_iff]
          exact right_ne_zero_of_mul ha
        · rw [notMem_support_iff.1 ha, Int.natAbs_zero]
    _ = N * ∑ a ∈ P.support, (P.coeff a).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ N * 2 ^ b := Nat.mul_le_mul_left _ hP.2
    _ ≤ 2 ^ b' := hN

private theorem artin_galois_prop_lem_278 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {b b' : ℕ} (h : b ≤ b')
    (hx : AlgOfSize b y x) : AlgOfSize b' y x := by
  obtain ⟨H, hH, h_step_hyp_60686, h_step_hyp_45232⟩ := hx
  exact ⟨H, hH, polynomial_rings_prop_of_mvpoly_poly_lem_828 h h_step_hyp_60686, h_step_hyp_45232⟩

private theorem core_arithmetic_le_lem_1056 (n : ℕ) : n ! ≤ 2 ^ n ^ 2 :=
  calc n ! ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    _ = 2 ^ n ^ 2 := by rw [← pow_mul, sq]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_372 (T : PolynomialRingsNs1592 g M) (P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 P) = aeval (fun l => IsCardAbsSumLePred2 T (.inl l)) P := by
  rw [T.witt_subspace_eq_of_mvpoly_poly_lem_310]
  refine DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (wittSubspaceDef_446 g).comp T.ρ)
    (g := (aeval (fun l => IsCardAbsSumLePred2 T (.inl l)) : MvPolynomial _ ℤ →ₐ[ℤ] CoreArithmeticStruct348 g).toRingHom)
    (fun n => ?_) (fun l => ?_)) P
  · simp
  · show wittSubspaceDef_446 g (T.ρ (X l)) = aeval (fun l => IsCardAbsSumLePred2 T (.inl l)) (X l)
    rw [aeval_X]
    rfl

theorem MvpolyPolyStruct406 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : IsWittSubspaceEqPred448 G) {s : ℕ} (T : PolynomialRingsNs1592 g M)
    (hs : PolynomialRingsBoundsNs2 T s) {N : ℕ} (hN : 0 < N) (h_supp_mem_hyp_60 : N ∣ (G s)!)
    {F : MatrixLinearNs1642 T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) g} (hF : T.ComplexAnalyticStruct8 N F)
    (h_step_hyp_46074 : ∀ a, ∃ c, F.coord a = coreArithmeticDef_2682 M c) (hcard : card F.val_fld_466 ≤ s) (i : F.Open)
    (c : F.val_fld_466) :
    ∃ (τ : Type) (_ : Fintype τ) (y : τ → CoreArithmeticStruct348 g) (hy : AlgebraicIndependent ℚ y) (ι : Type) (_ : Fintype ι)
      (w : ι → CoreArithmeticStruct348 g) (π : MvPolynomial ι ℤ →+* artin_galois_eq_lem_7100 (matrixLinearDef_4 (CoreArithmeticStruct348 g) (F.den i)) F.coord c),
      (ArtinGaloisNs758.mk (CoreArithmeticStruct348 g) τ y hy).ConvexMeasureNs1988 (G (2 * G s ^ 2)) w ∧ Function.Surjective π ∧
      RingHom.ker π = primePrimeDef w ∧
      ∀ a, ∃ l, (π (X l) : CoreArithmeticStruct348 g) = F.coord a / F.coord c ∧ w l ≠ 0 := by
  classical
  obtain ⟨τ, _, y, hy, hτ, h_step_hyp_9142, hsize⟩ := hs.sized
  have h_eq_hyp_4808 := hT.1.1.2.1
  have hsG : s < G s := (Nat.lt_pow_self (by omega : 1 < s + 2)).trans_le (hG.2 s) |>.trans_le' (by omega)
  have h_le_hyp_13058 : G s ≤ G s ^ 2 := Nat.le_self_pow two_ne_zero _
  have finrank_le_lem_260 : s ≤ 2 * G s ^ 2 := by omega
  have hb1 : 1 ≤ 2 * G s ^ 2 := by omega
  have hbG : 2 * G s ^ 2 ≤ G (2 * G s ^ 2) :=
    ((Nat.lt_pow_self (by omega : 1 < 2 * G s ^ 2 + 2)).trans_le (hG.2 _)).le.trans' (by omega)
  have hN' : N * 2 ^ s ≤ 2 ^ (2 * G s ^ 2) :=
    calc N * 2 ^ s ≤ 2 ^ G s ^ 2 * 2 ^ s :=
          Nat.mul_le_mul_right _ ((Nat.le_of_dvd (Nat.factorial_pos _) h_supp_mem_hyp_60).trans (core_arithmetic_le_lem_1056 _))
      _ = 2 ^ (G s ^ 2 + s) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * G s ^ 2) := Nat.pow_le_pow_right two_pos (by omega)
  let E : ArtinGaloisNs758 := ArtinGaloisNs758.mk (CoreArithmeticStruct348 g) τ y hy
  let u : T.cone.θ ⊕ T.cone.η → CoreArithmeticStruct348 g := fun l => IsCardAbsSumLePred2 T (.inl l)
  let A := matrixLinearDef_4 (CoreArithmeticStruct348 g) (F.den i)
  let w : (T.cone.θ ⊕ T.cone.η) ⊕ Option F.val_fld_466 → CoreArithmeticStruct348 g :=
    Sum.elim u fun o => o.elim (algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (F.den i))⁻¹
      fun a => F.coord a / F.coord c
  have hu : ∀ l, AlgOfSize (2 * G s ^ 2) y (u l) := fun l => artin_galois_prop_lem_278 finrank_le_lem_260 (hsize (.inl l))
  have hfc : ∀ a, AlgOfSize (2 * G s ^ 2) y (coreArithmeticDef_2682 M a) := fun a =>
    artin_galois_prop_lem_278 finrank_le_lem_260 (hsize (.inr a))
  have hden : algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (F.den i) ≠ 0 :=
    (map_ne_zero_iff _ T.mvpoly_poly_inj_eq_lem).2 (hF.den_eq i ▸ T.witt_subspace_ne_zero_lem_2 hN _)
  have h_step_hyp_59802 : AlgOfSize (G (2 * G s ^ 2)) y (algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (F.den i))⁻¹ := by
    refine (h_eq_hyp_4808 E (2 * G s ^ 2) _).1 u _ hu ?_
    refine ⟨1, C (N : ℤ) * T.ch (hF.val_fld_904 i), mvpoly_poly_supp_le_lem_146 _,
      polynomial_rings_prop_of_mvpoly_poly_lem_1006 N (hs.forms.2.2.1 _) finrank_le_lem_260 hN', ?_, ?_⟩
    · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_372, ← PolynomialRingsNs1592.mvpolyPolyDerivDef_4, ← hF.den_eq]
      exact hden
    · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_372, ← PolynomialRingsNs1592.mvpolyPolyDerivDef_4, ← hF.den_eq, map_one]
      exact mul_inv_cancel₀ hden
  have h_step_hyp_60070 : ∀ a, AlgOfSize (G (2 * G s ^ 2)) y (F.coord a / F.coord c) := fun a => by
    obtain ⟨matrix_deriv_coeff_eq_lem, hca⟩ := h_step_hyp_46074 a
    obtain ⟨cc, hcc⟩ := h_step_hyp_46074 c
    refine (h_eq_hyp_4808 E (2 * G s ^ 2) _).1 (coreArithmeticDef_2682 M) _ hfc ?_
    refine ⟨X matrix_deriv_coeff_eq_lem, X cc, mvpoly_poly_supp_eq_lem_18 hb1 _, mvpoly_poly_supp_eq_lem_18 hb1 _, ?_, ?_⟩
    · rw [aeval_X, ← hcc]
      exact F.witt_subspace_ne_zero_lem_272 c
    · rw [aeval_X, aeval_X, ← hca, ← hcc]
      exact mul_div_cancel₀ _ (F.witt_subspace_ne_zero_lem_272 c)
  have hR : ∀ r : T.cone.MvpolyPolyStruct298, algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) r ∈ artin_galois_eq_lem_7100 A F.coord c := fun r =>
    (artin_galois_eq_lem_7100 A F.coord c).algebraMap_mem (algebraMap T.cone.MvpolyPolyStruct298 A r)
  have hinv : (algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (F.den i))⁻¹ ∈ artin_galois_eq_lem_7100 A F.coord c :=
    (artin_galois_eq_lem_7100 A F.coord c).algebraMap_mem (⟨_, Algebra.subset_adjoin rfl⟩ : A)
  have hw : ∀ l, w l ∈ artin_galois_eq_lem_7100 A F.coord c := by
    rintro (l | _ | a)
    · exact hR (T.cone.zmodDef_152 (X l))
    · exact hinv
    · exact Algebra.subset_adjoin ⟨a, rfl⟩
  have hmem : ∀ p : MvPolynomial _ ℤ, aeval w p ∈ artin_galois_eq_lem_7100 A F.coord c := fun p => by
    induction p using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p l hp => simpa using mul_mem hp (hw l)
  have h_step_hyp_48066 : ∀ r : T.cone.MvpolyPolyStruct298, algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) r ∈
      (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] CoreArithmeticStruct348 g).range := fun r => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (AlgHom.mem_range _).2 ⟨rename Sum.inl P, by rw [aeval_rename]; exact (polynomial_rings_eq_of_mvpoly_poly_lem_372 T P).symm⟩
  have hA : ∀ x : A, (x : CoreArithmeticStruct348 g) ∈ (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] CoreArithmeticStruct348 g).range := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      exact (AlgHom.mem_range _).2 ⟨X (.inr none), by rw [aeval_X]; exact hx.symm⟩
    | algebraMap r => exact h_step_hyp_48066 r
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  have hsurj : ∀ x ∈ artin_galois_eq_lem_7100 A F.coord c, x ∈ (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] CoreArithmeticStruct348 g).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact (AlgHom.mem_range _).2 ⟨X (.inr (some a)), by rw [aeval_X]; rfl⟩
    | algebraMap a => exact hA a
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  refine ⟨τ, inferInstance, y, hy, _, inferInstance, w,
    (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] CoreArithmeticStruct348 g).toRingHom.codRestrict (artin_galois_eq_lem_7100 A F.coord c) hmem,
    ⟨hτ.trans (hsG.le.trans (hG.1 finrank_le_lem_260)), ?_, ?_⟩, ?_, ?_, fun a => ⟨.inr (some a), ?_, ?_⟩⟩
  · have h_step_hyp_278 : card (T.cone.θ ⊕ T.cone.η) ≤ s := by
      refine le_trans ?_ h_step_hyp_9142
      rw [card_sum (α := T.cone.θ ⊕ T.cone.η)]
      exact Nat.le_add_right _ _
    rw [card_sum, card_option]
    omega
  · rintro (l | _ | a)
    · exact artin_galois_prop_lem_278 (hsG.le.trans (hG.1 finrank_le_lem_260)) (hsize (.inl l))
    · exact h_step_hyp_59802
    · exact h_step_hyp_60070 a
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp⟩ := hsurj x hx
    exact ⟨p, Subtype.ext hp⟩
  · ext p
    rw [RingHom.mem_ker, RingHom.mem_ker, ← Subtype.coe_inj]
    rfl
  · show aeval w (X _) = _
    rw [aeval_X]
    rfl
  · exact div_ne_zero (F.witt_subspace_ne_zero_lem_272 a) (F.witt_subspace_ne_zero_lem_272 c)

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
