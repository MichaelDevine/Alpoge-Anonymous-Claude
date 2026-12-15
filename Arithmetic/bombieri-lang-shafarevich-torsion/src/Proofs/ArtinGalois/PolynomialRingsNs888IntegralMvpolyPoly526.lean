module
public import Proofs.PolynomialRings.PolynomialRingsNs888MvpolyPolyCoeff

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.PolynomialRingsNs888
open Polynomial IntermediateField
open scoped NNReal

section Integral
variable (s : ArtinGaloisDefsNs6) (g : ℕ)

def mvpolyPolyDef_526 : Subring (MvPolynomial (Fin g) ArtinGaloisStruct462) where
  carrier := {P | ∀ d, s.v (P.coeff d) ≤ 1}
  mul_mem' {P P'} hP hP' d := by
    rw [MvPolynomial.coeff_mul]
    exact Valuation.map_sum_le _ fun x _ => by
      rw [map_mul]; exact mul_le_one' (hP _) (hP' _)
  one_mem' d := by
    rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  add_mem' {P P'} hP hP' d := by
    rw [MvPolynomial.coeff_add]; exact Valuation.map_add_le _ (hP d) (hP' d)
  zero_mem' d := by simp
  neg_mem' {P} hP d := by simpa using hP d

def mvpolyPolyDef_1188 : Subring (MvPolynomial (Fin g) ArtinGaloisStruct462)[X] where
  carrier := {N | ∀ k, N.coeff k ∈ mvpolyPolyDef_526 s g}
  mul_mem' {N N'} hN hN' k := by
    rw [coeff_mul]
    exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hN _) (hN' _)
  one_mem' k := by
    rw [coeff_one]; split_ifs
    exacts [Subring.one_mem _, Subring.zero_mem _]
  add_mem' {N N'} hN hN' k := by
    rw [coeff_add]; exact Subring.add_mem _ (hN k) (hN' k)
  zero_mem' k := by simpa using Subring.zero_mem _
  neg_mem' {N} hN k := by simpa using Subring.neg_mem _ (hN k)

variable {s g}

theorem mvpoly_poly_coeff_mem_lem_90 {P : MvPolynomial (Fin g) ArtinGaloisStruct462} (hP : P ∈ mvpolyPolyDef_526 s g) : C P ∈ mvpolyPolyDef_1188 s g :=
  fun k => by rw [coeff_C]; split_ifs; exacts [hP, Subring.zero_mem _]

theorem mvpoly_poly_deriv_mem_lem_12 : (X : (MvPolynomial (Fin g) ArtinGaloisStruct462)[X]) ∈ mvpolyPolyDef_1188 s g :=
  fun k => by rw [coeff_X]; split_ifs; exacts [Subring.one_mem _, Subring.zero_mem _]

theorem deriv_mem_of_mvpoly_poly_lem_8 {N : (MvPolynomial (Fin g) ArtinGaloisStruct462)[X]} (hN : N ∈ mvpolyPolyDef_1188 s g) :
    derivative N ∈ mvpolyPolyDef_1188 s g := fun k => by
  rw [coeff_derivative]
  exact Subring.mul_mem _ (hN _) (Subring.add_mem _ (natCast_mem _ k) (Subring.one_mem _))

end Integral

def artinGaloisDef_444 {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) : Subring (L × L) where
  carrier := {p | w p.1 ≤ 1 ∧ w p.2 ≤ 1 ∧ w (p.1 - p.2) ≤ ρ}
  mul_mem' {p p'} hp hp' := by
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨h_eq_hyp_8490, h2', h_eq_hyp_9622⟩ := hp'
    refine ⟨?_, ?_, ?_⟩
    · simpa using mul_le_one' h1 h_eq_hyp_8490
    · simpa using mul_le_one' h2 h2'
    · have e : (p * p').1 - (p * p').2 = p.1 * (p'.1 - p'.2) + (p.1 - p.2) * p'.2 := by simp; ring
      rw [e]
      refine Valuation.map_add_le _ ?_ ?_ <;> rw [map_mul]
      · calc w p.1 * w (p'.1 - p'.2) ≤ 1 * ρ := mul_le_mul' h1 h_eq_hyp_9622
          _ = ρ := one_mul ρ
      · calc w (p.1 - p.2) * w p'.2 ≤ ρ * 1 := mul_le_mul' h3 h2'
          _ = ρ := mul_one ρ
  one_mem' := by simp
  add_mem' {p p'} hp hp' := by
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨h_eq_hyp_8490, h2', h_eq_hyp_9622⟩ := hp'
    refine ⟨Valuation.map_add_le _ h1 h_eq_hyp_8490, Valuation.map_add_le _ h2 h2', ?_⟩
    have e : (p + p').1 - (p + p').2 = (p.1 - p.2) + (p'.1 - p'.2) := by simp; ring
    rw [e]; exact Valuation.map_add_le _ h3 h_eq_hyp_9622
  zero_mem' := by simp
  neg_mem' {p} hp := by
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨by simpa using h1, by simpa using h2, ?_⟩
    have e : (-p).1 - (-p).2 = -(p.1 - p.2) := by simp; ring
    rw [e, Valuation.map_neg]; exact h3

theorem artin_galois_iff_lem_58 {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) {p : L × L} :
    p ∈ artinGaloisDef_444 w ρ ↔ w p.1 ≤ 1 ∧ w p.2 ≤ 1 ∧ w (p.1 - p.2) ≤ ρ := Iff.rfl

theorem mvpoly_poly_le_lem_108 (s : ArtinGaloisDefsNs6) {g : ℕ} {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) (ι : ArtinGaloisStruct462 →+* L)
    (hι : ∀ a, w (ι a) = s.v a) (X : Fin g → L) (t : Fin g → ArtinGaloisStruct462) (hX : ∀ i, w (X i) ≤ 1)
    (ht : ∀ i, s.v (t i) ≤ 1) (h_step_hyp_11428 : ∀ i, w (X i - ι (t i)) ≤ ρ) (z : L) (e : ArtinGaloisStruct462) (hz : w z ≤ 1)
    (he : s.v e ≤ 1) (h_step_hyp_40174 : w (z - ι e) ≤ ρ) {N : (MvPolynomial (Fin g) ArtinGaloisStruct462)[X]} (hN : N ∈ mvpolyPolyDef_1188 s g) :
    w (N.eval₂ (MvPolynomial.eval₂Hom ι X) z) ≤ 1 ∧ s.v ((N.map (MvPolynomial.eval t)).eval e) ≤ 1 ∧
      w (N.eval₂ (MvPolynomial.eval₂Hom ι X) z - ι ((N.map (MvPolynomial.eval t)).eval e)) ≤ ρ := by
  set Φ : MvPolynomial (Fin g) ArtinGaloisStruct462 →+* L × L := MvPolynomial.eval₂Hom (ι.prod ι) fun i => (X i, ι (t i))
  have hmem : N.eval₂ Φ (z, ι e) ∈ artinGaloisDef_444 w ρ := by
    rw [eval₂_eq_sum_range]
    refine Subring.sum_mem _ fun k _ => Subring.mul_mem _ ?_
      (Subring.pow_mem _ ((artin_galois_iff_lem_58 w ρ).2 ⟨hz, by simpa [hι] using he, h_step_hyp_40174⟩) _)
    refine MvPolynomial.eval₂_mem (fun d _ => ?_) (fun i => (artin_galois_iff_lem_58 w ρ).2 ⟨hX i, by simpa [hι] using ht i, h_step_hyp_11428 i⟩)
    exact (artin_galois_iff_lem_58 w ρ).2 ⟨by simpa [hι] using hN k d, by simpa [hι] using hN k d, by simp⟩
  have h1 : (N.eval₂ Φ (z, ι e)).1 = N.eval₂ (MvPolynomial.eval₂Hom ι X) z := by
    have hc : (RingHom.fst L L).comp Φ = MvPolynomial.eval₂Hom ι X :=
      MvPolynomial.ringHom_ext (fun a => by simp [Φ]) (fun i => by simp [Φ])
    have := Polynomial.hom_eval₂ N Φ (RingHom.fst L L) (z, ι e)
    rw [hc] at this; simpa using this
  have h2 : (N.eval₂ Φ (z, ι e)).2 = ι ((N.map (MvPolynomial.eval t)).eval e) := by
    have hc : (RingHom.snd L L).comp Φ = ι.comp (MvPolynomial.eval t) :=
      MvPolynomial.ringHom_ext (fun a => by simp [Φ]) (fun i => by simp [Φ])
    have := Polynomial.hom_eval₂ N Φ (RingHom.snd L L) (z, ι e)
    rw [hc] at this
    rw [eval_map, Polynomial.hom_eval₂]; simpa using this
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := (artin_galois_iff_lem_58 w ρ).1 hmem
  rw [h1, h2, hι] at *
  exact ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩

theorem artin_galois_le_of_coeff_lem_20 {L : Type*} [Field L] (w : Valuation L ℝ≥0) {p : L[X]} (hp : p.Monic)
    (hc : ∀ i, w (p.coeff i) ≤ 1) {x : L} (hx : p.eval x = 0) : w x ≤ 1 := by
  by_contra h
  push_neg at h
  have hx0 : x ≠ 0 := by rintro rfl; simp at h
  have hlt : w (∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i) < w (x ^ p.natDegree) := by
    refine Valuation.map_sum_lt _ (by simp [hx0]) fun i hi => ?_
    rw [map_mul, map_pow, map_pow]
    calc w (p.coeff i) * w x ^ i ≤ 1 * w x ^ i := mul_le_mul_of_nonneg_right (hc i) (by positivity)
      _ = w x ^ i := one_mul _
      _ < w x ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have heval : p.eval x = x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, add_comm]
  have := Valuation.map_add_eq_of_lt_left w hlt
  rw [← heval, hx, map_zero] at this
  exact pow_ne_zero _ ((w.ne_zero_iff).2 hx0) (by rw [map_pow] at this; exact this.symm)

section Clear
variable {s : ArtinGaloisDefsNs6} {g : ℕ} {E : Type*} [Field E] [Algebra ArtinGaloisStruct462 E] (u : Valuation E ℝ≥0) (T : Fin g → E)

def IsMvpolyPolyCoeffExistsPred10 (s : ArtinGaloisDefsNs6) : Prop := ∀ x, u x ≤ 1 → ∃ A B : MvPolynomial (Fin g) ArtinGaloisStruct462,
  (∀ d, s.v (A.coeff d) ≤ 1 ∧ s.v (B.coeff d) ≤ 1) ∧ u (MvPolynomial.aeval T B) = 1 ∧
    x * MvPolynomial.aeval T B = MvPolynomial.aeval T A

variable {u T}

theorem mvpoly_poly_exists_of_coeff_lem (h_eq_hyp_7502 : IsMvpolyPolyCoeffExistsPred10 u T s) (p : E[X]) (hp : ∀ i, u (p.coeff i) ≤ 1) :
    ∃ D ∈ mvpolyPolyDef_526 s g, u (MvPolynomial.aeval T D) = 1 ∧ ∃ N ∈ mvpolyPolyDef_1188 s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * p := by
  classical
  suffices h : ∀ I : Finset ℕ, ∃ D ∈ mvpolyPolyDef_526 s g, u (MvPolynomial.aeval T D) = 1 ∧ ∃ N ∈ mvpolyPolyDef_1188 s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * ∑ i ∈ I, monomial i (p.coeff i) by
    obtain ⟨D, hD, hu, N, hN, h⟩ := h p.support
    exact ⟨D, hD, hu, N, hN, by rw [h, ← p.as_sum_support]⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨1, Subring.one_mem _, by simp, 0, Subring.zero_mem _, by simp⟩
  | insert i I hi ih =>
    obtain ⟨D, hD, hu, N, hN, h⟩ := ih
    obtain ⟨A, B, hAB, hB, hx⟩ := h_eq_hyp_7502 _ (hp i)
    refine ⟨D * B, Subring.mul_mem _ hD fun d => (hAB d).2, by rw [map_mul, map_mul, hu, hB, one_mul],
      C B * N + C (D * A) * X ^ i, ?_, ?_⟩
    · exact Subring.add_mem _ (Subring.mul_mem _ (mvpoly_poly_coeff_mem_lem_90 fun d => (hAB d).2) hN)
        (Subring.mul_mem _ (mvpoly_poly_coeff_mem_lem_90 (Subring.mul_mem _ hD fun d => (hAB d).1))
          (Subring.pow_mem _ mvpoly_poly_deriv_mem_lem_12 _))
    · rw [Finset.sum_insert hi, ← C_mul_X_pow_eq_monomial]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, h]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, ← hx, C_mul]
      ring

theorem mvpoly_poly_exists_of_coeff_lem_4 (h_eq_hyp_7502 : IsMvpolyPolyCoeffExistsPred10 u T s) (Ps : Finset E[X])
    (hPs : ∀ p ∈ Ps, ∀ i, u (p.coeff i) ≤ 1) :
    ∃ D ∈ mvpolyPolyDef_526 s g, u (MvPolynomial.aeval T D) = 1 ∧ ∀ p ∈ Ps, ∃ N ∈ mvpolyPolyDef_1188 s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * p := by
  classical
  induction Ps using Finset.induction_on with
  | empty => exact ⟨1, Subring.one_mem _, by simp, by simp⟩
  | insert p Ps hp ih =>
    obtain ⟨D, hD, hu, h⟩ := ih fun q hq => hPs q (Finset.mem_insert_of_mem hq)
    obtain ⟨D', hD', hu', N', hN', h'⟩ := mvpoly_poly_exists_of_coeff_lem h_eq_hyp_7502 p (hPs p (Finset.mem_insert_self _ _))
    refine ⟨D * D', Subring.mul_mem _ hD hD', by rw [map_mul, map_mul, hu, hu', one_mul], fun q hq => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · refine ⟨C D * N', Subring.mul_mem _ (mvpoly_poly_coeff_mem_lem_90 hD) hN', ?_⟩
      rw [Polynomial.map_mul, h', map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, C_mul]; ring
    · obtain ⟨N, hN, h_dvd_hyp_224⟩ := h q hq
      refine ⟨C D' * N, Subring.mul_mem _ (mvpoly_poly_coeff_mem_lem_90 hD') hN, ?_⟩
      rw [Polynomial.map_mul, h_dvd_hyp_224, map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, C_mul]; ring

end Clear

theorem artin_galois_eq_lem_4978 {F : Type*} [Field F] [Algebra ArtinGaloisStruct462 F] {g : ℕ} (T : Fin g → F) :
    adjoin ArtinGaloisStruct462 (Set.range fun i => (⟨T i, subset_adjoin ArtinGaloisStruct462 _ ⟨i, rfl⟩⟩ : adjoin ArtinGaloisStruct462 (Set.range T))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hle : adjoin ArtinGaloisStruct462 (Set.range T) ≤ (adjoin ArtinGaloisStruct462 (Set.range fun i =>
      (⟨T i, subset_adjoin ArtinGaloisStruct462 _ ⟨i, rfl⟩⟩ : adjoin ArtinGaloisStruct462 (Set.range T)))).map (adjoin ArtinGaloisStruct462 (Set.range T)).val := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, subset_adjoin ArtinGaloisStruct462 _ ⟨i, rfl⟩, rfl⟩
  obtain ⟨m, hm, h_step_hyp_62116⟩ := hle x.2
  rwa [show m = x from Subtype.ext h_step_hyp_62116] at hm

set_option maxHeartbeats 1000000 in
theorem artin_galois_eq_lem_8880 (hP : MvpolyPolyCoeffStruct) (hR : IsContExistsPred4) : IsCoreArithmeticEqPred1696 := by
  intro _ h_step_hyp_38376 hGE h_le_hyp_1434 h_eq_hyp_2758 h_step_hyp_12922 hEF F _ _ s v g T S c hch hS hc0 hc1
  classical
  obtain ⟨y, hy⟩ := hch.etale
  set K := adjoin ArtinGaloisStruct462 (Set.range T) with hK
  set h_step_hyp_47238 : Fin g → K := fun i => ⟨T i, subset_adjoin ArtinGaloisStruct462 _ ⟨i, rfl⟩⟩ with h_step_hyp_29858
  have h_step_hyp_52844 : adjoin ArtinGaloisStruct462 (Set.range h_step_hyp_47238) = ⊤ := artin_galois_eq_lem_4978 T
  have h_step_hyp_44502 : ∀ P : MvPolynomial (Fin g) ArtinGaloisStruct462, algebraMap K F (MvPolynomial.aeval h_step_hyp_47238 P) = MvPolynomial.aeval T P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
    | add P P' h h' => simp only [map_add, h, h']
    | mul_X P i h => simp only [map_mul, h, MvPolynomial.aeval_X]; rfl
  have hinj : Function.Injective (MvPolynomial.aeval (R := ArtinGaloisStruct462) h_step_hyp_47238) := by
    have h' : AlgebraicIndependent ArtinGaloisStruct462 (IsScalarTower.toAlgHom ArtinGaloisStruct462 K F ∘ h_step_hyp_47238) := hch.frame.basis.1
    exact algebraicIndependent_iff_injective_aeval.1 (h'.of_comp _)
  set u := v.comap (algebraMap K F) with hu
  have h_step_hyp_7708 : ArtinGaloisNs1820 s.v u h_step_hyp_47238 := fun P => by
    rw [hu, Valuation.comap_apply, h_step_hyp_44502]; exact hch.matrix_linear_dvd_of_ideal_prime_lem P
  obtain ⟨h_step_hyp_312, h_eq_hyp_7502⟩ := h_eq_hyp_2758 ArtinGaloisStruct462 K g h_step_hyp_47238 s s.v u (h_le_hyp_1434 s).1 h_step_hyp_52844 h_step_hyp_7708
  obtain ⟨-, hrep⟩ := h_step_hyp_12922 K F s v y h_step_hyp_312 hy
  choose! a b hab using fun r (hr : r ∈ S) => hrep r (hS r hr)
  set q := minpoly K y with hq
  set Ps : Finset K[X] := insert q (S.image a ∪ S.image b) with h_step_hyp_74
  have h_mem_hyp_3512 : q ∈ Ps := Finset.mem_insert_self _ _
  have h_mem_hyp_1542 : ∀ r ∈ S, a r ∈ Ps := fun r hr =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr))
  have h_mem_hyp_848 : ∀ r ∈ S, b r ∈ Ps := fun r hr =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))
  have hPs : ∀ p ∈ Ps, ∀ i, u (p.coeff i) ≤ 1 := by
    intro p hp i
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hy.2.2.1 i
    · rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hp
      exacts [((hab r hr).1 i).1, ((hab r hr).1 i).2]
  obtain ⟨D, hD, h_step_hyp_36800, hN⟩ := mvpoly_poly_exists_of_coeff_lem_4 (s := s) h_eq_hyp_7502 Ps hPs
  choose! N h_step_hyp_44490 h_step_hyp_15024 using hN
  set d := MvPolynomial.aeval h_step_hyp_47238 D with hd
  have h_step_hyp_43102 : v (algebraMap K F d) = 1 := h_step_hyp_36800
  have h_step_hyp_49570 : ∀ M : (MvPolynomial (Fin g) ArtinGaloisStruct462)[X], M.eval₂ (MvPolynomial.aeval T).toRingHom y =
      aeval y (M.map (MvPolynomial.aeval h_step_hyp_47238).toRingHom) := fun M => by
    rw [aeval_def, eval₂_map, show (algebraMap K F).comp (MvPolynomial.aeval h_step_hyp_47238).toRingHom =
      (MvPolynomial.aeval T).toRingHom from RingHom.ext fun P => h_step_hyp_44502 P]
  set Q := N q with h_step_hyp_55996
  set G := derivative Q * (∏ r ∈ S, N (b r)) * C D with h_step_hyp_17858
  have h_step_hyp_29272 : Q.map (MvPolynomial.aeval h_step_hyp_47238).toRingHom = C d * q := h_step_hyp_15024 q h_mem_hyp_3512
  have hlc : Q.leadingCoeff = D := hinj (by
    have := congrArg leadingCoeff h_step_hyp_29272
    rwa [leadingCoeff_map_of_injective (f := (MvPolynomial.aeval h_step_hyp_47238).toRingHom) hinj, leadingCoeff_mul,
      leadingCoeff_C, (minpoly.monic hy.1).leadingCoeff, mul_one] at this)
  have hvy : v y ≤ 1 := artin_galois_le_of_coeff_lem_20 v ((minpoly.monic hy.1).map _)
    (fun i => by rw [coeff_map]; exact hy.2.2.1 i) (by rw [eval_map, ← aeval_def, minpoly.aeval])
  have h_mem_hyp_1506 : G ∈ mvpolyPolyDef_1188 s g := Subring.mul_mem _ (Subring.mul_mem _
    (deriv_mem_of_mvpoly_poly_lem_8 (h_step_hyp_44490 q h_mem_hyp_3512)) (Subring.prod_mem _ fun r hr => h_step_hyp_44490 _ (h_mem_hyp_848 r hr)))
    (mvpoly_poly_coeff_mem_lem_90 hD)
  have h_ne_zero_hyp_604 : Q.eval₂ (MvPolynomial.aeval T).toRingHom y = 0 := by
    rw [h_step_hyp_49570, h_step_hyp_29272, map_mul, aeval_C, minpoly.aeval, mul_zero]
  have h_step_hyp_36360 : v (MvPolynomial.aeval T Q.leadingCoeff) = 1 := by rw [hlc, ← h_step_hyp_44502]; exact h_step_hyp_43102
  have hb : ∀ r ∈ S, v (aeval y ((N (b r)).map (MvPolynomial.aeval h_step_hyp_47238).toRingHom)) = 1 := fun r hr => by
    rw [h_step_hyp_15024 _ (h_mem_hyp_848 r hr), map_mul, aeval_C, map_mul, h_step_hyp_43102, one_mul]; exact (hab r hr).2.1
  have h_det_hyp_70 : v (G.eval₂ (MvPolynomial.aeval T).toRingHom y) = 1 := by
    rw [h_step_hyp_49570]
    have e1 : G.map (MvPolynomial.aeval h_step_hyp_47238).toRingHom = C d * derivative q *
        (∏ r ∈ S, (N (b r)).map (MvPolynomial.aeval h_step_hyp_47238).toRingHom) * C d := by
      rw [h_step_hyp_17858, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod, map_C, ← derivative_map, h_step_hyp_29272,
        derivative_C_mul]; rfl
    rw [e1, map_mul, map_mul, map_mul, aeval_C, map_prod, map_mul, map_mul, map_mul, map_prod, h_step_hyp_43102,
      Finset.prod_eq_one hb, hy.2.2.2, mul_one, mul_one, mul_one]
    all_goals (try rw [aeval_C]); all_goals (try exact h_step_hyp_43102)
  obtain ⟨t, η, ht, hη, h_step_hyp_45786, h_step_hyp_24056, h_le_hyp_1668⟩ := hP F s v g T y Q G hch.place.const hch.frame.mem hvy
    (fun k d => h_step_hyp_44490 q h_mem_hyp_3512 k d) (fun k d => h_mem_hyp_1506 k d) h_ne_zero_hyp_604 h_step_hyp_36360 h_det_hyp_70
  rw [hlc] at h_step_hyp_24056
  set MatrixLinearNs1262 : Fin g → K := fun i => (h_step_hyp_47238 i - algebraMap ArtinGaloisStruct462 K (t i)) / algebraMap ArtinGaloisStruct462 K c with h_step_hyp_17676
  have h_le_hyp_15204 : algebraMap ArtinGaloisStruct462 K c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have h_step_hyp_54860 : ∀ i, h_step_hyp_47238 i = algebraMap ArtinGaloisStruct462 K c * MatrixLinearNs1262 i + algebraMap ArtinGaloisStruct462 K (t i) := fun i => by
    simp only [h_step_hyp_17676]; rw [mul_comm, div_mul_cancel₀ _ h_le_hyp_15204, sub_add_cancel]
  have h_step_hyp_9396 : adjoin ArtinGaloisStruct462 (Set.range MatrixLinearNs1262) = ⊤ := by
    rw [eq_top_iff, ← h_step_hyp_52844, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [h_step_hyp_54860 i]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨i, rfl⟩))
      (IntermediateField.algebraMap_mem _ _)
  have h_step_hyp_13230 : AlgebraicIndependent ArtinGaloisStruct462 MatrixLinearNs1262 := by
    rw [algebraicIndependent_iff_injective_aeval]
    let σ : MvPolynomial (Fin g) ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] MvPolynomial (Fin g) ArtinGaloisStruct462 :=
      MvPolynomial.aeval fun i => MvPolynomial.C c⁻¹ * (MvPolynomial.X i - MvPolynomial.C (t i))
    let τ : MvPolynomial (Fin g) ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] MvPolynomial (Fin g) ArtinGaloisStruct462 :=
      MvPolynomial.aeval fun i => MvPolynomial.C c * MvPolynomial.X i + MvPolynomial.C (t i)
    have h_step_hyp_54162 : ∀ x, τ (σ x) = x := fun x => by
      have : τ.comp σ = AlgHom.id ArtinGaloisStruct462 _ := MvPolynomial.algHom_ext fun i => by
        simp only [σ, τ, AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, map_sub, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, add_sub_cancel_right, ← mul_assoc, ← MvPolynomial.C_mul,
          inv_mul_cancel₀ hc0, MvPolynomial.C_1, one_mul, AlgHom.id_apply]
      exact congrArg (· x) this
    have hcomp : MvPolynomial.aeval MatrixLinearNs1262 = (MvPolynomial.aeval h_step_hyp_47238).comp σ := MvPolynomial.algHom_ext fun i => by
      simp [σ, h_step_hyp_17676, div_eq_inv_mul]
    rw [hcomp, AlgHom.coe_comp]
    exact hinj.comp (Function.LeftInverse.injective h_step_hyp_54162)
  obtain ⟨polynomial_rings_lt_lem_158, hw0⟩ := hGE ArtinGaloisStruct462 K g MatrixLinearNs1262 s.v h_step_hyp_13230 h_step_hyp_9396
  obtain ⟨h_step_hyp_21156, -⟩ := h_eq_hyp_2758 ArtinGaloisStruct462 K g MatrixLinearNs1262 s s.v polynomial_rings_lt_lem_158 (h_le_hyp_1434 s).1 h_step_hyp_9396 hw0
  have h_step_hyp_31612 : IsFrame polynomial_rings_lt_lem_158 MatrixLinearNs1262 := hEF.2 K s polynomial_rings_lt_lem_158 g MatrixLinearNs1262 h_step_hyp_9396 hw0
  obtain ⟨w, hw⟩ := h_step_hyp_38376 K (AlgebraicClosure K) polynomial_rings_lt_lem_158
  set ι : ArtinGaloisStruct462 →+* AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).comp (algebraMap ArtinGaloisStruct462 K) with h_step_hyp_33100
  have hι : ∀ x, w (ι x) = s.v x := fun x => by rw [h_step_hyp_33100, RingHom.comp_apply, hw, h_step_hyp_21156.const]
  set IsAnalyticExpNormExistsPred2 : Fin g → AlgebraicClosure K := fun i => algebraMap K (AlgebraicClosure K) (h_step_hyp_47238 i) with h_step_hyp_17846
  have h_mvpoly_poly_hyp_50 : (algebraMap K (AlgebraicClosure K)).comp (MvPolynomial.aeval h_step_hyp_47238).toRingHom =
      MvPolynomial.eval₂Hom ι IsAnalyticExpNormExistsPred2 :=
    MvPolynomial.ringHom_ext (fun x => by simp [h_step_hyp_33100]) (fun i => by simp [h_step_hyp_17846])
  have h_step_hyp_27468 : ∀ i, w (IsAnalyticExpNormExistsPred2 i) ≤ 1 ∧ w (IsAnalyticExpNormExistsPred2 i - ι (t i)) ≤ s.v c := fun i => by
    have h1 : w (IsAnalyticExpNormExistsPred2 i - ι (t i)) ≤ s.v c := by
      have e : IsAnalyticExpNormExistsPred2 i - ι (t i) = algebraMap K (AlgebraicClosure K) (algebraMap ArtinGaloisStruct462 K c * MatrixLinearNs1262 i) := by
        show algebraMap K _ (h_step_hyp_47238 i) - algebraMap K _ (algebraMap ArtinGaloisStruct462 K (t i)) = _
        rw [← map_sub, h_step_hyp_54860 i, add_sub_cancel_right]
      rw [e, hw, map_mul, h_step_hyp_21156.const]
      calc s.v c * polynomial_rings_lt_lem_158 (MatrixLinearNs1262 i) ≤ s.v c * 1 := mul_le_mul_of_nonneg_left (h_step_hyp_31612.mem i) (by positivity)
        _ = s.v c := mul_one _
    refine ⟨?_, h1⟩
    have e : IsAnalyticExpNormExistsPred2 i = (IsAnalyticExpNormExistsPred2 i - ι (t i)) + ι (t i) := by ring
    rw [e]; exact Valuation.map_add_le _ (h1.trans hc1.le) (by rw [hι]; exact ht i)
  have hcong : ∀ {M : (MvPolynomial (Fin g) ArtinGaloisStruct462)[X]}, M ∈ mvpolyPolyDef_1188 s g → ∀ z : AlgebraicClosure K,
      w z ≤ 1 → w (z - ι η) ≤ s.v c → w (M.eval₂ (MvPolynomial.eval₂Hom ι IsAnalyticExpNormExistsPred2) z) ≤ 1 ∧
        s.v ((M.map (MvPolynomial.eval t)).eval η) ≤ 1 ∧
        w (M.eval₂ (MvPolynomial.eval₂Hom ι IsAnalyticExpNormExistsPred2) z - ι ((M.map (MvPolynomial.eval t)).eval η)) ≤ s.v c :=
    fun hM z hz h_step_hyp_40174 => mvpoly_poly_le_lem_108 s w (s.v c) ι hι IsAnalyticExpNormExistsPred2 t (fun i => (h_step_hyp_27468 i).1) ht (fun i => (h_step_hyp_27468 i).2) z η hz
      hη h_step_hyp_40174 hM
  have h_step_hyp_50598 : w (ι η) ≤ 1 := by rw [hι]; exact hη
  have h_mvpoly_poly_mem_hyp_18 := fun {M : (MvPolynomial (Fin g) ArtinGaloisStruct462)[X]} (hM : M ∈ mvpolyPolyDef_1188 s g) =>
    hcong hM (ι η) h_step_hyp_50598 (by simp)
  have h_ne_zero_hyp_354 : ∀ p ∈ Ps, ∀ z, (N p).eval₂ (MvPolynomial.eval₂Hom ι IsAnalyticExpNormExistsPred2) z =
      algebraMap K (AlgebraicClosure K) d * (p.map (algebraMap K (AlgebraicClosure K))).eval z := fun p hp z => by
    rw [← eval_map, ← h_mvpoly_poly_hyp_50, ← Polynomial.map_map, h_step_hyp_15024 p hp, Polynomial.map_mul, map_C, eval_mul, eval_C]
  have h_step_hyp_40146 : ∀ z, (derivative Q).eval₂ (MvPolynomial.eval₂Hom ι IsAnalyticExpNormExistsPred2) z =
      algebraMap K (AlgebraicClosure K) d * (derivative (q.map (algebraMap K (AlgebraicClosure K)))).eval z :=
    fun z => by
      rw [← eval_map, ← derivative_map, ← h_mvpoly_poly_hyp_50, ← Polynomial.map_map, h_step_hyp_29272, Polynomial.map_mul, map_C,
        derivative_C_mul, eval_mul, eval_C]
  have h_ne_zero_hyp_396 : MvPolynomial.eval₂Hom ι IsAnalyticExpNormExistsPred2 D = algebraMap K (AlgebraicClosure K) d := by rw [← h_mvpoly_poly_hyp_50]; rfl
  have hunit : ∀ x x' : ℝ≥0, x ≤ 1 → x' ≤ 1 → x * x' = 1 → x = 1 ∧ x' = 1 := fun x x' hx hx' h =>
    ⟨le_antisymm hx (by calc 1 = x * x' := h.symm
        _ ≤ x := mul_le_of_le_one_right (by positivity) hx'),
      le_antisymm hx' (by calc 1 = x * x' := h.symm
        _ ≤ x' := mul_le_of_le_one_left (by positivity) hx)⟩
  have h_step_hyp_33106 : s.v (((derivative Q).map (MvPolynomial.eval t)).eval η) *
      (∏ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η)) * s.v (MvPolynomial.eval t D) = 1 := by
    rw [← h_le_hyp_1668, h_step_hyp_17858, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod, map_C, eval_mul, eval_mul,
      eval_prod, eval_C, map_mul, map_mul, map_prod]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η) ≤ 1 :=
    Finset.prod_le_one' fun r hr => (h_mvpoly_poly_mem_hyp_18 (h_step_hyp_44490 _ (h_mem_hyp_848 r hr))).2.1
  obtain ⟨h12, -⟩ := hunit _ _ (mul_le_one' (h_mvpoly_poly_mem_hyp_18 (deriv_mem_of_mvpoly_poly_lem_8 (h_step_hyp_44490 q h_mem_hyp_3512))).2.1 mvpoly_poly_tot_deg_le_lem_206)
    h_step_hyp_24056.le h_step_hyp_33106
  obtain ⟨h_step_hyp_57230, hP1⟩ := hunit _ _ (h_mvpoly_poly_mem_hyp_18 (deriv_mem_of_mvpoly_poly_lem_8 (h_step_hyp_44490 q h_mem_hyp_3512))).2.1 mvpoly_poly_tot_deg_le_lem_206 h12
  have hbt : ∀ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η) = 1 := fun r hr => by
    rw [← Finset.mul_prod_erase S _ hr] at hP1
    exact (hunit _ _ (h_mvpoly_poly_mem_hyp_18 (h_step_hyp_44490 _ (h_mem_hyp_848 r hr))).2.1
      (Finset.prod_le_one' fun r' hr' => (h_mvpoly_poly_mem_hyp_18 (h_step_hyp_44490 _ (h_mem_hyp_848 r' (Finset.mem_of_mem_erase hr')))).2.1) hP1).1
  have h_finrank_le_hyp_120 : w (algebraMap K (AlgebraicClosure K) d) = 1 := by
    have h := (h_mvpoly_poly_mem_hyp_18 (mvpoly_poly_coeff_mem_lem_90 hD)).2.2
    rw [eval₂_C, map_C, eval_C, h_ne_zero_hyp_396] at h
    have := Valuation.map_eq_of_sub_lt w (h.trans_lt (by rw [hι, h_step_hyp_24056]; exact hc1))
    rwa [hι, h_step_hyp_24056] at this
  have h_step_hyp_16928 : w ((q.map (algebraMap K (AlgebraicClosure K))).eval (ι η)) ≤ s.v c := by
    have h := (h_mvpoly_poly_mem_hyp_18 (h_step_hyp_44490 q h_mem_hyp_3512)).2.2
    rw [h_ne_zero_hyp_354 q h_mem_hyp_3512, h_step_hyp_45786, map_zero, sub_zero, map_mul, h_finrank_le_hyp_120, one_mul] at h
    exact h
  have h_step_hyp_37610 : w ((q.map (algebraMap K (AlgebraicClosure K))).derivative.eval (ι η)) = 1 := by
    have h := (h_mvpoly_poly_mem_hyp_18 (deriv_mem_of_mvpoly_poly_lem_8 (h_step_hyp_44490 q h_mem_hyp_3512))).2.2
    rw [h_step_hyp_40146] at h
    have := Valuation.map_eq_of_sub_lt w (h.trans_lt (by rw [hι, h_step_hyp_57230]; exact hc1))
    rwa [map_mul, h_finrank_le_hyp_120, one_mul, hι, h_step_hyp_57230] at this
  have h_step_hyp_57418 : ∀ i, polynomial_rings_lt_lem_158 (q.coeff i) ≤ 1 := fun i => by
    have h1 := (h_mvpoly_poly_mem_hyp_18 (mvpoly_poly_coeff_mem_lem_90 (h_step_hyp_44490 q h_mem_hyp_3512 i))).1
    rw [eval₂_C] at h1
    have e : MvPolynomial.eval₂Hom ι IsAnalyticExpNormExistsPred2 (Q.coeff i) =
        algebraMap K (AlgebraicClosure K) d * algebraMap K (AlgebraicClosure K) (q.coeff i) := by
      have hc := congrArg (·.coeff i) h_step_hyp_29272
      simp only [coeff_map, coeff_C_mul] at hc
      rw [← map_mul, ← hc, ← h_mvpoly_poly_hyp_50]; rfl
    rwa [e, map_mul, h_finrank_le_hyp_120, one_mul, hw] at h1
  obtain ⟨z, h_poly_hyp_30, h_step_hyp_4886, hz'⟩ := hR (AlgebraicClosure K) w (q.map (algebraMap K (AlgebraicClosure K))) (ι η)
    (s.v c) ((minpoly.monic hy.1).map _) (fun i => by rw [coeff_map, hw]; exact h_step_hyp_57418 i) h_step_hyp_50598 h_step_hyp_16928 hc1 h_step_hyp_37610
  have hzw : w z ≤ 1 := by
    have e : z = ι η - (ι η - z) := by ring
    rw [e]; exact Valuation.map_sub_le _ h_step_hyp_50598 (h_step_hyp_4886.trans hc1.le)
  have h_step_hyp_40174 : w (z - ι η) ≤ s.v c := by rw [Valuation.map_sub_swap]; exact h_step_hyp_4886
  have h_mem_hyp_2424 : z ∈ (minpoly K y).aroots (AlgebraicClosure K) := by
    rw [mem_aroots]
    exact ⟨minpoly.ne_zero hy.1, by rw [aeval_def, ← eval_map]; exact h_poly_hyp_30⟩
  set ψ := (algHomAdjoinIntegralEquiv K hy.1).symm ⟨z, h_mem_hyp_2424⟩ with hψ
  set φ : F →ₐ[K] AlgebraicClosure K :=
    ψ.comp ((equivOfEq hy.2.1.symm).toAlgHom.comp topEquiv.symm.toAlgHom) with h_step_hyp_7710
  have h_step_hyp_10300 : φ y = z := by
    have e0 : topEquiv.symm y = (⟨y, trivial⟩ : (⊤ : IntermediateField K F)) := by
      apply topEquiv.injective; rw [AlgEquiv.apply_symm_apply]; rfl
    have e : (equivOfEq hy.2.1.symm) (topEquiv.symm y) = AdjoinSimple.gen K y := by rw [e0]; rfl
    have := algHomAdjoinIntegralEquiv_symm_apply_gen K hy.1 ⟨z, h_mem_hyp_2424⟩
    rw [← e] at this
    exact this
  have h_step_hyp_18098 : ∀ x : K, φ (algebraMap K F x) = algebraMap K (AlgebraicClosure K) x := φ.commutes
  have h_step_hyp_62598 : ∀ x : ArtinGaloisStruct462, φ (algebraMap ArtinGaloisStruct462 F x) = ι x := fun x => by
    rw [IsScalarTower.algebraMap_apply ArtinGaloisStruct462 K F, h_step_hyp_18098]; rfl
  have h_step_hyp_19202 : ∀ p : K[X], φ (aeval y p) = (p.map (algebraMap K (AlgebraicClosure K))).eval z := fun p => by
    rw [← Polynomial.aeval_algHom_apply, h_step_hyp_10300, aeval_def, eval_map]
  set v' := w.comap (φ : F →+* AlgebraicClosure K) with hv'
  have h_step_hyp_49868 : ∀ x, v' x = w (φ x) := fun x => rfl
  have h_step_hyp_2208 : v'.comap (algebraMap K F) = polynomial_rings_lt_lem_158 := Valuation.ext fun x => by
    rw [Valuation.comap_apply, h_step_hyp_49868, h_step_hyp_18098, hw]
  have h_step_hyp_29918 : ConvexMeasureNs2102 K v' y := ⟨hy.1, hy.2.1, fun i => by rw [h_step_hyp_49868, h_step_hyp_18098, hw]; exact h_step_hyp_57418 i, by
    rw [h_step_hyp_49868, h_step_hyp_19202, ← derivative_map]; exact hz'⟩
  have h_step_hyp_9700 : CoreArithmeticNs1794 s (v'.comap (algebraMap K F)) := h_step_hyp_2208 ▸ h_step_hyp_21156
  obtain ⟨h_step_hyp_3324, -⟩ := h_step_hyp_12922 K F s v' y h_step_hyp_9700 h_step_hyp_29918
  have hframe := hEF.1 K F s v' y g MatrixLinearNs1262 h_step_hyp_9700 h_step_hyp_29918 (h_step_hyp_2208 ▸ h_step_hyp_31612)
  refine ⟨v', t, h_step_hyp_3324, ?_, ?_⟩
  · convert hframe using 1
    funext i
    simp only [Function.comp_apply, h_step_hyp_17676, map_div₀, map_sub, ← IsScalarTower.algebraMap_apply]
    rfl
  · intro r hr
    obtain ⟨-, -, h_eq_hyp_7126⟩ := hab r hr
    obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406, polynomial_rings_eq_lem_5864⟩ := hcong (h_step_hyp_44490 _ (h_mem_hyp_1542 r hr)) z hzw h_step_hyp_40174
    obtain ⟨hb1, -, h_mem_hyp_4052⟩ := hcong (h_step_hyp_44490 _ (h_mem_hyp_848 r hr)) z hzw h_step_hyp_40174
    rw [h_ne_zero_hyp_354 _ (h_mem_hyp_1542 r hr)] at polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864
    rw [h_ne_zero_hyp_354 _ (h_mem_hyp_848 r hr)] at h_mem_hyp_4052
    set α := ((N (a r)).map (MvPolynomial.eval t)).eval η with hα
    set β := ((N (b r)).map (MvPolynomial.eval t)).eval η with h_step_hyp_31898
    have hβ : s.v β = 1 := hbt r hr
    set IsAbsIffPred42 := algebraMap K (AlgebraicClosure K) d * ((a r).map (algebraMap K (AlgebraicClosure K))).eval z
      with h_mem_hyp_2988
    set MatrixLinearNs2122 := algebraMap K (AlgebraicClosure K) d * ((b r).map (algebraMap K (AlgebraicClosure K))).eval z
      with h_mem_hyp_680
    have h_step_hyp_34186 : w MatrixLinearNs2122 = 1 := by
      have := Valuation.map_eq_of_sub_lt w (h_mem_hyp_4052.trans_lt (by rw [hι, hβ]; exact hc1))
      rwa [hι, hβ] at this
    have hrel : φ r * MatrixLinearNs2122 = IsAbsIffPred42 := by
      have h := congrArg φ h_eq_hyp_7126
      rw [map_mul, h_step_hyp_19202, h_step_hyp_19202] at h
      rw [h_mem_hyp_2988, h_mem_hyp_680, ← h]; ring
    have hR1 : w (φ r) ≤ 1 := by
      have h := congrArg w hrel
      rw [map_mul, h_step_hyp_34186, mul_one] at h
      rw [h]; exact polynomial_rings_lt_lem_106
    have h_ne_zero_hyp_1696 : ι β ≠ 0 := by
      intro h; have h' := hι β; rw [h, map_zero, hβ] at h'; exact zero_ne_one h'
    refine ⟨α / β, by rw [map_div₀, hβ, div_one]; exact matrix_linear_eq_lem_2406, ?_⟩
    rw [h_step_hyp_49868, map_sub, h_step_hyp_62598, map_div₀]
    have e : φ r - ι α / ι β = (φ r * (ι β - MatrixLinearNs2122) + (IsAbsIffPred42 - ι α)) / ι β := by
      rw [eq_div_iff h_ne_zero_hyp_1696, sub_mul, div_mul_cancel₀ _ h_ne_zero_hyp_1696]
      linear_combination hrel
    rw [e, map_div₀, hι β, hβ, div_one]
    refine Valuation.map_add_le _ ?_ polynomial_rings_eq_lem_5864
    rw [map_mul]
    calc w (φ r) * w (ι β - MatrixLinearNs2122) ≤ 1 * s.v c :=
          mul_le_mul' hR1 (by rw [Valuation.map_sub_swap]; exact h_mem_hyp_4052)
      _ = s.v c := one_mul _

end Arithmetic2.AbelianHeights.Dual.PolynomialRingsNs888
