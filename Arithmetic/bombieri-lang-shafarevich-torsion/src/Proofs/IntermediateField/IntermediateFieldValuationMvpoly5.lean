module
public import Proofs.Valuation.ValuationMvpolyPoly2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs2721
open Polynomial IntermediateField
open scoped NNReal

section Integral
variable (s : aux_sym_3292) (g : ℕ)

def valuationMvpolySubringDef_2 : Subring (MvPolynomial (Fin g) aux_sym_7787) where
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

def mvpolySubringCoeffDef_2 : Subring (MvPolynomial (Fin g) aux_sym_7787)[X] where
  carrier := {N | ∀ k, N.coeff k ∈ valuationMvpolySubringDef_2 s g}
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

theorem mem_of_mvpoly_lem_118 {P : MvPolynomial (Fin g) aux_sym_7787} (hP : P ∈ valuationMvpolySubringDef_2 s g) : C P ∈ mvpolySubringCoeffDef_2 s g :=
  fun k => by rw [coeff_C]; split_ifs; exacts [hP, Subring.zero_mem _]

theorem mvpoly_mem_lem_33 : (X : (MvPolynomial (Fin g) aux_sym_7787)[X]) ∈ mvpolySubringCoeffDef_2 s g :=
  fun k => by rw [coeff_X]; split_ifs; exacts [Subring.one_mem _, Subring.zero_mem _]

theorem mem_of_mvpoly_lem_121 {N : (MvPolynomial (Fin g) aux_sym_7787)[X]} (hN : N ∈ mvpolySubringCoeffDef_2 s g) :
    derivative N ∈ mvpolySubringCoeffDef_2 s g := fun k => by
  rw [coeff_derivative]
  exact Subring.mul_mem _ (hN _) (Subring.add_mem _ (natCast_mem _ k) (Subring.one_mem _))

end Integral

def valuationSubringNnrealDef {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) : Subring (L × L) where
  carrier := {p | w p.1 ≤ 1 ∧ w p.2 ≤ 1 ∧ w (p.1 - p.2) ≤ ρ}
  mul_mem' {p p'} hp hp' := by
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨h_step_48525, h2', h_step_54981⟩ := hp'
    refine ⟨?_, ?_, ?_⟩
    · simpa using mul_le_one' h1 h_step_48525
    · simpa using mul_le_one' h2 h2'
    · have e : (p * p').1 - (p * p').2 = p.1 * (p'.1 - p'.2) + (p.1 - p.2) * p'.2 := by simp; ring
      rw [e]
      refine Valuation.map_add_le _ ?_ ?_ <;> rw [map_mul]
      · calc w p.1 * w (p'.1 - p'.2) ≤ 1 * ρ := mul_le_mul' h1 h_step_54981
          _ = ρ := one_mul ρ
      · calc w (p.1 - p.2) * w p'.2 ≤ ρ * 1 := mul_le_mul' h3 h2'
          _ = ρ := mul_one ρ
  one_mem' := by simp
  add_mem' {p p'} hp hp' := by
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨h_step_48525, h2', h_step_54981⟩ := hp'
    refine ⟨Valuation.map_add_le _ h1 h_step_48525, Valuation.map_add_le _ h2 h2', ?_⟩
    have e : (p + p').1 - (p + p').2 = (p.1 - p.2) + (p'.1 - p'.2) := by simp; ring
    rw [e]; exact Valuation.map_add_le _ h3 h_step_54981
  zero_mem' := by simp
  neg_mem' {p} hp := by
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨by simpa using h1, by simpa using h2, ?_⟩
    have e : (-p).1 - (-p).2 = -(p.1 - p.2) := by simp; ring
    rw [e, Valuation.map_neg]; exact h3

theorem iff_of_valuation_nnreal_lem_2 {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) {p : L × L} :
    p ∈ valuationSubringNnrealDef w ρ ↔ w p.1 ≤ 1 ∧ w p.2 ≤ 1 ∧ w (p.1 - p.2) ≤ ρ := Iff.rfl

theorem mvpoly_eval_le_of_valuation_lem_2 (s : aux_sym_3292) {g : ℕ} {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) (ι : aux_sym_7787 →+* L)
    (hι : ∀ a, w (ι a) = s.v a) (X : Fin g → L) (t : Fin g → aux_sym_7787) (hX : ∀ i, w (X i) ≤ 1)
    (ht : ∀ i, s.v (t i) ≤ 1) (h_step_10031 : ∀ i, w (X i - ι (t i)) ≤ ρ) (z : L) (e : aux_sym_7787) (hz : w z ≤ 1)
    (he : s.v e ≤ 1) (h_step_35465 : w (z - ι e) ≤ ρ) {N : (MvPolynomial (Fin g) aux_sym_7787)[X]} (hN : N ∈ mvpolySubringCoeffDef_2 s g) :
    w (N.eval₂ (MvPolynomial.eval₂Hom ι X) z) ≤ 1 ∧ s.v ((N.map (MvPolynomial.eval t)).eval e) ≤ 1 ∧
      w (N.eval₂ (MvPolynomial.eval₂Hom ι X) z - ι ((N.map (MvPolynomial.eval t)).eval e)) ≤ ρ := by
  set Φ : MvPolynomial (Fin g) aux_sym_7787 →+* L × L := MvPolynomial.eval₂Hom (ι.prod ι) fun i => (X i, ι (t i))
  have hmem : N.eval₂ Φ (z, ι e) ∈ valuationSubringNnrealDef w ρ := by
    rw [eval₂_eq_sum_range]
    refine Subring.sum_mem _ fun k _ => Subring.mul_mem _ ?_
      (Subring.pow_mem _ ((iff_of_valuation_nnreal_lem_2 w ρ).2 ⟨hz, by simpa [hι] using he, h_step_35465⟩) _)
    refine MvPolynomial.eval₂_mem (fun d _ => ?_) (fun i => (iff_of_valuation_nnreal_lem_2 w ρ).2 ⟨hX i, by simpa [hι] using ht i, h_step_10031 i⟩)
    exact (iff_of_valuation_nnreal_lem_2 w ρ).2 ⟨by simpa [hι] using hN k d, by simpa [hι] using hN k d, by simp⟩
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
  obtain ⟨m1, aux_sym_1112, aux_sym_9946⟩ := (iff_of_valuation_nnreal_lem_2 w ρ).1 hmem
  rw [h1, h2, hι] at *
  exact ⟨m1, aux_sym_1112, aux_sym_9946⟩

theorem le_of_valuation_poly_lem_17 {L : Type*} [Field L] (w : Valuation L ℝ≥0) {p : L[X]} (hp : p.Monic)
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
variable {s : aux_sym_3292} {g : ℕ} {E : Type*} [Field E] [Algebra aux_sym_7787 E] (u : Valuation E ℝ≥0) (T : Fin g → E)

def mvpolyCoeffAevalDef_2 (s : aux_sym_3292) : Prop := ∀ x, u x ≤ 1 → ∃ A B : MvPolynomial (Fin g) aux_sym_7787,
  (∀ d, s.v (A.coeff d) ≤ 1 ∧ s.v (B.coeff d) ≤ 1) ∧ u (MvPolynomial.aeval T B) = 1 ∧
    x * MvPolynomial.aeval T B = MvPolynomial.aeval T A

variable {u T}

theorem aux_lem_4706 (h_step_43002 : mvpolyCoeffAevalDef_2 u T s) (p : E[X]) (hp : ∀ i, u (p.coeff i) ≤ 1) :
    ∃ D ∈ valuationMvpolySubringDef_2 s g, u (MvPolynomial.aeval T D) = 1 ∧ ∃ N ∈ mvpolySubringCoeffDef_2 s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * p := by
  classical
  suffices h : ∀ I : Finset ℕ, ∃ D ∈ valuationMvpolySubringDef_2 s g, u (MvPolynomial.aeval T D) = 1 ∧ ∃ N ∈ mvpolySubringCoeffDef_2 s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * ∑ i ∈ I, monomial i (p.coeff i) by
    obtain ⟨D, hD, hu, N, hN, h⟩ := h p.support
    exact ⟨D, hD, hu, N, hN, by rw [h, ← p.as_sum_support]⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨1, Subring.one_mem _, by simp, 0, Subring.zero_mem _, by simp⟩
  | insert i I hi ih =>
    obtain ⟨D, hD, hu, N, hN, h⟩ := ih
    obtain ⟨A, B, hAB, hB, hx⟩ := h_step_43002 _ (hp i)
    refine ⟨D * B, Subring.mul_mem _ hD fun d => (hAB d).2, by rw [map_mul, map_mul, hu, hB, one_mul],
      C B * N + C (D * A) * X ^ i, ?_, ?_⟩
    · exact Subring.add_mem _ (Subring.mul_mem _ (mem_of_mvpoly_lem_118 fun d => (hAB d).2) hN)
        (Subring.mul_mem _ (mem_of_mvpoly_lem_118 (Subring.mul_mem _ hD fun d => (hAB d).1))
          (Subring.pow_mem _ mvpoly_mem_lem_33 _))
    · rw [Finset.sum_insert hi, ← C_mul_X_pow_eq_monomial]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, h]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, ← hx, C_mul]
      ring

theorem mvpoly_aeval_eq_of_poly_lem_3 (h_step_43002 : mvpolyCoeffAevalDef_2 u T s) (Ps : Finset E[X])
    (hPs : ∀ p ∈ Ps, ∀ i, u (p.coeff i) ≤ 1) :
    ∃ D ∈ valuationMvpolySubringDef_2 s g, u (MvPolynomial.aeval T D) = 1 ∧ ∀ p ∈ Ps, ∃ N ∈ mvpolySubringCoeffDef_2 s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * p := by
  classical
  induction Ps using Finset.induction_on with
  | empty => exact ⟨1, Subring.one_mem _, by simp, by simp⟩
  | insert p Ps hp ih =>
    obtain ⟨D, hD, hu, h⟩ := ih fun q hq => hPs q (Finset.mem_insert_of_mem hq)
    obtain ⟨D', hD', hu', N', hN', h'⟩ := aux_lem_4706 h_step_43002 p (hPs p (Finset.mem_insert_self _ _))
    refine ⟨D * D', Subring.mul_mem _ hD hD', by rw [map_mul, map_mul, hu, hu', one_mul], fun q hq => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · refine ⟨C D * N', Subring.mul_mem _ (mem_of_mvpoly_lem_118 hD) hN', ?_⟩
      rw [Polynomial.map_mul, h', map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, C_mul]; ring
    · obtain ⟨N, hN, h_step_48168⟩ := h q hq
      refine ⟨C D' * N, Subring.mul_mem _ (mem_of_mvpoly_lem_118 hD') hN, ?_⟩
      rw [Polynomial.map_mul, h_step_48168, map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, C_mul]; ring

end Clear

theorem aux_eq_lem_8001 {F : Type*} [Field F] [Algebra aux_sym_7787 F] {g : ℕ} (T : Fin g → F) :
    adjoin aux_sym_7787 (Set.range fun i => (⟨T i, subset_adjoin aux_sym_7787 _ ⟨i, rfl⟩⟩ : adjoin aux_sym_7787 (Set.range T))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hle : adjoin aux_sym_7787 (Set.range T) ≤ (adjoin aux_sym_7787 (Set.range fun i =>
      (⟨T i, subset_adjoin aux_sym_7787 _ ⟨i, rfl⟩⟩ : adjoin aux_sym_7787 (Set.range T)))).map (adjoin aux_sym_7787 (Set.range T)).val := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, subset_adjoin aux_sym_7787 _ ⟨i, rfl⟩, rfl⟩
  obtain ⟨m, hm, h_step_54988⟩ := hle x.2
  rwa [show m = x from Subtype.ext h_step_54988] at hm

set_option maxHeartbeats 1000000 in
theorem aux_lem_28041 (hP : auxDef_298) (hR : auxDef_1927) : auxDef_7901 := by
  intro _ h_step_33882 hGE h_step_5293 h_step_15831 h_step_11403 hEF F _ _ s v g T S c hch hS hc0 hc1
  classical
  obtain ⟨y, hy⟩ := hch.etale
  set K := adjoin aux_sym_7787 (Set.range T) with hK
  set h_step_41757 : Fin g → K := fun i => ⟨T i, subset_adjoin aux_sym_7787 _ ⟨i, rfl⟩⟩ with h_step_26372
  have h_step_46781 : adjoin aux_sym_7787 (Set.range h_step_41757) = ⊤ := aux_eq_lem_8001 T
  have h_step_39306 : ∀ P : MvPolynomial (Fin g) aux_sym_7787, algebraMap K F (MvPolynomial.aeval h_step_41757 P) = MvPolynomial.aeval T P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
    | add P P' h h' => simp only [map_add, h, h']
    | mul_X P i h => simp only [map_mul, h, MvPolynomial.aeval_X]; rfl
  have hinj : Function.Injective (MvPolynomial.aeval (R := aux_sym_7787) h_step_41757) := by
    have h' : AlgebraicIndependent aux_sym_7787 (IsScalarTower.toAlgHom aux_sym_7787 K F ∘ h_step_41757) := hch.frame.basis.1
    exact algebraicIndependent_iff_injective_aeval.1 (h'.of_comp _)
  set u := v.comap (algebraMap K F) with hu
  have h_step_6775 : AuxNs4021 s.v u h_step_41757 := fun P => by
    rw [hu, Valuation.comap_apply, h_step_39306]; exact hch.aux_sym_3533 P
  obtain ⟨h_step_245, h_step_43002⟩ := h_step_15831 aux_sym_7787 K g h_step_41757 s s.v u (h_step_5293 s).1 h_step_46781 h_step_6775
  obtain ⟨-, hrep⟩ := h_step_11403 K F s v y h_step_245 hy
  choose! a b hab using fun r (hr : r ∈ S) => hrep r (hS r hr)
  set q := minpoly K y with hq
  set Ps : Finset K[X] := insert q (S.image a ∪ S.image b) with h_step_56
  have h_step_45467 : q ∈ Ps := Finset.mem_insert_self _ _
  have h_step_19177 : ∀ r ∈ S, a r ∈ Ps := fun r hr =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr))
  have h_step_10376 : ∀ r ∈ S, b r ∈ Ps := fun r hr =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))
  have hPs : ∀ p ∈ Ps, ∀ i, u (p.coeff i) ≤ 1 := by
    intro p hp i
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hy.2.2.1 i
    · rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hp
      exacts [((hab r hr).1 i).1, ((hab r hr).1 i).2]
  obtain ⟨D, hD, h_step_32482, hN⟩ := mvpoly_aeval_eq_of_poly_lem_3 (s := s) h_step_43002 Ps hPs
  choose! N h_step_39293 h_step_13260 using hN
  set d := MvPolynomial.aeval h_step_41757 D with hd
  have h_step_38058 : v (algebraMap K F d) = 1 := h_step_32482
  have h_step_43884 : ∀ M : (MvPolynomial (Fin g) aux_sym_7787)[X], M.eval₂ (MvPolynomial.aeval T).toRingHom y =
      aeval y (M.map (MvPolynomial.aeval h_step_41757).toRingHom) := fun M => by
    rw [aeval_def, eval₂_map, show (algebraMap K F).comp (MvPolynomial.aeval h_step_41757).toRingHom =
      (MvPolynomial.aeval T).toRingHom from RingHom.ext fun P => h_step_39306 P]
  set Q := N q with h_step_49587
  set G := derivative Q * (∏ r ∈ S, N (b r)) * C D with h_step_15761
  have h_step_25853 : Q.map (MvPolynomial.aeval h_step_41757).toRingHom = C d * q := h_step_13260 q h_step_45467
  have hlc : Q.leadingCoeff = D := hinj (by
    have := congrArg leadingCoeff h_step_25853
    rwa [leadingCoeff_map_of_injective (f := (MvPolynomial.aeval h_step_41757).toRingHom) hinj, leadingCoeff_mul,
      leadingCoeff_C, (minpoly.monic hy.1).leadingCoeff, mul_one] at this)
  have hvy : v y ≤ 1 := le_of_valuation_poly_lem_17 v ((minpoly.monic hy.1).map _)
    (fun i => by rw [coeff_map]; exact hy.2.2.1 i) (by rw [eval_map, ← aeval_def, minpoly.aeval])
  have h_step_18528 : G ∈ mvpolySubringCoeffDef_2 s g := Subring.mul_mem _ (Subring.mul_mem _
    (mem_of_mvpoly_lem_121 (h_step_39293 q h_step_45467)) (Subring.prod_mem _ fun r hr => h_step_39293 _ (h_step_10376 r hr)))
    (mem_of_mvpoly_lem_118 hD)
  have h_step_17208 : Q.eval₂ (MvPolynomial.aeval T).toRingHom y = 0 := by
    rw [h_step_43884, h_step_25853, map_mul, aeval_C, minpoly.aeval, mul_zero]
  have h_step_32080 : v (MvPolynomial.aeval T Q.leadingCoeff) = 1 := by rw [hlc, ← h_step_39306]; exact h_step_38058
  have hb : ∀ r ∈ S, v (aeval y ((N (b r)).map (MvPolynomial.aeval h_step_41757).toRingHom)) = 1 := fun r hr => by
    rw [h_step_13260 _ (h_step_10376 r hr), map_mul, aeval_C, map_mul, h_step_38058, one_mul]; exact (hab r hr).2.1
  have h_step_38913 : v (G.eval₂ (MvPolynomial.aeval T).toRingHom y) = 1 := by
    rw [h_step_43884]
    have e1 : G.map (MvPolynomial.aeval h_step_41757).toRingHom = C d * derivative q *
        (∏ r ∈ S, (N (b r)).map (MvPolynomial.aeval h_step_41757).toRingHom) * C d := by
      rw [h_step_15761, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod, map_C, ← derivative_map, h_step_25853,
        derivative_C_mul]; rfl
    rw [e1, map_mul, map_mul, map_mul, aeval_C, map_prod, map_mul, map_mul, map_mul, map_prod, h_step_38058,
      Finset.prod_eq_one hb, hy.2.2.2, mul_one, mul_one, mul_one]
    all_goals (try rw [aeval_C]); all_goals (try exact h_step_38058)
  obtain ⟨t, η, ht, hη, h_step_40429, h_step_21322, h_step_6257⟩ := hP F s v g T y Q G hch.place.const hch.frame.mem hvy
    (fun k d => h_step_39293 q h_step_45467 k d) (fun k d => h_step_18528 k d) h_step_17208 h_step_32080 h_step_38913
  rw [hlc] at h_step_21322
  set aux_sym_4952 : Fin g → K := fun i => (h_step_41757 i - algebraMap aux_sym_7787 K (t i)) / algebraMap aux_sym_7787 K c with h_step_15584
  have h_step_55273 : algebraMap aux_sym_7787 K c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have h_step_48571 : ∀ i, h_step_41757 i = algebraMap aux_sym_7787 K c * aux_sym_4952 i + algebraMap aux_sym_7787 K (t i) := fun i => by
    simp only [h_step_15584]; rw [mul_comm, div_mul_cancel₀ _ h_step_55273, sub_add_cancel]
  have h_step_8250 : adjoin aux_sym_7787 (Set.range aux_sym_4952) = ⊤ := by
    rw [eq_top_iff, ← h_step_46781, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [h_step_48571 i]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨i, rfl⟩))
      (IntermediateField.algebraMap_mem _ _)
  have h_step_11663 : AlgebraicIndependent aux_sym_7787 aux_sym_4952 := by
    rw [algebraicIndependent_iff_injective_aeval]
    let σ : MvPolynomial (Fin g) aux_sym_7787 →ₐ[aux_sym_7787] MvPolynomial (Fin g) aux_sym_7787 :=
      MvPolynomial.aeval fun i => MvPolynomial.C c⁻¹ * (MvPolynomial.X i - MvPolynomial.C (t i))
    let τ : MvPolynomial (Fin g) aux_sym_7787 →ₐ[aux_sym_7787] MvPolynomial (Fin g) aux_sym_7787 :=
      MvPolynomial.aeval fun i => MvPolynomial.C c * MvPolynomial.X i + MvPolynomial.C (t i)
    have h_step_47946 : ∀ x, τ (σ x) = x := fun x => by
      have : τ.comp σ = AlgHom.id aux_sym_7787 _ := MvPolynomial.algHom_ext fun i => by
        simp only [σ, τ, AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, map_sub, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, add_sub_cancel_right, ← mul_assoc, ← MvPolynomial.C_mul,
          inv_mul_cancel₀ hc0, MvPolynomial.C_1, one_mul, AlgHom.id_apply]
      exact congrArg (· x) this
    have hcomp : MvPolynomial.aeval aux_sym_4952 = (MvPolynomial.aeval h_step_41757).comp σ := MvPolynomial.algHom_ext fun i => by
      simp [σ, h_step_15584, div_eq_inv_mul]
    rw [hcomp, AlgHom.coe_comp]
    exact hinj.comp (Function.LeftInverse.injective h_step_47946)
  obtain ⟨aux_sym_6643, hw0⟩ := hGE aux_sym_7787 K g aux_sym_4952 s.v h_step_11663 h_step_8250
  obtain ⟨h_step_18715, -⟩ := h_step_15831 aux_sym_7787 K g aux_sym_4952 s s.v aux_sym_6643 (h_step_5293 s).1 h_step_8250 hw0
  have h_step_27880 : AuxNs564 aux_sym_6643 aux_sym_4952 := hEF.2 K s aux_sym_6643 g aux_sym_4952 h_step_8250 hw0
  obtain ⟨w, hw⟩ := h_step_33882 K (AlgebraicClosure K) aux_sym_6643
  set ι : aux_sym_7787 →+* AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).comp (algebraMap aux_sym_7787 K) with h_step_29164
  have hι : ∀ x, w (ι x) = s.v x := fun x => by rw [h_step_29164, RingHom.comp_apply, hw, h_step_18715.const]
  set aux_sym_9390 : Fin g → AlgebraicClosure K := fun i => algebraMap K (AlgebraicClosure K) (h_step_41757 i) with h_step_15751
  have h_step_18507 : (algebraMap K (AlgebraicClosure K)).comp (MvPolynomial.aeval h_step_41757).toRingHom =
      MvPolynomial.eval₂Hom ι aux_sym_9390 :=
    MvPolynomial.ringHom_ext (fun x => by simp [h_step_29164]) (fun i => by simp [h_step_15751])
  have h_step_24291 : ∀ i, w (aux_sym_9390 i) ≤ 1 ∧ w (aux_sym_9390 i - ι (t i)) ≤ s.v c := fun i => by
    have h1 : w (aux_sym_9390 i - ι (t i)) ≤ s.v c := by
      have e : aux_sym_9390 i - ι (t i) = algebraMap K (AlgebraicClosure K) (algebraMap aux_sym_7787 K c * aux_sym_4952 i) := by
        show algebraMap K _ (h_step_41757 i) - algebraMap K _ (algebraMap aux_sym_7787 K (t i)) = _
        rw [← map_sub, h_step_48571 i, add_sub_cancel_right]
      rw [e, hw, map_mul, h_step_18715.const]
      calc s.v c * aux_sym_6643 (aux_sym_4952 i) ≤ s.v c * 1 := mul_le_mul_of_nonneg_left (h_step_27880.mem i) (by positivity)
        _ = s.v c := mul_one _
    refine ⟨?_, h1⟩
    have e : aux_sym_9390 i = (aux_sym_9390 i - ι (t i)) + ι (t i) := by ring
    rw [e]; exact Valuation.map_add_le _ (h1.trans hc1.le) (by rw [hι]; exact ht i)
  have hcong : ∀ {M : (MvPolynomial (Fin g) aux_sym_7787)[X]}, M ∈ mvpolySubringCoeffDef_2 s g → ∀ z : AlgebraicClosure K,
      w z ≤ 1 → w (z - ι η) ≤ s.v c → w (M.eval₂ (MvPolynomial.eval₂Hom ι aux_sym_9390) z) ≤ 1 ∧
        s.v ((M.map (MvPolynomial.eval t)).eval η) ≤ 1 ∧
        w (M.eval₂ (MvPolynomial.eval₂Hom ι aux_sym_9390) z - ι ((M.map (MvPolynomial.eval t)).eval η)) ≤ s.v c :=
    fun hM z hz h_step_35465 => mvpoly_eval_le_of_valuation_lem_2 s w (s.v c) ι hι aux_sym_9390 t (fun i => (h_step_24291 i).1) ht (fun i => (h_step_24291 i).2) z η hz
      hη h_step_35465 hM
  have h_step_44797 : w (ι η) ≤ 1 := by rw [hι]; exact hη
  have h_step_55115 := fun {M : (MvPolynomial (Fin g) aux_sym_7787)[X]} (hM : M ∈ mvpolySubringCoeffDef_2 s g) =>
    hcong hM (ι η) h_step_44797 (by simp)
  have h_step_10567 : ∀ p ∈ Ps, ∀ z, (N p).eval₂ (MvPolynomial.eval₂Hom ι aux_sym_9390) z =
      algebraMap K (AlgebraicClosure K) d * (p.map (algebraMap K (AlgebraicClosure K))).eval z := fun p hp z => by
    rw [← eval_map, ← h_step_18507, ← Polynomial.map_map, h_step_13260 p hp, Polynomial.map_mul, map_C, eval_mul, eval_C]
  have h_step_35435 : ∀ z, (derivative Q).eval₂ (MvPolynomial.eval₂Hom ι aux_sym_9390) z =
      algebraMap K (AlgebraicClosure K) d * (derivative (q.map (algebraMap K (AlgebraicClosure K)))).eval z :=
    fun z => by
      rw [← eval_map, ← derivative_map, ← h_step_18507, ← Polynomial.map_map, h_step_25853, Polynomial.map_mul, map_C,
        derivative_C_mul, eval_mul, eval_C]
  have h_step_11639 : MvPolynomial.eval₂Hom ι aux_sym_9390 D = algebraMap K (AlgebraicClosure K) d := by rw [← h_step_18507]; rfl
  have hunit : ∀ x x' : ℝ≥0, x ≤ 1 → x' ≤ 1 → x * x' = 1 → x = 1 ∧ x' = 1 := fun x x' hx hx' h =>
    ⟨le_antisymm hx (by calc 1 = x * x' := h.symm
        _ ≤ x := mul_le_of_le_one_right (by positivity) hx'),
      le_antisymm hx' (by calc 1 = x * x' := h.symm
        _ ≤ x' := mul_le_of_le_one_left (by positivity) hx)⟩
  have h_step_29168 : s.v (((derivative Q).map (MvPolynomial.eval t)).eval η) *
      (∏ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η)) * s.v (MvPolynomial.eval t D) = 1 := by
    rw [← h_step_6257, h_step_15761, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod, map_C, eval_mul, eval_mul,
      eval_prod, eval_C, map_mul, map_mul, map_prod]
  have aux_sym_8200 : ∏ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η) ≤ 1 :=
    Finset.prod_le_one' fun r hr => (h_step_55115 (h_step_39293 _ (h_step_10376 r hr))).2.1
  obtain ⟨h12, -⟩ := hunit _ _ (mul_le_one' (h_step_55115 (mem_of_mvpoly_lem_121 (h_step_39293 q h_step_45467))).2.1 aux_sym_8200)
    h_step_21322.le h_step_29168
  obtain ⟨h_step_50653, hP1⟩ := hunit _ _ (h_step_55115 (mem_of_mvpoly_lem_121 (h_step_39293 q h_step_45467))).2.1 aux_sym_8200 h12
  have hbt : ∀ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η) = 1 := fun r hr => by
    rw [← Finset.mul_prod_erase S _ hr] at hP1
    exact (hunit _ _ (h_step_55115 (h_step_39293 _ (h_step_10376 r hr))).2.1
      (Finset.prod_le_one' fun r' hr' => (h_step_55115 (h_step_39293 _ (h_step_10376 r' (Finset.mem_of_mem_erase hr')))).2.1) hP1).1
  have h_step_40507 : w (algebraMap K (AlgebraicClosure K) d) = 1 := by
    have h := (h_step_55115 (mem_of_mvpoly_lem_118 hD)).2.2
    rw [eval₂_C, map_C, eval_C, h_step_11639] at h
    have := Valuation.map_eq_of_sub_lt w (h.trans_lt (by rw [hι, h_step_21322]; exact hc1))
    rwa [hι, h_step_21322] at this
  have h_step_14912 : w ((q.map (algebraMap K (AlgebraicClosure K))).eval (ι η)) ≤ s.v c := by
    have h := (h_step_55115 (h_step_39293 q h_step_45467)).2.2
    rw [h_step_10567 q h_step_45467, h_step_40429, map_zero, sub_zero, map_mul, h_step_40507, one_mul] at h
    exact h
  have h_step_33211 : w ((q.map (algebraMap K (AlgebraicClosure K))).derivative.eval (ι η)) = 1 := by
    have h := (h_step_55115 (mem_of_mvpoly_lem_121 (h_step_39293 q h_step_45467))).2.2
    rw [h_step_35435] at h
    have := Valuation.map_eq_of_sub_lt w (h.trans_lt (by rw [hι, h_step_50653]; exact hc1))
    rwa [map_mul, h_step_40507, one_mul, hι, h_step_50653] at this
  have h_step_50824 : ∀ i, aux_sym_6643 (q.coeff i) ≤ 1 := fun i => by
    have h1 := (h_step_55115 (mem_of_mvpoly_lem_118 (h_step_39293 q h_step_45467 i))).1
    rw [eval₂_C] at h1
    have e : MvPolynomial.eval₂Hom ι aux_sym_9390 (Q.coeff i) =
        algebraMap K (AlgebraicClosure K) d * algebraMap K (AlgebraicClosure K) (q.coeff i) := by
      have hc := congrArg (·.coeff i) h_step_25853
      simp only [coeff_map, coeff_C_mul] at hc
      rw [← map_mul, ← hc, ← h_step_18507]; rfl
    rwa [e, map_mul, h_step_40507, one_mul, hw] at h1
  obtain ⟨z, h_step_19056, h_step_4295, hz'⟩ := hR (AlgebraicClosure K) w (q.map (algebraMap K (AlgebraicClosure K))) (ι η)
    (s.v c) ((minpoly.monic hy.1).map _) (fun i => by rw [coeff_map, hw]; exact h_step_50824 i) h_step_44797 h_step_14912 hc1 h_step_33211
  have hzw : w z ≤ 1 := by
    have e : z = ι η - (ι η - z) := by ring
    rw [e]; exact Valuation.map_sub_le _ h_step_44797 (h_step_4295.trans hc1.le)
  have h_step_35465 : w (z - ι η) ≤ s.v c := by rw [Valuation.map_sub_swap]; exact h_step_4295
  have h_step_31402 : z ∈ (minpoly K y).aroots (AlgebraicClosure K) := by
    rw [mem_aroots]
    exact ⟨minpoly.ne_zero hy.1, by rw [aeval_def, ← eval_map]; exact h_step_19056⟩
  set ψ := (algHomAdjoinIntegralEquiv K hy.1).symm ⟨z, h_step_31402⟩ with hψ
  set φ : F →ₐ[K] AlgebraicClosure K :=
    ψ.comp ((equivOfEq hy.2.1.symm).toAlgHom.comp topEquiv.symm.toAlgHom) with h_step_6776
  have h_step_9063 : φ y = z := by
    have e0 : topEquiv.symm y = (⟨y, trivial⟩ : (⊤ : IntermediateField K F)) := by
      apply topEquiv.injective; rw [AlgEquiv.apply_symm_apply]; rfl
    have e : (equivOfEq hy.2.1.symm) (topEquiv.symm y) = AdjoinSimple.gen K y := by rw [e0]; rfl
    have := algHomAdjoinIntegralEquiv_symm_apply_gen K hy.1 ⟨z, h_step_31402⟩
    rw [← e] at this
    exact this
  have h_step_15997 : ∀ x : K, φ (algebraMap K F x) = algebraMap K (AlgebraicClosure K) x := φ.commutes
  have h_step_55423 : ∀ x : aux_sym_7787, φ (algebraMap aux_sym_7787 F x) = ι x := fun x => by
    rw [IsScalarTower.algebraMap_apply aux_sym_7787 K F, h_step_15997]; rfl
  have h_step_16981 : ∀ p : K[X], φ (aeval y p) = (p.map (algebraMap K (AlgebraicClosure K))).eval z := fun p => by
    rw [← Polynomial.aeval_algHom_apply, h_step_9063, aeval_def, eval_map]
  set v' := w.comap (φ : F →+* AlgebraicClosure K) with hv'
  have h_step_44139 : ∀ x, v' x = w (φ x) := fun x => rfl
  have h_step_1898 : v'.comap (algebraMap K F) = aux_sym_6643 := Valuation.ext fun x => by
    rw [Valuation.comap_apply, h_step_44139, h_step_15997, hw]
  have h_step_26414 : AuxNs6535 K v' y := ⟨hy.1, hy.2.1, fun i => by rw [h_step_44139, h_step_15997, hw]; exact h_step_50824 i, by
    rw [h_step_44139, h_step_16981, ← derivative_map]; exact hz'⟩
  have h_step_8529 : AuxNs3083 s (v'.comap (algebraMap K F)) := h_step_1898 ▸ h_step_18715
  obtain ⟨h_step_2882, -⟩ := h_step_11403 K F s v' y h_step_8529 h_step_26414
  have hframe := hEF.1 K F s v' y g aux_sym_4952 h_step_8529 h_step_26414 (h_step_1898 ▸ h_step_27880)
  refine ⟨v', t, h_step_2882, ?_, ?_⟩
  · convert hframe using 1
    funext i
    simp only [Function.comp_apply, h_step_15584, map_div₀, map_sub, ← IsScalarTower.algebraMap_apply]
    rfl
  · intro r hr
    obtain ⟨-, -, h_step_41016⟩ := hab r hr
    obtain ⟨aux_sym_4153, aux_sym_2090, aux_sym_8664⟩ := hcong (h_step_39293 _ (h_step_19177 r hr)) z hzw h_step_35465
    obtain ⟨hb1, -, h_step_52102⟩ := hcong (h_step_39293 _ (h_step_10376 r hr)) z hzw h_step_35465
    rw [h_step_10567 _ (h_step_19177 r hr)] at aux_sym_4153 aux_sym_8664
    rw [h_step_10567 _ (h_step_10376 r hr)] at h_step_52102
    set α := ((N (a r)).map (MvPolynomial.eval t)).eval η with hα
    set β := ((N (b r)).map (MvPolynomial.eval t)).eval η with h_step_28129
    have hβ : s.v β = 1 := hbt r hr
    set aux_sym_10123 := algebraMap K (AlgebraicClosure K) d * ((a r).map (algebraMap K (AlgebraicClosure K))).eval z
      with h_step_38690
    set aux_sym_8165 := algebraMap K (AlgebraicClosure K) d * ((b r).map (algebraMap K (AlgebraicClosure K))).eval z
      with h_step_8288
    have h_step_30140 : w aux_sym_8165 = 1 := by
      have := Valuation.map_eq_of_sub_lt w (h_step_52102.trans_lt (by rw [hι, hβ]; exact hc1))
      rwa [hι, hβ] at this
    have hrel : φ r * aux_sym_8165 = aux_sym_10123 := by
      have h := congrArg φ h_step_41016
      rw [map_mul, h_step_16981, h_step_16981] at h
      rw [h_step_38690, h_step_8288, ← h]; ring
    have hR1 : w (φ r) ≤ 1 := by
      have h := congrArg w hrel
      rw [map_mul, h_step_30140, mul_one] at h
      rw [h]; exact aux_sym_4153
    have h_step_45916 : ι β ≠ 0 := by
      intro h; have h' := hι β; rw [h, map_zero, hβ] at h'; exact zero_ne_one h'
    refine ⟨α / β, by rw [map_div₀, hβ, div_one]; exact aux_sym_2090, ?_⟩
    rw [h_step_44139, map_sub, h_step_55423, map_div₀]
    have e : φ r - ι α / ι β = (φ r * (ι β - aux_sym_8165) + (aux_sym_10123 - ι α)) / ι β := by
      rw [eq_div_iff h_step_45916, sub_mul, div_mul_cancel₀ _ h_step_45916]
      linear_combination hrel
    rw [e, map_div₀, hι β, hβ, div_one]
    refine Valuation.map_add_le _ ?_ aux_sym_8664
    rw [map_mul]
    calc w (φ r) * w (ι β - aux_sym_8165) ≤ 1 * s.v c :=
          mul_le_mul' hR1 (by rw [Valuation.map_sub_swap]; exact h_step_52102)
      _ = s.v c := one_mul _

end aux_sym_5167.aux_sym_6953.Dual.AuxNs2721
