import Proofs.PolynomialRings.CArtinGaloisNs42
import Proofs.PolynomialRings.CComp
set_option autoImplicit false

namespace ArtinGaloisNs2890.C
open PolynomialRingsNs MvPolynomial MatrixLinearNs184
noncomputable section
section
variable {k Φ ι κ : Type} [Field k] [Field Φ] [Algebra k Φ] [Fintype ι] [Fintype κ] {v O : Place k Φ} {x : Φ}
  {y : ι → Φ} {p : ι → k}
omit [Fintype ι] in
theorem mvpoly_poly_eq_zero_lem_224 {h : Φ} (c : v.CoreArithmeticNs2600 (h • y) p) : v.CoreArithmeticNs2600 y p :=
  ⟨c.1, c.2.elim fun a e => ⟨a * h, fun i => by rw [mul_assoc]; exact e i⟩⟩
omit [Fintype κ] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_762 (c : v.CoreArithmeticNs2600 y p) {G : κ → MvPolynomial ι k} {a : ℕ} (hG : ∀ i, (G i).IsHomogeneous a)
    (nd : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) : v.CoreArithmeticNs2600 (fun i => aeval y (G i)) fun i => eval p (G i) :=
  ⟨fun e => c.1 (nd p (congrFun e)), c.2.elim fun s e => ⟨s ^ a, fun i => by
    rw [← matrix_linear_eq_lem_5798 (hG i)]; exact polynomial_rings_prop_of_mvpoly_poly_lem_702 zero_le_one e _⟩⟩
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1040 [Infinite k] {A : MvPolynomial (Fin 2) k} {m : ℕ} (hA : A.IsHomogeneous m) (hx : Transcendental k x)
    (h : aeval ![x, 1] A = 0) : A = 0 := by
  have ev : ∀ {L : Type} [CommRing L] [Algebra k L] (c : L),
      Polynomial.aeval c (aeval ![Polynomial.X, 1] A : Polynomial k) = aeval ![c, 1] A := fun c => by
    rw [comp_aeval_apply]
    exact congrArg (aeval · A) (_root_.funext (Fin.forall_fin_two.2 (by simp)))
  have h1 := _root_.transcendental_iff.1 hx _ ((ev x).trans h)
  refine (mul_eq_zero.1 (MvPolynomial.funext fun y => ?_)).resolve_right (X_ne_zero 1)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro n
  have h2 := ev ((y 1)⁻¹ * y 0)
  rw [h1, map_zero, ← show (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] from
    _root_.funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩), matrix_linear_eq_lem_5798 hA] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (inv_ne_zero n))
theorem polynomial_rings_lt_lem_62 {c : k} (h : PolynomialRingsNs1928 v x c) : v.CoreArithmeticNs2600 ![x, 1] ![c, 1] :=
  ⟨fun e => one_ne_zero (congrFun e 1), 1, Fin.forall_fin_two.2 ⟨by simpa [PolynomialRingsNs1928] using h, by simp⟩⟩
theorem polynomial_rings_ne_zero_lem_16 (h : O.nat_deg_exists_lem x < 0) : O.CoreArithmeticNs2600 ![x, 1] ![1, 0] :=
  have x0 : x ≠ 0 := fun e => by simp [e] at h
  ⟨fun e => one_ne_zero (congrFun e 0), x⁻¹, Fin.forall_fin_two.2
    ⟨by simp [x0], by simpa using (O.artin_galois_iff_lem_220 x⁻¹).mono (m := 1) (by rw [O.artin_galois_eq_lem_9850]; omega)⟩⟩
omit [Fintype ι] in
theorem polynomial_rings_eq_zero_lem_344 (c : v.CoreArithmeticNs2600 y p) {a : k} (a0 : a ≠ 0) : v.CoreArithmeticNs2600 y (a • p) :=
  ⟨smul_ne_zero a0 c.1, c.2.elim fun u e => ⟨a • u, fun j => by
    convert (e j).smul a using 1
    rw [smul_sub, smul_mul_assoc, Pi.smul_apply, smul_eq_mul, map_mul, ← Algebra.smul_def]⟩⟩
theorem ArtinGaloisNs144.artinGaloisDef_1198 (h : ArtinGaloisNs144 O x) : O.artinGaloisDef_1198 ![x, 1] = O.nat_deg_exists_lem x ∧ ∀ v, v ≠ O → v.artinGaloisDef_1198 ![x, 1] = 0 :=
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  ⟨Place.polynomial_rings_eq_lem_3142 (i := 0) (Fin.forall_fin_two.2 ⟨O.artin_galois_iff_lem_220 x, O.matrix_linear_eq_lem_7612.mono h.neg.le⟩) (by simp [O.artin_galois_iff_lem_16 x0]),
    fun v core_arithmetic_eq_lem_15176 => Place.polynomial_rings_eq_lem_3142 (i := 1) (Fin.forall_fin_two.2 ⟨h.reg v core_arithmetic_eq_lem_15176, v.matrix_linear_eq_lem_7612⟩) (by simp [Place.artin_galois_iff_lem_442])⟩

variable [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ]
theorem polynomial_rings_eq_lem_7108 (hy : y ≠ 0) {G : κ → MvPolynomial ι k} {a : ℕ} (hG : ∀ i, (G i).IsHomogeneous a)
    (nd : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) (v : Place k Φ) :
    (fun i => aeval y (G i)) ≠ 0 ∧ v.artinGaloisDef_1198 (fun i => aeval y (G i)) = a * v.artinGaloisDef_1198 y := by
  obtain ⟨t, ht⟩ := v.polynomial_rings_exists_lem_780 hy
  obtain ⟨i, hi⟩ := not_forall.1 (mt (nd t) ht.1)
  rw [← ht.polynomial_rings_iff_lem_258 (hG i), Place.polynomial_rings_iff_lem_258 (hG i)] at hi
  exact ⟨fun e => hi ((congrFun e i).symm ▸ v.matrix_linear_eq_lem_12404 _), Place.polynomial_rings_eq_lem_3142 (i := i)
    (fun j => by simpa using (Place.polynomial_rings_iff_lem_258 (hG j)).1 (v.polynomial_rings_le_of_mvpoly_poly_lem_182 y _)) hi⟩
theorem ArtinGaloisNs144.norm_iff_lem (h : ArtinGaloisNs144 O x) {t : Fin 2 → k} (ht : t ≠ 0) : ∃ v : Place k Φ, v.CoreArithmeticNs2600 ![x, 1] t := by
  by_cases e : t 1 = 0
  · refine ⟨O, ?_⟩
    convert polynomial_rings_eq_zero_lem_344 (polynomial_rings_ne_zero_lem_16 h.neg) (a := t 0) fun s => ht (_root_.funext (Fin.forall_fin_two.2 ⟨s, e⟩))
    exact _root_.funext (Fin.forall_fin_two.2 (by simp [e]))
  obtain ⟨a1, -, -⟩ := h.core_arithmetic_prop_lem_12 (t 0 / t 1)
  obtain ⟨T, t1, t2⟩ := sum_iff_lem_92 (k := k) (x - algebraMap k Φ (t 0 / t 1))
  obtain ⟨v, core_arithmetic_eq_lem_15176, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (t2.trans_ne (by have := a1.neg; rw [a1.reg.convex_measure_eq_lem_3452]; omega))
  refine ⟨v, ?_⟩
  convert polynomial_rings_eq_zero_lem_344 (polynomial_rings_lt_lem_62 (v.artin_galois_iff_lem_442.2 (.inr ((t1 v).1 core_arithmetic_eq_lem_15176)))) e
  exact _root_.funext (Fin.forall_fin_two.2 (by simp [mul_div_cancel₀ _ e]))
theorem ArtinGaloisNs144.witt_subspace_eq_of_mvpoly_poly_lem (h : ArtinGaloisNs144 O x) (h1 : O.nat_deg_exists_lem x = -1) (N : ℕ) : ∀ b, MatrixLinearNs2330 O b → O.ArtinGaloisNs3068 b (-N) →
    ∃ A : MvPolynomial (Fin 2) k, A.IsHomogeneous N ∧ aeval ![x, 1] A = b := by
  induction N with
  | zero =>
    intro b r e
    obtain ⟨c, rfl⟩ := r.const ((artin_galois_iff_lem_36 O le_rfl).1 e)
    exact ⟨C c, isHomogeneous_C _ c, aeval_C _ c⟩
  | succ N ih =>
    intro b r e
    obtain ⟨c, hc⟩ := zmodZmodDef (pow_ne_zero (N + 1) fun e : x = 0 => by simp [e] at h1) (e.mono (by simp [h1]))
    obtain ⟨A, a1, a2⟩ := ih _ (fun v core_arithmetic_eq_lem_15176 => (r v core_arithmetic_eq_lem_15176).core_arithmetic_prop_lem_12 ((h.reg.pow _ v core_arithmetic_eq_lem_15176).smul c)) (hc.mono (by simp [h1]))
    exact ⟨_, (a1.mul (isHomogeneous_X k 1)).add ((isHomogeneous_X_pow 0 _).C_mul c), by simp [a2, Algebra.smul_def]⟩
end

variable {K : Type} [Field K] [NumberField K] {P P' : ArtinGaloisNs1088 (AlgClosureLoc6 K) 2}
theorem finrank_exists_of_card_abs_lem {ι τ : Type} (A : ι → MvPolynomial τ (AlgClosureLoc6 K)) {j : ι} (h0 : A j ≠ 0)
    (h : ∀ σ : AlgClosureLoc6 K ≃ₐ[K] AlgClosureLoc6 K, ∃ c, ∀ i, map (σ : AlgClosureLoc6 K →+* AlgClosureLoc6 K) (A i) = C c * A i) :
    ∃ (s : AlgClosureLoc6 K) (B : ι → MvPolynomial τ K), s ≠ 0 ∧ ∀ i, map (algebraMap K (AlgClosureLoc6 K)) (B i) = C s * A i := by
  obtain ⟨α, a0⟩ := exists_coeff_ne_zero h0
  choose B hB using fun i => (mem_range_map_iff_coeffs_subset (f := algebraMap K (AlgClosureLoc6 K))
    (x := C ((A j).coeff α)⁻¹ * A i)).2 fun t ht => (InfiniteGalois.mem_range_algebraMap_iff_fixed t).2 fun σ => by
      obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 ht
      obtain ⟨c, hc⟩ := h σ
      have e : ∀ i β, σ ((A i).coeff β) = c * (A i).coeff β := fun i β => by
        rw [← coeff_C_mul, ← hc, coeff_map]; rfl
      have c0 : c ≠ 0 := left_ne_zero_of_mul (e j α ▸ (map_ne_zero σ).2 a0)
      rw [coeff_C_mul, map_mul, map_inv₀, e, e, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ c0]
  exact ⟨_, B, inv_ne_zero a0, hB⟩
omit [NumberField K] in
theorem CombinatoricsGraphNs618.map {σ : AlgClosureLoc6 K ≃ₐ[K] AlgClosureLoc6 K} {τ : P.Φ →+* P.Φ} (t : CombinatoricsGraphNs618 P σ τ) {ι : Type} {y : ι → P.Φ} (h : ∀ i, τ (y i) = y i)
    (A : MvPolynomial ι (AlgClosureLoc6 K)) : τ (MvPolynomial.aeval y A) = MvPolynomial.aeval y (map (σ : AlgClosureLoc6 K →+* AlgClosureLoc6 K) A) := by
  induction A using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, aeval_C, t.1]; rfl
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, map_X, aeval_X, a, h]
theorem coeff_tot_deg_le_of_abs_lem (d : CoreArithmeticNs2824 P) : ∃ (s : AlgClosureLoc6 K) (q : MatrixLinearNs70 K 2), s ≠ 0 ∧ map (algebraMap K (AlgClosureLoc6 K)) q = C s * P.H := by
  obtain ⟨s, B, a, b⟩ := finrank_exists_of_card_abs_lem (fun _ : Unit => P.H) (j := ()) P.prime_eq_lem_116.1 fun σ => by
    obtain ⟨τ, t⟩ := d σ
    have h1 := P.prime_eq_lem_116.2.map (σ : AlgClosureLoc6 K →+* AlgClosureLoc6 K)
    obtain ⟨R, e⟩ := (P.polynomial_rings_iff_lem_186 h1).1 (by
      rw [← t.map t.2, (P.polynomial_rings_iff_lem_186 P.prime_eq_lem_116.2).2 dvd_rfl, map_zero])
    rcases eq_or_ne R 0 with rfl | abelianHeightsDef_526
    · exact ⟨0, fun _ => by rw [e, mul_zero, C_0, zero_mul]⟩
    have h2 := h1.totalDegree_le
    rw [e, totalDegree_mul_of_isDomain P.prime_eq_lem_116.1 abelianHeightsDef_526, add_le_iff_nonpos_right, Nat.le_zero,
      totalDegree_eq_zero_iff_eq_C] at h2
    exact ⟨_, fun _ => by rw [e, mul_comm, ← h2]⟩
  exact ⟨s, _, a, b ()⟩

def CombinatoricsGraphNs1088 {ι : Type} (m : ℕ) (A : ι → MatrixLinearNs70 K 1) : Prop :=
  (∀ i, (A i).IsHomogeneous m) ∧ ∀ t, (∀ i, eval t (map (algebraMap K (AlgClosureLoc6 K)) (A i)) = 0) → t = 0
def polynomial_rings_exists_lem_12 {ι : Type} (x : P.Φ) (A : ι → MatrixLinearNs70 K 1) (i : ι) : P.Φ := aeval ![x, 1] (map (algebraMap K (AlgClosureLoc6 K)) (A i))
variable {O : Place (AlgClosureLoc6 K) P.Φ} {x : P.Φ}

theorem polynomial_rings_exists_lem_18 (d : CoreArithmeticNs2824 P) (hO : ConvexMeasureConeNs2 P O) (h : MatrixLinearNs44 P O x) (h1 : O.nat_deg_exists_lem x = -1) :
    ∃ (A : Fin 3 → MatrixLinearNs70 K 1) (u : P.Φ), CombinatoricsGraphNs1088 P.e A ∧ polynomial_rings_exists_lem_12 x A = u • P.y := by
  classical
  have core_arithmetic_eq_lem_9912 := O.sum_iff_lem_90 h.1.neg.ne
  obtain ⟨_, ⟨u, ⟨u0, u1⟩, rfl⟩, core_arithmetic_eq_lem_20322⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ u, (u ≠ 0 ∧ ∀ i, MatrixLinearNs2330 O (u * P.y i)) ∧ O.nat_deg_exists_lem u = n)
    ⟨0, fun _ ⟨u, a, e⟩ => e ▸ by simpa [P.one] using (a.2 P.b).le⟩ (by
      choose p p0 p1 p2 _ using fun i => h.1.clear (P.y i)
      refine ⟨_, ∏ i, p i, ⟨Finset.prod_ne_zero_iff.2 fun i _ => p0 i, fun i v core_arithmetic_eq_lem_15176 => ?_⟩, rfl⟩
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
      simpa using (Place.ArtinGaloisNs3068.sum_prod_mem_of_mvpoly_poly_lem (s := Finset.univ.erase i) (n := fun _ => 0) fun j _ => p1 j v core_arithmetic_eq_lem_15176).mul (p2 i v core_arithmetic_eq_lem_15176))
  have linear_recurrence_eq_lem_486 : ∀ v, v ≠ O → v.artinGaloisDef_1198 (u • P.y) = 0 := fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨i, hi⟩ : ∃ i, ¬ v.ArtinGaloisNs3068 (u * P.y i) 1 := by_contra fun n => by
      obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := polynomial_rings_exists_lem_630 (fun s => s O x h.1.reg h1) core_arithmetic_eq_lem_15176
      have z0 : z⁻¹ ≠ 0 := inv_ne_zero fun e => by simp [e] at matrix_linear_ne_zero_lem_38
      have := core_arithmetic_eq_lem_20322 _ ⟨z⁻¹ * u, ⟨mul_ne_zero z0 u0, fun i w hw => by
        rw [mul_assoc, Place.polynomial_rings_iff_lem_130 z0, w.artin_galois_eq_lem_9850]
        by_cases e : w = v
        · rw [e, matrix_linear_mem_lem_616]; exact by_contra fun s => n ⟨i, s⟩
        · rw [polynomialRingsDef_754 w e hw]; exact u1 i w hw⟩, rfl⟩
      rw [O.artin_galois_ne_zero_lem_4 z0 u0, O.artin_galois_eq_lem_9850] at this
      omega
    exact Place.polynomial_rings_eq_lem_3142 (i := i) (fun j => u1 j v core_arithmetic_eq_lem_15176) hi
  have linear_recurrence_eq_lem_500 : O.artinGaloisDef_1198 (u • P.y) = -P.e := by
    rw [P.polynomial_rings_iff_lem_178, ← artin_galois_eq_zero_lem_886 P.y u0, PolynomialRingsNs.ht, finsum_eq_single _ O fun v core_arithmetic_eq_lem_15176 => by rw [linear_recurrence_eq_lem_486 v core_arithmetic_eq_lem_15176, neg_zero], neg_neg]
  choose A a1 a2 using fun i => h.1.witt_subspace_eq_of_mvpoly_poly_lem h1 P.e _ (u1 i) (linear_recurrence_eq_lem_500 ▸ O.artin_galois_eq_lem_4280 (u • P.y) i)
  obtain ⟨s, B, s0, b⟩ := finrank_exists_of_card_abs_lem A (j := P.b) (fun e => u0 (by simpa [e, P.one] using (a2 P.b).symm)) fun σ => by
    obtain ⟨τ, t⟩ := d σ
    obtain ⟨c, hc⟩ := MatrixLinearNs2330.const (O := O) (a := τ u / u) (fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨i, i0, core_arithmetic_le_lem_4728⟩ := v.artin_galois_exists_lem_832 (smul_ne_zero u0 P.polynomial_rings_ne_zero_lem_176)
      have r := (hO.matrixDef_8 t (u1 i) v core_arithmetic_eq_lem_15176).mul (v.artin_galois_iff_lem_220 (u * P.y i)⁻¹)
      rwa [v.artin_galois_eq_lem_9850, show v.nat_deg_exists_lem (u * P.y i) = 0 from core_arithmetic_le_lem_4728.trans (linear_recurrence_eq_lem_486 v core_arithmetic_eq_lem_15176), map_mul, t.2, ← div_eq_mul_inv,
        mul_div_mul_right _ _ (right_ne_zero_of_mul i0)] at r)
      (by rw [O.sum_prod_ne_zero_lem_10 ((map_ne_zero τ).2 u0) u0, hO σ τ t, sub_self])
    refine ⟨c, fun i => sub_eq_zero.1 (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (((a1 i).map _).sub ((a1 i).C_mul c)) core_arithmetic_eq_lem_9912 ?_)⟩
    rw [map_sub, ← t.map (Fin.forall_fin_two.2 ⟨h.2 σ τ t, map_one τ⟩), map_mul, aeval_C, a2, ← hc, map_mul, t.2,
      ← mul_assoc, div_mul_cancel₀ _ u0, sub_self]
  refine ⟨B, algebraMap _ _ s * u, ⟨fun i => IsHomogeneous.of_map (algebraMap K (AlgClosureLoc6 K)).injective
    (b i ▸ (a1 i).C_mul s), fun t ht => by_contra fun n => ?_⟩,
    _root_.funext fun i => by rw [polynomial_rings_exists_lem_12, b, map_mul, aeval_C, a2, ← mul_assoc]; rfl⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h.1.norm_iff_lem n
  obtain ⟨i, i0, core_arithmetic_le_lem_4728⟩ := v.artin_galois_exists_lem_832 (smul_ne_zero u0 P.polynomial_rings_ne_zero_lem_176)
  have r := (core_arithmetic_eq_lem_15176.polynomial_rings_iff_lem_258 (a1 i)).2 (by simpa [b, s0] using ht i)
  rw [Place.polynomial_rings_iff_lem_258 (a1 i), a2] at r
  replace r := ((v.artin_galois_iff_lem_16 i0).1 r).trans_eq core_arithmetic_le_lem_4728
  by_cases e : v = O
  · rw [e, linear_recurrence_eq_lem_500, h.1.artinGaloisDef_1198.1, h1] at r; omega
  · rw [linear_recurrence_eq_lem_486 v e, h.1.artinGaloisDef_1198.2 v e] at r; omega

theorem polynomial_rings_eq_lem_552 (h : ArtinGaloisNs144 O x) {A B : Fin 3 → MatrixLinearNs70 K 1} {a b : ℕ} (hA : CombinatoricsGraphNs1088 a A) (hB : CombinatoricsGraphNs1088 b B) {α β : P.Φ}
    {u : Fin 3 → P.Φ} (e : polynomial_rings_exists_lem_12 x A = α • u) (e' : polynomial_rings_exists_lem_12 x B = β • u) : a = b ∧ ∃ c : K, ∀ i, A i = C c * B i := by
  have n1 : (![x, 1] : Fin 2 → P.Φ) ≠ 0 := fun s => one_ne_zero (congrFun s 1)
  have linear_recurrence_eq_lem_486 : ∀ v : Place (AlgClosureLoc6 K) P.Φ, polynomial_rings_exists_lem_12 x A ≠ 0 ∧ v.artinGaloisDef_1198 (polynomial_rings_exists_lem_12 x A) = _ := polynomial_rings_eq_lem_7108 n1 (fun i => (hA.1 i).map _) hA.2
  have linear_recurrence_eq_lem_500 : ∀ v : Place (AlgClosureLoc6 K) P.Φ, polynomial_rings_exists_lem_12 x B ≠ 0 ∧ v.artinGaloisDef_1198 (polynomial_rings_exists_lem_12 x B) = _ := polynomial_rings_eq_lem_7108 n1 (fun i => (hB.1 i).map _) hB.2
  obtain ⟨a0, u0⟩ := smul_ne_zero_iff.1 (e ▸ (linear_recurrence_eq_lem_486 O).1)
  obtain ⟨matrix_linear_eq_lem_4104, -⟩ := smul_ne_zero_iff.1 (e' ▸ (linear_recurrence_eq_lem_500 O).1)
  have linear_recurrence_eq_lem_320 := fun v : Place (AlgClosureLoc6 K) P.Φ => (v.artin_galois_eq_lem_10102 u0 a0).symm.trans (e ▸ (linear_recurrence_eq_lem_486 v).2)
  have linear_recurrence_eq_lem_844 := fun v : Place (AlgClosureLoc6 K) P.Φ => (v.artin_galois_eq_lem_10102 u0 matrix_linear_eq_lem_4104).symm.trans (e' ▸ (linear_recurrence_eq_lem_500 v).2)
  obtain ⟨c, c0, rfl⟩ := sum_mem_lem_1602 O a0 matrix_linear_eq_lem_4104 fun v core_arithmetic_eq_lem_15176 => by
    have := linear_recurrence_eq_lem_320 v
    have := linear_recurrence_eq_lem_844 v
    rw [h.artinGaloisDef_1198.2 v core_arithmetic_eq_lem_15176] at *
    omega
  obtain rfl : a = b := by
    have s := linear_recurrence_eq_lem_320 O
    rw [O.artin_galois_ne_zero_lem_4 ((map_ne_zero _).2 c0) matrix_linear_eq_lem_4104, O.artin_galois_ne_zero_lem_566, zero_add, linear_recurrence_eq_lem_844, h.artinGaloisDef_1198.1] at s
    exact_mod_cast (mul_right_cancel₀ h.neg.ne s).symm
  have linear_recurrence_eq_lem_372 : ∀ i, map (algebraMap K (AlgClosureLoc6 K)) (A i) = C c * map (algebraMap K (AlgClosureLoc6 K)) (B i) := fun i =>
    sub_eq_zero.1 (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (((hA.1 i).map _).sub (((hB.1 i).map _).C_mul c)) (O.sum_iff_lem_90 h.neg.ne) (by
      rw [map_sub, map_mul, aeval_C, sub_eq_zero]
      exact (congrFun e i).trans ((mul_assoc _ _ _).trans (congrArg _ (congrFun e' i).symm))))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (linear_recurrence_eq_lem_500 O).1
  obtain ⟨γ, matrixLinearDef_936⟩ := exists_coeff_ne_zero (show B j ≠ 0 from fun s => hj (by simp [polynomial_rings_exists_lem_12, s]))
  refine ⟨rfl, (A j).coeff γ / (B j).coeff γ, fun i => map_injective _ (algebraMap K (AlgClosureLoc6 K)).injective ?_⟩
  rw [linear_recurrence_eq_lem_372, map_mul, map_C, map_div₀, ← coeff_map _ (A j), linear_recurrence_eq_lem_372, coeff_C_mul, coeff_map,
    mul_div_cancel_right₀ _ ((map_ne_zero _).2 matrixLinearDef_936)]

omit [NumberField K] in
theorem ArtinGaloisNs82.polynomial_rings_dvd_of_mvpoly_poly_lem {m : ℕ} (ψ : ArtinGaloisNs82 K 1 m) : CombinatoricsGraphNs1088 m ψ.F := ⟨ψ.hom, fun t h => ψ.matrix_linear_eq_zero_lem_812 t fun i => by
  rw [aeval_def, ← eval_map]; exact h i⟩
omit [NumberField K] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_636 {L ι τ : Type} [CommRing L] [Algebra (AlgClosureLoc6 K) L] (y : τ → L) (F : ι → MvPolynomial τ K) (G : MvPolynomial ι K) :
    aeval y (map (algebraMap K (AlgClosureLoc6 K)) (bind₁ F G)) =
      aeval (fun i => aeval y (map (algebraMap K (AlgClosureLoc6 K)) (F i))) (map (algebraMap K (AlgClosureLoc6 K)) G) := by
  rw [map_bind₁, aeval_bind₁]

theorem polynomial_rings_eq_lem_1338 {δ m : ℕ} (f : PolynomialRingsNs582 K δ) (δ0 : 0 < δ) (o : Over (IsPolynomialRingsExistsPred102 f δ0) P P') (h : ArtinGaloisNs144 O x) {z : P'.Φ}
    (ψ : ArtinGaloisNs82 K 1 m) (hψ : polynomial_rings_exists_lem_12 x ψ.F 0 = polynomial_rings_exists_lem_12 x ψ.F 1 * o.φ z) {A A' : Fin 3 → MatrixLinearNs70 K 1} {u : P.Φ} {u' : P'.Φ}
    (n : CombinatoricsGraphNs1088 P.e A) (e : polynomial_rings_exists_lem_12 x A = u • P.y) (n' : CombinatoricsGraphNs1088 P'.e A') (e' : polynomial_rings_exists_lem_12 z A' = u' • P'.y) :
    m * P'.e = δ * P.e ∧ ∃ c : K, ∀ i, bind₁ ψ.F (A' i) = C c * bind₁ A (f.F i) := by
  rw [mul_comm δ]
  refine polynomial_rings_eq_lem_552 h ⟨fun i => (n'.1 i).aeval _ ψ.hom, fun t s => (ArtinGaloisNs82.polynomial_rings_dvd_of_mvpoly_poly_lem ψ).2 t (congrFun (n'.2 _ fun i =>
      (polynomial_rings_eq_of_mvpoly_poly_lem_636 t _ _).symm.trans (s i)))⟩ ⟨fun i => (f.hom i).aeval _ n.1, fun t s => n.2 t (congrFun
      ((IsPolynomialRingsExistsPred102 f δ0).prop_fld_1726 _ fun i => (polynomial_rings_eq_of_mvpoly_poly_lem_636 t _ _).symm.trans (s i)))⟩ (α := polynomial_rings_exists_lem_12 x ψ.F 1 ^ P'.e * (o.φ u' * o.c))
    (β := u ^ δ) (u := (IsPolynomialRingsExistsPred102 f δ0).matrix_linear_exists_lem_20 P.y) (_root_.funext fun i => ?_) (_root_.funext fun i => ?_)
  · have k : polynomial_rings_exists_lem_12 x ψ.F = polynomial_rings_exists_lem_12 x ψ.F 1 • fun i => o.φ (![z, 1] i) :=
      _root_.funext (Fin.forall_fin_two.2 ⟨hψ, by simp⟩)
    refine (polynomial_rings_eq_of_mvpoly_poly_lem_636 _ _ _).trans ((congrArg (aeval · _) k).trans ?_)
    rw [matrix_linear_eq_lem_5798 ((n'.1 i).map _), ← polynomial_rings_eq_of_mvpoly_poly_lem_640, show aeval _ _ = u' * P'.y i from congrFun e' i, map_mul, o.eq,
      Pi.smul_apply, smul_eq_mul, mul_assoc, mul_assoc]
  · exact (polynomial_rings_eq_of_mvpoly_poly_lem_636 _ _ _).trans ((congrArg (aeval · _) e).trans (matrix_linear_eq_lem_5798 ((f.hom i).map _) _ _))

def mvpoly_poly_ideal_eq_zero_lem_18 (x : P.Φ) (S : Set (Place (AlgClosureLoc6 K) P.Φ)) : Set (ArtinGaloisStruct14 K 1) :=
  mvpolyPolyMatrixDef_112 '' {a | ∃ v ∈ S, v.CoreArithmeticNs2600 ![x, 1] (up (mvpolyPolyMatrixDef_112 a))}
omit [NumberField K] in
theorem abs_eq_lem_462 {ι : Type} {t t' : ι → K} {c : AlgClosureLoc6 K} (h : up t' = c • up t) : ∃ a : K, t' = a • t := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact ⟨0, _root_.funext fun i => (algebraMap K (AlgClosureLoc6 K)).injective (by simpa [up] using congrFun h i)⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 t0
  refine ⟨t' i / t i, _root_.funext fun j => (algebraMap K (AlgClosureLoc6 K)).injective ?_⟩
  have a : algebraMap K (AlgClosureLoc6 K) (t' i) = c * algebraMap K _ (t i) := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, a, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hi)]
  exact congrFun h j
omit [NumberField K] in
theorem polynomial_rings_eq_lem_1342 {S : Set (Place (AlgClosureLoc6 K) P.Φ)} (h : S.Finite) : (mvpoly_poly_ideal_eq_zero_lem_18 x S).Finite ∧ 0 ∉ mvpoly_poly_ideal_eq_zero_lem_18 x S := by
  refine ⟨((h.biUnion fun v _ => Set.Subsingleton.finite (s := {a | v.CoreArithmeticNs2600 ![x, 1] (up (mvpolyPolyMatrixDef_112 a))})
    fun a s b s' => ?_).subset fun a z => ?_).image _, ?_⟩
  · obtain ⟨c, e⟩ := (s.convex_measure_mem_lem_14 s').elim fun _ => abs_eq_lem_462
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    clear e s s'
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd (e1.trans (mul_zero c)) one_ne_zero
    · obtain rfl : 0 = c := e1.trans (mul_one c)
      exact absurd (e0.trans (zero_mul a)) one_ne_zero
    · obtain rfl : 1 = c := e1.trans (mul_one c)
      exact congrArg some (e0.trans (one_mul a)).symm
  · exact z.elim fun v s => Set.mem_iUnion₂.2 ⟨v, s.1, s.2⟩
  · rintro ⟨a, ⟨v, -, s⟩, e⟩
    exact s.1 (by rw [e]; exact _root_.funext fun _ => map_zero _)
theorem MatrixLinearNs44.cen (h : MatrixLinearNs44 P O x) (d : CoreArithmeticNs2824 P) {v : Place (AlgClosureLoc6 K) P.Φ} (core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs2 P v) :
    ∃ a, v.CoreArithmeticNs2600 ![x, 1] (up (mvpolyPolyMatrixDef_112 a)) := by
  by_cases e : v = O
  · exact ⟨none, by
      convert e ▸ polynomial_rings_ne_zero_lem_16 h.1.neg
      exact _root_.funext (Fin.forall_fin_two.2 ⟨map_one _, map_zero _⟩)⟩
  obtain ⟨c, hc⟩ := v.abelian_heights_prop_of_mvpoly_poly_lem_34 (h.1.reg v e)
  obtain ⟨a, rfl⟩ := h.val d core_arithmetic_eq_lem_15176 hc
  exact ⟨some a, by
    convert polynomial_rings_lt_lem_62 hc
    exact _root_.funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)⟩
omit [NumberField K] in
theorem CombinatoricsGraphNs1088.cen {ι : Type} {m : ℕ} {A : ι → MatrixLinearNs70 K 1} (n : CombinatoricsGraphNs1088 m A) {v : Place (AlgClosureLoc6 K) P.Φ} {t : ArtinGaloisStruct14 K 1}
    (h : v.CoreArithmeticNs2600 ![x, 1] (up t)) : v.CoreArithmeticNs2600 (polynomial_rings_exists_lem_12 x A) (up fun i => eval t (A i)) := by
  rw [show (up fun i => eval t (A i)) = fun i => eval (up t) (map (algebraMap K (AlgClosureLoc6 K)) (A i)) from
    _root_.funext fun i => MvPolynomial.map_eval (algebraMap K (AlgClosureLoc6 K)) t (A i)]
  exact polynomial_rings_eq_of_mvpoly_poly_lem_762 h (fun i => (n.1 i).map _) n.2
theorem polynomial_rings_prop_lem_492 {m : ℕ} (φ : P'.Φ →ₐ[AlgClosureLoc6 K] P.Φ) {O' : Place (AlgClosureLoc6 K) P'.Φ} {z : P'.Φ} (h : MatrixLinearNs44 P' O' z) (d : CoreArithmeticNs2824 P')
    (ψ : ArtinGaloisNs82 K 1 m) (hψ : polynomial_rings_exists_lem_12 x ψ.F 0 = polynomial_rings_exists_lem_12 x ψ.F 1 * φ z) {S : Set (Place (AlgClosureLoc6 K) P.Φ)} {S' : Set (Place (AlgClosureLoc6 K) P'.Φ)}
    (hS : ∀ v ∈ S, tensor_liouville_le_lem_2 φ v ∈ S' ∧ ConvexMeasureConeNs2 P' (tensor_liouville_le_lem_2 φ v)) : ψ.PolynomialRingsNs4 (mvpoly_poly_ideal_eq_zero_lem_18 x S) (mvpoly_poly_ideal_eq_zero_lem_18 z S') := by
  rintro _ ⟨a, ⟨v, core_arithmetic_eq_lem_15176, s⟩, rfl⟩
  obtain ⟨b, hb⟩ := h.cen d (hS v core_arithmetic_eq_lem_15176).2
  have linear_recurrence_eq_lem_486 := (ArtinGaloisNs82.polynomial_rings_dvd_of_mvpoly_poly_lem ψ).cen s
  rw [show polynomial_rings_exists_lem_12 x ψ.F = polynomial_rings_exists_lem_12 x ψ.F 1 • fun i => φ (![z, 1] i) from
    _root_.funext (Fin.forall_fin_two.2 ⟨hψ, by simp⟩)] at linear_recurrence_eq_lem_486
  obtain ⟨c, e⟩ := ((mvpoly_poly_eq_zero_lem_224 linear_recurrence_eq_lem_486).convex_measure_mem_lem_14 ⟨hb.1, hb.2.elim fun u e => ⟨φ u, fun i => by
    simpa only [map_sub, map_mul, AlgHom.commutes] using (artin_galois_iff_lem_674 φ v _).2 (e i)⟩⟩).elim fun _ => abs_eq_lem_462
  exact ⟨c, fun n => hb.1 (by rw [e, n, zero_smul]; exact _root_.funext fun _ => map_zero _), b,
    ⟨_, (hS v core_arithmetic_eq_lem_15176).1, hb⟩, e⟩

end
end ArtinGaloisNs2890.C
