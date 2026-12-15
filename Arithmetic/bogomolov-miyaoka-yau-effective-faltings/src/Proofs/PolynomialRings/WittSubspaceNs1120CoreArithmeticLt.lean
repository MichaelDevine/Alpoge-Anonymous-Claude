import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2

noncomputable section

open MvPolynomial Arithmetic2.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
open Cone Genus

private theorem core_arithmetic_lt_lem_710 (n : ℕ) : n < ex n := by
  have : n + 2 ≤ (n + 2) ^ (n + 2) := Nat.le_self_pow (by omega) _
  unfold ex; omega

private theorem artin_galois_le_lem_988 : Monotone ex := fun a b h => by
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem core_arithmetic_le_lem_5350 (n : ℕ) : (n + 2) ^ 2 ≤ ex n := Nat.pow_le_pow_right (by omega) (by omega)

private theorem mono_le_lem_114 {n : ℕ} (hn : 2 ≤ n) : (n + 2) ^ 4 ≤ ex n :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem mono_le_lem_126 (g : ℕ) : Monotone fun k => ex^[k] g :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (core_arithmetic_lt_lem_710 _).le

private theorem abs_le_lem_1504 (g k : ℕ) : k ≤ ex^[k] g := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [Function.iterate_succ_apply']; exact Nat.succ_le_of_lt (ih.trans_lt (core_arithmetic_lt_lem_710 _))

private theorem polynomial_rings_le_lem_1198 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (k b : ℕ) : ex^[k] b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (artin_galois_le_lem_988 ih).trans (hG.2 _)

private theorem mono_le_lem_48 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (core_arithmetic_lt_lem_710 _).le.trans (hG.2 _)

private theorem mono_le_lem_110 : Monotone IsPolynomialRingsEqPred900 := fun a b h => by
  unfold IsPolynomialRingsEqPred900
  calc ex^[ex^[9] a] a ≤ ex^[ex^[9] a] b := artin_galois_le_lem_988.iterate _ h
    _ ≤ ex^[ex^[9] b] b := mono_le_lem_126 b (artin_galois_le_lem_988.iterate 9 h)

private theorem polynomial_rings_le_lem_790 {G G' : ℕ → ℕ} (h : CoreArithmeticNs78 1 G G') (g n : ℕ) : ex (IsWittSubspaceEqPred164 g n) ≤ G' (g + n) := by
  set b := g + n
  have h_step_hyp_48100 : ex^[9] b + 4 ≤ ex^[10] b := by
    rw [show ex^[10] b = ex (ex^[9] b) from Function.iterate_succ_apply' ex 9 b]
    have := core_arithmetic_le_lem_5350 (ex^[9] b)
    nlinarith
  have hT : ex^[9] b + 4 ≤ G^[99] b :=
    h_step_hyp_48100.trans ((mono_le_lem_126 b (by norm_num : 10 ≤ 99)).trans (polynomial_rings_le_lem_1198 h.1 99 b))
  calc ex (IsWittSubspaceEqPred164 g n) = ex^[4 + ex^[9] b] b := by
        rw [Function.iterate_add_apply]; rfl
    _ = ex^[ex^[9] b + 4] b := by rw [Nat.add_comm]
    _ ≤ G^[ex^[9] b + 4] b := polynomial_rings_le_lem_1198 h.1 _ _
    _ ≤ G^[G^[99] b] b := mono_le_lem_48 h.1 b hT
    _ ≤ G' b := h.2 b

private theorem core_arithmetic_le_lem_1114 (g r : ℕ) (S₀ : Finset ℕ) (h_eq_hyp_2056 : IsCardLePred18 g S₀) (hr : r ≤ 2 ^ (2 * g)) :
    2 * (Genus.matrixLinearDef_1230 g).card + (2 * g + 3) + r + IsPolynomialRingsEqPred900 g + small g + small g * (1 + ∑ i ∈ S₀, i) ≤
      ex (IsPolynomialRingsEqPred900 g) := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n, n ^ n ≤ ex n := fun n =>
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have ha : 4 * g + 4 ≤ ex g := by have := core_arithmetic_le_lem_5350 g; nlinarith
  have h12 : ex g ≤ ex (ex g) := (core_arithmetic_lt_lem_710 _).le
  have h23 : ex (ex g) ≤ ex (ex (ex g)) := (core_arithmetic_lt_lem_710 _).le
  have complex_analytic_lt_lem_12 : ex (ex (ex g)) ≤ ex (ex (ex (ex g))) := (core_arithmetic_lt_lem_710 _).le
  have h4 : ex (ex (ex (ex g))) ≤ IsPolynomialRingsEqPred900 g :=
    mono_le_lem_126 g ((by norm_num : 4 ≤ 9).trans (abs_le_lem_1504 g 9))
  have hcard : (Genus.matrixLinearDef_1230 g).card = (4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1) := by
    have h1 : ((4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ))).toNat = (4 * g + 2) ^ 2 + 2 * g + 1 := by
      have : (4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ)) = (((4 * g + 2) ^ 2 + 2 * g + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [Genus.matrixLinearDef_1230, Finset.card_product, Finset.card_range, Int.card_Icc, h1]
  have hN : 2 * (Genus.matrixLinearDef_1230 g).card ≤ ex (ex g) := by
    rw [hcard]
    have h5 := mono_le_lem_114 (n := ex g) (by omega)
    have hb : 4 * g + 2 ≤ ex g := by omega
    have hc : 2 * g + 1 ≤ ex g := by omega
    have hb2 : (4 * g + 2) ^ 2 ≤ ex g ^ 2 := Nat.pow_le_pow_left hb 2
    calc 2 * ((4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1)) ≤ 2 * (ex g * (ex g ^ 2 + ex g)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul hb (by omega))
      _ ≤ (ex g + 2) ^ 4 := by nlinarith [Nat.zero_le (ex g ^ 4), Nat.zero_le (ex g ^ 3)]
      _ ≤ ex (ex g) := h5
  have hR : r ≤ ex (ex g) := by
    have e1 : 2 ^ (2 * g) ≤ (2 * g + 2) ^ (2 * g) := Nat.pow_le_pow_left (by omega) _
    have e2 : (2 * g + 2) ^ (2 * g) ≤ (2 * g + 2) ^ (2 * g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have matrix_linear_eq_lem_9940 : ex (2 * g) ≤ ex (ex g) := artin_galois_le_lem_988 (by omega)
    have matrix_linear_eq_lem_662 : ex (2 * g) = (2 * g + 2) ^ (2 * g + 2) := rfl
    omega
  have hW : small g ≤ ex (ex (ex g)) := by
    have h5 : (4 * g + 2) ^ 4 ≤ ex (ex g) :=
      (Nat.pow_le_pow_left (by omega) 4).trans (mono_le_lem_114 (n := ex g) (by omega))
    calc small g ≤ ((4 * g + 2) ^ 4) ^ ((4 * g + 2) ^ 4) := Nat.factorial_le_pow _
      _ ≤ ex ((4 * g + 2) ^ 4) := deriv_coeff_nat_deg_le_lem_6 _
      _ ≤ ex (ex (ex g)) := artin_galois_le_lem_988 h5
  have hE : small g * (1 + ∑ i ∈ S₀, i) ≤ ex (ex (ex (ex g))) := by
    have hs : ∑ i ∈ S₀, i ≤ S₀.card * (2 * g) := by
      simpa using Finset.sum_le_card_nsmul S₀ id (2 * g) fun i hi => (h_eq_hyp_2056.2 i hi).2.le
    rw [h_eq_hyp_2056.1] at hs
    have h1 : 1 + ∑ i ∈ S₀, i ≤ ex (ex (ex g)) := by
      have := core_arithmetic_le_lem_5350 (ex g)
      have : (4 * g + 4 + 2) ^ 2 ≤ (ex g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    calc small g * (1 + ∑ i ∈ S₀, i) ≤ ex (ex (ex g)) * ex (ex (ex g)) := Nat.mul_le_mul hW h1
      _ ≤ (ex (ex (ex g)) + 2) ^ 2 := by nlinarith
      _ ≤ ex (ex (ex (ex g))) := core_arithmetic_le_lem_5350 _
  have core_arithmetic_eq_lem_23628 : 6 * IsPolynomialRingsEqPred900 g ≤ ex (IsPolynomialRingsEqPred900 g) := by have := core_arithmetic_le_lem_5350 (IsPolynomialRingsEqPred900 g); nlinarith
  omega

private theorem card_eq_lem_52 (g n : ℕ) :
    (matrixLinearDef_1230 g n).card = (Genus.matrixLinearDef_1230 g).card + n * (4 * g + 1) := by
  simp [matrixLinearDef_1230, Finset.card_disjSum, Finset.card_product]

private theorem matrix_linear_le_lem_2 {G G' : ℕ → ℕ} (h : CoreArithmeticNs78 1 G G') (g n r : ℕ) (S₀ : Finset ℕ) (hg : 0 < g)
    (h_eq_hyp_2056 : IsCardLePred18 g S₀) (hr : r ≤ 2 ^ (2 * g)) :
    2 * (matrixLinearDef_1230 g n).card + (2 * g + 3) + r + IsWittSubspaceEqPred164 g n + small g + small g * (1 + ∑ i ∈ S₀, i) ≤ G' (g + n) := by
  rw [card_eq_lem_52]
  have h₁ := core_arithmetic_le_lem_1114 g r S₀ h_eq_hyp_2056 hr
  have h₂ : ex (IsPolynomialRingsEqPred900 g) ≤ ex (IsPolynomialRingsEqPred900 (g + n)) := artin_galois_le_lem_988 (mono_le_lem_110 (by omega))
  have h₃ : 2 * (n * (4 * g + 1)) ≤ ex (IsPolynomialRingsEqPred900 (g + n)) := by
    obtain ⟨b, h_step_hyp_16848⟩ : ∃ b, b = g + n := ⟨_, rfl⟩
    rw [← h_step_hyp_16848]
    have hb : (b + 2) ^ 3 ≤ ex b := Nat.pow_le_pow_right (by omega) (by omega)
    have hb' : ex b ≤ IsPolynomialRingsEqPred900 b := mono_le_lem_126 b ((by norm_num : 1 ≤ 9).trans (abs_le_lem_1504 b 9))
    have hn : n ≤ b := by omega
    have hg' : g ≤ b := by omega
    have h_step_hyp_36490 : 2 * (b * (4 * b + 1)) ≤ (b + 2) ^ 3 := by
      rcases Nat.lt_or_ge b 2 with h2 | h2
      · have hb1 : b = 1 := by omega
        subst hb1
        norm_num
      · nlinarith [Nat.mul_le_mul_right (b * b) h2]
    have : 2 * (n * (4 * g + 1)) ≤ (b + 2) ^ 3 := by
      calc 2 * (n * (4 * g + 1)) ≤ 2 * (b * (4 * b + 1)) := by gcongr
        _ ≤ (b + 2) ^ 3 := h_step_hyp_36490
    exact this.trans (hb.trans (hb'.trans (core_arithmetic_lt_lem_710 _).le))
  have h₄ : ex (IsPolynomialRingsEqPred900 (g + n)) ≤ IsWittSubspaceEqPred164 g n := by
    show ex (IsPolynomialRingsEqPred900 (g + n)) ≤ ex (ex (ex (IsPolynomialRingsEqPred900 (g + n))))
    exact (core_arithmetic_lt_lem_710 _).le.trans (core_arithmetic_lt_lem_710 _).le
  have h₅ : 3 * IsWittSubspaceEqPred164 g n ≤ ex (IsWittSubspaceEqPred164 g n) := by have := core_arithmetic_le_lem_5350 (IsWittSubspaceEqPred164 g n); nlinarith
  have h₆ := polynomial_rings_le_lem_790 h g n
  omega

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {s t : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded2 s p) (hst : s ≤ t) :
    Bounded2 t p :=
  ⟨h.1.trans hst, h.2.trans (Nat.pow_le_pow_right (by norm_num) hst)⟩

private theorem polynomial_rings_eq_lem_2344 {R : Type} [CommRing R] {g n : ℕ} (M : SchemesCurvesNs12 R g n) :
    M.map (RingHom.id R) = M := by
  obtain ⟨⟨card_le_of_prime_lem_16, f⟩, val⟩ := M
  simp only [SchemesCurvesNs12.map, CoreArithmeticNs2430.map, RingHom.coe_id, Function.id_comp, SchemesCurvesNs12.mk.injEq, CoreArithmeticNs2430.mk.injEq, true_and,
    and_true]
  funext j
  ext l
  simp

private theorem deriv_sum_eq_of_mvpoly_poly_lem_68 {L σ : Type} [Field L] [Fintype σ] (x y : σ → L) (p : MvPolynomial σ ℤ) :
    aeval (fun k => algebraMap L (DualNumber L) (x k) + DualNumber.eps * algebraMap L (DualNumber L) (y k)) p =
      algebraMap L (DualNumber L) (aeval x p) +
        DualNumber.eps * algebraMap L (DualNumber L) (∑ k, y k * aeval x (pderiv k p)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    have hX : ∑ k, y k * aeval x (pderiv k (X i : MvPolynomial σ ℤ)) = y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [pderiv_X_of_ne (Ne.symm hk)]
      · simp
    have hs : ∑ k, y k * aeval x (pderiv k (p * X i)) =
        aeval x p * y i + x i * ∑ k, y k * aeval x (pderiv k p) := by
      rw [← hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [map_mul, map_mul, aeval_X, aeval_X, hp, hs]
    simp only [map_add, map_mul]
    linear_combination (algebraMap L (DualNumber L) (∑ k, y k * aeval x (pderiv k p)) *
      algebraMap L (DualNumber L) (y i)) * DualNumber.eps_mul_eps (R := L)

private theorem polynomial_rings_eq_lem_4530 {L : Type} [Field L] {a a' c c' : L}
    (h : algebraMap L (DualNumber L) a + DualNumber.eps * algebraMap L (DualNumber L) c =
      algebraMap L (DualNumber L) a' + DualNumber.eps * algebraMap L (DualNumber L) c') : c = c' := by
  have := congrArg TrivSqZeroExt.snd h
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using this

variable {g n N q : ℕ} {S₀ S : Finset ℕ} {co : Fin N → WittSubspaceNs16 n}
  {P : Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ}

private def IsMvpolyPolyPropPred218 (g n : ℕ) (S₀ S : Finset ℕ) (co : Fin N → WittSubspaceNs16 n)
    (P : Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ) : Prop :=
  ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (M : SchemesCurvesNs12 L g n), M.IsForm S₀ →
    ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
      ((∃ D, (M.map ρ).CoreArithmeticNs3540 S b D ∧ D.wittSubspaceDef_20 ∘ co = z) ↔
        ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ M.wittSubspaceDef_20 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
      {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ M.wittSubspaceDef_20 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

private theorem polynomial_rings_iff_lem_292 (hP : IsMvpolyPolyPropPred218 g n S₀ S co P) {L : Type} [Field L] [CharZero L]
    (M : SchemesCurvesNs12 L g n) (hM : M.IsForm S₀) (z : Fin N → L) :
    (∃ w : Fin (2 * g + 3) → L, ∀ i, aeval (Sum.elim (M.wittSubspaceDef_20 ∘ co) (Sum.elim z w)) (P i) = 0) ↔
      ∃ b D, M.CoreArithmeticNs3540 S b D ∧ D.wittSubspaceDef_20 ∘ co = z := by
  have coreArithmeticDef_2274 : ∀ b : Fin (2 * g) → L, (∃ D, M.CoreArithmeticNs3540 S b D ∧ D.wittSubspaceDef_20 ∘ co = z) ↔
      ∃ u : Fin 3 → L, ∀ i, aeval (Sum.elim (M.wittSubspaceDef_20 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0 := fun b => by
    simpa only [polynomial_rings_eq_lem_2344, RingHom.coe_id, Function.id_comp] using (hP L L (RingHom.id L) M hM z b).1
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun h => w (Fin.castAdd 3 h), (coreArithmeticDef_2274 _).2 ⟨fun j => w (Fin.natAdd (2 * g) j), ?_⟩⟩
    rwa [Fin.append_castAdd_natAdd]
  · rintro ⟨b, hb⟩
    obtain ⟨u, hu⟩ := (coreArithmeticDef_2274 b).1 hb
    exact ⟨Fin.append b u, hu⟩

private theorem polynomial_rings_eq_zero_of_deriv_sum_lem (hg : 0 < g) (val_fld_5846 : Genus.WittSubspaceStruct264) (h_step_hyp_57458 : Genus.ArtinGaloisNs68) (hML : WittSubspaceStruct34)
    (hP : IsMvpolyPolyPropPred218 g n S₀ S co P) {L : Type} [Field L] [CharZero L] (M : SchemesCurvesNs12 L g n) (hM : M.IsForm S₀)
    (w : Fin N ⊕ Fin (2 * g + 3) → L) (hw : ∀ i, aeval (Sum.elim (M.wittSubspaceDef_20 ∘ co) w) (P i) = 0)
    (v : Fin N ⊕ Fin (2 * g + 3) → L)
    (core_arithmetic_eq_lem_15176 : ∀ i, ∑ l, v l * aeval (Sum.elim (M.wittSubspaceDef_20 ∘ co) w) (pderiv (Sum.inr l) (P i)) = 0) : v = 0 := by
  classical
  set ρ : L →+* DualNumber L := algebraMap L (DualNumber L) with hρ
  let z : (Fin N ⊕ Fin (2 * g + 3) → L) → Fin N → DualNumber L :=
    fun t p => ρ (w (Sum.inl p)) + DualNumber.eps * ρ (t (Sum.inl p))
  let u : (Fin N ⊕ Fin (2 * g + 3) → L) → Fin (2 * g + 3) → DualNumber L :=
    fun t j => ρ (w (Sum.inr j)) + DualNumber.eps * ρ (t (Sum.inr j))
  have heq : ∀ t : Fin N ⊕ Fin (2 * g + 3) → L,
      (∀ i, ∑ l, t l * aeval (Sum.elim (M.wittSubspaceDef_20 ∘ co) w) (pderiv (Sum.inr l) (P i)) = 0) →
      ∀ i, aeval (Sum.elim (ρ ∘ M.wittSubspaceDef_20 ∘ co) (Sum.elim (z t) (u t))) (P i) = 0 := by
    intro t ht i
    have h := deriv_sum_eq_of_mvpoly_poly_lem_68 (Sum.elim (M.wittSubspaceDef_20 ∘ co) w) (Sum.elim 0 t) (P i)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ht i, hw i,
      map_zero, mul_zero, add_zero] at h
    have matrix_linear_exists_lem_288 : Sum.elim (ρ ∘ M.wittSubspaceDef_20 ∘ co) (Sum.elim (z t) (u t)) = fun k =>
        algebraMap L (DualNumber L) (Sum.elim (M.wittSubspaceDef_20 ∘ co) w k) +
          DualNumber.eps * algebraMap L (DualNumber L) (Sum.elim 0 t k) := by
      funext k
      rcases k with p | p | j <;> simp [z, u, ρ]
    rw [matrix_linear_exists_lem_288]
    exact h
  have h₀ := heq 0 fun i => by simp
  have h₁ := heq v core_arithmetic_eq_lem_15176
  have h_step_hyp_47216 : IsUnit (small g : DualNumber L) := by
    have : (small g : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    simpa using this.isUnit.map ρ
  have h_eq_hyp_9320 := hML L g n M hg hM.2
  have mvpoly_poly_coeff_eq_lem_106 : (M.map ρ).CoreArithmeticModelNs := (h_eq_hyp_9320.2.2.2.2.2.2 (DualNumber L) ρ).1
  have h_exists_hyp_20 : ∀ t, (∀ i, aeval (Sum.elim (ρ ∘ M.wittSubspaceDef_20 ∘ co) (Sum.elim (z t) (u t))) (P i) = 0) →
      ∃ D, (M.map ρ).CoreArithmeticNs3540 S (fun h => u t (Fin.castAdd 3 h)) D ∧ D.wittSubspaceDef_20 ∘ co = z t := fun t ht =>
    (hP L _ ρ M hM (z t) _).1.2 ⟨fun j => u t (Fin.natAdd (2 * g) j), by rwa [Fin.append_castAdd_natAdd]⟩
  obtain ⟨D₀, h_eq_hyp_3386, hz₀⟩ := h_exists_hyp_20 0 h₀
  obtain ⟨D₁, h_le_hyp_11480, hz₁⟩ := h_exists_hyp_20 v h₁
  have hI : (Ideal.span {DualNumber.eps} : Ideal (DualNumber L)) ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
  have hb : (fun h => u v (Fin.castAdd 3 h)) = fun h => u 0 (Fin.castAdd 3 h) :=
    h_step_hyp_57458 (DualNumber L) g (M.map ρ).toCoreArithmeticNs2430 D₁.toCoreArithmeticNs2430 D₀.toCoreArithmeticNs2430 S _ _ _ hg h_step_hyp_47216 mvpoly_poly_coeff_eq_lem_106.1 hI
      (fun h => Ideal.mem_span_singleton.2 (Dvd.intro (ρ (v (Sum.inr (Fin.castAdd 3 h))))
        (by simp only [u, Pi.zero_apply, map_zero, mul_zero, add_zero]; ring)))
      h_le_hyp_11480.1 h_eq_hyp_3386.1
  have h_mem_hyp_2010 : D₁.toCoreArithmeticNs2430 = D₀.toCoreArithmeticNs2430 :=
    ((val_fld_5846 (DualNumber L) g (M.map ρ).toCoreArithmeticNs2430 hg h_step_hyp_47216 mvpoly_poly_coeff_eq_lem_106.1).1 S _ D₀.toCoreArithmeticNs2430 h_eq_hyp_3386.1.1).2.1 D₁.toCoreArithmeticNs2430
      (hb ▸ h_le_hyp_11480.1.1)
  have zmodDef_48 : D₁.val = D₀.val := by
    have h_mem_hyp_764 : (M.map ρ).CoreArithmeticNs3540 S (fun h => u 0 (Fin.castAdd 3 h)) ⟨D₀.toCoreArithmeticNs2430, D₁.val⟩ := by
      rw [← h_mem_hyp_2010, ← hb]; exact h_le_hyp_11480
    exact ((hML (DualNumber L) g n (M.map ρ) hg mvpoly_poly_coeff_eq_lem_106).2.2.2.2.2.1 h_step_hyp_47216 S _ D₀.toCoreArithmeticNs2430 h_eq_hyp_3386.1).unique h_mem_hyp_764 h_eq_hyp_3386
  have hD : D₁ = D₀ := by
    obtain ⟨C₁, v₁⟩ := D₁
    obtain ⟨C₀, v₀⟩ := D₀
    simp only at h_mem_hyp_2010 zmodDef_48
    rw [h_mem_hyp_2010, zmodDef_48]
  have hz : z v = z 0 := by rw [← hz₁, ← hz₀, hD]
  have hw' : Fin.append (fun h => u 0 (Fin.castAdd 3 h)) (fun j => u v (Fin.natAdd (2 * g) j)) = u v := by
    rw [← hb, Fin.append_castAdd_natAdd]
  have hu : (fun j => u v (Fin.natAdd (2 * g) j)) = fun j => u 0 (Fin.natAdd (2 * g) j) :=
    (hP L _ ρ M hM (z 0) (fun h => u 0 (Fin.castAdd 3 h))).2
      (show ∀ i, _ by rw [hw', ← hz]; exact h₁) (show ∀ i, _ by rw [Fin.append_castAdd_natAdd]; exact h₀)
  funext k
  rcases k with p | j
  · exact polynomial_rings_eq_lem_4530 (congrFun hz p)
  · induction j using Fin.addCases with
    | left h => exact polynomial_rings_eq_lem_4530 (congrFun hb h)
    | right j => exact polynomial_rings_eq_lem_4530 (congrFun hu j)

attribute [local irreducible] IsPolynomialRingsEqPred900 small IsWittSubspaceEqPred164

theorem card_eq_lem_224 : IsWittSubspaceEqPred1000 := by
  intro h_step_hyp_24628 hML h_step_hyp_29500 h_le_hyp_12454 h_step_hyp_39002 G G' matrix_eq_zero_lem_168 g n S₀ hg h_eq_hyp_2056
  classical
  let co : Fin (matrixLinearDef_1230 g n).card → WittSubspaceNs16 n := fun p => ((matrixLinearDef_1230 g n).equivFin.symm p).1
  have hinj : Function.Injective co := fun p p' h => (matrixLinearDef_1230 g n).equivFin.symm.injective (Subtype.ext h)
  have hrange : Set.range co = matrixLinearDef_1230 g n := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩; exact ((matrixLinearDef_1230 g n).equivFin.symm p).2
    · intro hx; exact ⟨(matrixLinearDef_1230 g n).equivFin ⟨x, hx⟩, by simp [co]⟩
  let cells : Finset (Finset ℕ) := (Finset.range (2 * g)).powerset.filter (IsCardLePred18 g)
  have hmem : ∀ S, S ∈ cells ↔ IsCardLePred18 g S := fun S => by
    simp only [cells, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    exact fun h i hi => Finset.mem_range.2 (h.2 i hi).2
  let cell : Fin cells.card → Finset ℕ := fun i => (cells.equivFin.symm i).1
  have hcell : ∀ i, IsCardLePred18 g (cell i) := fun i => (hmem _).1 (cells.equivFin.symm i).2
  let base : Fin cells.card := cells.equivFin ⟨S₀, (hmem S₀).2 h_eq_hyp_2056⟩
  have hbase : cell base = S₀ := by simp [cell, base]
  have h_inj_hyp_138 : Function.Injective cell := fun i i' h => cells.equivFin.symm.injective (Subtype.ext h)
  have h_step_hyp_29130 : Set.range cell = {S | IsCardLePred18 g S} := by
    ext S
    constructor
    · rintro ⟨i, rfl⟩; exact hcell i
    · intro hS; exact ⟨cells.equivFin ⟨S, (hmem S).2 hS⟩, by simp [cell]⟩
  have hr : cells.card ≤ 2 ^ (2 * g) := by
    simpa using Finset.card_filter_le (Finset.range (2 * g)).powerset (IsCardLePred18 g)
  obtain ⟨E, h_mem_hyp_680, hE⟩ := h_step_hyp_29500 g n _ S₀ co hg h_eq_hyp_2056 hinj hrange
  choose δ h_le_hyp_232 hδ using fun i => h_le_hyp_12454 g n _ (cell i) co hg (hcell i) hinj hrange
  choose P hPb hP using fun i => h_step_hyp_39002 g n _ S₀ co hg h_eq_hyp_2056 hinj hrange (cell i) (hcell i)
  let Q : System := ⟨(matrixLinearDef_1230 g n).card, 2 * g + 3, cells.card, IsWittSubspaceEqPred164 g n, fun p => (co p).mvpolyPolyIdealDef, small g,
    small g * (1 + ∑ i ∈ S₀, i), Finset.univ.filter fun p => co p ∈ matrixLinearDef_1268 g n, base, E, P, δ⟩
  have hsize := matrix_linear_le_lem_2 matrix_eq_zero_lem_168 g n cells.card S₀ hg h_eq_hyp_2056 hr
  have h_step_hyp_38204 : IsWittSubspaceEqPred164 g n ≤ G' (g + n) := by omega
  refine ⟨Q, co, cell, ⟨⟨hrange, fun p => rfl, fun p => by simp [Q]⟩, ⟨rfl, rfl⟩, ⟨hbase, h_inj_hyp_138, h_step_hyp_29130⟩,
    hE, fun L _ _ M hM z => polynomial_rings_iff_lem_292 (hP z.1) M hM z.2,
    fun L _ _ M S b hM hb v core_arithmetic_eq_lem_15176 =>
      polynomial_rings_eq_zero_of_deriv_sum_lem hg h_step_hyp_24628.cells.val_fld_4310 h_step_hyp_24628.cells.core_arithmetic_eq_lem_5498 hML (hP S) M hM b hb v core_arithmetic_eq_lem_15176,
    fun R _ D S => hδ S R D⟩, ?_, fun i => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 (h_mem_hyp_680 i) h_step_hyp_38204, fun S =>
      ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 (hPb S i) h_step_hyp_38204, witt_subspace_prop_of_mvpoly_poly_lem_190 (h_le_hyp_232 S i) h_step_hyp_38204⟩⟩⟩
  show 2 * (matrixLinearDef_1230 g n).card + (2 * g + 3) + cells.card + IsWittSubspaceEqPred164 g n + small g + small g * (1 + ∑ i ∈ S₀, i) ≤
    G' (g + n)
  exact hsize

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
