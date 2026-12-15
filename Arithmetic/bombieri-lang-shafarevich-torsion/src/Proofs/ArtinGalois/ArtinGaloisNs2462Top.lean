import Proofs.MatrixLinear.MatrixLinearNs2160ArtinGaloisNs1316
import Proofs.ArtinGalois.ArtinGaloisNs1668PrimeIff40
import Proofs.PolynomialRings.ArtinGaloisNs2428PolynomialRingsLe
set_option autoImplicit false

namespace MatrixLinearNs2160.ArtinGaloisNs2462
open MvPolynomial IntermediateField ArtinGaloisNs3042 ArtinGaloisNs3042.ArtinGaloisNs1668
noncomputable section
variable {k L L' ι ι' : Type} [Field k] [Field L] [Field L'] [Algebra k L] {x : ι → L}

def Top (k : Type) [Field k] [Algebra k L] (x : ι → L) : Prop :=
  ∀ b : L, ∃ G H : MvPolynomial ι k, aeval x H ≠ 0 ∧ b = aeval x G / aeval x H

theorem Top.lift (h : Top k x) (g : MvPolynomial ι k →+* L') (hg : ∀ P, g P = 0 ↔ aeval x P = 0) :
    ∃ ψ : L →+* L', ∀ P, ψ (aeval x P) = g P := by
  have inj : ∀ {K : Type} [Field K] (g : MvPolynomial ι k →+* K) (hg : ∀ P, g P = 0 ↔ aeval x P = 0),
      Function.Injective (Ideal.Quotient.lift (polyIdealPrimeDef k x) g fun P h => (hg P).2 h) := fun g hg =>
    (injective_iff_map_eq_zero _).2 fun P hP => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective P
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hg P).1 hP)
  haveI : (polyIdealPrimeDef k x).IsPrime := RingHom.ker_isPrime _
  letI : Algebra (MvPolynomial ι k ⧸ polyIdealPrimeDef k x) L :=
    (Ideal.Quotient.lift (polyIdealPrimeDef k x) (aeval x : MvPolynomial ι k →ₐ[k] L).toRingHom fun _ h => h).toAlgebra
  haveI : FaithfulSMul (MvPolynomial ι k ⧸ polyIdealPrimeDef k x) L :=
    (faithfulSMul_iff_algebraMap_injective _ L).2 (inj (aeval x : MvPolynomial ι k →ₐ[k] L).toRingHom fun _ => Iff.rfl)
  haveI : IsFractionRing (MvPolynomial ι k ⧸ polyIdealPrimeDef k x) L := IsFractionRing.of_field _ L fun b => by
    obtain ⟨G, H, -, rfl⟩ := h b
    exact ⟨Ideal.Quotient.mk _ G, Ideal.Quotient.mk _ H, rfl⟩
  exact ⟨IsFractionRing.lift (inj g hg), fun P => IsFractionRing.lift_algebraMap (inj g hg) (Ideal.Quotient.mk _ P)⟩

theorem Top.artin_galois_eq_lem_8908 [Algebra k L'] (h : Top k x) {y : ι → L'} (hy : polyIdealPrimeDef k y = polyIdealPrimeDef k x) :
    ∃ ψ : L →ₐ[k] L', ∀ i, ψ (x i) = y i := by
  obtain ⟨ψ, hψ⟩ := h.lift (aeval y : MvPolynomial ι k →ₐ[k] L').toRingHom fun P => by
    show P ∈ polyIdealPrimeDef k y ↔ P ∈ polyIdealPrimeDef k x
    rw [hy]
  exact ⟨⟨ψ, fun c => by simpa using hψ (C c)⟩, fun i => by simpa using hψ (X i)⟩

def up (k : Type) [Field k] [Algebra k L] (x : ι → L) : ι → adjoin k (Set.range x) :=
  fun i => ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩
theorem artin_galois_eq_of_mvpoly_poly_lem_340 (P : MvPolynomial ι k) : (adjoin k (Set.range x)).val (aeval (up k x) P) = aeval x P := by
  rw [comp_aeval_apply]; rfl
theorem ideal_eq_lem_316 : polyIdealPrimeDef k (up k x) = polyIdealPrimeDef k x := Ideal.ext fun P => by
  rw [prime_iff_lem_40, prime_iff_lem_40, ← artin_galois_eq_of_mvpoly_poly_lem_340 (x := x), map_eq_zero (adjoin k (Set.range x)).val]
theorem artin_galois_eq_lem_4580 : Top k (up k x) := fun b => by
  obtain ⟨G, H, h⟩ := (mem_adjoin_range_iff k x b.1).1 b.2
  by_cases h0 : aeval x H = 0
  · refine ⟨0, 1, by simp, Subtype.ext ?_⟩
    rw [h, h0]; simp
  · refine ⟨G, H, fun e => h0 (by rw [← artin_galois_eq_of_mvpoly_poly_lem_340, e, map_zero]), (adjoin k (Set.range x)).val.toRingHom.injective ?_⟩
    show _ = (adjoin k (Set.range x)).val _
    rw [map_div₀, artin_galois_eq_of_mvpoly_poly_lem_340, artin_galois_eq_of_mvpoly_poly_lem_340]; exact h

def convex_measure_eq_lem_4730 (x : ι → L) (P : MvPolynomial ι k) : Polynomial L := aeval (fun i => Polynomial.C (x i) * Polynomial.X) P
theorem mvpoly_poly_coeff_eq_lem_28 (P : MvPolynomial ι k) (c : L) : (convex_measure_eq_lem_4730 x P).eval c = aeval (fun i => c * x i) P := by
  unfold convex_measure_eq_lem_4730
  induction P using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, Polynomial.eval_mul, hp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_comm c]
theorem mvpoly_poly_coeff_mem_lem_20 (P : MvPolynomial ι k) (m : ℕ) : (convex_measure_eq_lem_4730 x P).coeff m = aeval x (homogeneousComponent m P) :=
  poly_coeff_eq_of_mvpoly_lem_20 x P m
theorem poly_eq_of_mvpoly_lem_94 {S : Set L} (hS : S.Infinite) {G H : MvPolynomial ι k} {β : L}
    (h : ∀ c ∈ S, aeval (fun i => c * x i) G = β * aeval (fun i => c * x i) H) : convex_measure_eq_lem_4730 x G = Polynomial.C β * convex_measure_eq_lem_4730 x H :=
  Polynomial.eq_of_infinite_eval_eq _ _ (hS.mono fun c hc => by
    show _ = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, mvpoly_poly_coeff_eq_lem_28, mvpoly_poly_coeff_eq_lem_28, h c hc])

theorem Top.tensorLiouvilleDef_6 (h : Top k x) (hh : Hom (polyIdealPrimeDef k x)) {c : k} (hc : c ≠ 0) :
    ∃ s : L →ₐ[k] L, ∀ i, s (x i) = algebraMap k L c * x i :=
  h.artin_galois_eq_lem_8908 (le_antisymm (fun P hP => by
    have h1 : aeval x (bind₁ (fun i => C c * X i) P) = 0 := by rw [aeval_bind₁]; simpa using prime_iff_lem_40.1 hP
    have h2 := prime_iff_lem_40.1 (artin_galois_le_of_mvpoly_poly_lem_74 hh (fun _ _ h _ => h) (algebraMap _ L c)⁻¹ h1)
    rw [aeval_bind₁] at h2
    simpa [hc, prime_iff_lem_40] using h2) (artin_galois_le_of_mvpoly_poly_lem_74 hh (fun _ _ h _ => h) _))

theorem convex_measure_eq_lem_3074 (f g : L →+* L') (h1 : ∀ c, f (algebraMap k L c) = g (algebraMap k L c))
    (h2 : ∀ i j, f (x i / x j) = g (x i / x j)) : ∀ b ∈ adjoin k (linear_recurrence_le_lem x), f b = g b := fun _ hb =>
  (adjoin_le_iff.2 (by rintro _ ⟨i, j, rfl⟩; exact h2 i j) :
    adjoin k (linear_recurrence_le_lem x) ≤ (f.eqLocusField g).toIntermediateField h1) hb

theorem artin_galois_mem_lem_638 (s : L →ₐ[k] L) {c : L} (hc : c ≠ 0) (hs : ∀ i, s (x i) = c * x i) : ∀ b ∈ adjoin k (linear_recurrence_le_lem x), s b = b :=
  convex_measure_eq_lem_3074 s.toRingHom (RingHom.id L) s.commutes fun i j => by
    show s _ = x i / x j
    rw [map_div₀, hs, hs, mul_div_mul_left _ _ hc]

def deriv_norm_integral_le_lem_2 (k : Type) [Field k] [Algebra k L] (x : ι → L) (l : ι) : ι → adjoin k (linear_recurrence_le_lem x) :=
  fun i => ⟨x i / x l, subset_adjoin _ _ ⟨i, l, rfl⟩⟩
theorem artin_galois_ne_zero_lem_164 {l : ι} (hl : x l ≠ 0) : (fun i => x l * (adjoin k (linear_recurrence_le_lem x)).val (deriv_norm_integral_le_lem_2 k x l i)) = x :=
  funext fun _ => mul_div_cancel₀ _ hl

theorem Top.submodule_mem_lem_6 [CharZero k] (h : Top k x) (hh : Hom (polyIdealPrimeDef k x)) {l : ι} (hl : x l ≠ 0) {b : L}
    (hb : IsIntegral (adjoin k (linear_recurrence_le_lem x)) b) : b ∈ adjoin k (linear_recurrence_le_lem x) := by
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  choose s hs using fun n : ℕ => h.tensorLiouvilleDef_6 hh (c := ((n + 1 : ℕ) : k)) (Nat.cast_ne_zero.2 n.succ_ne_zero)
  simp only [map_natCast] at hs
  obtain ⟨p, hm, hp⟩ := hb
  have h1 : ∀ n, s n b ∈ p.rootSet L := fun n => by
    rw [hm.mem_rootSet, Polynomial.aeval_def]
    have := congrArg (s n).toRingHom hp
    rwa [Polynomial.hom_eval₂, map_zero, show (s n).toRingHom.comp (algebraMap (adjoin k (linear_recurrence_le_lem x)) L) = algebraMap _ L from
      RingHom.ext fun a => artin_galois_mem_lem_638 (s n) (Nat.cast_ne_zero.2 n.succ_ne_zero) (hs n) _ a.2] at this
  obtain ⟨β, hβ⟩ := Finite.exists_infinite_fiber fun n : ℕ => (⟨s n b, h1 n⟩ : p.rootSet L)
  obtain ⟨G, H, hH, e⟩ := h b
  have h2 : convex_measure_eq_lem_4730 x G = Polynomial.C β.1 * convex_measure_eq_lem_4730 x H := poly_eq_of_mvpoly_lem_94 ((Set.infinite_coe_iff.1 hβ).image
    (f := fun n : ℕ => ((n + 1 : ℕ) : L)) (Nat.cast_injective.comp Nat.succ_injective).injOn) (by
      rintro _ ⟨n, hn, rfl⟩
      have h3 : s n b = β.1 := congrArg Subtype.val hn
      rw [← funext (hs n), ← comp_aeval_apply, ← comp_aeval_apply, ← h3, e, ← map_mul, div_mul_cancel₀ _ hH])
  have h3 : b = β.1 := by
    have := congrArg (Polynomial.eval 1) h2
    simp only [Polynomial.eval_mul, Polynomial.eval_C, mvpoly_poly_coeff_eq_lem_28, one_mul] at this
    rw [e, this, mul_div_cancel_right₀ _ hH]
  obtain ⟨m, hm⟩ : ∃ m, (convex_measure_eq_lem_4730 x H).coeff m ≠ 0 := by_contra fun hn => hH (by
    have : convex_measure_eq_lem_4730 x H = 0 := Polynomial.ext fun m => by_contra fun e => hn ⟨m, e⟩
    simpa [mvpoly_poly_coeff_eq_lem_28] using congrArg (Polynomial.eval 1) this)
  have h4 := congrArg (·.coeff m) h2
  have h5 : ∀ P : MvPolynomial ι k, (convex_measure_eq_lem_4730 x P).coeff m =
      x l ^ m * (adjoin k (linear_recurrence_le_lem x)).val (aeval (deriv_norm_integral_le_lem_2 k x l) (homogeneousComponent m P)) := fun P => by
    rw [mvpoly_poly_coeff_mem_lem_20, comp_aeval_apply, ← artin_galois_eq_of_mvpoly_poly_lem (homogeneousComponent_isHomogeneous m P), artin_galois_ne_zero_lem_164 hl]
  simp only [Polynomial.coeff_C_mul] at h4
  rw [h3, (eq_div_iff hm).2 h4.symm, h5, h5, mul_div_mul_left _ _ (pow_ne_zero _ hl)]
  exact div_mem (Subtype.property _) (Subtype.property _)

section
variable [Fintype ι] {j : ℕ} {s : L}
theorem val_exists_lem_148 (hx : x ≠ 0) (h : s ∈ B k x j) (O : ValuationSubring L) (hO : Over k O) :
    ∃ l, O.valuation s ≤ O.valuation (x l ^ j) := by
  obtain ⟨l, -, hl⟩ := val_exists_lem_2 O hx
  exact ⟨l, by rw [map_pow, ← hl]; exact h O hO⟩
theorem artin_galois_mem_lem_608 [Algebra k L'] (f : L →+* L') (hf : ∀ c : k, ∃ c' : k, f (algebraMap k L c) = algebraMap k L' c') (hx : x ≠ 0)
    (h : s ∈ B k x j) : f s ∈ B k (fun i => f (x i)) j := fun O hO => by
  obtain ⟨l, hl⟩ := val_exists_lem_148 hx h (O.comap f) fun c => by
    obtain ⟨c', e⟩ := hf c
    show f _ ∈ O
    rw [e]; exact hO c'
  rw [ArtinGaloisNs2586.val_iff_lem_42, map_pow f] at hl
  exact hl.trans (artin_galois_ne_zero_lem_650 (a := fun i => f (x i)) l j O hO)
theorem artin_galois_mem_lem_262 [Algebra k L'] (f : L →ₐ[k] L') (hx : x ≠ 0) (h : f s ∈ B k (fun i => f (x i)) j) : s ∈ B k x j :=
  fun O hO => by
  obtain ⟨O', rfl⟩ := MatrixLinearSysNs.prime_spectrum_ideal_prop_lem f.toRingHom O
  obtain ⟨l, hl⟩ := val_exists_lem_148 (fun e => hx (funext fun i => (map_eq_zero f).1 (congrFun e i))) h O' fun c =>
    f.commutes c ▸ (show f _ ∈ O' from hO c)
  rw [← map_pow f] at hl
  exact ((ArtinGaloisNs2586.val_iff_lem_42 f.toRingHom _ _ _).2 hl).trans (artin_galois_ne_zero_lem_650 l j _ hO)
theorem artin_galois_iff_lem_744 {c : L} (hc : c ≠ 0) : c ^ j * s ∈ B k (fun i => c * x i) j ↔ s ∈ B k x j :=
  forall₂_congr fun O _ => by
    rw [val_eq_lem_184, map_mul, map_pow, mul_pow, mul_le_mul_iff_right₀ (pow_pos ((Valuation.pos_iff _).2 hc) _)]
theorem artin_galois_le_lem_1912 [Fintype ι'] {w : ι' → L} {r : ℕ} (h : ∀ i, w i ∈ B k x r) : B k w j ≤ B k x (r * j) := fun _ hs O hO =>
  (hs O hO).trans (by rw [pow_mul]; exact pow_le_pow_left' (Finset.sup_le fun i _ => h i O hO) j)
theorem val_iff_lem_304 (h : s ∈ B k x j) : IsIntegral (Algebra.adjoin k (Set.range x)) s := artin_galois_prop_lem_658 _ fun O hO h' =>
  (O.valuation_le_one_iff _).1 ((h O hO).trans (pow_le_one' (Finset.sup_le fun i _ =>
    (O.valuation_le_one_iff _).2 (h' _ (Algebra.subset_adjoin ⟨i, rfl⟩))) j))

variable [CharZero k] (h : Top k x) (hh : Hom (polyIdealPrimeDef k x)) {l : ι} (hl : x l ≠ 0)
include h hh hl
theorem Top.cone_2 : s ∈ B k x j ↔ ∃ a ∈ B k (deriv_norm_integral_le_lem_2 k x l) j, s = x l ^ j * (adjoin k (linear_recurrence_le_lem x)).val a := by
  have h0 : deriv_norm_integral_le_lem_2 k x l ≠ 0 := Function.ne_iff.2 ⟨l, fun h => div_ne_zero hl hl (congrArg Subtype.val h)⟩
  constructor
  · intro hs
    obtain ⟨a, rfl⟩ : ∃ a, s = x l ^ j * a := ⟨s / x l ^ j, (mul_div_cancel₀ _ (pow_ne_zero _ hl)).symm⟩
    have h1 := (artin_galois_iff_lem_744 hl).1 ((artin_galois_ne_zero_lem_164 (k := k) hl).symm ▸ hs :
      x l ^ j * a ∈ B k (fun i => x l * (adjoin k (linear_recurrence_le_lem x)).val (deriv_norm_integral_le_lem_2 k x l i)) j)
    have h2 : Algebra.adjoin k (Set.range fun i => (adjoin k (linear_recurrence_le_lem x)).val (deriv_norm_integral_le_lem_2 k x l i)) ≤ (adjoin k (linear_recurrence_le_lem x)).toSubalgebra :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact (deriv_norm_integral_le_lem_2 k x l i).2)
    exact ⟨⟨a, h.submodule_mem_lem_6 hh hl ((val_iff_lem_304 h1).map_of_comp_eq (Subalgebra.inclusion h2).toRingHom (RingHom.id L) rfl)⟩,
      artin_galois_mem_lem_262 (adjoin k (linear_recurrence_le_lem x)).val h0 h1, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    have := (artin_galois_iff_lem_744 hl).2 (artin_galois_mem_lem_608 (k := k) (adjoin k (linear_recurrence_le_lem x)).val.toRingHom (fun c => ⟨c, rfl⟩) h0 ha)
    rwa [show (fun i => x l * (adjoin k (linear_recurrence_le_lem x)).val.toRingHom (deriv_norm_integral_le_lem_2 k x l i)) = x from artin_galois_ne_zero_lem_164 hl] at this
theorem Top.artin_galois_eq_lem_2394 (f : L →ₐ[k] L) {c : L} (hc : c ≠ 0) (hf : ∀ i, f (x i) = c * x i) (hs : s ∈ B k x j) :
    f s = c ^ j * s := by
  obtain ⟨a, -, rfl⟩ := (h.cone_2 hh hl).1 hs
  rw [map_mul, map_pow, hf, show f ((adjoin k (linear_recurrence_le_lem x)).val a) = _ from artin_galois_mem_lem_638 f hc hf _ a.2, mul_pow, mul_assoc]
theorem Top.artin_galois_mem_lem_798 {s' : L} (hs : s ∈ B k x j) (hs' : s' ∈ B k x j) : s / s' ∈ adjoin k (linear_recurrence_le_lem x) := by
  obtain ⟨a, -, rfl⟩ := (h.cone_2 hh hl).1 hs
  obtain ⟨a', -, rfl⟩ := (h.cone_2 hh hl).1 hs'
  rw [mul_div_mul_left _ _ (pow_ne_zero _ hl)]
  exact div_mem a.2 a'.2
theorem Top.gen : ∃ r₀, ∀ j, (B k x j).FG ∧ (r₀ ≤ j → ∀ n, B k x (j + n) ≤ B k x n * B k x j) := by
  have h0 : deriv_norm_integral_le_lem_2 k x l ≠ 0 := Function.ne_iff.2 ⟨l, fun h => div_ne_zero hl hl (congrArg Subtype.val h)⟩
  have h4 : adjoin k (linear_recurrence_le_lem (deriv_norm_integral_le_lem_2 k x l)) = ⊤ := by
    refine lift_injective (adjoin k (linear_recurrence_le_lem x)) (le_antisymm ((lift_le _).trans (lift_top k _).ge) ?_)
    rw [lift_top, lift_adjoin]
    refine adjoin.mono _ _ _ ?_
    rintro _ ⟨i, j, rfl⟩
    exact ⟨deriv_norm_integral_le_lem_2 k x l i / deriv_norm_integral_le_lem_2 k x l j, ⟨i, j, rfl⟩, div_div_div_cancel_right₀ hl _ _⟩
  haveI : FiniteDimensional (adjoin k (linear_recurrence_le_lem (deriv_norm_integral_le_lem_2 k x l))) (adjoin k (linear_recurrence_le_lem x)) := Module.Finite.of_surjective (Algebra.linearMap _ _)
    fun b => ⟨⟨b, h4.ge trivial⟩, rfl⟩
  obtain ⟨r, hr⟩ := ArtinGaloisNs1668.gen (k := k) h0
  have h1 : ∀ j, r ≤ j → B k x (j + 1) ≤ B k x 1 * B k x j := fun j hj s hs => by
    obtain ⟨a, ha, rfl⟩ := (h.cone_2 hh hl).1 hs
    refine Submodule.mul_induction_on (C := fun a => x l ^ (j + 1) * (adjoin k (linear_recurrence_le_lem x)).val a ∈ B k x 1 * B k x j)
      ((hr j).2 hj ha) (fun m hm n hn => ?_) fun m n hm hn => ?_
    · convert Submodule.mul_mem_mul ((h.cone_2 hh hl).2 ⟨m, submodule_le_lem_14 hm, rfl⟩) ((h.cone_2 hh hl).2 ⟨n, hn, rfl⟩) using 1
      rw [map_mul]; ring
    · rw [map_add, mul_add]; exact add_mem hm hn
  refine ⟨r, fun j => ⟨?_, fun hj n => ?_⟩⟩
  · convert (hr j).1.map (LinearMap.mulLeft k (x l ^ j) ∘ₗ (adjoin k (linear_recurrence_le_lem x)).val.toLinearMap)
    ext s
    rw [h.cone_2 hh hl]
    exact exists_congr fun a => and_congr_right fun _ => eq_comm
  · induction n with
    | zero => exact fun s hs => one_mul s ▸ Submodule.mul_mem_mul (fun O _ => by simp) hs
    | succ n ih =>
      refine (h1 (j + n) (hj.trans (Nat.le_add_right _ _))).trans ((mul_le_mul' le_rfl ih).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul' (Submodule.mul_le.2 fun a ha b hb => add_comm 1 n ▸ submodule_le_lem_228 ha hb) le_rfl
end

end
end MatrixLinearNs2160.ArtinGaloisNs2462
