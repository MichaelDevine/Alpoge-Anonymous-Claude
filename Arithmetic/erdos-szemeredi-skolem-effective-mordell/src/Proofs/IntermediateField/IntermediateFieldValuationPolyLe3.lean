module
public import Proofs.IntermediateField.IntermediateFieldValuationMvpolyIff
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.GroupTheory.Archimedean

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs930
open Polynomial IsLocalRing
open scoped NNReal

variable (s : aux_sym_3292)

theorem aux_sym_10893 (n : ℕ) : s.v (n : aux_sym_7787) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact Valuation.map_add_le _ ih (by simp)

theorem aux_eq_lem_152 {m : ℕ} (h : Nat.Coprime m s.p) : s.v (m : aux_sym_7787) = 1 := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 h
  refine le_antisymm (aux_sym_10893 s m) (not_lt.1 fun hlt => ?_)
  have h1 : (a : aux_sym_7787) * m + (b : aux_sym_7787) * s.p = 1 := by exact_mod_cast hab
  have hint : ∀ z : ℤ, s.v (z : aux_sym_7787) ≤ 1 := fun z => by
    rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩ <;> simp [aux_sym_10893]
  have h2 : s.v ((a : aux_sym_7787) * m + (b : aux_sym_7787) * s.p) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (hint a) (by simp) hlt
    · rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (hint b) (by simp) s.lt
  rw [h1, map_one] at h2
  exact lt_irrefl _ h2

theorem aux_ne_zero_lem_696 : s.v (s.p : aux_sym_7787) ≠ 0 :=
  (Valuation.ne_zero_iff _).2 (by exact_mod_cast s.prime.ne_zero)

theorem aux_eq_lem_13358 {n : ℕ} (hn : n ≠ 0) : ∃ e : ℕ, s.v (n : aux_sym_7787) = s.v s.p ^ e := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn s.p s.prime.one_lt.ne'
  refine ⟨e, ?_⟩
  rw [Nat.cast_mul, map_mul, Nat.cast_pow, map_pow,
    aux_eq_lem_152 s ((s.prime.coprime_iff_not_dvd).2 hm).symm, mul_one]

theorem aux_eq_lem_3537 {q : ℚ} (hq : q ≠ 0) : ∃ e : ℤ, s.v (q : aux_sym_7787) = s.v s.p ^ e := by
  have aux_sym_6589 : ∀ n : ℤ, s.v (n : aux_sym_7787) = s.v (n.natAbs : aux_sym_7787) := fun n => by
    rcases Int.natAbs_eq n with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  obtain ⟨e₁, h₁⟩ := aux_eq_lem_13358 s (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hq))
  obtain ⟨e₂, h₂⟩ := aux_eq_lem_13358 s q.den_nz
  refine ⟨e₁ - e₂, ?_⟩
  rw [Rat.cast_def, map_div₀, aux_sym_6589, h₁, h₂, zpow_sub₀ (aux_ne_zero_lem_696 s), zpow_natCast, zpow_natCast]

theorem aux_lem_5438 {n : ℕ} (a : ℕ → aux_sym_7787) (hsum : ∑ i ∈ Finset.range n, a i = 0) (i₀ : ℕ)
    (hi₀ : i₀ ∈ Finset.range n) (hmax : ∀ i ∈ Finset.range n, s.v (a i) ≤ s.v (a i₀)) (h0 : a i₀ ≠ 0) :
    ∃ j ∈ Finset.range n, j ≠ i₀ ∧ s.v (a j) = s.v (a i₀) := by
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  have hlt : s.v (∑ i ∈ (Finset.range n).erase i₀, a i) < s.v (a i₀) :=
    Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).2 h0) fun i hi =>
      lt_of_le_of_ne (hmax i (Finset.mem_of_mem_erase hi)) (aux_sym_8036 i (Finset.mem_of_mem_erase hi)
        (Finset.ne_of_mem_erase hi))
  rw [← Finset.add_sum_erase _ _ hi₀] at hsum
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

theorem aux_eq_lem_7863 {x : aux_sym_7787} (hx : x ≠ 0) {i j : ℕ} (hij : i < j) {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0)
    (h : s.v (q : aux_sym_7787) * s.v x ^ i = s.v (r : aux_sym_7787) * s.v x ^ j) :
    ∃ m : ℤ, s.v x ^ (j - i) = s.v s.p ^ m := by
  obtain ⟨eq, hq'⟩ := aux_eq_lem_3537 s hq
  obtain ⟨aux_sym_5656, hr'⟩ := aux_eq_lem_3537 s hr
  have hxv : s.v x ^ i ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hx)
  have hrv : s.v (r : aux_sym_7787) ≠ 0 := (Valuation.ne_zero_iff _).2 (by exact_mod_cast hr)
  have h2 : s.v (q : aux_sym_7787) * s.v x ^ i = (s.v (r : aux_sym_7787) * s.v x ^ (j - i)) * s.v x ^ i := by
    rw [h, mul_assoc, ← pow_add, Nat.sub_add_cancel hij.le]
  have h3 := mul_right_cancel₀ hxv h2
  refine ⟨eq - aux_sym_5656, ?_⟩
  rw [zpow_sub₀ (aux_ne_zero_lem_696 s), ← hq', ← hr', eq_div_iff hrv, h3, mul_comm]

theorem aux_le_lem_9800 (x : aux_sym_7787) (hx : x ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ (minpoly ℚ x).natDegree ∧ ∃ m : ℤ, s.v x ^ k = s.v s.p ^ m := by
  classical
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let d := (minpoly ℚ x).natDegree
  let a : ℕ → aux_sym_7787 := fun i => algebraMap ℚ aux_sym_7787 ((minpoly ℚ x).coeff i) * x ^ i
  have hsum : ∑ i ∈ Finset.range (d + 1), a i = 0 := by
    rw [← minpoly.aeval ℚ x, aeval_eq_sum_range]
    simp [a, d, Algebra.smul_def]
  obtain ⟨i₀, hi₀, hmax⟩ :=
    (Finset.range (d + 1)).exists_max_image (fun i => s.v (a i)) ⟨d, Finset.self_mem_range_succ d⟩
  have hd : a d ≠ 0 := by
    simp only [a, d, (minpoly.monic hint).coeff_natDegree, map_one, one_mul]
    exact pow_ne_zero _ hx
  have h0 : a i₀ ≠ 0 := fun h => by
    have := hmax d (Finset.self_mem_range_succ d)
    rw [h, map_zero] at this
    exact hd ((Valuation.zero_iff s.v).1 (nonpos_iff_eq_zero.1 this))
  obtain ⟨j, hj, hji, aux_sym_6589⟩ := aux_lem_5438 s a hsum i₀ hi₀ hmax h0
  have hcoeff : ∀ i, a i ≠ 0 → (minpoly ℚ x).coeff i ≠ 0 := fun i hi h => hi (by simp [a, h])
  have hj0 : a j ≠ 0 := fun h => h0 ((Valuation.zero_iff s.v).1 (by rw [← aux_sym_6589, h, map_zero]))
  have aux_sym_1515 : ∀ i, s.v (a i) = s.v (((minpoly ℚ x).coeff i : ℚ) : aux_sym_7787) * s.v x ^ i := fun i => by
    simp [a, map_mul, map_pow]
  have h_step_51491 : i₀ ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi₀)
  have h_step_4516 : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rcases lt_or_gt_of_ne hji with h | h
  · obtain ⟨m, hm⟩ := aux_eq_lem_7863 s hx h (hcoeff j hj0) (hcoeff i₀ h0) (by rw [← aux_sym_1515, ← aux_sym_1515, aux_sym_6589])
    exact ⟨i₀ - j, by omega, by omega, m, hm⟩
  · obtain ⟨m, hm⟩ := aux_eq_lem_7863 s hx h (hcoeff i₀ h0) (hcoeff j hj0) (by rw [← aux_sym_1515, ← aux_sym_1515, aux_sym_6589])
    exact ⟨j - i₀, by omega, by omega, m, hm⟩

theorem aux_lem_176 (S : Finset aux_sym_7787) : ∃ (K : Subfield aux_sym_7787) (π : aux_sym_7787), (S : Set aux_sym_7787) ⊆ K ∧ π ∈ K ∧
    π ≠ 0 ∧ s.v π < 1 ∧ ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, s.v x = s.v π ^ n := by
  classical
  let L := IntermediateField.adjoin ℚ (S : Set aux_sym_7787)
  haveI : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let N := (Module.finrank ℚ L).factorial
  have hN : 0 < N := Nat.factorial_pos _
  have aux_sym_5406 : ∀ x ∈ L, x ≠ 0 → ∃ m : ℤ, s.v x ^ N = s.v s.p ^ m := by
    intro x hxL hx
    obtain ⟨k, hk, aux_sym_5302, m, hm⟩ := aux_le_lem_9800 s x hx
    have h_step_22207 : k ≤ Module.finrank ℚ L := by
      refine aux_sym_5302.trans ?_
      rw [← IntermediateField.minpoly_eq (⟨x, hxL⟩ : L)]
      exact minpoly.natDegree_le _
    obtain ⟨t, ht⟩ := Nat.dvd_factorial hk h_step_22207
    refine ⟨m * t, ?_⟩
    rw [show N = k * t from ht, pow_mul, hm, ← zpow_natCast, ← zpow_mul]
  let Λ : AddSubgroup ℤ :=
    { carrier := {m | ∃ x ∈ L, x ≠ 0 ∧ s.v x ^ N = s.v s.p ^ m}
      add_mem' := by
        rintro a b ⟨x, hxL, hx, hxa⟩ ⟨y, hyL, hy, hyb⟩
        exact ⟨x * y, mul_mem hxL hyL, mul_ne_zero hx hy,
          by rw [map_mul, mul_pow, hxa, hyb, zpow_add₀ (aux_ne_zero_lem_696 s)]⟩
      zero_mem' := ⟨1, one_mem _, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro a ⟨x, hxL, hx, hxa⟩
        exact ⟨x⁻¹, inv_mem hxL, inv_ne_zero hx, by rw [map_inv₀, inv_pow, hxa, zpow_neg]⟩ }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic Λ
  have h_step_12207 : (N : ℤ) ∈ Λ := ⟨s.p, natCast_mem L s.p, by exact_mod_cast s.prime.ne_zero, by simp⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [ha, AddSubgroup.mem_closure_singleton] at h_step_12207
    obtain ⟨n, hn⟩ := h_step_12207
    simp at hn
    omega
  have hm₀ : (a.natAbs : ℤ) ∈ Λ := by
    rw [ha]
    rcases Int.natAbs_eq a with h | h
    · rw [← h]
      exact AddSubgroup.subset_closure rfl
    · rw [show (a.natAbs : ℤ) = -a by omega]
      exact neg_mem (AddSubgroup.subset_closure rfl)
  obtain ⟨π, h_step_10879, aux_sym_5293, hπ⟩ := hm₀
  have key : ∀ (x : aux_sym_7787) (n : ℤ), s.v x ^ N = s.v s.p ^ (n * a.natAbs) → s.v x = s.v π ^ n :=
    fun x n h => by
      have e : (s.v π ^ n) ^ N = s.v s.p ^ (n * a.natAbs) := by
        rw [← zpow_natCast (s.v π ^ n), ← zpow_mul, mul_comm n (N : ℤ), zpow_mul (s.v π) (N : ℤ) n,
          zpow_natCast (s.v π) N, hπ, ← zpow_mul (s.v s.p) (a.natAbs : ℤ) n]
        congr 1
        ring
      exact (pow_left_inj₀ (by simp) (by simp) hN.ne').1 (h.trans e.symm)
  refine ⟨L.toSubfield, π, fun x hx => IntermediateField.subset_adjoin ℚ _ hx, h_step_10879, aux_sym_5293, ?_, ?_⟩
  · have h1 : s.v s.p ^ a.natAbs < 1 := pow_lt_one₀ (by simp) s.lt (Int.natAbs_ne_zero.2 ha0)
    refine lt_of_not_ge fun aux_sym_1561 => ?_
    have := one_le_pow₀ (n := N) aux_sym_1561
    rw [hπ, zpow_natCast] at this
    exact absurd h1 (not_lt.2 this)
  · intro x hxL hx
    obtain ⟨m, hm⟩ := aux_sym_5406 x hxL hx
    have h_step_5960 : m ∈ Λ := ⟨x, hxL, hx, hm⟩
    rw [ha, AddSubgroup.mem_closure_singleton] at h_step_5960
    obtain ⟨n, rfl⟩ := h_step_5960
    rcases Int.natAbs_eq a with h | h
    · exact ⟨n, key x n (by rw [hm, smul_eq_mul, ← h])⟩
    · exact ⟨-n, key x (-n) (by rw [hm, smul_eq_mul, neg_mul, ← mul_neg, ← h])⟩

theorem aux_lem_18478 : AuxNs3083 s s.v := ⟨fun c => by simp, fun S => by
  obtain ⟨K, π, hS, hπ, h0, h1, h⟩ := aux_lem_176 s S
  exact ⟨K, π, hS, by simpa using hπ, h0, h1, h⟩⟩

theorem aux_lt_lem_707 (c : aux_sym_7787) (hc : s.v c ≤ 1) : ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1 := by
  classical
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : CharP (ResidueField s.v.valuationSubring) s.p := by
    refine (CharP.charP_iff_prime_eq_zero s.prime).2 ?_
    rw [← map_natCast (residue s.v.valuationSubring), AuxNs1914.aux_iff_lem_54]
    have : ((s.p : s.v.valuationSubring) : aux_sym_7787) = s.p := by simp
    rw [this]
    exact s.lt
  letI : Algebra (ZMod s.p) (ResidueField s.v.valuationSubring) := ZMod.algebra _ _
  obtain ⟨P, hP0, hPc⟩ : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff (A := ℤ) (K := ℚ) (C := aux_sym_7787)).2 (Algebra.IsAlgebraic.isAlgebraic c)
  have hprim : P.primPart.IsPrimitive := P.isPrimitive_primPart
  have h_step_10619 : aeval c P.primPart = 0 := by
    have hcont : (P.content : aux_sym_7787) ≠ 0 := by exact_mod_cast (Polynomial.content_eq_zero_iff.not.2 hP0)
    have := hPc
    rw [P.eq_C_content_mul_primPart, map_mul, aeval_C] at this
    exact (mul_eq_zero.1 this).resolve_left (by simpa using hcont)
  let h_step_11449 : (ZMod s.p)[X] := P.primPart.map (Int.castRingHom (ZMod s.p))
  have h_step_27914 : h_step_11449 ≠ 0 := by
    intro h0
    have hdvd : ∀ i, (s.p : ℤ) ∣ P.primPart.coeff i := fun i => by
      have := congrArg (fun q : (ZMod s.p)[X] => q.coeff i) h0
      simp only [h_step_11449, coeff_map, coeff_zero, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
    have := hprim (s.p : ℤ) ((C_dvd_iff_dvd_coeff _ _).2 hdvd)
    rw [Int.isUnit_iff] at this
    have := s.prime.two_le
    omega
  have h1 : s.v.valuationSubring.subtype
      (P.primPart.eval₂ (Int.castRingHom s.v.valuationSubring) ⟨c, hc⟩) = aeval c P.primPart := by
    rw [hom_eval₂, aeval_def]
    exact congrArg₂ (fun f x => eval₂ f x P.primPart) (RingHom.ext_int _ _) rfl
  have h2 : P.primPart.eval₂ (Int.castRingHom s.v.valuationSubring) ⟨c, hc⟩ = 0 :=
    Subtype.ext (h1.trans h_step_10619)
  have hy : aeval (residue s.v.valuationSubring ⟨c, hc⟩) h_step_11449 = 0 := by
    rw [aeval_def, eval₂_map, RingHom.ext_int ((algebraMap (ZMod s.p) (ResidueField s.v.valuationSubring)).comp
      (Int.castRingHom (ZMod s.p))) ((residue s.v.valuationSubring).comp (Int.castRingHom _)), ← hom_eval₂, h2,
      map_zero]
  have hint : IsIntegral (ZMod s.p) (residue s.v.valuationSubring ⟨c, hc⟩) :=
    IsAlgebraic.isIntegral (show IsAlgebraic (ZMod s.p) (residue s.v.valuationSubring ⟨c, hc⟩) from
      ⟨h_step_11449, h_step_27914, hy⟩)
  haveI : FiniteDimensional (ZMod s.p)
      (IntermediateField.adjoin (ZMod s.p) {residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)}) :=
    IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite (IntermediateField.adjoin (ZMod s.p)
      {residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)}) := Module.finite_of_finite (ZMod s.p)
  letI := Fintype.ofFinite (IntermediateField.adjoin (ZMod s.p)
      {residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)})
  haveI : CharP (IntermediateField.adjoin (ZMod s.p)
      {residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)}) s.p :=
    charP_of_injective_algebraMap (algebraMap (ZMod s.p) _).injective s.p
  obtain ⟨n, -, hcard⟩ := FiniteField.card (IntermediateField.adjoin (ZMod s.p)
      {residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)}) s.p
  refine ⟨n, n.pos, ?_⟩
  have hfix := FiniteField.pow_card (IntermediateField.AdjoinSimple.gen (ZMod s.p)
    (residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)))
  rw [hcard] at hfix
  have h_step_43676 : residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring) ^ s.p ^ (n : ℕ) =
      residue s.v.valuationSubring ⟨c, hc⟩ := by
    simpa using congrArg Subtype.val hfix
  have h3 : residue s.v.valuationSubring ((⟨c, hc⟩ : s.v.valuationSubring) ^ s.p ^ (n : ℕ) - ⟨c, hc⟩) = 0 := by
    rw [map_sub, map_pow, h_step_43676, sub_self]
  rw [AuxNs1914.aux_iff_lem_54] at h3
  simpa using h3

theorem aux_lem_168 (t : ℝ≥0) (ht : t < 1) : ∃ c, t < s.v c ∧ s.v c < 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 (aux_ne_zero_lem_696 s)) ht
  have aux_sym_1930 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    exact absurd s.lt (not_lt.2 hn.le)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (s.p : aux_sym_7787) (Nat.pos_of_ne_zero aux_sym_1930)
  have aux_sym_6589 : s.v c ^ n = s.v s.p := by rw [← map_pow, hc]
  refine ⟨c, lt_of_pow_lt_pow_left₀ n (by simp) (by rw [aux_sym_6589]; exact hn), ?_⟩
  refine lt_of_not_ge fun aux_sym_1561 => absurd s.lt (not_lt.2 ?_)
  rw [← aux_sym_6589]
  exact one_le_pow₀ aux_sym_1561

theorem ne_of_prime_lem_2 (l : ℕ) (ζ : aux_sym_7787) (hl : l.Prime) (hζ : IsPrimitiveRoot ζ l) :
    s.v (ζ - 1) ^ (l - 1) = s.v l ∧ (l ≠ s.p → s.v l = 1) := by
  classical
  haveI : Fact l.Prime := ⟨hl⟩
  haveI : NeZero l := ⟨hl.ne_zero⟩
  refine ⟨?_, fun h => aux_eq_lem_152 s ((Nat.coprime_primes hl s.prime).2 h)⟩
  have aux_sym_3753 : ∀ μ : aux_sym_7787, IsPrimitiveRoot μ l → s.v μ = 1 := fun μ hμ =>
    (pow_left_inj₀ (by simp) (by simp) hl.ne_zero).1 (by rw [one_pow, ← map_pow, hμ.pow_eq_one, map_one])
  have hle : ∀ μ ν : aux_sym_7787, IsPrimitiveRoot μ l → IsPrimitiveRoot ν l → s.v (ν - 1) ≤ s.v (μ - 1) := by
    intro μ ν hμ hν
    obtain ⟨i, -, rfl⟩ := hμ.eq_pow_of_pow_eq_one hν.pow_eq_one
    rw [← geom_sum_mul, map_mul]
    refine mul_le_of_le_one_left (by simp) (Valuation.map_sum_le _ fun j _ => ?_)
    rw [map_pow, aux_sym_3753 μ hμ, one_pow]
  have heq : ∀ μ ∈ primitiveRoots l aux_sym_7787, s.v (1 - μ) = s.v (ζ - 1) := fun μ hμ => by
    rw [mem_primitiveRoots hl.pos] at hμ
    rw [Valuation.map_sub_swap]
    exact le_antisymm (hle ζ μ hζ hμ) (hle μ ζ hμ hζ)
  have aux_sym_8200 : (l : aux_sym_7787) = ∏ μ ∈ primitiveRoots l aux_sym_7787, (1 - μ) := by
    have := eval_one_cyclotomic_prime (R := aux_sym_7787) (p := l)
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod] at this
    simpa using this.symm
  rw [aux_sym_8200, map_prod, Finset.prod_congr rfl heq, Finset.prod_const, hζ.card_primitiveRoots,
    Nat.totient_prime hl]

end aux_sym_5167.aux_sym_6953.Dual.AuxNs930

namespace aux_sym_5167.aux_sym_6953.Dual

public theorem aux_lem_9215 : auxDef_7982 := fun s =>
  ⟨AuxNs930.aux_lem_18478 s, AuxNs930.aux_lt_lem_707 s, AuxNs930.aux_lem_168 s,
    fun l ζ hl hζ => AuxNs930.ne_of_prime_lem_2 s l ζ hl hζ⟩

end aux_sym_5167.aux_sym_6953.Dual
