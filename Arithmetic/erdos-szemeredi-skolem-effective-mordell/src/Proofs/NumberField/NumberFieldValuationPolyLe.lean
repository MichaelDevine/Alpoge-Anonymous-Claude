module
public import Proofs.General.AuxLemmas259
import Proofs.NumberField.NumberFieldValuationIdeal2
import Mathlib.Data.Int.WithZero
import Mathlib.FieldTheory.IsAlgClosed.Basic

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs3966
open NumberField IsDedekindDomain
open scoped NNReal

section Values
variable {K : Type} [Field K] (u : Valuation K ℝ≥0)

theorem aux_sym_10893 (n : ℕ) : u (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact Valuation.map_add_le _ ih (by simp)

theorem aux_le_lem_6229 (z : ℤ) : u (z : K) ≤ 1 := by
  rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩ <;> simp [aux_sym_10893]

theorem prime_lt_lem_6 (n : ℕ) (aux_sym_1930 : n ≠ 0) (hn : u (n : K) < 1) : ∃ q : ℕ, q.Prime ∧ u (q : K) < 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at hn
    have hq := Nat.minFac_prime hn1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    by_cases hqv : u (n.minFac : K) < 1
    · exact ⟨_, hq, hqv⟩
    · have aux_sym_1386 : u (n.minFac : K) = 1 := le_antisymm (aux_sym_10893 u _) (not_lt.1 hqv)
      have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hm
        exact aux_sym_1930 hm
      have h_step_52370 : m < n := by
        have := hq.two_le
        rw [hm]
        nlinarith [Nat.pos_of_ne_zero hm0]
      refine ih m h_step_52370 hm0 ?_
      rw [hm, Nat.cast_mul, map_mul, aux_sym_1386, one_mul] at hn
      exact hn

theorem aux_le_lem_8623 {y : K} (hy : IsIntegral ℤ y) : u y ≤ 1 := by
  obtain ⟨P, h_step_16576, hP⟩ := hy
  by_contra hlt
  push_neg at hlt
  have hy0 : u y ≠ 0 := (lt_trans zero_lt_one hlt).ne'
  have hsum : u (∑ i ∈ Finset.range P.natDegree, (P.coeff i : K) * y ^ i) < u y ^ P.natDegree := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hy0) fun i hi => ?_
    rw [map_mul, map_pow]
    calc u (P.coeff i : K) * u y ^ i ≤ 1 * u y ^ i := mul_le_mul_of_nonneg_right (aux_le_lem_6229 u _) (by simp)
      _ = u y ^ i := one_mul _
      _ < u y ^ P.natDegree := pow_lt_pow_right₀ hlt (Finset.mem_range.1 hi)
  have h0 : y ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, (P.coeff i : K) * y ^ i = 0 := by
    have := hP
    rw [← Polynomial.aeval_def, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
      h_step_16576.coeff_natDegree, one_smul, add_comm] at this
    simpa [zsmul_eq_mul] using this
  rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg, map_pow] at hsum
  exact lt_irrefl _ hsum

end Values

theorem of_ring_hom_lem_225 {L X : Type} [Field L] [CharZero L] [Field X] [CharZero X]
    [Algebra.IsAlgebraic ℚ X] (φ : L →+* X) : @Algebra.IsAlgebraic L X _ _ φ.toAlgebra := by
  letI := φ.toAlgebra
  haveI : IsScalarTower ℚ L X := IsScalarTower.of_algebraMap_eq fun q => by
    simp [RingHom.algebraMap_toAlgebra]
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

end aux_sym_5167.aux_sym_6953.Dual.AuxNs3966

namespace aux_sym_5167.aux_sym_6953.Dual
open NumberField IsDedekindDomain AuxNs3966
open scoped NNReal

public theorem aux_lem_929 : auxDef_1797 := by
  intro h_step_33882 L _ _ a
  letI : Algebra L aux_sym_7787 := a.toAlgebra
  haveI : Algebra.IsAlgebraic L aux_sym_7787 := of_ring_hom_lem_225 a
  refine ⟨fun w => ?_, fun s => ?_, fun σ => ?_, fun L' _ _ b => ?_⟩
  ·
    have he : (1 : ℝ≥0) < 2 := one_lt_two
    let f := WithZeroMulInt.toNNReal (ne_zero_of_lt he)
    have hf : StrictMono f := WithZeroMulInt.toNNReal_strictMono he
    let u : Valuation L ℝ≥0 := Valuation.map f hf.monotone (w.valuation L)
    obtain ⟨v, aux_sym_6589⟩ := h_step_33882 L aux_sym_7787 u
    have hva : ∀ c, v (a c) = f (w.valuation L c) := fun c => aux_sym_6589 c
    have h_step_25307 : ∀ c, v (a c) ≤ 1 ↔ w.valuation L c ≤ 1 := fun c => by
      rw [hva, ← map_one f, hf.le_iff_le]
    have aux_sym_1930 : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    have h_step_36821 : w.valuation L (Ideal.absNorm w.asIdeal : L) < 1 := by
      have h := (w.valuation_lt_one_iff_mem (K := L) _).2 (Ideal.absNorm_mem w.asIdeal)
      simpa using h
    have h_step_48919 : v (Ideal.absNorm w.asIdeal : aux_sym_7787) < 1 := by
      rw [← map_natCast a, hva, ← map_one f]
      exact hf h_step_36821
    obtain ⟨q, hq, hqv⟩ := prime_lt_lem_6 v _ aux_sym_1930 h_step_48919
    exact ⟨⟨v, q, hq, hqv⟩, h_step_25307⟩
  ·
    have hint : ∀ r : 𝓞 L, s.v (a r) ≤ 1 := fun r =>
      aux_le_lem_8623 s.v ((NumberField.RingOfIntegers.isIntegral_coe r).map (Algebra.ofId L aux_sym_7787))
    let P : Ideal (𝓞 L) :=
      { carrier := {r | s.v (a r) < 1}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy => by
          show s.v (a ((x + y : 𝓞 L) : L)) < 1
          push_cast
          rw [map_add]
          exact Valuation.map_add_lt _ hx hy
        smul_mem' := fun c x hx => by
          show s.v (a ((c * x : 𝓞 L) : L)) < 1
          push_cast
          rw [map_mul, map_mul]
          exact mul_lt_one_of_nonneg_of_lt_one_right (hint c) (by simp) hx }
    have hprime : P.IsPrime := by
      refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
      · have h1 : (1 : 𝓞 L) ∈ P := h ▸ Submodule.mem_top
        have : s.v (a ((1 : 𝓞 L) : L)) < 1 := h1
        simp at this
      · have h2 : s.v (a ((x * y : 𝓞 L) : L)) < 1 := hxy
        push_cast at h2
        rw [map_mul, map_mul] at h2
        by_contra aux_sym_8036
        push_neg at aux_sym_8036
        have hx1 : s.v (a x) = 1 := le_antisymm (hint x) (not_lt.1 fun h => aux_sym_8036.1 h)
        have hy1 : s.v (a y) = 1 := le_antisymm (hint y) (not_lt.1 fun h => aux_sym_8036.2 h)
        rw [hx1, hy1, one_mul] at h2
        exact lt_irrefl _ h2
    have hbot : P ≠ ⊥ := by
      intro h
      have hp : ((s.p : 𝓞 L)) ∈ P := by
        show s.v (a ((s.p : 𝓞 L) : L)) < 1
        push_cast
        rw [map_natCast]
        exact s.lt
      rw [h, Ideal.mem_bot] at hp
      exact s.prime.ne_zero (by exact_mod_cast hp)
    let w : HeightOneSpectrum (𝓞 L) := ⟨P, hprime, hbot⟩
    refine ⟨w, fun c => ?_⟩
    have key := aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs3081.aux_lem_32455 L w (s.v.comap a).valuationSubring
      (fun r => hint r) (fun r hr x hx h => by
        have hx' : s.v (a x) ≤ 1 := hx
        have hr' : s.v (a r) < 1 := hr
        have := congrArg (fun z => s.v (a z)) h
        simp only [map_mul, map_one] at this
        have hlt := mul_lt_one_of_nonneg_of_lt_one_left (by simp) hr' hx'
        rw [this] at hlt
        exact lt_irrefl _ hlt) c
    exact key
  ·
    letI : Algebra L ℂ := σ.toAlgebra
    let τ : aux_sym_7787 →ₐ[L] ℂ := IsAlgClosed.lift
    exact ⟨τ.toRingHom, RingHom.ext fun x => τ.commutes x⟩
  ·
    letI : Algebra L L' := b.toAlgebra
    haveI : Algebra.IsAlgebraic L L' := of_ring_hom_lem_225 b
    let a' : L' →ₐ[L] aux_sym_7787 := IsAlgClosed.lift
    exact ⟨a'.toRingHom, RingHom.ext fun x => a'.commutes x⟩

end aux_sym_5167.aux_sym_6953.Dual
