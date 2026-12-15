import Mathlib
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.DeductionArtinGaloisMemPart2

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

namespace ArtinGaloisNs2988

open NumberField

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma ideal_prop_lem_22 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    IsUnit (Ideal.Quotient.mk (Q ^ k) y) := by
  have hlt : Q < Q ⊔ Ideal.span {y} :=
    lt_of_le_of_ne le_sup_left (fun h => hy (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)))
  have h1 : Q ⊔ Ideal.span {y} = ⊤ := hQ.out.2 _ hlt
  have h2 : IsCoprime Q (Ideal.span {y}) := Ideal.isCoprime_iff_sup_eq.mpr h1
  have h3 : Q ^ k ⊔ Ideal.span {y} = ⊤ := Ideal.isCoprime_iff_sup_eq.mp (h2.pow_left)
  have h4 : (1 : 𝓞 M) ∈ Q ^ k ⊔ Ideal.span {y} := h3 ▸ Submodule.mem_top
  obtain ⟨a, ha, z, hz, h_eventually_hyp_194⟩ := Submodule.mem_sup.mp h4
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have h0 : Ideal.Quotient.mk (Q ^ k) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have h5 : Ideal.Quotient.mk (Q ^ k) (a + c * y) = 1 := by rw [h_eventually_hyp_194, map_one]
  rw [map_add, h0, zero_add, map_mul, mul_comm] at h5
  exact isUnit_iff_exists_inv.mpr ⟨_, h5⟩

private noncomputable def subsetEqualIndicator (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    (𝓞 M ⧸ Q ^ k)ˣ :=
  (ideal_prop_lem_22 Q hQ k y hy).unit

private lemma ideal_eq_lem_16 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    ((subsetEqualIndicator Q hQ k y hy : (𝓞 M ⧸ Q ^ k)ˣ) : 𝓞 M ⧸ Q ^ k) = Ideal.Quotient.mk (Q ^ k) y :=
  IsUnit.unit_spec _

private lemma core_arithmetic_exists_of_abs_lem (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (a : Mˣ) (ha : a ∈ IsAbsIdealExistsPred M Q 0) :
    ∃ idealDef_14 : 𝓞 M × 𝓞 M, idealDef_14.1 ∉ Q ∧ idealDef_14.2 ∉ Q ∧ (a : M) * (idealDef_14.2 : M) = (idealDef_14.1 : M) := by
  have := hQ.isPrime
  obtain ⟨x, y, hx, hy, h, -⟩ := (artin_galois_mem_of_ideal_prime_lem_12 (K := M) Q 0 a).mp ha
  exact ⟨(x, y), hx, hy, h⟩

private noncomputable def InjValStruct2 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (a : Mˣ)
    (ha : a ∈ IsAbsIdealExistsPred M Q 0) : (𝓞 M ⧸ Q ^ k)ˣ :=
  subsetEqualIndicator Q hQ k (Classical.choose (core_arithmetic_exists_of_abs_lem Q hQ a ha)).1
      (Classical.choose_spec (core_arithmetic_exists_of_abs_lem Q hQ a ha)).1 /
    subsetEqualIndicator Q hQ k (Classical.choose (core_arithmetic_exists_of_abs_lem Q hQ a ha)).2
      (Classical.choose_spec (core_arithmetic_exists_of_abs_lem Q hQ a ha)).2.1

private lemma artin_galois_eq_of_ideal_lem_46 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (a : Mˣ)
    (ha : a ∈ IsAbsIdealExistsPred M Q 0) (x y : 𝓞 M) (hx : x ∉ Q) (hy : y ∉ Q) (h : (a : M) * (y : M) = x) :
    InjValStruct2 Q hQ k a ha = subsetEqualIndicator Q hQ k x hx / subsetEqualIndicator Q hQ k y hy := by
  unfold InjValStruct2
  obtain ⟨hx0, hy0, h0⟩ := Classical.choose_spec (core_arithmetic_exists_of_abs_lem Q hQ a ha)
  set x0 := (Classical.choose (core_arithmetic_exists_of_abs_lem Q hQ a ha)).1
  set sumDef_200 := (Classical.choose (core_arithmetic_exists_of_abs_lem Q hQ a ha)).2
  rw [div_eq_div_iff_mul_eq_mul]
  apply Units.ext
  simp only [Units.val_mul, ideal_eq_lem_16, ← map_mul]
  congr 1
  apply RingOfIntegers.coe_injective
  simp only [map_mul]
  change (x0 : M) * (y : M) = (x : M) * (sumDef_200 : M)
  rw [← h0, ← h]
  ring

private noncomputable def idealDef_178 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    IsAbsIdealExistsPred M Q 0 →* (𝓞 M ⧸ Q ^ k)ˣ where
  toFun a := InjValStruct2 Q hQ k a.1 a.2
  map_one' := by
    have h1 : (1 : 𝓞 M) ∉ Q := fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h)
    rw [artin_galois_eq_of_ideal_lem_46 Q hQ k _ _ 1 1 h1 h1 (by simp), div_self']
  map_mul' a b := by
    obtain ⟨⟨x, y⟩, hx, hy, h⟩ := core_arithmetic_exists_of_abs_lem Q hQ a.1 a.2
    obtain ⟨⟨x', y'⟩, hx', hy', h'⟩ := core_arithmetic_exists_of_abs_lem Q hQ b.1 b.2
    have := hQ.isPrime
    have hxx : x * x' ∉ Q := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hx hx'
    have h_step_hyp_19990 : y * y' ∉ Q := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hy hy'
    have hab : ((a * b : IsAbsIdealExistsPred M Q 0) : Mˣ).1 * ((y * y' : 𝓞 M) : M) = ((x * x' : 𝓞 M) : M) := by
      simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
      change (a : Mˣ).1 * (b : Mˣ).1 * ((y : M) * (y' : M)) = (x : M) * (x' : M)
      rw [← h, ← h']
      ring
    show InjValStruct2 Q hQ k (a * b).1 (a * b).2 = InjValStruct2 Q hQ k a.1 a.2 * InjValStruct2 Q hQ k b.1 b.2
    rw [artin_galois_eq_of_ideal_lem_46 Q hQ k _ _ (x * x') (y * y') hxx h_step_hyp_19990 hab, artin_galois_eq_of_ideal_lem_46 Q hQ k _ _ x y hx hy h,
      artin_galois_eq_of_ideal_lem_46 Q hQ k _ _ x' y' hx' hy' h', div_mul_div_comm]
    congr 1 <;> apply Units.ext <;> simp [ideal_eq_lem_16]

private lemma artin_galois_eq_of_ideal_lem_60 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    (idealDef_178 Q hQ k).ker = (IsAbsIdealExistsPred M Q k).subgroupOf (IsAbsIdealExistsPred M Q 0) := by
  have := hQ.isPrime
  ext a
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  change InjValStruct2 Q hQ k a.1 a.2 = 1 ↔ _
  constructor
  · intro h1
    obtain ⟨⟨x, y⟩, hx, hy, h⟩ := core_arithmetic_exists_of_abs_lem Q hQ a.1 a.2
    rw [artin_galois_eq_of_ideal_lem_46 Q hQ k _ _ x y hx hy h, div_eq_one] at h1
    have h2 := congrArg Units.val h1
    rw [ideal_eq_lem_16, ideal_eq_lem_16, Ideal.Quotient.eq] at h2
    exact (artin_galois_mem_of_ideal_prime_lem_12 (K := M) Q k a.1).mpr ⟨x, y, hx, hy, h, h2⟩
  · intro h1
    obtain ⟨x, y, hx, hy, h, hxy⟩ := (artin_galois_mem_of_ideal_prime_lem_12 (K := M) Q k a.1).mp h1
    rw [artin_galois_eq_of_ideal_lem_46 Q hQ k _ _ x y hx hy h, div_eq_one]
    apply Units.ext
    rw [ideal_eq_lem_16, ideal_eq_lem_16, Ideal.Quotient.eq]
    exact hxy

private lemma artin_galois_ne_zero_of_ideal_lem (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    (IsAbsIdealExistsPred M Q k).relIndex (IsAbsIdealExistsPred M Q 0) ≠ 0 := by
  have hbot : Q ≠ ⊥ := (Ideal.bot_lt_of_maximal Q (RingOfIntegers.not_isField M)).ne'
  have : Finite (𝓞 M ⧸ Q ^ k) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero k hbot)
  rw [Subgroup.relIndex, ← artin_galois_eq_of_ideal_lem_60 Q hQ k]
  exact Subgroup.FiniteIndex.index_ne_zero

theorem ideal_eq_lem_470 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ) :
    ((⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), IsAbsIdealExistsPred M Q k).subgroupOf
      (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), IsAbsIdealExistsPred M Q 0)).FiniteIndex := by
  have := hp.isPrime
  have hfin : Finite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := by
    have hf := IsDedekindDomain.primesOver_finite p (𝓞 M)
    refine Finite.of_injective (β := p.primesOver (𝓞 M))
      (fun Q => ⟨Q.1, Q.2.1.isPrime, ⟨Q.2.2.symm⟩⟩) ?_
    · intro a b hab
      apply Subtype.ext
      have h := congrArg Subtype.val hab
      exact h
  constructor
  rw [← Subgroup.relIndex, iInf_subtype', iInf_subtype']
  refine Subgroup.relIndex_iInf_ne_zero (fun Q => ?_)
  exact mt (Subgroup.relIndex_eq_zero_of_le_right (iInf_le _ Q)) (artin_galois_ne_zero_of_ideal_lem Q.1 Q.2.1 k)

end ArtinGaloisNs2988

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
