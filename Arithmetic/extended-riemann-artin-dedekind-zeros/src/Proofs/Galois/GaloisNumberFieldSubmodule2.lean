import Mathlib
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Galois.GaloisNumberFieldPlaceIff4

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace aux_sym_141

namespace AuxNs6527

open NumberField

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma ideal_lem_9 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    IsUnit (Ideal.Quotient.mk (Q ^ k) y) := by
  have hlt : Q < Q ⊔ Ideal.span {y} :=
    lt_of_le_of_ne le_sup_left (fun h => hy (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)))
  have h1 : Q ⊔ Ideal.span {y} = ⊤ := hQ.out.2 _ hlt
  have h2 : IsCoprime Q (Ideal.span {y}) := Ideal.isCoprime_iff_sup_eq.mpr h1
  have h3 : Q ^ k ⊔ Ideal.span {y} = ⊤ := Ideal.isCoprime_iff_sup_eq.mp (h2.pow_left)
  have h4 : (1 : 𝓞 M) ∈ Q ^ k ⊔ Ideal.span {y} := h3 ▸ Submodule.mem_top
  obtain ⟨a, ha, z, hz, h_step_48051⟩ := Submodule.mem_sup.mp h4
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have h0 : Ideal.Quotient.mk (Q ^ k) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have h5 : Ideal.Quotient.mk (Q ^ k) (a + c * y) = 1 := by rw [h_step_48051, map_one]
  rw [map_add, h0, zero_add, map_mul, mul_comm] at h5
  exact isUnit_iff_exists_inv.mpr ⟨_, h5⟩

private noncomputable def aux_decl_215 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    (𝓞 M ⧸ Q ^ k)ˣ :=
  (ideal_lem_9 Q hQ k y hy).unit

private lemma ideal_eq_lem_4 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    ((aux_decl_215 Q hQ k y hy : (𝓞 M ⧸ Q ^ k)ˣ) : 𝓞 M ⧸ Q ^ k) = Ideal.Quotient.mk (Q ^ k) y :=
  IsUnit.unit_spec _

private lemma aux_lem_93 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (a : Mˣ) (ha : a ∈ idealSubgroupDef M Q 0) :
    ∃ aux_sym_797 : 𝓞 M × 𝓞 M, aux_sym_797.1 ∉ Q ∧ aux_sym_797.2 ∉ Q ∧ (a : M) * (aux_sym_797.2 : M) = (aux_sym_797.1 : M) := by
  have := hQ.isPrime
  obtain ⟨x, y, hx, hy, h, -⟩ := (iff_of_ideal_lem_15 (K := M) Q 0 a).mp ha
  exact ⟨(x, y), hx, hy, h⟩

private noncomputable def aux_decl_831 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (a : Mˣ)
    (ha : a ∈ idealSubgroupDef M Q 0) : (𝓞 M ⧸ Q ^ k)ˣ :=
  aux_decl_215 Q hQ k (Classical.choose (aux_lem_93 Q hQ a ha)).1
      (Classical.choose_spec (aux_lem_93 Q hQ a ha)).1 /
    aux_decl_215 Q hQ k (Classical.choose (aux_lem_93 Q hQ a ha)).2
      (Classical.choose_spec (aux_lem_93 Q hQ a ha)).2.1

private lemma eq_of_ideal_lem_63 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (a : Mˣ)
    (ha : a ∈ idealSubgroupDef M Q 0) (x y : 𝓞 M) (hx : x ∉ Q) (hy : y ∉ Q) (h : (a : M) * (y : M) = x) :
    aux_decl_831 Q hQ k a ha = aux_decl_215 Q hQ k x hx / aux_decl_215 Q hQ k y hy := by
  unfold aux_decl_831
  obtain ⟨hx0, hy0, h0⟩ := Classical.choose_spec (aux_lem_93 Q hQ a ha)
  set x0 := (Classical.choose (aux_lem_93 Q hQ a ha)).1
  set aux_sym_3129 := (Classical.choose (aux_lem_93 Q hQ a ha)).2
  rw [div_eq_div_iff_mul_eq_mul]
  apply Units.ext
  simp only [Units.val_mul, ideal_eq_lem_4, ← map_mul]
  congr 1
  apply RingOfIntegers.coe_injective
  simp only [map_mul]
  change (x0 : M) * (y : M) = (x : M) * (aux_sym_3129 : M)
  rw [← h0, ← h]
  ring

private noncomputable def idealSubgroupDef_2 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    idealSubgroupDef M Q 0 →* (𝓞 M ⧸ Q ^ k)ˣ where
  toFun a := aux_decl_831 Q hQ k a.1 a.2
  map_one' := by
    have h1 : (1 : 𝓞 M) ∉ Q := fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h)
    rw [eq_of_ideal_lem_63 Q hQ k _ _ 1 1 h1 h1 (by simp), div_self']
  map_mul' a b := by
    obtain ⟨⟨x, y⟩, hx, hy, h⟩ := aux_lem_93 Q hQ a.1 a.2
    obtain ⟨⟨x', y'⟩, hx', hy', h'⟩ := aux_lem_93 Q hQ b.1 b.2
    have := hQ.isPrime
    have hxx : x * x' ∉ Q := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hx hx'
    have h_step_17688 : y * y' ∉ Q := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hy hy'
    have hab : ((a * b : idealSubgroupDef M Q 0) : Mˣ).1 * ((y * y' : 𝓞 M) : M) = ((x * x' : 𝓞 M) : M) := by
      simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
      change (a : Mˣ).1 * (b : Mˣ).1 * ((y : M) * (y' : M)) = (x : M) * (x' : M)
      rw [← h, ← h']
      ring
    show aux_decl_831 Q hQ k (a * b).1 (a * b).2 = aux_decl_831 Q hQ k a.1 a.2 * aux_decl_831 Q hQ k b.1 b.2
    rw [eq_of_ideal_lem_63 Q hQ k _ _ (x * x') (y * y') hxx h_step_17688 hab, eq_of_ideal_lem_63 Q hQ k _ _ x y hx hy h,
      eq_of_ideal_lem_63 Q hQ k _ _ x' y' hx' hy' h', div_mul_div_comm]
    congr 1 <;> apply Units.ext <;> simp [ideal_eq_lem_4]

private lemma eq_of_ideal_lem_78 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    (idealSubgroupDef_2 Q hQ k).ker = (idealSubgroupDef M Q k).subgroupOf (idealSubgroupDef M Q 0) := by
  have := hQ.isPrime
  ext a
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  change aux_decl_831 Q hQ k a.1 a.2 = 1 ↔ _
  constructor
  · intro h1
    obtain ⟨⟨x, y⟩, hx, hy, h⟩ := aux_lem_93 Q hQ a.1 a.2
    rw [eq_of_ideal_lem_63 Q hQ k _ _ x y hx hy h, div_eq_one] at h1
    have h2 := congrArg Units.val h1
    rw [ideal_eq_lem_4, ideal_eq_lem_4, Ideal.Quotient.eq] at h2
    exact (iff_of_ideal_lem_15 (K := M) Q k a.1).mpr ⟨x, y, hx, hy, h, h2⟩
  · intro h1
    obtain ⟨x, y, hx, hy, h, hxy⟩ := (iff_of_ideal_lem_15 (K := M) Q k a.1).mp h1
    rw [eq_of_ideal_lem_63 Q hQ k _ _ x y hx hy h, div_eq_one]
    apply Units.ext
    rw [ideal_eq_lem_4, ideal_eq_lem_4, Ideal.Quotient.eq]
    exact hxy

private lemma ne_zero_of_ideal_lem_2 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    (idealSubgroupDef M Q k).relIndex (idealSubgroupDef M Q 0) ≠ 0 := by
  have hbot : Q ≠ ⊥ := (Ideal.bot_lt_of_maximal Q (RingOfIntegers.not_isField M)).ne'
  have : Finite (𝓞 M ⧸ Q ^ k) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero k hbot)
  rw [Subgroup.relIndex, ← eq_of_ideal_lem_78 Q hQ k]
  exact Subgroup.FiniteIndex.index_ne_zero

theorem ideal_i_inf_eq_lem (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ) :
    ((⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), idealSubgroupDef M Q k).subgroupOf
      (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), idealSubgroupDef M Q 0)).FiniteIndex := by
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
  exact mt (Subgroup.relIndex_eq_zero_of_le_right (iInf_le _ Q)) (ne_zero_of_ideal_lem_2 Q.1 Q.2.1 k)

end AuxNs6527

end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288
