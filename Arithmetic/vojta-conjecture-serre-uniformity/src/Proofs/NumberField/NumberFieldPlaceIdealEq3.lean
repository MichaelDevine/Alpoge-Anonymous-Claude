import Proofs.NumberField.NumberFieldPlaceMvpoly43

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField IsDedekindDomain NNReal

namespace AuxNs1104

private lemma eq_of_nnreal_lem_371 {e e' : ℝ≥0} (he : e ≠ 0) (aux_sym_7719 : e' ≠ 0) {f : ℕ} (hf : f ≠ 0)
    (hee : e' = e ^ f) (x : WithZero (Multiplicative ℤ)) :
    WithZeroMulInt.toNNReal aux_sym_7719 x = WithZeroMulInt.toNNReal he x ^ f := by
  subst hee
  by_cases hx : x = 0
  · rw [WithZeroMulInt.toNNReal_pos_apply _ hx, WithZeroMulInt.toNNReal_pos_apply _ hx, zero_pow hf]
  · rw [WithZeroMulInt.toNNReal_neg_apply _ hx, WithZeroMulInt.toNNReal_neg_apply _ hx, ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

variable {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]

private def aux_decl_953 (Q : HeightOneSpectrum (𝓞 B)) : HeightOneSpectrum (𝓞 A) where
  asIdeal := Q.asIdeal.comap (algebraMap (𝓞 A) (𝓞 B))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := Ideal.IsMaximal.ne_bot_of_isIntegral_int _

private lemma aux_lem_5412 (Q : HeightOneSpectrum (𝓞 B)) :
    ∃ m : ℕ, 0 < m ∧ ∀ z : A, FinitePlace.mk Q (algebraMap A B z) = FinitePlace.mk (aux_decl_953 Q) z ^ m := by
  have : Q.asIdeal.LiesOver (aux_decl_953 (A := A) Q).asIdeal := ⟨rfl⟩
  have hf := Ideal.absNorm_pow_inertiaDeg (aux_decl_953 (A := A) Q).asIdeal Q.asIdeal
  set f := Q.asIdeal.inertiaDeg (𝓞 A)
  have aux_sym_706 : f ≠ 0 := by
    rintro h0
    have := HeightOneSpectrum.one_lt_absNorm Q
    rw [← hf, h0, pow_zero] at this
    exact lt_irrefl _ this
  refine ⟨(aux_decl_953 (A := A) Q).asIdeal.ramificationIdx' Q.asIdeal * f,
    Nat.mul_pos (Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver Q.asIdeal
      (aux_decl_953 (A := A) Q).ne_bot)) (Nat.pos_of_ne_zero aux_sym_706), fun z => ?_⟩
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding', FinitePlace.norm_embedding',
    ← HeightOneSpectrum.valuation_liesOver (K := A) B (aux_decl_953 (A := A) Q) Q z, map_pow,
    eq_of_nnreal_lem_371 (HeightOneSpectrum.absNorm_ne_zero (aux_decl_953 (A := A) Q)) _ aux_sym_706 (by exact_mod_cast hf.symm)]
  push_cast
  ring

private lemma eq_of_place_lem_90 (w w' : FinitePlace A) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h : ∀ z, w z ^ m = w' z ^ m') : w = w' := by
  rw [← FinitePlace.maximalIdeal_inj]
  ext x
  have key (v : FinitePlace A) {n : ℕ} (hn : 0 < n) : x ∈ v.maximalIdeal.asIdeal ↔ v x ^ n < 1 := by
    rw [← FinitePlace.norm_lt_one_iff_mem A, FinitePlace.norm_embedding_eq,
      pow_lt_one_iff_of_nonneg (apply_nonneg v _) hn.ne']
  rw [key w hm, key w' hm', h]

end AuxNs1104

open AuxNs1104 in
theorem aux_decl_729 : AuxNs1104 := by
  intro A B _ _ _ _ ι
  let : Algebra A B := ι.toAlgebra
  refine ⟨fun W => ?_, fun W w w' ⟨m, hm, h⟩ ⟨m', hm', h'⟩ => eq_of_place_lem_90 w w' hm hm' fun z => ?_,
    fun w => ?_⟩
  · obtain ⟨m, hm, h⟩ := aux_lem_5412 (A := A) W.maximalIdeal
    refine ⟨FinitePlace.mk (aux_decl_953 W.maximalIdeal), m, hm, fun z => ?_⟩
    rw [← h, FinitePlace.mk_maximalIdeal]
    rfl
  · rw [← h, ← h']
  · obtain ⟨π, hπ⟩ := w.maximalIdeal.valuation_exists_uniformizer A
    exact ⟨π, by simp [order, hπ]⟩

end aux_sym_5167.AuxNs108
