module
public import Proofs.Polynomial.PolyFinsetSum4

@[expose] public section

namespace AuxNs3019

open Polynomial

variable {L : Type} [Field L]

private def AuxNs721 (Ψ : L[X]) (r : RatFunc L) : Prop :=
  ∃ n : ℕ, ∃ q : L[X], r * algebraMap L[X] (RatFunc L) (Ψ ^ n) = algebraMap L[X] (RatFunc L) q

private lemma poly_alg_hom_lem_17 (Ψ q : L[X]) : AuxNs721 Ψ (algebraMap L[X] (RatFunc L) q) :=
  ⟨0, q, by simp⟩

private lemma AuxNs721.add {Ψ : L[X]} {r s : RatFunc L} (hr : AuxNs721 Ψ r) (hs : AuxNs721 Ψ s) :
    AuxNs721 Ψ (r + s) := by
  obtain ⟨a, q₁, h₁⟩ := hr
  obtain ⟨b, q₂, h₂⟩ := hs
  refine ⟨a + b, q₁ * Ψ ^ b + q₂ * Ψ ^ a, ?_⟩
  simp only [pow_add, map_mul, map_add, map_pow] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  ring

private lemma AuxNs721.mul {Ψ : L[X]} {r s : RatFunc L} (hr : AuxNs721 Ψ r) (hs : AuxNs721 Ψ s) :
    AuxNs721 Ψ (r * s) := by
  obtain ⟨a, q₁, h₁⟩ := hr
  obtain ⟨b, q₂, h₂⟩ := hs
  refine ⟨a + b, q₁ * q₂, ?_⟩
  simp only [pow_add, map_mul, map_pow] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  ring

private lemma AuxNs721.aux_sym_191 {Ψ : L[X]} {r : RatFunc L} (hr : AuxNs721 Ψ r) : AuxNs721 Ψ (-r) := by
  obtain ⟨a, q, h⟩ := hr
  exact ⟨a, -q, by rw [map_neg, ← h]; ring⟩

private lemma AuxNs721.aux_sym_60 {Ψ : L[X]} {r s : RatFunc L} (hr : AuxNs721 Ψ r) (hs : AuxNs721 Ψ s) :
    AuxNs721 Ψ (r - s) := by
  rw [sub_eq_add_neg]
  exact hr.add hs.aux_sym_191

private lemma AuxNs721.pow {Ψ : L[X]} {r : RatFunc L} (hr : AuxNs721 Ψ r) (m : ℕ) :
    AuxNs721 Ψ (r ^ m) := by
  induction m with
  | zero => simpa using poly_alg_hom_lem_17 Ψ 1
  | succ m ih => rw [pow_succ]; exact ih.mul hr

private lemma of_poly_lem_87 (Ψ : L[X]) (c : L) : AuxNs721 Ψ (RatFunc.C c) := by
  rw [← RatFunc.algebraMap_C]
  exact poly_alg_hom_lem_17 Ψ _

private lemma of_poly_lem_34 (Ψ : L[X]) : AuxNs721 Ψ (RatFunc.X : RatFunc L) := by
  rw [← RatFunc.algebraMap_X]
  exact poly_alg_hom_lem_17 Ψ _

private lemma of_poly_lem_94 {Ψ R : L[X]} {e : L} (h : Ψ = (X - C e) * R) :
    AuxNs721 Ψ (RatFunc.X - RatFunc.C e)⁻¹ := by
  refine ⟨1, R, ?_⟩
  have aux_sym_8036 : (RatFunc.X - RatFunc.C e : RatFunc L) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr (X_sub_C_ne_zero e)
  rw [pow_one, h, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← mul_assoc,
    inv_mul_cancel₀ aux_sym_8036, one_mul]

private lemma sum_mem_of_poly_finset_lem_8 {Ψ : L[X]} (s : Finset ℕ) (f : ℕ → RatFunc L)
    (h : ∀ k ∈ s, AuxNs721 Ψ (f k)) : AuxNs721 Ψ (∑ k ∈ s, f k) :=
  Finset.sum_induction f (AuxNs721 Ψ) (fun _ _ ha hb => ha.add hb)
    (by simpa using poly_alg_hom_lem_17 Ψ 0) h

private lemma AuxNs721.aux_lem_439 {Ψ : L[X]} {r s : RatFunc L} (hr : AuxNs721 Ψ r) (h : r = s) :
    AuxNs721 Ψ s :=
  h ▸ hr

private lemma of_poly_lem_246 (Ψ : L[X]) (m : ℕ) [m.AtLeastTwo] :
    AuxNs721 Ψ (OfNat.ofNat m : RatFunc L) :=
  (poly_alg_hom_lem_17 Ψ (OfNat.ofNat m : L[X])).aux_lem_439 (map_ofNat _ m)

private lemma finset_prod_mem_lem_7 (A B : L) (p : ℕ) (x : ℕ → L) :
    AuxNs721 (∏ k ∈ Finset.Ico 1 p, (X - C (x k))) (auxDef_1610 A B p x) := by
  set Ψ := ∏ k ∈ Finset.Ico 1 p, (X - C (x k)) with hΨ
  have hinv : ∀ k ∈ Finset.Ico 1 p, AuxNs721 Ψ (RatFunc.X - RatFunc.C (x k))⁻¹ := by
    intro k hk
    exact of_poly_lem_94 (R := ∏ i ∈ (Finset.Ico 1 p).erase k, (X - C (x i)))
      (Finset.mul_prod_erase _ (fun i => X - C (x i)) hk).symm
  have aux_sym_2075 : ∀ k ∈ Finset.Ico 1 p, ∀ (c : RatFunc L) (m : ℕ), AuxNs721 Ψ c →
      AuxNs721 Ψ (c / (RatFunc.X - RatFunc.C (x k)) ^ m) := by
    intro k hk c m hc
    rw [div_eq_mul_inv, ← inv_pow]
    exact hc.mul ((hinv k hk).pow m)
  have hI : AuxNs721 Ψ (finsetSumDef_109 A B p x) := by
    unfold finsetSumDef_109
    refine (of_poly_lem_34 Ψ).add (sum_mem_of_poly_finset_lem_8 _ _ fun k hk => ?_)
    exact ((aux_sym_2075 k hk _ 1 (of_poly_lem_87 Ψ _)).aux_lem_439 (by rw [pow_one])).add
      (aux_sym_2075 k hk _ 2 ((of_poly_lem_246 Ψ 2).mul (of_poly_lem_87 Ψ _)))
  have hI' : AuxNs721 Ψ (polyAlgHomDef_15 (finsetSumDef_109 A B p x)) := by
    rw [finset_sum_eq_lem_82]
    refine (poly_alg_hom_lem_17 Ψ 1 |>.aux_lem_439 (by simp)).add (sum_mem_of_poly_finset_lem_8 _ _ fun k hk => ?_)
    exact (aux_sym_2075 k hk _ 2 (of_poly_lem_87 Ψ _).aux_sym_191).aux_sym_60
      (aux_sym_2075 k hk _ 3 ((of_poly_lem_246 Ψ 4).mul (of_poly_lem_87 Ψ _)))
  have hf : AuxNs721 Ψ (auxDef_11034 A B) := by
    unfold auxDef_11034
    exact (((of_poly_lem_34 Ψ).pow 3).add ((of_poly_lem_87 Ψ A).mul (of_poly_lem_34 Ψ))).add (of_poly_lem_87 Ψ B)
  unfold auxDef_1610
  exact (hf.mul (hI'.pow 2)).aux_sym_60 ((((hI.pow 3).add ((of_poly_lem_87 Ψ _).mul hI))).add
    (of_poly_lem_87 Ψ _))

theorem eq_zero_of_finset_eval_lem (A B : L) (p : ℕ) (x : ℕ → L)
    (h_step_52772 : ∀ k ∈ Finset.Ico 1 p, (auxDef_1610 A B p x).denom.eval (x k) ≠ 0)
    (aux_sym_8921 : (auxDef_1610 A B p x).num.degree < (auxDef_1610 A B p x).denom.degree) :
    auxDef_1610 A B p x = 0 := by
  set D := auxDef_1610 A B p x with hD
  set Ψ := ∏ k ∈ Finset.Ico 1 p, (X - C (x k)) with hΨ
  obtain ⟨n, q, hq⟩ := finset_prod_mem_lem_7 A B p x
  have h_step_20187 : Ψ ^ n ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ => X_sub_C_ne_zero (x k))
  have h_step_36033 : algebraMap L[X] (RatFunc L) (Ψ ^ n) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr h_step_20187
  have hdvd : D.denom ∣ Ψ ^ n :=
    (RatFunc.denom_dvd h_step_20187).mpr ⟨q, (eq_div_iff h_step_36033).mpr hq⟩
  have hcop : IsCoprime D.denom (Ψ ^ n) := by
    refine IsCoprime.pow_right (IsCoprime.prod_right fun k hk => ?_)
    refine ((Polynomial.irreducible_X_sub_C (x k)).coprime_iff_not_dvd.mpr ?_).symm
    rw [Polynomial.dvd_iff_isRoot]
    exact h_step_52772 k hk
  have hunit : IsUnit D.denom := hcop.isUnit_of_dvd' dvd_rfl hdvd
  have h1 : D.denom = 1 := (RatFunc.monic_denom D).isUnit_iff.mp hunit
  rw [h1, Polynomial.degree_one] at aux_sym_8921
  have hnum : D.num = 0 := by
    by_contra aux_sym_8036
    exact absurd (Polynomial.zero_le_degree_iff.mpr aux_sym_8036) (not_le.mpr aux_sym_8921)
  exact RatFunc.num_eq_zero_iff.mp hnum

end AuxNs3019
