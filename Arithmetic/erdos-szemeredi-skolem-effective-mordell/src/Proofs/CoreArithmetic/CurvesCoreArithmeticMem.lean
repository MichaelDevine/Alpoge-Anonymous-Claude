module
public import Proofs.ArtinGalois.CurvesDefsMvpolyPoly18

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} {Y : ArtinGaloisDefsNs P}

private lemma core_arithmetic_mem_lem_996 (S : Subalgebra P.L Y.E) (q : ℚ) {g : Y.E} (hg : g ∈ S) : q • g ∈ S := by
  have h : q • g = (q : P.L) • g := by
    rw [Rat.smul_def, Algebra.smul_def, map_ratCast]
  rw [h]
  exact S.smul_mem hg _

private lemma core_arithmetic_prop_of_sum_lem_42 (l : ι) (n : ℕ) {p : Y.E → Prop} (hpd : ∀ g, p g → p (Y.pd (.inr l) g))
    (hq : ∀ (q : ℚ) g, p g → p (q • g))
    (h0 : p (Y.kernel (.inr l) - ∑ j, sumDef_20 P l j • Y.kernel (.inl j))) : p (Y.artin_galois_exists_lem_16 l n) := by
  unfold ArtinGaloisDefsNs.artin_galois_exists_lem_16
  exact hq _ _ (Function.Iterate.rec p h0 hpd n)

private lemma polynomial_rings_mem_lem_22 (S : Subalgebra P.L Y.E) (l : ι) (n : ℕ) (hst : ∀ f ∈ S, Y.pd (.inr l) f ∈ S)
    (hl : Y.kernel (.inr l) ∈ S) (hj : ∀ j, Y.kernel (.inl j) ∈ S) : Y.artin_galois_exists_lem_16 l n ∈ S :=
  core_arithmetic_prop_of_sum_lem_42 l n (p := (· ∈ S)) hst (fun q _ hg => core_arithmetic_mem_lem_996 S q hg)
    (S.sub_mem hl (S.sum_mem fun j _ => S.smul_mem (hj j) _))

private lemma core_arithmetic_mem_lem_424 (𝒪 : WittSubspaceNs360 Y) {p q : 𝓑.WittSubspaceNs16 ⊕ ι} (h : q ≠ p) : Y.kernel q ∈ 𝒪.O (𝒪.pt p) :=
  𝒪.prop_fld_1478 q _ (fun e => h (𝒪.pt.injective e).symm) (𝒪.matrix_linear_ne_zero_lem_574 p)

private lemma core_arithmetic_mem_lem_764 (𝒪 : WittSubspaceNs360 Y) (p q : 𝓑.WittSubspaceNs16 ⊕ ι) :
    Y.polynomial_rings_exists_lem_18 p * Y.kernel q ∈ 𝒪.O (𝒪.pt p) := by
  by_cases h : q = p
  · subst h
    have e : Y.polynomial_rings_exists_lem_18 q * Y.kernel q = Y.polynomial_rings_exists_lem_18 q * (Y.kernel q - (Y.polynomial_rings_exists_lem_18 q)⁻¹) + 1 := by
      rw [mul_sub, mul_inv_cancel₀ (𝒪.prop_fld_988 q)]; ring
    rw [e]
    exact add_mem (mul_mem (𝒪.combinatorics_graph_mem_of_prime_lem_14 q) (𝒪.prop_fld_2198 q)) (one_mem _)
  · exact mul_mem (𝒪.combinatorics_graph_mem_of_prime_lem_14 p) (core_arithmetic_mem_lem_424 𝒪 h)

private lemma core_arithmetic_eq_zero_lem_998 (i : ι) : Y.pd (.inr i) (Y.polynomial_rings_exists_lem_18 (.inr i)) = -1 := by
  simp [ArtinGaloisDefsNs.polynomial_rings_exists_lem_18, Y.prop_fld_666, Y.prop_fld_2092, P.prop_fld_2364, 𝓑.prop_fld_716]

private lemma core_arithmetic_eq_zero_lem_630 (i : ι) (j : 𝓑.WittSubspaceNs16) : Y.pd (.inr i) (Y.polynomial_rings_exists_lem_18 (.inl j)) = 0 := by
  simp [ArtinGaloisDefsNs.polynomial_rings_exists_lem_18, Y.prop_fld_666, Y.prop_fld_2092, P.prop_fld_2364]

private lemma polynomial_rings_eq_lem_54 (D : Derivation k Y.E Y.E) (n : ℕ) (a b : Y.E) :
    (⇑D)^[n] (a + b) = (⇑D)^[n] a + (⇑D)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private lemma core_arithmetic_eq_lem_15836 (i : ι) (n : ℕ) :
    (Y.pd (.inr i))^[n] (Y.polynomial_rings_exists_lem_18 (.inr i))⁻¹ = n.factorial • (Y.polynomial_rings_exists_lem_18 (.inr i))⁻¹ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, Derivation.leibniz_pow, Derivation.leibniz_inv,
      core_arithmetic_eq_zero_lem_998]
    simp only [Nat.factorial_succ, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.add_sub_cancel, Nat.cast_succ]
    ring

private lemma matrix_det_ne_zero_lem_20 [CharZero k] (hF : LinIndepSubmoduleBijStruct) (hG : LinIndepMatrixDetStruct6) :
    (Matrix.of fun j b => suppCoeffDef P (.inl j) b).det ≠ 0 :=
  hG k K 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι) 𝓑.WittSubspaceNs16 P ⟨Sum.inl, Sum.inl_injective⟩ 𝓑.s (hF k K 𝓑).1

private lemma matrix_eq_lem_378 (l : ι) (j : 𝓑.WittSubspaceNs16) :
    sumDef_20 P l j = Matrix.vecMul (suppCoeffDef P (.inr l)) (Matrix.of fun j b => suppCoeffDef P (.inl j) b)⁻¹ j := by
  simp only [sumDef_20, Matrix.vecMul, dotProduct]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  simp [cont_has_deriv_mem_of_compact_lem, P.prop_fld_2364, 𝓑.prop_fld_716]

private lemma sum_eq_lem_2502 [CharZero k] (hF : LinIndepSubmoduleBijStruct) (hG : LinIndepMatrixDetStruct6) (l : ι) :
    ∑ j, sumDef_20 P l j • suppCoeffDef P (.inl j) = suppCoeffDef P (.inr l) := by
  have h : Matrix.vecMul (Matrix.vecMul (suppCoeffDef P (.inr l)) (Matrix.of fun j b => suppCoeffDef P (.inl j) b)⁻¹)
      (Matrix.of fun j b => suppCoeffDef P (.inl j) b) = suppCoeffDef P (.inr l) := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (matrix_det_ne_zero_lem_20 hF hG)),
      Matrix.vecMul_one]
  funext b
  rw [← congrFun h b]
  simp [Matrix.vecMul, dotProduct, matrix_eq_lem_378, Finset.sum_apply]

private lemma core_arithmetic_eq_lem_3016 {M : Type} [AddCommGroup M] [Module P.L M] (v : 𝓑.WittSubspaceNs16 ⊕ ι → M)
    (r : 𝓑.WittSubspaceNs16 ⊕ ι →₀ P.L) : (r.sum fun p c => c • v p) = Finsupp.linearCombination P.L v r :=
  (Finsupp.linearCombination_apply _ _).symm

private lemma sum_mem_lem_854 [CharZero k] (hF : LinIndepSubmoduleBijStruct) (hG : LinIndepMatrixDetStruct6) (𝒪 : WittSubspaceNs360 Y) (l : ι) :
    Y.kernel (.inr l) - ∑ j, sumDef_20 P l j • Y.kernel (.inl j) ∈ 𝒪.O 𝒪.inf := by
  have h := 𝒪.prop_fld_1440 (Finsupp.single (.inr l) 1 - ∑ j, Finsupp.single (.inl j) (sumDef_20 P l j))
  rw [core_arithmetic_eq_lem_3016, core_arithmetic_eq_lem_3016] at h
  simp only [map_sub, map_sum, Finsupp.linearCombination_single, one_smul] at h
  exact h.2 (sub_eq_zero.mpr (sum_eq_lem_2502 hF hG l).symm)

private lemma core_arithmetic_mem_lem_128 (𝒪 : WittSubspaceNs360 Y) (l : ι) (n : ℕ) (i : ι) :
    Y.artinGaloisDef_366 l n i ∈ 𝒪.O (𝒪.pt (.inr i)) := by
  have hj : ∀ j, Y.kernel (.inl j) ∈ 𝒪.O (𝒪.pt (.inr i)) := fun j => core_arithmetic_mem_lem_424 𝒪 Sum.inl_ne_inr
  by_cases hl : l = i
  · subst hl
    set A := Y.kernel (.inr l) - (Y.polynomial_rings_exists_lem_18 (.inr l))⁻¹ - ∑ j, sumDef_20 P l j • Y.kernel (.inl j)
    have hA : (Y.pd (.inr l))^[n] A ∈ 𝒪.O (𝒪.pt (.inr l)) :=
      Function.Iterate.rec (· ∈ 𝒪.O (𝒪.pt (.inr l)))
        (sub_mem (𝒪.prop_fld_2198 _) (sum_mem fun j _ => Subalgebra.smul_mem _ (hj j) _))
        (fun g hg => 𝒪.schemes_curves_eq_lem_248 _ _ g hg) n
    have key : Y.artinGaloisDef_366 l n l = ((n.factorial : ℚ)⁻¹) • (Y.pd (.inr l))^[n] A := by
      have hs : Y.kernel (.inr l) - ∑ j, sumDef_20 P l j • Y.kernel (.inl j) = A + (Y.polynomial_rings_exists_lem_18 (.inr l))⁻¹ := by
        simp only [A]; abel
      simp only [ArtinGaloisDefsNs.artinGaloisDef_366, ↓reduceIte]
      unfold ArtinGaloisDefsNs.artin_galois_exists_lem_16
      rw [hs, polynomial_rings_eq_lem_54, core_arithmetic_eq_lem_15836, smul_add, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_smul, add_sub_cancel_right]
    rw [key]
    exact core_arithmetic_mem_lem_996 _ _ hA
  · have e : Y.artinGaloisDef_366 l n i = Y.artin_galois_exists_lem_16 l n := by simp [ArtinGaloisDefsNs.artinGaloisDef_366, hl]
    rw [e]
    exact polynomial_rings_mem_lem_22 _ l n (fun f hf => 𝒪.schemes_curves_eq_lem_248 _ _ f hf) (core_arithmetic_mem_lem_424 𝒪 (by simpa using hl)) hj

private lemma core_arithmetic_mem_lem_730 [CharZero k] (hF : LinIndepSubmoduleBijStruct) (hG : LinIndepMatrixDetStruct6) (𝒪 : WittSubspaceNs360 Y) (l : ι) (n : ℕ)
    (v : 𝒪.Λ) (core_arithmetic_eq_lem_15176 : v ∉ Set.range 𝒪.pt) : Y.artin_galois_exists_lem_16 l n ∈ 𝒪.O v := by
  by_cases hinf : v = 𝒪.inf
  · subst hinf
    exact core_arithmetic_prop_of_sum_lem_42 l n (p := (· ∈ 𝒪.O 𝒪.inf)) (fun f hf => 𝒪.schemes_curves_eq_lem_248 _ _ f hf)
      (fun q _ hg => core_arithmetic_mem_lem_996 _ q hg) (sum_mem_lem_854 hF hG 𝒪 l)
  · have hk : ∀ p, Y.kernel p ∈ 𝒪.O v := fun p => 𝒪.prop_fld_1478 p v (fun e => core_arithmetic_eq_lem_15176 ⟨p, e.symm⟩) hinf
    exact polynomial_rings_mem_lem_22 _ l n (fun f hf => 𝒪.schemes_curves_eq_lem_248 _ _ f hf) (hk _) (fun j => hk _)

private lemma core_arithmetic_mem_lem_466 (𝒪 : WittSubspaceNs360 Y) (l : ι) (j : 𝓑.WittSubspaceNs16) :
    Y.artin_galois_exists_lem_16 l 0 + sumDef_20 P l j • (Y.polynomial_rings_exists_lem_18 (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  have e : Y.artin_galois_exists_lem_16 l 0 + sumDef_20 P l j • (Y.polynomial_rings_exists_lem_18 (.inl j))⁻¹ = Y.kernel (.inr l) -
      ∑ j' ∈ univ.erase j, sumDef_20 P l j' • Y.kernel (.inl j') -
      sumDef_20 P l j • (Y.kernel (.inl j) - (Y.polynomial_rings_exists_lem_18 (.inl j))⁻¹) := by
    simp only [ArtinGaloisDefsNs.artin_galois_exists_lem_16, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero, id]
    rw [← add_sum_erase _ _ (mem_univ j), smul_sub]
    abel
  rw [e]
  refine sub_mem (sub_mem (core_arithmetic_mem_lem_424 𝒪 Sum.inr_ne_inl) (sum_mem fun j' hj' => Subalgebra.smul_mem _ ?_ _))
    (Subalgebra.smul_mem _ (𝒪.prop_fld_2198 _) _)
  exact core_arithmetic_mem_lem_424 𝒪 (by simpa using ne_of_mem_erase hj')

private lemma core_arithmetic_mem_lem_126 (𝒪 : WittSubspaceNs360 Y) (l : ι) (n : ℕ) (j : 𝓑.WittSubspaceNs16) :
    Y.polynomial_rings_exists_lem_18 (.inl j) * Y.artin_galois_exists_lem_16 l n ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  refine core_arithmetic_prop_of_sum_lem_42 l n (p := fun g => Y.polynomial_rings_exists_lem_18 (.inl j) * g ∈ 𝒪.O (𝒪.pt (.inl j))) (fun g hg => ?_)
    (fun q g hg => ?_) ?_
  · have e : Y.polynomial_rings_exists_lem_18 (.inl j) * Y.pd (.inr l) g = Y.pd (.inr l) (Y.polynomial_rings_exists_lem_18 (.inl j) * g) := by
      rw [Derivation.leibniz, core_arithmetic_eq_zero_lem_630, smul_zero, add_zero, smul_eq_mul]
    rw [e]
    exact 𝒪.schemes_curves_eq_lem_248 _ _ _ hg
  · rw [mul_smul_comm]
    exact core_arithmetic_mem_lem_996 _ q hg
  · rw [mul_sub, mul_sum]
    refine sub_mem (core_arithmetic_mem_lem_764 𝒪 _ _) (sum_mem fun j' _ => ?_)
    rw [mul_smul_comm]
    exact Subalgebra.smul_mem _ (core_arithmetic_mem_lem_764 𝒪 _ _) _

private lemma coeff_abs_sum_mem_lem (𝒪 : WittSubspaceNs360 Y) (p : 𝓑.WittSubspaceNs16 ⊕ ι) : ∀ (m : ℕ) (F : Y.E), F ∈ 𝒪.O (𝒪.pt p) →
    (F - ∑ k ∈ range m, 𝒪.coeff p k F • Y.polynomial_rings_exists_lem_18 p ^ k) / Y.polynomial_rings_exists_lem_18 p ^ m ∈ 𝒪.O (𝒪.pt p)
  | 0, F, hF => by simpa using hF
  | m + 1, F, hF => by
    have coeff_ne_zero_of_val_lem := 𝒪.prop_fld_988 p
    set c := 𝒪.coeff p 0 F
    have hc : algebraMap P.L Y.E c ∈ 𝒪.O (𝒪.pt p) := Subalgebra.algebraMap_mem _ c
    have hFc : F - algebraMap P.L Y.E c ∈ 𝒪.O (𝒪.pt p) := sub_mem hF hc
    have hsub : (⟨_, hFc⟩ : 𝒪.O (𝒪.pt p)) = ⟨F, hF⟩ - algebraMap P.L _ c := Subtype.ext rfl
    have h_step_hyp_46388 : PowerSeries.constantCoeff (𝒪.sumDef_340 p ⟨_, hFc⟩) = 0 := by
      rw [hsub, map_sub, AlgHom.commutes, PowerSeries.algebraMap_apply, map_sub, PowerSeries.constantCoeff_C]
      simp [c, WittSubspaceNs360.coeff, hF]
    set G := (F - algebraMap P.L Y.E c) / Y.polynomial_rings_exists_lem_18 p
    have hG : G ∈ 𝒪.O (𝒪.pt p) := 𝒪.div_mem p ⟨_, hFc⟩ h_step_hyp_46388
    have hmul : (⟨G, hG⟩ : 𝒪.O (𝒪.pt p)) * ⟨_, 𝒪.combinatorics_graph_mem_of_prime_lem_14 p⟩ = ⟨F, hF⟩ - algebraMap P.L _ c :=
      Subtype.ext (by simp [G, div_mul_cancel₀ _ coeff_ne_zero_of_val_lem])
    have hcoeff : ∀ k, 𝒪.coeff p k G = 𝒪.coeff p (k + 1) F := by
      intro k
      have h := congrArg (fun φ => PowerSeries.coeff (k + 1) φ) (congrArg (𝒪.sumDef_340 p) hmul)
      simp only [map_mul, 𝒪.prop_fld_228, PowerSeries.coeff_succ_mul_X, map_sub, AlgHom.commutes,
        PowerSeries.algebraMap_apply, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, sub_zero] at h
      simp only [WittSubspaceNs360.coeff, hG, hF, ↓reduceDIte]
      simpa using h
    have ih := coeff_abs_sum_mem_lem 𝒪 p m G hG
    simp only [hcoeff] at ih
    have e : (F - ∑ k ∈ range (m + 1), 𝒪.coeff p k F • Y.polynomial_rings_exists_lem_18 p ^ k) / Y.polynomial_rings_exists_lem_18 p ^ (m + 1) =
        (G - ∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.polynomial_rings_exists_lem_18 p ^ k) / Y.polynomial_rings_exists_lem_18 p ^ m := by
      have hnum : F - (∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.polynomial_rings_exists_lem_18 p ^ (k + 1) + algebraMap P.L Y.E c) =
          Y.polynomial_rings_exists_lem_18 p * (G - ∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.polynomial_rings_exists_lem_18 p ^ k) := by
        rw [mul_sub, mul_sum]
        simp only [mul_smul_comm, ← pow_succ', G, mul_div_cancel₀ _ coeff_ne_zero_of_val_lem]
        abel
      rw [sum_range_succ', pow_zero, ← Algebra.algebraMap_eq_smul_one, hnum, pow_succ', mul_div_mul_left _ _ coeff_ne_zero_of_val_lem]
    rw [e]
    exact ih

private lemma coeff_sum_mem_lem_20 (𝒪 : WittSubspaceNs360 Y) (i : ι) (m : ℕ) (f : Y.E)
    (hf : Y.polynomial_rings_exists_lem_18 (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) :
    f - ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.polynomial_rings_exists_lem_18 (.inr i) ^ m * f) • (Y.polynomial_rings_exists_lem_18 (.inr i))⁻¹ ^ (n + 1)
      ∈ 𝒪.O (𝒪.pt (.inr i)) := by
  have coeff_ne_zero_of_val_lem := 𝒪.prop_fld_988 (.inr i)
  have h := coeff_abs_sum_mem_lem 𝒪 (.inr i) m _ hf
  set a := fun k => 𝒪.coeff (.inr i) k (Y.polynomial_rings_exists_lem_18 (.inr i) ^ m * f)
  have e : ∑ n ∈ range m, a (m - 1 - n) • (Y.polynomial_rings_exists_lem_18 (.inr i))⁻¹ ^ (n + 1) =
      ∑ k ∈ range m, a k • Y.polynomial_rings_exists_lem_18 (.inr i) ^ k / Y.polynomial_rings_exists_lem_18 (.inr i) ^ m := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k < m := mem_range.mp hk
    have h1 : m - 1 - (m - 1 - k) = k := by omega
    have h2 : m - 1 - k + 1 = m - k := by omega
    rw [h1, h2, smul_div_assoc, inv_pow, pow_sub₀ _ coeff_ne_zero_of_val_lem hk'.le]
    field_simp
  rw [e, ← sum_div, ← mul_div_cancel_left₀ f (pow_ne_zero m coeff_ne_zero_of_val_lem), ← sub_div]
  simpa [a] using h

private lemma coeff_sum_mem_lem [CharZero k] (hF : LinIndepSubmoduleBijStruct) (hG : LinIndepMatrixDetStruct6) (𝒪 : WittSubspaceNs360 Y) (I : Finset ι) (m : ℕ)
    (f : Y.E) (core_arithmetic_eq_lem_15176 : ∀ v, v ∉ Set.range 𝒪.pt → f ∈ 𝒪.O v)
    (hq : ∀ j, Y.polynomial_rings_exists_lem_18 (.inl j) * f ∈ 𝒪.O (𝒪.pt (.inl j))) (hout : ∀ i ∉ I, f ∈ 𝒪.O (𝒪.pt (.inr i)))
    (core_arithmetic_prop_lem_2620 : ∀ i ∈ I, Y.polynomial_rings_exists_lem_18 (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) : ∃ c : P.L, f = algebraMap P.L Y.E c +
      ∑ i ∈ I, ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.polynomial_rings_exists_lem_18 (.inr i) ^ m * f) • Y.artin_galois_exists_lem_16 i n := by
  set a : ι → ℕ → P.L := fun i n => 𝒪.coeff (.inr i) (m - 1 - n) (Y.polynomial_rings_exists_lem_18 (.inr i) ^ m * f)
  set g := f - ∑ i ∈ I, ∑ n ∈ range m, a i n • Y.artin_galois_exists_lem_16 i n with hg
  have h_step_hyp_59630 : ∀ i i' n, i' ≠ i → Y.artin_galois_exists_lem_16 i' n ∈ 𝒪.O (𝒪.pt (.inr i)) := fun i i' n h => by
    have e : Y.artinGaloisDef_366 i' n i = Y.artin_galois_exists_lem_16 i' n := by simp [ArtinGaloisDefsNs.artinGaloisDef_366, h]
    exact e ▸ core_arithmetic_mem_lem_128 𝒪 i' n i
  have hgx : ∀ i, g ∈ 𝒪.O (𝒪.pt (.inr i)) := by
    intro i
    by_cases hi : i ∈ I
    · have e : g = (f - ∑ n ∈ range m, a i n • (Y.polynomial_rings_exists_lem_18 (.inr i))⁻¹ ^ (n + 1)) -
          ∑ n ∈ range m, a i n • Y.artinGaloisDef_366 i n i - ∑ i' ∈ I.erase i, ∑ n ∈ range m, a i' n • Y.artin_galois_exists_lem_16 i' n := by
        rw [hg, ← add_sum_erase _ _ hi]
        simp only [ArtinGaloisDefsNs.artinGaloisDef_366, ↓reduceIte, smul_sub, sum_sub_distrib]
        abel
      rw [e]
      refine sub_mem (sub_mem (coeff_sum_mem_lem_20 𝒪 i m f (core_arithmetic_prop_lem_2620 i hi))
        (sum_mem fun n _ => Subalgebra.smul_mem _ (core_arithmetic_mem_lem_128 𝒪 i n i) _))
        (sum_mem fun i' hi' => sum_mem fun n _ => Subalgebra.smul_mem _ (h_step_hyp_59630 i i' n (ne_of_mem_erase hi')) _)
    · exact sub_mem (hout i hi) (sum_mem fun i' hi' => sum_mem fun n _ =>
        Subalgebra.smul_mem _ (h_step_hyp_59630 i i' n (fun e => hi (e ▸ hi'))) _)
  have h_step_hyp_15664 : ∀ v, v ∉ Set.range 𝒪.pt → g ∈ 𝒪.O v := fun v h =>
    sub_mem (core_arithmetic_eq_lem_15176 v h) (sum_mem fun i _ => sum_mem fun n _ =>
      Subalgebra.smul_mem _ (core_arithmetic_mem_lem_730 hF hG 𝒪 i n v h) _)
  have hgq : ∀ j, Y.polynomial_rings_exists_lem_18 (.inl j) * g ∈ 𝒪.O (𝒪.pt (.inl j)) := by
    intro j
    rw [hg, mul_sub, mul_sum]
    refine sub_mem (hq j) (sum_mem fun i _ => ?_)
    rw [mul_sum]
    refine sum_mem fun n _ => ?_
    rw [mul_smul_comm]
    exact Subalgebra.smul_mem _ (core_arithmetic_mem_lem_126 𝒪 i n j) _
  set r : 𝓑.WittSubspaceNs16 → P.L := fun j => 𝒪.coeff (.inl j) 0 (Y.polynomial_rings_exists_lem_18 (.inl j) * g)
  set h := g - ∑ j, r j • Y.kernel (.inl j) with hh
  have hfin : ∀ l, l ≠ 𝒪.inf → h ∈ 𝒪.O l := by
    intro l hl
    by_cases hr : l ∈ Set.range 𝒪.pt
    · obtain ⟨p, rfl⟩ := hr
      cases p with
      | inr i => exact sub_mem (hgx i) (sum_mem fun j _ => Subalgebra.smul_mem _ (core_arithmetic_mem_lem_424 𝒪 Sum.inl_ne_inr) _)
      | inl j =>
        have h1 := coeff_abs_sum_mem_lem 𝒪 (.inl j) 1 _ (hgq j)
        have e : h = (Y.polynomial_rings_exists_lem_18 (.inl j) * g - ∑ k ∈ range 1, 𝒪.coeff (.inl j) k (Y.polynomial_rings_exists_lem_18 (.inl j) * g) •
            Y.polynomial_rings_exists_lem_18 (.inl j) ^ k) / Y.polynomial_rings_exists_lem_18 (.inl j) ^ 1 - r j • (Y.kernel (.inl j) - (Y.polynomial_rings_exists_lem_18 (.inl j))⁻¹) -
            ∑ j' ∈ univ.erase j, r j' • Y.kernel (.inl j') := by
          have coeff_ne_zero_of_val_lem := 𝒪.prop_fld_988 (.inl j)
          rw [hh, ← add_sum_erase _ _ (mem_univ j)]
          simp only [sum_range_one, pow_zero, pow_one, sub_div, mul_div_cancel_left₀ _ coeff_ne_zero_of_val_lem, smul_sub, r]
          rw [smul_div_assoc, one_div]
          abel
        rw [e]
        refine sub_mem (sub_mem h1 (Subalgebra.smul_mem _ (𝒪.prop_fld_2198 _) _)) (sum_mem fun j' hj' => ?_)
        exact Subalgebra.smul_mem _ (core_arithmetic_mem_lem_424 𝒪 (by simpa using ne_of_mem_erase hj')) _
    · exact sub_mem (h_step_hyp_15664 l hr) (sum_mem fun j _ =>
        Subalgebra.smul_mem _ (𝒪.prop_fld_1478 _ l (fun e => hr ⟨_, e.symm⟩) hl) _)
  have hinf : 𝒪.inf ∉ Set.range 𝒪.pt := fun ⟨p, hp⟩ => 𝒪.matrix_linear_ne_zero_lem_574 p hp
  have hlc : Finsupp.linearCombination P.L Y.kernel (∑ j, Finsupp.single (.inl j) (r j)) =
      ∑ j, r j • Y.kernel (.inl j) := by
    simp only [map_sum, Finsupp.linearCombination_single]
  obtain ⟨c, hc⟩ := 𝒪.inf_split (∑ j, Finsupp.single (.inl j) (r j)) h hfin
    (by rw [core_arithmetic_eq_lem_3016, hlc, hh, add_sub_cancel]; exact h_step_hyp_15664 _ hinf)
  have abelianHeightsDef_556 := (𝒪.prop_fld_1440 (∑ j, Finsupp.single (.inl j) (r j))).1 (by
    rw [core_arithmetic_eq_lem_3016, hlc]
    have e : ∑ j, r j • Y.kernel (.inl j) = g - algebraMap P.L Y.E c := by rw [hc, hh]; abel
    rw [e]
    exact sub_mem (h_step_hyp_15664 _ hinf) (Subalgebra.algebraMap_mem _ c))
  rw [core_arithmetic_eq_lem_3016] at abelianHeightsDef_556
  simp only [map_sum, Finsupp.linearCombination_single] at abelianHeightsDef_556
  have hr0 : r = 0 := by
    have hM : Matrix.vecMul r (Matrix.of fun j b => suppCoeffDef P (.inl j) b) = 0 := by
      funext b
      have := congrFun abelianHeightsDef_556 b
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this
    have h2 := congrArg (fun w => Matrix.vecMul w (Matrix.of fun j b => suppCoeffDef P (.inl j) b)⁻¹) hM
    simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h2
    rwa [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (matrix_det_ne_zero_lem_20 hF hG)), Matrix.vecMul_one] at h2
  refine ⟨c, ?_⟩
  have matrix_linear_mem_lem_2216 : g = algebraMap P.L Y.E c := by
    rw [hc, hh, hr0]
    simp
  rw [← matrix_linear_mem_lem_2216, hg]
  abel

theorem core_arithmetic_eq_lem_23346 : IsArtinGaloisEqPred882 := by
  intro hF hG k K _ _ _ _ 𝓑 ι _ P Y 𝒪
  exact ⟨fun l n i => core_arithmetic_mem_lem_128 𝒪 l n i, fun l n v core_arithmetic_eq_lem_15176 => core_arithmetic_mem_lem_730 hF hG 𝒪 l n v core_arithmetic_eq_lem_15176,
    fun l j => core_arithmetic_mem_lem_466 𝒪 l j, coeff_sum_mem_lem hF hG 𝒪⟩

end Corollaries.Curves
