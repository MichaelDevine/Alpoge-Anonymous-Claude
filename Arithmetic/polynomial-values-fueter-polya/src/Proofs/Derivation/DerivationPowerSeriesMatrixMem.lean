module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly112

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} {Y : AuxNs447 P}

private lemma mem_of_subalgebra_lem_21 (S : Subalgebra P.L Y.E) (q : ℚ) {g : Y.E} (hg : g ∈ S) : q • g ∈ S := by
  have h : q • g = (q : P.L) • g := by
    rw [Rat.smul_def, Algebra.smul_def, map_ratCast]
  rw [h]
  exact S.smul_mem hg _

private lemma of_sum_lem_15 (l : ι) (n : ℕ) {p : Y.E → Prop} (hpd : ∀ g, p g → p (Y.pd (.inr l) g))
    (hq : ∀ (q : ℚ) g, p g → p (q • g))
    (h0 : p (Y.kernel (.inr l) - ∑ j, auxDef_189 P l j • Y.kernel (.inl j))) : p (Y.aux_sym_308 l n) := by
  unfold AuxNs447.aux_sym_308
  exact hq _ _ (Function.Iterate.rec p h0 hpd n)

private lemma aux_sym_622 (S : Subalgebra P.L Y.E) (l : ι) (n : ℕ) (hst : ∀ f ∈ S, Y.pd (.inr l) f ∈ S)
    (hl : Y.kernel (.inr l) ∈ S) (hj : ∀ j, Y.kernel (.inl j) ∈ S) : Y.aux_sym_308 l n ∈ S :=
  of_sum_lem_15 l n (p := (· ∈ S)) hst (fun q _ hg => mem_of_subalgebra_lem_21 S q hg)
    (S.sub_mem hl (S.sum_mem fun j _ => S.smul_mem (hj j) _))

private lemma aux_mem_lem_861 (𝒪 : AuxNs2209 Y) {p q : 𝓑.AuxNs73 ⊕ ι} (h : q ≠ p) : Y.kernel q ∈ 𝒪.O (𝒪.pt p) :=
  𝒪.fld_1873 q _ (fun e => h (𝒪.pt.injective e).symm) (𝒪.aux_sym_7459 p)

private lemma aux_mem_lem_1610 (𝒪 : AuxNs2209 Y) (p q : 𝓑.AuxNs73 ⊕ ι) :
    Y.aux_sym_350 p * Y.kernel q ∈ 𝒪.O (𝒪.pt p) := by
  by_cases h : q = p
  · subst h
    have e : Y.aux_sym_350 q * Y.kernel q = Y.aux_sym_350 q * (Y.kernel q - (Y.aux_sym_350 q)⁻¹) + 1 := by
      rw [mul_sub, mul_inv_cancel₀ (𝒪.fld_1275 q)]; ring
    rw [e]
    exact add_mem (mul_mem (𝒪.aux_sym_5673 q) (𝒪.fld_2741 q)) (one_mem _)
  · exact mul_mem (𝒪.aux_sym_5673 p) (aux_mem_lem_861 𝒪 h)

private lemma aux_eq_lem_15445 (i : ι) : Y.pd (.inr i) (Y.aux_sym_350 (.inr i)) = -1 := by
  simp [AuxNs447.aux_sym_350, Y.fld_897, Y.alg_hom_fld_35, P.fld_2950, 𝓑.fld_969]

private lemma aux_lem_19936 (i : ι) (j : 𝓑.AuxNs73) : Y.pd (.inr i) (Y.aux_sym_350 (.inl j)) = 0 := by
  simp [AuxNs447.aux_sym_350, Y.fld_897, Y.alg_hom_fld_35, P.fld_2950]

private lemma aux_eq_lem_148 (D : Derivation k Y.E Y.E) (n : ℕ) (a b : Y.E) :
    (⇑D)^[n] (a + b) = (⇑D)^[n] a + (⇑D)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private lemma aux_eq_lem_10216 (i : ι) (n : ℕ) :
    (Y.pd (.inr i))^[n] (Y.aux_sym_350 (.inr i))⁻¹ = n.factorial • (Y.aux_sym_350 (.inr i))⁻¹ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, Derivation.leibniz_pow, Derivation.leibniz_inv,
      aux_eq_lem_15445]
    simp only [Nat.factorial_succ, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.add_sub_cancel, Nat.cast_succ]
    ring

private lemma matrix_det_ne_zero_lem_8 [CharZero k] (hF : kaehlerSubmoduleLinIndepDef_2) (hG : derivationMatrixDetDef_22) :
    (Matrix.of fun j b => aux_sym_317 P (.inl j) b).det ≠ 0 :=
  hG k K 𝓑.D (𝓑.AuxNs73 ⊕ ι) 𝓑.AuxNs73 P ⟨Sum.inl, Sum.inl_injective⟩ 𝓑.s (hF k K 𝓑).1

private lemma aux_eq_lem_2048 (l : ι) (j : 𝓑.AuxNs73) :
    auxDef_189 P l j = Matrix.vecMul (aux_sym_317 P (.inr l)) (Matrix.of fun j b => aux_sym_317 P (.inl j) b)⁻¹ j := by
  simp only [auxDef_189, Matrix.vecMul, dotProduct]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  simp [aux_decl_104, P.fld_2950, 𝓑.fld_969]

private lemma sum_eq_lem_888 [CharZero k] (hF : kaehlerSubmoduleLinIndepDef_2) (hG : derivationMatrixDetDef_22) (l : ι) :
    ∑ j, auxDef_189 P l j • aux_sym_317 P (.inl j) = aux_sym_317 P (.inr l) := by
  have h : Matrix.vecMul (Matrix.vecMul (aux_sym_317 P (.inr l)) (Matrix.of fun j b => aux_sym_317 P (.inl j) b)⁻¹)
      (Matrix.of fun j b => aux_sym_317 P (.inl j) b) = aux_sym_317 P (.inr l) := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (matrix_det_ne_zero_lem_8 hF hG)),
      Matrix.vecMul_one]
  funext b
  rw [← congrFun h b]
  simp [Matrix.vecMul, dotProduct, aux_eq_lem_2048, Finset.sum_apply]

private lemma finsupp_sum_eq_lem_8 {M : Type} [AddCommGroup M] [Module P.L M] (v : 𝓑.AuxNs73 ⊕ ι → M)
    (r : 𝓑.AuxNs73 ⊕ ι →₀ P.L) : (r.sum fun p c => c • v p) = Finsupp.linearCombination P.L v r :=
  (Finsupp.linearCombination_apply _ _).symm

private lemma sum_mem_lem_21 [CharZero k] (hF : kaehlerSubmoduleLinIndepDef_2) (hG : derivationMatrixDetDef_22) (𝒪 : AuxNs2209 Y) (l : ι) :
    Y.kernel (.inr l) - ∑ j, auxDef_189 P l j • Y.kernel (.inl j) ∈ 𝒪.O 𝒪.inf := by
  have h := 𝒪.sum_fld_6 (Finsupp.single (.inr l) 1 - ∑ j, Finsupp.single (.inl j) (auxDef_189 P l j))
  rw [finsupp_sum_eq_lem_8, finsupp_sum_eq_lem_8] at h
  simp only [map_sub, map_sum, Finsupp.linearCombination_single, one_smul] at h
  exact h.2 (sub_eq_zero.mpr (sum_eq_lem_888 hF hG l).symm)

private lemma aux_mem_lem_204 (𝒪 : AuxNs2209 Y) (l : ι) (n : ℕ) (i : ι) :
    Y.auxDef_2833 l n i ∈ 𝒪.O (𝒪.pt (.inr i)) := by
  have hj : ∀ j, Y.kernel (.inl j) ∈ 𝒪.O (𝒪.pt (.inr i)) := fun j => aux_mem_lem_861 𝒪 Sum.inl_ne_inr
  by_cases hl : l = i
  · subst hl
    set A := Y.kernel (.inr l) - (Y.aux_sym_350 (.inr l))⁻¹ - ∑ j, auxDef_189 P l j • Y.kernel (.inl j)
    have hA : (Y.pd (.inr l))^[n] A ∈ 𝒪.O (𝒪.pt (.inr l)) :=
      Function.Iterate.rec (· ∈ 𝒪.O (𝒪.pt (.inr l)))
        (sub_mem (𝒪.fld_2741 _) (sum_mem fun j _ => Subalgebra.smul_mem _ (hj j) _))
        (fun g hg => 𝒪.aux_sym_940 _ _ g hg) n
    have key : Y.auxDef_2833 l n l = ((n.factorial : ℚ)⁻¹) • (Y.pd (.inr l))^[n] A := by
      have hs : Y.kernel (.inr l) - ∑ j, auxDef_189 P l j • Y.kernel (.inl j) = A + (Y.aux_sym_350 (.inr l))⁻¹ := by
        simp only [A]; abel
      simp only [AuxNs447.auxDef_2833, ↓reduceIte]
      unfold AuxNs447.aux_sym_308
      rw [hs, aux_eq_lem_148, aux_eq_lem_10216, smul_add, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_smul, add_sub_cancel_right]
    rw [key]
    exact mem_of_subalgebra_lem_21 _ _ hA
  · have e : Y.auxDef_2833 l n i = Y.aux_sym_308 l n := by simp [AuxNs447.auxDef_2833, hl]
    rw [e]
    exact aux_sym_622 _ l n (fun f hf => 𝒪.aux_sym_940 _ _ f hf) (aux_mem_lem_861 𝒪 (by simpa using hl)) hj

private lemma aux_mem_lem_1551 [CharZero k] (hF : kaehlerSubmoduleLinIndepDef_2) (hG : derivationMatrixDetDef_22) (𝒪 : AuxNs2209 Y) (l : ι) (n : ℕ)
    (v : 𝒪.Λ) (aux_sym_6589 : v ∉ Set.range 𝒪.pt) : Y.aux_sym_308 l n ∈ 𝒪.O v := by
  by_cases hinf : v = 𝒪.inf
  · subst hinf
    exact of_sum_lem_15 l n (p := (· ∈ 𝒪.O 𝒪.inf)) (fun f hf => 𝒪.aux_sym_940 _ _ f hf)
      (fun q _ hg => mem_of_subalgebra_lem_21 _ q hg) (sum_mem_lem_21 hF hG 𝒪 l)
  · have hk : ∀ p, Y.kernel p ∈ 𝒪.O v := fun p => 𝒪.fld_1873 p v (fun e => aux_sym_6589 ⟨p, e.symm⟩) hinf
    exact aux_sym_622 _ l n (fun f hf => 𝒪.aux_sym_940 _ _ f hf) (hk _) (fun j => hk _)

private lemma aux_mem_lem_956 (𝒪 : AuxNs2209 Y) (l : ι) (j : 𝓑.AuxNs73) :
    Y.aux_sym_308 l 0 + auxDef_189 P l j • (Y.aux_sym_350 (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  have e : Y.aux_sym_308 l 0 + auxDef_189 P l j • (Y.aux_sym_350 (.inl j))⁻¹ = Y.kernel (.inr l) -
      ∑ j' ∈ univ.erase j, auxDef_189 P l j' • Y.kernel (.inl j') -
      auxDef_189 P l j • (Y.kernel (.inl j) - (Y.aux_sym_350 (.inl j))⁻¹) := by
    simp only [AuxNs447.aux_sym_308, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero, id]
    rw [← add_sum_erase _ _ (mem_univ j), smul_sub]
    abel
  rw [e]
  refine sub_mem (sub_mem (aux_mem_lem_861 𝒪 Sum.inr_ne_inl) (sum_mem fun j' hj' => Subalgebra.smul_mem _ ?_ _))
    (Subalgebra.smul_mem _ (𝒪.fld_2741 _) _)
  exact aux_mem_lem_861 𝒪 (by simpa using ne_of_mem_erase hj')

private lemma aux_mem_lem_202 (𝒪 : AuxNs2209 Y) (l : ι) (n : ℕ) (j : 𝓑.AuxNs73) :
    Y.aux_sym_350 (.inl j) * Y.aux_sym_308 l n ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  refine of_sum_lem_15 l n (p := fun g => Y.aux_sym_350 (.inl j) * g ∈ 𝒪.O (𝒪.pt (.inl j))) (fun g hg => ?_)
    (fun q g hg => ?_) ?_
  · have e : Y.aux_sym_350 (.inl j) * Y.pd (.inr l) g = Y.pd (.inr l) (Y.aux_sym_350 (.inl j) * g) := by
      rw [Derivation.leibniz, aux_lem_19936, smul_zero, add_zero, smul_eq_mul]
    rw [e]
    exact 𝒪.aux_sym_940 _ _ _ hg
  · rw [mul_smul_comm]
    exact mem_of_subalgebra_lem_21 _ q hg
  · rw [mul_sub, mul_sum]
    refine sub_mem (aux_mem_lem_1610 𝒪 _ _) (sum_mem fun j' _ => ?_)
    rw [mul_smul_comm]
    exact Subalgebra.smul_mem _ (aux_mem_lem_1610 𝒪 _ _) _

private lemma coeff_sum_mem_lem_8 (𝒪 : AuxNs2209 Y) (p : 𝓑.AuxNs73 ⊕ ι) : ∀ (m : ℕ) (F : Y.E), F ∈ 𝒪.O (𝒪.pt p) →
    (F - ∑ k ∈ range m, 𝒪.coeff p k F • Y.aux_sym_350 p ^ k) / Y.aux_sym_350 p ^ m ∈ 𝒪.O (𝒪.pt p)
  | 0, F, hF => by simpa using hF
  | m + 1, F, hF => by
    have aux_sym_8036 := 𝒪.fld_1275 p
    set c := 𝒪.coeff p 0 F
    have hc : algebraMap P.L Y.E c ∈ 𝒪.O (𝒪.pt p) := Subalgebra.algebraMap_mem _ c
    have hFc : F - algebraMap P.L Y.E c ∈ 𝒪.O (𝒪.pt p) := sub_mem hF hc
    have hsub : (⟨_, hFc⟩ : 𝒪.O (𝒪.pt p)) = ⟨F, hF⟩ - algebraMap P.L _ c := Subtype.ext rfl
    have h_step_40974 : PowerSeries.constantCoeff (𝒪.aux_sym_5695 p ⟨_, hFc⟩) = 0 := by
      rw [hsub, map_sub, AlgHom.commutes, PowerSeries.algebraMap_apply, map_sub, PowerSeries.constantCoeff_C]
      simp [c, AuxNs2209.coeff, hF]
    set G := (F - algebraMap P.L Y.E c) / Y.aux_sym_350 p
    have hG : G ∈ 𝒪.O (𝒪.pt p) := 𝒪.div_mem p ⟨_, hFc⟩ h_step_40974
    have hmul : (⟨G, hG⟩ : 𝒪.O (𝒪.pt p)) * ⟨_, 𝒪.aux_sym_5673 p⟩ = ⟨F, hF⟩ - algebraMap P.L _ c :=
      Subtype.ext (by simp [G, div_mul_cancel₀ _ aux_sym_8036])
    have hcoeff : ∀ k, 𝒪.coeff p k G = 𝒪.coeff p (k + 1) F := by
      intro k
      have h := congrArg (fun φ => PowerSeries.coeff (k + 1) φ) (congrArg (𝒪.aux_sym_5695 p) hmul)
      simp only [map_mul, 𝒪.power_series_fld, PowerSeries.coeff_succ_mul_X, map_sub, AlgHom.commutes,
        PowerSeries.algebraMap_apply, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, sub_zero] at h
      simp only [AuxNs2209.coeff, hG, hF, ↓reduceDIte]
      simpa using h
    have ih := coeff_sum_mem_lem_8 𝒪 p m G hG
    simp only [hcoeff] at ih
    have e : (F - ∑ k ∈ range (m + 1), 𝒪.coeff p k F • Y.aux_sym_350 p ^ k) / Y.aux_sym_350 p ^ (m + 1) =
        (G - ∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.aux_sym_350 p ^ k) / Y.aux_sym_350 p ^ m := by
      have hnum : F - (∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.aux_sym_350 p ^ (k + 1) + algebraMap P.L Y.E c) =
          Y.aux_sym_350 p * (G - ∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.aux_sym_350 p ^ k) := by
        rw [mul_sub, mul_sum]
        simp only [mul_smul_comm, ← pow_succ', G, mul_div_cancel₀ _ aux_sym_8036]
        abel
      rw [sum_range_succ', pow_zero, ← Algebra.algebraMap_eq_smul_one, hnum, pow_succ', mul_div_mul_left _ _ aux_sym_8036]
    rw [e]
    exact ih

private lemma coeff_sum_mem_lem_3 (𝒪 : AuxNs2209 Y) (i : ι) (m : ℕ) (f : Y.E)
    (hf : Y.aux_sym_350 (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) :
    f - ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.aux_sym_350 (.inr i) ^ m * f) • (Y.aux_sym_350 (.inr i))⁻¹ ^ (n + 1)
      ∈ 𝒪.O (𝒪.pt (.inr i)) := by
  have aux_sym_8036 := 𝒪.fld_1275 (.inr i)
  have h := coeff_sum_mem_lem_8 𝒪 (.inr i) m _ hf
  set a := fun k => 𝒪.coeff (.inr i) k (Y.aux_sym_350 (.inr i) ^ m * f)
  have e : ∑ n ∈ range m, a (m - 1 - n) • (Y.aux_sym_350 (.inr i))⁻¹ ^ (n + 1) =
      ∑ k ∈ range m, a k • Y.aux_sym_350 (.inr i) ^ k / Y.aux_sym_350 (.inr i) ^ m := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k < m := mem_range.mp hk
    have h1 : m - 1 - (m - 1 - k) = k := by omega
    have h2 : m - 1 - k + 1 = m - k := by omega
    rw [h1, h2, smul_div_assoc, inv_pow, pow_sub₀ _ aux_sym_8036 hk'.le]
    field_simp
  rw [e, ← sum_div, ← mul_div_cancel_left₀ f (pow_ne_zero m aux_sym_8036), ← sub_div]
  simpa [a] using h

private lemma alg_hom_coeff_eq_of_finset_lem [CharZero k] (hF : kaehlerSubmoduleLinIndepDef_2) (hG : derivationMatrixDetDef_22) (𝒪 : AuxNs2209 Y) (I : Finset ι) (m : ℕ)
    (f : Y.E) (aux_sym_6589 : ∀ v, v ∉ Set.range 𝒪.pt → f ∈ 𝒪.O v)
    (hq : ∀ j, Y.aux_sym_350 (.inl j) * f ∈ 𝒪.O (𝒪.pt (.inl j))) (hout : ∀ i ∉ I, f ∈ 𝒪.O (𝒪.pt (.inr i)))
    (aux_sym_7472 : ∀ i ∈ I, Y.aux_sym_350 (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) : ∃ c : P.L, f = algebraMap P.L Y.E c +
      ∑ i ∈ I, ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.aux_sym_350 (.inr i) ^ m * f) • Y.aux_sym_308 i n := by
  set a : ι → ℕ → P.L := fun i n => 𝒪.coeff (.inr i) (m - 1 - n) (Y.aux_sym_350 (.inr i) ^ m * f)
  set g := f - ∑ i ∈ I, ∑ n ∈ range m, a i n • Y.aux_sym_308 i n with hg
  have h_step_52772 : ∀ i i' n, i' ≠ i → Y.aux_sym_308 i' n ∈ 𝒪.O (𝒪.pt (.inr i)) := fun i i' n h => by
    have e : Y.auxDef_2833 i' n i = Y.aux_sym_308 i' n := by simp [AuxNs447.auxDef_2833, h]
    exact e ▸ aux_mem_lem_204 𝒪 i' n i
  have hgx : ∀ i, g ∈ 𝒪.O (𝒪.pt (.inr i)) := by
    intro i
    by_cases hi : i ∈ I
    · have e : g = (f - ∑ n ∈ range m, a i n • (Y.aux_sym_350 (.inr i))⁻¹ ^ (n + 1)) -
          ∑ n ∈ range m, a i n • Y.auxDef_2833 i n i - ∑ i' ∈ I.erase i, ∑ n ∈ range m, a i' n • Y.aux_sym_308 i' n := by
        rw [hg, ← add_sum_erase _ _ hi]
        simp only [AuxNs447.auxDef_2833, ↓reduceIte, smul_sub, sum_sub_distrib]
        abel
      rw [e]
      refine sub_mem (sub_mem (coeff_sum_mem_lem_3 𝒪 i m f (aux_sym_7472 i hi))
        (sum_mem fun n _ => Subalgebra.smul_mem _ (aux_mem_lem_204 𝒪 i n i) _))
        (sum_mem fun i' hi' => sum_mem fun n _ => Subalgebra.smul_mem _ (h_step_52772 i i' n (ne_of_mem_erase hi')) _)
    · exact sub_mem (hout i hi) (sum_mem fun i' hi' => sum_mem fun n _ =>
        Subalgebra.smul_mem _ (h_step_52772 i i' n (fun e => hi (e ▸ hi'))) _)
  have h_step_13826 : ∀ v, v ∉ Set.range 𝒪.pt → g ∈ 𝒪.O v := fun v h =>
    sub_mem (aux_sym_6589 v h) (sum_mem fun i _ => sum_mem fun n _ =>
      Subalgebra.smul_mem _ (aux_mem_lem_1551 hF hG 𝒪 i n v h) _)
  have hgq : ∀ j, Y.aux_sym_350 (.inl j) * g ∈ 𝒪.O (𝒪.pt (.inl j)) := by
    intro j
    rw [hg, mul_sub, mul_sum]
    refine sub_mem (hq j) (sum_mem fun i _ => ?_)
    rw [mul_sum]
    refine sum_mem fun n _ => ?_
    rw [mul_smul_comm]
    exact Subalgebra.smul_mem _ (aux_mem_lem_202 𝒪 i n j) _
  set r : 𝓑.AuxNs73 → P.L := fun j => 𝒪.coeff (.inl j) 0 (Y.aux_sym_350 (.inl j) * g)
  set h := g - ∑ j, r j • Y.kernel (.inl j) with hh
  have hfin : ∀ l, l ≠ 𝒪.inf → h ∈ 𝒪.O l := by
    intro l hl
    by_cases hr : l ∈ Set.range 𝒪.pt
    · obtain ⟨p, rfl⟩ := hr
      cases p with
      | inr i => exact sub_mem (hgx i) (sum_mem fun j _ => Subalgebra.smul_mem _ (aux_mem_lem_861 𝒪 Sum.inl_ne_inr) _)
      | inl j =>
        have h1 := coeff_sum_mem_lem_8 𝒪 (.inl j) 1 _ (hgq j)
        have e : h = (Y.aux_sym_350 (.inl j) * g - ∑ k ∈ range 1, 𝒪.coeff (.inl j) k (Y.aux_sym_350 (.inl j) * g) •
            Y.aux_sym_350 (.inl j) ^ k) / Y.aux_sym_350 (.inl j) ^ 1 - r j • (Y.kernel (.inl j) - (Y.aux_sym_350 (.inl j))⁻¹) -
            ∑ j' ∈ univ.erase j, r j' • Y.kernel (.inl j') := by
          have aux_sym_8036 := 𝒪.fld_1275 (.inl j)
          rw [hh, ← add_sum_erase _ _ (mem_univ j)]
          simp only [sum_range_one, pow_zero, pow_one, sub_div, mul_div_cancel_left₀ _ aux_sym_8036, smul_sub, r]
          rw [smul_div_assoc, one_div]
          abel
        rw [e]
        refine sub_mem (sub_mem h1 (Subalgebra.smul_mem _ (𝒪.fld_2741 _) _)) (sum_mem fun j' hj' => ?_)
        exact Subalgebra.smul_mem _ (aux_mem_lem_861 𝒪 (by simpa using ne_of_mem_erase hj')) _
    · exact sub_mem (h_step_13826 l hr) (sum_mem fun j _ =>
        Subalgebra.smul_mem _ (𝒪.fld_1873 _ l (fun e => hr ⟨_, e.symm⟩) hl) _)
  have hinf : 𝒪.inf ∉ Set.range 𝒪.pt := fun ⟨p, hp⟩ => 𝒪.aux_sym_7459 p hp
  have hlc : Finsupp.linearCombination P.L Y.kernel (∑ j, Finsupp.single (.inl j) (r j)) =
      ∑ j, r j • Y.kernel (.inl j) := by
    simp only [map_sum, Finsupp.linearCombination_single]
  obtain ⟨c, hc⟩ := 𝒪.inf_split (∑ j, Finsupp.single (.inl j) (r j)) h hfin
    (by rw [finsupp_sum_eq_lem_8, hlc, hh, add_sub_cancel]; exact h_step_13826 _ hinf)
  have aux_sym_7047 := (𝒪.sum_fld_6 (∑ j, Finsupp.single (.inl j) (r j))).1 (by
    rw [finsupp_sum_eq_lem_8, hlc]
    have e : ∑ j, r j • Y.kernel (.inl j) = g - algebraMap P.L Y.E c := by rw [hc, hh]; abel
    rw [e]
    exact sub_mem (h_step_13826 _ hinf) (Subalgebra.algebraMap_mem _ c))
  rw [finsupp_sum_eq_lem_8] at aux_sym_7047
  simp only [map_sum, Finsupp.linearCombination_single] at aux_sym_7047
  have hr0 : r = 0 := by
    have hM : Matrix.vecMul r (Matrix.of fun j b => aux_sym_317 P (.inl j) b) = 0 := by
      funext b
      have := congrFun aux_sym_7047 b
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this
    have h2 := congrArg (fun w => Matrix.vecMul w (Matrix.of fun j b => aux_sym_317 P (.inl j) b)⁻¹) hM
    simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h2
    rwa [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (matrix_det_ne_zero_lem_8 hF hG)), Matrix.vecMul_one] at h2
  refine ⟨c, ?_⟩
  have aux_sym_8786 : g = algebraMap P.L Y.E c := by
    rw [hc, hh, hr0]
    simp
  rw [← aux_sym_8786, hg]
  abel

theorem aux_lem_30221 : auxDef_5514 := by
  intro hF hG k K _ _ _ _ 𝓑 ι _ P Y 𝒪
  exact ⟨fun l n i => aux_mem_lem_204 𝒪 l n i, fun l n v aux_sym_6589 => aux_mem_lem_1551 hF hG 𝒪 l n v aux_sym_6589,
    fun l j => aux_mem_lem_956 𝒪 l j, alg_hom_coeff_eq_of_finset_lem hF hG 𝒪⟩

end AuxNs3019.AuxNs6255
