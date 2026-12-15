import Proofs.WittSubspace.FixedDegreeDefsCoreArithmetic724Part2

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix

namespace WittSubspaceNs942

variable {F : Type} [Field F] [NumberField F]

theorem sum_le_of_fin_place_lem_10 {α : Type} (v : FinitePlace F) (s : Finset α) (f : α → F)
    (h : ∀ a ∈ s, v (f a) ≤ 1) : v (∑ a ∈ s, f a) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem witt_subspace_le_of_fin_place_matrix_lem_2 {ι κ : Type} [Fintype κ] (v : FinitePlace F) (A : Matrix ι κ F) (a : κ → F)
    (hA : ∀ i k, v (A i k) ≤ 1) (ha : ∀ k, v (a k) ≤ 1) (l : ι) : v ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine sum_le_of_fin_place_lem_10 v _ _ fun k _ => ?_
  rw [MulHomClass.map_mul v]
  exact (mul_le_mul (hA l k) (ha k) (apply_nonneg v _) zero_le_one).trans_eq (one_mul 1)

theorem matrix_linear_le_of_fin_place_lem_2 (v : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 F, (y : F) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F _ y

theorem witt_subspace_eq_of_fin_place_lem_34 {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F x fun v => by
      have core_arithmetic_eq_lem_15176 := h (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at core_arithmetic_eq_lem_15176
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 (by exact_mod_cast core_arithmetic_eq_lem_15176)
  exact RingOfIntegers.isIntegral_coe y

end WittSubspaceNs942

open scoped Classical in
open WittSubspaceNs942 in
theorem witt_subspace_iff_lem_74 : WittSubspaceNs942 := by
  intro F ι _ _ _ _ n M Φ T w G₁ G₂ G₃ hw hΦ h₁ h₂ h₃ hfin
  have m₁ : ∀ a, a ∈ G₁ ↔ a ∈ finPlaceMatrixDef M Φ T := fun a => by rw [← SetLike.mem_coe, h₁]
  have m₂ : ∀ a, a ∈ G₂ ↔ a ∈ finPlaceMatrixDef M Φ {w} := fun a => by rw [← SetLike.mem_coe, h₂]
  have m₃ : ∀ a, a ∈ G₃ ↔ a ∈ finPlaceMatrixDef M Φ (insert w T) := fun a => by
    rw [← SetLike.mem_coe, h₃]
  have h_mem_hyp_3222 : ∀ v ∈ T, v ≠ w := fun v core_arithmetic_eq_lem_15176 h => hw (h ▸ core_arithmetic_eq_lem_15176)
  have h_cont_hyp_218 := hΦ w (Finset.mem_insert_self w T)
  have h_mem_hyp_2332 : ∀ v ∈ T, ∀ i l, v ((Φ v * M) i l) ≤ 1 := fun v core_arithmetic_eq_lem_15176 =>
    hΦ v (Finset.mem_insert_of_mem core_arithmetic_eq_lem_15176)
  have hint : ∀ a ∈ wittSubspaceDef_674 F n, ∀ (v : FinitePlace F) k, v (a k) ≤ 1 := fun a ha v k =>
    matrix_linear_le_of_fin_place_lem_2 v (ha k)
  have hA₁ : wittSubspaceDef_674 F n ≤ G₁ := fun a ha => (m₁ a).2
    ⟨fun v core_arithmetic_eq_lem_15176 l => witt_subspace_le_of_fin_place_matrix_lem_2 v _ a (h_mem_hyp_2332 v core_arithmetic_eq_lem_15176) (hint a ha v) l, fun v _ k => hint a ha v k⟩
  have hA₂ : wittSubspaceDef_674 F n ≤ G₂ := fun a ha => (m₂ a).2
    ⟨fun v core_arithmetic_eq_lem_15176 l => by
      rw [Finset.mem_singleton.1 core_arithmetic_eq_lem_15176]
      exact witt_subspace_le_of_fin_place_matrix_lem_2 w _ a h_cont_hyp_218 (hint a ha w) l, fun v _ k => hint a ha v k⟩
  have h13 : G₁ ≤ G₃ := fun a ha => by
    obtain ⟨core_arithmetic_prop_lem_2620, hout⟩ := (m₁ a).1 ha
    refine (m₃ a).2 ⟨fun v core_arithmetic_eq_lem_15176 l => ?_, fun v core_arithmetic_eq_lem_15176 k => hout v (fun h => core_arithmetic_eq_lem_15176
      (Finset.mem_insert_of_mem h)) k⟩
    rcases Finset.mem_insert.1 core_arithmetic_eq_lem_15176 with rfl | core_arithmetic_eq_lem_15176
    · exact witt_subspace_le_of_fin_place_matrix_lem_2 v _ a h_cont_hyp_218 (hout v hw) l
    · exact core_arithmetic_prop_lem_2620 v core_arithmetic_eq_lem_15176 l
  have h23 : G₂ ≤ G₃ := fun a ha => by
    obtain ⟨core_arithmetic_prop_lem_2620, hout⟩ := (m₂ a).1 ha
    refine (m₃ a).2 ⟨fun v core_arithmetic_eq_lem_15176 l => ?_, fun v core_arithmetic_eq_lem_15176 k => hout v (fun h => core_arithmetic_eq_lem_15176
      (Finset.mem_singleton.1 h ▸ Finset.mem_insert_self w T)) k⟩
    rcases Finset.mem_insert.1 core_arithmetic_eq_lem_15176 with rfl | core_arithmetic_eq_lem_15176
    · exact core_arithmetic_prop_lem_2620 v (Finset.mem_singleton_self v) l
    · exact witt_subspace_le_of_fin_place_matrix_lem_2 v _ a (h_mem_hyp_2332 v core_arithmetic_eq_lem_15176)
        (hout v fun h => h_mem_hyp_3222 v core_arithmetic_eq_lem_15176 (Finset.mem_singleton.1 h)) l
  have hinf : G₂ ⊓ G₁ = wittSubspaceDef_674 F n := by
    refine le_antisymm (fun a ha k => witt_subspace_eq_of_fin_place_lem_34 fun v => ?_) (le_inf hA₂ hA₁)
    obtain ⟨-, h_step_hyp_4506⟩ := (m₂ a).1 ha.1
    obtain ⟨-, h_le_hyp_712⟩ := (m₁ a).1 ha.2
    by_cases core_arithmetic_eq_lem_15176 : v ∈ T
    · exact h_step_hyp_4506 v (fun h => h_mem_hyp_3222 v core_arithmetic_eq_lem_15176 (Finset.mem_singleton.1 h)) k
    · exact h_le_hyp_712 v core_arithmetic_eq_lem_15176 k
  change (wittSubspaceDef_674 F n).relIndex G₁ * (wittSubspaceDef_674 F n).relIndex G₂ ≤
    (wittSubspaceDef_674 F n).relIndex G₃
  have e₁ : (wittSubspaceDef_674 F n).relIndex G₁ = G₂.relIndex (G₁ ⊔ G₂) := by
    rw [AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right G₂ G₁, hinf]
  calc (wittSubspaceDef_674 F n).relIndex G₁ * (wittSubspaceDef_674 F n).relIndex G₂
      = (wittSubspaceDef_674 F n).relIndex (G₁ ⊔ G₂) := by
        rw [e₁, mul_comm, AddSubgroup.relIndex_mul_relIndex _ _ _ hA₂ le_sup_right]
    _ ≤ (wittSubspaceDef_674 F n).relIndex G₃ :=
        AddSubgroup.relIndex_le_of_le_right (sup_le h13 h23) hfin

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

private lemma witt_subspace_le_of_fin_place_lem_32 (v : FinitePlace F) (r : 𝓞 F) :
    v (algebraMap (𝓞 F) F r) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal v) r

private lemma witt_subspace_le_of_fin_place_ideal_lem_6 (v : FinitePlace F) {z : F} {s t : 𝓞 F}
    (hs : s ∉ (FinitePlace.maximalIdeal v).asIdeal)
    (h : z * algebraMap (𝓞 F) F s = algebraMap (𝓞 F) F t) : v z ≤ 1 := by
  have hs1 : v (algebraMap (𝓞 F) F s) = 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := FinitePlace.maximalIdeal v) s).2 hs
  have ht := witt_subspace_le_of_fin_place_lem_32 v t
  rwa [← h, map_mul, hs1, mul_one] at ht

private lemma ideal_exists_of_prime_lem_8 (P : Ideal (𝓞 F)) [P.IsPrime] (hP : P ≠ ⊤) {m : 𝓞 F}
    (hm : m ≠ 0) : ∃ (e : ℕ) (I : Ideal (𝓞 F)), Ideal.span {m} = P ^ e * I ∧ ¬ I ≤ P := by
  have hex : ∃ n, m ∉ P ^ n := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hmem : m ∈ ⨅ n, P ^ n := (Submodule.mem_iInf (fun n : ℕ => P ^ n)).2 h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P hP] at hmem
    exact hm (Ideal.mem_bot.1 hmem)
  classical
  obtain ⟨e, he⟩ : ∃ e, Nat.find hex = e + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => Nat.find_spec hex ?_
    rw [h0, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top (R := 𝓞 F)
  have h_step_hyp_3144 : m ∈ P ^ e := by
    have := Nat.find_min hex (show e < Nat.find hex by omega)
    simpa using this
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 h_step_hyp_3144)
  refine ⟨e, I, hI, fun hle => Nat.find_spec hex ?_⟩
  rw [he, pow_succ]
  have hle' : Ideal.span {m} ≤ P ^ e * P := hI ▸ Ideal.mul_mono_right hle
  exact hle' (Ideal.mem_span_singleton_self m)

theorem witt_subspace_eq_lem_914 : FinPlaceStruct4 := by
  intro F _ _ w x
  obtain ⟨y, m, hm0, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hm : m ≠ 0 := nonZeroDivisors.ne_zero hm0
  have polynomial_rings_exists_lem_126 : algebraMap (𝓞 F) F m ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).2 hm
  set PolynomialRingsNs922 := FinitePlace.maximalIdeal w with h_eq_hyp_998
  have hmax : PolynomialRingsNs922.asIdeal.IsMaximal := PolynomialRingsNs922.isMaximal
  obtain ⟨e, I, hI, hIP⟩ := ideal_exists_of_prime_lem_8 PolynomialRingsNs922.asIdeal hmax.ne_top hm
  have hsup : I ⊔ PolynomialRingsNs922.asIdeal = ⊤ :=
    hmax.out.2 _ (lt_of_le_not_ge le_sup_right fun h => hIP (le_sup_left.trans h))
  have h_ideal_hyp_58 : I ⊔ PolynomialRingsNs922.asIdeal ^ e = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hsup).pow_right)
  obtain ⟨c, hc, p, hp, hcp⟩ :=
    Submodule.mem_sup.1 (show (1 : 𝓞 F) ∈ I ⊔ PolynomialRingsNs922.asIdeal ^ e by rw [h_ideal_hyp_58]; trivial)
  have hmul : ∀ q ∈ PolynomialRingsNs922.asIdeal ^ e, ∀ i ∈ I, ∃ t, q * i = t * m := by
    intro q hq i hi
    have h_ideal_mem_hyp_54 : q * i ∈ Ideal.span {m} := hI ▸ Ideal.mul_mem_mul hq hi
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h_ideal_mem_hyp_54
    exact ⟨t, ht.symm⟩
  refine ⟨algebraMap (𝓞 F) F c * (algebraMap (𝓞 F) F y / algebraMap (𝓞 F) F m), ?_, ?_⟩
  · obtain ⟨i, hi, h_mem_hyp_1152⟩ := Set.not_subset.1 hIP
    obtain ⟨t, ht⟩ := hmul p hp i hi
    refine witt_subspace_le_of_fin_place_ideal_lem_6 w (s := i) (t := t * y) h_mem_hyp_1152 ?_
    have hp' : algebraMap (𝓞 F) F p = 1 - algebraMap (𝓞 F) F c := by
      rw [eq_sub_iff_add_eq, ← map_add, add_comm, hcp, map_one]
    have ht' := congrArg (algebraMap (𝓞 F) F) ht
    simp only [map_mul, hp'] at ht'
    rw [map_mul]
    field_simp
    linear_combination (algebraMap (𝓞 F) F y) * ht'
  · intro v core_arithmetic_eq_lem_15176
    have hnle : ¬ PolynomialRingsNs922.asIdeal ^ e ≤ (FinitePlace.maximalIdeal v).asIdeal := by
      intro hle
      have hle' := Ideal.IsPrime.le_of_pow_le hle
      have heq := hmax.eq_of_le (FinitePlace.maximalIdeal v).isPrime.ne_top hle'
      apply core_arithmetic_eq_lem_15176
      rw [← FinitePlace.maximalIdeal_inj, ← h_eq_hyp_998]
      exact (HeightOneSpectrum.ext heq).symm
    obtain ⟨q, hq, hqv⟩ := Set.not_subset.1 hnle
    obtain ⟨t, ht⟩ := hmul q hq c hc
    refine witt_subspace_le_of_fin_place_ideal_lem_6 v (s := q) (t := t * y) hqv ?_
    have ht' := congrArg (algebraMap (𝓞 F) F) ht
    simp only [map_mul] at ht'
    rw [map_mul]
    field_simp
    linear_combination (algebraMap (𝓞 F) F y) * ht'

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField IsDedekindDomain HeightOneSpectrum Matrix

namespace WittSubspaceNs984

variable {F : Type} [Field F] [NumberField F]

theorem ideal_val_iff_of_fin_place_lem_8 (w : FinitePlace F) (x y : F) :
    w x ≤ w y ↔ w.maximalIdeal.valuation F x ≤ w.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq w x, ← FinitePlace.norm_embedding_eq w y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (one_lt_absNorm_nnreal _)).le_iff_le

theorem ideal_val_iff_of_fin_place_lem_6 (w : FinitePlace F) (x y : F) :
    w x < w y ↔ w.maximalIdeal.valuation F x < w.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq w x, ← FinitePlace.norm_embedding_eq w y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (one_lt_absNorm_nnreal _)).lt_iff_lt

theorem ideal_val_iff_of_fin_place_lem_14 (w : FinitePlace F) (x : F) :
    w x ≤ 1 ↔ w.maximalIdeal.valuation F x ≤ 1 := by
  simpa using ideal_val_iff_of_fin_place_lem_8 w x 1

theorem ideal_val_iff_of_fin_place_lem_24 (w : FinitePlace F) (x : F) :
    1 ≤ w x ↔ 1 ≤ w.maximalIdeal.valuation F x := by
  simpa using ideal_val_iff_of_fin_place_lem_8 w 1 x

theorem val_le_of_fin_place_lem (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 :=
  (ideal_val_iff_of_fin_place_lem_14 w _).2 (valuation_le_one (K := F) _ x)

theorem ideal_iff_of_fin_place_lem_10 (w : FinitePlace F) (x n : 𝓞 F) (hn : n ≠ 0) :
    w (x : F) ≤ w (n : F) ↔ x ∈ w.maximalIdeal.asIdeal ^
      multiplicity w.maximalIdeal.asIdeal (Ideal.span {n}) := by
  rw [ideal_val_iff_of_fin_place_lem_8]
  change w.maximalIdeal.valuation F (algebraMap (𝓞 F) F x) ≤
    w.maximalIdeal.valuation F (algebraMap (𝓞 F) F n) ↔ _
  rw [valuation_of_algebraMap, valuation_of_algebraMap,
    intValuation_eq_exp_neg_multiplicity _ hn, intValuation_le_pow_iff_mem]

theorem witt_subspace_iff_of_fin_place_lem_6 (w : FinitePlace F) (a : Fin 1 → F) :
    a ∈ finPlaceDef_6 1 w ↔ w (a 0) ≤ 1 := by
  change (∀ k, w (a k) ≤ 1) ↔ _
  simp [Fin.forall_fin_one]

theorem witt_subspace_iff_of_fin_place_lem_2 (w : FinitePlace F) (d : F) (a : Fin 1 → F) :
    a ∈ finPlaceMatrixFinPlaceDef w !![d] ↔ w (d * a 0) ≤ 1 := by
  change (∀ k, w ((!![d] *ᵥ a) k) ≤ 1) ↔ _
  simp [Matrix.mulVec, dotProduct]

end WittSubspaceNs984

open WittSubspaceNs984 in
theorem witt_subspace_eq_lem_892 : WittSubspaceNs984 := by
  intro F _ _ w d hd h_deriv_hyp_20
  set v := w.maximalIdeal
  have h_eq_hyp_6104 : v.valuation F d ≤ 1 := (ideal_val_iff_of_fin_place_lem_14 w d).1 h_deriv_hyp_20
  obtain ⟨n, ⟨s, hs⟩, hns⟩ := v.exists_primeCompl_mul_eq_of_integer d h_eq_hyp_6104
  have hs1 : w (s : F) = 1 := by
    have h := (valuation_eq_one_iff_notMem (K := F) (v := v)).2 hs
    exact le_antisymm (val_le_of_fin_place_lem w s) ((ideal_val_iff_of_fin_place_lem_24 w _).2 h.ge)
  have hwn : w (n : F) = w d := by
    change w (algebraMap (𝓞 F) F n) = w d
    rw [← hns, map_mul]
    change w d * w (s : F) = w d
    rw [hs1, mul_one]
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by
    rintro rfl
    have : w ((0 : 𝓞 F) : F) = 0 := by simp
    rw [hwn] at this
    exact hd (by simpa using this)
  let g : 𝓞 F →+ finPlaceMatrixFinPlaceDef w !![d] :=
    { toFun := fun x => ⟨fun _ => (x : F) / d, by
        rw [witt_subspace_iff_of_fin_place_lem_2, mul_div_cancel₀ _ hd]
        exact val_le_of_fin_place_lem w x⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [add_div] }
  let H := (finPlaceDef_6 1 w).addSubgroupOf (finPlaceMatrixFinPlaceDef w !![d])
  let Φ : 𝓞 F →+ finPlaceMatrixFinPlaceDef w !![d] ⧸ H := (QuotientAddGroup.mk' H).comp g
  have hsurj : Function.Surjective Φ := by
    intro q
    induction q using QuotientAddGroup.induction_on with | H a => ?_
    obtain ⟨x, hx⟩ := v.exists_valuation_sub_lt_of_integer (x := d * (a : Fin 1 → F) 0)
      ((ideal_val_iff_of_fin_place_lem_14 w _).1 ((witt_subspace_iff_of_fin_place_lem_2 w d a).1 a.2))
      (Units.mk0 (v.valuation F d) (by simpa using hd))
    refine ⟨x, ?_⟩
    change (QuotientAddGroup.mk (g x) : finPlaceMatrixFinPlaceDef w !![d] ⧸ H) = QuotientAddGroup.mk a
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, witt_subspace_iff_of_fin_place_lem_6]
    have hlt : w ((x : F) - d * (a : Fin 1 → F) 0) < w d :=
      (ideal_val_iff_of_fin_place_lem_6 w _ _).2 (by simpa using hx)
    have h_lt_hyp_842 : 0 < w d := FinitePlace.pos_iff.2 hd
    have heq : -((x : F) / d) + (a : Fin 1 → F) 0 = (d * (a : Fin 1 → F) 0 - x) / d := by
      field_simp; ring
    change w (-((x : F) / d) + (a : Fin 1 → F) 0) ≤ 1
    rw [heq, map_div₀, div_le_one h_lt_hyp_842, map_sub_rev]
    exact hlt.le
  have det_exists_lem_30 : Φ.ker = (v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {n})).toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, ← ideal_iff_of_fin_place_lem_10 w x n core_arithmetic_le_lem_1142, hwn]
    change (QuotientAddGroup.mk (g x) : finPlaceMatrixFinPlaceDef w !![d] ⧸ H) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, witt_subspace_iff_of_fin_place_lem_6]
    change w ((x : F) / d) ≤ 1 ↔ _
    rw [map_div₀, div_le_one (FinitePlace.pos_iff.2 hd)]
  have hidx : infPlaceInfPlaceDef w !![d] =
      Ideal.absNorm (v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {n})) := by
    rw [infPlaceInfPlaceDef, AddSubgroup.index_eq_card,
      ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj).toEquiv, det_exists_lem_30,
      Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rfl
  rw [hidx, map_pow, Nat.cast_pow, ← hwn]
  exact eq_inv_of_mul_eq_one_right (FinitePlace.apply_mul_absNorm_pow_eq_one w core_arithmetic_le_lem_1142)

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix
open scoped Classical

namespace WittSubspaceNs542
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def finPlaceDef_16 (w : FinitePlace F) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' ha hb := (FinitePlace.add_le w _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha

def matrixFinPlaceMatrixDef (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F) (hM : ∀ i k, w (M i k) ≤ 1) :
    Matrix (Fin n) (Fin n) (finPlaceDef_16 w) :=
  Matrix.of fun i k => ⟨M i k, hM i k⟩

lemma matrix_eq_of_fin_place_lem (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) : (finPlaceDef_16 w).subtype.mapMatrix (matrixFinPlaceMatrixDef w M hM) = M := by
  ext i k; rfl

lemma witt_subspace_le_of_fin_place_matrix_lem_4 (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) (i k : Fin n) : w (M.adjugate i k) ≤ 1 := by
  rw [← matrix_eq_of_fin_place_lem w M hM, ← RingHom.map_adjugate]
  exact ((matrixFinPlaceMatrixDef w M hM).adjugate i k).2

lemma det_ne_zero_of_fin_place_matrix_lem {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : IsMatrixDetFinPlaceLePred w U) : U.det ≠ 0 := by
  intro h
  have := hU.2
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma witt_subspace_le_of_fin_place_matrix_lem {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : IsMatrixDetFinPlaceLePred w U) (i k : Fin n) : w (U⁻¹ i k) ≤ 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    hU.2, inv_one, one_mul]
  exact witt_subspace_le_of_fin_place_matrix_lem_4 w U hU.1 i k

lemma witt_subspace_mem_of_fin_place_matrix_lem {w : FinitePlace F} {M : Matrix (Fin n) (Fin n) F}
    (hM : ∀ i k, w (M i k) ≤ 1) {y : Fin n → F} (hy : y ∈ finPlaceDef_6 n w) :
    M *ᵥ y ∈ finPlaceDef_6 n w := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact (finPlaceDef_16 w).sum_mem fun j _ => (finPlaceDef_16 w).mul_mem (hM i j) (hy j)

lemma witt_subspace_iff_of_fin_place_matrix_lem_2 {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : IsMatrixDetFinPlaceLePred w U) {y : Fin n → F} : U *ᵥ y ∈ finPlaceDef_6 n w ↔ y ∈ finPlaceDef_6 n w := by
  refine ⟨fun h => ?_, witt_subspace_mem_of_fin_place_matrix_lem hU.1⟩
  have := witt_subspace_mem_of_fin_place_matrix_lem (witt_subspace_le_of_fin_place_matrix_lem hU) h
  rwa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_ne_zero_of_fin_place_matrix_lem hU)),
    one_mulVec] at this

end WittSubspaceNs542

open WittSubspaceNs542 in
theorem det_eq_lem_370 : WittSubspaceNs542 := by
  intro F _ _ n w U B hU
  have hunit : IsUnit U.det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_fin_place_matrix_lem hU)
  constructor
  · have hpre : finPlaceMatrixFinPlaceDef w (U * B) = finPlaceMatrixFinPlaceDef w B := by
      ext a
      simp only [finPlaceMatrixFinPlaceDef, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
        Matrix.mulVecLin_apply, ← mulVec_mulVec]
      exact witt_subspace_iff_of_fin_place_matrix_lem_2 hU
    show (finPlaceDef_6 n w).relIndex (finPlaceMatrixFinPlaceDef w (U * B)) = (finPlaceDef_6 n w).relIndex (finPlaceMatrixFinPlaceDef w B)
    rw [hpre]
  · let f : (Fin n → F) →+ (Fin n → F) := (Matrix.mulVecLin U).toAddMonoidHom
    have hf : Function.Surjective f := fun y =>
      ⟨U⁻¹ *ᵥ y, by simp [f, mulVec_mulVec, mul_nonsing_inv _ hunit]⟩
    have hpre : finPlaceMatrixFinPlaceDef w (B * U) = (finPlaceMatrixFinPlaceDef w B).comap f := by
      ext a
      simp [finPlaceMatrixFinPlaceDef, f, mulVec_mulVec]
    have hint : finPlaceDef_6 n w = (finPlaceDef_6 n w).comap f := by
      ext a
      simp only [AddSubgroup.mem_comap, f, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
      exact (witt_subspace_iff_of_fin_place_matrix_lem_2 hU).symm
    show (finPlaceDef_6 n w).relIndex (finPlaceMatrixFinPlaceDef w (B * U)) = (finPlaceDef_6 n w).relIndex (finPlaceMatrixFinPlaceDef w B)
    rw [hpre]
    conv_lhs => rw [hint]
    rw [AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective hf]

end Arithmetic2.FixedDegree

end
