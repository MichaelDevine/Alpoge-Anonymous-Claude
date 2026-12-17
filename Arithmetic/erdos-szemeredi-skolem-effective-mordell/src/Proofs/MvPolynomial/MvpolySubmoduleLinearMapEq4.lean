module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open MvPolynomial TensorProduct

universe u

section Transport

variable {C R R' M A : Type*} [LinearOrder C] [CommRing R] [AddCommGroup M] [Module R M]
  [CommRing A]

private lemma aux_eq_lem_3947 (g : M →+ A) {f : Module.End R M} {b : A}
    (h : ∀ z, g (f z) = b * g z) (n : ℕ) (z : M) : g ((f ^ n) z) = b ^ n * g z := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, h, ih, pow_succ', mul_assoc]

private lemma eq_of_finset_lem_408 (g : M →+ A) {y : C → Module.End R M} {a : C → A}
    (h : ∀ c z, g (y c z) = a c * g z) (I : Finset C) (z : M) :
    g (finsetProdDef_20 y I z) = (∏ c ∈ I, a c) * g z := by
  have key : ∀ l : List C, g ((l.map y).prod z) = (l.map a).prod * g z := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih => simp [Module.End.mul_apply, h, ih, mul_assoc]
  rw [finsetProdDef_20, key, (List.Perm.map a (I.sort_perm_toList _)).prod_eq, Finset.prod_map_toList]

private lemma of_finset_lem_289 (g : M →+ A) {y : C → Module.End R M} {a : C → A}
    (h : ∀ c z, g (y c z) = a c * g z) (N : ℕ) (c : Finset C → M) (J : Finset C) :
    g (aux_sym_6721 y N c J) =
      ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (a j ^ N * g (c (J.erase j))) := by
  simp [aux_sym_6721, aux_eq_lem_3947 g (h _)]

end Transport

section Abstract

variable {C R R' M A ν : Type*} [LinearOrder C] [Finite C] [CommRing R] [AddCommGroup M]
  [Module R M] [CommRing A] [CommRing R'] [Algebra R' A]

omit [Finite C] in
private lemma card_sum_lt_of_finset_lem_2 (a : C → A) (N k : ℕ) (b : Finset C → A) (I : Finset C) :
    (∏ c ∈ I, a c) ^ k *
        ∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card • (a j ^ N * b (I.erase j)) =
      ∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card •
        (a j ^ (N + k) * ((∏ c ∈ I.erase j, a c) ^ k * b (I.erase j))) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_prod_erase I a hj, mul_smul_comm]
  ring_nf

omit [Finite C] in
private lemma linear_map_prod_eq_of_finset_lem (a : C → A) (I : Finset C) (n : ℕ) (z : A) :
    (finsetProdDef_20 (fun c => LinearMap.mulLeft R' (a c)) I ^ n) z = (∏ c ∈ I, a c) ^ n * z :=
  aux_eq_lem_3947 (AddMonoidHom.id A) (eq_of_finset_lem_408 (AddMonoidHom.id A) (fun _ _ => rfl) I) n z

omit [Finite C] in
private lemma linear_map_card_lt_of_finset_lem (a : C → A) (N : ℕ) (b : Finset C → A) (J : Finset C) :
    aux_sym_6721 (fun c => LinearMap.mulLeft R' (a c)) N b J =
      ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (a j ^ N * b (J.erase j)) :=
  of_finset_lem_289 (AddMonoidHom.id A) (fun _ _ => rfl) N b J

private theorem of_submodule_lem_30 (y : C → Module.End R M) (ℳ : ℕ → Submodule R M) (a : C → A)
    (ℳ' : ℕ → Submodule R' A) (e : M ≃+ (ν →₀ A)) (hy : ∀ c z i, e (y c z) i = a c * e z i)
    (h_step_19639 : ∀ d z, z ∈ ℳ d ↔ ∀ i, e z i ∈ ℳ' d)
    (h_step_11414 : ∀ K k d z, z ∈ ℳ' d → (∏ c ∈ K, a c) ^ k * z ∈ ℳ' (d + K.card * k)) (q m : ℕ)
    (h : AuxNs5088 (fun c => LinearMap.mulLeft R' (a c)) ℳ' q m) : AuxNs5088 y ℳ q m := by
  classical
  have := Fintype.ofFinite C
  intro N c hc hcyc
  let g : ν → M →+ A := fun i => (Finsupp.applyAddHom i).comp e.toAddMonoidHom
  have hg : ∀ i c z, g i (y c z) = a c * g i z := fun i c z => hy c z i
  have key : ∀ i, ∃ (N' : ℕ) (b : Finset C → A),
      (∀ I, I.card + 1 = q → b I ∈ ℳ' (m + I.card * (N + N'))) ∧
      ∀ I, I.card = q → (∏ c ∈ I, a c) ^ N' * e (c I) i =
        ∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card • (a j ^ (N + N') * b (I.erase j)) := by
    intro i
    obtain ⟨N', b, hb, hcb⟩ := h N (fun I => e (c I) i) (fun I hI => (h_step_19639 _ _).1 (hc I hI) i)
      fun J aux_sym_5952 => by
        obtain ⟨N', hN'⟩ := hcyc J aux_sym_5952
        refine ⟨N', ?_⟩
        have := congrArg (g i) hN'
        rw [aux_eq_lem_3947 (g i) (eq_of_finset_lem_408 (g i) (hg i) J), of_finset_lem_289 (g i) (hg i),
          map_zero] at this
        rw [linear_map_prod_eq_of_finset_lem, linear_map_card_lt_of_finset_lem]
        simpa [g] using this
    refine ⟨N', b, hb, fun I hI => ?_⟩
    have := hcb I hI
    rw [linear_map_prod_eq_of_finset_lem, linear_map_card_lt_of_finset_lem] at this
    simpa using this
  choose aux_sym_6224 bi aux_sym_6026 hi using key
  set s : Finset ν := Finset.univ.biUnion fun I => (e (c I)).support
  obtain ⟨N', hN'⟩ : ∃ N', ∀ j ∈ s, ∃ t, N' = aux_sym_6224 j + t :=
    ⟨s.sup aux_sym_6224, fun j hj => Nat.exists_eq_add_of_le (Finset.le_sup hj)⟩
  set f : ν → Finset C → A := fun i K => (∏ c ∈ K, a c) ^ (N' - aux_sym_6224 i) * bi i K
  have hb : ∀ K j, e (e.symm (∑ i ∈ s, Finsupp.single i (f i K))) j = if j ∈ s then f j K else 0 :=
    fun K j => by simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine ⟨N', fun K => e.symm (∑ i ∈ s, Finsupp.single i (f i K)), fun K hK => (h_step_19639 _ _).2
    fun j => ?_, fun I hI => e.injective (Finsupp.ext fun j => ?_)⟩
  · rw [hb]
    split_ifs with hj
    · obtain ⟨t, ht⟩ := hN' j hj
      have := h_step_11414 K t _ _ (aux_sym_6026 j K hK)
      simp only [f, ht, Nat.add_sub_cancel_left]
      convert this using 2
      ring
    · exact zero_mem _
  · change g j _ = g j _
    rw [aux_eq_lem_3947 (g j) (eq_of_finset_lem_408 (g j) (hg j) I), of_finset_lem_289 (g j) (hg j)]
    simp only [g, AddMonoidHom.coe_comp, Function.comp_apply, Finsupp.applyAddHom_apply,
      AddEquiv.coe_toAddMonoidHom, hb]
    by_cases hj : j ∈ s
    · obtain ⟨t, ht⟩ := hN' j hj
      simp only [hj, ite_true, f, ht, Nat.add_sub_cancel_left]
      rw [pow_add, mul_comm (_ ^ aux_sym_6224 j), mul_assoc, hi j I hI, card_sum_lt_of_finset_lem_2, add_assoc]
    · have : e (c I) j = 0 := Finsupp.notMem_support_iff.mp fun hm =>
        hj (Finset.mem_biUnion.2 ⟨I, Finset.mem_univ _, hm⟩)
      simp [hj, this]

end Abstract

section BaseChange

variable {ι B B' ν : Type u} [CommRing B] [CommRing B'] [Algebra B B'] [DecidableEq ν]
  (𝔞 : Ideal (MvPolynomial ι B))

private def mvpolyIdealRingHomDef_42 :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] B' ≃+*
      MvPolynomial ι B' ⧸ 𝔞.map (MvPolynomial.map (algebraMap B B')) :=
  (Algebra.TensorProduct.quotientTensorEquiv (R := B) B B' _ 𝔞).toRingEquiv.trans <|
    Ideal.quotientEquiv _ _
      ((Algebra.TensorProduct.comm B _ B').toRingEquiv.trans
        (algebraTensorAlgEquiv B B').toRingEquiv) <| by
      rw [Ideal.map_map]
      congr 1
      ext p <;> simp

private lemma mvpoly_ideal_lem_12 (p : MvPolynomial ι B) (b : B') :
    mvpolyIdealRingHomDef_42 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ b) =
      Ideal.Quotient.mk _ (b • MvPolynomial.map (algebraMap B B') p) := by
  simp [mvpolyIdealRingHomDef_42]

private def mvpolyAlgHomFinsuppDef :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] (ν →₀ B') ≃+
      (ν →₀ MvPolynomial ι B' ⧸ 𝔞.map (MvPolynomial.map (algebraMap B B'))) :=
  (finsuppRight B B (MvPolynomial ι B ⧸ 𝔞) B' ν).toAddEquiv.trans
    (Finsupp.mapRange.addEquiv (mvpolyIdealRingHomDef_42 𝔞).toAddEquiv)

private lemma mvpoly_ideal_lem_15 (p : MvPolynomial ι B) (f : ν →₀ B') (i : ν) :
    mvpolyAlgHomFinsuppDef 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ f) i =
      Ideal.Quotient.mk _ (f i • MvPolynomial.map (algebraMap B B') p) := by
  simp [mvpolyAlgHomFinsuppDef, mvpoly_ideal_lem_12]

private lemma ideal_lem_14 (c : ι) (z) (i : ν) :
    mvpolyAlgHomFinsuppDef 𝔞 (mvpolyLinearMapIdealDef 𝔞 (ν →₀ B') c z) i =
      Ideal.Quotient.mk _ (X c) * mvpolyAlgHomFinsuppDef 𝔞 z i := by
  induction z using TensorProduct.inductionOn with
  | tmul u f =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    simp only [mvpolyLinearMapIdealDef, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, ← map_mul,
      mvpoly_ideal_lem_15]
    rw [map_mul, map_X, mul_smul_comm]
  | add z w hz hw => simp_all [mul_add]

private lemma mvpoly_linear_map_iff_lem_2 (d : ℕ) (z) :
    z ∈ mvpolySubmoduleLinearMapDef 𝔞 (ν →₀ B') d ↔ ∀ i, mvpolyAlgHomFinsuppDef 𝔞 z i ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ B' (𝔞.map (MvPolynomial.map (algebraMap B B')))).toLinearMap ∘ₗ
        (homogeneousSubmodule ι B' d).subtype) := by
  constructor
  · rintro ⟨t, rfl⟩ i
    induction t using TensorProduct.inductionOn with
    | tmul s f =>
      have hs := ((mem_homogeneousSubmodule _ _).1 s.2).map (algebraMap B B')
      refine ⟨⟨f i • MvPolynomial.map (algebraMap B B') s,
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 hs)⟩, ?_⟩
      simp [mvpoly_ideal_lem_15]
    | add t t' ht ht' => simpa using add_mem ht ht'
  · intro h
    have hmono : ∀ i (μ : ι →₀ ℕ) (b : B'), μ.degree = d →
        (mvpolyAlgHomFinsuppDef 𝔞).symm (Finsupp.single i
          (Ideal.Quotient.mk (𝔞.map (MvPolynomial.map (algebraMap B B'))) (monomial μ b))) ∈
          mvpolySubmoduleLinearMapDef 𝔞 (ν →₀ B') d := by
      intro i μ b hμ
      have : (mvpolyAlgHomFinsuppDef 𝔞).symm (Finsupp.single i
          (Ideal.Quotient.mk (𝔞.map (MvPolynomial.map (algebraMap B B'))) (monomial μ b))) =
          Ideal.Quotient.mk 𝔞 (monomial μ 1) ⊗ₜ Finsupp.single i b := by
        rw [AddEquiv.symm_apply_eq]
        ext j
        by_cases hj : i = j <;>
          simp [mvpoly_ideal_lem_15, hj, smul_monomial]
      rw [this]
      exact ⟨⟨monomial μ 1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial _ hμ)⟩ ⊗ₜ
        Finsupp.single i b, by simp⟩
    rw [← (mvpolyAlgHomFinsuppDef 𝔞).symm_apply_apply z, ← (mvpolyAlgHomFinsuppDef 𝔞 z).sum_single,
      Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨⟨s, hs⟩, aux_sym_7598⟩ := h i
    rw [← aux_sym_7598, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.coe_mk,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, s.as_sum, map_sum,
      Finsupp.single_finsetSum, map_sum]
    refine Submodule.sum_mem _ fun μ hμ => hmono i μ _ ?_
    rw [Finsupp.degree_eq_weight_one]
    exact (mem_homogeneousSubmodule _ _).1 hs (mem_support_iff.mp hμ)

private lemma linear_map_ideal_mem_of_mvpoly_lem_2 {𝔟 : Ideal (MvPolynomial ι B')} (K : Finset ι) (k d : ℕ)
    {z : MvPolynomial ι B' ⧸ 𝔟}
    (hz : z ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ B' 𝔟).toLinearMap ∘ₗ (homogeneousSubmodule ι B' d).subtype)) :
    (∏ c ∈ K, Ideal.Quotient.mk 𝔟 (X c)) ^ k * z ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ B' 𝔟).toLinearMap ∘ₗ
        (homogeneousSubmodule ι B' (d + K.card * k)).subtype) := by
  obtain ⟨⟨s, hs⟩, rfl⟩ := hz
  have hK : ((∏ c ∈ K, X c) ^ k : MvPolynomial ι B').IsHomogeneous (K.card * k) := by
    simpa using (IsHomogeneous.prod K _ (fun _ => 1) fun c _ => isHomogeneous_X B' c).pow k
  refine ⟨⟨(∏ c ∈ K, X c) ^ k * s, ?_⟩, by simp⟩
  rw [mem_homogeneousSubmodule, add_comm]
  exact hK.mul ((mem_homogeneousSubmodule _ _).1 hs)

end BaseChange

theorem aux_lem_16666 : mvpolyLinearMapIdealDef_3.{u} := by
  classical
  intro ι B B' ν _ _ _ _ _ 𝔞 q m h
  exact of_submodule_lem_30 _ _ _ _ (mvpolyAlgHomFinsuppDef 𝔞)
    (ideal_lem_14 𝔞) (mvpoly_linear_map_iff_lem_2 𝔞)
    (fun K k d _ => linear_map_ideal_mem_of_mvpoly_lem_2 K k d) q m h


end aux_sym_5167.aux_sym_6953.AuxNs41
