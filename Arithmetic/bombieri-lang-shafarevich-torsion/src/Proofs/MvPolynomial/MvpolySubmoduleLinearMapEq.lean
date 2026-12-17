module
public import Proofs.MvPolynomial.MvpolyLinearMapIdeal
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open MvPolynomial TensorProduct AuxNs41

section Transport

variable {C R R' M M' F : Type*} [LinearOrder C] [CommRing R] [CommRing R'] [AddCommGroup M]
  [Module R M] [AddCommGroup M'] [Module R' M'] [FunLike F M M'] [AddMonoidHomClass F M M']

omit [AddMonoidHomClass F M M'] in
private lemma aux_eq_lem_3947 (g : F) {f : Module.End R M} {f' : Module.End R' M'}
    (h : ∀ z, g (f z) = f' (g z)) (n : ℕ) (z : M) : g ((f ^ n) z) = (f' ^ n) (g z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]

omit [AddMonoidHomClass F M M'] in
private lemma eq_of_finset_lem_408 (g : F) {y : C → Module.End R M} {y' : C → Module.End R' M'}
    (h : ∀ c z, g (y c z) = y' c (g z)) (I : Finset C) (z : M) :
    g (finsetProdDef_20 y I z) = finsetProdDef_20 y' I (g z) := by
  unfold finsetProdDef_20
  induction I.sort (· ≤ ·) generalizing z with
  | nil => simp
  | cons c l ih => simp [Module.End.mul_apply, h, ih]

private lemma of_finset_lem_289 (g : F) {y : C → Module.End R M} {y' : C → Module.End R' M'}
    (h : ∀ c z, g (y c z) = y' c (g z)) (N : ℕ) (c : Finset C → M) (J : Finset C) :
    g (aux_sym_6721 y N c J) = aux_sym_6721 y' N (fun I => g (c I)) J := by
  simp [aux_sym_6721, aux_eq_lem_3947 g (h _)]

private theorem of_submodule_lem_30 (y : C → Module.End R M) (ℳ : ℕ → Submodule R M)
    (y' : C → Module.End R' M') (ℳ' : ℕ → Submodule R' M') (e : M ≃+ M')
    (hy : ∀ c z, e (y c z) = y' c (e z)) (h_step_19639 : ∀ d z, z ∈ ℳ d ↔ e z ∈ ℳ' d) (q m : ℕ)
    (h : AuxNs5088 y ℳ q m) : AuxNs5088 y' ℳ' q m := by
  intro N c hc hcyc
  obtain ⟨N', b, hb, hcb⟩ := h N (fun I => e.symm (c I))
    (fun I hI => (h_step_19639 _ _).2 (by simpa using hc I hI)) fun J aux_sym_5952 => by
      obtain ⟨N', hN'⟩ := hcyc J aux_sym_5952
      refine ⟨N', e.injective ?_⟩
      rw [aux_eq_lem_3947 e (eq_of_finset_lem_408 e hy J), of_finset_lem_289 e hy, map_zero]
      simpa using hN'
  refine ⟨N', fun I => e (b I), fun I hI => (h_step_19639 _ _).1 (hb I hI), fun I hI => ?_⟩
  have := congrArg e (hcb I hI)
  rw [aux_eq_lem_3947 e (eq_of_finset_lem_408 e hy I), of_finset_lem_289 e hy] at this
  simpa using this

end Transport

section BaseChange

variable {ι B T : Type} [CommRing B] [CommRing T] [Algebra B T] (𝔞 : Ideal (MvPolynomial ι B))

private def mvpolyIdealRingHomDef_42 :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] T ≃+*
      MvPolynomial ι T ⧸ 𝔞.map (MvPolynomial.map (algebraMap B T)) :=
  (Algebra.TensorProduct.quotientTensorEquiv (R := B) B T _ 𝔞).toRingEquiv.trans <|
    Ideal.quotientEquiv _ _
      ((Algebra.TensorProduct.comm B _ T).toRingEquiv.trans
        (algebraTensorAlgEquiv B T).toRingEquiv) <| by
      rw [Ideal.map_map]
      congr 1
      ext p <;> simp

private lemma mvpoly_ideal_lem_12 (p : MvPolynomial ι B) (b : T) :
    mvpolyIdealRingHomDef_42 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ b) =
      Ideal.Quotient.mk _ (b • MvPolynomial.map (algebraMap B T) p) := by
  simp [mvpolyIdealRingHomDef_42]

private def mvpolyLinearMapAlgHomDef_3 :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] (Unit →₀ T) ≃+
      MvPolynomial ι T ⧸ 𝔞.map (MvPolynomial.map (algebraMap B T)) :=
  (LinearEquiv.lTensor _ (Finsupp.uniqueLinearEquiv B T ())).toAddEquiv.trans
    (mvpolyIdealRingHomDef_42 𝔞).toAddEquiv

private lemma mvpoly_ideal_lem_13 (p : MvPolynomial ι B) (f : Unit →₀ T) :
    mvpolyLinearMapAlgHomDef_3 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ f) =
      Ideal.Quotient.mk _ (f () • MvPolynomial.map (algebraMap B T) p) := by
  simp [mvpolyLinearMapAlgHomDef_3, mvpoly_ideal_lem_12]

private lemma ideal_lem_3 (c : ι) (z) :
    mvpolyLinearMapAlgHomDef_3 𝔞 (mvpolyLinearMapIdealDef 𝔞 (Unit →₀ T) c z) =
      Ideal.Quotient.mk _ (X c) * mvpolyLinearMapAlgHomDef_3 𝔞 z := by
  induction z using TensorProduct.inductionOn with
  | tmul u f =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    simp only [mvpolyLinearMapIdealDef, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply]
    rw [← map_mul, mvpoly_ideal_lem_13, mvpoly_ideal_lem_13,
      map_mul (MvPolynomial.map _), map_X, ← mul_smul_comm, map_mul (Ideal.Quotient.mk _)]
  | add z w hz hw => simp_all [mul_add]

private lemma mvpoly_linear_map_iff_lem_2 (d : ℕ) (z) :
    z ∈ mvpolySubmoduleLinearMapDef 𝔞 (Unit →₀ T) d ↔ mvpolyLinearMapAlgHomDef_3 𝔞 z ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ T (𝔞.map (MvPolynomial.map (algebraMap B T)))).toLinearMap ∘ₗ
        (homogeneousSubmodule ι T d).subtype) := by
  constructor
  · rintro ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul s f =>
      have hs := ((mem_homogeneousSubmodule _ _).1 s.2).map (algebraMap B T)
      refine ⟨⟨f () • MvPolynomial.map (algebraMap B T) s,
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 hs)⟩, ?_⟩
      simp [mvpoly_ideal_lem_13]
    | add t t' ht ht' => simpa using add_mem ht ht'
  · rintro ⟨⟨s, hs⟩, aux_sym_7598⟩
    have hz : z = (mvpolyLinearMapAlgHomDef_3 𝔞).symm (Ideal.Quotient.mk _ s) := by
      rw [AddEquiv.eq_symm_apply, ← aux_sym_7598]
      rfl
    have hmono : ∀ (μ : ι →₀ ℕ) (b : T), μ.degree = d →
        (mvpolyLinearMapAlgHomDef_3 𝔞).symm (Ideal.Quotient.mk _ (monomial μ b)) ∈
          mvpolySubmoduleLinearMapDef 𝔞 (Unit →₀ T) d := by
      intro μ b hμ
      have : (mvpolyLinearMapAlgHomDef_3 𝔞).symm (Ideal.Quotient.mk _ (monomial μ b)) =
          Ideal.Quotient.mk 𝔞 (monomial μ 1) ⊗ₜ Finsupp.single () b := by
        rw [AddEquiv.symm_apply_eq, mvpoly_ideal_lem_13]
        simp [smul_monomial]
      rw [this]
      exact ⟨⟨monomial μ 1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial _ hμ)⟩ ⊗ₜ
        Finsupp.single () b, by simp⟩
    rw [hz, s.as_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun μ hμ => hmono μ _ ?_
    rw [Finsupp.degree_eq_weight_one]
    exact (mem_homogeneousSubmodule _ _).1 hs (mem_support_iff.mp hμ)

end BaseChange

theorem aux_lem_6813 : mvpolyIdealAlgHomDef_3 := by
  intro B T ι _ _ _ _ 𝔞 q m h
  exact of_submodule_lem_30 _ _ _ _ (mvpolyLinearMapAlgHomDef_3 𝔞)
    (ideal_lem_3 𝔞) (mvpoly_linear_map_iff_lem_2 𝔞) q m h

end aux_sym_5167.aux_sym_6953.AuxNs1443
