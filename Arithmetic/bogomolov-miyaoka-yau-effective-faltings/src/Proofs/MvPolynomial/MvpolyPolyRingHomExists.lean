module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.Ideal.IdealLocalizationRingHomExists

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4688
open MvPolynomial AuxNs3590

variable (S : AuxNs1802) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω] [IsScalarTower S.E C Ω]
  [IsScalarTower S.k C Ω] {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem exists_of_alg_hom_lem_4 {K M : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] {A : Type} [CommRing A] [Algebra S.E A]
    (i : A →ₐ[S.E] K) (hi : Function.Injective i) (φ : A →ₐ[S.E] M) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)}
    (ho : S.ω.auxDef_5983 o fun l => i (x l)) : ∃ p : S.G.AuxStruct13 M, p.AuxNs346 fun l => φ (x l) := by
  refine AuxStruct13.aux_sym_4080 S.homogeneous (fun j => ?_) ⟨o, ho.1, ?_⟩
  · have h1 : aeval (fun l => i (x l)) (map (algebraMap S.k S.E) (S.ρ j)) = 0 := by
      rw [aeval_map_algebraMap]
      exact ho.2.2 j
    rw [AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5] at h1
    have h2 : aeval x (map (algebraMap S.k S.E) (S.ρ j)) = 0 := hi (h1.trans (map_zero i).symm)
    have h3 := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 φ x (map (algebraMap S.k S.E) (S.ρ j))
    rwa [h2, map_zero, aeval_map_algebraMap] at h3
  · have hxo : x o = 1 := hi (by rw [map_one]; exact ho.2.1)
    show φ (x o) ≠ 0
    rw [hxo, map_one]
    exact one_ne_zero

private theorem alg_hom_eq_of_mvpoly_poly_lem_2 {E Ω M : Type} [Field E] [Field Ω] [Algebra E Ω] [Field M] [Algebra E M]
    [IsAlgClosed M] {n : ℕ} (aux_sym_10735 k : Fin n → Ω) (x : Fin n → M)
    (φ₀ : (aeval aux_sym_10735 : MvPolynomial (Fin n) E →ₐ[E] Ω).range →ₐ[E] M)
    (hφ₀ : ∀ l, φ₀ ⟨aux_sym_10735 l, MvPolynomial.X l, aeval_X aux_sym_10735 l⟩ = x l)
    (R : Fin n → Polynomial (MvPolynomial (Fin n) ℤ)) (hR : ∀ l, (R l).eval₂ (aeval aux_sym_10735).toRingHom (k l) = 0)
    (hlead : ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ χ : (Algebra.adjoin E (Set.range aux_sym_10735 ∪ Set.range k) →ₐ[E] M),
      ∀ l, χ ⟨aux_sym_10735 l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩ = x l := by
  classical
  let A := (aeval aux_sym_10735 : MvPolynomial (Fin n) E →ₐ[E] Ω).range
  have h_step_47733 : Function.Injective (algebraMap A Ω) := Subtype.val_injective
  let ι : MvPolynomial (Fin n) ℤ →+* A :=
    (aeval aux_sym_10735 : MvPolynomial (Fin n) E →ₐ[E] Ω).rangeRestrict.toRingHom.comp (MvPolynomial.map (algebraMap ℤ E))
  have h_step_31556 : ∀ l, ι (MvPolynomial.X l) = ⟨aux_sym_10735 l, MvPolynomial.X l, aeval_X aux_sym_10735 l⟩ := fun l =>
    Subtype.ext (by simp [ι])
  have h_step_35192 : (algebraMap A Ω).comp ι = (aeval aux_sym_10735 : MvPolynomial (Fin n) ℤ →ₐ[ℤ] Ω).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · exact RingHom.congr_fun (RingHom.ext_int (((algebraMap A Ω).comp ι).comp MvPolynomial.C)
        ((aeval aux_sym_10735 : MvPolynomial (Fin n) ℤ →ₐ[ℤ] Ω).toRingHom.comp MvPolynomial.C)) c
    · show ((ι (MvPolynomial.X l) : A) : Ω) = aeval aux_sym_10735 (MvPolynomial.X l)
      rw [h_step_31556, aeval_X]
  have h_step_54900 : φ₀.toRingHom.comp ι = (aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] M).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((φ₀.toRingHom.comp ι).comp MvPolynomial.C)
        ((aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] M).toRingHom.comp MvPolynomial.C)) c
    · show φ₀ (ι (MvPolynomial.X l)) = aeval x (MvPolynomial.X l)
      rw [h_step_31556, hφ₀, aeval_X]
  have h_step_9929 : ∀ l, φ₀ (ι (R l).leadingCoeff) ≠ 0 := fun l => by
    have := RingHom.congr_fun h_step_54900 (R l).leadingCoeff
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [this]
    exact hlead l
  set f : A := ∏ l, ι (R l).leadingCoeff with h_step_21895
  have h_step_16012 : φ₀ f ≠ 0 := by
    rw [h_step_21895, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => h_step_9929 l
  have hf : f ≠ 0 := fun h => h_step_16012 (by rw [h, map_zero])
  have hint : ∀ l, IsIntegral A (f • k l) := by
    intro l
    have aux_sym_8036 : ι (R l).leadingCoeff ≠ 0 := fun h => h_step_9929 l (by rw [h, map_zero])
    have hp : Polynomial.aeval (k l) ((R l).map ι) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, h_step_35192]
      exact hR l
    have h1 := isIntegral_leadingCoeff_smul _ _ hp
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ι aux_sym_8036] at h1
    rw [h_step_21895, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm, mul_smul]
    exact h1.smul _
  let T := Algebra.adjoin E (Set.range aux_sym_10735 ∪ Set.range k)
  have h_step_4202 : A ≤ T := by
    show (aeval aux_sym_10735 : MvPolynomial (Fin n) E →ₐ[E] Ω).range ≤ T
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact Algebra.adjoin_mono Set.subset_union_left
  letI : Algebra A T := (Subalgebra.inclusion h_step_4202).toRingHom.toAlgebra
  haveI : IsScalarTower E A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let χ : T →ₐ[A] Ω := { T.val.toRingHom with commutes' := fun _ => rfl }
  have hχ : ∀ y : T, ∃ m : ℕ, IsIntegral A (f ^ m • χ y) := by
    rintro ⟨y, hy⟩
    show ∃ m : ℕ, IsIntegral A (f ^ m • y)
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact ⟨0, by
          rw [pow_zero, one_smul]
          exact isIntegral_algebraMap (x := (⟨aux_sym_10735 l, MvPolynomial.X l, aeval_X aux_sym_10735 l⟩ : A))⟩
      · exact ⟨1, by rw [pow_one]; exact hint l⟩
    | algebraMap e =>
      exact ⟨0, by rw [pow_zero, one_smul]; exact isIntegral_algebraMap (x := algebraMap E A e)⟩
    | add a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨j, hj⟩ := hb
      refine ⟨m + j, ?_⟩
      have e : f ^ (m + j) • (a + b) = f ^ j • (f ^ m • a) + f ^ m • (f ^ j • b) := by
        rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm j m]
      rw [e]
      exact (hm.smul _).add (hj.smul _)
    | mul a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨j, hj⟩ := hb
      refine ⟨m + j, ?_⟩
      rw [pow_add, ← smul_mul_smul_comm]
      exact hm.mul hj
  obtain ⟨ψ, hψ, -⟩ := AuxNs1172.aux_sym_383 (F := Ω) h_step_47733 χ f hf hχ φ₀.toRingHom h_step_16012
  have h_step_51863 : ∀ a : A, ψ (algebraMap A T a) = φ₀ a := fun a => RingHom.congr_fun hψ a
  have hcomm : ∀ e : E, ψ (algebraMap E T e) = algebraMap E M e := fun e => by
    have := h_step_51863 (algebraMap E A e)
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes] at this
    exact this
  exact ⟨{ ψ with commutes' := hcomm }, fun l => (h_step_51863 ⟨aux_sym_10735 l, MvPolynomial.X l, aeval_X aux_sym_10735 l⟩).trans (hφ₀ l)⟩

theorem eq_of_mvpoly_poly_lem_19 (δ : S.G.AuxStruct13 L) (aux_sym_6377 : S.G.AuxStruct13 Ω) (h_step_41578 : Fin (S.r + 1))
    (aux_sym_10735 : Fin (S.r + 1) → Ω) (hx : aux_sym_6377.AuxNs346 aux_sym_10735) (hxo : aux_sym_10735 h_step_41578 = 1) (hΛ : S.ω.Λ h_step_41578 = ∅)
    (hgen : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.AuxStruct13 M),
      aux_sym_6377.AuxNs3351 S.E X)
    (κ : S.G.AuxStruct13 C) (aux_sym_5653 : Fin (S.r + 1) → C) (hκ : κ.AuxNs346 aux_sym_5653) (h_step_43452 : aux_sym_5653 h_step_41578 = 1)
    (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ))
    (hR : ∀ l, (R l).eval₂ (aeval aux_sym_10735).toRingHom (algebraMap C Ω (aux_sym_5653 l)) = 0)
    (hδ : δ.AuxNs3351 S.E (aux_sym_6377 - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ))
    (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] [IsAlgClosed M]
    (X : S.G.AuxStruct13 M) (x : Fin (S.r + 1) → M) (hX : X.AuxNs346 x) (h_step_8473 : x h_step_41578 = 1)
    (hlead : ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ (η : S.G.AuxStruct13 M) (y : Fin (S.r + 1) → M), κ.AuxNs3351 S.E η ∧ δ.AuxNs3351 S.E (X - η) ∧ η.AuxNs346 y ∧
      y h_step_41578 = 1 := by
  obtain ⟨φ₀, hφ₀⟩ := AuxNs6160.mvpoly_alg_hom_eq_lem_9 (E := S.E) aux_sym_10735 x
    ((AuxStruct13.mvpoly_aeval_iff_lem_9 hx hX hxo h_step_8473).1 (hgen M X))
  obtain ⟨χ, h_step_54562⟩ := alg_hom_eq_of_mvpoly_poly_lem_2 aux_sym_10735 (fun l => algebraMap C Ω (aux_sym_5653 l)) x φ₀ hφ₀ R hR hlead
  let T := Algebra.adjoin S.E (Set.range aux_sym_10735 ∪ Set.range fun l => algebraMap C Ω (aux_sym_5653 l))
  let aux_sym_1703 : Fin (S.r + 1) → T := fun l => ⟨aux_sym_10735 l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩
  let aux_sym_1691 : Fin (S.r + 1) → T := fun l => ⟨algebraMap C Ω (aux_sym_5653 l), Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)⟩
  have h_step_36253 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ).AuxNs346 fun l => T.val (aux_sym_1691 l) :=
    S.G.aux_lem_17408 S.homogeneous _ hκ
  have h_step_19409 : S.ω.auxDef_5983 h_step_41578 fun l => T.val (aux_sym_1691 l) :=
    ⟨hΛ, by simp [aux_sym_1691, h_step_43452], fun i => h_step_36253.aeval_lem_2 S.homogeneous i⟩
  obtain ⟨η, hη⟩ := exists_of_alg_hom_lem_4 S T.val Subtype.val_injective χ h_step_19409
  have hyo : χ (aux_sym_1691 h_step_41578) = 1 := by
    have : aux_sym_1691 h_step_41578 = 1 := Subtype.ext (by simp [aux_sym_1691, h_step_43452])
    rw [this, map_one]
  have hκη : κ.AuxNs3351 S.E η := by
    refine (AuxStruct13.mvpoly_aeval_iff_lem_9 hκ hη h_step_43452 hyo).2 fun q hq => ?_
    have h1 := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (IsScalarTower.toAlgHom S.E C Ω) aux_sym_5653 q
    rw [hq, map_zero] at h1
    have h2 := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 T.val aux_sym_1691 q
    have h3 : aeval aux_sym_1691 q = 0 := Subtype.val_injective (h2.symm.trans h1)
    rw [AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5, h3, map_zero]
  obtain ⟨J, aux_sym_5952, -⟩ := S.aux_lem_8981 T.val Subtype.val_injective χ
  have h1 : (aux_sym_6377, X) ∈ J := (aux_sym_5952 _ _).2 ⟨aux_sym_1703, hx, by convert hX using 1; exact funext h_step_54562⟩
  have h2 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ, η) ∈ J := (aux_sym_5952 _ _).2 ⟨aux_sym_1691, h_step_36253, hη⟩
  have h3 := J.sub_mem h1 h2
  rw [Prod.mk_sub_mk] at h3
  obtain ⟨z, aux_sym_10234, hz2⟩ := (aux_sym_5952 _ _).1 h3
  exact ⟨η, _, hκη, hδ.trans (AuxStruct13.aux_sym_1130 T.val Subtype.val_injective χ z aux_sym_10234 hz2), hη, hyo⟩

end AuxNs3019.AuxNs3294.AuxNs4688
