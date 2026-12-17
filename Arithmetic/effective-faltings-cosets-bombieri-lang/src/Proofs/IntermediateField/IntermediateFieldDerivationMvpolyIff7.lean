module
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom30
public import Proofs.Derivation.DerivationMvpolySubmodule10
public import Proofs.Ideal.IdealLocalizationRingHomExists

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2887
open MvPolynomial AuxNs3590
variable (S : AuxNs1802)

section
variable {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem aeval_iff_of_mvpoly_lem_7 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.AuxStruct13 M}
    {x y : Fin (S.r + 1) → M} (hx : P.AuxNs346 x) (hy : P.AuxNs346 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.aux_lem_11091 hy
  rw [AuxNs6160.aeval_eq_of_mvpoly_lem_114 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem of_alg_hom_lem_170 {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K)
    (hi : Function.Injective i) (φ : A →ₐ[S.E] L) {J : AddSubgroup (S.G.AuxStruct13 K × S.G.AuxStruct13 L)}
    (aux_sym_5952 : ∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.AuxNs346 (fun l => i (z l)) ∧ p.AuxNs346 fun l => φ (z l))
    {P : S.G.AuxStruct13 K} {p : S.G.AuxStruct13 L} (h : (P, p) ∈ J) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)} (hxo : x o = 1)
    (hP : P.AuxNs346 fun l => i (x l)) : p.AuxNs346 fun l => φ (x l) := by
  obtain ⟨z, hPz, hpz⟩ := (aux_sym_5952 P p).1 h
  obtain ⟨u, -, hz⟩ := hP.aux_lem_11091 hPz
  have h_step_49849 : ∀ l, z l = z o * x l := by
    intro l
    apply hi
    have h1 := congrFun hz l
    have h2 := congrFun hz o
    simp only [Pi.smul_apply, smul_eq_mul, hxo, map_one, mul_one] at h1 h2
    rw [map_mul, h1, h2]
  have h_step_519 : p.AuxNs346 (φ (z o) • fun l => φ (x l)) := by
    convert hpz using 1
    funext l
    rw [h_step_49849 l, map_mul]
    rfl
  have hc : φ (z o) ≠ 0 := by
    intro h0
    obtain ⟨aux_sym_8036, -⟩ := h_step_519
    exact aux_sym_8036 (by rw [h0, zero_smul])
  have := h_step_519.smul (inv_ne_zero hc)
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

private theorem exists_of_alg_hom_lem_4 {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K)
    (hi : Function.Injective i) (φ : A →ₐ[S.E] L) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)}
    (ho : S.ω.auxDef_5983 o fun l => i (x l)) : ∃ p : S.G.AuxStruct13 L, p.AuxNs346 fun l => φ (x l) := by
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

private theorem aux_lem_518 {s : Set K} (hs : s.Finite) : (Algebra.adjoin S.E s).FG :=
  ⟨hs.toFinset, by rw [Set.Finite.coe_toFinset]⟩

private theorem alg_hom_nonempty_of_subalgebra_lem (T : Subalgebra S.E K) (hT : T.FG) : Nonempty (T →ₐ[S.E] S.E) := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : Algebra.FiniteType S.E T := (Subalgebra.fg_iff_finiteType T).1 hT
  obtain ⟨f, aux_sym_706, aux_sym_9549⟩ := aux_decl_859 S.E T (algebraMap S.E T).injective
  obtain ⟨ψ, hψ, -⟩ := aux_sym_9549 S.E (RingHom.id S.E) aux_sym_706
  exact ⟨{ ψ with commutes' := fun e => RingHom.congr_fun hψ e }⟩

private theorem aux_lem_32872 {Z : S.G.AuxStruct13 K} {H₀ : AddSubgroup (S.G.AuxStruct13 S.E)} (aux_sym_5944 : S.aux_sym_2671 Z = H₀)
    (m : ℕ) : Z.AuxNs3351 S.E (m • Z) := by
  have h1 : S.mvpolyAevalDef_87 (S.aux_sym_2671 Z) Z := (AuxNs1802.IntermediateFieldNumberFieldNs17.aux_iff_lem_537 S Z Z).2 fun _ _ _ h => h
  have h2 := AuxNs855.aux_lem_31425 S h1 (m : ℤ)
  rw [natCast_zsmul] at h2
  refine (AuxNs1802.IntermediateFieldNumberFieldNs17.aux_iff_lem_537 S Z (m • Z)).1 fun q e hq h_step_17180 => h2 q e hq ?_
  rintro _ ⟨p, hp, rfl⟩
  apply h_step_17180
  rw [aux_sym_5944] at hp ⊢
  exact H₀.zsmul_mem hp m

private theorem aux_lem_13201 {Z : S.G.AuxStruct13 K} (aux_sym_5944 : S.AuxNs48 Z) {m : ℕ} (hm : m ≠ 0)
    (h : Z.AuxNs3351 S.E (m • Z)) : (m • Z).AuxNs3351 S.E Z := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  obtain ⟨o, x, ho, hx⟩ := AuxStruct13.aux_exists_lem_557 S.homogeneous (m • Z)
  obtain ⟨b, y, -, hy⟩ := AuxStruct13.aux_exists_lem_557 S.homogeneous Z
  have hyo : y o ≠ 0 := h.aux_sym_356 hy hx (by rw [ho.2.1]; exact one_ne_zero)
  have hξ : Z.AuxNs346 ((y o)⁻¹ • y) := hy.smul (inv_ne_zero hyo)
  have h_step_52872 : ((y o)⁻¹ • y) o = 1 := by simp [hyo]
  have h_step_31287 : S.ω.auxDef_5983 o ((y o)⁻¹ • y) := ⟨ho.1, h_step_52872, fun i => hξ.aeval_lem_2 S.homogeneous i⟩
  have htop := AuxNs1802.IntermediateFieldNumberFieldNs17.AuxNs48.aux_sym_5582 S aux_sym_5944 hξ
  set K' := IntermediateField.adjoin S.E (Set.range x)
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap S.E K').injective
  have hD : ∀ (D : Derivation K' K K) t, D t = 0 := by
    intro D t
    set D₁ : Derivation S.E K K := D.restrictScalars S.E
    have h_step_48668 : ∀ a, S.G.aux_sym_198 S.homogeneous a (D₁.restrictScalars S.k) Z = 0 := by
      intro a
      have h1 : S.G.aux_sym_198 S.homogeneous a (D₁.restrictScalars S.k) (m • Z) = 0 := by
        rw [AuxNs3590.AuxNs4382.aux_lem_11449 S.G S.homogeneous a _ hx ho]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hxl : D (x l) = 0 :=
          D.map_algebraMap (⟨x l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : K')
        simp [D₁, hxl]
      rw [map_nsmul, nsmul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hm)
    have aux_sym_2720 := S.spanning K o _ h_step_31287 (D₁.restrictScalars S.k) fun a => by
      rw [← AuxNs3590.AuxNs4382.aux_lem_11449 S.G S.homogeneous a _ hξ h_step_31287]
      exact h_step_48668 a
    have ht : t ∈ IntermediateField.adjoin S.E (Set.range ((y o)⁻¹ • y)) := htop ▸ IntermediateField.mem_top
    exact IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 D₁ (S := Set.range ((y o)⁻¹ • y))
      (by rintro _ ⟨l, rfl⟩; exact aux_sym_2720 l)
      (isAlgebraic_algebraMap (⟨t, ht⟩ : IntermediateField.adjoin S.E (Set.range ((y o)⁻¹ • y))))
  haveI : Algebra.IsAlgebraic K' K :=
    ⟨fun t => IntermediateFieldDerivationNs38.of_derivation_lem_247 (E := K') fun D => hD D t⟩
  have aux_sym_6778 : Algebra.trdeg S.E K = Algebra.trdeg S.E K' := by
    rw [← trdeg_add_eq (R := S.E) (S := K') (A := K), trdeg_eq_zero (R := K') (A := K), add_zero]
  refine h.of_intermediate_field_lem_3 hξ hx h_step_52872 ho.2.1 (le_of_eq ?_)
  rw [htop, IntermediateField.topEquiv.trdeg_eq, aux_sym_6778]

private theorem aux_sym_3218 {Z : S.G.AuxStruct13 K} {m : ℕ} (h : (m • Z).AuxNs3351 S.E Z) :
    ∃ (G : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), G.IsHomogeneous e ∧ aeval (m • Z).1.rep G ≠ 0 ∧
      ∀ p ∈ S.aux_sym_2671 (m • Z), aeval p.1.rep G ≠ 0 → ∃ a ∈ S.aux_sym_2671 Z, m • a = p := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, y, ho, hy⟩ := AuxStruct13.aux_exists_lem_557 S.homogeneous Z
  have hwo : (m • Z).1.rep o ≠ 0 := h.aux_sym_356 (AuxStruct13.aux_lem_21389 _) hy (by rw [ho.2.1]; exact one_ne_zero)
  set y' : Fin (S.r + 1) → K := ((m • Z).1.rep o)⁻¹ • (m • Z).1.rep
  have hy' : (m • Z).AuxNs346 y' := (AuxStruct13.aux_lem_21389 _).smul (inv_ne_zero hwo)
  have h_step_37736 : y' o = 1 := by simp [y', hwo]
  set R := (aeval y' : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  set T := Algebra.adjoin S.E (Set.range y ∪ Set.range y')
  have hRT : R ≤ T := by
    have hR : R = Algebra.adjoin S.E (Set.range y') := (Algebra.adjoin_range_eq_range_aeval S.E y').symm
    rw [hR]
    exact Algebra.adjoin_mono Set.subset_union_right
  letI : Algebra R T := (Subalgebra.inclusion hRT).toRingHom.toAlgebra
  haveI : IsScalarTower S.E R T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType S.E T := (Subalgebra.fg_iff_finiteType T).1
    (aux_lem_518 S ((Set.finite_range y).union (Set.finite_range y')))
  haveI : Algebra.FiniteType R T := Algebra.FiniteType.of_restrictScalars_finiteType S.E R T
  obtain ⟨f, aux_sym_706, aux_sym_9549⟩ := aux_decl_859 R T (Subalgebra.inclusion_injective hRT)
  obtain ⟨F, hF⟩ := (AlgHom.mem_range _).1 f.2
  obtain ⟨h_step_34927, h_step_1316, aux_sym_398⟩ := mvpoly_aeval_eq_lem_117 F o F.totalDegree le_rfl
  have hG := (isHomogeneous_X S.E o).mul h_step_1316
  refine ⟨X o * h_step_34927, 1 + F.totalDegree, hG, ?_, ?_⟩
  · have hf : (f : K) ≠ 0 := fun h0 => aux_sym_706 (Subtype.ext h0)
    rw [Ne, aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 _) hy' hG, map_mul, aeval_X, h_step_37736, one_mul, aux_sym_398 K y' h_step_37736, hF]
    exact hf
  intro p hp h_step_15045
  have hpo : p.1.rep o ≠ 0 := fun h0 => h_step_15045 (by simp [h0])
  set x := (p.1.rep o)⁻¹ • p.1.rep
  have hx : p.AuxNs346 x := (AuxStruct13.aux_lem_21389 p).smul (inv_ne_zero hpo)
  have hxo : x o = 1 := by simp [x, hpo]
  obtain ⟨φ, hφ⟩ := AuxNs6160.mvpoly_alg_hom_eq_lem_9 (E := S.E) y' x
    ((AuxStruct13.mvpoly_aeval_iff_lem_9 hy' hx h_step_37736 hxo).1 hp)
  have h_step_10959 : φ.comp (aeval y').rangeRestrict = aeval x := MvPolynomial.algHom_ext fun l => by
    rw [AlgHom.comp_apply, aeval_X, ← hφ l]
    congr 1
    exact Subtype.ext (aeval_X y' l)
  have h_step_16012 : φ f ≠ 0 := by
    have hfq : f = (aeval y').rangeRestrict F := Subtype.ext hF.symm
    rw [hfq, ← AlgHom.comp_apply, h_step_10959, ← aux_sym_398 S.E x hxo]
    intro h0
    apply h_step_15045
    rw [aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 p) hx hG, map_mul, h0, mul_zero]
  obtain ⟨ψ, hψ, -⟩ := aux_sym_9549 S.E φ.toRingHom h_step_16012
  have h_step_29662 : ∀ r : R, ψ (algebraMap R T r) = φ r := fun r => RingHom.congr_fun hψ r
  have hcomm : ∀ e : S.E, ψ (algebraMap S.E T e) = e := fun e => by
    have := h_step_29662 (algebraMap S.E R e)
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes] at this
    exact this
  let χ : T →ₐ[S.E] S.E := { ψ with commutes' := hcomm }
  let aux_sym_10145 : Fin (S.r + 1) → T := fun l => ⟨y l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩
  let h_step_42331 : Fin (S.r + 1) → R := fun l => ⟨y' l, X l, aeval_X y' l⟩
  obtain ⟨J, aux_sym_5952, -⟩ := AuxNs1802.IntermediateFieldNumberFieldNs17.aux_lem_8981 S T.val Subtype.val_injective χ
  obtain ⟨v', hv'⟩ := exists_of_alg_hom_lem_4 S T.val Subtype.val_injective χ (x := aux_sym_10145) ho
  have h_step_44086 : (Z, v') ∈ J := (aux_sym_5952 Z v').2 ⟨aux_sym_10145, hy, hv'⟩
  have h_step_24254 : (m • Z, m • v') ∈ J := J.nsmul_mem h_step_44086 m
  have h_step_27897 := of_alg_hom_lem_170 S T.val Subtype.val_injective χ aux_sym_5952 h_step_24254 (x := fun l => algebraMap R T (h_step_42331 l))
    (o := o) (Subtype.ext h_step_37736) hy'
  have h_step_40667 : (fun l => χ (algebraMap R T (h_step_42331 l))) = x := funext fun l => (h_step_29662 _).trans (hφ l)
  rw [h_step_40667] at h_step_27897
  exact ⟨v', AuxStruct13.aux_sym_1130 T.val Subtype.val_injective χ aux_sym_10145 hy hv', AuxStruct13.AuxNs346.ext h_step_27897 hx⟩

private theorem aeval_ne_zero_of_mvpoly_lem_4 {W : S.G.AuxStruct13 K} {H₀ : AddSubgroup (S.G.AuxStruct13 S.E)} (hW : S.aux_sym_2671 W = H₀)
    {G : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hG : G.IsHomogeneous e) (h_step_18235 : aeval W.1.rep G ≠ 0)
    {v : S.G.AuxStruct13 S.E} (aux_sym_6589 : v ∈ H₀) : ∃ u ∈ H₀, aeval u.1.rep G ≠ 0 ∧ aeval (u + v).1.rep G ≠ 0 := by
  classical
  have aux_sym_5060 : ∀ t : S.G.AuxStruct13 S.E, S.const S.E t = t := fun t => S.G.aux_eq_lem_282 S.homogeneous t
  have hsub : S.aux_sym_2671 W ⊆ S.aux_sym_2671 (W + S.const K v) := by
    intro p hp
    have h_step_40064 : p - v ∈ S.aux_sym_2671 W := by
      rw [hW] at hp ⊢
      exact H₀.sub_mem hp aux_sym_6589
    have := AuxNs1802.IntermediateFieldNumberFieldNs17.aux_lem_4870 S h_step_40064 v
    rwa [aux_sym_5060, sub_add_cancel] at this
  have h_step_34033 : (W + S.const K v).AuxNs3351 S.E W :=
    (AuxNs1802.IntermediateFieldNumberFieldNs17.aux_iff_lem_537 S _ W).1 fun q e hq h0 =>
      (AuxNs1802.IntermediateFieldNumberFieldNs17.aux_iff_lem_537 S W W).2 (fun _ _ _ h => h) q e hq fun p hp => h0 p (hsub hp)
  have h_step_2840 : aeval (W + S.const K v).1.rep G ≠ 0 := fun h0 => h_step_18235 (h_step_34033 G e hG h0)
  obtain ⟨o, w, ho, hw⟩ := AuxStruct13.aux_exists_lem_557 S.homogeneous W
  obtain ⟨o', w', ho', hw'⟩ := AuxStruct13.aux_exists_lem_557 S.homogeneous (W + S.const K v)
  have hg : aeval w G ≠ 0 := by rwa [Ne, ← aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 W) hw hG]
  have hg' : aeval w' G ≠ 0 := by rwa [Ne, ← aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 _) hw' hG]
  set T := Algebra.adjoin S.E (Set.range w ∪ Set.range w' ∪ {(aeval w G * aeval w' G)⁻¹})
  obtain ⟨χ⟩ := alg_hom_nonempty_of_subalgebra_lem S T (aux_lem_518 S
    (((Set.finite_range w).union (Set.finite_range w')).union (Set.finite_singleton _)))
  let h_step_51267 : Fin (S.r + 1) → T := fun l => ⟨w l, Algebra.subset_adjoin (Or.inl (Or.inl ⟨l, rfl⟩))⟩
  let h_step_7125 : Fin (S.r + 1) → T := fun l => ⟨w' l, Algebra.subset_adjoin (Or.inl (Or.inr ⟨l, rfl⟩))⟩
  let h_step_43384 : T := ⟨_, Algebra.subset_adjoin (Or.inr rfl)⟩
  have e1 : ((aeval h_step_51267 G : T) : K) = aeval w G := (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 T.val h_step_51267 G).symm
  have e2 : ((aeval h_step_7125 G : T) : K) = aeval w' G := (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 T.val h_step_7125 G).symm
  have hunit : aeval h_step_51267 G * aeval h_step_7125 G * h_step_43384 = 1 := Subtype.ext (by
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, e1, e2, Subalgebra.coe_one]
    exact mul_inv_cancel₀ (mul_ne_zero hg hg'))
  have hχ := congrArg χ hunit
  rw [map_mul, map_mul, map_one] at hχ
  have hc1 : χ (aeval h_step_51267 G) ≠ 0 := fun h0 => by
    rw [h0, zero_mul, zero_mul] at hχ
    exact zero_ne_one hχ
  have aux_sym_514 : χ (aeval h_step_7125 G) ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hχ
    exact zero_ne_one hχ
  obtain ⟨J, aux_sym_5952, hc⟩ := AuxNs1802.IntermediateFieldNumberFieldNs17.aux_lem_8981 S T.val Subtype.val_injective χ
  obtain ⟨u, hu⟩ := exists_of_alg_hom_lem_4 S T.val Subtype.val_injective χ (x := h_step_51267) ho
  have h_step_29740 : (W, u) ∈ J := (aux_sym_5952 W u).2 ⟨h_step_51267, hw, hu⟩
  have h_step_46283 : (W + S.const K v, u + v) ∈ J := by
    have := J.add_mem h_step_29740 (hc v)
    rwa [Prod.mk_add_mk, aux_sym_5060] at this
  have huv := of_alg_hom_lem_170 S T.val Subtype.val_injective χ aux_sym_5952 h_step_46283 (x := h_step_7125) (o := o') (Subtype.ext ho'.2.1) hw'
  refine ⟨u, ?_, ?_, ?_⟩
  · have hu' : u ∈ S.aux_sym_2671 W := AuxStruct13.aux_sym_1130 T.val Subtype.val_injective χ h_step_51267 hw hu
    rwa [hW] at hu'
  · rw [Ne, aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 u) hu hG, AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5]
    exact hc1
  · rw [Ne, aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 _) huv hG, AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5]
    exact aux_sym_514

end

theorem of_intermediate_field_lem_12 (H : AddSubgroup (S.G.AuxStruct13 S.E))
    (hH : ∀ p : S.G.AuxStruct13 S.E, S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) p → p ∈ H) {d : ℕ}
    (hd : intermediateFieldDef_65 S (H : Set (S.G.AuxStruct13 S.E)) d) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {Z : S.G.AuxStruct13 K}
    (aux_sym_5944 : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) Z) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K}
    (hy : Z.AuxNs346 y) (hb : S.ω.auxDef_5983 b y) (h_step_29461 : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)))
    (H₀ : AddSubgroup (S.G.AuxStruct13 S.E)) (h_step_265 : S.aux_sym_2671 Z = H₀) : AuxNs53 H₀ := by
  intro m hm v aux_sym_6589
  obtain ⟨K₀, Z₀, hgen, aux_sym_5060⟩ := AuxNs1802.IntermediateFieldNumberFieldNs17.aux_lem_2460 S Z
  have hloc : S.aux_sym_2671 Z₀ = H₀ := by rw [← h_step_265, ← aux_sym_5060, AuxNs1802.IntermediateFieldNumberFieldNs17.eq_of_alg_hom_lem_17]
  have h1 := aux_lem_32872 S hloc m
  have h2 := aux_lem_13201 S hgen hm h1
  have h_step_55922 : S.aux_sym_2671 (m • Z₀) = H₀ := by
    rw [← hloc]
    ext p
    exact ⟨fun hp => h1.trans hp, fun hp => h2.trans hp⟩
  obtain ⟨G, e, hG, h_step_18235, aux_sym_9549⟩ := aux_sym_3218 S h2
  obtain ⟨u, hu, h_step_38913, h_step_11809⟩ := aeval_ne_zero_of_mvpoly_lem_4 S h_step_55922 hG h_step_18235 aux_sym_6589
  obtain ⟨a, ha, hau⟩ := aux_sym_9549 u (h_step_55922 ▸ hu) h_step_38913
  obtain ⟨c, hc, hcu⟩ := aux_sym_9549 (u + v) (h_step_55922 ▸ H₀.add_mem hu aux_sym_6589) h_step_11809
  rw [hloc] at ha hc
  exact ⟨c - a, H₀.sub_mem hc ha, by rw [nsmul_sub, hcu, hau, add_sub_cancel_left]⟩

end AuxNs3019.AuxNs3294.AuxNs2887
