module
public import Proofs.Derivation.DerivationMvpolyAevalEq
public import Proofs.Derivation.DerivationMvpolyFinsetEq10
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom37
public import Proofs.NumberField.NumberFieldMvpolyCard8
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehler16
public import Proofs.IntermediateField.IntermediateFieldKaehlerMvpoly2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation45

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs961
open MvPolynomial Module AuxNs2655
variable {r : ℕ} {k : Type} [Field k] {ι ι' : Type} [Fintype ι'] [DecidableEq ι'] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {F : Type} [Field F] [DecidableEq F]

theorem mem_of_mvpoly_alg_hom_lem_5 [CharZero k] (h_step_23741 : AuxNs6160) (hρ : AuxNs70 ρ)
    {ω : AuxNs3590 ρ} (G : ω.AuxNs4382) (hω : ω.aux_decl_392) [Algebra k F] {σ : ι' → MvPolynomial (Fin (r + 1)) F}
    (hσ : AuxNs70 σ) {E : Type} [Field E] [IsAlgClosed E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {z : Fin (r + 1) → F} {P : G.AuxStruct13 E} (hP : P.AuxNs346 fun l => algebraMap F E (z l))
    (hs : (aux_decl_105 (cardCoeffDef_2 (auxDef_35 σ) ω) (aux_sym_104 k σ)).AuxNs5216 fun j => algebraMap F E (aux_sym_3969 z (auxDef_8043 σ) j)) :
    ∃ H : AddSubgroup (G.AuxStruct13 E), Infinite H ∧ ∀ b ∈ H, (P + b).aux_sym_7508 σ := by
  classical
  obtain ⟨o', K, _, _, ξ, h_step_46660, h_step_31968, h_step_51387, hadj, h_step_19038, hspec, hpos, hrank⟩ := hs
  letI : Algebra k K := ((algebraMap E K).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra F K := ((algebraMap E K).comp (algebraMap F E)).toAlgebra
  haveI : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨o, κ⟩, rfl⟩ : ∃ p, o' = aux_decl_164 (auxDef_35 σ) r p := ⟨_, ((aux_decl_164 (auxDef_35 σ) r).apply_symm_apply o').symm⟩
  obtain ⟨hnone, h_step_6787⟩ := eq_of_finset_lem_309 (S := auxDef_35 σ) h_step_46660
  simp only [Equiv.symm_apply_apply] at hnone h_step_6787
  subst hnone
  have h_step_50772 : ∀ i, aeval ξ (eqns (S := auxDef_35 σ) ρ i) = 0 := fun i => by
    simpa [aeval_map_algebraMap] using h_step_19038 (Sum.inl i)
  have h_step_41378 : ∀ i, aeval ξ (aux_sym_104 k σ (o, i)) = 0 := fun i => by
    simpa [aeval_map_algebraMap] using h_step_19038 (Sum.inr (o, i))
  set ω' := aux_decl_105 (cardCoeffDef_2 (auxDef_35 σ) ω) (aux_sym_104 k σ) with h_step_22505
  have aux_sym_7472 : ω'.auxDef_5983 (aux_decl_164 (auxDef_35 σ) r (o, none)) ξ :=
    ⟨h_step_46660, h_step_51387, fun i => by simpa [aeval_map_algebraMap] using h_step_19038 i⟩
  obtain ⟨m, e, he⟩ := derivation_of_intermediate_field_kaehler_lem (of_mvpoly_lem_158 _ (aux_lem_14168 hω)) aux_sym_7472 hadj hpos hrank
  have aux_sym_10077 : ∀ s : auxDef_35 σ, ξ (aux_decl_164 (auxDef_35 σ) r (o, some (s, 0))) ∈ (algebraMap E K).fieldRange := by
    intro s
    obtain ⟨h0, h1, h2⟩ := aux_eq_lem_1127 h_step_50772 o s
    simp only [h_step_51387, one_pow] at h0 h1 h2
    set cs := ξ (aux_decl_164 (auxDef_35 σ) r (o, some (s, 0)))
    have hw0 : ∀ D : Derivation E K K, ω'.aux_sym_42 (cardDef_146 (auxDef_35 σ) ω.g (.inr (s, 0))) (aux_decl_164 (auxDef_35 σ) r (o, none)) ξ D =
        ξ (aux_decl_164 (auxDef_35 σ) r (o, some (s, 1))) * D cs := fun D => of_derivation_lem_263 ω s 0 o h_step_51387 (D.restrictScalars k)
    have hw1 : ∀ D : Derivation E K K, ω'.aux_sym_42 (cardDef_146 (auxDef_35 σ) ω.g (.inr (s, 1))) (aux_decl_164 (auxDef_35 σ) r (o, none)) ξ D =
        -(ξ (aux_decl_164 (auxDef_35 σ) r (o, some (s, 3))) * cs) * (ξ (aux_decl_164 (auxDef_35 σ) r (o, some (s, 1))) * D cs) := by
      intro D
      refine (of_derivation_lem_263 ω s 1 o h_step_51387 (D.restrictScalars k)).trans ?_
      have hu : ξ (aux_decl_164 (auxDef_35 σ) r (o, some (s, 2))) = 1 - cs := by linear_combination h1
      simp only [aux_sym_373, den, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
      rw [hu]
      simp only [Derivation.coe_restrictScalars, map_sub, Derivation.map_one_eq_zero]
      linear_combination (ξ (aux_decl_164 (auxDef_35 σ) r (o, some (s, 3))) * D cs) * h0
    set i0 := cardDef_146 (auxDef_35 σ) ω.g (.inr (s, 0))
    set aux_sym_7635 := cardDef_146 (auxDef_35 σ) ω.g (.inr (s, 1))
    set aux_sym_4233 := ξ (aux_decl_164 (auxDef_35 σ) r (o, some (s, 3)))
    set lam := -(aux_sym_4233 * cs) with aux_sym_6910
    have hds : ξ (aux_decl_164 (auxDef_35 σ) r (o, some (s, 1))) ≠ 0 := fun h => by simp [h] at h0
    have hvs : aux_sym_4233 ≠ 0 := fun h => by simp [aux_sym_4233, h] at h2
    have h_step_28292 : ∀ j, algebraMap E K (e j aux_sym_7635) = lam * algebraMap E K (e j i0) := by
      intro j
      obtain ⟨D, -, hD⟩ := (he _).2 (Submodule.subset_span ⟨j, rfl⟩)
      have h_step_51736 := congrFun hD i0
      have h_step_48525 := congrFun hD aux_sym_7635
      simp only at h_step_51736 h_step_48525
      rw [← h_step_51736, ← h_step_48525, hw0, hw1]
    by_cases hex : ∃ j, e j i0 ≠ 0
    · obtain ⟨j, hj⟩ := hex
      have hmem : lam ∈ (algebraMap E K).fieldRange := by
        have : lam = algebraMap E K (e j aux_sym_7635) / algebraMap E K (e j i0) := by
          rw [h_step_28292 j, mul_div_assoc, div_self ((map_ne_zero _).2 hj), mul_one]
        rw [this]
        exact div_mem (RingHom.mem_fieldRange.2 ⟨_, rfl⟩) (RingHom.mem_fieldRange.2 ⟨_, rfl⟩)
      have aux_sym_2961 : lam - 1 = -aux_sym_4233 := by linear_combination (-aux_sym_4233) * h1 + h2
      have hcs : cs = lam / (lam - 1) := by
        rw [aux_sym_2961, aux_sym_6910, neg_div_neg_eq, mul_div_cancel_left₀ _ hvs]
      rw [hcs]
      exact div_mem hmem (sub_mem hmem (one_mem _))
    · push_neg at hex
      have hD0 : ∀ D : Derivation E K K, D cs = 0 := by
        intro D
        have hmem := (he _).1 ⟨D, trivial, rfl⟩
        have hle : Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) ≤
            LinearMap.ker (LinearMap.proj i0 : (Fin ω'.g → K) →ₗ[K] K) :=
          Submodule.span_le.2 (by
            rintro _ ⟨j, rfl⟩
            show algebraMap E K (e j i0) = 0
            rw [hex j, map_zero])
        have h : ω'.aux_sym_42 i0 (aux_decl_164 (auxDef_35 σ) r (o, none)) ξ D = 0 := hle hmem
        rw [hw0] at h
        exact (mul_eq_zero.1 h).resolve_left hds
      have halg := IntermediateFieldDerivationNs38.of_derivation_lem_247 hD0
      have aux_sym_8921 := IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible halg.isIntegral)
      exact RingHom.mem_fieldRange.2 (RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E cs aux_sym_8921))
  have h_step_19238 : ∀ κ : AuxNs3155 (auxDef_35 σ), ξ (aux_decl_164 (auxDef_35 σ) r (o, κ)) ∈ (algebraMap E K).fieldRange := by
    rintro (_ | ⟨s, t⟩)
    · rw [h_step_51387]
      exact one_mem _
    · obtain ⟨h0, h1, h2⟩ := aux_eq_lem_1127 h_step_50772 o s
      simp only [h_step_51387, one_pow] at h0 h1 h2
      have hc := aux_sym_10077 s
      have hds : ξ (aux_decl_164 (auxDef_35 σ) r (o, some (s, 1))) = (ξ (aux_decl_164 (auxDef_35 σ) r (o, some (s, 0))))⁻¹ :=
        eq_inv_of_mul_eq_one_right h0
      have hus : ξ (aux_decl_164 (auxDef_35 σ) r (o, some (s, 2))) = 1 - ξ (aux_decl_164 (auxDef_35 σ) r (o, some (s, 0))) := by
        linear_combination h1
      have hvs : ξ (aux_decl_164 (auxDef_35 σ) r (o, some (s, 3))) = (ξ (aux_decl_164 (auxDef_35 σ) r (o, some (s, 2))))⁻¹ :=
        eq_inv_of_mul_eq_one_right h2
      fin_cases t
      · exact hc
      · convert inv_mem hc using 1
        exact hds
      · convert sub_mem (one_mem _) hc using 1
        exact hus
      · convert inv_mem (sub_mem (one_mem _) hc) using 1
        exact hvs.trans (congrArg _ hus)
  set h_step_48968 : Fin (r + 1) → K := fun l => ξ (aux_decl_164 (auxDef_35 σ) r (l, none)) with h_step_7841
  have h_step_38636 : IntermediateField.adjoin E (Set.range h_step_48968) = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    obtain ⟨⟨l, κ⟩, rfl⟩ : ∃ p, j = aux_decl_164 (auxDef_35 σ) r p := ⟨_, ((aux_decl_164 (auxDef_35 σ) r).apply_symm_apply j).symm⟩
    rw [aux_eq_lem_3084 h_step_50772 h_step_51387 l κ]
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (h_step_19238 κ)
    rw [← hx]
    exact mul_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.algebraMap_mem _ x)
  have h_step_4490 : ω.auxDef_5983 o h_step_48968 := ⟨h_step_6787, h_step_51387, fun i => by
    have := h_step_50772 (.inr (.inl (i, none)))
    simpa [eqns, aeval_rename, Function.comp_def, h_step_7841] using this⟩
  have aux_sym_6193 : derivationSubmoduleAlgHomDef (fun (D : Derivation E K K) a => ω.aux_sym_42 a o h_step_48968 D) fun _ => True := by
    refine ⟨m, fun j a => e j (cardDef_146 (auxDef_35 σ) ω.g (.inl a)), fun t => ?_⟩
    let π : (Fin ω'.g → K) →ₗ[K] (Fin ω.g → K) :=
      LinearMap.pi fun a => LinearMap.proj (cardDef_146 (auxDef_35 σ) ω.g (.inl a))
    have hπ : ∀ D : Derivation E K K,
        π (fun a => ω'.aux_sym_42 a (aux_decl_164 (auxDef_35 σ) r (o, none)) ξ D) = fun a => ω.aux_sym_42 a o h_step_48968 D := by
      intro D
      funext a
      exact aux_lem_22597 ω a o h_step_51387 D
    have h_step_26873 : Submodule.span K (Set.range fun j a => algebraMap E K (e j (cardDef_146 (auxDef_35 σ) ω.g (.inl a)))) =
        (Submodule.span K (Set.range fun j a => algebraMap E K (e j a))).map π := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [h_step_26873]
    constructor
    · rintro ⟨D, -, rfl⟩
      exact ⟨_, (he _).1 ⟨D, trivial, rfl⟩, hπ D⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨D, -, rfl⟩ := (he u).2 hu
      exact ⟨D, trivial, (hπ D).symm⟩
  obtain ⟨Ξ, h_step_53136⟩ : ∃ Ξ : G.AuxStruct13 K, Ξ.AuxNs346 h_step_48968 :=
    AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ h_step_4490.2.2 ⟨o, h_step_6787, by rw [h_step_4490.2.1]; exact one_ne_zero⟩
  have hsub := h_step_23741 k r ι ρ hρ ω G hω E K o h_step_48968 Ξ h_step_4490 h_step_53136 h_step_38636 aux_sym_6193
  have h_step_49849 : algebraMap F E (z o) ≠ 0 := by simpa [aux_sym_3969, aux_sym_317] using h_step_31968
  have hP1 : P.AuxNs346 fun l => algebraMap F E (z l) / algebraMap F E (z o) := by
    convert hP.smul (inv_ne_zero h_step_49849) using 1
    funext l
    simp [div_eq_inv_mul]
  have h_step_26869 : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval h_step_48968 q = 0 →
      aeval (fun l => algebraMap F E (z l) / algebraMap F E (z o)) q = 0 := by
    intro q hq
    have := hspec (rename (fun l => aux_decl_164 (auxDef_35 σ) r (l, none)) q) (by rw [aeval_rename]; exact hq)
    simpa [eval_rename, aux_sym_3969, aux_sym_317, Function.comp_def] using this
  have h_step_12322 : Ξ.AuxNs3351 E P :=
    (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_53136 hP1 h_step_4490.2.1 (div_self h_step_49849)).2 h_step_26869
  have h_step_32090 : ∀ s, ξ (aux_decl_164 (auxDef_35 σ) r (o, some (s, 0))) = algebraMap F K (auxDef_8043 σ s) := by
    intro s
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (aux_sym_10077 s)
    have := hspec (X (aux_decl_164 (auxDef_35 σ) r (o, some (s, 0))) - C x) (by simp [← hx])
    have h_step_36799 : algebraMap F E (z o) ≠ 0 := h_step_49849
    simp [aux_sym_3969, aux_sym_317, sub_eq_zero] at this
    rw [← hx, ← this]
    field_simp
    rfl
  have h_step_30134 : ∀ i, aeval Ξ.1.rep (σ i) = 0 :=
    (h_step_53136.aux_sym_7477 hσ).2 fun i => aeval_eq_zero_of_mvpoly_alg_hom_lem σ ξ o h_step_51387 h_step_32090 h_step_41378 i
  let H : AddSubgroup (G.AuxStruct13 E) :=
    { carrier := {b | Ξ.AuxNs3351 E (P + b)}
      zero_mem' := by
        simp only [Set.mem_setOf_eq, add_zero]
        exact h_step_12322
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        have := hsub (P + a) P (P + b) ha h_step_12322 hb
        rwa [show P + a - P + (P + b) = P + (a + b) by abel] at this
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        have := hsub P (P + a) P h_step_12322 ha h_step_12322
        rwa [show P - (P + a) + P = P + -a by abel] at this }
  refine ⟨H, ?_, fun b hb => ?_⟩
  ·
    have aux_sym_5944 := mvpoly_ring_hom_lem_14 (E := E) h_step_38636 hpos
    set Z := zeroLocus E (RingHom.ker (aeval h_step_48968 : MvPolynomial (Fin (r + 1)) E →ₐ[E] K)) with h_step_28647
    have hmem : ∀ x ∈ Z, ∀ q : MvPolynomial (Fin (r + 1)) E, aeval h_step_48968 q = 0 → aeval x q = 0 :=
      fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
    have hex : ∀ x ∈ Z, ∃ p : G.AuxStruct13 E, p.AuxNs346 x ∧ Ξ.AuxNs3351 E p ∧ x o = 1 := by
      intro x hx
      have hxo : x o = 1 := by
        have := hmem x hx (X o - 1) (by simp [h_step_7841, h_step_51387])
        simpa [sub_eq_zero] using this
      obtain ⟨p, hp⟩ : ∃ p : G.AuxStruct13 E, p.AuxNs346 x :=
        AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ (fun i => by
          have := hmem x hx _ (show aeval h_step_48968 (map (algebraMap k E) (ρ i)) = 0 by
            rw [aeval_map_algebraMap]; exact h_step_4490.2.2 i)
          simpa [aeval_map_algebraMap] using this) ⟨o, h_step_6787, by rw [hxo]; exact one_ne_zero⟩
      exact ⟨p, hp, (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_53136 hp h_step_4490.2.1 hxo).2 (hmem x hx), hxo⟩
    choose! pt aux_sym_2202 using hex
    have hinj : Set.InjOn pt Z := by
      intro x hx y hy hxy
      obtain ⟨hpx, -, hxo⟩ := aux_sym_2202 x hx
      obtain ⟨hpy, -, hyo⟩ := aux_sym_2202 y hy
      rw [hxy] at hpx
      obtain ⟨u, -, hu⟩ := hpx.aux_lem_11091 hpy
      have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
      simpa [hu1] using hu.symm
    have h_step_34674 : ∀ x ∈ Z, pt x - P ∈ H := fun x hx => by
      have h := (aux_sym_2202 x hx).2.1
      rw [show pt x = P + (pt x - P) by abel] at h
      exact h
    haveI : Infinite Z := aux_sym_5944.to_subtype
    exact Infinite.of_injective (fun x : Z => (⟨pt x - P, h_step_34674 x x.2⟩ : H)) fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 (by simpa using congrArg Subtype.val hxy))
  ·
    intro i
    obtain ⟨e', aux_sym_7719⟩ := hσ i
    have := (hb : Ξ.AuxNs3351 E (P + b)) (map (algebraMap F E) (σ i)) e' (aux_sym_7719.map _)
      (by rw [aeval_map_algebraMap]; exact h_step_30134 i)
    rwa [aeval_map_algebraMap] at this

end AuxNs3019.AuxNs3294.AuxNs961
