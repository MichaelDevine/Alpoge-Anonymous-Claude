module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly72
public import Proofs.MvPolynomial.MvpolyLinearMapRingHom5
public import Proofs.MvPolynomial.MvpolyLinIndepAlgHom2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs4208

theorem intermediate_field_le_of_mvpoly_aeval_lem_2 {E K L n : Type} [Field E] [Field K] [Field L] [Algebra E K] [Algebra E L]
    [Finite n] (ξ : n → K) (x : n → L) (h : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval x q = 0) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range ξ)) := by
  classical
  set aux_sym_3063 := IntermediateField.adjoin E (Set.range x)
  let x' : n → aux_sym_3063 := fun i => ⟨x i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  have hadj : ∀ a : aux_sym_3063, a ∈ IntermediateField.adjoin E (Set.range x') := by
    intro a
    have aux_sym_5060 : (IntermediateField.adjoin E (Set.range x')).map (IntermediateField.val aux_sym_3063) = aux_sym_3063 := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have ha : (a : L) ∈ (IntermediateField.adjoin E (Set.range x')).map (IntermediateField.val aux_sym_3063) := by
      rw [aux_sym_5060]; exact a.2
    obtain ⟨b, hb, hba⟩ := ha
    rwa [show b = a from Subtype.ext hba] at hb
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range x')) aux_sym_3063 := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun a => ?_⟩
    exact isAlgebraic_algebraMap (⟨a, hadj a⟩ : IntermediateField.adjoin E (Set.range x'))
  obtain ⟨t, aux_sym_1270, hB⟩ := exists_isTranscendenceBasis_subset (R := E) (Set.range x')
  choose g hg using fun a : t => aux_sym_1270 a.2
  have hxg : AlgebraicIndependent E (x ∘ g) := by
    have := hB.1.map' (f := IntermediateField.val aux_sym_3063) Subtype.val_injective
    convert this using 1
    funext a
    simp only [Function.comp_apply, IntermediateField.coe_val]
    rw [← hg a]
  set h_step_18946 := IntermediateField.adjoin E (Set.range ξ)
  let aux_sym_444 : n → h_step_18946 := fun i => ⟨ξ i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  have h_step_25785 : AlgebraicIndependent E (aux_sym_444 ∘ g) := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply hxg.eq_zero_of_aeval_eq_zero
    have h1 : aeval ξ (rename g p) = 0 := by
      have := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 h_step_18946.val (aux_sym_444 ∘ g) p
      rw [hp, map_zero] at this
      rw [aeval_rename]
      exact this
    have := h _ h1
    rwa [aeval_rename] at this
  rw [← hB.cardinalMk_eq_trdeg]
  exact h_step_25785.cardinalMk_le_trdeg

theorem derivation_eq_of_alg_hom_lem_2 {E K L M : Type} [Field E] [CharZero E] [Field K] [Field L] [Field M] [Algebra E K]
    [Algebra E L] [Algebra E M] (i : K →ₐ[E] M) (j : L →ₐ[E] M)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i j)) (aux_sym_5977 : Derivation E K K)
    (aux_sym_8582 : Derivation E L L) : ∃ D : Derivation E M M, (∀ a, D (i a) = i (aux_sym_5977 a)) ∧ ∀ c, D (j c) = j (aux_sym_8582 c) := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E K
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis E L
  obtain ⟨D, hD⟩ := IntermediateFieldDerivationNs38.derivation_eq_lem (C := M) (K := M)
    (aux_lem_1474 i j hi hs.1 hs'.1) (Sum.elim (fun t => i (aux_sym_5977 t)) fun t => j (aux_sym_8582 t))
  refine ⟨D, fun a => ?_, fun c => ?_⟩
  · let _ : Algebra K M := i.toRingHom.toAlgebra
    have : IsScalarTower E K M := .of_algebraMap_eq fun c => (i.commutes c).symm
    have aux_sym_6647 : D.compAlgebraMap K - (Algebra.linearMap K M).compDer aux_sym_5977 = 0 := by
      ext f
      rw [Derivation.zero_apply]
      refine IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 _ ?_ (hs.isAlgebraic_field.isAlgebraic f)
      rintro _ ⟨t, rfl⟩
      have h1 : D (i t) = i (aux_sym_5977 t) := by simpa using hD (Sum.inl t)
      rw [Derivation.sub_apply]
      exact sub_eq_zero.2 h1
    have := congrArg (fun d : Derivation E K M => d a) aux_sym_6647
    rw [Derivation.sub_apply, Derivation.zero_apply, sub_eq_zero] at this
    exact this
  · let _ : Algebra L M := j.toRingHom.toAlgebra
    have : IsScalarTower E L M := .of_algebraMap_eq fun c => (j.commutes c).symm
    have aux_sym_6647 : D.compAlgebraMap L - (Algebra.linearMap L M).compDer aux_sym_8582 = 0 := by
      ext f
      rw [Derivation.zero_apply]
      refine IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 _ ?_ (hs'.isAlgebraic_field.isAlgebraic f)
      rintro _ ⟨t, rfl⟩
      have h1 : D (j t) = j (aux_sym_8582 t) := by simpa using hD (Sum.inr t)
      rw [Derivation.sub_apply]
      exact sub_eq_zero.2 h1
    have := congrArg (fun d : Derivation E L M => d c) aux_sym_6647
    rw [Derivation.sub_apply, Derivation.zero_apply, sub_eq_zero] at this
    exact this

variable (S : AuxNs1802) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem aux_eq_zero_lem_1737 (δ : S.G.AuxStruct13 L) : S.derivationDef_128 0 δ = 0 := by
  obtain ⟨o, ζ, h_step_42071, hζ⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous δ
  funext a
  rw [AuxNs1802.derivationDef_128, S.G.aux_lem_11449 S.homogeneous a _ hζ h_step_42071]
  simp [AuxNs3590.aux_sym_42]

end AuxNs4208

theorem aux_lem_20777 : AuxNs4208 := by
  intro S K _ _ _ _ L _ _ _ _ P δ hgen aux_sym_446 h_step_53604 h_step_4369 D'
  classical
  obtain ⟨o, ξ, hξ, hP, h_step_41060⟩ := id hgen
  obtain ⟨M, _, _, _, _, i, j, hi⟩ := AuxNs6160.alg_hom_exists_lem_8 S.k S.E K L
  let WP := AuxNs6160.auxDef_9988 (E := S.E) S.ω o ξ
  have h_step_42257 : ∀ D, S.derivationDef_128 D P = WP D := fun D => funext fun a =>
    S.G.aux_lem_11449 S.homogeneous a (D.restrictScalars S.k) hP hξ
  have h_step_18222 : Function.Injective WP := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro D hD
    rw [LinearMap.mem_ker] at hD
    have hl := S.spanning K o ξ hξ (D.restrictScalars S.k) fun a => congrFun hD a
    rw [Submodule.mem_bot]
    refine Derivation.ext fun f => ?_
    rw [Derivation.zero_apply]
    exact IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 D (S := Set.range ξ)
      (by rintro _ ⟨l, rfl⟩; exact hl l)
      (isAlgebraic_algebraMap (⟨f, h_step_41060 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  obtain ⟨m, e, σ, he, h_step_42657, aux_sym_2720⟩ := IntermediateFieldDerivationNs38.aux_lem_4888 (LinearMap.range WP)
  choose aux_sym_9779 hDs using fun s => LinearMap.mem_range.1 (he s)
  obtain ⟨n, y, hy⟩ := IntermediateFieldDerivationNs38.exists_of_intermediate_field_lem_6 (C := K) h_step_41060
  obtain ⟨bas, -⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (C := K) (K := K) hy
  have hnm : n ≤ m := by
    refine AuxNs4813.le_of_submodule_lin_indep_lem
      (bas.linearIndependent.map' WP (LinearMap.ker_eq_bot.mpr h_step_18222)) e fun t => ?_
    show WP (bas t) ∈ _
    rw [aux_sym_2720 _ (LinearMap.mem_range_self WP (bas t))]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  obtain ⟨Q, hQ⟩ : ∃ Q, S.G.map S.homogeneous (i.restrictScalars S.k) P +
      S.G.map S.homogeneous (j.restrictScalars S.k) δ = Q := ⟨_, rfl⟩
  have hPQ := AuxNs4208.of_alg_hom_lem_198 S P δ aux_sym_446 i j
  rw [hQ] at hPQ
  obtain ⟨b, ξ₁, x, h_step_37020, hQx, h_step_35125, hxc, hspec⟩ := hPQ.aux_lem_7012 S.homogeneous
  have h_step_14620 : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range x)) ≤ n := by
    have := AuxNs4208.intermediate_field_le_of_mvpoly_aeval_lem_2 ξ₁ x hspec
    rwa [AuxNs1802.AuxNs48.aux_sym_5582 S hgen h_step_37020 h_step_35125.2.1, IntermediateField.topEquiv.trdeg_eq,
      ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin] at this
  let F := IntermediateField.adjoin S.E (Set.range x)
  let aux_sym_10451 : Fin (S.r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
  have hxF : IntermediateField.adjoin S.E (Set.range aux_sym_10451) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  obtain ⟨h_step_46425, aux_sym_7006, aux_sym_8175⟩ := IntermediateFieldDerivationNs38.exists_of_intermediate_field_lem_6 (C := F) hxF
  obtain ⟨aux_sym_3938, h_step_47785⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (C := F) (K := F) aux_sym_8175
  have h_step_27243 : h_step_46425 ≤ n := by
    have h1 := aux_sym_8175.cardinalMk_eq_trdeg
    rw [Cardinal.mk_fin] at h1
    exact_mod_cast h1.trans_le h_step_14620
  obtain ⟨w, hw⟩ : ∃ w : Fin h_step_46425 → Fin S.ω.g → M, w = fun u a => F.val (S.ω.aux_sym_42 a b aux_sym_10451 (aux_sym_3938 u)) := ⟨_, rfl⟩
  have hV : ∀ D : Derivation S.E M M, S.derivationDef_128 D Q ∈ Submodule.span M (Set.range w) := by
    intro D
    have h2 : S.derivationDef_128 D Q = fun a => S.ω.aux_sym_42 a b (fun l => F.val (aux_sym_10451 l)) D :=
      funext fun a => S.G.aux_lem_11449 S.homogeneous a _ hQx hxc
    rw [h2, hw]
    exact AuxNs4813.submodule_mem_of_derivation_alg_hom_lem S.ω b aux_sym_10451 aux_sym_8175 (fun u => aux_sym_3938 u) h_step_47785 F.val D
  have h_step_55496 : ∀ (aux_sym_5977 : Derivation S.E K K) (aux_sym_8582 : Derivation S.E L L) (D : Derivation S.E M M),
      (∀ a, D (i a) = i (aux_sym_5977 a)) → (∀ c, D (j c) = j (aux_sym_8582 c)) →
      S.derivationDef_128 D Q = fun a => i (S.derivationDef_128 aux_sym_5977 P a) + j (S.derivationDef_128 aux_sym_8582 δ a) := by
    intro aux_sym_5977 aux_sym_8582 D h_step_44711 h_step_17915
    rw [← hQ]
    funext a
    simp only [AuxNs1802.derivationDef_128, map_add]
    rw [S.G.aux_lem_3786 S.homogeneous (i.restrictScalars S.k) a (aux_sym_5977.restrictScalars S.k) (D.restrictScalars S.k)
      (fun t => h_step_44711 t) P, S.G.aux_lem_3786 S.homogeneous (j.restrictScalars S.k) a (aux_sym_8582.restrictScalars S.k)
      (D.restrictScalars S.k) (fun t => h_step_17915 t) δ]
    rfl
  have hu : ∀ s, (fun a => i (e s a)) ∈ Submodule.span M (Set.range w) := by
    intro s
    obtain ⟨D, h_step_44711, h_step_17915⟩ := AuxNs4208.derivation_eq_of_alg_hom_lem_2 i j hi (aux_sym_9779 s) 0
    have h1 := h_step_55496 (aux_sym_9779 s) 0 D h_step_44711 h_step_17915
    rw [AuxNs4208.aux_eq_zero_lem_1737 S, h_step_42257, hDs] at h1
    have h3 : (fun a => i (e s a)) = S.derivationDef_128 D Q := by
      rw [h1]
      funext a
      simp
    rw [h3]
    exact hV D
  have hind : LinearIndependent M (fun s a => i (e s a)) :=
    AuxNs4813.lin_indep_lem_62 (σ := σ) fun s s' => by
      show i (e s (σ s')) = _
      rw [h_step_42657]
      split_ifs <;> simp
  obtain ⟨D, h_step_44711, h_step_17915⟩ := AuxNs4208.derivation_eq_of_alg_hom_lem_2 i j hi 0 D'
  have hxV := hV D
  rw [h_step_55496 0 D' D h_step_44711 h_step_17915, AuxNs4208.aux_eq_zero_lem_1737 S] at hxV
  generalize aux_sym_6589 : S.derivationDef_128 D' δ = v at hxV ⊢
  have h_step_4201 : (fun a => j (v a)) ∈ Submodule.span M (Set.range w) := by simpa using hxV
  have hxu : (fun a => j (v a)) ∈ Submodule.span M (Set.range fun s a => i (e s a)) := by
    by_contra hx
    have hcons := linearIndependent_fin_cons.2 ⟨hind, hx⟩
    have hle := AuxNs4813.le_of_submodule_lin_indep_lem hcons w fun s => by
      refine Fin.cases ?_ (fun s => ?_) s
      · simpa using h_step_4201
      · simpa using hu s
    omega
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun M).1 hxu
  have hμs : ∀ s, μ s = j (v (σ s)) := by
    intro s
    have := congrFun hμ (σ s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, Finset.sum_eq_single s]
    · rw [h_step_42657, if_pos rfl, map_one, mul_one]
    · intro s' _ hs'
      rw [h_step_42657, if_neg hs', map_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ s) h
  have h_step_20453 : ∀ a, j (v a) = ∑ s, j (v (σ s)) * i (e s a) := by
    intro a
    have := congrFun hμ a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hμs] at this
    exact this.symm
  let B := Submodule.span S.E (Set.range v)
  haveI : Module.Finite S.E B := FiniteDimensional.span_of_finite S.E (Set.finite_range v)
  let aux_sym_5718 := Module.finBasis S.E B
  let l : Fin (Module.finrank S.E B) → L := fun u => (aux_sym_5718 u : L)
  have hl : LinearIndependent S.E l := aux_sym_5718.linearIndependent.map' B.subtype (Submodule.ker_subtype B)
  let d : Fin S.ω.g → Fin (Module.finrank S.E B) → S.E := fun a => aux_sym_5718.repr ⟨v a, Submodule.subset_span ⟨a, rfl⟩⟩
  have h_step_35170 : ∀ a, v a = ∑ u, d a u • l u := fun a => by
    have := congrArg Subtype.val (aux_sym_5718.sum_repr ⟨v a, Submodule.subset_span ⟨a, rfl⟩⟩)
    rw [Submodule.coe_sum] at this
    simpa only [Submodule.coe_smul] using this.symm
  have h_step_36023 : ∀ a u, algebraMap S.E K (d a u) = ∑ s, d (σ s) u • e s a := by
    intro a
    have e1 : j (v a) = ∑ u, algebraMap S.E M (d a u) * j (l u) := by
      rw [h_step_35170 a, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, Algebra.smul_def]
    have e2 : ∀ s, j (v (σ s)) * i (e s a) = ∑ u, (d (σ s) u • i (e s a)) * j (l u) := by
      intro s
      rw [h_step_35170 (σ s), map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, smul_mul_assoc, smul_mul_assoc, mul_comm]
    have aux_sym_7858 := h_step_20453 a
    rw [e1] at aux_sym_7858
    simp only [e2] at aux_sym_7858
    rw [Finset.sum_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib] at aux_sym_7858
    have hs : ∑ u, i (algebraMap S.E K (d a u) - ∑ s, d (σ s) u • e s a) * j (l u) = 0 := by
      rw [← aux_sym_7858]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_sub, map_sum, sub_mul, Finset.sum_mul, i.commutes]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul]
    have h0 := AuxNs4208.eq_zero_of_lin_indep_sum_lem_3 i j hi hl
      (κ := fun u => algebraMap S.E K (d a u) - ∑ s, d (σ s) u • e s a) hs
    intro u
    exact sub_eq_zero.1 (congrFun h0 u)
  have hN : ∀ u, ∃ D : Derivation S.E K K, S.derivationDef_128 D P = fun a => algebraMap S.E K (d a u) := by
    intro u
    refine ⟨∑ s, algebraMap S.E K (d (σ s) u) • aux_sym_9779 s, ?_⟩
    rw [h_step_42257, map_sum]
    funext a
    simp only [map_smul, hDs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h_step_36023 a u]
    simp [Algebra.smul_def]
  have h_step_41741 : ∀ u, ∑ a, h_step_53604 a * d a u = 0 := fun u => h_step_4369 (fun a => d a u) (hN u)
  calc ∑ a, h_step_53604 a • v a = ∑ a, h_step_53604 a • ∑ u, d a u • l u := by simp only [← h_step_35170]
    _ = ∑ u, (∑ a, h_step_53604 a * d a u) • l u := by
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
    _ = 0 := by simp [h_step_41741]

end AuxNs3019.AuxNs3294
