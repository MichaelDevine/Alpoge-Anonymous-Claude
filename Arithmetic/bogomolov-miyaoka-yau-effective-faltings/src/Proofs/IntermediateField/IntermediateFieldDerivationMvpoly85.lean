module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace46
public import Proofs.Derivation.DerivationMvpolyAlgHomEq5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq47
public import Proofs.Derivation.DerivationMvpolyAlgHom7
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial

namespace AuxNs5573

theorem mvpoly_ring_hom_lem_14 {E K : Type} [Field E] [IsAlgClosed E] [Field K] [Algebra E K] {n : ℕ}
    {ξ : Fin n → K} (hξ : ∃ l, ξ l ∉ Set.range (algebraMap E K)) :
    (zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K))).Infinite := by
  classical
  set I := RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K) with h_step_23368
  have hI : I.IsPrime := RingHom.ker_isPrime _
  intro hfin
  have h_step_3470 : vanishingIdeal E (zeroLocus E I) = I := by
    rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical]
  by_cases aux_sym_2202 : ∃ x ∈ zeroLocus E I, ∀ p : MvPolynomial (Fin n) E, aeval x p = 0 → aeval ξ p = 0
  · obtain ⟨x, -, hx⟩ := aux_sym_2202
    obtain ⟨l, hl⟩ := hξ
    have h : ξ l = algebraMap E K (x l) := by
      have := hx (X l - C (x l)) (by simp)
      simpa [sub_eq_zero] using this
    exact hl ⟨x l, h.symm⟩
  · push_neg at aux_sym_2202
    choose! p hp0 hpne using aux_sym_2202
    have hq' : ∏ x ∈ hfin.toFinset, p x ∈ vanishingIdeal E (zeroLocus E I) := by
      intro y hy
      rw [map_prod]
      exact Finset.prod_eq_zero (hfin.mem_toFinset.2 hy) (hp0 y hy)
    have hq : ∏ x ∈ hfin.toFinset, p x ∈ I := h_step_3470.le hq'
    have aux_sym_2439 : aeval ξ (∏ x ∈ hfin.toFinset, p x) = 0 := RingHom.mem_ker.1 hq
    rw [map_prod] at aux_sym_2439
    exact Finset.prod_ne_zero_iff.2 (fun x hx => hpne x (hfin.mem_toFinset.1 hx)) aux_sym_2439

variable (S : AuxNs1802)

theorem of_derivation_lem_114 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.AuxStruct13 L) (D : Derivation S.E L L) (hD : S.derivationDef_128 D δ ≠ 0) : (S.aux_sym_2671 δ).Infinite := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, β, hβ, h_step_15983⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous (δ : S.ω.AuxStruct13 L)
  have h_step_48668 : ∀ a, S.derivationDef_128 D δ a = S.ω.aux_sym_42 a o β D := fun a =>
    S.G.aux_lem_11449 S.homogeneous a _ h_step_15983 hβ
  have hnc : ∃ l, β l ∉ Set.range (algebraMap S.E L) := by
    by_contra h
    push_neg at h
    apply hD
    funext a
    rw [h_step_48668 a, Pi.zero_apply]
    simp only [AuxNs3590.aux_sym_42]
    refine Finset.sum_eq_zero fun l _ => ?_
    obtain ⟨c, hc⟩ := h l
    rw [← hc, Derivation.map_algebraMap, mul_zero]
  have aux_sym_5944 := mvpoly_ring_hom_lem_14 (E := S.E) hnc
  set Z := zeroLocus S.E (RingHom.ker (aeval β : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L)) with h_step_28647
  have hmem : ∀ x ∈ Z, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval β q = 0 → aeval x q = 0 :=
    fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
  have hex : ∀ x ∈ Z, ∃ p : S.G.AuxStruct13 S.E, p.AuxNs346 x ∧ p ∈ S.aux_sym_2671 δ ∧ x o = 1 := by
    intro x hx
    have hxo : x o = 1 := by
      have := hmem x hx (X o - 1) (by simp [hβ.2.1])
      simpa [sub_eq_zero] using this
    obtain ⟨p, hp⟩ : ∃ p : S.G.AuxStruct13 S.E, p.AuxNs346 x :=
      AuxNs3590.AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous (fun i => by
        have := hmem x hx (map (algebraMap S.k S.E) (S.ρ i)) (by
          rw [aeval_map_algebraMap]; exact hβ.2.2 i)
        simpa [aeval_map_algebraMap] using this) ⟨o, hβ.1, by rw [hxo]; exact one_ne_zero⟩
    exact ⟨p, hp, (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_15983 hp hβ.2.1 hxo).2 (hmem x hx), hxo⟩
  choose! pt aux_sym_2202 using hex
  refine Set.infinite_of_injOn_mapsTo (f := pt) (fun x hx y hy hxy => ?_) (fun x hx => (aux_sym_2202 x hx).2.1) aux_sym_5944
  obtain ⟨hpx, -, hxo⟩ := aux_sym_2202 x hx
  obtain ⟨hpy, -, hyo⟩ := aux_sym_2202 y hy
  rw [hxy] at hpx
  obtain ⟨u, -, hu⟩ := hpx.aux_lem_11091 hpy
  have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
  simpa [hu1] using hu.symm

theorem derivation_sum_eq_zero_of_intermediate_field_lem (aux_sym_6501 : AuxNs1690) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [CharZero K] (P : S.G.AuxStruct13 K) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (hξ : S.ω.auxDef_5983 o ξ) (h_step_39708 : P.AuxNs346 ξ) (hK : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (C : IntermediateField S.E K) (h_step_11520 : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (aux_sym_6910 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • S.ω.aux_sym_42 a o ξ v = 0) :
    ∃ (n : ℕ) (δ : S.G.AuxStruct13 K), 0 < n ∧ (∀ (D' : Derivation S.E K K) i, ∑ a, lam i a • S.derivationDef_128 D' δ a = 0) ∧
      ∀ D : Derivation S.E K K, (∀ f ∈ C, D f = 0) → ∀ a, S.derivationDef_128 D δ a = n • S.ω.aux_sym_42 a o ξ D := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsScalarTower S.k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k S.E K, IsScalarTower.algebraMap_apply S.E C K,
      ← IsScalarTower.algebraMap_apply S.k S.E C]
  have h_step_48668 : ∀ (D' : Derivation S.E K K) a, S.derivationDef_128 D' P a = S.ω.aux_sym_42 a o ξ D' := fun D' a =>
    S.G.aux_lem_11449 S.homogeneous a _ h_step_39708 hξ
  obtain ⟨n, h_step_11317, h_step_28426, hn, h_step_55909, hψ⟩ := aux_sym_6501 S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.closed S.E C K o ξ hξ hK h_step_11520 p
    lam aux_sym_6910
  obtain ⟨ψ, h_step_29585⟩ : ∃ ψ : S.G.AuxStruct13 C, ψ.AuxNs346 h_step_28426 :=
    AuxNs3590.AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous h_step_55909.2.2 ⟨h_step_11317, h_step_55909.1, by rw [h_step_55909.2.1]; exact one_ne_zero⟩
  have h_step_39493 : ∀ (D' : Derivation S.E K K) a,
      S.derivationDef_128 D' (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ) a =
        S.ω.aux_sym_42 a h_step_11317 (fun l => algebraMap C K (h_step_28426 l)) D' := fun D' a =>
    S.G.aux_lem_11449 S.homogeneous a _ (S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k C K) h_step_29585)
      (AuxNs1690.of_alg_hom_lem_196 (IsScalarTower.toAlgHom S.k C K) h_step_55909)
  have h_step_5872 : ∀ (D' : Derivation S.E K K) a,
      S.derivationDef_128 D' (n • P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ) a =
        n • S.ω.aux_sym_42 a o ξ D' - S.ω.aux_sym_42 a h_step_11317 (fun l => algebraMap C K (h_step_28426 l)) D' := by
    intro D' a
    rw [← h_step_48668, ← h_step_39493]
    show S.G.aux_sym_198 S.homogeneous a _ (n • P - _) = _
    rw [map_sub, map_nsmul]
    rfl
  refine ⟨n, n • P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ, hn, fun D' i => ?_,
    fun D hD a => ?_⟩
  · rw [Finset.sum_congr rfl fun a _ => by rw [h_step_5872 D' a, smul_sub, smul_comm (lam i a) n],
      Finset.sum_sub_distrib, ← Finset.smul_sum, sub_eq_zero]
    obtain ⟨aux_sym_10237, aux_sym_5144, h_step_32025⟩ := IntermediateFieldDerivationNs38.exists_of_intermediate_field_lem_6 (C := C) hK
    obtain ⟨Dc, AuxStruct54, v, h_step_21322, hD⟩ := AuxNs3494.derivation_alg_hom_eq_lem_4 h_step_32025 D'
    have h_step_7003 : ∀ (z : Fin (S.r + 1) → K) o', ∑ a, lam i a • S.ω.aux_sym_42 a o' z D' =
        ∑ j, D' (algebraMap C K (aux_sym_5144 j)) * ∑ a, lam i a • S.ω.aux_sym_42 a o' z (AuxStruct54 j) +
          ∑ a, lam i a • S.ω.aux_sym_42 a o' z v := by
      intro z o'
      have aux_sym_8385 : ∀ a, S.ω.aux_sym_42 a o' z D' =
          ∑ j, D' (algebraMap C K (aux_sym_5144 j)) * S.ω.aux_sym_42 a o' z (AuxStruct54 j) + S.ω.aux_sym_42 a o' z v := by
        intro a
        simp only [AuxNs3590.aux_sym_42]
        rw [Finset.sum_congr rfl fun l _ => congrArg (fun t => aeval z (S.ω.c a o' l) * t) (hD (z l))]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [aux_sym_8385, smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    have h_step_30256 : ∑ a, lam i a • S.ω.aux_sym_42 a h_step_11317 (fun l => algebraMap C K (h_step_28426 l)) v = 0 :=
      Finset.sum_eq_zero fun a _ => by
        simp only [AuxNs3590.aux_sym_42, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, smul_zero]
    rw [h_step_7003, h_step_7003, h_step_30256, aux_sym_6910 v i, add_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← AuxNs3494.alg_hom_sum_eq_lem S.ω lam h_step_11317 h_step_28426 (Dc j) (AuxStruct54 j) (h_step_21322 j) i, hψ (AuxStruct54 j) (Dc j) (h_step_21322 j) i,
      mul_smul_comm]
  · have h_step_43690 : S.ω.aux_sym_42 a h_step_11317 (fun l => algebraMap C K (h_step_28426 l)) D = 0 := by
      simp only [AuxNs3590.aux_sym_42]
      exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (hD _ (h_step_28426 l).2)
    rw [h_step_5872, h_step_43690, sub_zero]

end AuxNs5573

open AuxNs5573 AuxNs828.AuxNs440 in
theorem aux_lem_33435 : AuxNs5573 := by
  intro CK aux_sym_6501 aux_sym_8085 S K _ _ _ _ P hP D hD0 h_step_48534
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.k K).injective
  obtain ⟨o, ξ, hξ, h_step_39708, hK⟩ := hP
  have h_step_48668 : ∀ (D' : Derivation S.E K K) a, S.derivationDef_128 D' P a = S.ω.aux_sym_42 a o ξ D' := fun D' a =>
    S.G.aux_lem_11449 S.homogeneous a _ h_step_39708 hξ
  have hCK := CK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o ξ hξ hK
  dsimp only at hCK
  obtain ⟨⟨m₁, e₁, hcon⟩, C, h_step_37186, h_step_27299⟩ := hCK
  have h_step_44985 : AuxNs2099 (fun (D' : Derivation S.E K K) a => S.ω.aux_sym_42 a o ξ D') D := by
    have e : (fun (D' : Derivation S.E K K) a => S.ω.aux_sym_42 a o ξ D') = fun D' => S.derivationDef_128 D' P :=
      funext fun D' => funext fun a => (h_step_48668 D' a).symm
    rw [e]
    exact h_step_48534
  have h_step_11520 : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
    intro f hf
    have hfC : f ∈ C := h_step_27299 f fun D' hD' => by
      obtain ⟨v, aux_sym_6589⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (C := C) D' fun c => (h_step_37186 D').1 hD' c c.2
      rw [← aux_sym_6589]
      exact hf v
    exact ⟨⟨f, hfC⟩, rfl⟩
  obtain ⟨m, p, e, lam, -, h_step_26873, aux_sym_5181⟩ := S.submodule_lin_indep_iff_lem P
  have h_step_40485 : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, lam i a * t a = 0) ↔ t ∈ Submodule.span S.E (Set.range e) := by
    intro t
    have h := aux_sym_5181 S.E t
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at h
    exact h
  have aux_sym_5060 : ∀ (h_step_53604 : Fin S.ω.g → S.E) (t : Fin S.ω.g → S.E), ∑ a, h_step_53604 a * t a = 0 →
      ∑ a, h_step_53604 a • algebraMap S.E K (t a) = 0 := fun h_step_53604 t h => by
    simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
  have aux_sym_6910 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • S.ω.aux_sym_42 a o ξ v = 0 := by
    intro v i
    have aux_sym_6589 : AuxNs2099 (fun (D' : Derivation S.E K K) a => S.ω.aux_sym_42 a o ξ D') (v.restrictScalars S.E) :=
      (h_step_37186 _).2 fun f hf => v.map_algebraMap (⟨f, hf⟩ : C)
    have hw := (hcon _).1 ⟨_, aux_sym_6589, rfl⟩
    refine sum_eq_zero_of_submodule_lem (lam i) _ (fun j => aux_sym_5060 _ _ ?_) hw
    obtain ⟨aux_sym_7535, -, h_step_17915⟩ := (hcon _).2 (Submodule.subset_span ⟨j, rfl⟩)
    have h_step_9469 : ∀ a, S.derivationDef_128 aux_sym_7535 P a = algebraMap S.E K (e₁ j a) := fun a => by
      rw [h_step_48668]
      exact congrFun h_step_17915 a
    exact (h_step_40485 _).2 ((h_step_26873 (e₁ j)).1 ⟨aux_sym_7535, funext h_step_9469⟩) i
  obtain ⟨n, δ, hn, h_step_21687, h_step_17996⟩ := derivation_sum_eq_zero_of_intermediate_field_lem S aux_sym_6501 P hξ h_step_39708 hK C h_step_11520 lam aux_sym_6910
  have h_step_38211 : S.AuxNs5559 P δ := by
    intro h_step_53604 h_step_4369 D'
    refine sum_eq_zero_of_submodule_lem h_step_53604 _ (fun j => aux_sym_5060 _ _ ?_) ((aux_sym_5181 K _).1 (h_step_21687 D'))
    exact h_step_4369 (e j) ((h_step_26873 (e j)).2 (Submodule.subset_span ⟨j, rfl⟩))
  have aux_sym_8036 : S.derivationDef_128 D δ ≠ 0 := by
    intro h0
    apply hD0
    have hw0 : ∀ a, S.ω.aux_sym_42 a o ξ D = 0 := fun a => by
      have h := congrFun h0 a
      rw [h_step_17996 D ((h_step_37186 D).1 h_step_44985) a, Pi.zero_apply] at h
      exact (smul_eq_zero.1 h).resolve_left hn.ne'
    have h_step_12211 := S.spanning K o ξ hξ (D.restrictScalars S.k) hw0
    refine Derivation.ext fun f => ?_
    have hf : f ∈ IntermediateField.adjoin S.E (Set.range ξ) := hK ▸ IntermediateField.mem_top
    exact IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 D (S := Set.range ξ)
      (by rintro _ ⟨l, rfl⟩; exact h_step_12211 l)
      (isAlgebraic_algebraMap (⟨f, hf⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  have hinf := of_derivation_lem_114 S δ D aux_sym_8036
  obtain ⟨c₀, hc₀⟩ := hinf.nonempty
  have hsub := aux_sym_8085 S K K P δ ⟨o, ξ, hξ, h_step_39708, hK⟩ h_step_38211
  haveI : Infinite (S.aux_sym_2671 δ) := hinf.to_subtype
  exact Infinite.of_injective (fun c : S.aux_sym_2671 δ => (⟨c - c₀, hsub c c.2 c₀ hc₀⟩ : S.aux_sym_9847 P))
    fun c c' h => Subtype.ext (sub_left_injective (congrArg Subtype.val h))

end AuxNs3019.AuxNs3294
