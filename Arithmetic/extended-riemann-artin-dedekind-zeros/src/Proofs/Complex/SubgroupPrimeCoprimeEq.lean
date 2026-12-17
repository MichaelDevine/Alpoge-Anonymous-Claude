module

public import Proofs.Submodule.SubmoduleSubgroupPrime
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

namespace aux_sym_10207

open scoped Classical

open Module

namespace SubgroupPrimeNs

theorem eq_of_coprime_lem_10 {Q : Type*} [Group Q] {p b : ℕ} (hQ : IsPGroup p Q)
    (hb : b.Coprime p) {q : Q} (hq : q ^ b = 1) : q = 1 := by
  obtain ⟨k, hk⟩ := hQ q
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_right k hb)
    (orderOf_dvd_of_pow_eq_one hq) (orderOf_dvd_of_pow_eq_one hk))

end SubgroupPrimeNs

theorem subgroup_eq_of_prime_lem {G : Type*} [Group G] [Fintype G] (x : G) (p : ℕ)
    (hp : p.Prime) :
    ∃ (H : Subgroup G) (m : ℕ), AuxNs2126 H ∧ subgroupComplexDef_12 H 1 x = m ∧ ¬ p ∣ m := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, b, hab, aux_sym_6233⟩ : ∃ e b : ℕ, p ^ e * b = orderOf x ∧ b.Coprime p :=
    ⟨_, _, Nat.ordProj_mul_ordCompl_eq_self _ _,
      (Nat.coprime_ordCompl hp (orderOf_pos x).ne').symm⟩
  have hpe : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  have aux_sym_989 : b ≠ 0 := by
    rintro rfl
    exact (orderOf_pos x).ne' (by rw [← hab, mul_zero])
  have h_step_46450 : orderOf (x ^ (p ^ e)) = b := by
    rw [orderOf_pow_of_dvd hpe (Dvd.intro _ hab), ← hab,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hpe)]
  have h_step_29871 : orderOf (x ^ b) = p ^ e := by
    rw [orderOf_pow_of_dvd aux_sym_989 (Dvd.intro_left _ hab), ← hab,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero aux_sym_989)]
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_right e aux_sym_6233).symm
  have hx : x = (x ^ b) ^ v * (x ^ (p ^ e)) ^ u := by
    rw [← zpow_natCast x b, ← zpow_natCast x (p ^ e), ← zpow_mul, ← zpow_mul, ← zpow_add,
      show (b : ℤ) * v + ((p ^ e : ℕ) : ℤ) * u = 1 by linear_combination huv, zpow_one]
  set C : Subgroup G := Subgroup.zpowers (x ^ (p ^ e)) with h_step_29206
  have h_step_31772 : IsCyclic C := Subgroup.isCyclic_zpowers _
  set N : Subgroup G := Subgroup.normalizer (C : Set G) with h_step_50861
  have h_step_37224 : C ≤ Subgroup.zpowers x :=
    Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _)
  have h_step_14239 : Subgroup.zpowers x ≤ N :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer h_step_37224).mp (Subgroup.normal_of_isMulCommutative _)
  have h_step_12645 : C ≤ N := Subgroup.le_normalizer
  have h_step_35666 : Nat.card C = b := by rw [h_step_29206, Nat.card_zpowers, h_step_46450]
  have h_step_48135 : (C.subgroupOf N).Normal := Subgroup.normal_in_normalizer
  let φ : N →* N ⧸ C.subgroupOf N := QuotientGroup.mk' (C.subgroupOf N)
  obtain ⟨Q⟩ : Nonempty (Sylow p (N ⧸ C.subgroupOf N)) := inferInstance
  set H' : Subgroup N := (Q : Subgroup (N ⧸ C.subgroupOf N)).comap φ with h_step_8668
  set H : Subgroup G := H'.map N.subtype with h_step_41540
  have hmem : ∀ n : N, (n : G) ∈ H ↔ n ∈ H' := fun n =>
    Subgroup.mem_map_iff_mem N.subtype_injective
  have hHN : H ≤ N := Subgroup.map_subtype_le H'
  have h_step_34840 : C ≤ H := by
    intro g hg
    refine (hmem ⟨g, h_step_12645 hg⟩).mpr ?_
    rw [h_step_8668, Subgroup.mem_comap]
    have h1 : φ ⟨g, h_step_12645 hg⟩ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hg)
    rw [h1]
    exact one_mem _
  have h_step_6224 : H'.index = (Q : Subgroup (N ⧸ C.subgroupOf N)).index :=
    Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)
  have h_step_51334 : ¬ p ∣ (Q : Subgroup (N ⧸ C.subgroupOf N)).index := Q.not_dvd_index
  have h_step_6180 : AuxNs2126 H := by
    refine ⟨p, C.subgroupOf H, hp, ?_, ?_, ?_, ?_⟩
    · exact isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe h_step_34840).symm
        (MulEquiv.surjective _)
    · exact (Subgroup.normal_subgroupOf_iff_le_normalizer h_step_34840).mpr hHN
    · rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe h_step_34840).toEquiv, h_step_35666]
      exact aux_sym_6233
    · obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp Q.isPGroup'
      refine ⟨k, ?_⟩
      have h1 := Subgroup.relIndex_mul_index h_step_34840
      have h2 := Subgroup.relIndex_mul_index h_step_12645
      have h3 : H.index = H'.index * N.index := Subgroup.index_map_subtype H'
      have h4 : (C.subgroupOf N).index =
          Nat.card (Q : Subgroup (N ⧸ C.subgroupOf N)) *
            (Q : Subgroup (N ⧸ C.subgroupOf N)).index := by
        rw [Subgroup.index_eq_card, Subgroup.card_mul_index]
      have aux_sym_2439 : (Q : Subgroup (N ⧸ C.subgroupOf N)).index ≠ 0 :=
        Subgroup.index_ne_zero_of_finite
      have aux_sym_1930 : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      change C.relIndex H = p ^ k
      rw [← hk]
      have h5 : C.relIndex H * ((Q : Subgroup (N ⧸ C.subgroupOf N)).index * N.index) =
          Nat.card (Q : Subgroup (N ⧸ C.subgroupOf N)) *
            ((Q : Subgroup (N ⧸ C.subgroupOf N)).index * N.index) := by
        calc C.relIndex H * ((Q : Subgroup (N ⧸ C.subgroupOf N)).index * N.index)
            = C.relIndex H * H.index := by rw [h3, h_step_6224]
          _ = C.index := h1
          _ = (C.subgroupOf N).index * N.index := h2.symm
          _ = _ := by rw [h4, mul_assoc]
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (mul_ne_zero aux_sym_2439 aux_sym_1930)) h5
  have hconj : ∀ g : G, g⁻¹ * x * g ∈ H → g ∈ N := by
    intro g hg
    let σ : G ≃* G := MulAut.conj g⁻¹
    have hσ : ∀ w, σ w = g⁻¹ * w * g := fun w => by simp [σ]
    have hz : σ (x ^ (p ^ e)) ∈ H := by
      rw [map_pow, hσ]
      exact Subgroup.pow_mem _ hg _
    have h_step_46842 := hHN hz
    have h_step_49849 : orderOf (σ (x ^ (p ^ e))) = b := by rw [MulEquiv.orderOf_eq, h_step_46450]
    have hzb : (⟨_, h_step_46842⟩ : N) ^ b = 1 := Subtype.ext (by
      rw [SubgroupClass.coe_pow, ← h_step_49849]
      exact pow_orderOf_eq_one _)
    have h_step_28206 : φ ⟨_, h_step_46842⟩ ∈ (Q : Subgroup (N ⧸ C.subgroupOf N)) := (hmem ⟨_, h_step_46842⟩).mp hz
    have h2 : (⟨φ ⟨_, h_step_46842⟩, h_step_28206⟩ : (Q : Subgroup (N ⧸ C.subgroupOf N))) = 1 := by
      apply SubgroupPrimeNs.eq_of_coprime_lem_10 Q.isPGroup' aux_sym_6233
      apply Subtype.ext
      rw [SubgroupClass.coe_pow]
      change φ _ ^ b = 1
      rw [← map_pow, hzb, map_one]
    have hzC : σ (x ^ (p ^ e)) ∈ C :=
      Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val h2))
    have hzeq : Subgroup.zpowers (σ (x ^ (p ^ e))) = C :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hzC)
        (by rw [h_step_35666, Nat.card_zpowers, h_step_49849])
    have h_step_30961 : g⁻¹ ∈ N := by
      rw [h_step_50861, Subgroup.mem_normalizer_iff_map_conj_eq, h_step_29206, MonoidHom.map_zpowers]
      exact hzeq
    simpa using Subgroup.inv_mem _ h_step_30961
  have aux_sym_5024 : ∀ n : N, ((n : G)⁻¹ * x ^ b * n ∈ H ↔ (n : G)⁻¹ * x * n ∈ H) := by
    intro n
    let τ : G ≃* G := MulAut.conj (n : G)⁻¹
    have hτ : ∀ w, τ w = (n : G)⁻¹ * w * n := fun w => by simp [τ]
    have hc : τ (x ^ (p ^ e)) ∈ H := by
      rw [hτ]
      exact h_step_34840 ((Subgroup.mem_normalizer_iff''.mp n.2 _).mp (Subgroup.mem_zpowers _))
    rw [← hτ, ← hτ]
    constructor
    · intro h
      rw [show τ x = τ (x ^ b) ^ v * τ (x ^ (p ^ e)) ^ u by
        rw [← map_zpow, ← map_zpow, ← map_mul, ← hx]]
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ h _) (Subgroup.zpow_mem _ hc _)
    · intro h
      rw [map_pow]
      exact Subgroup.pow_mem _ h _
  let y : N := ⟨x ^ b, h_step_14239 (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _)⟩
  set K : Subgroup N := Subgroup.zpowers y with h_step_23840
  have hK : IsPGroup p K := IsPGroup.of_card (n := e) (by
    rw [h_step_23840, Nat.card_zpowers, ← Subgroup.orderOf_coe]
    exact h_step_29871)
  have hfix : ∀ n : N, ((QuotientGroup.mk n : N ⧸ H') ∈ MulAction.fixedPoints K (N ⧸ H') ↔
      (n : G)⁻¹ * x * n ∈ H) := by
    intro n
    rw [← aux_sym_5024 n, MulAction.mem_fixedPoints]
    have hy : y • (QuotientGroup.mk n : N ⧸ H') = QuotientGroup.mk n ↔
        (n : G)⁻¹ * x ^ b * n ∈ H := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
      have e1 : (y * n)⁻¹ * n = (n⁻¹ * y * n)⁻¹ := by group
      rw [e1, Subgroup.inv_mem_iff, ← hmem]
      rfl
    constructor
    · intro h
      exact hy.mp (h ⟨y, Subgroup.mem_zpowers y⟩)
    · intro h k
      have hst : y ∈ MulAction.stabilizer N (QuotientGroup.mk n : N ⧸ H') := hy.mpr h
      exact (Subgroup.zpowers_le.mpr hst) k.2
  set F : Set (N ⧸ H') := MulAction.fixedPoints K (N ⧸ H') with h_step_29193
  have h_step_40890 : Nat.card {g : G // g⁻¹ * x * g ∈ H} = Nat.card H * Nat.card F := by
    have e1 : {n : N // (n : G)⁻¹ * x * n ∈ H} ≃ {g : G // g⁻¹ * x * g ∈ H} :=
      Equiv.subtypeSubtypeEquivSubtype (fun {g} hg => hconj g hg)
    have e2 : {n : N // (n : G)⁻¹ * x * n ∈ H} ≃ (QuotientGroup.mk ⁻¹' F : Set N) :=
      Equiv.subtypeEquivRight (fun n => (hfix n).symm)
    calc Nat.card {g : G // g⁻¹ * x * g ∈ H}
        = Nat.card (QuotientGroup.mk ⁻¹' F : Set N) :=
          (Nat.card_congr e1).symm.trans (Nat.card_congr e2)
      _ = Nat.card H' * Nat.card F := by
          rw [Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet H' F), Nat.card_prod]
      _ = Nat.card H * Nat.card F := by
          rw [h_step_41540, Subgroup.card_map_of_injective N.subtype_injective]
  have hind : subgroupComplexDef_12 H 1 x = (Nat.card F : ℂ) := by
    have h_step_8519 : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    simp only [subgroupComplexDef_12, subgroup_complex_aux, MonoidHom.one_apply, Units.val_one, dite_eq_ite,
      Finset.sum_boole]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, h_step_40890, Nat.cast_mul]
    field_simp
  refine ⟨H, Nat.card F, h_step_6180, hind, ?_⟩
  intro hdvd
  have aux_sym_3024 := hK.card_modEq_card_fixedPoints (N ⧸ H')
  have hN : p ∣ Nat.card (N ⧸ H') :=
    Nat.modEq_zero_iff_dvd.mp (aux_sym_3024.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))
  rw [← Subgroup.index_eq_card, h_step_6224] at hN
  exact h_step_51334 hN

end aux_sym_10207
