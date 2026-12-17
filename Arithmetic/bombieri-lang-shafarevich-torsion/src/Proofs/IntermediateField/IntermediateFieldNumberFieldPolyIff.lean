import Proofs.Polynomial.PolyRingHomAlgHomIff
import Proofs.NumberField.NumberFieldSubmoduleLocalizationEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe9
import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe3
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe
import Proofs.Galois.GaloisPolyAlgHomEq

namespace AuxNs4304

open SchemeGaloisNs IntermediateField NumberField aux_sym_9224.aux_sym_7783

theorem iff_of_number_field_list_lem {α δ z : aux_sym_4014} {l : List aux_sym_4014} (int : ∀ x ∈ l, AuxNs4074 0 x {v | v ∈ [1]}) {κ : Type}
    [NumberField ℚ⟮α, z⟯] (b : Module.Basis κ ℤ (𝓞 ℚ⟮α, z⟯)) (mem : ∀ i, ((b i : ℚ⟮α, z⟯) : aux_sym_4014) ∈ l) :
    ringHomPrimeNormDef_5 ℚ⟮α⟯ δ z ↔ ∀ γ : RingAut aux_sym_4014, γ α = α → γ z = z ∨ ringHomPrimeNormDef_3 δ 1 {w | w ∈ l.map fun x => γ x - x} := by
  have fix (γ : RingAut aux_sym_4014) {s : Set aux_sym_4014} (h : ∀ x ∈ s, γ x = x) : ∀ x ∈ adjoin ℚ s, γ x = x := fun x hx => by
    induction hx using adjoin_induction <;> simp_all
  refine ⟨fun h γ hγ => or_iff_not_imp_left.2 fun ne p _ ι u => ?_, fun h p _ ι γ u f => ?_⟩
  · obtain ⟨i, hi⟩ := norm_le_lem_323 (ι := ι) (adjoin.mono ℚ {α} {α, z} (by simp)) (fun s f => fix s.1 (by
      rintro _ (rfl | rfl)
      exacts [s.2 _ (mem_adjoin_simple_self ℚ _), h p ι s u f])) b (γ := ⟨γ, fix γ (by simpa using hγ)⟩)
      (subset_adjoin ℚ _ (by simp)) ne
    exact ⟨_, List.mem_map_of_mem (mem i), fun o => by norm_num [show γ _ - _ = 0 from o] at hi, by simpa using hi⟩
  refine (h γ.1 (γ.2 _ (mem_adjoin_simple_self ℚ α))).resolve_right fun d => ?_
  obtain ⟨_, m, -, le⟩ := d p ι u
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
  obtain ⟨_, m, -, le'⟩ := int x hx p ι (Fact.out : p.Prime).pos
  rw [List.mem_singleton.1 m] at le'
  rw [map_one, norm_one] at le le'
  exact le.not_gt (by simpa using f x le')

theorem number_field_computable_le_lem : ∃ H : ℕ → ℕ, Computable H ∧ ∀ (L : AuxStruct297) [NumberField L] β n, L ≤ ℚ⟮β⟯ → β ∈ aux_sym_9224.AuxNs1833 n →
    ∃ (κ : Type) (b : Module.Basis κ ℤ (𝓞 L)), ∀ i,
      ((b i : L) : aux_sym_4014) ∈ aux_sym_9224.AuxNs1833 (H n) ∧ AuxNs4074 0 (b i : L) {v | v ∈ [1]} := by
  obtain ⟨Φ, ⟨hΦ, -⟩, aux_sym_8326⟩ := aux_sym_9224.number_field_finrank_le_lem_27
  obtain ⟨Ψ, ⟨hΨ, -⟩, basis⟩ := aux_sym_9224.number_field_finrank_le_lem_32
  refine ⟨fun n => Ψ (n + Φ n), by fun_prop, fun L _ β n le ⟨P, p₁, p₂, p₃, p₄⟩ => ?_⟩
  obtain ⟨d₁, d₂⟩ := aux_sym_8326 ℚ⟮β⟯ n (AdjoinSimple.gen ℚ β) (lift_injective _ ((lift_adjoin_simple ℚ _ _).trans
    (lift_top ℚ _).symm)) ⟨P, p₁, p₂, p₃, Subtype.ext ((Polynomial.aeval_algHom_apply
      (algebraMap ℚ⟮β⟯ aux_sym_4014).toIntAlgHom _ P).symm.trans p₄)⟩
  let _ := (inclusion le).toRingHom.toAlgebra
  obtain ⟨b, hb⟩ := basis L (n + Φ n) (le_add_right ((finrank_le_of_le_right le).trans d₁)) (le_add_left
    ((Int.natAbs_le_of_dvd_ne_zero (discr_dvd_discr L ℚ⟮β⟯) (discr_ne_zero _)).trans d₂))
  exact ⟨_, b, fun i => ⟨(hb i).imp fun P k => ⟨k.1, k.2.1, k.2.2.1,
    (Polynomial.aeval_algHom_apply (algebraMap L aux_sym_4014).toIntAlgHom _ P).trans (by rw [k.2.2.2, map_zero])⟩,
    fun p _ ι _ => ⟨1, List.mem_cons_self, one_ne_zero, by simpa using aux_sym_9224.norm_le_lem_132 (m := 1) (z := ι (b i : L)) (by
      rw [Nat.cast_one, one_mul]
      exact map_isIntegral_int (ι.comp (algebraMap L aux_sym_4014)) (b i).2)⟩⟩⟩

attribute [local irreducible] Computable AuxNs4074 ringHomPrimeNormDef_3

attribute [local irreducible] adjoin in
theorem computable_mem_lem [Primcodable aux_sym_4014] [ComputableClass] :
    ∃ G : aux_sym_4014 × aux_sym_4014 → aux_sym_4014, Computable G ∧ ∀ x, x.1 ∈ ℚ⟮G x⟯ ∧ x.2 ∈ ℚ⟮G x⟯ := by
  have aux_sym_7810 := aux_sym_9224.AuxNs810.aux_mem_lem_2240 aux_sym_9224.aux_lem_26308
  have h₁ := aux_lem_18339 aux_sym_7810 (g := fun x : (aux_sym_4014 × aux_sym_4014) × aux_sym_4014 => (x.2, x.1.1)) (by fun_prop)
  have h₂ := aux_lem_18339 aux_sym_7810 (g := fun x : (aux_sym_4014 × aux_sym_4014) × aux_sym_4014 => (x.2, x.1.2)) (by fun_prop)
  refine aux_lem_6996 (r := fun (x : aux_sym_4014 × aux_sym_4014) (β : aux_sym_4014) => x.1 ∈ ℚ⟮β⟯ ∧ x.2 ∈ ℚ⟮β⟯) (aux_lem_30575 h₁ h₂) fun x => ?_
  have : FiniteDimensional ℚ ℚ⟮x.1, x.2⟯ := finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  obtain ⟨β, e⟩ := Field.exists_primitive_element ℚ ℚ⟮x.1, x.2⟯
  have := (lift_top ℚ _).symm.trans ((congrArg lift e.symm).trans (lift_adjoin_simple ℚ _ β))
  exact ⟨β, this.le (subset_adjoin ℚ _ (by simp)), this.le (subset_adjoin ℚ _ (by simp))⟩

theorem number_field_computable_mem_lem [Primcodable aux_sym_4014] [ComputableClass] : ∃ l : aux_sym_4014 × aux_sym_4014 → List aux_sym_4014, Computable l ∧ ∀ α z,
    (∀ x ∈ l (α, z), AuxNs4074 0 x {v | v ∈ [1]}) ∧ ∃ (κ : Type) (_ : NumberField ℚ⟮α, z⟯)
      (b : Module.Basis κ ℤ (𝓞 ℚ⟮α, z⟯)), ∀ i, ((b i : ℚ⟮α, z⟯) : aux_sym_4014) ∈ l (α, z) := by
  classical
  have field (α z : aux_sym_4014) : NumberField ℚ⟮α, z⟯ := { to_finiteDimensional := finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral }
  obtain ⟨G, hG, gen⟩ := computable_mem_lem
  obtain ⟨S, hS, short⟩ := aux_sym_9224.AuxNs810.computable_list_iff_lem_7
  obtain ⟨R, hR, list⟩ := aux_sym_9224.AuxNs810.computable_list_iff_lem_5
  obtain ⟨H, hH, basis⟩ := number_field_computable_le_lem
  have int := aux_lem_18339 list_mem_lem (g := fun x : (aux_sym_4014 × aux_sym_4014) × aux_sym_4014 => (0, x.2, [1])) (by fun_prop)
  have all : Computable fun x => R (H (S [G x]).2) := by fun_prop
  refine ⟨_, aux_lem_469 all (h := fun _ w => decide (AuxNs4074 0 w {v | v ∈ [1]})) int.decide,
    fun α z => ⟨fun x hx => of_decide_eq_true (List.mem_filter.1 hx).2, ?_⟩⟩
  obtain ⟨κ, b, hb⟩ := basis ℚ⟮α, z⟯ _ _ (adjoin_le_iff.2 (Set.pair_subset (gen (α, z)).1 (gen (α, z)).2))
    (((short [G (α, z)]).2 _).1 ((short _).1 _ List.mem_cons_self))
  exact ⟨κ, field α z, b, fun i => List.mem_filter.2 ⟨(list _ _).2 (hb i).1, decide_eq_true (hb i).2⟩⟩

theorem aux_lem_23729 [Primcodable aux_sym_4014] (field : computableDef_38) :
    ComputablePred fun x : aux_sym_4014 × aux_sym_4014 × aux_sym_4014 => ringHomPrimeNormDef_5 ℚ⟮x.1⟯ x.2.1 x.2.2 := by
  have : ComputableClass := ⟨field.1, field.2⟩
  obtain ⟨I, hI, image⟩ := aux_sym_9224.AuxNs810.computable_list_iff_lem_2 aux_sym_9224.aux_lem_26308
  obtain ⟨l, hl, h⟩ := number_field_computable_mem_lem
  have test : ComputablePred fun x : aux_sym_4014 × aux_sym_4014 × aux_sym_4014 => ∀ t ∈ I ([x.1], x.2.2 :: l (x.1, x.2.2)),
      aux_sym_5799 (x.2.2 :: l (x.1, x.2.2)) t x.2.2 = x.2.2 ∨ ringHomPrimeNormDef_3 x.2.1 1
        {w | w ∈ (l (x.1, x.2.2)).map fun y => aux_sym_5799 (x.2.2 :: l (x.1, x.2.2)) t y - y} := by
    refine mem_of_computable_list_lem ?_ (by fun_prop)
    exact aux_lem_21777 (aux_eq_lem_7371 (by fun_prop) (by fun_prop)) (aux_lem_18339 list_mem_lem_12
      (g := fun x : (aux_sym_4014 × aux_sym_4014 × aux_sym_4014) × List aux_sym_4014 => (x.1.2.1, 1, (l (x.1.1, x.1.2.2)).map fun y =>
        aux_sym_5799 (x.1.2.2 :: l (x.1.1, x.1.2.2)) x.2 y - y)) (by fun_prop))
  refine test.of_eq fun ⟨α, δ, z⟩ => ?_
  obtain ⟨int, κ, _, b, mem⟩ := h α z
  rw [iff_of_number_field_list_lem int b mem]
  dsimp only
  generalize l (α, z) = l
  have key (γ : RingAut aux_sym_4014) : aux_sym_5799 (z :: l) ((z :: l).map γ) z = γ z ∧
      (l.map fun x => aux_sym_5799 (z :: l) ((z :: l).map γ) x - x) = l.map fun x => γ x - x :=
    ⟨eq_of_list_lem_37 γ List.mem_cons_self, List.map_congr_left fun x hx => by rw [eq_of_list_lem_37 γ (List.mem_cons_of_mem _ hx)]⟩
  refine ⟨fun h γ hγ => ?_, fun h t ht => ?_⟩
  · rw [← (key γ).1, ← (key γ).2]
    exact h _ ((image _ _ _).2 ⟨γ, by simpa using hγ, rfl⟩)
  obtain ⟨γ, hγ, rfl⟩ := (image _ _ _).1 ht
  rw [(key γ).1, (key γ).2]
  exact h γ (hγ α List.mem_cons_self)

end AuxNs4304
