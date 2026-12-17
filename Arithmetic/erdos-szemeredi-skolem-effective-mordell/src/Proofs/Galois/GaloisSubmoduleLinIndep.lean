import Proofs.Galois.GaloisIntermediateFieldSubmodule2

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open Function

namespace AuxNs5067

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] in
theorem aux_lem_16732 : CharP (AuxNs101 k) p :=
  charP_of_injective_algebraMap (algebraMap k (AuxNs101 k)).injective p

theorem aux_mem_lem_88 (u : AuxNs101 k) {x : AuxNs101 k} (hx : IsAlgebraic k x) :
    x ∈ aux_decl_438 u :=
  hx.isIntegral.tower_top

theorem aux_eq_lem_1277 {s : Set (AuxNs101 k)} (σ : aux_sym_4581 s) {x : AuxNs101 k}
    (hx : IsAlgebraic k x) : σ.1 x = x := by
  have h : σ.1 ∈ fixingSubgroup (AuxNs101 k ≃ₐ[k] AuxNs101 k)
      (insert (aux_sym_353 k) s ∪ {x | IsAlgebraic k x}) := σ.2
  have := (mem_fixingSubgroup_iff _).mp h x (Or.inr hx)
  rwa [AlgEquiv.smul_def] at this

theorem aux_lem_451 (aux_sym_2745 : AuxNs340) (aux_sym_3103 : auxDef_9800) {s : Set (AuxNs101 k)}
    (v : Finset (AuxNs101 k))
    (aux_sym_6589 : ∀ y ∈ aux_decl_438 (aux_sym_353 k), ∀ y' ∈ aux_decl_438 (aux_sym_353 k)⁻¹,
      (∀ σ ∈ aux_sym_4581 s, σ (y - y') = y - y') → ∃ i : ℕ, ∃ a ∈ aux_decl_438 (aux_sym_353 k),
        ∃ a' ∈ aux_decl_438 (aux_sym_353 k)⁻¹, (∀ σ ∈ aux_sym_4581 s, σ a = a) ∧
          (y - y') ^ p ^ i - a - a' ∈
            Submodule.span (algebraicClosure k (AuxNs101 k)) (v : Set (AuxNs101 k)))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (χ : ι → (aux_sym_4581 s →* Multiplicative (ZMod p)))
    (hχ : ∀ j, auxDef_173 (χ j)) (τ : ι → aux_sym_4581 s)
    (hτ : ∀ i j, (χ j (τ i)).toAdd = if i = j then 1 else 0) :
    Fintype.card ι ≤ v.card := by
  have := aux_lem_16732 (k := k) (p := p)
  choose y hy h_step_1650 using fun j => aux_sym_3103 k p s (χ j) (aux_sym_353 k) (Or.inl rfl) (hχ j)
  choose y' hy' h_step_37457 using fun j => aux_sym_3103 k p s (χ j) (aux_sym_353 k)⁻¹ (Or.inr rfl) (hχ j)
  have hfix : ∀ j, ∀ σ ∈ aux_sym_4581 s, σ (y j - y' j) = y j - y' j := by
    intro j σ hσ
    have h1 := h_step_1650 j ⟨σ, hσ⟩
    have h2 := h_step_37457 j ⟨σ, hσ⟩
    dsimp only at h1 h2
    rw [map_sub]
    linear_combination h1 - h2
  choose i a ha a' ha' h_step_12232 hw using fun j => aux_sym_6589 (y j) (hy j) (y' j) (hy' j) (hfix j)
  by_contra h_step_14694
  have hlt := not_le.mp h_step_14694
  have hnot : ¬ LinearIndependent (algebraicClosure k (AuxNs101 k))
      (fun j => (⟨_, hw j⟩ : Submodule.span (algebraicClosure k (AuxNs101 k))
        (v : Set (AuxNs101 k)))) := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    have h2 := finrank_span_finset_le_card (R := algebraicClosure k (AuxNs101 k)) v
    exact absurd (h1.trans h2) (not_le.mpr hlt)
  obtain ⟨g, hg, aux_sym_3336, hj0⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hg' : ∑ j, (g j : AuxNs101 k) * ((y j - y' j) ^ p ^ i j - a j - a' j) = 0 := by
    have := congrArg Subtype.val hg
    simpa [Submodule.coe_sum, Algebra.smul_def] using this
  set c := ∑ j, (g j : AuxNs101 k) * (y j ^ p ^ i j - a j) with hc
  have hc' : c = ∑ j, (g j : AuxNs101 k) * (y' j ^ p ^ i j + a' j) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hg']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_pow_char_pow]
    ring
  have h_step_2276 : ∀ j, IsAlgebraic k (g j : AuxNs101 k) := fun j => mem_algebraicClosure_iff.mp (g j).2
  have h_step_54585 : c ∈ aux_decl_438 (aux_sym_353 k) :=
    Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (aux_mem_lem_88 _ (h_step_2276 j))
      (Subalgebra.sub_mem _ (Subalgebra.pow_mem _ (hy j) _) (ha j))
  have h_step_30259 : c ∈ aux_decl_438 (aux_sym_353 k)⁻¹ := by
    rw [hc']
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
      (aux_mem_lem_88 _ (h_step_2276 j))
      (Subalgebra.add_mem _ (Subalgebra.pow_mem _ (hy' j) _) (ha' j))
  have h_step_34771 := aux_eq_lem_1277 (τ aux_sym_3336) (aux_sym_2745 k c h_step_54585 h_step_30259)
  have aux_sym_5024 : ∀ j, (τ aux_sym_3336).1 (y j) = y j + if aux_sym_3336 = j then 1 else 0 := by
    intro j
    have h := h_step_1650 j (τ aux_sym_3336)
    rw [hτ] at h
    split_ifs at h ⊢ with hj
    · simp only [ZMod.val_one, Nat.cast_one] at h
      linear_combination h
    · simp only [ZMod.val_zero, Nat.cast_zero] at h
      linear_combination h
  have e : ∀ j, (τ aux_sym_3336).1 ((g j : AuxNs101 k) * (y j ^ p ^ i j - a j)) =
      (g j : AuxNs101 k) * (y j ^ p ^ i j - a j) + if aux_sym_3336 = j then (g j : AuxNs101 k) else 0 := by
    intro j
    rw [map_mul, map_sub, map_pow, aux_sym_5024, aux_eq_lem_1277 (τ aux_sym_3336) (h_step_2276 j), h_step_12232 j _ (τ aux_sym_3336).2,
      add_pow_char_pow]
    split_ifs <;> simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    ring
  have aux_sym_4717 : (τ aux_sym_3336).1 c = c + (g aux_sym_3336 : AuxNs101 k) := by
    rw [hc, map_sum, Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib,
      Finset.sum_ite_eq]
    simp
  have h0 : (g aux_sym_3336 : AuxNs101 k) = 0 := by
    have := aux_sym_4717.symm.trans h_step_34771
    simpa using this
  exact hj0 (by simpa using h0)

end AuxNs5067

open AuxNs5067 in
theorem AuxNs5067 : auxDef_12838 := by
  intro aux_sym_2745 aux_sym_3103 h_step_39954 k _ p _ _ s hs
  obtain ⟨v, aux_sym_6589⟩ := h_step_39954 k p s hs
  refine ⟨p ^ v.card, fun M _ χ hp hχ => ?_⟩
  classical
  let H := χ.range
  have aux_sym_4200 : ∀ x : Additive H, p • x = 0 := by
    intro x
    obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (Additive.toMul x).2
    apply Additive.toMul.injective
    apply Subtype.ext
    simp only [toMul_nsmul, toMul_zero, SubgroupClass.coe_pow, OneMemClass.coe_one, ← hσ, hp σ]
  let _ : Module (ZMod p) (Additive H) := AddCommGroup.zmodModule aux_sym_4200
  have hind : ∀ t : Finset (Additive H),
      (LinearIndependent (ZMod p) fun i : t => (i : Additive H)) → t.card ≤ v.card := by
    intro t ht
    have ht' : LinearIndepOn (ZMod p) id (t : Set (Additive H)) := ht
    have hsub := ht'.subset_extend (Set.subset_univ _)
    let e : t → ↥(ht'.extend (Set.subset_univ _)) := fun x => ⟨x.1, hsub x.2⟩
    let ψ : t → (aux_sym_4581 s →* Multiplicative (ZMod p)) := fun x =>
      (AddMonoidHom.toMultiplicativeRight
        ((Module.Basis.extend ht').coord (e x)).toAddMonoidHom).comp χ.rangeRestrict
    choose τ hτ using fun x : t => χ.rangeRestrict_surjective (Additive.toMul x.1)
    have key := aux_lem_451 aux_sym_2745 aux_sym_3103 v aux_sym_6589 ψ ?_ τ ?_
    · simpa using key
    · intro x
      obtain ⟨⟨s', hs', h1⟩, h2⟩ := hχ
      refine ⟨⟨s', hs', fun σ hσ => ?_⟩, fun σ O hO hc => ?_⟩
      · have h : χ.rangeRestrict σ = 1 := Subtype.ext (by simpa using h1 σ hσ)
        simp only [ψ, MonoidHom.comp_apply, h, map_one]
      · have h : χ.rangeRestrict σ = 1 := Subtype.ext (by simpa using h2 σ O hO hc)
        simp only [ψ, MonoidHom.comp_apply, h, map_one]
    · intro x y
      simp only [ψ, MonoidHom.comp_apply, AddMonoidHom.toMultiplicativeRight_apply_apply,
        toAdd_ofAdd, LinearMap.toAddMonoidHom_coe, hτ x]
      have hb := Module.Basis.extend_apply_self ht' (e x)
      rw [show Additive.ofMul (Additive.toMul x.1) = ((e x : _) : Additive H) from rfl, ← hb,
        Module.Basis.coord_apply, Module.Basis.repr_self_apply]
      by_cases hxy : x = y
      · subst hxy
        simp
      · have aux_sym_8036 : e x ≠ e y := by
          intro h
          have h2 := congrArg Subtype.val h
          exact hxy (Subtype.ext h2)
        simp [hxy, aux_sym_8036]
  have hrank := rank_le hind
  have hlt : Module.rank (ZMod p) (Additive H) < Cardinal.aleph0 :=
    lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0)
  have hmf : Module.Finite (ZMod p) (Additive H) :=
    (@Module.rank_lt_aleph0_iff (ZMod p) (Additive H) _ _ _ (Module.Free.of_divisionRing _ _)
      _).mp hlt
  have hfr := Module.finrank_le_of_rank_le hrank
  have hcard := @Module.natCard_eq_pow_finrank (ZMod p) (Additive H) _ _ _ hmf
  have : Finite (Additive H) := @Module.finite_of_finite (ZMod p) (Additive H) _ _ _ _ hmf
  have : Finite H := (inferInstance : Finite (Additive H))
  have hfin : (Set.range χ).Finite := by
    rw [← MonoidHom.coe_range]
    exact Set.toFinite _
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq, ← MonoidHom.coe_range]
  have hH : Nat.card (↥(χ.range : Set M)) = Nat.card (Additive H) := rfl
  rw [hH, hcard, Nat.card_zmod]
  exact_mod_cast Nat.pow_le_pow_right (Fact.out : p.Prime).pos hfr

end aux_sym_5167.aux_sym_6953.aux_sym_8254
