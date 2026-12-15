import Proofs.ArtinGalois.SemiabelianArtinGaloisNs8

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open Function

namespace MatrixLinearNs2074

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] in
theorem matrix_linear_mem_lem_1372 : CharP (ArtinGaloisNs8 k) p :=
  charP_of_injective_algebraMap (algebraMap k (ArtinGaloisNs8 k)).injective p

theorem matrix_linear_mem_lem_84 (u : ArtinGaloisNs8 k) {x : ArtinGaloisNs8 k} (hx : IsAlgebraic k x) :
    x ∈ valPrimeDef u :=
  hx.isIntegral.tower_top

theorem matrix_linear_eq_lem_1014 {s : Set (ArtinGaloisNs8 k)} (σ : schemes_curves_eq_lem_1644 s) {x : ArtinGaloisNs8 k}
    (hx : IsAlgebraic k x) : σ.1 x = x := by
  have h : σ.1 ∈ fixingSubgroup (ArtinGaloisNs8 k ≃ₐ[k] ArtinGaloisNs8 k)
      (insert (polynomialRingsDef_42 k) s ∪ {x | IsAlgebraic k x}) := σ.2
  have := (mem_fixingSubgroup_iff _).mp h x (Or.inr hx)
  rwa [AlgEquiv.smul_def] at this

theorem card_le_of_matrix_lem_2 (IsAbelianHeightsLePred24 : WittSubspaceNs54) (tensorLiouvilleDef_76 : SumStruct116) {s : Set (ArtinGaloisNs8 k)}
    (v : Finset (ArtinGaloisNs8 k))
    (core_arithmetic_eq_lem_15176 : ∀ y ∈ valPrimeDef (polynomialRingsDef_42 k), ∀ y' ∈ valPrimeDef (polynomialRingsDef_42 k)⁻¹,
      (∀ σ ∈ schemes_curves_eq_lem_1644 s, σ (y - y') = y - y') → ∃ i : ℕ, ∃ a ∈ valPrimeDef (polynomialRingsDef_42 k),
        ∃ a' ∈ valPrimeDef (polynomialRingsDef_42 k)⁻¹, (∀ σ ∈ schemes_curves_eq_lem_1644 s, σ a = a) ∧
          (y - y') ^ p ^ i - a - a' ∈
            Submodule.span (algebraicClosure k (ArtinGaloisNs8 k)) (v : Set (ArtinGaloisNs8 k)))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (χ : ι → (schemes_curves_eq_lem_1644 s →* Multiplicative (ZMod p)))
    (hχ : ∀ j, IsDerivCoeffExistsPred (χ j)) (τ : ι → schemes_curves_eq_lem_1644 s)
    (hτ : ∀ i j, (χ j (τ i)).toAdd = if i = j then 1 else 0) :
    Fintype.card ι ≤ v.card := by
  have := matrix_linear_mem_lem_1372 (k := k) (p := p)
  choose y hy h_step_hyp_1906 using fun j => tensorLiouvilleDef_76 k p s (χ j) (polynomialRingsDef_42 k) (Or.inl rfl) (hχ j)
  choose y' hy' h_step_hyp_42432 using fun j => tensorLiouvilleDef_76 k p s (χ j) (polynomialRingsDef_42 k)⁻¹ (Or.inr rfl) (hχ j)
  have hfix : ∀ j, ∀ σ ∈ schemes_curves_eq_lem_1644 s, σ (y j - y' j) = y j - y' j := by
    intro j σ hσ
    have h1 := h_step_hyp_1906 j ⟨σ, hσ⟩
    have h2 := h_step_hyp_42432 j ⟨σ, hσ⟩
    dsimp only at h1 h2
    rw [map_sub]
    linear_combination h1 - h2
  choose i a ha a' ha' h_le_hyp_3354 hw using fun j => core_arithmetic_eq_lem_15176 (y j) (hy j) (y' j) (hy' j) (hfix j)
  by_contra h_eq_hyp_2556
  have hlt := not_le.mp h_eq_hyp_2556
  have hnot : ¬ LinearIndependent (algebraicClosure k (ArtinGaloisNs8 k))
      (fun j => (⟨_, hw j⟩ : Submodule.span (algebraicClosure k (ArtinGaloisNs8 k))
        (v : Set (ArtinGaloisNs8 k)))) := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    have h2 := finrank_span_finset_le_card (R := algebraicClosure k (ArtinGaloisNs8 k)) v
    exact absurd (h1.trans h2) (not_le.mpr hlt)
  obtain ⟨g, hg, ideal_zmod_eventually_lem, hj0⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hg' : ∑ j, (g j : ArtinGaloisNs8 k) * ((y j - y' j) ^ p ^ i j - a j - a' j) = 0 := by
    have := congrArg Subtype.val hg
    simpa [Submodule.coe_sum, Algebra.smul_def] using this
  set c := ∑ j, (g j : ArtinGaloisNs8 k) * (y j ^ p ^ i j - a j) with hc
  have hc' : c = ∑ j, (g j : ArtinGaloisNs8 k) * (y' j ^ p ^ i j + a' j) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hg']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_pow_char_pow]
    ring
  have h_step_hyp_2632 : ∀ j, IsAlgebraic k (g j : ArtinGaloisNs8 k) := fun j => mem_algebraicClosure_iff.mp (g j).2
  have h_step_hyp_61688 : c ∈ valPrimeDef (polynomialRingsDef_42 k) :=
    Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (matrix_linear_mem_lem_84 _ (h_step_hyp_2632 j))
      (Subalgebra.sub_mem _ (Subalgebra.pow_mem _ (hy j) _) (ha j))
  have h_eq_hyp_5226 : c ∈ valPrimeDef (polynomialRingsDef_42 k)⁻¹ := by
    rw [hc']
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
      (matrix_linear_mem_lem_84 _ (h_step_hyp_2632 j))
      (Subalgebra.add_mem _ (Subalgebra.pow_mem _ (hy' j) _) (ha' j))
  have h_cont_hyp_160 := matrix_linear_eq_lem_1014 (τ ideal_zmod_eventually_lem) (IsAbelianHeightsLePred24 k c h_step_hyp_61688 h_eq_hyp_5226)
  have core_arithmetic_exists_lem_630 : ∀ j, (τ ideal_zmod_eventually_lem).1 (y j) = y j + if ideal_zmod_eventually_lem = j then 1 else 0 := by
    intro j
    have h := h_step_hyp_1906 j (τ ideal_zmod_eventually_lem)
    rw [hτ] at h
    split_ifs at h ⊢ with hj
    · simp only [ZMod.val_one, Nat.cast_one] at h
      linear_combination h
    · simp only [ZMod.val_zero, Nat.cast_zero] at h
      linear_combination h
  have e : ∀ j, (τ ideal_zmod_eventually_lem).1 ((g j : ArtinGaloisNs8 k) * (y j ^ p ^ i j - a j)) =
      (g j : ArtinGaloisNs8 k) * (y j ^ p ^ i j - a j) + if ideal_zmod_eventually_lem = j then (g j : ArtinGaloisNs8 k) else 0 := by
    intro j
    rw [map_mul, map_sub, map_pow, core_arithmetic_exists_lem_630, matrix_linear_eq_lem_1014 (τ ideal_zmod_eventually_lem) (h_step_hyp_2632 j), h_le_hyp_3354 j _ (τ ideal_zmod_eventually_lem).2,
      add_pow_char_pow]
    split_ifs <;> simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    ring
  have matrix_linear_mem_of_ideal_lem_42 : (τ ideal_zmod_eventually_lem).1 c = c + (g ideal_zmod_eventually_lem : ArtinGaloisNs8 k) := by
    rw [hc, map_sum, Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib,
      Finset.sum_ite_eq]
    simp
  have h0 : (g ideal_zmod_eventually_lem : ArtinGaloisNs8 k) = 0 := by
    have := matrix_linear_mem_of_ideal_lem_42.symm.trans h_cont_hyp_160
    simpa using this
  exact hj0 (by simpa using h0)

end MatrixLinearNs2074

open MatrixLinearNs2074 in
theorem MatrixLinearNs2074 : IsArtinGaloisEqPred2028 := by
  intro IsAbelianHeightsLePred24 tensorLiouvilleDef_76 h_step_hyp_45248 k _ p _ _ s hs
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_45248 k p s hs
  refine ⟨p ^ v.card, fun M _ χ hp hχ => ?_⟩
  classical
  let H := χ.range
  have matrix_linear_eq_lem_5150 : ∀ x : Additive H, p • x = 0 := by
    intro x
    obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (Additive.toMul x).2
    apply Additive.toMul.injective
    apply Subtype.ext
    simp only [toMul_nsmul, toMul_zero, SubgroupClass.coe_pow, OneMemClass.coe_one, ← hσ, hp σ]
  let _ : Module (ZMod p) (Additive H) := AddCommGroup.zmodModule matrix_linear_eq_lem_5150
  have hind : ∀ t : Finset (Additive H),
      (LinearIndependent (ZMod p) fun i : t => (i : Additive H)) → t.card ≤ v.card := by
    intro t ht
    have ht' : LinearIndepOn (ZMod p) id (t : Set (Additive H)) := ht
    have hsub := ht'.subset_extend (Set.subset_univ _)
    let e : t → ↥(ht'.extend (Set.subset_univ _)) := fun x => ⟨x.1, hsub x.2⟩
    let ψ : t → (schemes_curves_eq_lem_1644 s →* Multiplicative (ZMod p)) := fun x =>
      (AddMonoidHom.toMultiplicativeRight
        ((Module.Basis.extend ht').coord (e x)).toAddMonoidHom).comp χ.rangeRestrict
    choose τ hτ using fun x : t => χ.rangeRestrict_surjective (Additive.toMul x.1)
    have key := card_le_of_matrix_lem_2 IsAbelianHeightsLePred24 tensorLiouvilleDef_76 v core_arithmetic_eq_lem_15176 ψ ?_ τ ?_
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
      · have coeff_ne_zero_of_val_lem : e x ≠ e y := by
          intro h
          have h2 := congrArg Subtype.val h
          exact hxy (Subtype.ext h2)
        simp [hxy, coeff_ne_zero_of_val_lem]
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

end Arithmetic2.AbelianHeights.Semiabelian
