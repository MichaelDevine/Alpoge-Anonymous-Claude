import Proofs.IntermediateField.IntermediateFieldPolySubmodule15
import Proofs.IntermediateField.IntermediateFieldFinrankAlgHomLe2
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe16
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe18
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation37
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly89

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D
private theorem AuxStruct209.aux_eq_lem_2094 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (aux_sym_8690 : AuxStruct209 Ω)
    {v : aux_sym_9762 Ω}
    {b b' : aux_sym_4014} {e e' : ℕ} (h : aux_sym_8690.Over v b e) (h' : aux_sym_8690.Over v b' e') : e = e' := by
  have hlt : ∀ k : ℕ, 0 < k → WithZero.exp (-k : ℤ) < 1 := fun k hk => by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have h_step_51704 : b = b' := by
    by_contra aux_sym_8036
    have h1 : v.1 (algebraMap aux_sym_4014 Ω (b' - b)) = 1 := v.2.2 _ (sub_ne_zero.mpr (Ne.symm aux_sym_8036))
    have h2 : algebraMap aux_sym_4014 Ω (b' - b) = (aux_sym_8690.t - algebraMap aux_sym_4014 Ω b) - (aux_sym_8690.t - algebraMap aux_sym_4014 Ω
        b') := by
      rw [map_sub]; ring
    have h3 := v.1.map_sub (aux_sym_8690.t - algebraMap aux_sym_4014 Ω b) (aux_sym_8690.t - algebraMap aux_sym_4014 Ω b')
    rw [← h2, h1, h.2, h'.2] at h3
    exact absurd h3 (not_le.mpr (max_lt (hlt e h.1) (hlt e' h'.1)))
  subst h_step_51704
  have h4 := WithZero.exp_injective (h.2.symm.trans h'.2)
  omega

theorem aux_lem_19531 : auxDef_328 := by
  classical
  unfold auxDef_328 numberFieldRingHomAlgHomDef_20
  intro h_step_50015 h_step_6363 hPK hU hN K _ _ δ Λ M i Ω _ _ aux_sym_8690 y hg
  obtain ⟨aux_sym_1538, h_step_14344⟩ := M.aux_le_lem_7863 i aux_sym_8690 y hg
  have hδ : 1 ≤ δ := aux_sym_1538.trans h_step_14344
  obtain ⟨hfin, hcard⟩ := M.aux_le_lem_9441 i aux_sym_8690 y h_step_50015 hU hg
  have h_step_43947 : ∀ v : aux_sym_9762 Ω, ∃ e : ℕ, ∃ W : Submodule aux_sym_4014 (Fin (2 * δ ^ 3 + 1) × Fin δ → aux_sym_4014),
      v ∈ aux_sym_8690.aux_sym_9253 → (∃ b, aux_sym_8690.Over v b e) ∧ W ≠ ⊤ ∧
        ∀ c ∉ W, v.1 (aux_sym_8690.d (M.aux_sym_2280 i aux_sym_8690 y c)) = exp (e - 1 : ℤ) := by
    intro v
    by_cases aux_sym_6589 : v ∈ aux_sym_8690.aux_sym_9253
    · obtain ⟨b, e, h_step_18509, he⟩ := aux_sym_6589
      obtain ⟨W, hW, h_step_16388⟩ := M.submodule_exp_ne_lem i aux_sym_8690 y h_step_50015 h_step_6363 hPK hU hg h_step_18509 he
      exact ⟨e, W, fun _ => ⟨⟨b, h_step_18509⟩, hW, h_step_16388⟩⟩
    · exact ⟨0, ⊤, fun h => absurd h aux_sym_6589⟩
  choose aux_sym_8653 WF hF using h_step_43947
  have hε : Function.Injective fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1 := by
    intro p q hpq
    simp only at hpq
    have hp2 := p.2.isLt
    have aux_sym_5010 := q.2.isLt
    have h2 : (p.2 : ℕ) = q.2 := by
      have := congrArg (· % δ) hpq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt aux_sym_5010] using this
    have h1 : (p.1 : ℕ) = q.1 := by
      have := congrArg (· / δ) hpq
      simpa [Nat.add_mul_div_left _ _ (by omega : 0 < δ), Nat.div_eq_of_lt hp2,
          Nat.div_eq_of_lt aux_sym_5010] using this
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hsup : (Finset.univ.sup fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1) ≤
      δ * (2 * δ ^ 3 + 1) := by
    refine Finset.sup_le fun p _ => ?_
    have h1 : (p.1 : ℕ) ≤ 2 * δ ^ 3 := Nat.lt_succ_iff.mp p.1.isLt
    have h2 := p.2.isLt
    have h3 := Nat.mul_le_mul_left δ h1
    nlinarith
  obtain ⟨j, hj, h_step_24634⟩ := finset_card_le_of_submodule_lem (F := aux_sym_4014) _ hε hfin.toFinset WF
    (fun v aux_sym_6589 => (hF v (hfin.mem_toFinset.mp aux_sym_6589)).2.1)
  have hj' : j ≤ 2 * δ ^ 4 * (δ * (2 * δ ^ 3 + 1)) := by
    refine hj.trans (Nat.mul_le_mul ?_ hsup)
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hcard
  set w := M.aux_sym_2280 i aux_sym_8690 y (fun p => (j : aux_sym_4014) ^ ((p.2 : ℕ) + δ * p.1)) with hw
  have h_step_53725 : w = aux_sym_8690.aux_decl_178 (aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) aux_sym_8690.t y (C M.R)) δ (2 * δ ^ 4)
      (aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) aux_sym_8690.t y (sumDef_108 K δ j) /
        aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) aux_sym_8690.t y (C M.Δ)) := by
    simp only [hw, AuxNs400.aux_sym_2280, sum_of_ring_hom_lem, Algebra.smul_def, map_pow, map_natCast]
  obtain ⟨A', h_step_22933, h_step_28492⟩ := hN K δ Λ _ M i Ω aux_sym_8690 y (sumDef_108 K δ j) hg (log_lem_71 δ j)
  dsimp only at h_step_28492
  have h_step_52580 := h_step_53725.trans h_step_28492
  have h_step_31652 : IsIntegral (Algebra.adjoin aux_sym_4014 {aux_sym_8690.t}) w := by
    rw [h_step_53725]
    exact M.alg_hom_lem_22 i aux_sym_8690 y h_step_50015 hPK hN hg (log_lem_71 δ j)
  have h_step_6147 := M.aux_lem_31174 i aux_sym_8690 y hg
  have := aux_sym_8690.finite
  obtain ⟨h_step_28750, h_step_28116⟩ := finrank_alg_hom_le_lem (k := aux_sym_4014) aux_sym_8690.t y w hg.2.1
  have aux_sym_8921 : finrank aux_sym_4014⟮aux_sym_8690.t⟯ Ω ^ 2 ≤ δ ^ 2 := Nat.pow_le_pow_left h_step_14344 2
  have h_step_30557 : ∀ v ∈ aux_sym_8690.aux_sym_9253,
      {c : aux_sym_4014 | v.1 (aux_sym_8690.d w + c • aux_sym_8690.d y) < exp (aux_sym_8653 v - 1 : ℤ)}.Subsingleton := fun v aux_sym_6589 =>
    exp_lt_lem_25 v _ _ _
      ((hF v aux_sym_6589).2.2 _ (h_step_24634 v (hfin.mem_toFinset.mpr aux_sym_6589)))
  let aux_sym_6110 : aux_sym_9762 Ω → Finset aux_sym_4014 := fun v =>
    if h : {c : aux_sym_4014 | v.1 (aux_sym_8690.d w + c • aux_sym_8690.d y) < exp (aux_sym_8653 v - 1 : ℤ)}.Finite then h.toFinset else ∅
  have hbF : ∀ v ∈ hfin.toFinset, (aux_sym_6110 v).card ≤ 1 := by
    intro v aux_sym_6589
    have hs := h_step_30557 v (hfin.mem_toFinset.mp aux_sym_6589)
    simp only [aux_sym_6110, hs.finite, ↓reduceDIte]
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hs ((Set.Finite.mem_toFinset _).mp ha) ((Set.Finite.mem_toFinset _).mp hb)
  set aux_sym_8494 := h_step_28750.toFinset ∪ hfin.toFinset.biUnion aux_sym_6110 with h_step_21078
  have h_step_31260 : aux_sym_8494.card ≤ δ ^ 2 + 2 * δ ^ 4 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [← Set.ncard_eq_toFinset_card _ h_step_28750]
      exact h_step_28116.trans aux_sym_8921
    · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 1 hbF).trans ?_)
      rw [smul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard
  have hlt : aux_sym_8494.card < ((Finset.range (δ ^ 2 + 2 * δ ^ 4 + 1)).image fun n : ℕ =>
      (n : aux_sym_4014)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  obtain ⟨c0, h_step_31565, hc0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨c, h_step_36781, rfl⟩ := Finset.mem_image.mp h_step_31565
  have hc : c ≤ δ ^ 2 + 2 * δ ^ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h_step_36781)
  have h_step_48520 : aux_sym_4014⟮aux_sym_8690.t, w + (c : Ω) * y⟯ = ⊤ := by
    by_contra h
    refine hc0 (Finset.mem_union_left _ (h_step_28750.mem_toFinset.mpr ?_))
    simpa [map_natCast] using h
  have h_step_30259 : ∀ v ∈ aux_sym_8690.aux_sym_9253, ¬ v.1 (aux_sym_8690.d w + (c : aux_sym_4014) • aux_sym_8690.d y) < exp (aux_sym_8653 v - 1 : ℤ) := by
    intro v aux_sym_6589 h
    refine hc0 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hfin.mem_toFinset.mpr aux_sym_6589, ?_⟩))
    simp only [aux_sym_6110, (h_step_30557 v aux_sym_6589).finite, ↓reduceDIte]
    exact (Set.Finite.mem_toFinset _).mpr h
  have hΛ : 0 ≤ Λ := by
    obtain ⟨-, aux_sym_8786⟩ := M.sized.1
    exact (Real.log_nonneg (le_max_left _ _)).trans ((aux_sym_8786 0).2 0)
  have h_step_33174 := log_lem_55 c hδ h_step_22933 M.sized.2.2.1
  have hD : aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) aux_sym_8690.t y (C M.Δ) ≠ 0 := by
    have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
      i.injective.comp (IsFractionRing.injective (𝓞 K) K)
    have h1 : aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) aux_sym_8690.t y (C M.Δ) =
        aeval aux_sym_8690.t (M.Δ.map (i.comp (algebraMap (𝓞 K) K))) := by
      rw [aeval_def, eval₂_map]
      simp only [aux_sym_42, eval₂_C, coe_eval₂RingHom]
      rfl
    rw [h1]
    intro h0
    exact M.ne_zero ((Polynomial.map_eq_zero_iff hinj).mp
        (transcendental_iff.mp aux_sym_8690.transcendental _ h0))
  have h_step_46383 : aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) aux_sym_8690.t y
      (A' + C (C (c : 𝓞 K)) * X * C M.Δ ^ (2 * δ ^ 5 + 1)) =
      aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) aux_sym_8690.t y A' +
        (c : Ω) * y * aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) aux_sym_8690.t y (C M.Δ) ^ (2 * δ ^ 5 + 1) := by
    simp only [aux_sym_42, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, coe_eval₂RingHom,
        map_natCast,
      eval₂_natCast]
  refine ⟨A' + C (C (c : 𝓞 K)) * X * C M.Δ ^ (2 * δ ^ 5 + 1), ?_, ?_⟩
  · unfold AuxNs302 at h_step_33174 ⊢
    exact ⟨h_step_33174.1, fun k => ⟨(h_step_33174.2 k).1, fun l =>
      ((h_step_33174.2 k).2 l).trans (log_le_lem_658 hδ hΛ hj' hc)⟩⟩
  dsimp only
  rw [h_step_46383, add_div, mul_div_assoc, div_self (pow_ne_zero _ hD), mul_one, ← h_step_52580]
  have hsint : IsIntegral (Algebra.adjoin aux_sym_4014 {aux_sym_8690.t}) (w + (c : Ω) * y) :=
    h_step_31652.add ((isIntegral_natCast c).mul h_step_6147)
  refine ⟨hsint, h_step_48520, ?_⟩
  intro v b e aux_sym_6589 he
  have h_step_714 : v ∈ aux_sym_8690.aux_sym_9253 := ⟨b, e, aux_sym_6589, he⟩
  obtain ⟨⟨b', hv'⟩, -, h_step_7449⟩ := hF v h_step_714
  have heq : aux_sym_8653 v = e := AuxStruct209.aux_eq_lem_2094 aux_sym_8690 hv' aux_sym_6589
  have hds : aux_sym_8690.d (w + (c : Ω) * y) = aux_sym_8690.d w + (c : aux_sym_4014) • aux_sym_8690.d y := by
    rw [Derivation.map_add, ← map_natCast (algebraMap aux_sym_4014 Ω) c, ← Algebra.smul_def,
        Derivation.map_smul]
  have aux_sym_1561 := h_step_30259 v h_step_714
  rw [heq, not_lt, ← hds] at aux_sym_1561
  refine le_antisymm ?_ aux_sym_1561
  refine aux_sym_8690.exp_le_lem_40 h_step_6363 aux_sym_6589 (aux_sym_8690.aux_le_lem_4310 ?_ hsint)
  have ht : aux_sym_8690.t = (aux_sym_8690.t - algebraMap aux_sym_4014 Ω b) + algebraMap aux_sym_4014 Ω b := by ring
  rw [ht]
  refine (v.1.map_add _ _).trans (max_le ?_ ?_)
  · rw [aux_sym_6589.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · by_cases hb : b = 0
    · simp [hb]
    · rw [v.2.2 b hb]

end aux_sym_4781.AuxNs4211
