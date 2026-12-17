import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq9
import Proofs.Matrix.MatrixSubmoduleLinearMap36
import Proofs.NumberField.NumberFieldMatrixFinrankEqZero2
import Proofs.Scheme.SchemeNumberFieldMatrix7
import Proofs.MvPolynomial.MvpolyMatrixSubmodule43

section

open aux_sym_4781.AuxNs25
namespace AuxNs4304

open Finset AuxNs2315

private theorem computable_sum_mem_lem_2 {f : ℕ → ℕ → ℕ} (hf : Computable fun x : ℕ × ℕ => f x.1 x.2) :
    Computable fun t => ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  show Computable fun t => ((List.range (t + 1)).map fun g =>
    ((List.range (t + 1)).map (f g)).sum).sum from
    ComputableListNs.computable_sum_of_list_lem (ComputableListNs.computable_lem_200 (by
      fun_prop) (ComputableListNs.computable_sum_of_list_lem (ComputableListNs.computable_lem_200 (by
        fun_prop) (hf.comp ((Computable.snd.comp .fst).pair .snd)))))

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

attribute [local irreducible] Computable in
private theorem computable_lem_66 (he : Computable e) (hC : Computable₂ C) :
    Computable (sumDef_223 e) ∧ Computable (sumDef_22 e C) := by
  obtain ⟨N, hN, aux_sym_2971⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * aux_sym_5756 x.1 :=
    ⟨_, by unfold aux_sym_5756; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, aux_sym_7311⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = auxDef_13393 x.1 x.2 (N x) :=
    ⟨_, by unfold auxDef_13393; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = auxDef_4689 x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold auxDef_4689 auxDef_1742; fun_prop, fun _ => rfl⟩
  obtain ⟨s, hs, aux_sym_4847⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = auxDef_10069 (n x) :=
    ⟨_, by unfold auxDef_10069; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, aux_sym_8738⟩ :
    ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = auxDef_14108 e (n x) (s x * d x + 1) :=
    ⟨_, (AuxNs6749.computable_lem_816 he).comp (by fun_prop), fun _ => rfl⟩
  obtain ⟨u, hu, aux_sym_538⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ range (b x), C m 1 :=
    ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
      ComputableListNs.computable_sum_of_list_lem (ComputableListNs.computable_lem_200
        (ComputableListNs.computable_list_lem_19 hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
  obtain ⟨w, hw, aux_sym_8790⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = aux_sym_1997 x.1 (N x) :=
    ⟨_, Computable₂.comp (f := aux_sym_1997) (computable_lem_870.comp computable_lem_816) .fst hN,
      fun _ => rfl⟩
  refine ⟨ComputableListNs.computable_lem_804 (.const 2) (ComputableListNs.computable_lem_802
    (computable_sum_mem_lem_2 ?_)), computable_sum_mem_lem_2 ?_⟩
  · simp only [← aux_sym_2971, ← aux_sym_7311, ← en, auxDef_13363, ← aux_sym_4847, ← aux_sym_8738]
    fun_prop
  · simp only [← aux_sym_2971, ← aux_sym_7311, ← en, auxDef_9564, auxDef_1989, ← aux_sym_4847, ← aux_sym_8738, ← aux_sym_538, ← aux_sym_8790]
    fun_prop

attribute [local irreducible] Computable sumDef_223 sumDef_22 in
theorem computable_lem_856 (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (auxDef_661 e C) := by
  obtain ⟨hr, hB⟩ := computable_lem_66 he hC
  have hz : Computable aux_sym_5676 := by
    unfold aux_sym_5676 auxDef_1742
    fun_prop
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := ComputableListNs.computable_lem_663 .snd
  have t : Computable fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 := ComputableListNs.computable_lem_674 .fst k
  have a := ComputableListNs.computable_lem_802 (hz.comp (ComputableListNs.computable_lem_674 t
    (hr.comp t)))
  have p := ComputableListNs.computable_lem_321 (ComputableListNs.computable_lem_804 a k) .fst
  have step : Computable fun G => ((aux_decl_733 e C G)^[G + 1] (1, 1)).2 :=
    ComputableListNs.computable_lem_32 (ComputableListNs.computable_lem_852 (h := aux_decl_733 e C)
    ((ComputableListNs.computable_lem_804 (ComputableListNs.computable_lem_804 k k) a).pair
      (ComputableListNs.computable_lem_804 (ComputableListNs.computable_lem_32 .snd)
      (ComputableListNs.computable_lem_674 (ComputableListNs.computable_lem_674 (hB.comp t)
      (ComputableListNs.computable_lem_804 p p)) (.const 1))))
    .succ (.const _))
  exact step.comp (g := fun x : ℕ × ℕ => 8 * x.1 * auxDef_11901 (x.1 + x.2)) (by
    unfold auxDef_11901; fun_prop)

end AuxNs4304

end

section

open aux_sym_4781 aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Module

theorem ne_zero_of_number_field_finrank_lem_2 {t : ℕ} {K : intermediateFieldDef_13} [NumberField K] (A : SchemeStruct7 K)
    (ht : auxDef_10826 A + finrank ℚ K ≤ t) :
      ∃ (Γ : _) (X : AuxNs3983 (8 * auxDef_10826 A) 1 Γ), Γ.index ≠ 0 ∧
      Γ.index ≤ auxDef_11901 t ∧
        {P : algHomDef_172 A | IsOfFinAddOrder P ∧ ∀ s : auxDef_1946 K,
          s • P = P}.encard ≤ X.aux_decl_66.encard := by
  have : Algebra.IsAlgebraic ℚ auxDef_6726 := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : auxDef_6726 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := AuxNs3220.eq_of_ring_hom_complex_lem_62 e
  obtain ⟨_, _, X, π, k⟩ :=
    AuxNs4048.number_field_exists_lem_5 (g := auxDef_10826 A) (AuxNs4048.auxDef_3296 A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := matrix_linear_map_eq_zero_lem (n := Fin (8 * auxDef_10826 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, aux_sym_3360, -⟩ :=
    AuxNs5712.number_field_finrank_le_lem_18 (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, complexExpDef_7, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have h_step_21241 : (8 : ℕ) ≠ 0 := by norm_num
  have fin := aux_lem_23560 aux_lem_20477
    (AuxNs4048.auxDef_3296 A) h_step_21241
  obtain ⟨L, _, le₂, aux_sym_5474, fix⟩ := AuxNs5712.number_field_finrank_iff_of_finset_lem
    ((DistribMulAction.toAddMonoidEnd (auxDef_8156 K) (auxDef_4766 (AuxNs4048.auxDef_3296 A))).comp
      (aux_decl_105 le₁)) fin
    ((aux_lem_20477 _ (AuxNs4048.auxDef_3296 A) _ h_step_21241).2.le.trans
      (Nat.pow_le_pow_right h_step_21241.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht))))
        ((finset_eq_lem_53 fin).imp fun S k γ => k (aux_decl_105 le₁ γ))
  obtain ⟨Y, -, hY, -⟩ :=
    z.aux_decl_200 (le₁.trans le₂) fun γ => lift _ ⟨(fix (aux_decl_105 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, aux_sym_5846, aux_sym_5944⟩ := aux_eq_lem_3023 Y
  choose! a ha using k.aux_sym_1139
  refine ⟨_, Z, finrank_ne_zero_lem_3.1, finrank_ne_zero_lem_3.2.trans (aux_sym_5474.trans (Nat.mul_le_mul_left _ (aux_sym_3360.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P =>
      ψ (a P))
      (fun P hP => aux_sym_5944 _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, aux_sym_5846, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end AuxNs4304

end

namespace AuxNs4304

open Finset AuxNs2315

variable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ)

def auxDef_8914 : Prop :=
  ∀ e C, AuxNs2565.AuxNs2475 e C → ∀ g d, AuxNs2451 g d (auxDef_661 e C g d)

end AuxNs4304

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

theorem AuxNs3983.eq_of_subgroup_complex_lem_5 {g k r t : ℕ} {Γ : Subgroup (RingAut ℂ)}
    (X : AuxNs3983 g k Γ)
    (ht : g + k + r ≤ t) (r₀ : r ≠ 0) (hr : Even r) (h : ¬ X.AuxNs6579 r) :
    ∃ p, X.MatrixLinearMapComplexStruct2 p (aux_sym_5676 t).factorial ∧
      ∀ y ∈ X.aux_decl_66, ∃ a, (aux_sym_5676 t).factorial • y = (p a : auxDef_12653 (Fin g)) := by
  unfold aux_sym_5676
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.auxDef_9748 (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.auxDef_9748 (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.auxDef_9748 (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := aux_lem_4143 g (2 * (r * k)) X.Ω H
    {G | AuxNs6166 _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.aux_sym_5808
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y =>
      ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ :=
          ((X.aux_lem_157 hF).aux_sym_226 r₀).aux_lem_28127 X.aux_sym_5808 (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha =>
          mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show auxDef_1742 g (2 * (r * k)) ^ 2 ≤
      auxDef_1742 t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold auxDef_1742
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (auxDef_1742 t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (auxDef_1742 t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.auxDef_14128) : a ∈ X.auxDef_3188 (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.auxDef_3188 (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.auxDef_3188 (r ^ 2)) :
    ∃ l, (c : ℝ) • (aux_sym_10426 a - e (aux_sym_10426 a)) = (k : ℝ) • aux_sym_1429 l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.aux_iff_lem_576.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, aux_eq_lem_14980, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := aux_lem_6292 (e := e) fun l => by
    obtain ⟨a, ha⟩ := aux_eq_lem_14696 (aux_lem_18651 l)
    obtain ⟨l', hl'⟩ :=
      index (period (X.exponent a (aux_iff_lem_353.2 ⟨l, ha⟩)))
    rw [show aux_sym_10426 (k • a) = k • aux_sym_10426 a from map_nsmul linearMapDef_43 k a, ha,
      ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [aux_eq_lem_5877, aux_eq_lem_14980, aux_eq_lem_14980,
      ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.auxDef_3188 (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := aux_eq_lem_14696 (aux_lem_18651 l)
    convert X.exponent b (aux_iff_lem_353.2 ⟨l, hb⟩) using 1
    refine aux_injective_lem_33 ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul linearMapDef_43 c _).trans (((congrArg _ (map_sub linearMapDef_43 _ _)).trans hl).trans
      (map_nsmul linearMapDef_43 k b).symm)
  replace range (a) : p a ∈ X.auxDef_3188 (r ^ 2) := by
    rw [← X.aux_iff_lem_576, ← mem, hp, ← map_smul]
    exact range _
  have aux_sym_6777 (a b : auxDef_12653 (Fin g)) :
    auxDef_850 (aux_sym_10426 a) (aux_sym_10426 b) = auxDef_2073 a b := by
      simp [auxDef_850, auxDef_2073, aux_sym_10426, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by
    rw [hp, hA], fun a b => ?_, fun a => aux_injective_lem_33 ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← aux_sym_6777, ← aux_sym_6777, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => aux_eq_zero_lem_960 X.aux_sym_5808 hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b,
      .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2
      (index (X.aux_mem_lem_2689 r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end AuxNs4304

end
