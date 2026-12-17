import Proofs.Matrix.MatrixSubmoduleLinearMap26
import Proofs.Finset.FinsetSum10
import Proofs.MvPolynomial.MvpolyMatrixSubmodule7

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 aux_sym_1701 Matrix

theorem AuxNs3983.eq_of_subgroup_complex_lem_5 {g k r t : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : AuxNs3983 g k Γ)
    (ht : g + k + r ≤ t) (r₀ : r ≠ 0) (hr : Even r) (h : ¬ X.AuxNs6579 r) :
    ∃ p, X.MatrixLinearMapComplexStruct2 p (aux_sym_5676 t).factorial ∧
      ∀ y ∈ X.aux_decl_66, ∃ a, (aux_sym_5676 t).factorial • y = (p a : aux_sym_9092 (Fin g)) := by
  unfold aux_sym_5676
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.auxDef_9748 (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.auxDef_9748 (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.auxDef_9748 (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := aux_lem_4143 g (2 * (r * k)) X.Ω H
    {G | AuxNs6166 _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.aux_sym_5808
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.aux_lem_157 hF).aux_sym_226 r₀).aux_lem_28127 X.aux_sym_5808 (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha => mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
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
  replace index {a} (ha : a ∈ X.auxDef_3188 (r ^ 2)) : ∃ l, (c : ℝ) • (aux_sym_152 a - e (aux_sym_152 a)) = (k : ℝ) • aux_sym_5846 l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.aux_iff_lem_576.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, aux_eq_lem_10001, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := aux_lem_6292 (e := e) fun l => by
    obtain ⟨a, ha⟩ := AuxNs4764.aux_eq_lem_13947 (aux_lem_4014 l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent a (AuxNs4764.aux_iff_lem_1106.2 ⟨l, ha⟩)))
    rw [show aux_sym_152 (k • a) = k • aux_sym_152 a from map_nsmul linearMapDef_43 k a, ha, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [aux_lem_8507, aux_eq_lem_10001, aux_eq_lem_10001, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.auxDef_3188 (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := AuxNs4764.aux_eq_lem_13947 (aux_lem_4014 l)
    convert X.exponent b (AuxNs4764.aux_iff_lem_1106.2 ⟨l, hb⟩) using 1
    refine AuxNs4764.aux_injective_lem_41 ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul linearMapDef_43 c _).trans (((congrArg _ (map_sub linearMapDef_43 _ _)).trans hl).trans
      (map_nsmul linearMapDef_43 k b).symm)
  replace range (a) : p a ∈ X.auxDef_3188 (r ^ 2) := by
    rw [← X.aux_iff_lem_576, ← mem, hp, ← map_smul]
    exact range _
  have aux_sym_6777 (a b : aux_sym_9092 (Fin g)) : sym (aux_sym_152 a) (aux_sym_152 b) = aux_sym_4960 a b := by simp [sym, aux_sym_4960, aux_sym_152, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by rw [hp, hA], fun a b => ?_, fun a => AuxNs4764.aux_injective_lem_41 ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← aux_sym_6777, ← aux_sym_6777, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => aux_eq_zero_lem_960 X.aux_sym_5808 hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (index (X.aux_mem_lem_2689 r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end AuxNs4304
