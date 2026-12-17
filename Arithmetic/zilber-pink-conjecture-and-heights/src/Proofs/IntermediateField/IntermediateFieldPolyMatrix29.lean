import Proofs.IntermediateField.IntermediateFieldPolyMatrix36
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.IntermediateField.IntermediateFieldPolyMatrix23
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open Matrix AuxStruct54
open Top (aux_sym_6424)
open aux_sym_7836 (AuxNs5604)
open aux_sym_4504 (AuxNs6081 AuxNs742)
open aux_sym_7836 (aux_sym_3395)
theorem aux_lem_16162 : auxDef_4961 := by
  intro h_step_5714 h_step_35089 h_step_33491 h_step_22217 h_step_45638 S h_step_32195 D aux_sym_9291
  classical
  obtain ⟨g, c, ζ, hζ, hE⟩ := h_step_32195 D aux_sym_9291
  obtain ⟨c₁, -, hF⟩ := h_step_45638 D (S.C D) g aux_sym_9291
  refine ⟨IntermediateField.adjoin ℚ {ζ}, IntermediateField.adjoin.finiteDimensional hζ.isIntegral,
    fun 𝔱 x δ₀ hm hs => ?_⟩
  obtain ⟨⟨h_step_40869, aux_sym_6395, hfix⟩, -, -, -⟩ := id hs
  have hu : IsUnit δ₀.det := isUnit_iff_ne_zero.2 aux_sym_6395
  have hX : x ∈ D.X := hm.1.1
  have aux_sym_6778 : AuxNs6498.aux_sym_79 δ₀ x = x := aux_eq_lem_13321 hm hfix
  have h_step_8297 : ∀ a, δ₀⁻¹ * ad D.L ℚ a = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := fun a => by
    have h := h_step_40869.1 (δ₀⁻¹ *ᵥ a)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h
    calc δ₀⁻¹ * ad D.L ℚ a = δ₀⁻¹ * (ad D.L ℚ a * δ₀) * δ₀⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = δ₀⁻¹ * (δ₀ * ad D.L ℚ (δ₀⁻¹ *ᵥ a)) * δ₀⁻¹ := by rw [h]
      _ = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := by
          rw [← Matrix.mul_assoc δ₀⁻¹ δ₀, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hx1 : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by
    have h : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := aux_sym_6778
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (Matrix.nonsing_inv_mul δ₀ hu)
    rw [map_mul, map_one] at h2
    have h2' : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) * δ₀.map (Rat.cast : ℚ → ℝ) = 1 := h2
    calc δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x
        = δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ (δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x) := by rw [h]
      _ = x := by rw [Matrix.mulVec_mulVec, h2', Matrix.one_mulVec]
  have h_step_27632 : D.Hom D δ₀⁻¹ :=
    (h_step_33491 D x hX δ₀⁻¹ h_step_8297 (Matrix.isUnit_nonsing_inv_det δ₀ hu).ne_zero hx1).1.2.2
  obtain ⟨d₀, hd₀, h_step_12493⟩ : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ i j, (δ₀ i j).den ∣ d₀ ∧ (δ₀⁻¹ i j).den ∣ d₀ :=
    ⟨∏ i, ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      Nat.mul_pos (δ₀ i j).den_pos (δ₀⁻¹ i j).den_pos, fun i j =>
    ⟨(dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i))),
     (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i)))⟩⟩
  have h_step_5457 : ∀ y : ℂ, ∃ m : ℕ, 0 < m ∧ (IsIntegral ℚ y → IsIntegral ℤ ((m : ℂ) * y)) := fun y => by
    by_cases h : IsIntegral ℚ y
    · obtain ⟨m, hm0, hmi⟩ := complex_lt_lem_21 h; exact ⟨m, hm0, fun _ => hmi⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose aux_sym_4684 h_step_10968 h_step_54196 using h_step_5457
  obtain ⟨P, hP, h_step_28935⟩ : ∃ P : ℕ, 0 < P ∧ ∀ b ∈ aux_sym_638 δ₀, ∀ b' ∈ aux_sym_638 δ₀, aux_sym_4684 (b - b')⁻¹ ∣ P := by
    refine ⟨∏ b ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset,
      ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, aux_sym_4684 (b - b')⁻¹,
      Finset.prod_pos fun b _ => Finset.prod_pos fun b' _ => h_step_10968 _, fun b hb b' hb' => ?_⟩
    exact (Finset.dvd_prod_of_mem (fun b' => aux_sym_4684 (b - b')⁻¹) ((Set.Finite.mem_toFinset _).2 hb')).trans
      (Finset.dvd_prod_of_mem (fun b => ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, aux_sym_4684 (b - b')⁻¹)
        ((Set.Finite.mem_toFinset _).2 hb))
  refine ⟨(c + c₁ + 1).factorial * d₀ * P, Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hd₀) hP,
    fun q w u hq hw h_step_838 => ?_⟩
  have hqp : q.Prime := w.hp.1
  have : Fact q.Prime := ⟨hqp⟩
  have h_step_23624 : ∀ m, m ∣ (c + c₁ + 1).factorial * d₀ * P → ¬ q ∣ m := fun m hm' h => hq (h.trans hm')
  have h_step_19873 : c + c₁ + 1 < q := by
    by_contra hle
    exact h_step_23624 _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ((Nat.Prime.dvd_factorial hqp).2 (by omega))
  have aux_sym_6640 : One w (IntermediateField.adjoin ℚ {ζ}) := ⟨hw.1, fun a ha => hw.2 a
    ((le_sup_left : IntermediateField.adjoin ℚ {ζ} ≤
      IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (aux_sym_638 δ₀)) ha)⟩
  have h_step_9825 : w.σ ζ = ζ := aux_eq_lem_12893 aux_sym_6640 ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  obtain ⟨e, rfl, h_step_7586⟩ := hE q w (by omega) hw.1 h_step_9825
  have h_step_36299 := hF q e h_step_7586 (by omega)
  have h_step_3579 : aux_sym_8954 e x δ₀ := by
    obtain ⟨wt, hwt⟩ := complex_eq_lem_709 hm hs
    refine ⟨e.cm x hX (aux_eq_zero_lem_524 hm), ⟨d₀, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2
      (h_step_23624 d₀ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))), hd₀, h_step_40869, δ₀⁻¹, h_step_27632, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_nonsing_inv _ hu, fun i j => ⟨aux_eq_lem_1954 _ (h_step_12493 i j).1, aux_eq_lem_1954 _ (h_step_12493 j i).2⟩⟩, aux_sym_6778, wt, hwt,
      fun b hb => ⟨fun ε hε => hw.2 b ((le_sup_right : IntermediateField.adjoin ℚ (aux_sym_638 δ₀) ≤
        IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (aux_sym_638 δ₀))
          (IntermediateField.subset_adjoin ℚ (aux_sym_638 δ₀) hb)) ε hε, fun b' hb' hlt => ?_⟩⟩
    by_cases h_step_51704 : b = b'
    · rw [h_step_51704]
    · exfalso
      have hib : IsIntegral ℚ b := (show IsAlgebraic ℚ b from ⟨_, (Polynomial.mem_rootSet.1 hb).1, (Polynomial.mem_rootSet.1 hb).2⟩).isIntegral
      have h_step_31517 : IsIntegral ℚ b' := (show IsAlgebraic ℚ b' from ⟨_, (Polynomial.mem_rootSet.1 hb').1, (Polynomial.mem_rootSet.1 hb').2⟩).isIntegral
      have hint : IsIntegral ℚ (b - b')⁻¹ := (hib.sub h_step_31517).isAlgebraic.inv.isIntegral
      have h1 := le_of_complex_lem_69 e.v.aux_sym_2268 (h_step_54196 _ hint)
      have h2 := aux_eq_lem_4134 e.v (h_step_23624 _ ((h_step_28935 b hb b' hb').trans (dvd_mul_left _ _)))
      rw [map_mul, h2, one_mul, map_inv₀] at h1
      have hpos : 0 < e.v.ν (b - b') := e.v.ν.pos (sub_ne_zero.2 h_step_51704)
      have := (inv_le_one₀ hpos).1 h1
      linarith
  obtain ⟨α, ⟨j, h_step_6652⟩, hαx, h_step_4236, h_step_44231⟩ := h_step_36299 x δ₀ h_step_3579 x u h_step_838
  refine ⟨α, ⟨h_step_6652.2.1, ?_, ?_⟩, h_step_4236, fun z k a h_step_18726 aux_sym_6646 hza => ?_⟩
  · obtain ⟨-, -, β, -, hβα, -, -⟩ := h_step_6652
    intro h0
    have := congrArg Matrix.det hβα
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · intro a ha
    obtain ⟨m, hm0, h_step_23904⟩ : ∃ m : ℕ, 0 < m ∧ ∀ i, (a i).den ∣ m :=
      ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
        fun i => Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : aux_sym_3583 D.n ℤ, aux_sym_7755 a' = (m : ℚ) • a := by
      refine ⟨fun i => ((m : ℚ) * a i).num, ?_⟩
      funext i
      show ((((m : ℚ) * a i).num : ℤ) : ℚ) = ((m : ℚ) • a) i
      rw [Pi.smul_apply, smul_eq_mul]
      exact Rat.coe_int_num_of_den_eq_one (aux_eq_lem_1954 _ (h_step_23904 i))
    have h_step_12634 : ad D.L ℝ x *ᵥ aux_sym_8218 (aux_sym_7755 a') = 0 := by
      rw [ha']; exact aux_eq_zero_lem_1913 hm (Submodule.subset_span ⟨_, 𝔱.smul_mem _ ha, rfl⟩)
    have hT := h_step_5714 D (S.C D) e.v.σ x u h_step_838 a' h_step_12634
    suffices hs' : α *ᵥ aux_sym_7755 a' = aux_sym_7755 a' by
      rw [ha', Matrix.mulVec_smul] at hs'
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hm0.ne') hs'
    funext i
    by_contra aux_sym_8036
    have hr : (α *ᵥ aux_sym_7755 a') i - aux_sym_7755 a' i ≠ 0 := sub_ne_zero.2 aux_sym_8036
    have hs0 : ((α *ᵥ aux_sym_7755 a') i - aux_sym_7755 a' i).num ≠ 0 := Rat.num_ne_zero.2 hr
    obtain ⟨r, h_step_19755⟩ : ∃ r : ℚ, r = (α *ᵥ aux_sym_7755 a') i - aux_sym_7755 a' i := ⟨_, rfl⟩
    rw [← h_step_19755] at hs0
    obtain ⟨M, h_step_20107⟩ : ∃ M : ℕ, M = q * r.num.natAbs + 1 := ⟨_, rfl⟩
    have := aux_sym_4729.Y.aux_sym_6738.aux_sym_3724 h_step_20107.le
    have aux_sym_7333 : 0 < M := by rw [h_step_20107]; exact Nat.succ_pos _
    have hMq : M.Coprime q := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun h =>
      hqp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right q _)).1 (h_step_20107 ▸ h))))
    obtain ⟨aux_sym_4775, A, hA⟩ := h_step_4236 M aux_sym_7333 hMq
    obtain ⟨K1, hK1⟩ := hT M i aux_sym_7333
    have e1 := congrFun (congrArg (· *ᵥ aux_sym_7755 a') hA) i
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, aux_eq_lem_4218, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1
    have h_step_10336 : (((u M *ᵥ a') i : ℤ) : ℚ) - ((a' i : ℤ) : ℚ) = (M : ℚ) * K1 := by
      have := congrArg (Int.cast : ℤ → ℚ) hK1; push_cast [Pi.sub_apply] at this; exact this
    have hqr : (q : ℚ) ^ aux_sym_4775 * r = (M : ℚ) * ((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ aux_sym_4775 * K1) := by
      rw [h_step_19755]
      have h0 : aux_sym_7755 a' i = ((a' i : ℤ) : ℚ) := rfl
      have h2 : aux_sym_7755 (u M *ᵥ a') i = (((u M *ᵥ a') i : ℤ) : ℚ) := rfl
      have h3 : aux_sym_7755 (A *ᵥ a') i = (((A *ᵥ a') i : ℤ) : ℚ) := rfl
      rw [h2, h3] at e1
      rw [h0]
      linear_combination e1 + (q : ℚ) ^ aux_sym_4775 * h_step_10336
    have aux_sym_5944 : ((q : ℤ) ^ aux_sym_4775 * r.num : ℤ) = (M : ℤ) * (((A *ᵥ a') i + (q : ℤ) ^ aux_sym_4775 * K1) * r.den) := by
      have h4 : ((q : ℚ) ^ aux_sym_4775 * r.num : ℚ) = (M : ℚ) * (((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ aux_sym_4775 * K1) * r.den) := by
        rw [← Rat.mul_den_eq_num, ← mul_assoc, hqr]; ring
      exact_mod_cast h4
    have h_step_37899 : M ∣ q ^ aux_sym_4775 * r.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 (Dvd.intro _ aux_sym_5944.symm)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have h_step_39160 : M ∣ r.num.natAbs := (hMq.pow_right aux_sym_4775).dvd_of_dvd_mul_left h_step_37899
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hs0) h_step_39160
    have h5 : r.num.natAbs ≤ q * r.num.natAbs := Nat.le_mul_of_pos_left _ hqp.pos
    have aux_sym_10106 : r.num.natAbs < M := by rw [h_step_20107]; exact Nat.lt_succ_of_le h5
    exact absurd hle (not_le.2 aux_sym_10106)
  · exact h_step_44231 1 1 (Nat.coprime_one_left q) (aux_lem_19615 D)
      (by show (1 : aux_sym_5046 D.n ℚ).map (Rat.cast : ℚ → ℝ) *ᵥ x = x
          rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec])
      z k a h_step_18726 aux_sym_6646 (by rw [Matrix.one_mul]; exact hza)
end aux_sym_6671.AuxNs5964
