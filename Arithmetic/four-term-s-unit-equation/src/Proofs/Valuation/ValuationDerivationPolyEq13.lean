import Proofs.Valuation.ValuationDerivationAlgHom5
import Proofs.Valuation.ValuationDerivationLocalRingIff

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

theorem aux_eq_lem_12998 {κ : Type} [Field κ] (two : (2 : κ) = 0) {x y : κ} (e : x ^ 8 = y ^ 8) : x = y :=
  sub_eq_zero.1 (pow_eq_zero_iff (by norm_num : 8 ≠ 0) |>.1 (by c2 two, e))
theorem le_of_valuation_lem_19 {F : Type} [Field F] {w : Valuation F Γ} {c : Fin 4 → F} (h : ¬ aux_sym_4461.aux_sym w c < 1) (i : Fin 4) :
    w (c i) ≤ max (w (c 0)) (w (c 1)) := by
  refine le_of_not_gt fun b => h ?_
  have b' := b.trans_le (aux_sym_4695 w c i)
  exact (div_lt_one₀ (zero_le'.trans_lt b')).2 b'

theorem aux_lem_6566 (p1 : AuxNs6628.aux_sym_918) (p2 : AuxNs6628.aux_sym_3199) (hg : AuxNs6628.aux_sym_8606) : AuxNs6628.derivationAlgHomNormDef_3 := by
  rintro K F _ _ _ _ _ _ D S a ζ X aux_sym_5270 aux_sym_5344 h2 hζ hs - hN hd hO hk aux_sym_9222 t0 aux_sym_4070 s0 sd ⟨w, hw, he⟩
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have h_step_38197 : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have aux_sym_1186 := hs.ne 3
  have aux_sym_4257 : ∀ v : Valuation F Γ, 0 < v (a 3) := fun v => zero_lt_iff.2 (v.ne_zero_iff.2 aux_sym_1186)
  have aux_sym_10746 : ∀ {c : K}, ‖c‖ ≤ 1 → S.aux_sym_6643 (algebraMap K F c) ≤ 1 := fun {c} h => by
    simpa using (hN c 1).2 (by simpa using h)
  have h_step_8034 : ∀ {c : K}, S.aux_sym_6643 (algebraMap K F c) < 1 ↔ ‖c‖ < 1 := fun {c} => by
    rw [← not_le, ← not_le, not_iff_not]; simpa using hN 1 c
  have t1 : S.aux_sym_6643 (a 1 / a 3) = 1 := he.eq_one_iff_eq_one.2 (eq_of_valuation_lem_109 hw)
  have aux_sym_3399 : ∀ c : K, ¬ S.aux_sym_6643 (a 1 / a 3 - algebraMap K F c) < 1 := fun c b => by
    have := hw.2 (Polynomial.X - Polynomial.C c)
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
    refine (he.lt_one_iff_lt_one.1 b).not_ge ?_
    rw [this]
    refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
    simp
  obtain ⟨d, aux_sym_6653⟩ : ∃ d, S.w d (a 1 / a 3) < 1 := by
    by_contra b
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3)⁻¹ fun d => by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt fun z => b ⟨d, z⟩)
    have c1 : S.aux_sym_6643 (algebraMap K F c) = 1 := by
      rw [Valuation.map_sub_swap] at hc
      rw [S.aux_sym_6643.map_eq_of_sub_lt (by rwa [map_inv₀, t1, inv_one]), map_inv₀, t1, inv_one]
    have c0 : algebraMap K F c ≠ 0 := fun z => by simp [z] at c1
    have aux_sym_3389 := div_ne_zero (hs.ne 1) aux_sym_1186
    refine aux_sym_3399 c⁻¹ ?_
    rw [map_inv₀, show a 1 / a 3 - (algebraMap K F c)⁻¹ =
      -(((a 1 / a 3)⁻¹ - algebraMap K F c) * (a 1 / a 3) * (algebraMap K F c)⁻¹) by
        generalize a 1 / a 3 = t at aux_sym_3389; field_simp; ring,
      Valuation.map_neg, map_mul, map_mul, t1, map_inv₀ S.aux_sym_6643, c1, inv_one, mul_one, mul_one]
    exact hc
  obtain ⟨u0, aux_sym_8753⟩ : S.w d (a 0) = S.w d (a 3) ∧ S.w d (a 2) = S.w d (a 3) := by
    have aux_sym_6833 := (p1 K F D _ _ a _ X (aux_lt_lem_684 S d aux_sym_7395) h_step_38197 hs (hO d)).1
    have wz : S.w d (algebraMap K F ζ) = 1 := (pow_eq_one_iff_of_nonneg zero_le' (by norm_num : 8 ≠ 0)).1 (by
      rw [← map_pow, h_step_38197, Valuation.map_neg, map_one])
    rw [map_div₀, div_lt_one₀ (aux_sym_4257 _)] at aux_sym_6653
    have aux_sym_8407 : S.w d (a 3) ≤ max (S.w d (a 0)) (S.w d (a 1)) := le_of_valuation_lem_19 (aux_sym_6833 (0, false)) 3
    have aux_sym_6691 : S.w d (a 0) ≤ max (S.w d (a 1)) (S.w d (a 3)) := le_of_valuation_lem_19 (aux_sym_6833 (1, true)) 2
    have aux_sym_5404 : S.w d (a 2) ≤ max (S.w d (a 1)) (S.w d (a 3)) := le_of_valuation_lem_19 (aux_sym_6833 (1, true)) 3
    have aux_sym_9087 : S.w d (algebraMap K F ζ * a 3) ≤ max (S.w d (a 2)) (S.w d (algebraMap K F ζ * a 1)) :=
      le_of_valuation_lem_19 (aux_sym_6833 (2, true)) 3
    rw [map_mul, map_mul, wz, one_mul, one_mul] at aux_sym_9087
    rw [max_eq_right aux_sym_6653.le] at aux_sym_6691 aux_sym_5404
    exact ⟨le_antisymm aux_sym_6691 ((le_max_iff.1 aux_sym_8407).resolve_right aux_sym_6653.not_ge),
      le_antisymm aux_sym_5404 ((le_max_iff.1 aux_sym_9087).resolve_right aux_sym_6653.not_ge)⟩
  have aux_sym_9618 : ∀ i, S.aux_sym_6643 (a i) = S.aux_sym_6643 (a 3) := fun i => by
    fin_cases i
    · exact le_antisymm (aux_le_lem_10689 S d u0.le) (aux_le_lem_10689 S d u0.ge)
    · rwa [map_div₀, div_eq_one_iff_eq (aux_sym_4257 _).ne'] at t1
    · exact le_antisymm (aux_le_lem_10689 S d aux_sym_8753.le) (aux_le_lem_10689 S d aux_sym_8753.ge)
    · rfl
  have top : ∀ v : Valuation F Γ, (∀ i, v (a i) = v (a 3)) → ∀ i, v (a i) = aux_sym_4 v a := fun v h i => by
    obtain ⟨j, hj⟩ := aux_eq_lem_4931 v a
    rw [← hj, h, h j]
  have all := top _ aux_sym_9618
  have one : ∀ i, S.aux_sym_6643 (a i / a 3) = 1 := fun i => by rw [map_div₀, aux_sym_9618, div_self (aux_sym_4257 _).ne']
  have nd : ∀ i j, ‖aux_sym_5344 j - aux_sym_5344 i‖ ≤ max ‖aux_sym_5344 j‖ ‖aux_sym_5344 i‖ := fun i j => by
    rw [sub_eq_add_neg, ← norm_neg (aux_sym_5344 i)]; exact IsUltrametricDist.norm_add_le_max _ _
  obtain ⟨h_step_16733, aux_sym_7269⟩ : algebraMap K F aux_sym_5270 ≠ 0 ∧ ¬ (‖aux_sym_5344 1‖ < 1 ∧ ‖aux_sym_5344 2‖ < 1) := by
    obtain ⟨e, aux_sym_7719⟩ := hg K F D S (Finset.univ.image a) (by simpa using hs.ne) hd
    have cmp : ∀ {g : F}, aux_sym_9748 (S.w e g) = 0 → S.w e g = S.aux_sym_6643 g := fun {g} h => by
      rcases eq_or_ne g 0 with rfl | aux_sym_6713
      · simp
      · have aux_sym_8407 := (S.w e).ne_zero_iff.2 aux_sym_6713
        have aux_sym_6691 := S.aux_sym_6643.ne_zero_iff.2 aux_sym_6713
        exact le_antisymm ((aux_sym_2097 aux_sym_8407 aux_sym_6691).2 (Or.inr ⟨S.size _ _, by rw [h, S.aux_sym_4058]⟩))
          ((aux_sym_2097 aux_sym_6691 aux_sym_8407).2 (Or.inr ⟨(S.size _ _).symm, by rw [h, S.aux_sym_4058]⟩))
    have al := top (S.w e) fun i => by rw [cmp (aux_sym_7719 _ (by simp)), cmp (aux_sym_7719 (a 3) (by simp)), aux_sym_9618]
    have aux_sym_8407 := (p2 K F D _ _ a _ X (aux_lt_lem_684 S e aux_sym_7395) h_step_38197 hs (hO e) al).2.1
    rw [← hk, ← cmp (S.const e aux_sym_5270), pow_left_inj₀ zero_le' zero_le' two_ne_zero, aux_sym_2,
      div_eq_iff (pow_ne_zero 2 (al 3 ▸ (aux_sym_4257 _).ne'))] at aux_sym_8407
    obtain ⟨⟨i, j⟩, -, aux_sym_6691⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun q : Fin 4 × Fin 4 => S.w e (aux_sym_68 D a q.1 q.2)
    have h_step_16733 : algebraMap K F aux_sym_5270 ≠ 0 := fun z => by
      have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w e (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (0, 1))
      rw [aux_sym_8407, z, map_zero, zero_mul] at this
      exact hs.aux_sym_8187 0 1 (by decide) ((S.w e).zero_iff.1 (le_antisymm this zero_le'))
    refine ⟨h_step_16733, fun ⟨c1, aux_sym_10146⟩ => ?_⟩
    have aux_sym_10448 : ∀ i, ‖aux_sym_5344 i‖ < 1 := fun i => by
      fin_cases i
      · exact (congrArg norm t0).trans_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt c1 aux_sym_10146))
      · exact c1
      · exact aux_sym_10146
      · exact (congrArg norm aux_sym_9222).trans_lt (by simp)
    have aux_sym_5404 := (S.w e).map_add_lt (sd e i j (al i) (al j))
      (aux_lt_lem_684 S e (h_step_8034.2 ((nd i j).trans_lt (max_lt (aux_sym_10448 j) (aux_sym_10448 i)))))
    rw [sub_add_cancel, la, map_div₀, map_div₀, map_mul, al i, al j, ← pow_two, ← aux_sym_6691, aux_sym_8407,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (al 3 ▸ (aux_sym_4257 _).ne')), div_self ((S.w e).ne_zero_iff.2 h_step_16733)] at aux_sym_5404
    exact aux_sym_5404.false
  have aux_sym_6169 : ∀ i j, S.aux_sym_6643 (la D a i j / algebraMap K F aux_sym_5270) ≤ 1 := fun i j => by
    have := S.aux_sym_6643.map_add_le (s0 i j (all i) (all j)).le (aux_sym_10746 ((nd i j).trans (max_le (aux_sym_4070 j) (aux_sym_4070 i))))
    rwa [sub_add_cancel] at this
  let ρ := IsLocalRing.residue S.aux_sym_6643.valuationSubring
  have hz : ∀ y : S.aux_sym_6643.valuationSubring, ρ y = 0 ↔ S.aux_sym_6643 y < 1 := fun y => by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  have two : (2 : IsLocalRing.ResidueField S.aux_sym_6643.valuationSubring) = 0 := (map_ofNat ρ 2).symm.trans ((hz 2).2 aux_sym_7395)
  let Y : Fin 4 → S.aux_sym_6643.valuationSubring := fun i => ⟨a i / a 3, (one i).le⟩
  let L : Fin 4 → S.aux_sym_6643.valuationSubring := fun i => ⟨la D a 3 i / algebraMap K F aux_sym_5270, aux_sym_6169 3 i⟩
  let Θ : Fin 4 → S.aux_sym_6643.valuationSubring := fun i => ⟨algebraMap K F (aux_sym_5344 i), aux_sym_10746 (aux_sym_4070 i)⟩
  have r1 : ∀ i, ρ (L i) = ρ (Θ i) := fun i => by
    have := s0 3 i (all 3) (all i)
    rw [aux_sym_9222, sub_zero] at this
    exact sub_eq_zero.1 ((map_sub ρ _ _).symm.trans ((hz _).2 this))
  have r2 := congrArg ρ (show Θ 0 = Θ 1 + Θ 2 from Subtype.ext ((congrArg (algebraMap K F) t0).trans
    (map_add (algebraMap K F) _ _)))
  have aux_sym_1252 := congrArg ρ (show Y 0 ^ 8 + 1 = Y 1 ^ 8 + Y 2 ^ 8 from Subtype.ext (by
    show (a 0 / a 3) ^ 8 + 1 = (a 1 / a 3) ^ 8 + (a 2 / a 3) ^ 8
    field_simp
    exact hs.eq))
  have aux_sym_8663 := congrArg ρ (show Y 0 ^ 8 * L 0 = Y 1 ^ 8 * L 1 + Y 2 ^ 8 * L 2 from Subtype.ext (by
    show (a 0 / a 3) ^ 8 * (la D a 3 0 / _) = (a 1 / a 3) ^ 8 * (la D a 3 1 / _) + (a 2 / a 3) ^ 8 * (la D a 3 2 / _)
    have h := congrArg D hs.eq
    have := hs.ne 0; have := hs.ne 1; have := hs.ne 2
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one] at h
    simp only [la, aux_sym_68]
    field_simp
    linear_combination (a 3 / 8) * h - D (a 3) * hs.eq))
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at r2 aux_sym_1252 aux_sym_8663
  rw [r1, r1, r1, r2] at aux_sym_8663
  have aux_sym_1726 : ρ (Θ 1) * (ρ (Y 0) - ρ (Y 1)) ^ 8 = ρ (Θ 2) * (1 + ρ (Y 1)) ^ 8 := by c2 two, aux_sym_8663 + ρ (Θ 2) * aux_sym_1252
  have aux_sym_9842 : ρ (Y 2) - 1 = ρ (Y 0) - ρ (Y 1) := aux_eq_lem_12998 two (by c2 two, aux_sym_1252)
  have aux_sym_6830 : ρ (Θ 1) ≠ 0 := fun z => by
    rw [z, zero_mul] at aux_sym_1726
    rcases mul_eq_zero.1 aux_sym_1726.symm with b | b
    · exact aux_sym_7269 ⟨h_step_8034.1 ((hz _).1 z), h_step_8034.1 ((hz _).1 b)⟩
    · refine aux_sym_3399 1 ?_
      rw [map_one]
      exact (hz (Y 1 - 1)).1 (by
        rw [map_sub, map_one]; c2 two, (pow_eq_zero_iff (by norm_num : 8 ≠ 0) |>.1 b))
  have n1 : ‖aux_sym_5344 1‖ = 1 := le_antisymm (aux_sym_4070 1) (le_of_not_gt fun b => aux_sym_6830 ((hz _).2 (h_step_8034.2 b)))
  have aux_sym_3055 : S.aux_sym_6643 (algebraMap K F (aux_sym_5344 1)) = 1 := le_antisymm (aux_sym_10746 n1.le) (le_of_not_gt fun b => (h_step_8034.1 b).ne n1)
  have h_step_42554 : aux_sym_5344 1 ≠ 0 := fun z => by simp [z] at n1
  have h_step_48525 : algebraMap K F (aux_sym_5344 1) ≠ 0 := (map_ne_zero _).2 h_step_42554
  refine ⟨n1, all, fun i j => ?_, ?_, fun v aux_sym_6589 => ?_⟩
  · have := hs.ne i; have := hs.ne j
    rw [show aux_sym_68 D a i j / a 3 ^ 2 = la D a i j / algebraMap K F aux_sym_5270 * (a i / a 3) * (a j / a 3) * algebraMap K F aux_sym_5270 by
      rw [la]; field_simp, map_mul, map_mul, map_mul, one, one, mul_one, mul_one, map_mul, map_mul, aux_sym_3055, mul_one]
    exact mul_le_of_le_one_left' (aux_sym_6169 i j)
  · have b := s0 2 0 (all 2) (all 0)
    have := hs.ne 0; have := hs.ne 2
    rw [t0, add_sub_cancel_right] at b
    rw [show aux_sym_68 D a 2 0 / (a 3 ^ 2 * algebraMap K F (aux_sym_5270 * aux_sym_5344 1)) - a 0 / a 3 * (a 2 / a 3) =
      (la D a 2 0 / algebraMap K F aux_sym_5270 - algebraMap K F (aux_sym_5344 1)) * (a 0 / a 3) * (a 2 / a 3) / algebraMap K F (aux_sym_5344 1) by
        rw [la, map_mul]; field_simp, map_div₀, map_mul, map_mul, one, one, aux_sym_3055, mul_one, mul_one, div_one]
    exact b
  · have v1 : ‖v‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 8 ≠ 0)).1 (by
      rw [← norm_pow, aux_sym_6589, norm_div, n1, div_one]; exact aux_sym_4070 2)
    let V : S.aux_sym_6643.valuationSubring := ⟨algebraMap K F v, aux_sym_10746 v1⟩
    have aux_sym_10713 := congrArg ρ (show V ^ 8 * Θ 1 = Θ 2 from Subtype.ext (by
      show algebraMap K F v ^ 8 * algebraMap K F (aux_sym_5344 1) = algebraMap K F (aux_sym_5344 2)
      rw [← map_pow, ← map_mul, aux_sym_6589, div_mul_cancel₀ _ h_step_42554]))
    rw [map_mul, map_pow] at aux_sym_10713
    have h_step_47472 : ρ (Y 0) - ρ (Y 1) = ρ V * (1 + ρ (Y 1)) :=
      aux_eq_lem_12998 two (mul_left_cancel₀ aux_sym_6830 (by rw [aux_sym_1726, ← aux_sym_10713]; ring))
    have no : ∀ i, S.w d (a i) = S.w d (a 3) → ρ (Y i) - ρ (Y 1) ≠ 0 := fun i h z => by
      have b : S.aux_sym_6643 (a i / a 3 - a 1 / a 3) < 1 := (hz (Y i - Y 1)).1 ((map_sub ρ _ _).trans z)
      have := (S.w d).map_add_lt (aux_lt_lem_684 S d b) aux_sym_6653
      rw [sub_add_cancel, map_div₀, h, div_self (aux_sym_4257 _).ne'] at this
      exact this.false
    refine ⟨le_antisymm v1 (le_of_not_gt fun b => no 0 u0 (by rw [h_step_47472, (hz V).2 (h_step_8034.2 b), zero_mul])),
      le_antisymm ?_ (le_of_not_gt fun b => no 2 aux_sym_8753 ?_), (hz (Y 2 - 1 - V * (1 + Y 1))).1 ?_,
      (hz (Y 0 - Y 1 - V * (1 + Y 1))).1 ?_⟩
    · rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le v1 (by simp))
    · have b' := h_step_8034.2 b
      rw [map_sub, map_one] at b'
      have := (hz (V - 1)).2 b'
      rw [map_sub, map_one] at this
      c2 two, aux_sym_9842 + h_step_47472 + (1 + ρ (Y 1)) * this
    · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      linear_combination aux_sym_9842 + h_step_47472
    · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      linear_combination h_step_47472

end aux_sym_5167.AuxNs1900
