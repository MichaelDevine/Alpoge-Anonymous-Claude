module
public import Proofs.Valuation.ValuationLocalRingRingHom
import Proofs.Valuation.ValuationDerivationMvpolyLe

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs6310
open Dual IsLocalRing Polynomial
open scoped NNReal

namespace AuxNs5716

variable {Φ : Type} [Field Φ] (w : Valuation Φ ℝ≥0)

theorem aux_eq_lem_8197 (y : w.valuationSubring) : aux_decl_974 w (y : Φ) = residue w.valuationSubring y := by
  unfold aux_decl_974
  rw [dif_pos ((Valuation.mem_valuationSubring_iff w _).1 y.2)]

theorem aux_iff_lem_14 (y : w.valuationSubring) : IsUnit y ↔ w y = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : w ((u : w.valuationSubring) : Φ) * w (((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : Φ) = 1 := by
      rw [← map_mul, ← MulMemClass.coe_mul, u.mul_inv, OneMemClass.coe_one, map_one]
    refine le_antisymm ((Valuation.mem_valuationSubring_iff w _).1 (u : w.valuationSubring).2) ?_
    calc (1 : ℝ≥0) = _ := h.symm
      _ ≤ _ := mul_le_of_le_one_right' ((Valuation.mem_valuationSubring_iff w _).1 (↑u⁻¹ : w.valuationSubring).2)
  · intro h
    have hy0 : (y : Φ) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      exact zero_ne_one h
    exact isUnit_iff_exists_inv.2 ⟨⟨(y : Φ)⁻¹, (Valuation.mem_valuationSubring_iff w _).2 (by rw [map_inv₀, h, inv_one])⟩,
      Subtype.ext (mul_inv_cancel₀ hy0)⟩

theorem aux_iff_lem_660 (y : w.valuationSubring) : residue w.valuationSubring y = 0 ↔ w y < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, aux_iff_lem_14]
  exact ⟨fun h => lt_of_le_of_ne ((Valuation.mem_valuationSubring_iff w _).1 y.2) h, ne_of_lt⟩

def subringSubfieldComapDef (k : Subfield (ResidueField w.valuationSubring)) : Subring Φ :=
  (k.toSubring.comap (residue w.valuationSubring)).map w.valuationSubring.subtype

variable {w}

theorem iff_of_subfield_lem_2 {k : Subfield (ResidueField w.valuationSubring)} {x : Φ} :
    x ∈ subringSubfieldComapDef w k ↔ ∃ _ : w x ≤ 1, aux_decl_974 w x ∈ k := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(Valuation.mem_valuationSubring_iff w _).1 y.2, ?_⟩
    show aux_decl_974 w (y : Φ) ∈ k
    rw [aux_eq_lem_8197]
    exact hy
  · rintro ⟨h, hk⟩
    refine ⟨⟨x, (Valuation.mem_valuationSubring_iff w _).2 h⟩, ?_, rfl⟩
    show residue w.valuationSubring ⟨x, _⟩ ∈ k
    rw [← aux_eq_lem_8197]
    exact hk

theorem aux_lem_242 {k : Subfield (ResidueField w.valuationSubring)} {x : Φ} (hx : x ∈ subringSubfieldComapDef w k)
    (h : w x = 1) : x⁻¹ ∈ subringSubfieldComapDef w k := by
  obtain ⟨y, hy, rfl⟩ := hx
  change w (y : Φ) = 1 at h
  have hy0 : (y : Φ) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h
    exact zero_ne_one h
  have h1 : (y : Φ)⁻¹ ∈ w.valuationSubring := (Valuation.mem_valuationSubring_iff w _).2 (by rw [map_inv₀, h, inv_one])
  refine ⟨⟨_, h1⟩, ?_, rfl⟩
  have e : residue w.valuationSubring ⟨_, h1⟩ = (residue w.valuationSubring y)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_one (residue w.valuationSubring)]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hy0)
  show residue w.valuationSubring ⟨_, h1⟩ ∈ k
  rw [e]
  exact k.inv_mem hy

end AuxNs5716

open AuxNs5716 in
public theorem aux_lem_24843 : AuxNs5716 := by
  intro F Φ _ _ _ _ c s w g T hT f hf
  haveI : CharZero Φ := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 Φ).injective
  set k := Subfield.closure (Set.range (aux_decl_974 w ∘ c ∘ T))
  have aux_sym_6589 : ∀ x : aux_sym_7787, w (algebraMap aux_sym_7787 Φ x) = s.v x := fun x => by
    rw [← c.commutes]; exact hT.place.const x
  have hint : ∀ n : ℤ, w (n : Φ) = s.v (n : aux_sym_7787) := fun n => by rw [← aux_sym_6589, map_intCast (algebraMap aux_sym_7787 Φ) n]
  have aux_sym_1276 : ∀ n : ℕ, w (n : Φ) = s.v (n : aux_sym_7787) := fun n => by rw [← aux_sym_6589, map_natCast (algebraMap aux_sym_7787 Φ) n]
  have aux_sym_3533 : ∀ Y : MvPolynomial (Fin g) ℤ,
      w (c (MvPolynomial.aeval T Y)) = Y.support.sup fun d => s.v (Y.coeff d : aux_sym_7787) := by
    intro Y
    have h := hT.aux_sym_3533 (Y.map (algebraMap ℤ aux_sym_7787))
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.support_map_of_injective _ (algebraMap ℤ aux_sym_7787).injective_int] at h
    refine h.trans ?_
    congr 1
  have h_step_35489 : ∀ i, c (T i) ∈ subringSubfieldComapDef w k := fun i =>
    iff_of_subfield_lem_2.2 ⟨hT.frame.mem i, Subfield.subset_closure ⟨i, rfl⟩⟩
  have hq : ∀ m n : ℤ, n ≠ 0 → s.v (m : aux_sym_7787) ≤ s.v (n : aux_sym_7787) → (m : Φ) * (n : Φ)⁻¹ ∈ subringSubfieldComapDef w k := by
    intro m n hn hmn
    set r : ℚ := m / n with hr
    have h_step_48820 : s.v (n : aux_sym_7787) ≠ 0 := (Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 hn)
    have hr1 : s.v (r : aux_sym_7787) ≤ 1 := by
      rw [hr, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, map_div₀]
      exact (div_le_one (pos_iff_ne_zero.2 h_step_48820)).2 hmn
    have hden : s.v ((r.den : ℕ) : aux_sym_7787) = 1 := by
      by_cases hp : s.p ∣ r.den
      · exfalso
        have hnum : ¬ s.p ∣ r.num.natAbs := fun h => Nat.not_coprime_of_dvd_of_dvd s.prime.one_lt h hp r.reduced
        have v1 : s.v (r.num : aux_sym_7787) = 1 := by
          rcases Int.natAbs_eq r.num with h | h
          · conv_lhs => rw [h]
            rw [Int.cast_natCast]
            exact AuxNs2889.aux_eq_lem_13070 s hnum
          · conv_lhs => rw [h]
            rw [Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
            exact AuxNs2889.aux_eq_lem_13070 s hnum
        have v2 : s.v ((r.den : ℕ) : aux_sym_7787) < 1 := by
          obtain ⟨k', hk'⟩ := hp
          rw [hk', Nat.cast_mul, map_mul]
          exact (mul_le_of_le_one_right' (AuxNs2889.aux_le_lem_8739 s k')).trans_lt s.lt
        have v3 : s.v ((r.den : ℕ) : aux_sym_7787) ≠ 0 :=
          (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz)
        rw [Rat.cast_def, map_div₀, v1] at hr1
        exact not_lt.2 ((div_le_one (pos_iff_ne_zero.2 v3)).1 hr1) v2
      · exact AuxNs2889.aux_eq_lem_13070 s hp
    have e : (m : Φ) * (n : Φ)⁻¹ = (r.num : Φ) * ((r.den : ℕ) : Φ)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← Rat.cast_def, hr, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    rw [e]
    exact mul_mem (intCast_mem _ _) (aux_lem_242 (natCast_mem _ _) (by rw [aux_sym_1276, hden]))
  have hM : ∀ (Y : MvPolynomial (Fin g) ℤ) (n₀ : ℤ), n₀ ≠ 0 → (∀ d, s.v (Y.coeff d : aux_sym_7787) ≤ s.v (n₀ : aux_sym_7787)) →
      c (MvPolynomial.aeval T Y) * (n₀ : Φ)⁻¹ ∈ subringSubfieldComapDef w k := by
    intro Y n₀ hn hY
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, Finset.sum_mul]
    refine Subring.sum_mem _ fun d _ => ?_
    have e : c (algebraMap ℤ F (Y.coeff d) * ∏ i, T i ^ d i) * (n₀ : Φ)⁻¹ =
        ((Y.coeff d : Φ) * (n₀ : Φ)⁻¹) * ∏ i, c (T i) ^ d i := by
      simp only [map_mul, map_prod, map_pow, eq_intCast, map_intCast]
      ring
    rw [e]
    exact mul_mem (hq _ _ hn (hY d)) (prod_mem fun i _ => pow_mem (h_step_35489 i) _)
  have aux_sym_8159 : ∀ y ∈ Subring.closure (Set.range T), ∃ Y : MvPolynomial (Fin g) ℤ, MvPolynomial.aeval T Y = y := by
    intro y hy
    have h : y ∈ Algebra.adjoin ℤ (Set.range T) := by
      rw [Algebra.adjoin_int]; exact hy
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    exact (AlgHom.mem_range _).1 h
  have hK : ∀ κ ∈ Subfield.closure (Set.range T), w (c κ) ≤ 1 → c κ ∈ subringSubfieldComapDef w k := by
    intro κ hκ h_step_9480
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hκ
    rcases eq_or_ne z 0 with rfl | h_step_18726
    · rw [div_zero, map_zero]; exact zero_mem _
    obtain ⟨Y, rfl⟩ := aux_sym_8159 y hy
    obtain ⟨Z, rfl⟩ := aux_sym_8159 z hz
    have h_step_1054 : Z ≠ 0 := by rintro rfl; exact h_step_18726 (map_zero _)
    obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image Z.support (fun d => s.v (Z.coeff d : aux_sym_7787))
      (MvPolynomial.support_nonempty.2 h_step_1054)
    have aux_sym_1930 : Z.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
    have h_step_48820 : s.v (Z.coeff d₀ : aux_sym_7787) ≠ 0 := (Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 aux_sym_1930)
    have wz : w (c (MvPolynomial.aeval T Z)) = s.v (Z.coeff d₀ : aux_sym_7787) := by
      rw [aux_sym_3533]
      exact le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun d => s.v (Z.coeff d : aux_sym_7787)) hd₀)
    have aux_sym_10634 : w (c (MvPolynomial.aeval T Y)) ≤ s.v (Z.coeff d₀ : aux_sym_7787) := by
      rw [map_div₀, map_div₀, wz] at h_step_9480
      exact (div_le_one (pos_iff_ne_zero.2 h_step_48820)).1 h_step_9480
    have h_step_53363 : ∀ d, s.v (Y.coeff d : aux_sym_7787) ≤ s.v (Z.coeff d₀ : aux_sym_7787) := by
      intro d
      by_cases hd : d ∈ Y.support
      · exact (Finset.le_sup (f := fun d => s.v (Y.coeff d : aux_sym_7787)) hd).trans ((aux_sym_3533 Y).symm.le.trans aux_sym_10634)
      · rw [MvPolynomial.notMem_support_iff.1 hd, Int.cast_zero, map_zero]; exact zero_le
    have h_step_38057 : ∀ d, s.v (Z.coeff d : aux_sym_7787) ≤ s.v (Z.coeff d₀ : aux_sym_7787) := by
      intro d
      by_cases hd : d ∈ Z.support
      · exact hmax d hd
      · rw [MvPolynomial.notMem_support_iff.1 hd, Int.cast_zero, map_zero]; exact zero_le
    have h_step_8984 : (Z.coeff d₀ : Φ) ≠ 0 := fun h => h_step_48820 (by rw [← hint, h, map_zero])
    have hcz : c (MvPolynomial.aeval T Z) ≠ 0 := by
      intro h; rw [h, map_zero] at wz; exact h_step_48820 wz.symm
    have hu : w (c (MvPolynomial.aeval T Z) * (Z.coeff d₀ : Φ)⁻¹) = 1 := by
      rw [map_mul, map_inv₀, wz, hint, mul_inv_cancel₀ h_step_48820]
    have e : c (MvPolynomial.aeval T Y / MvPolynomial.aeval T Z) = (c (MvPolynomial.aeval T Y) * (Z.coeff d₀ : Φ)⁻¹) *
        (c (MvPolynomial.aeval T Z) * (Z.coeff d₀ : Φ)⁻¹)⁻¹ := by
      rw [map_div₀]
      field_simp
    rw [e]
    exact mul_mem (hM Y _ aux_sym_1930 h_step_53363) (aux_lem_242 (hM Z _ aux_sym_1930 h_step_38057) hu)
  obtain ⟨q, hqc, aux_sym_2439, aux_sym_1386⟩ := hT.aux_sym_4098 f hf
  have hcf : c f ∈ w.valuationSubring := (Valuation.mem_valuationSubring_iff w _).2 hf
  set t : w.valuationSubring := ⟨c f, hcf⟩
  obtain ⟨aux_sym_2538, h_step_54392⟩ : q.map (c : F →+* Φ) ∈ Polynomial.lifts w.valuationSubring.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map]
    exact ⟨⟨c (q.coeff i), (Valuation.mem_valuationSubring_iff w _).2 (hqc i).2⟩, rfl⟩
  have h_step_35730 : aux_sym_2538.map w.valuationSubring.subtype = q.map (c : F →+* Φ) := h_step_54392
  have e0 : ((aux_sym_2538.eval t : w.valuationSubring) : Φ) = c (q.eval f) := by
    show w.valuationSubring.subtype (aux_sym_2538.eval t) = _
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, h_step_35730]
    change Polynomial.eval ((c : F →+* Φ) f) (q.map (c : F →+* Φ)) = (c : F →+* Φ) (q.eval f)
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  have e1 : (((derivative aux_sym_2538).eval t : w.valuationSubring) : Φ) = c (q.derivative.eval f) := by
    show w.valuationSubring.subtype ((derivative aux_sym_2538).eval t) = _
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, h_step_35730]
    change Polynomial.eval ((c : F →+* Φ) f) (derivative (q.map (c : F →+* Φ))) = (c : F →+* Φ) (q.derivative.eval f)
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom]
  set aux_sym_8633 := aux_sym_2538.map (residue w.valuationSubring)
  have aux_sym_6142 : aux_sym_8633.eval (residue w.valuationSubring t) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, aux_iff_lem_660, e0]
    exact aux_sym_2439
  have h_step_51432 : aux_sym_8633 ≠ 0 := by
    intro h
    have h' : (derivative aux_sym_8633).eval (residue w.valuationSubring t) = 0 := by rw [h]; simp
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom, aux_iff_lem_660, e1] at h'
    exact (lt_irrefl (1 : ℝ≥0)) (aux_sym_1386 ▸ h')
  obtain ⟨p', hp'⟩ : aux_sym_8633 ∈ Polynomial.lifts (algebraMap k (ResidueField w.valuationSubring)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    have hc : ((aux_sym_2538.coeff i : w.valuationSubring) : Φ) = c (q.coeff i) := by
      have := congrArg (fun p => Polynomial.coeff p i) h_step_35730
      simpa [coeff_map] using this
    have hm := iff_of_subfield_lem_2.1 (hK _ (hqc i).1 (hqc i).2)
    rw [← hc, aux_eq_lem_8197] at hm
    obtain ⟨-, hm⟩ := hm
    exact ⟨⟨_, hm⟩, by rw [coeff_map]; rfl⟩
  have hp'' : p'.map (algebraMap k (ResidueField w.valuationSubring)) = aux_sym_8633 := hp'
  refine ⟨p', fun h => h_step_51432 (by rw [← hp'', h, Polynomial.map_zero]), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp'', show aux_decl_974 w (c f) = residue w.valuationSubring t from
    aux_eq_lem_8197 w t]
  exact aux_sym_6142

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs6310
