module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField19
import all Proofs.Polynomial.PolyMatrixDetLt4
import all Proofs.Matrix.MatrixDetZmodEqZero2
import all Proofs.Matrix.MatrixDetZmod2
import Proofs.Matrix.MatrixDetSubgroup5
import Proofs.PowerSeries.PowerSeriesMatrixDetEq

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

namespace AuxNs3512.E

abbrev aux_sym_5109 (p : ℕ) := Option (ZMod p)

variable {p : ℕ} [Fact p.Prime]

def zmodDef_139 : aux_sym_5109 p → Fin 2 → ZMod p
  | none => ![1, 0]
  | some κ => ![-κ, 1]

def aux_sym_5978 (v : Fin 2 → ZMod p) : aux_sym_5109 p := if v 1 = 0 then none else some (-v 0 / v 1)

def auxDef_6317 (G : matrixZmodDef_42 p) (l : aux_sym_5109 p) : aux_sym_5109 p := aux_sym_5978 (G *ᵥ zmodDef_139 l)

noncomputable def complexDef_595 : aux_sym_5109 p → ℍ → ℂ
  | none, τ => ModularForm.discriminant (ofComplex ((p : ℂ) * τ))
  | some κ, τ => ModularForm.discriminant (ofComplex (((τ : ℂ) + (κ.val : ℂ)) / p))

def auxDef_9423 (l : aux_sym_5109 p) : ℕ := if l = none then p ^ 2 else 1

noncomputable def complexDef_441 (l : aux_sym_5109 p) (τ : ℍ) : ℂ :=
  (p : ℂ) ^ (if l = none then 12 else 0) * complexDef_595 l τ / ModularForm.discriminant τ

def auxDef_5417 : aux_sym_5109 p → matrixZmodDef_42 p
  | none => !![1, 0; 0, 1]
  | some κ => !![-κ, -1; 1, 0]

theorem aux_ne_zero_lem_163 (l : aux_sym_5109 p) : zmodDef_139 l ≠ 0 := by
  cases l with
  | none => exact fun h => by simpa [zmodDef_139] using congrFun h 0
  | some κ => exact fun h => by simpa [zmodDef_139] using congrFun h 1

@[simp] theorem aux_eq_lem_7797 (l : aux_sym_5109 p) : aux_sym_5978 (zmodDef_139 l) = l := by
  cases l <;> simp [aux_sym_5978, zmodDef_139]

theorem eq_of_zmod_lem_115 {k : ZMod p} (hk : k ≠ 0) (v : Fin 2 → ZMod p) : aux_sym_5978 (k • v) = aux_sym_5978 v := by
  simp only [aux_sym_5978, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hk, false_or]
  split_ifs with h
  · rfl
  · congr 1
    field_simp

theorem zmod_ne_zero_lem_27 {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0) : ∃ k : ZMod p, k ≠ 0 ∧ v = k • zmodDef_139 (aux_sym_5978 v) := by
  unfold aux_sym_5978
  split_ifs with h
  · refine ⟨v 0, fun h0 => aux_sym_6589 ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [zmodDef_139, *]
  · refine ⟨v 1, h, ?_⟩
    ext i
    fin_cases i
    · simp [zmodDef_139]
      field_simp
    · simp [zmodDef_139]

theorem zmod_ne_zero_of_det_lem {G : matrixZmodDef_42 p} (hG : G.det ≠ 0) (l : aux_sym_5109 p) :
    ∃ k : ZMod p, k ≠ 0 ∧ G *ᵥ zmodDef_139 l = k • zmodDef_139 (auxDef_6317 G l) :=
  zmod_ne_zero_lem_27 fun h => aux_ne_zero_lem_163 l (Matrix.eq_zero_of_mulVec_eq_zero hG h)

theorem eq_of_det_lem_36 (G : matrixZmodDef_42 p) {G' : matrixZmodDef_42 p} (hG : G'.det ≠ 0) (l : aux_sym_5109 p) :
    auxDef_6317 (G * G') l = auxDef_6317 G (auxDef_6317 G' l) := by
  obtain ⟨k, hk, e⟩ := zmod_ne_zero_of_det_lem hG l
  rw [auxDef_6317, ← mulVec_mulVec, e, mulVec_smul, eq_of_zmod_lem_115 hk]
  rfl

@[simp] theorem aux_eq_lem_12608 (l : aux_sym_5109 p) : auxDef_6317 1 l = l := by simp [auxDef_6317]

theorem bijective_of_det_lem {G : matrixZmodDef_42 p} (hG : G.det ≠ 0) : Function.Bijective (auxDef_6317 G) := by
  refine Finite.injective_iff_bijective.1 (Function.LeftInverse.injective (g := auxDef_6317 G⁻¹) fun l => ?_)
  rw [← eq_of_det_lem_36 _ hG, nonsing_inv_mul _ hG.isUnit, aux_eq_lem_12608]

theorem eq_of_zmod_lem_204 {s : ZMod p} (hs : s ≠ 0) (l : aux_sym_5109 p) : auxDef_6317 !![1, 0; 0, s⁻¹] l = l.map (s * ·) := by
  cases l <;> simp [auxDef_6317, aux_sym_5978, zmodDef_139, hs, mul_comm]

theorem det_eq_lem_64 (l : aux_sym_5109 p) : (auxDef_5417 l).det = 1 := by cases l <;> simp [auxDef_5417, det_fin_two]

theorem aux_eq_lem_11600 (l : aux_sym_5109 p) : (fun i => auxDef_5417 l i 0) = zmodDef_139 l := by
  cases l <;> ext i <;> fin_cases i <;> simp [auxDef_5417, zmodDef_139]

theorem iff_of_zmod_lem_5 (v : Fin 2 → ZMod p) : aux_sym_5978 v = none ↔ v 1 = 0 := by simp [aux_sym_5978]

theorem aux_eq_lem_7813 (ψ : matrixZmodDef_42 p) : complexDef_332 1 ψ = complexDef_595 (aux_sym_5978 fun i => ψ i 0) := by
  funext τ
  unfold complexDef_332 aux_sym_5978
  split_ifs <;> first | rfl | contradiction

theorem aux_eq_lem_774 (ψ : matrixZmodDef_42 p) : auxDef_4245 ψ = auxDef_9423 (aux_sym_5978 fun i => ψ i 0) := by
  simp only [auxDef_4245, auxDef_9423, iff_of_zmod_lem_5]

theorem aux_eq_lem_16532 (l : aux_sym_5109 p) : complexDef_595 l = complexDef_332 1 (auxDef_5417 l) := by
  rw [aux_eq_lem_7813, aux_eq_lem_11600, aux_eq_lem_7797]

theorem aux_eq_lem_12320 (g : SL(2, ℤ)) (l : aux_sym_5109 p) (τ : ℍ) : complexDef_441 (auxDef_6317 (aux_sym_27 p g.1) l) (g • τ) = complexDef_441 l τ := by
  have h := zmod_complex_eq_zero_of_det_lem (ψ := auxDef_5417 l) (by rw [det_eq_lem_64]; exact one_ne_zero) g τ
  have e : (fun i => (aux_sym_27 p g.1 * auxDef_5417 l) i 0) = aux_sym_27 p g.1 *ᵥ zmodDef_139 l := by
    rw [← aux_eq_lem_11600]; rfl
  have e1 : (aux_sym_27 p g.1 * auxDef_5417 l) 1 0 = 0 ↔ auxDef_6317 (aux_sym_27 p g.1) l = none := by
    rw [auxDef_6317, iff_of_zmod_lem_5, ← e]
  have e2 : auxDef_5417 l 1 0 = 0 ↔ l = none := by cases l <;> simp [auxDef_5417]
  rw [aux_eq_lem_7813, aux_eq_lem_7813, e, aux_eq_lem_11600, aux_eq_lem_7797] at h
  simp only [e1, e2] at h
  exact h

omit [Fact p.Prime] in
theorem aux_ne_zero_lem_466 (l : aux_sym_5109 p) (τ : ℍ) : complexDef_595 l τ ≠ 0 := by
  cases l <;> exact ModularForm.discriminant_ne_zero _

theorem aux_ne_zero_lem_357 (l : aux_sym_5109 p) (τ : ℍ) : complexDef_441 l τ ≠ 0 :=
  div_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (aux_ne_zero_lem_466 l τ))
    (ModularForm.discriminant_ne_zero τ)

theorem aux_lem_9217 (l : aux_sym_5109 p) : MDiff (complexDef_595 l) := aux_eq_lem_16532 l ▸ aux_lem_18378 1 _

theorem power_series_ring_hom_ne_zero_lem_3 :
    ∃ V : aux_sym_5109 p → PowerSeries (aux_sym_540 p),
      (∀ l, IsUnit (PowerSeries.constantCoeff (V l)) ∧ ∀ τ : ℍ,
        HasSum (fun n => ((PowerSeries.coeff n (V l) : aux_sym_540 p) : ℂ) * qParam p τ ^ n)
          (qParam p τ ^ ((p : ℤ) - auxDef_9423 l) * complexDef_595 l τ / ModularForm.discriminant τ)) ∧
      ∀ (σ : aux_sym_540 p ≃+* aux_sym_540 p) (s : ZMod p), s ≠ 0 →
        σ (subringZmodPrimeDef p) = subringZmodPrimeDef p ^ s.val → ∀ l, PowerSeries.map σ.toRingHom (V l) = V (l.map (s * ·)) := by
  obtain ⟨V, h1, h2⟩ := power_series_det_ne_zero_lem (p := p)
  have d : ∀ l : aux_sym_5109 p, (auxDef_5417 l).det ≠ 0 := fun l => by rw [det_eq_lem_64]; exact one_ne_zero
  have k : ∀ l (τ : ℍ), HasSum (fun n => ((PowerSeries.coeff n (V (auxDef_5417 l) 1) : aux_sym_540 p) : ℂ) * qParam p τ ^ n)
      (qParam p τ ^ ((p : ℤ) - auxDef_9423 l) * complexDef_595 l τ / ModularForm.discriminant τ) := fun l τ => by
    have := (h1 _ (d l) 1).2 τ
    rwa [aux_eq_lem_7813, aux_eq_lem_774, aux_eq_lem_11600, aux_eq_lem_7797] at this
  refine ⟨fun l => V (auxDef_5417 l) 1, fun l => ⟨(h1 _ (d l) 1).1, k l⟩, fun σ s hs hσ l => ?_⟩
  rw [h2 σ s hs hσ _ (d l)]
  have e : (aux_sym_5978 fun i => (!![1, 0; 0, s⁻¹] * auxDef_5417 l * !![1, 0; 0, s] : matrixZmodDef_42 p) i 0) = l.map (s * ·) := by
    cases l <;> simp [aux_sym_5978, auxDef_5417, hs, mul_comm]
  have d' : (!![1, 0; 0, s⁻¹] * auxDef_5417 l * !![1, 0; 0, s] : matrixZmodDef_42 p).det ≠ 0 := by
    rw [det_mul, det_mul, det_eq_lem_64]
    simp [det_fin_two_of, hs]
  ext n
  refine sub_eq_zero.1 (aux_eq_zero_lem_1825 (h := p) (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
    (d := fun n => ((PowerSeries.coeff n (V (!![1, 0; 0, s⁻¹] * auxDef_5417 l * !![1, 0; 0, s]) 1) : aux_sym_540 p) : ℂ) -
      ((PowerSeries.coeff n (V (auxDef_5417 (l.map (s * ·))) 1) : aux_sym_540 p) : ℂ)) (fun τ => ?_) n)
  have := ((h1 _ d' 1).2 τ).sub (k (l.map (s * ·)) τ)
  rw [aux_eq_lem_7813, aux_eq_lem_774, e, sub_self] at this
  simpa only [sub_mul] using this

theorem zmod_complex_lem_7 (e : ℕ × ZMod p → ℤ) (w : aux_sym_5109 p → ℤ) (c₀ : ℤ) (hw : ∀ l, (p : ℤ) ∣ w l)
    (he : ∀ x, e x = if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then c₀ else w (aux_sym_5978 ![x.2, -((x.1 : ZMod p) + 1)])) (τ : ℍ) :
    Complex.exp (24 * ∑' x : ℕ × ZMod p, (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))) =
      (∏ l, (complexDef_595 l τ / qParam p τ ^ auxDef_9423 l) ^ w l) *
        (ModularForm.discriminant τ / qParam p τ ^ p) ^ (c₀ - ∑ l, w l) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hT : ‖qParam p (τ : ℂ)‖ < 1 := norm_qParam_lt_one hp0 τ.2
  have aux_sym_4786 : qParam p (τ : ℂ) ≠ 0 := qParam_ne_zero _
  have hΔ : ModularForm.discriminant τ = qParam p (τ : ℂ) ^ p *
      (∏' n : ℕ, (1 - (qParam p (τ : ℂ) ^ p) ^ (n + 1))) ^ 24 := by
    rw [prod_eq_lem_63, aux_sym_7497 (p := p)]
  have aux_sym_6739 : 0 < ((p : ℂ) * τ).im := by simpa using mul_pos hp0 τ.im_pos
  have h_step_48710 : ∀ κ : ZMod p, 0 < (((τ : ℂ) + (κ.val : ℂ)) / p).im := fun κ => by
    rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos τ.2 hp0
  rw [(div_eq_iff (pow_ne_zero p aux_sym_4786)).2 (hΔ.trans (mul_comm _ _)), Fintype.prod_option, Fintype.sum_option]
  simp only [complexDef_595, auxDef_9423, ↓reduceIte, reduceCtorEq, prod_of_complex_lem aux_sym_6739, prod_of_complex_lem (h_step_48710 _),
    complex_eq_lem_36, zmod_complex_eq_lem_3, pow_one]
  generalize qParam p (τ : ℂ) = T at hT aux_sym_4786
  have hw1 : ∀ κ : ZMod p, ‖ZMod.stdAddChar κ * T‖ < 1 := fun κ => by
    rw [norm_mul, ZMod.stdAddChar_apply]
    simpa using hT
  have hw' : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT (Fact.out : p.Prime).ne_zero
  obtain ⟨S, hS, h_step_35560⟩ := zmod_complex_eq_zero_of_norm_lem_2 (p := p) hT
  have hs : HasSum (fun x : ℕ × ZMod p => (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (w none * S + ∑ κ : ZMod p, w (some κ) * ∑' n : ℕ, Complex.log (1 - (ZMod.stdAddChar κ * T) ^ (n + 1)) +
        (c₀ - (w none + ∑ κ, w (some κ)) : ℤ) * ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) := by
    convert ((hS.mul_left (w none : ℂ)).add (hasSum_sum (s := Finset.univ) fun κ _ =>
      (complex_sum_lem_22 hT κ).mul_left (w (some κ) : ℂ))).add
      ((AuxNs3019.zmod_complex_eq_zero_of_norm_lem (p := p) hT).mul_left ((c₀ - (w none + ∑ κ, w (some κ)) : ℤ) : ℂ)) using 1
    funext x
    simp only [← mul_assoc, ← Finset.sum_mul, ← add_mul]
    congr 1
    rw [he x]
    generalize (x.1 : ZMod p) + 1 = a
    generalize x.2 = b
    by_cases ha : a = 0
    · by_cases hb : b = 0 <;> simp [ha, hb, aux_sym_5978]
    · have : ∀ κ, b = a * κ ↔ b / a = κ := fun κ => by rw [div_eq_iff ha, mul_comm]
      simp [ha, aux_sym_5978, this]
  have hz : ∀ κ : ZMod p, (ZMod.stdAddChar κ : ℂ) ^ w (some κ) = 1 := fun κ => by
    obtain ⟨k, hk⟩ := hw (some κ)
    rw [hk, _root_.zpow_mul, zpow_natCast, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul, AddChar.map_zero_eq_one, _root_.one_zpow]
  have h_step_43846 : ∀ (k : ℤ) (z : ℂ), Complex.exp (24 * (k * z)) = (Complex.exp z ^ 24) ^ k := fun k z => by
    rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [hs.tsum_eq, mul_add, mul_add, Finset.mul_sum, Complex.exp_add, Complex.exp_add, Complex.exp_sum, h_step_43846, h_step_43846, h_step_35560,
    complex_exp_eq_of_norm_lem hw', mul_div_cancel_left₀ _ (pow_ne_zero _ aux_sym_4786)]
  congr 2
  refine Finset.prod_congr rfl fun κ _ => ?_
  rw [h_step_43846, complex_exp_eq_of_norm_lem (hw1 κ), mul_right_comm, mul_div_cancel_right₀ _ aux_sym_4786, mul_zpow, hz, one_mul]

end AuxNs3512.E
