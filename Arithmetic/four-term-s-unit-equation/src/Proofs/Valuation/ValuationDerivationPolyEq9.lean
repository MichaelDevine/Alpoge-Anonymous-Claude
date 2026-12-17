import Proofs.Scheme.SchemeDerivationAlgHom
import Proofs.Scheme.SchemeValuationDerivationEq

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

namespace ValuationDerivationNs5
variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem coeff_eq_of_valuation_poly_lem (w : Valuation F Γ) (P : Polynomial K) (S : Finset ℕ) (hS : ∀ n ∉ S, P.coeff n = 0) :
    P.support.sup (fun n => w (ι (P.coeff n))) = S.sup (fun n => w (ι (P.coeff n))) := by
  apply le_antisymm
  · refine Finset.sup_le fun n hn => Finset.le_sup (f := fun n => w (ι (P.coeff n))) ?_
    by_contra h
    exact (Polynomial.mem_support_iff.1 hn) (hS n h)
  · refine Finset.sup_le fun n _ => ?_
    by_cases h : P.coeff n = 0
    · simp [h]
    · exact Finset.le_sup (f := fun n => w (ι (P.coeff n))) (Polynomial.mem_support_iff.2 h)

theorem aux_sym_4488 {t : F} {w : Valuation F Γ} (hw : w ∈ AuxNs417 K t) : w t = 1 := by
  have := hw.2 Polynomial.X
  simpa using this

theorem aux_subset_lem_182 (t : F) : AuxNs417 K t ⊆ AuxNs417 K t⁻¹ := by
  intro w hw
  refine ⟨hw.1, fun P => ?_⟩
  have ht := aux_sym_4488 hw
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  letI := invertibleOfNonzero (inv_ne_zero t0)
  have e := Polynomial.eval₂_reverse_mul_pow (algebraMap K F) t⁻¹ P
  rw [invOf_eq_inv, inv_inv] at e
  rw [Polynomial.aeval_def, ← e, map_mul, map_pow, map_inv₀, ht, inv_one, one_pow, mul_one,
    ← Polynomial.aeval_def, hw.2 P.reverse]
  have hd : ∀ n ∉ Finset.range (P.natDegree + 1), P.coeff n = 0 := fun n hn =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hn; omega)
  have hr : ∀ n ∉ Finset.range (P.natDegree + 1), P.reverse.coeff n = 0 := fun n hn => by
    simp at hn
    rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_eq_of_valuation_poly_lem w _ _ hr, coeff_eq_of_valuation_poly_lem w _ _ hd]
  apply le_antisymm
  · refine Finset.sup_le fun n hn => ?_
    have hn' : n ≤ P.natDegree := by simp at hn; omega
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le hn']
    exact Finset.le_sup (f := fun n => w (ι (P.coeff n))) (Finset.mem_range.2 (by omega))
  · refine Finset.sup_le fun n hn => ?_
    have hn' : n ≤ P.natDegree := by simp at hn; omega
    have : P.coeff n = P.reverse.coeff (P.natDegree - n) := by
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hn']
    rw [this]
    exact Finset.le_sup (f := fun n => w (ι (P.reverse.coeff n))) (Finset.mem_range.2 (by omega))

theorem aux_eq_lem_16311 (t : F) : AuxNs417 K t⁻¹ = AuxNs417 K t :=
  Set.Subset.antisymm (by simpa using aux_subset_lem_182 (K := K) t⁻¹) (aux_subset_lem_182 t)

theorem aux_sym_1135 {t : F} {w : Valuation F Γ} (hw : w ∈ AuxNs417 K t) (g : F) (n : ℕ) : w (g / t ^ n) = w g := by
  rw [map_div₀, map_pow, aux_sym_4488 hw, one_pow, div_one]

theorem aux_sym_79 {t g' g : F} (n : ℕ) (e : g' = g / t ^ n) (r : ℝ) : Le K t⁻¹ g' r ↔ Le K t g r := by
  unfold Le
  rw [aux_eq_lem_16311]
  constructor <;> intro H w hw c hc
  · have := H w hw c hc
    rwa [e, aux_sym_1135 hw] at this
  · rw [e, aux_sym_1135 hw]
    exact H w hw c hc

theorem aux_iff_lem_413 {t g' g : F} (n : ℕ) (e : g' = g / t ^ n) (r : ℝ) : AuxStruct24 K t⁻¹ g' r ↔ AuxStruct24 K t g r :=
  exists_congr fun r' => and_congr_right fun _ => aux_sym_79 n e r'

theorem aux_iff_lem_19 {t g : F} {r : ℝ} : Le K t (-g) r ↔ Le K t g r := by
  unfold Le
  simp only [Valuation.map_neg]

def aux_sym_178 : Fin 4 → Fin 4 := ![2, 3, 0, 1]
theorem aux_lem_14050 : aux_sym_178 0 = 2 := rfl
theorem aux_sym_1584 : aux_sym_178 1 = 3 := rfl
theorem aux_eq_zero_lem_1559 : aux_sym_178 2 = 0 := rfl
theorem aux_eq_lem_9190 : aux_sym_178 3 = 1 := rfl
theorem aux_lem_14509 : ∀ i j : Fin 4, i ≠ j → aux_sym_178 i ≠ aux_sym_178 j := by decide

def auxDef_2058 (a : Fin 4 → F) : Fin 4 → F := fun k => a (aux_sym_178 k) / a 1

theorem eq_of_derivation_lem_481 (D : Derivation K F F) (b : Fin 4 → F) {s : F} (hs : s ≠ 0) (i j : Fin 4) :
    aux_sym_68 D (fun k => b k / s) i j = aux_sym_68 D b i j / s ^ 2 := by
  have hd : ∀ x, D (x / s) = (D x - x / s * D s) / s := fun x => by
    have e : D x = D (x / s * s) := by rw [div_mul_cancel₀ x hs]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e
    rw [eq_div_iff hs]
    linear_combination -e
  simp only [aux_sym_68, hd]
  field_simp
  ring

section
variable [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem aux_eq_lem_6389 (hs : AuxStruct10 D a la) : auxDef_2058 a 1 = (a 1)⁻¹ := by
  simp only [auxDef_2058, aux_sym_1584, hs.one, one_div]

theorem aux_eq_lem_15761 (i : Fin 4) : auxDef_2058 a i = a (aux_sym_178 i) / a 1 ^ 1 := by rw [pow_one]; rfl

theorem aux_eq_lem_6308 (hs : AuxStruct10 D a la) (i j : Fin 4) :
    aux_sym_9366 D (auxDef_2058 a) (-la) i j = -aux_sym_9366 D a la (aux_sym_178 i) (aux_sym_178 j) / a 1 ^ 2 := by
  simp only [aux_sym_9366]
  rw [show auxDef_2058 a = (fun k => a (aux_sym_178 k) / a 1) from rfl, eq_of_derivation_lem_481 D _ (hs.aux_sym_3958.ne 1)]
  show aux_sym_68 D a (aux_sym_178 j) (aux_sym_178 i) / a 1 ^ 2 / ι (-la) = -(aux_sym_68 D a (aux_sym_178 j) (aux_sym_178 i) / ι la) / a 1 ^ 2
  rw [map_neg, div_neg]
  ring

theorem aux_lem_31018 (hs : AuxStruct10 D a la) : AuxStruct10 D (auxDef_2058 a) (-la) := by
  have a1 := hs.aux_sym_3958.ne 1
  have aux_sym_8291 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by simpa [hs.one] using hs.aux_sym_3958.eq
  have h_step_21241 : ∀ x : F, (x / a 1) ^ 8 = x ^ 8 * (a 1 ^ 8)⁻¹ := fun x => by rw [div_pow, div_eq_mul_inv]
  refine ⟨hs.flow, hs.aux_sym_5632, ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, neg_ne_zero.2 hs.ne, ?_, ?_⟩
  · simp only [auxDef_2058, aux_lem_14050, aux_sym_1584, aux_eq_zero_lem_1559, aux_eq_lem_9190, hs.one, h_step_21241]
    linear_combination (-(a 1 ^ 8)⁻¹) * aux_sym_8291
  · intro i
    exact div_ne_zero (hs.aux_sym_3958.ne _) a1
  · intro h
    simp only [auxDef_2058, aux_lem_14050, aux_sym_1584, hs.one, h_step_21241] at h
    have h' := mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 8 a1)) h
    exact hs.aux_sym_3958.off.1 (by linear_combination aux_sym_8291 + h')
  · intro h
    simp only [auxDef_2058, aux_lem_14050, aux_eq_zero_lem_1559, h_step_21241] at h
    exact hs.aux_sym_3958.off.2.1 (mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 8 a1)) h).symm
  · intro h
    simp only [auxDef_2058, aux_lem_14050, aux_eq_lem_9190, h_step_21241, ← add_mul] at h
    have h' := (mul_eq_zero.1 h).resolve_right (inv_ne_zero (pow_ne_zero 8 a1))
    apply hs.aux_sym_3958.off.2.2
    rw [hs.one]
    linear_combination aux_sym_8291 + h'
  · intro i j hij
    rw [show auxDef_2058 a = (fun k => a (aux_sym_178 k) / a 1) from rfl, eq_of_derivation_lem_481 D _ a1]
    exact div_ne_zero (hs.aux_sym_3958.aux_sym_8187 _ _ (aux_lem_14509 i j hij)) (pow_ne_zero 2 a1)
  · intro u hu i j hij
    have hm : ∀ k, u (auxDef_2058 a k) = u (a (aux_sym_178 k)) * (u (a 1))⁻¹ := fun k => by
      rw [show auxDef_2058 a k = a (aux_sym_178 k) / a 1 from rfl, map_div₀, div_eq_mul_inv]
    have H := hs.aux_sym_8767 u hu (aux_sym_178 i) (aux_sym_178 j) (aux_lem_14509 i j hij)
    unfold AuxNs3564.aux_sym_4 at H ⊢
    simp only [hm]
    refine le_antisymm (max_le (Finset.le_sup (f := fun k => u (a (aux_sym_178 k)) * (u (a 1))⁻¹) (Finset.mem_univ i))
      (Finset.le_sup (f := fun k => u (a (aux_sym_178 k)) * (u (a 1))⁻¹) (Finset.mem_univ j))) (Finset.sup_le fun k _ => ?_)
    have hk : u (a (aux_sym_178 k)) ≤ max (u (a (aux_sym_178 i))) (u (a (aux_sym_178 j))) :=
      (Finset.le_sup (f := fun k => u (a k)) (Finset.mem_univ (aux_sym_178 k))).trans_eq H.symm
    rcases le_max_iff.1 hk with h | h
    · exact le_max_of_le_left (mul_le_mul_left h _)
    · exact le_max_of_le_right (mul_le_mul_left h _)
  · simp only [auxDef_2058, aux_eq_lem_9190]
    exact div_self a1
  · intro i j
    rw [aux_eq_lem_6389 hs]
    refine ⟨(aux_sym_79 1 (aux_eq_lem_15761 i) 1).2 (hs.le (aux_sym_178 i) (aux_sym_178 j)).1, ?_⟩
    rw [aux_sym_79 2 (aux_eq_lem_6308 hs i j) 1, aux_iff_lem_19]
    exact (hs.le _ _).2
  · rw [aux_eq_lem_6389 hs, aux_iff_lem_413 2 (g := aux_sym_9366 D a la 0 2 - a 0 * a 2) ?_ 1]
    · exact hs.speed
    · rw [aux_eq_lem_6308 hs]
      simp only [auxDef_2058, aux_lem_14050, aux_eq_zero_lem_1559, aux_sym_9366, aux_sym_68]
      ring

theorem aux_sym_5855 (hs : AuxStruct10 D a la) : Transcendental K (a 1) := by
  intro h
  obtain ⟨c, hc⟩ := hs.aux_sym_5632.2 _ h
  apply hs.aux_sym_3958.aux_sym_8187 1 3 (by decide)
  simp [aux_sym_68, hs.one, ← hc]

theorem of_norm_lem (hSp : AuxNs389) (h_step_34015 : auxDef_265) (h2 : ‖(2 : K)‖ = 1 / 2) (hwi : aux_sym_4585 D) (hs : AuxStruct10 D a la) :
    AuxNs1374 D a la :=
  ⟨hs, hSp K F D a la h2 hs.aux_sym_5632 (aux_sym_5855 hs), h_step_34015 K F D a la h2 hwi hs⟩

theorem aux_eq_lem_2862 (hs : AuxStruct10 D a la) : aux_sym_2891 (auxDef_2058 a) = auxDef_11174 a / a 1 ^ 1 := by
  have a1 := hs.aux_sym_3958.ne 1
  simp only [aux_sym_2891, auxDef_11174, auxDef_2058, aux_eq_zero_lem_1559]
  field_simp <;> ring

theorem aux_eq_lem_9548 (hs : AuxStruct10 D a la) : auxDef_11174 (auxDef_2058 a) = aux_sym_2891 a / a 1 ^ 1 := by
  simp only [aux_sym_2891, auxDef_11174, auxDef_2058, aux_lem_14050, aux_sym_1584, hs.one]
  ring

theorem aux_iff_lem_1985 (hs : AuxStruct10 D a la) : aux_decl_607 K (auxDef_2058 a) ↔ aux_decl_607 K a := by
  unfold aux_decl_607
  rw [aux_eq_lem_6389 hs, aux_sym_79 1 (aux_eq_lem_2862 hs), aux_sym_79 1 (aux_eq_lem_9548 hs)]
  exact and_comm

theorem aux_iff_lem_247 (hs : AuxStruct10 D a la) : AuxNs385 K (auxDef_2058 a) ↔ AuxNs385 K a := by
  unfold AuxNs385
  rw [aux_eq_lem_6389 hs, aux_iff_lem_413 1 (aux_eq_lem_2862 hs), aux_iff_lem_413 1 (aux_eq_lem_9548 hs)]
  exact and_comm

theorem aux_iff_lem_601 (hs : AuxStruct10 D a la) (v : K) : AuxNs5559 K (auxDef_2058 a) v ↔ AuxNs5559 K a v := by
  have a1 := hs.aux_sym_3958.ne 1
  have e1 : aux_sym_2891 (auxDef_2058 a) - ι v * (1 + (a 1)⁻¹) = (auxDef_11174 a - ι v * (1 + a 1)) / a 1 ^ 1 := by
    simp only [aux_sym_2891, auxDef_11174, auxDef_2058, aux_eq_zero_lem_1559]
    field_simp <;> ring
  have e2 : auxDef_11174 (auxDef_2058 a) - ι v * (1 + (a 1)⁻¹) = (aux_sym_2891 a - ι v * (1 + a 1)) / a 1 ^ 1 := by
    simp only [aux_sym_2891, auxDef_11174, auxDef_2058, aux_lem_14050, aux_sym_1584, hs.one]
    field_simp <;> ring
  unfold AuxNs5559
  rw [aux_eq_lem_6389 hs, aux_iff_lem_413 1 e1, aux_iff_lem_413 1 e2]
  exact and_comm

theorem aux_iff_lem_438 (hs : AuxStruct10 D a la) : AuxNs4317 K (auxDef_2058 a) ↔ AuxNs4317 K a := by
  unfold AuxNs4317
  simp only [aux_iff_lem_601 hs]

theorem aux_lem_23603 (hs : AuxStruct10 D a la) {r : ℝ} (h : aux_sym_5642 K (auxDef_2058 a 1) (auxDef_2058 a 0) (auxDef_2058 a 1) (auxDef_2058 a 2) r) :
    aux_sym_5642 K (a 1) (a 2) 1 (a 0 * a 1) r := by
  have a1 := hs.aux_sym_3958.ne 1
  obtain ⟨k, c, hk, hc, h⟩ := h
  refine ⟨k, c, hk, hc, ?_⟩
  rw [aux_eq_lem_6389 hs] at h
  refine (aux_sym_79 2 ?_ r).1 h
  simp only [auxDef_2058, aux_lem_14050, aux_eq_zero_lem_1559]
  field_simp <;> ring

theorem of_norm_lem_10 (h2 : ‖(2 : K)‖ = 1 / 2) (hR : AuxNs1374 D a la) : AuxNs4317 K a → ¬ aux_decl_607 K a := by
  rintro ⟨v, aux_sym_6589, -, ⟨r', hr', hle⟩, -⟩ ⟨hd, -⟩
  haveI := hR.aux_sym_8914
  obtain ⟨Φ, -⟩ := hR.aux_sym_288 ∅ Set.finite_empty
  have hw := Φ.aux_sym_3533 Φ.root
  have hl : aux_sym_326 (1 / 4) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  obtain ⟨c, hc1, aux_sym_514⟩ := aux_lem_33421 h2 (max_lt (hr'.trans_eq aux_sym_6589) hl)
  have e1 := hle _ hw c ((le_max_left _ _).trans hc1)
  have e2 := hd _ hw c ((le_max_right _ _).trans hc1)
  have h1 : (Φ.S Φ.root).aux_sym_6643 (ι (1 : K)) = 1 := by simp
  have aux_sym_1733 : (Φ.S Φ.root).aux_sym_6643 (ι c) < 1 := by
    refine lt_of_not_ge fun h => ?_
    have := (hw.1 1 c).1 (by rw [h1]; exact h)
    rw [norm_one] at this
    linarith
  have aux_sym_5312 : (Φ.S Φ.root).aux_sym_6643 (ι v) = 1 := by
    rw [← h1]
    exact le_antisymm ((hw.1 v 1).2 (by rw [aux_sym_6589, norm_one])) ((hw.1 1 v).2 (by rw [aux_sym_6589, norm_one]))
  have wl : 1 ≤ (Φ.S Φ.root).aux_sym_6643 (1 + a 1) := by
    have := Φ.aux_sym_3399 Φ.root (-1)
    rwa [map_neg, map_one, sub_neg_eq_add, add_comm] at this
  have := Valuation.map_sub_le _ e2 e1
  rw [sub_sub_cancel, map_mul, aux_sym_5312, one_mul] at this
  exact absurd (wl.trans this) (not_le.2 aux_sym_1733)
end

theorem aux_decl_21 [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] {D : Derivation K F F} {a : Fin 4 → F} {la : K}
    (hSp : AuxNs389) (h_step_34015 : auxDef_265) (h_step_17529 : One) (aux_sym_2643 : AuxNs21) (h_step_22452 : AuxNs258)
    (h_step_9969 : AuxNs6656) (h_step_8352 : AuxNs403) (h_step_19127 : AuxNs2194) (h2 : ‖(2 : K)‖ = 1 / 2) (hwi : aux_sym_4585 D)
    (hs : AuxStruct10 D a la) (hg : AuxNs4317 K a ∨ AuxNs385 K a ∧ AuxNs3832 K a) : auxDef_8992 (aux_sym_10853 a) := by
  have hR := of_norm_lem hSp h_step_34015 h2 hwi hs
  have h_step_51115 := of_norm_lem hSp h_step_34015 h2 hwi (aux_lem_31018 hs)
  have hnd : ¬ aux_decl_607 K a := by
    rcases hg with g | ⟨-, f⟩
    · exact of_norm_lem_10 h2 hR g
    · exact h_step_22452 K F D a la h2 hR f
  have hgd : AuxNs4317 K a ∨ AuxNs385 K a := hg.imp id And.left
  have hF := h_step_17529 K F D a la h2 hR hgd hnd
  obtain ⟨hC, hQ⟩ := aux_sym_2643 K F D a la h2 hR hF
  have h_step_6425 := h_step_17529 K F D (auxDef_2058 a) (-la) h2 h_step_51115 (by rwa [aux_iff_lem_438 hs, aux_iff_lem_247 hs]) (by rwa [aux_iff_lem_1985 hs])
  obtain ⟨-, h_step_30683⟩ := aux_sym_2643 K F D (auxDef_2058 a) (-la) h2 h_step_51115 h_step_6425
  have hN : aux_sym_7087 K a (aux_sym_326 (1 / 2)) := ⟨hQ, aux_lem_23603 hs h_step_30683⟩
  obtain ⟨r, hr, aux_sym_3331⟩ := h_step_9969 K F D a la h2 hR hC hN
  exact h_step_19127 K F D a la h2 hR hC (h_step_8352 K F D a la h2 hR hC r hr aux_sym_3331)

theorem aux_lem_10131 {R : Type} [Field R] {u v : Fin 4 → R} (τ : Equiv.Perm (Fin 4)) (μ : R) (hμ : μ ≠ 0)
    (h : ∀ k, u k = μ ^ 8 * v (τ k)) : auxDef_8992 u → auxDef_8992 v := by
  rintro ⟨σ, α, A, B, C, E, hα, h0, h1, h2, h3, e1, e2⟩
  have aux_sym_9427 : μ ^ 8 ≠ 0 := pow_ne_zero 8 hμ
  refine ⟨σ.trans τ, α, A / μ, B / μ, C / μ, E / μ, hα, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, h0, h, Equiv.trans_apply, mul_div_cancel_left₀ _ aux_sym_9427]
  · rw [div_pow, h1, h, Equiv.trans_apply, mul_div_cancel_left₀ _ aux_sym_9427]
  · rw [div_pow, h2, h, Equiv.trans_apply, neg_div, mul_div_cancel_left₀ _ aux_sym_9427]
  · rw [div_pow, h3, h, Equiv.trans_apply, neg_div, mul_div_cancel_left₀ _ aux_sym_9427]
  · calc (A / μ) ^ 2 + (B / μ) ^ 2 = (A ^ 2 + B ^ 2) / μ ^ 2 := by ring
      _ = α * (C / μ) * (E / μ) := by rw [e1]; ring
  · calc (C / μ) ^ 2 + (E / μ) ^ 2 = (C ^ 2 + E ^ 2) / μ ^ 2 := by ring
      _ = α * (A / μ) * (B / μ) := by rw [e2]; ring

theorem aux_decl_16 {D : Derivation K F F} {ζ : K} (hζ : ζ ^ 8 = -1) {a : Fin 4 → F} (hs : aux_sym_4461.aux_sym_9970 D a) (i : Fin 3) :
    auxDef_8992 (aux_sym_10853 fun j => aux_sym_4461.aux_sym_425 (ι ζ) i a j / aux_sym_4461.aux_sym_425 (ι ζ) i a 3) → auxDef_8992 (aux_sym_10853 a) := by
  have h_step_38197 : (ι ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have z0 : ι ζ ≠ 0 := by
    intro h
    rw [h] at h_step_38197
    norm_num at h_step_38197
  have a0 := hs.ne
  have a1 := hs.ne 1
  have a3 := hs.ne 3
  fin_cases i
  · refine aux_lem_10131 1 (a 3)⁻¹ (inv_ne_zero a3) fun k => ?_
    fin_cases k <;> simp [aux_sym_10853, aux_sym_4461.aux_sym_425, a3] <;> field_simp
  · refine aux_lem_10131 (Equiv.swap 1 2) (a 3)⁻¹ (inv_ne_zero a3) fun k => ?_
    fin_cases k <;> simp [aux_sym_10853, aux_sym_4461.aux_sym_425, a3, Equiv.swap_apply_of_ne_of_ne] <;> field_simp
  · refine aux_lem_10131 (Equiv.swap 1 3) (ι ζ / a 1) (div_ne_zero z0 a1) fun k => ?_
    fin_cases k <;> simp [aux_sym_10853, aux_sym_4461.aux_sym_425, a1, z0, div_pow, mul_pow, h_step_38197, Equiv.swap_apply_of_ne_of_ne] <;>
      field_simp <;> ring
end ValuationDerivationNs5

theorem aux_lem_30505 : auxDef_4625 := by
  intro hSp h_step_34015 hSt h_step_17529 aux_sym_2643 h_step_22452 h_step_9969 h_step_8352 h_step_19127 K F _ _ _ _ _ _ D a _ h2 hfl hcu hwi h_step_2799
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 8)
  obtain ⟨i, la, h⟩ := hSt K F D a ζ h2 hζ hfl hcu hwi h_step_2799
  dsimp only at h
  exact ValuationDerivationNs5.aux_decl_16 hζ h_step_2799 i (ValuationDerivationNs5.aux_decl_21 hSp h_step_34015 h_step_17529 aux_sym_2643 h_step_22452 h_step_9969 h_step_8352 h_step_19127 h2 hwi h.1 h.2)

end aux_sym_5167.AuxNs1900
