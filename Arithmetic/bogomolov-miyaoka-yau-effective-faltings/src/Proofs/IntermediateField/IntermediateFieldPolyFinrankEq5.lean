module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly89

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [aux_sym_6047 k L]

theorem aux_eq_lem_11697 {D : aux_sym_4569 k L} (hD : 2 * (aux_sym_2928 k L : ℤ) - 1 ≤ D.degree) :
    (aux_sym_284 D : ℤ) + aux_sym_2928 k L = D.degree + 1 := by
  obtain ⟨_, W, hW⟩ := linear_map_lem_14 (k := k) (F := L)
  have hc := hW.aux_decl_273
  have h_step_15989 : aux_sym_284 (W - D) = 0 := by
    rw [aux_sym_284, aux_eq_lem_15831 (by rw [map_sub, hc.aux_sym_377.1]; omega), finrank_bot]
  have := hc D
  omega

omit [IsAlgClosed k] [aux_sym_6047 k L] in
theorem AuxNs2323.aux_sym_356 {A : aux_sym_4569 k L} {s : L} {P : aux_sym_360 k L} (h : AuxNs2323 A s P) : s ≠ 0 := by
  rintro rfl
  unfold AuxNs2323 at h
  exact WithZero.exp_ne_zero (h.symm.trans (map_zero _))

omit [IsAlgClosed k] [aux_sym_6047 k L] in
theorem aux_iff_lem_1670 {A : aux_sym_4569 k L} {s : L} (hs : s ≠ 0) {P : aux_sym_360 k L} :
    AuxNs2323 A s P ↔ P.aux_sym_61 s = -A P := by
  rw [AuxNs2323, P.aux_eq_lem_12141 hs, WithZero.exp_inj, neg_eq_iff_eq_neg]

omit [IsAlgClosed k] [aux_sym_6047 k L] in
theorem aux_iff_lem_812 {A : aux_sym_4569 k L} {s : L} (hs : s ∈ aux_sym_2217 A) {P : aux_sym_360 k L} :
    AuxNs2323 A s P ↔ s ∉ aux_sym_2217 (A - aux_sym_283 P) :=
  ⟨of_exp_lem_9, exp_eq_lem_103 hs⟩

omit [IsAlgClosed k] [aux_sym_6047 k L] in
theorem AuxNs2323.mul {A B : aux_sym_4569 k L} {s t : L} {P : aux_sym_360 k L} (h : AuxNs2323 A s P) (h' : AuxNs2323 B t P) :
    AuxNs2323 (A + B) (s * t) P := by
  unfold AuxNs2323 at *
  rw [map_mul, h, h', Finsupp.add_apply, WithZero.exp_add]

omit [IsAlgClosed k] [aux_sym_6047 k L] in
theorem AuxNs2323.pow {A : aux_sym_4569 k L} {s : L} {P : aux_sym_360 k L} (h : AuxNs2323 A s P) (m : ℕ) :
    AuxNs2323 ((m : ℤ) • A) (s ^ m) P := by
  unfold AuxNs2323 at *
  rw [map_pow, h, Finsupp.smul_apply, WithZero.exp_zsmul, zpow_natCast]

theorem finset_card_iff_lem_9 {A : aux_sym_4569 k L} {s : L} (hs : s ∈ aux_sym_2217 A) (h0 : s ≠ 0) :
    ∃ Z : Finset (aux_sym_360 k L), (Z.card : ℤ) ≤ A.degree ∧ ∀ P, P ∈ Z ↔ ¬AuxNs2323 A s P := by
  have hE := Finsupp.le_def.1 ((aux_iff_lem_1617 h0).1 hs)
  refine ⟨(aux_sym_3308 k s + A).support, ?_, fun P => ?_⟩
  · rw [← zero_add A.degree, ← aux_lem_19154 (k := k) s, ← map_add, Finsupp.degree_apply,
      Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have := hE P
    have := Finsupp.mem_support_iff.1 hP
    simp only [Finsupp.coe_zero, Pi.zero_apply] at *
    omega
  · rw [Finsupp.mem_support_iff, aux_iff_lem_1670 h0, Finsupp.add_apply, aux_eq_lem_1001]
    exact not_congr ⟨fun h => by omega, fun h => by omega⟩

theorem linear_map_eq_lem_52 {D D₁ D₂ : aux_sym_4569 k L} {s s' : L} (hs : s ∈ aux_sym_2217 D₁) (hs' : s' ∈ aux_sym_2217 D₂)
    (h0 : s ≠ 0) (h_step_51736 : s' ≠ 0) (h_step_31574 : ∀ P, AuxNs2323 D₁ s P ∨ AuxNs2323 D₂ s' P)
    (hD : 2 * (aux_sym_2928 k L : ℤ) - 1 ≤ (D - D₁ - D₂).degree) :
    aux_sym_2217 D = (aux_sym_2217 (D - D₁)).map (LinearMap.mulLeft k s) ⊔ (aux_sym_2217 (D - D₂)).map (LinearMap.mulLeft k s') := by
  have aux_sym_8921 {E : aux_sym_4569 k L} {t : L} (ht : t ∈ aux_sym_2217 E) (aux_sym_9449 : t ≠ 0) : 0 ≤ E.degree :=
    not_lt.1 fun h => aux_sym_9449 (by simpa [aux_eq_lem_15831 h] using ht)
  have hle {E : aux_sym_4569 k L} {t : L} (ht : t ∈ aux_sym_2217 E) : (aux_sym_2217 (D - E)).map (LinearMap.mulLeft k t) ≤ aux_sym_2217 D :=
    Submodule.map_le_iff_le_comap.2 fun f hf => by
      simpa using aux_mem_lem_1376 ht hf
  have hrank {E : aux_sym_4569 k L} {t : L} (aux_sym_9449 : t ≠ 0) :
      finrank k ((aux_sym_2217 (D - E)).map (LinearMap.mulLeft k t)) = aux_sym_6463.V.aux_sym_284 (D - E) :=
    (Submodule.equivMapOfInjective _ (mul_right_injective₀ aux_sym_9449) _).finrank_eq.symm
  have hinf : (aux_sym_2217 (D - D₁)).map (LinearMap.mulLeft k s) ⊓ (aux_sym_2217 (D - D₂)).map (LinearMap.mulLeft k s') ≤
      (aux_sym_2217 (D - D₁ - D₂)).map (LinearMap.mulLeft k (s * s')) := by
    rintro x ⟨⟨f, hf, rfl⟩, ⟨f', hf', hx⟩⟩
    simp only [LinearMap.mulLeft_apply] at hx ⊢
    have he : f' / s = f / s' := by
      rw [div_eq_div_iff h0 h_step_51736, mul_comm, hx, mul_comm]
    refine ⟨f' / s, exp_iff_lem_10.2 fun P => ?_, by rw [LinearMap.mulLeft_apply, ← hx]; field_simp⟩
    rcases h_step_31574 P with h | h
    · have e : (D - D₁ - D₂) P = (D - D₂) P - D₁ P := by simp only [Finsupp.sub_apply]; ring
      rw [e, WithZero.exp_sub, map_div₀, ← h, div_eq_mul_inv, div_eq_mul_inv]
      gcongr
      exact exp_iff_lem_10.1 hf' P
    · rw [he, Finsupp.sub_apply, WithZero.exp_sub, map_div₀, ← h, div_eq_mul_inv, div_eq_mul_inv]
      gcongr
      exact exp_iff_lem_10.1 hf P
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq ((aux_sym_2217 (D - D₁)).map (LinearMap.mulLeft k s))
    ((aux_sym_2217 (D - D₂)).map (LinearMap.mulLeft k s'))
  have hi := (Submodule.finrank_mono hinf).trans (Submodule.finrank_map_le _ _)
  rw [hrank h0, hrank h_step_51736] at hsup
  have d₁ := aux_sym_8921 hs h0
  have d₂ := aux_sym_8921 hs' h_step_51736
  have e := aux_eq_lem_11697 hD
  simp only [map_sub] at hD
  have e₁ := aux_eq_lem_11697 (D := D - D₁) (by rw [map_sub]; omega)
  have e₂ := aux_eq_lem_11697 (D := D - D₂) (by rw [map_sub]; omega)
  have e₀ := aux_eq_lem_11697 (D := D) (by omega)
  simp only [map_sub] at e e₁ e₂
  refine (Submodule.eq_of_le_of_finrank_le (sup_le (hle hs) (hle hs')) ?_).symm
  change aux_sym_6463.V.aux_sym_284 D ≤ _
  change _ ≤ aux_sym_6463.V.aux_sym_284 _ at hi
  omega

end aux_sym_5167.aux_sym_3096
