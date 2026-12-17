module
public import Proofs.NumberField.NumberFieldMvpolyMatrix23
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656

open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype

private theorem of_mvpoly_ideal_lem_23 {σ : Type} {g g' : ℕ} (h : g ≤ g') {I : Ideal (MvPolynomial σ ℤ)}
    (hI : AuxNs2876.AuxNs5196 g I) : AuxNs2876.AuxNs5196 g' I := by
  obtain ⟨f, hf, h_step_26873⟩ := hI
  refine ⟨fun j => if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < g
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, (aux_lem_31905 σ σ g g' _ 0).1 h (hf _).2⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [aux_sym_388]⟩
  · obtain ⟨a, ha⟩ := h_step_26873 F hF
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
    have hle : Ideal.span (Set.range f) ≤ Ideal.span (Set.range fun j : Fin g' =>
        if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0) := by
      refine Ideal.span_mono ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨j, j.2.trans_le h⟩, ?_⟩
      simp [j.2]
    refine ⟨a, ?_⟩
    have : Nat.factorial g' ^ a • F = ((q ^ a : ℕ) : MvPolynomial σ ℤ) * (Nat.factorial g ^ a • F) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, hq, mul_pow]
      push_cast
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hle ha)

public theorem aux_lem_4468 : auxDef_1746 := by
  classical
  intro G G' hG g M s T R U hL hT hR hU
  have h := hG.1
  obtain ⟨_, _, _, _, -, hι, -⟩ := hT.sized
  have h_step_219 : card (T.cone.θ ⊕ T.cone.η) + card (aux_sym_10374 g M) ≤ s := by
    simpa only [Fintype.card_sum] using hι
  have hΦ : card T.cone.Φ ≤ s := by
    rw [Fintype.card_congr T.aux_sym_3847]
    have := hT.level
    omega
  have hgs : g ≤ s := by
    have := hT.level
    omega
  have hE : card (auxDef_3815 g M) ≤ card (aux_sym_10374 g M) := Fintype.card_subtype_le _
  have hk : T.cone.k₁ ≤ s * s + 3 * s + 3 := by
    rw [T.k₁_eq, auxDef_4242]
    have h1 := Nat.div_le_self (g * (g + 1)) 2
    have h2 : g * (g + 1) ≤ s * s + s := by nlinarith
    linarith
  have h1 : s ≤ G^[2] s := h.aux_sym_582 2 s
  have hsG : s ≤ G' s := hG.le h1 (by norm_num)
  have hsq : (s + 3) * (s + 3) ≤ G' s := hG.le (h.aux_sym_351 (h.aux_le_lem_9459 3 s) (h.aux_le_lem_9459 3 s)) (by norm_num)
  have hss : s + s * s ≤ G' s := hG.le (h.aux_sym_266 (h.up h1 (by norm_num)) (h.aux_sym_351 h1 h1)) (by norm_num)
  have mono : ∀ {σ : Type} {P : MvPolynomial σ ℤ} {t : ℕ}, t ≤ G' s → aux_sym_388 t P → aux_sym_388 (G' s) P :=
    fun {σ} {P} {t} ht hP => (aux_lem_31905 σ σ t (G' s) P 0).1 ht hP
  refine ⟨?_, ⟨fun f => mono hsG (hT.aux_sym_4531.1 f), fun E => mono hsG (hT.aux_sym_4531.2.1 _), fun a e e' c => ?_,
    fun α => mono hsG (hU α).1⟩, ?_, fun y => ?_⟩
  · show card (T.cone.θ ⊕ T.cone.η) + card T.cone.Φ + card (auxDef_3815 g M) + g + T.cone.k₁ ≤ G' s
    nlinarith
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hA, -⟩ :=
      aux_lem_31905 (Option (aux_sym_10374 g M)) (T.cone.θ ⊕ T.cone.η) s s (R (T.aux_sym_7857 a) e e' (T.aux_sym_7857 c)) 0
    obtain ⟨-, -, hX, -⟩ := aux_lem_31905 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) 1 s 0 0
    refine mono hss (hA ((hR (T.aux_sym_7857 a) e e').1 (T.aux_sym_7857 c)).1 _ fun o => ?_)
    cases o with
    | none => exact hT.aux_sym_4531.2.2.2
    | some b => exact (aux_lem_31905 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) 1 s (X (Sum.inl (T.aux_sym_7857.symm b))) 0).1 (by have := hL.1; omega) (hX _)
  · obtain ⟨f, hf, h_step_32556, -⟩ := hT.aux_sym_10633
    exact of_mvpoly_ideal_lem_23 hsG ⟨f, fun j => ⟨(hf j).1, (hf j).2.1⟩, h_step_32556⟩
  · obtain ⟨f, hf, -, hint, -⟩ := hT.aux_sym_10633
    obtain ⟨q, hq, hqb, hmem⟩ := hint y
    refine ⟨q, hq, ⟨hqb.1.trans hsG, fun k => mono hsG (hqb.2 k)⟩, Ideal.span_le.2 ?_ hmem⟩
    rintro _ ⟨j, rfl⟩
    exact (hf j).1

end aux_sym_5167.aux_sym_6953.AuxNs6656
