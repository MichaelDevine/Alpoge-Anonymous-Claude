import Proofs.MvPolynomial.MvpolyComplexDerivEq
import Proofs.MvPolynomial.MvpolyComplexFinset

namespace AuxNs2315

variable {σ : Type} [Fintype σ] {H : Set (σ → ℂ)} {A B : ℕ} {F G : (σ → ℂ) → ℂ} {z : ℂ}

theorem AuxNs5558.mono (h : AuxNs5558 H A F) (hAB : A ≤ B) : AuxNs5558 H B F := by
  obtain ⟨a, ha, hc⟩ := h
  exact ⟨a, ha, fun d => (hc d).mono (Nat.pow_le_pow_right (by omega) hAB)⟩

theorem AuxNs5558.congr (h : AuxNs5558 H A F) (hFG : ∀ ξ ∈ H, F ξ = G ξ) : AuxNs5558 H A G := by
  obtain ⟨a, ha, hc⟩ := h
  exact ⟨a, fun ξ hξ => hFG ξ hξ ▸ ha ξ hξ, hc⟩

theorem AuxNs5558.const (h : IsOfFinOrder z) : AuxNs5558 H 0 fun _ => z := by
  classical
  refine ⟨MvPowerSeries.C z, AuxNs6518.const z, fun d => ?_⟩
  rw [pow_zero, MvPowerSeries.coeff_C]
  split_ifs
  · exact AuxNs4501.aux_lem_8850 h
  · exact AuxNs4501.aux_sym_256

theorem AuxNs5558.aux_lem_195 (hz : IsOfFinOrder z) (h : AuxNs5558 H A F) : AuxNs5558 H A fun ξ => z * F ξ := by
  obtain ⟨a, ha, hc⟩ := h
  refine ⟨MvPowerSeries.C z * a, (AuxNs6518.const z).mul ha, fun d => ?_⟩
  rw [MvPowerSeries.coeff_C_mul]
  simpa only [one_mul] using (AuxNs4501.aux_lem_8850 hz).mul (hc d)

theorem AuxNs5558.aux_sym_191 (h : AuxNs5558 H A F) : AuxNs5558 H A fun ξ => -F ξ := by
  have hz : IsOfFinOrder (-1 : ℂ) := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩
  exact (h.aux_lem_195 hz).congr fun ξ _ => neg_one_mul (F ξ)

theorem AuxNs5558.mul (hF : AuxNs5558 H A F) (hG : AuxNs5558 H B G) :
    AuxNs5558 H (A + B + Fintype.card σ) fun ξ => F ξ * G ξ := by
  obtain ⟨a, ha, hca⟩ := hF
  obtain ⟨b, hb, hcb⟩ := hG
  exact ⟨a * b, ha.mul hb, card_coeff_of_complex_lem hca hcb⟩

private theorem card_coeff_mem_of_complex_lem {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ}
    (h : ∀ i ∈ s, AuxNs5558 H A (F i)) :
    ∃ a, AuxNs6518 H a (fun ξ => ∑ i ∈ s, F i ξ) ∧
      ∀ d, AuxNs4501 (s.card * (d.degree + 2) ^ A) (MvPowerSeries.coeff d a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨MvPowerSeries.C 0, by simpa using AuxNs6518.const (H := H) 0, fun d => ?_⟩
    simpa using AuxNs4501.aux_sym_256
  | insert i s hi ih =>
    obtain ⟨a, ha, hca⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨b, hb, hcb⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨a + b, by simpa only [Finset.sum_insert hi] using ha.add hb, fun d => ?_⟩
    rw [map_add, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (hca d).add (hcb d)

theorem AuxNs5558.aux_sym_39 {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s, AuxNs5558 H A (F i)) :
    AuxNs5558 H (A + s.card) fun ξ => ∑ i ∈ s, F i ξ := by
  obtain ⟨a, ha, hc⟩ := card_coeff_mem_of_complex_lem h
  refine ⟨a, ha, fun d => (hc d).mono ?_⟩
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega)).le

theorem AuxNs5558.aux_decl_100 {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s, AuxNs5558 H A (F i)) :
    AuxNs5558 H (s.card * (A + Fintype.card σ)) fun ξ => ∏ i ∈ s, F i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AuxNs5558.const (H := H) (IsOfFinOrder.one (G := ℂ))
  | insert i s hi ih =>
    have hm := (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine (hm.mono (le_of_eq ?_)).congr fun ξ _ => by rw [Finset.prod_insert hi]
    rw [Finset.card_insert_of_notMem hi]
    ring

theorem AuxNs5558.pow (h : AuxNs5558 H A F) (k : ℕ) :
    AuxNs5558 H (k * (A + Fintype.card σ)) fun ξ => F ξ ^ k := by
  simpa using AuxNs5558.aux_decl_100 (s := Finset.range k) (F := fun _ => F) fun _ _ => h

theorem AuxNs5558.det {ι : Type} [Fintype ι] [DecidableEq ι] {F : (σ → ℂ) → Matrix ι ι ℂ}
    (h : ∀ i j, AuxNs5558 H A fun ξ => F ξ i j) :
    AuxNs5558 H (Fintype.card ι * (A + Fintype.card σ) + (Fintype.card ι).factorial) fun ξ => (F ξ).det := by
  have h_step_12338 : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm ι)),
      AuxNs5558 H (Fintype.card ι * (A + Fintype.card σ)) fun ξ => Equiv.Perm.sign p • ∏ i, F ξ (p i) i := by
    intro p _
    have hp := AuxNs5558.aux_decl_100 (s := Finset.univ) (F := fun i ξ => F ξ (p i) i) fun i _ => h (p i) i
    rw [Finset.card_univ] at hp
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e
    · exact hp.congr fun ξ _ => by rw [e, one_smul]
    · exact hp.aux_sym_191.congr fun ξ _ => by rw [e, Units.neg_smul, one_smul]
  have hs := AuxNs5558.aux_sym_39 h_step_12338
  rw [Finset.card_univ, Fintype.card_perm] at hs
  exact hs.congr fun ξ _ => (Matrix.det_apply (F ξ)).symm

end AuxNs2315
