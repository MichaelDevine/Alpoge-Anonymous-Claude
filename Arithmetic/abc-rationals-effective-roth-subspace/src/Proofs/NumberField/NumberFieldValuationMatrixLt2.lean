import Proofs.Galois.GaloisNumberFieldMvpoly12

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs276
open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem aux_lem_27630 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q)
    :
    0 < aux_sym_8528.aux_sym_5622 w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := by
    have := (w.valuation_lt_one_iff_mem (K := L) (q : 𝓞 L)).2 hw.2
    simpa using this
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  have h2 : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [WithZero.log_lt_iff_lt_exp h0]; simpa using h1
  simp only [aux_sym_8528.aux_sym_5622]
  omega

private theorem aux_le_lem_7267 {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0)
    (hz : z ≠ 0) (h : w.valuation L y ≤ w.valuation L z) : aux_sym_8528.aux_sym_5622 w z ≤
        aux_sym_8528.aux_sym_5622 w y := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [aux_sym_8528.aux_sym_5622, neg_le_neg_iff]
  exact (WithZero.log_le_log hy' hz').2 h

private theorem aux_lem_136 {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    aux_sym_8528.aux_sym_5622 w (y * z) = aux_sym_8528.aux_sym_5622 w y + aux_sym_8528.aux_sym_5622 w z := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [aux_sym_8528.aux_sym_5622, map_mul, WithZero.log_mul hy' hz']
  ring

private theorem prod_of_finset_lem_6 {w : HeightOneSpectrum (𝓞 L)} {ι : Type} (t : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ t, f i ≠ 0) : aux_sym_8528.aux_sym_5622 w (∏ i ∈ t, f i) = ∑ i ∈ t, aux_sym_8528.aux_sym_5622
        w (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [aux_sym_8528.aux_sym_5622]
  | insert a t ha ih =>
    have h_step_12352 : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      aux_lem_136 (hf a (Finset.mem_insert_self a t)) (Finset.prod_ne_zero_iff.2 h_step_12352), ih h_step_12352]

private theorem aux_eq_lem_12452 {w : HeightOneSpectrum (𝓞 L)} (u : ℤˣ) (y : L) :
    aux_sym_8528.aux_sym_5622 w (u • y) = aux_sym_8528.aux_sym_5622 w y := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h, aux_sym_8528.aux_sym_5622, Units.smul_def]

theorem aux_lem_11148 : numberFieldMatrixDetDef_5 := by
  intro L _ _ w q s N β ℓ hw hℓ hN aux_sym_6395
  classical
  have hc : (0 : ℝ) < (aux_sym_8528.aux_sym_5622 w (q : L) : ℝ) := by exact_mod_cast aux_lem_27630 hw
  set t : Equiv.Perm (Fin s) → L := fun σ => Equiv.Perm.sign σ • ∏ i, N (σ i) i with h_step_26333
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image Finset.univ (fun σ => w.valuation L (t σ))
    Finset.univ_nonempty
  have hle : w.valuation L N.det ≤ w.valuation L (t σ) := by
    rw [Matrix.det_apply]
    exact Valuation.map_sum_le _ fun τ _ => hσ τ (Finset.mem_univ τ)
  have ht : t σ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hle
    exact aux_sym_6395 ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))
  have hentry : ∀ i, N (σ i) i ≠ 0 := by
    have aux_sym_8200 : ∏ i, N (σ i) i ≠ 0 := fun h => ht (by simp [h_step_26333, h])
    exact fun i => Finset.prod_ne_zero_iff.1 aux_sym_8200 i (Finset.mem_univ i)
  have h_step_26621 : aux_sym_8528.aux_sym_5622 w (t σ) = ∑ i, aux_sym_8528.aux_sym_5622 w (N (σ i) i) := by
    rw [h_step_26333, aux_eq_lem_12452, prod_of_finset_lem_6 _ _ fun i _ => hentry i]
  have h1 : aux_sym_8528.aux_sym_4704 w q (t σ) ≤ aux_sym_8528.aux_sym_4704 w q N.det := by
    have := aux_le_lem_7267 aux_sym_6395 ht hle
    unfold aux_sym_8528.aux_sym_4704
    gcongr
  have h2 : aux_sym_8528.aux_sym_4704 w q (t σ) = ∑ i, aux_sym_8528.aux_sym_4704 w q (N (σ i) i) :=
      by
    simp only [aux_sym_8528.aux_sym_4704, h_step_26621, Int.cast_sum, Finset.sum_div]
  have h3 : ∑ i, (β i - ℓ (σ i) i) ≤ ∑ i, aux_sym_8528.aux_sym_4704 w q (N (σ i) i) :=
    Finset.sum_le_sum fun i _ => hN _ _ (hentry i)
  have h4 : ∑ i, ℓ (σ i) i ≤ ∑ a, ∑ a', ℓ a a' := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun a => ℓ a i) (fun a _ => hℓ a i) (Finset.mem_univ _)
  rw [Finset.sum_sub_distrib] at h3
  linarith

end aux_sym_4781.aux_sym_9190.AuxNs276
