module
public import Proofs.Galois.GaloisNumberFieldFinrankEq9
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq26
public import Proofs.Galois.GaloisNumberFieldPlace10
public import Proofs.Prime.PrimeExpLogLe8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxNs686
open aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_log_le_lem_8 {c m vr Z : ℝ} {sh : ℕ → ℝ} (hc : 0 < c) (hm : 1 ≤ m) (h_step_714 : 0 < vr)
    (h_step_45126 : ∀ p, 0 ≤ sh p ∧ sh p ≤ 1) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * Real.log p *
        (integralDef_11 (m ^ 2 / p) / m ^ 2 - integralDef_11 (vr * m ^ 2 / p) / (vr * m ^ 2)) ≤
      ∑ P ∈ (Finset.Icc ⌈8 * c * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime, sh (P : ℕ) * Real.log ((P : ℕ) : ℝ) *
        (integralDef_11 (m ^ 2 / ((P : ℕ) : ℝ)) / m ^ 2 -
          integralDef_11 (vr * m ^ 2 / ((P : ℕ) : ℝ)) / (vr * m ^ 2)) +
        16 * c * (4 + 2 * Real.log m) / m := by
  set κ := integralDef_11 with h_step_27772
  set N := ⌈8 * c * m⌉₊ with hN
  have aux_sym_3668 : 0 < m ^ 2 := by positivity
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => sh p * Real.log (p : ℝ) *
    (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)))]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime) (fun p => N ≤ p)]
  have e1 : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => N ≤ p) =
      (Finset.Icc N ⌊Z⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic]
    tauto
  rw [e1]
  have h_step_41736 := aux_sym_9833.prime_log_le_lem_16 (κ := κ)
    (fun y hy => ⟨aux_le_lem_3000 hy.le, log_le_lem_809 hy⟩) hc hm
  have hsub : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p) ⊆
      (Finset.Ioo 0 N).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Iic, not_le] at hp ⊢
    exact ⟨⟨hp.1.2.pos, hp.2⟩, hp.1.2⟩
  have h2 : ∑ p ∈ ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p),
      sh p * Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)) ≤
      ∑ p ∈ (Finset.Ioo 0 N).filter Nat.Prime, Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2) := by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · have aux_sym_6640 : 0 ≤ κ (m ^ 2 / (p : ℝ)) / m ^ 2 :=
        div_nonneg (aux_le_lem_3000 (by positivity)) aux_sym_3668.le
      have aux_sym_969 : 0 ≤ κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2) :=
        div_nonneg (aux_le_lem_3000 (by positivity)) (by positivity)
      have hl := Real.log_natCast_nonneg p
      have hs := h_step_45126 p
      nlinarith [mul_nonneg (mul_nonneg hs.1 hl) aux_sym_969, mul_nonneg (sub_nonneg.2 hs.2) (mul_nonneg hl aux_sym_6640)]
    · intro p _ _
      exact mul_nonneg (Real.log_natCast_nonneg p)
        (div_nonneg (aux_le_lem_3000 (by positivity)) aux_sym_3668.le)
  linarith

theorem le_of_alg_hom_lem (σ : L ≃ₐ[ℚ] L) (p : ℕ) : 0 ≤ idealAlgHomPrimeDef L σ p ∧ idealAlgHomPrimeDef L σ p ≤ 1 := by
  obtain ⟨h_step_31340, h_step_24277, -⟩ := aux_lem_678 L
  exact ⟨h_step_31340 σ p, (Finset.single_le_sum (fun c _ => h_step_31340 c p) (Finset.mem_univ σ)).trans (h_step_24277 p)⟩

theorem aux_eq_lem_12966 {q : Nat.Primes} (hq : (q : ℕ) ∈ primeDef_167 L) : ∃ p : aux_sym_360 L, p.1.P = q := by
  have h_step_52168 : aux_sym_8606 L q := by
    obtain ⟨-, h1⟩ := hq
    unfold idealAlgHomPrimeDef at h1
    split_ifs at h1 with h
    · exact h.2
    · exact absurd h1 (by norm_num)
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hc := finrank_ring_hom_eq_lem_6 (L := L) (q : ℕ) h_step_52168
  have hpos : 0 < Nat.card (𝓞 L →+* AlgebraicClosure (ZMod (q : ℕ))) := by
    rw [hc]; exact Module.finrank_pos
  obtain ⟨ι⟩ := (Nat.card_pos_iff.1 hpos).1
  exact ⟨⟨⟨q, ι⟩, h_step_52168⟩, rfl⟩

theorem log_sum_eq_of_alg_hom_lem (w : AuxNs1686 L) (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ aux_decl_966 σ S, w.logCardDef_9 p * f p.1.P = ∑ P ∈ S, idealAlgHomPrimeDef L σ (P : ℕ) * Real.log (P : ℕ) * f P := by
  rw [← finrank_log_mem_of_alg_hom_lem σ S f]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hd : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by
    exact_mod_cast (Module.finrank_eq_card_basis w.b).symm
  simp only [Ext.logCardDef_9, hd]

theorem aux_le_lem_5890 {c m M a r hi top Q : ℝ} (hc1 : 1 ≤ c) (hm0 : 0 < m) (hmM : m * M = a) (ha0 : 0 < a)
    (hr : r ≤ 2) (hhi : M / c ≤ hi) (htop : r * a = top) (hQ : 32 * c * m ≤ Q) : 16 * top ≤ Q * hi := by
  have hc0 : (0 : ℝ) < c := by linarith
  have aux_sym_7333 : 0 ≤ M := by
    by_contra h
    push_neg at h
    nlinarith
  have e1 : 32 * c * m * (M / c) = 32 * a := by rw [← hmM]; field_simp
  have e2 : 32 * c * m * (M / c) ≤ Q * hi :=
    mul_le_mul hQ hhi (div_nonneg aux_sym_7333 hc0.le) (le_trans (mul_nonneg (by linarith) hm0.le) hQ)
  have aux_sym_7858 : r * a ≤ 2 * a := mul_le_mul_of_nonneg_right hr ha0.le
  rw [← htop]; linarith

theorem aux_le_lem_3926 {aux_sym_6518 j₀ m : ℝ} {c : ℕ} (hc : 1 ≤ c) (hm : 2 ≤ m) (hj : 0 < j₀) (hκ : aux_sym_6518 ≤ m) :
    aux_sym_6518 * j₀ / (j₀ * m ^ c) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have e1 : m ≤ m ^ c := le_self_pow₀ (by linarith) (by omega)
  have aux_sym_7858 := mul_le_mul_of_nonneg_right (hκ.trans e1) hj.le
  linarith

end aux_sym_9833.Field.AuxNs305.AuxNs686
