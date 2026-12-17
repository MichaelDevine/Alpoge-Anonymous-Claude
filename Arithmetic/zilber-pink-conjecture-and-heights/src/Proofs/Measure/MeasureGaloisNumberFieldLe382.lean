module
public import Proofs.Measure.MeasureIntegralGalois24
public import Proofs.Integration.IntegralGaloisNumberField4
import Proofs.Galois.GaloisNumberFieldAlgHomEq21
import Proofs.Measure.MeasureGaloisNumberFieldEq146
import Proofs.Prime.PrimeLogNnrealEq2
import Proofs.Measure.MeasureIntegrableIntegralEq77
import Proofs.Measure.MeasureZmodPrimeLe78
import Proofs.Measure.MeasureIntegralFilterMem
import Proofs.Measure.MeasureIntegrableIntegralLe35

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs3284
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

theorem aux_le_lem_2836 {T β : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 60 + 1) (hβ : T ^ 62 ≤ β) :
    k * (10 * (β * (T ^ 190)⁻¹ + 3) * T) ≤ β ^ 2 * T ^ 30 / (β * T ^ 2) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_45916 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have e : β ^ 2 * T ^ 30 / (β * T ^ 2) = β * T ^ 28 := by
    field_simp
  rw [e]
  set e₁ := β * (T ^ 190)⁻¹ with he₁
  have he0 : 0 ≤ e₁ := by positivity
  have h_step_14050 : e₁ * T ^ 61 ≤ β := by
    have h1 : e₁ * T ^ 190 = β := by rw [he₁]; field_simp
    calc e₁ * T ^ 61 ≤ e₁ * T ^ 190 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) he0
      _ = β := h1
  have h_step_14821 : (1 : ℝ) ≤ T ^ 60 := one_le_pow₀ aux_sym_9572
  have aux_sym_969 : (k : ℝ) ≤ 2 * T ^ 60 := by linarith
  have h_step_34886 : 60 * T ^ 61 ≤ β := by
    have : T ^ 62 = T * T ^ 61 := by ring
    have h_step_19826 : 0 ≤ T ^ 61 := by positivity
    nlinarith
  have h_step_45654 : (100 : ℝ) ≤ T ^ 28 := by
    calc (100 : ℝ) ≤ T := hT
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 28 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have hA : 0 ≤ 10 * (e₁ + 3) * T := by positivity
  calc (k : ℝ) * (10 * (e₁ + 3) * T) ≤ (2 * T ^ 60) * (10 * (e₁ + 3) * T) :=
        mul_le_mul_of_nonneg_right aux_sym_969 hA
    _ = 20 * (e₁ * T ^ 61) + 60 * T ^ 61 := by ring
    _ ≤ 20 * β + β := by linarith
    _ ≤ β * T ^ 28 := by nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
  {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]

theorem aux_le_lem_1376 {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (h_step_4520 : w.AuxNs3444 c sc g) :
    sc.T ^ 62 ≤ g.β ∧ (100 : ℝ) ≤ sc.lo := by
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_13241 : sc.T ^ c ≤ g.β := h_step_4520.1.2.2.2.1
  have hlo : (g.β * sc.T) ^ c ≤ sc.lo := h_step_4520.1.2.2.2.2.1
  have h_step_55756 : 62 ≤ c := by omega
  have h_step_34886 : sc.T ^ 62 ≤ g.β := (pow_le_pow_right₀ aux_sym_9572 h_step_55756).trans h_step_13241
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_34886
  have h_step_45884 : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
  refine ⟨h_step_34886, ?_⟩
  calc (100 : ℝ) ≤ g.β * sc.T := h_step_45884
    _ ≤ (g.β * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
    _ ≤ sc.lo := hlo

open Classical in
theorem sum_le_lem_125 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_step_4520 : w.AuxNs3444 c sc g)
    (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : aux_sym_10033.AuxStruct29 w.W.M k} {R B : ℝ}
    (hI : AlgHomZmodDistStruct w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B aux_sym_7877.j aux_sym_7877.τ aux_sym_7877.b k aux_sym_7877.V cN D) :
    ∀ aux_sym_8534 : aux_sym_788, aux_sym_2804 (aux_sym_8534.top w.W) ^ 2 ≤ 3 * sc.T →
      -(k * nnrealSumDef_11 sc.n aux_sym_7877.b) - g.β ^ 2 * sc.T ^ 30 / (g.β * sc.T ^ 2) ≤ ∑ v, aux_sym_6129 (D.z v) (aux_sym_8534.aux_sym_191 w.W) := by
  intro aux_sym_8534 h_step_23733
  have h1 := aux_le_lem_5428 hI aux_sym_8534 h_step_23733
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin k))) => h1 v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hT := sc.aux_sym_5686
  have hk' : (k : ℝ) ≤ sc.T ^ 60 + 1 := by
    rw [hk]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have h_step_1806 := aux_le_lem_2836 hT hk' (aux_le_lem_1376 hc h_step_4520).1
  nlinarith

open Classical in
theorem aux_ne_zero_lem_109 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_step_4520 : w.AuxNs3444 c sc g)
    (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : aux_sym_10033.AuxStruct29 w.W.M k} {R B : ℝ}
    (hI : AlgHomZmodDistStruct w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B aux_sym_7877.j aux_sym_7877.τ aux_sym_7877.b k aux_sym_7877.V cN D) :
    ∀ q : L × L, q ≠ 0 → |(D.aux_sym_228.aux_sym_347 q).aux_sym_181| ≤ k * g.β / sc.T ^ 100 := by
  intro q hq
  have : Infinite L := CharZero.infinite L
  rw [aux_sym_10033.AuxStruct29.sum_eq_lem_765 D hq]
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_45916 : 0 ≤ g.β := g.fld_2271.le
  have aux_sym_6589 : ∀ v, |(D.z v).aux_sym_181| ≤ g.β * (sc.T ^ 190)⁻¹ := by
    intro v
    have hε : (sc.T ^ 190)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num))
    obtain ⟨P, hP, hQ⟩ := AuxNs26.AuxNs6603.exists _ (hI.aux_sym_9320 v) hε
    obtain ⟨E, hE⟩ := hI.aux_sym_1020 P hP
    have hd := hQ E hE
    have h_step_32314 : P ∈ w.aux_sym_5458 := hI.hω hP
    have hm := (w.aux_eq_lem_16468 h_step_32314 (D.z v)).1
    have h7 : 7 ≤ (P : ℕ) := by
      have h1 := hI.aux_sym_9839 P hP
      have h2 := (aux_le_lem_1376 hc h_step_4520).2
      have h3 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
      exact_mod_cast h3
    have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
    have aux_sym_4735 : AuxNs2909 fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by convert hE.1
    have hU := of_zmod_lem_68 (i := ((none : Option (σ₀ ⊕ σ₁)), aux_sym_7877.τ)) (j := (some (.inr aux_sym_7877.j), aux_sym_7877.τ))
      (by simp) aux_sym_4735 ((cN v : ℤ) : ZMod ((P : ℕ) ^ sc.n))
    have h_step_14909 := AuxNs1686.eq_zero_of_zmod_nnreal_lem_6 w.aux_sym_345 P h7 (fun α => hI.hb α) hU
    have hab := (aux_sym_6440.dist_le_lem_339 (L := (w.A.res P).M.Sub Unit) (by exact (w.A.res P).mass) _ _).trans hd
    rw [hm] at hab
    refine le_of_eq_of_le ?_ hab
    have h0 : ∀ x : ℝ, x = 0 → |(D.z v).aux_sym_181| = |(D.z v).aux_sym_181 - x| := by
      intro x hx
      rw [hx, sub_zero]
    exact h0 _ h_step_14909
  have hinv : g.β * (sc.T ^ 190)⁻¹ ≤ g.β / sc.T ^ 100 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by norm_num))) h_step_45916
  calc |∑ v, (D.z v).aux_sym_181| ≤ ∑ v, |(D.z v).aux_sym_181| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Fin k, g.β * (sc.T ^ 190)⁻¹ := Finset.sum_le_sum fun v _ => aux_sym_6589 v
    _ = k * (g.β * (sc.T ^ 190)⁻¹) := by simp
    _ ≤ k * (g.β / sc.T ^ 100) := by gcongr
    _ = k * g.β / sc.T ^ 100 := by ring

end aux_sym_9833.Field.AuxNs305.AuxNs3284
