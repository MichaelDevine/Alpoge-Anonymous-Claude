module
public import Proofs.Measure.MeasureSubgroupZmod6
public import Proofs.Measure.MeasurableMeasureIntegral117
public import Proofs.Measure.MeasurableMeasureIntegral112
public import Proofs.Measure.MeasurableMeasureIntegrable156
public import Proofs.Measure.MeasureIntegralZmodLe5
public import Proofs.Measure.MeasurableMeasureIntegralLt7

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxStruct27
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone aux_sym_9833.AuxNs6633 aux_sym_9833.AuxNs1532

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {aux_sym_9860 : aux_sym_10109 D} {n : ℕ}
  {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset aux_sym_247}
  {G : Subgroup auxDef_4947} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → aux_sym_1797 → ℤ} {ε₁ δ' δ M η h_step_565 ζ ρ : ℝ}

open Classical in
def subgroupZmodPrimeDef_3 (p : ℕ) [Fact p.Prime] {Θ : Type} (c : Θ → ℤ) (G : Subgroup auxDef_4947) {k : ℕ} (x : Fin k → Θ × G) :
    Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun j => (((c (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))

open Classical in
private theorem eq_of_zmod_nnreal_lem_68 {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : zmodNnrealFinsetDef_25 N d m μ = zmodNnrealFinsetDef_25 N d' m μ := by
  unfold zmodNnrealFinsetDef_25
  congr 1
  have hl := sum_le_lem_360 N (fun v => d v m μ / μ.toNNReal) (fun v => d' v m μ / μ.toNNReal)
  have h0 : ∑ v ∈ N, |((d v m μ / μ.toNNReal : ℝ≥0) : ℝ) - ((d' v m μ / μ.toNNReal : ℝ≥0) : ℝ)| = 0 :=
    Finset.sum_eq_zero fun v aux_sym_6589 => by simp [h v aux_sym_6589]
  rw [h0] at hl
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))

omit [Fact p.Prime] in
private theorem eq_of_zmod_nnreal_lem_2 {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : zmodNnrealFinsetDef_13 N d m μ = zmodNnrealFinsetDef_13 N d' m μ := by
  unfold zmodNnrealFinsetDef_13
  rw [Finset.sum_congr rfl fun v aux_sym_6589 => by rw [h v aux_sym_6589]]

open Classical in
private theorem of_zmod_lem_10 (x : Fin k → OnePoint (ZMod p)) (hx : Function.Injective x) :
    integralZmodNnrealDef (aux_sym_9833.AuxNs257.aux_decl_839 x) t lam e om n =
      integralZmodPrimeDef p n (aux_sym_9833.AuxNs257.aux_decl_839 x)
        (aux_sym_9833.AuxNs257.zmodNnrealSumDef_3 (fun _ : Fin k => fun m μ => t.toNNReal * nnrealDef_223 t lam e om n m μ) x)
        (aux_sym_9833.AuxNs257.zmodNnrealSumDef_3 (fun _ : Fin k => fun m μ => t.toNNReal * nnrealDef_66 t lam e om n m μ) x) := by
  set g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 :=
    fun _ i ν => t.toNNReal * (nnrealDef_223 t lam e om n i ν - nnrealDef_66 t lam e om n i ν) with hg
  set a := aux_sym_9833.AuxNs257.zmodNnrealSumDef_3 (fun _ : Fin k => fun m μ => t.toNNReal * nnrealDef_223 t lam e om n m μ) x with ha
  set c := aux_sym_9833.AuxNs257.zmodNnrealSumDef_3 (fun _ : Fin k => fun m μ => t.toNNReal * nnrealDef_66 t lam e om n m μ) x with hc
  have aux_sym_2202 : ∀ m μ, ∀ v ∈ aux_sym_9833.AuxNs257.aux_decl_839 x, g v m μ = (a - c) v m μ := by
    intro m μ v aux_sym_6589
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp aux_sym_6589
    simp only [hg, ha, hc, Pi.sub_apply, aux_sym_9833.AuxNs257.zmodNnrealSumDef_3, hx.eq_iff, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, mul_tsub]
  have hS : ∀ m μ, zmodNnrealFinsetDef_25 (aux_sym_9833.AuxNs257.aux_decl_839 x) g m μ = zmodNnrealFinsetDef_25 (aux_sym_9833.AuxNs257.aux_decl_839 x) (a - c) m μ :=
    fun m μ => eq_of_zmod_nnreal_lem_68 (aux_sym_2202 m μ)
  have hI : ∀ m μ, zmodNnrealFinsetDef_13 (aux_sym_9833.AuxNs257.aux_decl_839 x) g m μ = zmodNnrealFinsetDef_13 (aux_sym_9833.AuxNs257.aux_decl_839 x) (a - c) m μ :=
    fun m μ => eq_of_zmod_nnreal_lem_2 (aux_sym_2202 m μ)
  show ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, (1 / 2 : ℝ) * ((zmodNnrealFinsetDef_25 (aux_sym_9833.AuxNs257.aux_decl_839 x) g m μ : ℝ) ^ 2 -
      (zmodNnrealFinsetDef_13 (aux_sym_9833.AuxNs257.aux_decl_839 x) g m μ : ℝ) ^ 2) ∂measureEnnrealDef p = (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in aux_decl_165 p, ((zmodNnrealFinsetDef_25 (aux_sym_9833.AuxNs257.aux_decl_839 x) (a - c) m μ : ℝ) ^ 2 -
      (zmodNnrealFinsetDef_13 (aux_sym_9833.AuxNs257.aux_decl_839 x) (a - c) m μ : ℝ) ^ 2) ∂measureEnnrealDef p
  simp_rw [hS, hI, integral_const_mul, Finset.mul_sum]

open Classical in
private theorem zmod_nnreal_le_of_finset_lem [Nonempty Θ] (c : Θ → ℤ)
    (hat : ∀ z : ZMod p, ((Finset.univ.filter fun θ => ((c θ : ℤ) : ZMod p) = z).card : ℝ) /
      Fintype.card Θ ≤ ρ) (v : OnePoint (ZMod p)) :
    ∑ θ : Θ × G, (if (((c θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
        (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) ≤ ρ := by
  have h_step_22640 : 0 ≤ ρ := le_trans (by positivity) (hat 0)
  have hB : ((Finset.univ.filter fun θ : Θ => (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
      Fintype.card Θ ≤ ρ := by
    induction v using OnePoint.rec with
    | infty =>
      have h0 : (Finset.univ.filter fun θ : Θ =>
          (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun b _ => OnePoint.coe_ne_infty _
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]
      exact h_step_22640
    | coe z => simpa only [OnePoint.coe_eq_coe] using hat z
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type]
  calc _ = ∑ b : Θ, (Fintype.card G : ℝ) *
        (if (((c b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
          (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ = ((Finset.univ.filter fun θ : Θ => (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
          Fintype.card Θ := by
        rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          Fintype.card_prod]
        push_cast
        field_simp
    _ ≤ _ := hB

open Classical in
theorem log_le_lem_103 (F : SubgroupZmodDistStruct aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_step_565 ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if auxDef_8977 (subgroupZmodPrimeDef p (sl ∘ ν) G) (zmodPrimeDef_18 p N') x then
        integralZmodNnrealDef (subgroupZmodPrimeDef_3 p (sl ∘ ν) G x) t lam e om n else 0) ≤
      1 / 2 * n * Real.log p * (t ^ 2 + (k : ℝ) ^ 2 + ((k : ℝ) ^ 2 + 2) * lam ^ 2 * ρ) := by
  classical
  haveI := F.lifts.fld_2478
  have hμ1 : ∀ μ ∈ aux_decl_165 p, 1 ≤ μ ∧ μ < p := fun μ hμ =>
    ⟨(aux_sym_9833.Cone.aux_lt_lem_227 F.hw hμ).1.le, (aux_sym_9833.Cone.aux_lt_lem_227 F.hw hμ).2⟩
  have aux_sym_9449 : 0 ≤ t := le_trans zero_le_one F.ht
  have aux_sym_1538 : ∀ m, ∀ μ ∈ aux_decl_165 p, ((nnrealDef_223 t lam e om n m μ - nnrealDef_66 t lam e om n m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    have hμ0 : 0 < μ := lt_of_lt_of_le zero_lt_one (hμ1 μ hμ).1
    by_cases hm : m < n
    · obtain ⟨-, -, h3, -⟩ := aux_le_lem_7806 F.hyps hμ0 m
      obtain ⟨hx, hy, -⟩ := h3 hm
      have hd := (aux_sym_9833.AuxNs4213.aux_lem_18731 (aux_lem_7883 F.hyps hμ0) m hm).2
      unfold aux_sym_9833.AuxNs4213.d at hd
      rw [NNReal.coe_sub_def, hx, hy]
      exact max_le hd zero_le_one
    · have h0 : nnrealDef_223 t lam e om n m μ = 0 := by
        rw [(aux_lem_19954 F.hyps).2.2.1.2.2.2 m (not_lt.mp hm)]; rfl
      rw [h0, zero_tsub]
      simp
  have hd : ∀ (i : Fin k) m, ∀ μ ∈ aux_decl_165 p,
      (((fun (_ : Fin k) m μ => t.toNNReal * nnrealDef_223 t lam e om n m μ) i m μ -
        (fun (_ : Fin k) m μ => t.toNNReal * nnrealDef_66 t lam e om n m μ) i m μ : ℝ≥0) : ℝ) ≤ t := by
    intro i m μ hμ
    simp only
    rw [← mul_tsub, NNReal.coe_mul, Real.coe_toNNReal _ aux_sym_9449]
    simpa using mul_le_mul_of_nonneg_left (aux_sym_1538 m μ hμ) aux_sym_9449
  have hl : ∀ m, ∀ μ ∈ aux_decl_165 p, ∑ i : Fin k,
      (((fun (_ : Fin k) m μ => t.toNNReal * nnrealDef_223 t lam e om n m μ) i m μ -
        (fun (_ : Fin k) m μ => t.toNNReal * nnrealDef_66 t lam e om n m μ) i m μ : ℝ≥0) : ℝ) ≤ lam := by
    intro m μ hμ
    calc _ ≤ ∑ _i : Fin k, t := Finset.sum_le_sum fun i _ => hd i m μ hμ
      _ = lam := by rw [F.hyps.aux_sym_2466]; simp
  have aux_sym_2101 : lam ≤ 2 * p := by
    rw [F.hyps.aux_sym_2466]
    have := F.aux_sym_7550
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hA : ∀ (i : Fin k) m, Measurable ((fun (_ : Fin k) m μ => t.toNNReal * nnrealDef_223 t lam e om n m μ) i m) :=
    fun _ m => measurable_const.mul ((aux_lem_19954 F.hyps).2.2.1.1 m)
  have hC : ∀ (i : Fin k) m, Measurable ((fun (_ : Fin k) m μ => t.toNNReal * nnrealDef_66 t lam e om n m μ) i m) :=
    fun _ m => measurable_const.mul ((aux_lem_19954 F.hyps).2.2.2.1 m)
  have hcard : (Fintype.card (Θ × G) : ℝ≥0) ≠ 0 := by
    have : 0 < Fintype.card (Θ × G) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hπ : ∀ i : Fin k, ∑ θ : Θ × G,
      (fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹) i θ = 1 := by
    intro i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard
  have h_step_22640 : 0 ≤ ρ := le_trans (by positivity) (F.lifts.atom 0)
  have hρ : ∀ (i : Fin k) (v : OnePoint (ZMod p)), ∑ θ : Θ × G,
      (if (fun (_ : Fin k) (θ : Θ × G) => ((((sl ∘ ν) θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p))) i θ = v then
        (((fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹) i θ : ℝ≥0) : ℝ) else 0) ≤ ρ :=
    fun _ v => zmod_nnreal_le_of_finset_lem (G := G) (sl ∘ ν) F.lifts.atom v
  have key := aux_sym_9833.AuxNs257.log_card_le_of_measurable_lem
    (fun (_ : Fin k) (θ : Θ × G) => ((((sl ∘ ν) θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
    (fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹)
    hπ h_step_22640 hρ n _ _ hA hC hμ1 hd hl aux_sym_2101
  have aux_sym_2202 : ∀ x : Fin k → Θ × G,
      (if auxDef_8977 (subgroupZmodPrimeDef p (sl ∘ ν) G) (zmodPrimeDef_18 p N') x then
        integralZmodNnrealDef (subgroupZmodPrimeDef_3 p (sl ∘ ν) G x) t lam e om n else 0) ≤
      (if Function.Injective (fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) then
        integralZmodPrimeDef p n (aux_sym_9833.AuxNs257.aux_decl_839 fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (aux_sym_9833.AuxNs257.zmodNnrealSumDef_3 (fun _ : Fin k => fun m μ => t.toNNReal * nnrealDef_223 t lam e om n m μ)
            fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (aux_sym_9833.AuxNs257.zmodNnrealSumDef_3 (fun _ : Fin k => fun m μ => t.toNNReal * nnrealDef_66 t lam e om n m μ)
            fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) else 0) := by
    intro x
    by_cases hg : auxDef_8977 (subgroupZmodPrimeDef p (sl ∘ ν) G) (zmodPrimeDef_18 p N') x
    · have hinj : Function.Injective (fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) :=
        fun a b hab => hg.1 (by simp only [Function.comp_apply, subgroupZmodPrimeDef] at hab ⊢; exact congrArg _ hab)
      simp only [hg, hinj, ↓reduceIte]
      exact (of_zmod_lem_10 _ hinj).le
    · simp only [hg, ↓reduceIte]
      split_ifs
      · exact aux_sym_9833.Cone.AuxStruct209.le_of_zmod_nnreal_lem_24 (n := n) _ _ _
      · exact le_rfl
  have hE : ∀ f : (Fin k → Θ × G) → ℝ, (𝔼 x : Fin k → Θ × G, f x) =
      ∑ x, (∏ _j : Fin k, (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) * f x := by
    intro f
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [div_eq_inv_mul]
    simp
    left
    rw [← inv_pow]
    congr 1
    ring
  calc _ = _ := hE _
    _ ≤ _ := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (aux_sym_2202 x) (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _)
    _ ≤ _ := key
    _ = _ := by rw [Fintype.card_fin]; ring

end aux_sym_9833.Field.AuxNs305.AuxStruct27
