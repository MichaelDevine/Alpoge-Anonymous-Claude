module

public import Proofs.Measure.MeasurableMeasureZmodDefs
public import Proofs.Measure.MeasurableMeasureIntegrable141
public import Proofs.Measure.MeasurableMeasureIntegrable85
public import Proofs.Measure.MeasurableMeasureIntegralLt5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs4266
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.aux_sym_305

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

theorem aux_mem_lem_993 (hf : AuxNs3906 p n ϖ f) {μ : ℝ} (h : 0 < f μ) :
    μ ∈ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) := by
  by_contra hμ
  have := hf.fld_2099 μ hμ
  omega

theorem lt_of_measurable_nnreal_lem_3 (hf : AuxNs3906 p n ϖ f) (g : Fin (m + 1) → ℝ → ℝ≥0) (hg : ∀ i, Measurable (g i))
    (B : ℝ≥0) (hB : ∀ i μ, 0 < f μ → g i μ ≤ B) :
    auxDef_3059 n (fun i j μ => if j < f μ then g i μ else 0) := by
  intro i
  refine ⟨fun j => ?_, ⟨B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact Measurable.ite (hf.measurable MeasurableSet.of_discrete) (hg i) measurable_const
  · dsimp only
    split_ifs with h
    · exact hB i μ (by omega)
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    dsimp only
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem aux_lem_17467 (hf : AuxNs3906 p n ϖ f) : auxDef_3059 n (aux_sym_3755 r m k f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if (i : ℕ) + j < t then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · unfold aux_sym_3755
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold aux_sym_3755
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold aux_sym_3755
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem aux_lem_18417 : auxDef_13596 p (aux_sym_3755 r m k f) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · unfold aux_sym_3755
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · unfold aux_sym_3755
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact le_rfl

theorem aux_lem_29351 : auxDef_3059 n (0 : aux_decl_584 m) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

def auxDef_14206 (m : ℕ) (F : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 + x.2 < F then (m - (m - (x.1 + x.2)) - x.1, x.2 + x.1 - (m - (m - (x.1 + x.2)) - x.1)) else x

theorem finset_sum_eq_zero_lem_7 (m n F : ℕ) (hF : F ≤ n) (c : ℕ → ℝ) :
    ∑ i : Fin (m + 1), ∑ j ∈ Finset.range n,
      (if (i : ℕ) + j < F then c ((i : ℕ) + j) * (((m - (m - ((i : ℕ) + j)) : ℕ) : ℝ) - 2 * ((i : ℕ) : ℝ)) else 0) = 0 := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n,
      (if i + j < F then c (i + j) * (((m - (m - (i + j)) : ℕ) : ℝ) - 2 * (i : ℝ)) else 0)) (m + 1)]
  rw [← Finset.sum_product' (Finset.range (m + 1)) (Finset.range n) (fun i j =>
      (if i + j < F then c (i + j) * (((m - (m - (i + j)) : ℕ) : ℝ) - 2 * (i : ℝ)) else 0))]
  refine Finset.sum_involution (fun x _ => auxDef_14206 m F x) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_cases h : i + j < F
    · have e1 : m - (m - (i + j)) - i + (j + i - (m - (m - (i + j)) - i)) = i + j := by omega
      simp only [auxDef_14206, if_pos h, e1]
      rw [Nat.cast_sub (by omega : i ≤ m - (m - (i + j)))]
      ring
    · simp only [auxDef_14206, if_neg h, add_zero]
  · rintro ⟨i, j⟩ hx aux_sym_8036
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_cases h : i + j < F
    · simp only [auxDef_14206, if_pos h]
      intro heq
      apply aux_sym_8036
      have hi : m - (m - (i + j)) - i = i := (Prod.mk.injEq _ _ _ _ ▸ heq).1
      simp only [if_pos h]
      have : ((m - (m - (i + j)) : ℕ) : ℝ) = 2 * (i : ℝ) := by
        have : m - (m - (i + j)) = 2 * i := by omega
        rw [this]; push_cast; ring
      rw [this, sub_self, mul_zero]
    · simp only [if_neg h] at aux_sym_8036
      exact absurd rfl aux_sym_8036
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    unfold auxDef_14206
    split_ifs with h
    · simp only
      constructor <;> omega
    · exact hx
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    unfold auxDef_14206
    by_cases h : i + j < F
    · have e1 : m - (m - (i + j)) - i + (j + i - (m - (m - (i + j)) - i)) = i + j := by omega
      simp only [if_pos h, e1]
      ext <;> simp only <;> omega
    · simp only [if_neg h]

theorem measurable_lem_43 : MeasurableSet (aux_decl_165 p) := aux_sym_9833.Cone.measurable_lem_43

theorem integrable_of_measurable_nnreal_lem_11 {a b : ℝ → ℝ≥0} (ha : Measurable a) (hb : Measurable b)
    (hA : ∃ B : ℝ≥0, ∀ μ, aux_sym_9833.aux_sym_23 p a μ ≤ B) (hB : ∃ B : ℝ≥0, ∀ μ, aux_sym_9833.aux_sym_23 p b μ ≤ B) :
    Integrable (fun μ => (aux_sym_9833.aux_sym_23 p a μ : ℝ) * (aux_sym_9833.aux_sym_23 p b μ : ℝ)) (measureEnnrealDef p) := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  have hm : Measurable fun μ => aux_sym_9833.aux_sym_23 p a μ * aux_sym_9833.aux_sym_23 p b μ :=
    (show Measurable (aux_sym_9833.aux_sym_23 p a) from ha.indicator measurable_lem_43).mul
      (show Measurable (aux_sym_9833.aux_sym_23 p b) from hb.indicator measurable_lem_43)
  have := aux_sym_9833.Cone.AuxNs2527.AuxStruct27.integrable_of_measurable_lem_12 (p := p) hm ⟨A * B, fun μ => mul_le_mul' (hA μ) (hB μ)⟩
  simpa using this

theorem nnreal_le_lem_18 {g : ℝ → ℝ≥0} (h : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : ∃ B : ℝ≥0, ∀ μ, aux_sym_9833.aux_sym_23 p g μ ≤ B := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun μ => ?_⟩
  unfold aux_sym_9833.aux_sym_23 Set.indicator
  split_ifs
  · exact hB μ
  · exact zero_le

theorem nnreal_le_lem_32 (hW : aux_sym_9833.auxDef_5356) : ∃ B : ℝ≥0, ∀ μ, aux_sym_9833.aux_sym_23 p (fun μ : ℝ => μ.toNNReal) μ ≤ B := by
  refine ⟨p, fun μ => ?_⟩
  unfold aux_sym_9833.aux_sym_23 Set.indicator
  split_ifs with h
  · have h' := aux_sym_9833.Cone.aux_lt_lem_227 hW h
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [h'.1])]
    push_cast; exact h'.2.le
  · exact zero_le

theorem nnreal_le_lem_47 {a : aux_decl_584 m} (ha : auxDef_3059 n a) (i : Fin (m + 1)) (j : ℕ) :
    ∃ B : ℝ≥0, ∀ μ, aux_sym_9833.aux_sym_23 p (a i j) μ ≤ B := by
  obtain ⟨B, hB⟩ := (ha i).2.1
  exact nnreal_le_lem_18 ⟨B, fun μ => hB j μ⟩

theorem integrable_finset_mem_lem {a b : aux_decl_584 m} (ha : auxDef_3059 n a) (hb : auxDef_3059 n b) :
    Integrable (fun μ => ∑ i, ∑ j ∈ Finset.range n, (aux_sym_9833.aux_sym_23 p (a i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (b i j) μ : ℝ))
      (measureEnnrealDef p) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_of_measurable_nnreal_lem_11 ((ha i).1 j) ((hb i).1 j) (nnreal_le_lem_47 ha i j) (nnreal_le_lem_47 hb i j)

theorem integral_finset_mem_lem_5 {a b : aux_decl_584 m} (ha : auxDef_3059 n a) (hb : auxDef_3059 n b) :
    primeSumDef p n a b =
      ∫ μ, ∑ i, ∑ j ∈ Finset.range n, (aux_sym_9833.aux_sym_23 p (a i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (b i j) μ : ℝ) ∂measureEnnrealDef p := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_of_measurable_nnreal_lem_11 ((ha i).1 j) ((hb i).1 j) (nnreal_le_lem_47 ha i j) (nnreal_le_lem_47 hb i j)]
  unfold primeSumDef aux_sym_9833.Cone.aux_decl_156
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ =>
    integrable_of_measurable_nnreal_lem_11 ((ha i).1 j) ((hb i).1 j) (nnreal_le_lem_47 ha i j) (nnreal_le_lem_47 hb i j)]
  rfl

theorem integral_finset_eq_lem_5 (hW : aux_sym_9833.auxDef_5356) {a : aux_decl_584 m} (ha : auxDef_3059 n a) :
    primeFinsetSumDef_8 p n a = ∫ μ, 2 * ∑ i, aux_sym_10207.AuxNs829.aux_sym_7793 m i * ∑ j ∈ Finset.range n,
      (aux_sym_9833.aux_sym_23 p (a i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => μ.toNNReal) μ : ℝ) ∂measureEnnrealDef p := by
  have hI : ∀ i j, Integrable (fun μ => (aux_sym_9833.aux_sym_23 p (a i j) μ : ℝ) *
      (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (measureEnnrealDef p) := fun i j =>
    integrable_of_measurable_nnreal_lem_11 ((ha i).1 j) measurable_id.real_toNNReal (nnreal_le_lem_47 ha i j) (nnreal_le_lem_32 hW)
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => hI i j).const_mul _]
  unfold primeFinsetSumDef_8
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hI i j]
  rfl

theorem aux_eq_lem_10314 (a b : aux_decl_584 m) : primeDef_70 p n a b = primeSumDef p n (a ∘ Fin.rev) b := by
  unfold primeDef_70 primeSumDef
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp [Function.comp, Fin.rev_rev]

theorem integral_eq_of_integrable_lem {A B C D E : ℝ → ℝ} (hA : Integrable A (measureEnnrealDef p)) (hB : Integrable B (measureEnnrealDef p))
    (hC : Integrable C (measureEnnrealDef p)) (hD : Integrable D (measureEnnrealDef p)) (hE : Integrable E (measureEnnrealDef p)) (c : ℝ)
    (h : ∀ x, A x + A x + B x + C x - D x - c * E x = 0) :
    (∫ x, A x ∂measureEnnrealDef p) + (∫ x, A x ∂measureEnnrealDef p) + (∫ x, B x ∂measureEnnrealDef p) + (∫ x, C x ∂measureEnnrealDef p)
      - (∫ x, D x ∂measureEnnrealDef p) = c * ∫ x, E x ∂measureEnnrealDef p := by
  have h0 : ∫ x, (A x + A x + B x + C x - D x - c * E x) ∂measureEnnrealDef p = 0 := by
    simp only [h, integral_zero]
  have e1 : ∫ x, (A x + A x + B x + C x - D x - c * E x) ∂measureEnnrealDef p =
      (∫ x, (A x + A x + B x + C x - D x) ∂measureEnnrealDef p) - ∫ x, c * E x ∂measureEnnrealDef p :=
    integral_sub (((hA.add hA).add hB).add hC |>.sub hD) (hE.const_mul c)
  have e2 : ∫ x, (A x + A x + B x + C x - D x) ∂measureEnnrealDef p =
      (∫ x, (A x + A x + B x + C x) ∂measureEnnrealDef p) - ∫ x, D x ∂measureEnnrealDef p :=
    integral_sub (((hA.add hA).add hB).add hC) hD
  have aux_sym_7858 : ∫ x, (A x + A x + B x + C x) ∂measureEnnrealDef p = (∫ x, (A x + A x + B x) ∂measureEnnrealDef p) + ∫ x, C x ∂measureEnnrealDef p :=
    integral_add ((hA.add hA).add hB) hC
  have aux_sym_755 : ∫ x, (A x + A x + B x) ∂measureEnnrealDef p = (∫ x, (A x + A x) ∂measureEnnrealDef p) + ∫ x, B x ∂measureEnnrealDef p :=
    integral_add (hA.add hA) hB
  have aux_sym_6595 : ∫ x, (A x + A x) ∂measureEnnrealDef p = (∫ x, A x ∂measureEnnrealDef p) + ∫ x, A x ∂measureEnnrealDef p := integral_add hA hA
  have aux_sym_8197 : ∫ x, c * E x ∂measureEnnrealDef p = c * ∫ x, E x ∂measureEnnrealDef p := integral_const_mul c _
  linarith

theorem aux_eq_zero_lem_1805 (b : aux_decl_584 m) : primeDef_70 p n (0 : aux_decl_584 m) b = 0 := by
  simp [primeDef_70, primeSumDef, aux_sym_9833.Cone.aux_decl_156, integralPrimeNnrealDef, aux_sym_9833.aux_sym_23]

theorem integrable_finset_mem_lem_2 (hW : aux_sym_9833.auxDef_5356) {a : aux_decl_584 m} (ha : auxDef_3059 n a) :
    Integrable (fun μ => 2 * ∑ i, aux_sym_10207.AuxNs829.aux_sym_7793 m i * ∑ j ∈ Finset.range n,
      (aux_sym_9833.aux_sym_23 p (a i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (measureEnnrealDef p) :=
  (integrable_finsetSum _ fun i _ => (integrable_finsetSum _ fun j _ =>
    integrable_of_measurable_nnreal_lem_11 ((ha i).1 j) measurable_id.real_toNNReal (nnreal_le_lem_47 ha i j) (nnreal_le_lem_32 hW)).const_mul _).const_mul 2

end aux_sym_10207.AuxNs4266
