module
public import Proofs.Measure.MeasureIntegralExpLe5
public import Proofs.Measure.MeasureIntegralExp6
public import Proofs.Measure.MeasureZmodDistDefs4
public import Proofs.Measure.MeasurableMeasureContinuous2
public import Proofs.Measure.MeasureZmodDist70
public import Proofs.Measure.MeasureZmodLogNe4
public import Proofs.Metric.DistSqrtNnrealLe2
public import Proofs.General.ExpLogSqrt13
public import Proofs.Measure.MeasurableMeasureIntegral115

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833

abbrev auxDef_2269 (L η : ℝ) : ℝ → ℝ := fun x => (nnrealDef_204 L (nnrealDef_2 η) x : ℝ)

def logDef_138 (g : aux_sym_6503) (L m : ℕ) (x : ℝ) : ℤ := ⌊Real.log (x / (g.auxDef_4211 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋

def auxDef_1781 (g : aux_sym_6503) (L m : ℕ) (ℓ : ℝ) (j₁ j₂ : ℤ) : ℝ → ℝ :=
  logDef_107 (auxDef_2269 (200 * ℓ) (1 / 20)) (1 / 20) ((m : ℝ) ^ 40)⁻¹ (g.auxDef_4211 L / 2) j₁ j₂

def auxDef_11423 (g : aux_sym_6503) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  auxDef_1781 g L m ℓ 0 (logDef_138 g L m (m * wd))

def auxDef_5658 (g : aux_sym_6503) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  auxDef_1781 g L m ℓ (logDef_138 g L m (m * wd)) (logDef_138 g L m ((m : ℝ) ^ 2 * wd))

def integralExpFinsetDef (g : aux_sym_6503) (L m h : ℕ) (ℓ wd : ℝ) (iA aux_sym_6470 : ℕ → ℕ) : Prop :=
  (∀ α < 2 ^ h, iA α ≤ aux_sym_6470 α ∧ aux_sym_6470 α ≤ g.K ∧
    0.8 * ((m : ℝ) * wd) ≤ g.β * Real.exp (iA α * g.η) ∧
    g.β * Real.exp (iA α * g.η) ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η ∧
    0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (aux_sym_6470 α * g.η) ∧
    g.β * Real.exp (aux_sym_6470 α * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) ∧
  ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (0 : ℝ),
      (aux_decl_55 (2 ^ h) α (auxDef_5658 g L m ℓ wd μ) - g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α) 0 μ) ^ 2 / μ ≤
    2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η ∧
  ((2 ^ h : ℕ) : ℝ) * ∫ μ in Set.Ioi (0 : ℝ), auxDef_5658 g L m ℓ wd μ ≤
    ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (aux_sym_6470 α * g.η) + 2 * ((m : ℝ) ^ 2 * wd) ∧
  ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (g.auxDef_4211 L),
      (aux_decl_55 (2 ^ h) (2 ^ h - 1 - α) (auxDef_11423 g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
    2 + 2 * ((2 ^ h : ℕ) : ℝ) * g.η ∧
  ∀ μ, μ ≤ g.auxDef_4211 L / 3 → auxDef_11423 g L m ℓ wd μ = 0

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_9833.AuxNs1094

theorem exp_log_le_lem_41 (hP : logDef_142) : ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : AuxNs1686) (ω : AuxNs26) (g : aux_sym_6503) (L m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : AuxStruct286) (iA aux_sym_6470 : ℕ → ℕ)
      {σ : Type} [Fintype σ] [DecidableEq σ] (h_step_5853 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : σ → ℕ)
      [∀ x, NeZero (q x)],
      AuxNs2226 κ ω g L m h k Y ℓ S G wd → integralExpFinsetDef g L m h ℓ wd iA aux_sym_6470 →
      sc.ω = ω → sc.n = 1 → sc.lo = Y → sc.Y ≤ 4 * Y → S ^ 3 ≤ sc.T → sc.τ ≤ aux_sym_358 S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      (∀ x, AuxNs5372 κ ω m ℓ S wd 1 (q x)) → (∀ x, Real.exp ((200 * ℓ) ^ (κ + 3)) ≤ q x) →
      (∀ x x', (h_step_5853 x).2 = (h_step_5853 x').2 → q x = q x') →
      ∀ J : ∀ x, w.AuxNs3805 sc (q x) (g.nnrealFinsetIndicatorDef_9 (iA (h_step_5853 x).1) (aux_sym_6470 (h_step_5853 x).1)),
        w.AuxNs5885 J (S ^ 3)
          (∑ x, g.β * Real.exp (aux_sym_6470 (h_step_5853 x).1 * g.η) * Real.log (q x) +
            Fintype.card σ * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (κ + 3))
          ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨aux_sym_6518, h_step_30784, h_step_20499⟩ := integral_exp_le_lem_8 hP
  refine ⟨max aux_sym_6518 31, le_max_of_le_right (by norm_num), ?_⟩
  intro w ω g L m h k Y ℓ S G wd sc iA aux_sym_6470 σ _ _ h_step_5853 q _ hR hE hω hn hlo hY hT hτ he aux_sym_9862 hq h_step_8192 J
  subst hω
  have hκ : 31 ≤ max aux_sym_6518 31 := le_max_right _ _
  have h_step_38004 : aux_sym_6518 ≤ max aux_sym_6518 31 := le_max_left _ _
  have hR₀ := hR.mono h_step_30784 h_step_38004
  obtain ⟨hS1, hw1, hm1, h_step_47870, h_step_109, h_step_4642, h_step_26553, hN, aux_sym_4104, h_step_34892⟩ := aux_le_lem_2251 hR hκ
  obtain ⟨hj₁, hj₁₂, htop⟩ := exp_le_lem_285 hR
  have h_step_37854 : 0 < 2 ^ h := by positivity
  have h_step_30459 : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; ring
  let a₀ : Fin (2 ^ h) := ⟨0, h_step_37854⟩
  have hqa : ∀ (a α : Fin (2 ^ h)), q (h_step_5853.symm (α, a)) = q (h_step_5853.symm (a₀, a)) := fun a α =>
    h_step_8192 _ _ (by simp)
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ μ, auxDef_5658 g L m ℓ wd μ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = g.auxDef_4211 L / 2 * Real.exp (((logDef_138 g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
      auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := ⟨_, rfl⟩
  have h_step_21305 : ∀ a : Fin (2 ^ h), w.AuxNs346 sc.ω S 1
      (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) =>
        aux_sym_8013 fun μ => (aux_decl_55 (2 ^ h) α (auxDef_5658 g L m ℓ wd μ)).toNNReal)
      (fun α => q (h_step_5853.symm (α, a)))
      ((2 : ℝ) ^ h * (Real.log (q (h_step_5853.symm (a₀, a))) * I + t * (200 * ℓ) ^ aux_sym_6518))
      ((m : ℝ) ^ 30)⁻¹ := by
    intro a
    have hb : AuxNs5372 aux_sym_6518 sc.ω m ℓ S wd 1 (q (h_step_5853.symm (a₀, a))) :=
      aux_lem_11320 hS1 hw1 hm1 h_step_38004 (aux_sym_9862 _)
    have := h_step_20499 w sc.ω g L m h k Y (q (h_step_5853.symm (a₀, a))) ℓ S G wd _ _ hR₀ hb hj₁ hj₁₂ htop
    rw [hI, ht]
    exact of_nnreal_lem_418 (funext fun α => (hqa a α).symm) this
  have h_step_1004 : ∀ μ, 0 ≤ auxDef_5658 g L m ℓ wd μ := aux_le_lem_7377 g L m h_step_47870 wd
  have hI0 : 0 ≤ I := by rw [hI]; exact integral_nonneg h_step_1004
  have hAI : ((2 ^ h : ℕ) : ℝ) * I ≤
      ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (aux_sym_6470 α * g.η) + 2 * ((m : ℝ) ^ 2 * wd) := by
    rw [hI, ← setIntegral_eq_integral_of_forall_compl_eq_zero (f := auxDef_5658 g L m ℓ wd) (s := Set.Ioi (0 : ℝ))
      (fun μ hμ => aux_eq_zero_lem_661 g L m ℓ wd (not_lt.mp hμ))]
    exact hE.2.2.1
  have h_step_23455 : 0 ≤ ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (aux_sym_6470 α * g.η) :=
    Finset.sum_nonneg fun α _ => mul_nonneg g.fld_2271.le (Real.exp_pos _).le
  have hU : ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (aux_sym_6470 α * g.η) ≤
      ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) := by
    calc ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (aux_sym_6470 α * g.η)
        ≤ ∑ _α ∈ Finset.range (2 ^ h), 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η :=
          Finset.sum_le_sum fun α hα => ((hE.1 α (Finset.mem_range.mp hα)).2.2.2.2.2)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨h_step_19939, h_step_29982⟩ := le_of_exp_lem_36 hR hκ h_step_38004 h_step_23455 hU
  have aux_sym_9176 : 0 ≤ (200 * ℓ) ^ aux_sym_6518 := by positivity
  have h_step_28757 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (h_step_5853.symm (a₀, a))) * I + t * (200 * ℓ) ^ aux_sym_6518) ≤
      (m : ℝ) * ℓ ^ 2 * (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (aux_sym_6470 α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ aux_sym_6518 := by
    intro a
    obtain ⟨hl, h_step_17229, -, -⟩ := h_step_34892 _ (aux_sym_9862 (h_step_5853.symm (a₀, a)))
    have h1 : Real.log (q (h_step_5853.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) ≤
        (m : ℝ) * ℓ ^ 2 * (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (aux_sym_6470 α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) :=
      mul_le_mul hl hAI (by positivity) (h_step_17229.trans hl)
    have h2 : ((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ aux_sym_6518) ≤
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ aux_sym_6518 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ht ▸ htop) aux_sym_9176) (by positivity)
    rw [← h_step_30459]
    nlinarith [h1, h2]
  have h_step_9158 : ∀ (α : ℕ), AuxNs5949 1 (aux_sym_8013 fun μ => (aux_decl_55 (2 ^ h) α (auxDef_5658 g L m ℓ wd μ)).toNNReal) :=
    fun α => aux_lem_1636 g L m h ℓ wd α
  have h_step_50106 : ∀ (α i : ℕ) (μ : ℝ),
      ((aux_sym_8013 (fun μ => (aux_decl_55 (2 ^ h) α (auxDef_5658 g L m ℓ wd μ)).toNNReal) i μ : ℝ≥0) : ℝ) ≤ 1 :=
    fun α i μ => nnreal_le_lem_42 g L m h ℓ wd α i μ
  have h_step_34073 : AuxNs2627 sc.ω S 1 fun x : Fin (2 ^ h) × Fin (2 ^ h) => q (h_step_5853.symm (x.1, x.2)) := fun x =>
    ⟨(h_step_34892 _ (aux_sym_9862 _)).2.2.1, (h_step_34892 _ (aux_sym_9862 _)).2.2.2⟩
  have h_step_37978 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (h_step_5853.symm (a₀, a))) * I + t * (200 * ℓ) ^ aux_sym_6518) ≤ G :=
    fun a => (h_step_28757 a).trans (le_trans (le_mul_of_one_le_left h_step_19939 (by exact_mod_cast Nat.one_le_two_pow)) h_step_29982)
  have hBs : ∑ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (h_step_5853.symm (a₀, a))) * I + t * (200 * ℓ) ^ aux_sym_6518) ≤ G := by
    refine le_trans ?_ h_step_29982
    calc _ ≤ ∑ _a : Fin (2 ^ h), ((m : ℝ) * ℓ ^ 2 *
            (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (aux_sym_6470 α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) +
          ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ aux_sym_6518) := Finset.sum_le_sum fun a _ => h_step_28757 a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have aux_sym_8200 := AuxNs1686.AuxNs346.aux_decl_100 (w := w) hR.aux_sym_2732 (n := 1) (A := 2 ^ h) h_step_109
    (s := fun _ _ α => aux_sym_8013 fun μ => (aux_decl_55 (2 ^ h) α (auxDef_5658 g L m ℓ wd μ)).toNNReal)
    (q := fun a α => q (h_step_5853.symm (α, a)))
    (B := fun a => (2 : ℝ) ^ h * (Real.log (q (h_step_5853.symm (a₀, a))) * I + t * (200 * ℓ) ^ aux_sym_6518))
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) h_step_37978 hBs (fun _ => h_step_26553) (fun _ _ _ α => h_step_9158 α)
    (fun _ _ α i μ => h_step_50106 α i μ) h_step_34073 h_step_21305
  have h_step_54312 : AuxNs2219 sc.ω S 1 fun (_ : Nat.Primes) (p : Fin (2 ^ h) × Fin (2 ^ h)) =>
      aux_sym_8013 fun μ => (aux_decl_55 (2 ^ h) p.1 (auxDef_5658 g L m ℓ wd μ)).toNNReal := by
    refine ⟨fun P _ => ⟨fun p => h_step_9158 _, fun p i μ => (h_step_50106 _ i μ).trans hS1⟩, ?_, fun P hP => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin]
      have : ((2 ^ h * 2 ^ h : ℕ) : ℝ) = ((2 ^ h : ℕ) : ℝ) ^ 2 := by push_cast; ring
      rw [this]; exact h_step_109
    · have h1 : 200 * ℓ ≤ (200 * ℓ) ^ (max aux_sym_6518 31) := le_self_pow₀ h_step_47870 (by omega)
      have h2 : (m : ℝ) ≤ (m : ℝ) ^ (40 * max aux_sym_6518 31) := le_self_pow₀ hm1 (by omega)
      have h_step_24290 : ℓ ≤ S := by linarith [hR.fld_581, hR.fld_1307, hR.fld_1188]
      simp only [Nat.cast_one, one_mul]
      exact (hR.log_fld_18 P hP).trans h_step_24290
  have hσ := of_nnreal_lem_130 h_step_5853 h_step_54312 (q := q) aux_sym_8200
  intro X hX
  have : Nonempty σ := ⟨h_step_5853.symm (a₀, a₀)⟩
  have hcard : (Fintype.card σ : ℝ) = ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by
    rw [Fintype.card_congr h_step_5853, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_step_25833 := g.fld_2681
  have hd : ∀ P ∈ sc.ω.S, ∑ x, Cone.aux_sym_6029 (P : ℕ) sc.n
      (aux_sym_8013 fun μ => (aux_decl_55 (2 ^ h) (h_step_5853 x).1 (auxDef_5658 g L m ℓ wd μ)).toNNReal)
      (g.nnrealFinsetIndicatorDef_9 (iA (h_step_5853 x).1) (aux_sym_6470 (h_step_5853 x).1)) ≤
      Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η)) ^ 2 := by
    intro P _
    rw [hn, Real.sq_sqrt (by positivity)]
    calc _ = ∑ p : Fin (2 ^ h) × Fin (2 ^ h), Cone.aux_sym_6029 (P : ℕ) 1
          (aux_sym_8013 fun μ => (aux_decl_55 (2 ^ h) p.1 (auxDef_5658 g L m ℓ wd μ)).toNNReal)
          (g.nnrealFinsetIndicatorDef_9 (iA p.1) (aux_sym_6470 p.1)) := Fintype.sum_equiv h_step_5853 _ _ (fun x => rfl)
      _ = ∑ α : Fin (2 ^ h), ((2 ^ h : ℕ) : ℝ) * Cone.aux_sym_6029 (P : ℕ) 1
          (aux_sym_8013 fun μ => (aux_decl_55 (2 ^ h) α (auxDef_5658 g L m ℓ wd μ)).toNNReal)
          (g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α)) := by
        rw [Fintype.sum_prod_type]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ α : Fin (2 ^ h), ((2 ^ h : ℕ) : ℝ) * ∫ μ in Set.Ioi (0 : ℝ),
          (aux_decl_55 (2 ^ h) α (auxDef_5658 g L m ℓ wd μ) - g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α) 0 μ) ^ 2 / μ := by
        gcongr with α
        exact integral_le_of_prime_lem (P : ℕ) g L m h wd (by exact_mod_cast hm1) h_step_47870 α _ _
      _ = ((2 ^ h : ℕ) : ℝ) * ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (0 : ℝ),
          (aux_decl_55 (2 ^ h) α (auxDef_5658 g L m ℓ wd μ) - g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α) 0 μ) ^ 2 / μ := by
        rw [← Finset.mul_sum]
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun α => ∫ μ in Set.Ioi (0 : ℝ),
          (aux_decl_55 (2 ^ h) α (auxDef_5658 g L m ℓ wd μ) - g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α) 0 μ) ^ 2 / μ) (2 ^ h)
      _ ≤ _ := mul_le_mul_of_nonneg_left hE.2.1 (by positivity)
  have hz : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ ℓ := by
    intro P hP
    rw [hn]; simp only [Nat.cast_one, one_mul]
    exact hR.log_fld_18 P hP
  have h_step_46178 : S ^ 3 ≤ sc.G := hT.trans sc.aux_sym_10381
  have key := w.sqrt_card_of_log_lem_6 (sc := sc) (S := S)
    (s := fun _ x => aux_sym_8013 fun μ => (aux_decl_55 (2 ^ h) (h_step_5853 x).1 (auxDef_5658 g L m ℓ wd μ)).toNNReal)
    (r := Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η))) (z := ℓ)
    (by rw [hn]; exact hσ) J (fun P _ x => by rw [hn]; exact h_step_9158 _) (fun P x i μ => h_step_50106 _ i μ)
    (Real.sqrt_nonneg _) hd hz hτ hS1 h_step_46178 ?_ ?_ ?_ X hX
  rotate_left
  · have hj0 : 0 < g.auxDef_4211 L := mul_pos g.fld_2271 (Real.exp_pos _)
    have aux_sym_9449 : 0 ≤ t := by rw [ht]; positivity
    refine aux_sym_4104 _ (Finset.sum_nonneg fun a _ => ?_) hBs
    have h_step_17229 := (h_step_34892 _ (aux_sym_9862 (h_step_5853.symm (a₀, a)))).2.1
    positivity
  · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h_step_4642
  · rw [hcard]; exact hN.trans hT
  have h_step_14704 : ∀ a : Fin (2 ^ h), 0 ≤ Real.log (q (h_step_5853.symm (a₀, a))) := fun a =>
    (h_step_34892 _ (aux_sym_9862 (h_step_5853.symm (a₀, a)))).2.1
  have aux_sym_8919 : ∑ x, g.β * Real.exp (aux_sym_6470 (h_step_5853 x).1 * g.η) * Real.log (q x) =
      ∑ a : Fin (2 ^ h), Real.log (q (h_step_5853.symm (a₀, a))) *
        ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (aux_sym_6470 α * g.η) := by
    rw [← Equiv.sum_comp h_step_5853.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun α => g.β * Real.exp (aux_sym_6470 α * g.η)) (2 ^ h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Equiv.apply_symm_apply, hqa a α]
    ring
  have hD : ∑ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (h_step_5853.symm (a₀, a))) * I + t * (200 * ℓ) ^ aux_sym_6518) +
      S ^ 31 ≤ ∑ x, g.β * Real.exp (aux_sym_6470 (h_step_5853 x).1 * g.η) * Real.log (q x) +
        Fintype.card σ * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (max aux_sym_6518 31 + 3) := by
    have e1 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (h_step_5853.symm (a₀, a))) * I + t * (200 * ℓ) ^ aux_sym_6518) =
        Real.log (q (h_step_5853.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) + ((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ aux_sym_6518) :=
      fun a => by rw [h_step_30459]; ring
    have h2 : ∑ a : Fin (2 ^ h), Real.log (q (h_step_5853.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) ≤
        ∑ a : Fin (2 ^ h), Real.log (q (h_step_5853.symm (a₀, a))) *
          ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (aux_sym_6470 α * g.η) +
        ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) := by
      calc _ ≤ ∑ a : Fin (2 ^ h), (Real.log (q (h_step_5853.symm (a₀, a))) *
            ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (aux_sym_6470 α * g.η) +
              (m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) := Finset.sum_le_sum fun a _ => by
            have hl := (h_step_34892 _ (aux_sym_9862 (h_step_5853.symm (a₀, a)))).1
            have h_step_30231 : 0 ≤ 2 * ((m : ℝ) ^ 2 * wd) := by positivity
            have hx := mul_le_mul_of_nonneg_left hAI (h_step_14704 a)
            rw [mul_add] at hx
            nlinarith [mul_le_mul_of_nonneg_right hl h_step_30231]
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 := aux_le_lem_7629 hR hκ h_step_38004 (ht ▸ htop)
    rw [aux_sym_8919, hcard, Finset.sum_congr rfl (fun a _ => e1 a), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [h2, h3]
  refine AuxNs1686.aux_sym_49.mono w key le_rfl hD ?_
  rw [hcard, Real.sq_sqrt (by positivity), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact sqrt_le_lem_7 hR hκ he

end aux_sym_9833
