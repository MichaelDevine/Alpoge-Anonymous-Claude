import Proofs.Metric.ZmodDistNnreal5
import Proofs.Matrix.MatrixAlgHomZmodLe
import Proofs.Matrix.MatrixTendstoEventuallyLe7
import Proofs.Measure.MeasurableMeasureExp5
import Proofs.Measure.MeasurableMeasureFinset3

noncomputable section

namespace aux_sym_4781.AuxNs3552

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4781.AuxNs6801

variable {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ]

structure AuxNs6612 (Z : σ → auxDef_3536) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ)
    (π' : ℝ) where
  translation : Fin k → aux_sym_4202
  fld_285 : ∀ v, N v = 0 → translation v = 1
  aux_sym_8243 : ∀ v, auxDef_8549 (auxDef_14037 (translation v) Z) (auxDef_9074 Z α γ 1 (N v)) π'
  aux_sym_2742 : aux_sym_279.AuxNs3693 A k
  fld_790 : ∀ v, aux_sym_2742.aux_sym_9587 v = AuxNs2799.aux_sym_118 (N v)
  fld_1619 : ∀ v, aux_sym_2742.z v = translation v • y
  aux_sym_3438 : ∀ v, aux_sym_2742.R v = ρ
  aux_sym_7207 : aux_sym_2742.H = H
  injective : Function.Injective N
  abs_le : ∀ v, |N v| ≤ H

namespace AuxNs6612

variable {Z : σ → auxDef_3536} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : AuxNs6612 Z α γ y ρ k N H π')

def aux_decl_154 (s : ℤ × ℤ) : A.M.F := F.aux_sym_2742.aux_sym_347 (aux_sym_154 s)

def AuxNs331 (_F : AuxNs6612 Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop :=
  IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2

def logDef_41 (_F : AuxNs6612 Z α γ y ρ k N H π') {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) :
    ℝ :=
  k * d.D y + S.aux_sym_9884 * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))

end AuxNs6612

omit [Fintype σ] in
private lemma aux_eq_lem_12974 (Z : σ → auxDef_3536) (α γ : σ) : auxDef_9074 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h
    simp [auxDef_9074]
  · simp [auxDef_9074, Function.update_of_ne h]

def expDef_38 : Prop :=
  ∀ {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_3536) (z : σ → ℝ) (α γ : σ)
      (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    measureDef_6 Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.AuxNs1526 y →
        aux_sym_10033.AuxNs2652 y ρ →
    Nonempty (AuxNs6612 Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))

theorem aux_lem_25850 : expDef_38 := by
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle _ hfin hint
  classical
  have key : ∀ v, ∃ g : aux_sym_4202, (N v = 0 → g = 1) ∧
      auxDef_8549 (auxDef_14037 g Z) (auxDef_9074 Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ - z
          α)) := by
    intro v
    obtain ⟨g, hg⟩ := aux_lem_14507 Z _ z π _ hC
        (aux_lem_29931 Z z π hC α γ hαγ (N v))
    have h_step_34140 : |(N v : ℝ)| ≤ H := by exact_mod_cast hle v
    have hoff : auxDef_8549 (auxDef_14037 g Z) (auxDef_9074 Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ
        - z α)) :=
      le_trans hg (by nlinarith [mul_le_mul_of_nonneg_right h_step_34140 (Real.exp_pos (z γ - z α)).le])
    by_cases h : N v = 0
    · refine ⟨1, fun _ => rfl, ?_⟩
      rw [h, aux_eq_lem_12974]
      change aux_sym_297 (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
      simpa [aux_sym_297] using le_trans MeasureTheory.measureReal_nonneg hoff
    · exact ⟨g, fun h' => absurd h' h, hoff⟩
  choose g hg1 hg using key
  let E : aux_sym_279.AuxNs3693 A k :=
    { g := fun v => aux_sym_9362 ℚ (AuxNs2799.aux_sym_118 (N v))
      det := fun v => by simp [aux_sym_9362, Matrix.det_fin_two]
      aux_sym_6434 := fun v w hvw e => hvw (hinj (by simpa [aux_sym_9362] using e.symm))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => AuxNs2793.aux_lem_1490 (A := A.toAuxStruct53) hint (g v)
      aux_sym_9587 := fun v => AuxNs2799.aux_sym_118 (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.aux_sym_192 (g v)
      H := H
      bound := fun v => by
        unfold aux_sym_109
        refine Finset.sup_le fun p _ => ?_
        have h1 := abs_le.1 (hle v)
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [AuxNs2799.aux_sym_118] <;> omega }
  exact ⟨⟨g, hg1, hg, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, hinj, hle⟩⟩

def auxDef_11998 : Prop :=
  ∀ {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_3536} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : AuxNs6612 Z α γ y ρ k N H π') (s : ℤ × ℤ), F.AuxNs331 s →
        F.aux_sym_2742.aux_sym_10349 (aux_sym_154 s)

theorem aux_lem_2138 : auxDef_11998 := by
  rintro A σ _ _ Z α γ y ρ k H N π' F s ⟨-, h2, hN⟩
  refine ⟨fun e => h2 (by simpa [aux_sym_154] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.aux_sym_2742.g v = aux_sym_9362 ℚ (AuxNs2799.aux_sym_118 (N v)) := by
    rw [F.aux_sym_2742.cast v, F.fld_790 v]
  change F.aux_sym_2742.aux_sym_378 v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [AuxNs2799.aux_eq_lem_16584 F.aux_sym_2742.toAuxStruct29 hg s.1 s.2]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))

end aux_sym_4781.AuxNs3552
