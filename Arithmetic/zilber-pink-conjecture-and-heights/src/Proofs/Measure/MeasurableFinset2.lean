module
public import Proofs.General.AuxLeLemmas182
public import Proofs.Measure.MeasureMatrixDetDefs6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs5646
open aux_sym_9833.AuxNs4213

variable {e : ℝ} {n : ℕ}

section h_step_54942

variable {A P : ℝ → ℝ} {W : ℝ → ℕ → ℝ}

theorem measurable_lem_68 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => AuxNs4213.T e (A μ) (P μ) (W μ) i := by
  induction i with
  | zero =>
    simp only [AuxNs4213.T, AuxNs4213.auxDef_12267]
    exact (measurable_const.min ((measurable_const.sub hA).add hP)).min
      (((hW 0).add_const _).sub_const _)
  | succ i ih =>
    simp only [AuxNs4213.T]
    exact measurable_const.max ((ih.min (((hW _).add_const _).sub_const _)).min
      (((ih.add (hW i)).add (hW _)).sub_const _))

theorem measurable_lem_52 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => AuxNs4213.aux_sym_10288 e (A μ) (P μ) (W μ) i := by
  have hT : Measurable fun μ => AuxNs4213.T e (A μ) (P μ) (W μ) i := measurable_lem_68 hA hP hW i
  unfold AuxNs4213.aux_sym_10288
  exact Measurable.ite (measurableSet_lt (hA.sub hP) hT) hT (hT.min hP)

theorem measurable_lem_99 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => AuxNs4213.q e (A μ) (P μ) (W μ) n i := by
  unfold AuxNs4213.q
  exact (measurable_lem_52 hA hP hW i).add
    (Finset.measurable_sum _ fun l _ => (measurable_lem_68 hA hP hW l).add (measurable_lem_52 hA hP hW l))

theorem measurable_lem_167 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => AuxNs4213.p e (A μ) (P μ) (W μ) n i := by
  unfold AuxNs4213.p AuxNs4213.aux_sym_358
  exact (measurable_lem_99 hA hP hW i).add ((measurable_lem_68 hA hP hW i).sub (measurable_lem_52 hA hP hW i))

theorem measurable_lem_92 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => AuxNs4213.a' e (A μ) (P μ) (W μ) n i := by
  unfold AuxNs4213.a'
  exact ((hW i).add_const 1).add (measurable_lem_99 hA hP hW i)

theorem measurable_lem_24 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => AuxNs4213.c' e (A μ) (P μ) (W μ) n i := by
  unfold AuxNs4213.c'
  exact (hW i).add (measurable_lem_167 hA hP hW i)

theorem measurable_lem_148 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => AuxNs4213.auxDef_6431 e (A μ) (P μ) (W μ) n i := by
  cases i with
  | zero =>
    simp only [AuxNs4213.auxDef_6431]
    exact measurable_lem_92 hA hP hW 0
  | succ i =>
    simp only [AuxNs4213.auxDef_6431, AuxNs4213.aux_sym_181]
    exact (measurable_lem_92 hA hP hW _).min (((measurable_lem_92 hA hP hW _).add (measurable_lem_24 hA hP hW i)).div_const 2)

theorem measurable_lem_151 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => AuxNs4213.auxDef_6884 e (A μ) (P μ) (W μ) n i := by
  unfold AuxNs4213.auxDef_6884 AuxNs4213.aux_sym_181
  exact (measurable_lem_24 hA hP hW i).max (((measurable_lem_92 hA hP hW _).add (measurable_lem_24 hA hP hW i)).div_const 2)

theorem measurable_lem_34 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => AuxNs4213.aux_sym_768 e (A μ) (P μ) (W μ) i := by
  unfold AuxNs4213.aux_sym_768 AuxNs5789.auxDef_4841 AuxNs5789.aux_sym_8356 AuxNs4213.aux_sym_9676
  exact (((((Measurable.ite (MeasurableSet.const (i = 0))
    ((hW 0).add ((((hA.const_mul 2).sub_const 1).sub (hP.const_mul 2)).max measurable_const))
    (hW (i - 1))).add (hW i)).div_const 2).sub_const e).max measurable_const)

theorem measurable_lem_105 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => AuxNs4213.aux_sym_3582 e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ => AuxNs4213.aux_sym_768 e (A μ) (P μ) (W μ) i := measurable_lem_34 hA hP hW i
  unfold AuxNs4213.aux_sym_3582
  exact ((measurable_lem_167 hA hP hW i).add hb).add (measurable_lem_52 hA hP hW i)

theorem measurable_lem_10 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => AuxNs4213.aux_sym_9477 e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ => AuxNs4213.aux_sym_4699 e (W μ) i := by
    unfold AuxNs4213.aux_sym_4699 AuxNs5789.auxDef_2225
    exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const
  unfold AuxNs4213.aux_sym_9477
  exact ((measurable_lem_99 hA hP hW i).add hb).sub (measurable_lem_52 hA hP hW i)

end h_step_54942

end aux_sym_9833.AuxNs5646
