module

public import Proofs.Measure.MeasureGaloisNumberField61

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}

namespace AuxNs3715

variable (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105) (v : R.supp → Fin AuxStruct101.I → AuxNs3964.AuxNs4072 L)
  (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q')

open Classical in
def auxDef_6376 (p : aux_sym_360 L) : (R.fld_382 p).X :=
  if hp : p ∈ R.supp then
    if K₀ < (p.1.P : ℕ) then (R.fld_382 p).aux_sym_344 (R.auxDef_2135 p hp (v ⟨p, hp⟩) X aux_sym_7894) else (R.fld_382 p).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)
  else AuxNs423.o

theorem aux_eq_zero_lem_1516 (p : aux_sym_360 L) : (R.fld_382 p).aux_sym_10069 (R.auxDef_6376 v X aux_sym_7894 p) = 0 := by
  unfold auxDef_6376
  split_ifs
  · exact ((R.fld_382 p).aux_sym_195.dist_nnreal_eq_zero_lem _ (R.aux_sym_4493 X aux_sym_7894)).2.1
  · exact ((R.fld_382 p).aux_sym_195.dist_nnreal_eq_zero_lem _ (R.aux_sym_4493 X aux_sym_7894)).2.1
  · exact (R.fld_382 p).aux_sym_195.aux_eq_zero_lem_1065

def auxDef_9270 : AuxNs880 R.fld_382 where
  supp := R.supp
  n := R.auxDef_6376 v X aux_sym_7894
  aux_sym_10069 := R.aux_eq_zero_lem_1516 v X aux_sym_7894

open Classical in
def auxDef_3108 : AuxNs880 R.fld_382 where
  supp := R.supp
  n := fun p => if K₀ < (p.1.P : ℕ) then AuxNs423.o else R.auxDef_6376 v X aux_sym_7894 p
  aux_sym_10069 := fun p => by
    split_ifs
    · exact (R.fld_382 p).aux_sym_195.aux_eq_zero_lem_1065
    · exact R.aux_eq_zero_lem_1516 v X aux_sym_7894 p

theorem aux_eq_lem_9378 (p : R.supp) (hp : K₀ < (p.1.1.P : ℕ)) :
    R.auxDef_6376 v X aux_sym_7894 p.1 = (R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894) := by
  unfold auxDef_6376
  rw [dif_pos p.2, if_pos hp]

theorem aux_eq_lem_5366 (p : R.supp) (hp : (p.1.1.P : ℕ) = Q) :
    R.auxDef_6376 v X aux_sym_7894 p.1 = (R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894) := by
  have hQ := R.fld_1327
  unfold auxDef_6376
  rw [dif_pos p.2, if_neg (by omega)]

theorem aux_eq_lem_6995 {p : aux_sym_360 L} (hp : p ∈ R.aux_sym_910) : (R.auxDef_3108 v X aux_sym_7894).n p = AuxNs423.o := by
  have h := (Finset.mem_filter.1 hp).2
  simp only [auxDef_3108, if_pos h]

theorem aux_eq_lem_14887 {p : aux_sym_360 L} (hp : p ∈ R.finsetDef_428) : (R.auxDef_3108 v X aux_sym_7894).n p = (R.auxDef_9270 v X aux_sym_7894).n p := by
  have h := (Finset.mem_filter.1 hp).2
  have hQ := R.fld_1327
  simp only [auxDef_3108, auxDef_9270, if_neg (show ¬ K₀ < (p.1.P : ℕ) by omega)]

open Classical in
theorem aux_eq_lem_1994 : R.aux_sym_910 ∪ R.finsetDef_428 = R.supp := by
  ext p
  simp only [aux_sym_910, finsetDef_428, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro hp
    by_cases h : K₀ < (p.1.P : ℕ)
    · exact Or.inl ⟨hp, h⟩
    · right
      refine ⟨hp, ?_⟩
      rcases (R.mem_supp p).1 hp with h' | h'
      · exact absurd h'.1 h
      · exact h'

theorem aux_lem_10206 : Disjoint R.aux_sym_910 R.finsetDef_428 := by
  have hQ := R.fld_1327
  refine Finset.disjoint_filter.2 fun p _ h1 h2 => ?_
  omega

theorem sum_eq_lem_363 (f : aux_sym_360 L → ℝ) : ∑ p ∈ R.aux_sym_4293, f p.1 = ∑ p ∈ R.aux_sym_910, f p := by
  unfold aux_sym_4293 aux_sym_910
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach R.supp (fun p => if K₀ < (p.1.P : ℕ) then f p else 0)

theorem sum_eq_lem_705 (f : aux_sym_360 L → ℝ) : ∑ p ∈ R.finsetDef_14, f p.1 = ∑ p ∈ R.finsetDef_428, f p := by
  unfold finsetDef_14 finsetDef_428
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach R.supp (fun p => if (p.1.P : ℕ) = Q then f p else 0)

theorem aux_lt_lem_962 {p : R.supp} (hp : p ∈ R.aux_sym_4293) : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.1 hp).2

theorem aux_eq_lem_7067 {p : R.supp} (hp : p ∈ R.finsetDef_14) : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2

end AuxNs3715

end aux_sym_10207
