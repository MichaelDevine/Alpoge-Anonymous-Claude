module
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasureSubmoduleLinearMap17
public import Proofs.Measure.MeasurePolySubmodule3
public import Proofs.Measure.MeasureSubmodulePrime2
public import Proofs.Submodule.SubmoduleLinearMapZmod15
public import Proofs.Submodule.SubmoduleLinearMapZmod13

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs829.MeasureSubmoduleNs4

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)

theorem aux_lem_28363 {w : ℕ → ℤ} {B : aux_sym_10453 p m} (h : X.AuxNs5377 w B) : X.AuxNs5377 (-w) B := by
  refine ⟨h.1, fun k hk => ?_⟩
  have hk' : B ≤ finsuppDef_45 p m {l | (-k) l = w l} := by
    refine le_trans hk (aux_le_lem_7041 ?_)
    intro l hl
    simp only [Set.mem_setOf_eq, Pi.neg_apply, Finsupp.coe_neg] at hl ⊢
    omega
  have h2 := h.2 (-k) hk'
  unfold AuxNs2134.AuxNs4544 at h2 ⊢
  have h3 := AuxNs2134.aux_lem_18005 h2
  rwa [neg_neg] at h3

def finsetSumDef_160 (s : Finset ℕ) : aux_sym_7019 p m := ∑ l ∈ s, (aux_sym_253 l : aux_sym_7019 p m)

theorem eq_of_finset_lem_239 {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) : (finsetSumDef_160 s : aux_sym_7019 p m) a = 1 := by
  unfold finsetSumDef_160
  rw [Finsupp.finset_sum_apply]
  simp [Finsupp.single_apply, ha]

theorem mem_of_finset_lem_52 (s : Finset ℕ) : (finsetSumDef_160 s : aux_sym_7019 p m) ∈ finsuppDef_45 p m (s : Set ℕ) := by
  unfold finsetSumDef_160
  exact Submodule.sum_mem _ fun l hl => aux_mem_lem_994 (Finset.mem_coe.2 hl)

theorem of_finset_lem_61 (s : Finset ℕ) (k : ℕ →₀ ℤ) : X.AuxNs5377 k (aux_sym_251 (finsetSumDef_160 s : aux_sym_7019 p m)) := by
  have hB : (aux_sym_251 (finsetSumDef_160 s : aux_sym_7019 p m)).FG := Submodule.fg_span_singleton _
  have hle : aux_sym_251 (finsetSumDef_160 s : aux_sym_7019 p m) ≤ finsuppDef_45 p m (s : Set ℕ) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (mem_of_finset_lem_52 s)
  induction k using Finsupp.induction_linear with
  | zero =>
    exact AuxNs2134.AuxNs5377.aux_sym_5556 hB (c := 0) (le_trans hle (aux_le_lem_7041 fun l _ => by simp))
  | add f g hf hg =>
    have h := AuxNs2134.AuxNs5377.add hf hg
    rwa [← Finsupp.coe_add] at h
  | single a c =>
    by_cases ha : a ∈ s
    · have h1 : X.AuxNs5377 (Finsupp.single a (1 : ℤ)) (aux_sym_251 (finsetSumDef_160 s : aux_sym_7019 p m)) :=
        AuxNs2134.AuxNs5377.aux_lem_27173 hB (X.finsupp_lem_46 (eq_of_finset_lem_239 ha))
      induction c using Int.induction_on with
      | zero => simpa using AuxNs2134.AuxNs5377.aux_sym_5556 hB (w := (0 : ℕ → ℤ)) (c := 0) (le_trans hle (aux_le_lem_7041 fun l _ => by simp))
      | succ n ih =>
        have h := AuxNs2134.AuxNs5377.add ih h1
        rwa [← Finsupp.coe_add, ← Finsupp.single_add] at h
      | pred n ih =>
        have h := AuxNs2134.AuxNs5377.add ih (aux_lem_28363 X h1)
        rwa [← Finsupp.coe_neg, ← Finsupp.coe_add, ← Finsupp.single_neg, ← Finsupp.single_add,
          ← sub_eq_add_neg] at h
    · refine AuxNs2134.AuxNs5377.aux_sym_5556 hB (c := 0) (le_trans hle (aux_le_lem_7041 fun l hl => ?_))
      have hla : l ≠ a := fun e => ha (e ▸ Finset.mem_coe.1 hl)
      simp [Finsupp.single_apply, Ne.symm hla]

def AuxNs1351 (v : aux_sym_7019 p m) : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m :=
  Finsupp.linearCombination (ZMod (p ^ (m + 1))) fun l => Finsupp.single l (v l)

theorem aux_eq_lem_1070 (v : aux_sym_7019 p m) : AuxNs1351 v (finsetSumDef_160 v.support) = v := by
  unfold AuxNs1351 finsetSumDef_160
  rw [map_sum]
  simp only [Finsupp.linearCombination_single, one_smul]
  exact Finsupp.sum_single v

theorem aux_lem_19219 (v : aux_sym_7019 p m) (w : ℕ → ℤ) : AuxNs3239 (AuxNs1351 v) w w := by
  intro l
  unfold AuxNs1351
  rw [Finsupp.linearCombination_single, one_smul]
  exact Finsupp.single_mem_supported _ _ (show l ∈ {l' | w l' = w l} from rfl)

theorem aux_lem_3932 (v : aux_sym_7019 p m) (k : ℕ →₀ ℤ) : X.AuxNs4544 k (aux_sym_251 v) := by
  have h := AuxNs2134.AuxNs5377.map (of_finset_lem_61 X v.support k) (aux_lem_19219 v k)
  rw [Submodule.map_span, Set.image_singleton, aux_eq_lem_1070] at h
  exact AuxNs2134.AuxNs5377.aux_sym_6376 h

theorem aux_lem_20425 (k : ℕ →₀ ℤ) (w : aux_sym_7019 p m) (j : ℕ) : AuxNs3780 (X.aux_decl_439 k) p fun _ (_ : Unit) => X.ζ (aux_decl_292 w j) := by
  have h := aux_lem_3932 X ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • w) k
  unfold AuxNs2134.AuxNs4544 at h
  unfold aux_decl_292
  exact h

end aux_sym_10207.AuxNs829.MeasureSubmoduleNs4
