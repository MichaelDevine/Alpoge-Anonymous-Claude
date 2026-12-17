module
public import Proofs.Measure.MeasurableMeasureIntegralLt7
public import Proofs.Measure.MeasureZmodPrime167
public import Proofs.Measure.MeasurablePrimeDist3
public import Proofs.Measure.MeasureZmodPrime152
public import Proofs.Measure.MeasureZmodPrimeEq82

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_zmod_lem_217 {n j : ℕ} (hj : j ≤ n) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    aux_sym_27 p j ∘ aux_sym_4010 E₁ E₂ v = aux_sym_4010 (aux_sym_27 p j ∘ E₁) (aux_sym_27 p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s =>
    funext ω
    simp only [Function.comp, aux_sym_4010]
    rw [aux_sym_3771 hj, aux_sym_6601 hj]
    congr 2
    unfold aux_sym_27
    rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)]

theorem eq_of_zmod_lem_22 {n j : ℕ} (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    aux_sym_27 p j ∘ aux_sym_8286 E₁ E₂ v = aux_sym_8286 (p := p) (aux_sym_27 p j ∘ E₁) (aux_sym_27 p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => rfl

theorem measurable_eq_zero_lem {η l : ℝ} (h_step_3053 : aux_sym_3054 η l ⊆ aux_decl_165 p) :
    Measurable ((lo η l).toNNReal • aux_sym_6937 η l) ∧ (∀ μ, ((lo η l).toNNReal • aux_sym_6937 η l) μ ≤ (lo η l).toNNReal) ∧
      ∀ μ ∉ aux_decl_165 p, ((lo η l).toNNReal • aux_sym_6937 η l) μ = 0 := by
  refine ⟨(measurable_const.indicator measurableSet_Ioo).const_smul _, fun μ => ?_, fun μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, aux_sym_6937]
    by_cases h : μ ∈ aux_sym_3054 η l
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · have : μ ∉ aux_sym_3054 η l := fun h => hμ (h_step_3053 h)
    simp [aux_sym_6937, Set.indicator_of_notMem this]

variable {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

theorem of_zmod_lem_7 {η l : ℝ} (h : aux_sym_1256.aux_sym_5591 p η l) (h_step_3053 : aux_sym_3054 η l ⊆ aux_decl_165 p) (L : AuxNs896 D η l) {m : ℕ}
    (hm : m < n) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    zmodNnrealDef_14 S n (auxDef_5939 (m + 1) ((lo η l).toNNReal • aux_sym_6937 η l)) (auxDef_5939 m ((lo η l).toNNReal • aux_sym_6937 η l)) E₁ E₂ v =
      (lo η l).toNNReal • aux_sym_5829 (L.G (m + 1)) ((L.G m).up (m + 1)) (aux_sym_27 p (m + 1) ∘ E₁) (aux_sym_27 p (m + 1) ∘ E₂) v := by
  obtain ⟨hmeas, aux_sym_7917, h_step_17180⟩ := measurable_eq_zero_lem h_step_3053
  have hU := (aux_lem_14401 (p := p) hE v).1
  have h1 : AuxNs2909 (aux_sym_4010 E₁ E₂ v) := AuxNs2909.aux_decl_90 hU
  have h2 : AuxNs2909 (aux_sym_8286 E₁ E₂ v) := AuxNs2909.snd hU
  unfold zmodNnrealDef_14 aux_sym_5829
  rw [eq_of_measurable_nnreal_lem_4 S hmeas ⟨_, aux_sym_7917⟩ hm h1, eq_of_measurable_nnreal_lem_4 S hmeas ⟨_, aux_sym_7917⟩ hm.le h2, eq_of_nnreal_lem_292 h_step_17180,
    S.aux_eq_lem_8545 (aux_lem_17675 h_step_3053) _ hm h1, S.aux_eq_lem_8545 (aux_lem_17675 h_step_3053) _ hm.le h2, aux_sym_7451]
  congr 2
  · show S.Z (aux_sym_6937 η l) (m + 1) (aux_sym_27 p (m + 1) ∘ aux_sym_4010 E₁ E₂ v) = _
    rw [eq_of_zmod_lem_217 hm, S.link η l h h_step_3053 L (m + 1) _ (by rw [← eq_of_zmod_lem_217 hm]; exact AuxNs4037.aux_lem_6633 hm h1)]
  · show S.Z (aux_sym_6937 η l) m (aux_sym_27 p m ∘ aux_sym_8286 E₁ E₂ v) = L.G m (aux_sym_27 p m ∘ aux_sym_8286 (aux_sym_27 p (m + 1) ∘ E₁) (aux_sym_27 p (m + 1) ∘ E₂) v)
    rw [S.link η l h h_step_3053 L m _ (AuxNs4037.aux_lem_6633 hm.le h2)]
    congr 1
    induction v using OnePoint.rec with
    | infty => funext ω; exact (aux_sym_7056 (Nat.le_succ m) hm _).symm
    | coe s => funext ω; exact (aux_sym_7056 (Nat.le_succ m) hm _).symm

end aux_sym_9833.Cone
