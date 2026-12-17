import Proofs.NumberField.NumberFieldLogEnnreal6

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2030
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs1293
variable {A : AuxStruct6} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}

theorem aux_eq_lem_9675 (S S' : A.M.Sub Unit) : A.B.aux_sym_2528 ℓ (S ⊓ S') = A.B.aux_sym_2528 ℓ S ⊓ A.B.aux_sym_2528 ℓ S' := by
  have h := A.B.aux_sym_4424 ℓ (1 : Matrix Unit Unit ℤ) S S'
  have hc : aux_sym_9362 A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [AuxStruct26.Sub.aux_lem_27450] using h

theorem aux_eq_lem_7196 : A.B.aux_sym_2528 ℓ (⊥ : A.M.Sub Unit) = ⊥ := by
  rw [A.B.fld_2772, (A.aux_sym_68 ℓ).aux_eq_lem_7196]

theorem aux_eq_lem_13367 : aux_decl_669 (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => aux_eq_lem_7196 ℓ)

theorem aux_mono_lem_7 : Monotone (aux_decl_669 : A.M.Sub Unit → AuxNs6153 A) := fun _ _ h => ⟨h, fun ℓ => (A.B.aux_sym_2528 ℓ).mono h⟩

theorem aux_lem_4001 {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : AuxNs278.aux_decl_987 r Y) :
    AuxNs278.aux_decl_987 r fun j => aux_decl_669 (Y j) :=
  ⟨aux_mono_lem_7.comp_antitone hY.anti, fun j => aux_mono_lem_7 (hY.top j), fun j hj => by rw [hY.bot j hj, aux_eq_lem_13367]⟩

theorem aux_eq_lem_1751 {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) : (auxDef_12078 r Y Z i).1 = AuxNs278.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : AuxNs6153 A => a.1) (fun _ _ => rfl) rfl

theorem finset_eq_lem_117 {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (auxDef_12078 r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.B.aux_sym_2528 ℓ (Y j ⊓ Z (i - j)) := by
  simp only [aux_eq_lem_9675]
  exact Finset.apply_sup_eq_sup_comp (fun a : AuxNs6153 A => a.2 ℓ) (fun _ _ => rfl) rfl

def ennrealNnrealFinsetDef (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.B.aux_sym_2528 ℓ (y.step a ⊓ z.step (c - a)))

theorem aux_lem_28346 (y z : A.M.F) : A.B.aux_sym_139 ℓ y z = ∫ c, (ennrealNnrealFinsetDef ℓ y z c).toReal := rfl

theorem aux_lem_17667 (hδ : 0 < δ) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R) (c : ℝ) : ennrealNnrealFinsetDef ℓ y z c =
    (auxDef_12078 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).index ℓ := by
  classical
  rw [ennrealNnrealFinsetDef, AuxNs6153.index, aux_eq_lem_1751, ← hy.aux_lem_3057 hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.aux_sym_68 ℓ).T.aux_le_lem_9646 _ (Finset.sup_le fun a _ => ?_))
  · simp only [finset_eq_lem_117, Finset.sup_image, Function.comp_def, hz.aux_eq_lem_13257 hδ, le_refl]
  · refine ((A.B.aux_sym_2528 ℓ).mono (hy.aux_le_lem_3455 hδ c a)).trans ?_
    rw [hz.aux_eq_lem_13257 hδ, aux_eq_lem_9675]
    exact (AuxNs278.aux_le_lem_2601 (aux_lem_4001 (hy.aux_eq_lem_10484 hδ le_rfl).1) (aux_lem_4001 (hz.aux_eq_lem_10484 hδ le_rfl).1).anti _ _).2 ℓ

end AuxNs1293

open AuxNs1293 in
theorem aux_lem_26057 : AuxNs1293 := by
  intro A ℓ y z δ R hδ hy hz
  obtain ⟨hY, hy'⟩ := hy.aux_eq_lem_10484 hδ le_rfl
  obtain ⟨aux_sym_5944, hz'⟩ := hz.aux_eq_lem_10484 hδ le_rfl
  simp only [aux_lem_28346, aux_lem_17667 ℓ hδ hy hz]
  refine integral_sum_eq_of_finset_lem_2 hδ (fun i => ((auxDef_12078 _ _ _ i).index ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.aux_sym_68 ℓ).T.aux_sym_7315 ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((AuxNs278.aux_le_lem_2601 (aux_lem_4001 hY) (aux_lem_4001 aux_sym_5944).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.B.aux_sym_2528 ℓ).mono (le_top.trans hy'.ge))
      ((A.B.aux_sym_2528 ℓ).mono (le_top.trans (hz'.ge.trans (aux_sym_5944.anti (by omega)))))
  · rw [aux_eq_lem_1751, AuxNs278.aux_eq_lem_10877 aux_sym_5944 (not_le.1 h), aux_eq_lem_7196]
    exact bot_le

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2030
