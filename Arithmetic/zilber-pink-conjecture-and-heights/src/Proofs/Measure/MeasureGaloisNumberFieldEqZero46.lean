module
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasurableExpNnreal2
public import Proofs.Measure.MeasureZmodPrime158
public import Proofs.Measure.MeasureFilterDistEq13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.MeasureGaloisNs215
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833 aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem list_eq_zero_lem {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type} [DecidableEq ι] (u : ι → X) {a b : ι}
    (hab : a ≠ b) : ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ≠ a → i ≠ b → u i = 0) →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if a ∈ l then u a else 0) ⊞₂ (if b ∈ l then u b else 0) := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons i l ih =>
    intro hnd hz
    have hni : i ∉ l := (List.nodup_cons.1 hnd).1
    rw [List.map_cons, List.foldr_cons, ih (List.nodup_cons.1 hnd).2 fun j hj => hz j (List.mem_cons_of_mem _ hj)]
    by_cases hia : i = a
    · subst hia
      simp [hni, hab, Ne.symm hab]
    · by_cases hib : i = b
      · subst hib
        simp only [hni, if_false, aux_sym_4274, List.mem_cons, true_or, if_true]
        by_cases ha' : a ∈ l
        · simp only [ha', or_true, if_true]
          exact aux_sym_7494 _ _
        · simp only [ha', hab, or_false, if_false]
          exact aux_sym_7494 _ _
      · rw [hz i List.mem_cons_self hia hib, aux_sym_3680]
        simp [List.mem_cons, Ne.symm hia, Ne.symm hib]

theorem finset_eq_lem_47 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → X)
    {a b : ι} (hab : a ≠ b) (hz : ∀ i, i ≠ a → i ≠ b → u i = 0) : aux_sym_4518 Finset.univ u = u a ⊞₂ u b := by
  unfold aux_sym_4518
  rw [list_eq_zero_lem u hab _ (Finset.nodup_toList _) fun i _ => hz i]
  simp [Finset.mem_toList]

theorem aux_eq_zero_lem_38 (W : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (n : ℕ) {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) :
    W.aux_decl_194 P n 0 E = 0 := by
  have h0 : (0 : ℕ → ℝ → ℝ≥0) = fun m μ =>
      ∑ i ∈ (∅ : Finset Unit), (fun _ => (1 : ℝ≥0)) i * (fun _ => (0 : ℕ → ℝ → ℝ≥0)) i m μ := by
    funext m μ
    simp
  rw [h0, W.sum_of_finset_lem_3 P ∅ _ _ (by simp) hE]
  simp [aux_sym_4518]

theorem eq_zero_of_alg_hom_lem_49 {g : aux_sym_6503} (σ : L ≃ₐ[ℚ] L) (A B : AuxNs38 g) {τ : L ≃ₐ[ℚ] L} (h1 : τ ≠ 1)
    (hσ : τ ≠ σ) : (algHomDef_44 σ A B τ).aux_sym_3831 = 0 := by
  funext m μ
  simp [AuxNs38.aux_sym_3831, algHomDef_44, h1, hσ]

theorem alg_hom_lem_161 (g : aux_sym_6503) {Lp : ℕ} (aux_sym_8806 : AuxStruct14 g Lp) (iA aux_sym_6470 : ℕ) :
    (algHomDef_44 (1 : L ≃ₐ[ℚ] L) (g.aux_sym_4361 iA aux_sym_6470) (aux_sym_8806.auxDef_13255 iA) 1).aux_sym_3831 =
      (g.aux_sym_4361 iA aux_sym_6470).aux_sym_3831 + (aux_sym_8806.auxDef_13255 iA).aux_sym_3831 := by
  funext m μ
  simp only [AuxNs38.aux_sym_3831, algHomDef_44, aux_sym_6503.aux_sym_4361, AuxStruct14.auxDef_13255, if_true, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i < iA
  · have hn : ¬ (iA ≤ i ∧ i < aux_sym_6470) := fun h' => absurd h'.1 (not_le.2 h)
    simp [h, hn]
  · simp [h]

theorem alg_hom_finset_of_zmod_lem (P : Nat.Primes) (n : ℕ) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (aux_sym_8806 : AuxStruct14 g Lp)
    (iA aux_sym_6470 : ℕ) (h_step_2835 : iA ≤ aux_sym_6470) (htA : aux_sym_6470 ≤ g.K) (hA : AuxNs5949 n (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470))
    (hB : AuxNs5949 n (aux_sym_8806.nnrealFinsetIndicatorDef iA)) (E : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (hE : ∀ i, AuxNs2909 (E i)) :
    (aux_sym_4518 Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) =>
        w.aux_sym_345.aux_decl_194 P n (algHomDef_44 σ (g.aux_sym_4361 iA aux_sym_6470) (aux_sym_8806.auxDef_13255 iA) i.2).aux_sym_3831 (E i)) =
      w.aux_sym_345.aux_decl_194 P n (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470) (E ((), 1)) ⊞₂ w.aux_sym_345.aux_decl_194 P n (aux_sym_8806.nnrealFinsetIndicatorDef iA) (E ((), σ)) := by
  classical
  have h_step_47289 : iA ≤ g.K := h_step_2835.trans htA
  by_cases hσ : σ = 1
  · subst hσ
    rw [AuxNs2796.aux_eq_lem_3505 (a := ((), 1)) (Finset.mem_univ _) fun i _ hi => ?_]
    · show w.aux_sym_345.aux_decl_194 P n (algHomDef_44 1 (g.aux_sym_4361 iA aux_sym_6470) (aux_sym_8806.auxDef_13255 iA) 1).aux_sym_3831 (E ((), 1)) = _
      rw [alg_hom_lem_161, aux_sym_6503.aux_eq_lem_14381 g htA, AuxStruct14.aux_eq_lem_8015 aux_sym_8806 h_step_47289]
      have hsum : g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470 + aux_sym_8806.nnrealFinsetIndicatorDef iA = fun m μ =>
          ∑ i ∈ (Finset.univ : Finset (Fin 2)), (fun _ => (1 : ℝ≥0)) i *
            (![g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470, aux_sym_8806.nnrealFinsetIndicatorDef iA] : Fin 2 → ℕ → ℝ → ℝ≥0) i m μ := by
        funext m μ
        simp [Fin.sum_univ_two]
      rw [hsum, w.aux_sym_345.sum_of_finset_lem_3 P Finset.univ _ _ (fun i _ => by fin_cases i <;> simpa) (hE _),
        AuxNs2796.finset_eq_lem_94]
      simp
    · have h1 : i.2 ≠ 1 := fun h => hi (Prod.ext rfl h)
      show w.aux_sym_345.aux_decl_194 P n (algHomDef_44 1 (g.aux_sym_4361 iA aux_sym_6470) (aux_sym_8806.auxDef_13255 iA) i.2).aux_sym_3831 (E i) = 0
      rw [eq_zero_of_alg_hom_lem_49 _ _ _ h1 h1]
      exact aux_eq_zero_lem_38 _ P n (hE i)
  · have hab : ((), (1 : L ≃ₐ[ℚ] L)) ≠ ((), σ) := fun h => hσ (congrArg Prod.snd h).symm
    rw [finset_eq_lem_47 _ hab fun i h1 h2 => ?_]
    · have e1 : (algHomDef_44 σ (g.aux_sym_4361 iA aux_sym_6470) (aux_sym_8806.auxDef_13255 iA) 1).aux_sym_3831 = (g.aux_sym_4361 iA aux_sym_6470).aux_sym_3831 := by
        funext m μ
        simp [AuxNs38.aux_sym_3831, algHomDef_44, aux_sym_6503.aux_sym_4361, Ne.symm hσ]
      have e2 : (algHomDef_44 σ (g.aux_sym_4361 iA aux_sym_6470) (aux_sym_8806.auxDef_13255 iA) σ).aux_sym_3831 = (aux_sym_8806.auxDef_13255 iA).aux_sym_3831 := by
        funext m μ
        simp [AuxNs38.aux_sym_3831, algHomDef_44, AuxStruct14.auxDef_13255, hσ]
      show w.aux_sym_345.aux_decl_194 P n (algHomDef_44 σ (g.aux_sym_4361 iA aux_sym_6470) (aux_sym_8806.auxDef_13255 iA) 1).aux_sym_3831 (E ((), 1)) ⊞₂
          w.aux_sym_345.aux_decl_194 P n (algHomDef_44 σ (g.aux_sym_4361 iA aux_sym_6470) (aux_sym_8806.auxDef_13255 iA) σ).aux_sym_3831 (E ((), σ)) = _
      rw [e1, e2, aux_sym_6503.aux_eq_lem_14381 g htA, AuxStruct14.aux_eq_lem_8015 aux_sym_8806 h_step_47289]
    · have ha : i.2 ≠ 1 := fun h => h1 (Prod.ext rfl h)
      have hb : i.2 ≠ σ := fun h => h2 (Prod.ext rfl h)
      show w.aux_sym_345.aux_decl_194 P n (algHomDef_44 σ (g.aux_sym_4361 iA aux_sym_6470) (aux_sym_8806.auxDef_13255 iA) i.2).aux_sym_3831 (E i) = 0
      rw [eq_zero_of_alg_hom_lem_49 _ _ _ ha hb]
      exact aux_eq_zero_lem_38 _ P n (hE i)

end aux_sym_9833.Field.AuxNs305.MeasureGaloisNs215
