module

public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearNs1520

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3062
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a n coreArithmeticDef_352 : ℕ} {𝓜 : MatrixLinearNs2886 l} (e : ∀ k, 𝓜.ArtinGaloisNs1916 k ↪ Fin (a + 1)) (cd : 𝓜.combinatoricsGraphDef_198 → Fin coreArithmeticDef_352 → F)

lemma core_arithmetic_eq_lem_14944 {cd : 𝓜.combinatoricsGraphDef_198 → Fin coreArithmeticDef_352 → F} (h0 : ∀ k, cd k ≠ 0) (sh : Fin (a + 1) × Fin l → F)
    (u : Fin (a + 1) → ArtinGaloisJoinNs l) : prodDef_4 e cd 0 sh u = 1 :=
  prod_eq_one fun k _ => ite_eq_right (h0 k).symm

lemma inj_exists_lem_30 (Λ : Type) (f : (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) :
    ∃ (h_step_hyp_15438 : Fin coreArithmeticDef_352 → F) (sh : Fin (a + 1) × Fin l → F) (matrix_linear_eq_lem_6810 : Fin (a + 1) → Option Λ),
      cd.Injective → 𝓜.ArtinGaloisNs1958 Λ f → ∀ w, f w = prodDef_4 e cd h_step_hyp_15438 sh fun r => (matrix_linear_eq_lem_6810 r).elim 0 w := by
  by_cases h : 𝓜.ArtinGaloisNs1958 Λ f
  swap
  · exact ⟨0, 0, fun _ => none, fun _ h' => absurd h' h⟩
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨cd k, fun p => Function.extend (e k) sh 0 p.1 p.2, Function.extend (e k) arg fun _ => none,
    fun hc _ w => ?_⟩
  rw [prodDef_4, Fintype.prod_eq_single k fun k' hk => ite_eq_right fun q => hk (hc q).symm, ite_eq_left rfl, h]
  simp only [(e k).injective.extend_apply]

def coreArithmeticDef_2478 {Λ : Type} (f : (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) : Fin coreArithmeticDef_352 → F := (inj_exists_lem_30 e cd Λ f).choose
def coreArithmeticDef_880 {Λ : Type} (f : (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) : Fin (a + 1) × Fin l → F := (inj_exists_lem_30 e cd Λ f).choose_spec.choose
def injDef_26 {Λ : Type} (f : (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) : Fin (a + 1) → Option Λ :=
  (inj_exists_lem_30 e cd Λ f).choose_spec.choose_spec.choose
lemma core_arithmetic_eq_of_inj_lem_104 {Λ : Type} {f : (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494} (hc : cd.Injective) (h : 𝓜.ArtinGaloisNs1958 Λ f) (w : Λ → ArtinGaloisJoinNs l) :
    f w = prodDef_4 e cd (coreArithmeticDef_2478 e cd f) (coreArithmeticDef_880 e cd f) fun r => (injDef_26 e cd f r).elim 0 w :=
  (inj_exists_lem_30 e cd Λ f).choose_spec.choose_spec.choose_spec hc h w

variable {Λ C T : Type} (st : Λ → Option (Option T)) (op : C → (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494)

def integrable_norm_eq_of_cont_compact_lem : C ⊕ Λ → Option T := Sum.elim (fun _ => none) fun i => (st i).join
def arithmeticAction (b : Bool) (j : C ⊕ Λ) : Prop := cond b (integrable_norm_eq_of_cont_compact_lem st j ≠ none) (j.elim (op · ≠ 1) (st · ≠ none))
def coreArithmeticDef_2500 (j : C ⊕ Λ) (r : Fin (a + 1)) : Option Λ :=
  j.elim (fun c => if (injDef_26 e cd (op c) r).map st = some none then none else injDef_26 e cd (op c) r) some
def coreArithmeticDef_1980 (cn : Option Λ ↪ (Fin n → F)) (j : C ⊕ Λ) : MatrixLinearNs1520 coreArithmeticDef_352 l (a + 1) n → F :=
  Sum.elim (j.elim (fun c => coreArithmeticDef_2478 e cd (op c)) 0) (Sum.elim (j.elim (fun c => coreArithmeticDef_880 e cd (op c)) 0)
    fun p => cn (coreArithmeticDef_2500 e cd st op j p.1) p.2)

lemma core_arithmetic_ne_lem_68 {i : Λ} (hi : st i = none) {b : Bool} {j : C ⊕ Λ} (hj : arithmeticAction st op b j) (r : Fin (a + 1)) :
    coreArithmeticDef_2500 e cd st op j r ≠ some i := by
  rcases j with c | j
  · simp only [coreArithmeticDef_2500, Sum.elim_inl]
    split_ifs with q
    · simp
    · intro d
      simp [d, hi] at q
  · rintro ⟨⟩
    cases b <;> simp [arithmeticAction, integrable_norm_eq_of_cont_compact_lem, hi] at hj

lemma core_arithmetic_eq_of_inj_lem_42 {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) {c : C} (h : 𝓜.ArtinGaloisNs1958 Λ (op c)) {w : Λ → ArtinGaloisJoinNs l}
    (hw : ∀ i, st i = none → w i = 0) :
    prodDef_4 e cd (fun k => coreArithmeticDef_1980 e cd st op cn (.inl c) (.inl k)) (fun k => coreArithmeticDef_1980 e cd st op cn (.inl c) (.inr (.inl k)))
      (fun r => (coreArithmeticDef_2500 e cd st op (.inl c) r).elim 0 w) = op c w := by
  rw [core_arithmetic_eq_of_inj_lem_104 e cd hc h]
  refine congrArg (prodDef_4 e cd _ _) (funext fun r => ?_)
  simp only [coreArithmeticDef_2500, Sum.elim_inl]
  split_ifs with d
  · obtain ⟨i, hi, hs⟩ := Option.map_eq_some_iff.1 d
    rw [hi]
    exact (hw i hs).symm
  · rfl

variable {coreArithmeticDef_2402 AbsAbsVariant : Type} [Fintype coreArithmeticDef_2402] [Fintype AbsAbsVariant] (sum_eq_lem_636 : coreArithmeticDef_2402 → Option (C ⊕ Λ)) (matrix_linear_le_lem_1054 : AbsAbsVariant → Option (C ⊕ Λ))

def IsCoreArithmeticIffPred60 : coreArithmeticDef_2402 × Fin (a + 1) ⊕ AbsAbsVariant → Option Λ :=
  Sum.elim (fun j => (sum_eq_lem_636 j.1).bind (coreArithmeticDef_2500 e cd st op · j.2)) fun s => (matrix_linear_le_lem_1054 s).bind (coreArithmeticDef_2500 e cd st op · 0)

lemma core_arithmetic_iff_lem_802 (hi : ∀ j, arithmeticAction st op false j ↔ ∃ s, sum_eq_lem_636 s = some j) (ho : ∀ j, arithmeticAction st op true j ↔ ∃ s, matrix_linear_le_lem_1054 s = some j)
    (i : Λ) : (∀ j, IsCoreArithmeticIffPred60 e cd st op sum_eq_lem_636 matrix_linear_le_lem_1054 j ≠ some i) ↔ st i = none := by
  refine ⟨fun H => by_contra fun hs => ?_, fun H => ?_⟩
  · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
    exact H (.inl (s, 0)) (by simp [IsCoreArithmeticIffPred60, hs, coreArithmeticDef_2500])
  · rintro (⟨s, r⟩ | s) H' <;> obtain ⟨j, hj, hn⟩ := Option.bind_eq_some_iff.1 H'
    · exact core_arithmetic_ne_lem_68 e cd st op H ((hi j).2 ⟨_, hj⟩) _ hn
    · exact core_arithmetic_ne_lem_68 e cd st op H ((ho j).2 ⟨_, hj⟩) _ hn

lemma prod_eq_of_inj_lem_6 [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0)
    (h : ∀ c, op c = 1 ∨ 𝓜.ArtinGaloisNs1958 Λ (op c)) (hi : ∀ j, arithmeticAction st op false j ↔ ∃ s, sum_eq_lem_636 s = some j)
    (hu : ∀ s s' j, sum_eq_lem_636 s = some j → sum_eq_lem_636 s' = some j → s = s') {w : Λ → ArtinGaloisJoinNs l} (hw : ∀ i, st i = none → w i = 0) :
    ∏ s, prodDef_4 e cd (fun k => (sum_eq_lem_636 s).elim 0 (coreArithmeticDef_1980 e cd st op cn) (.inl k))
      (fun k => (sum_eq_lem_636 s).elim 0 (coreArithmeticDef_1980 e cd st op cn) (.inr (.inl k)))
      (fun r => (IsCoreArithmeticIffPred60 e cd st op sum_eq_lem_636 matrix_linear_le_lem_1054 (.inl (s, r))).elim 0 w) = ∏ c, op c w := by
  refine (prod_congr rfl fun s _ => ?_).trans ((prod_eq_lem_548 sum_eq_lem_636 (Sum.elim (op · w) 1) ?_).trans (by simp))
  · simp only [IsCoreArithmeticIffPred60, Sum.elim_inl]
    rcases hs : sum_eq_lem_636 s with _ | c | i
    · exact core_arithmetic_eq_lem_14944 e h0 _ _
    · exact core_arithmetic_eq_of_inj_lem_42 e cd st op hc ((h c).resolve_left ((hi _).2 ⟨s, hs⟩)) hw
    · exact core_arithmetic_eq_lem_14944 e h0 _ _
  · rintro (c | i) hc
    · obtain ⟨s, hs⟩ := (hi (.inl c)).1 fun d => hc (congrFun d w)
      exact ⟨s, hs, fun t ht => hu _ _ _ ht hs⟩
    · exact absurd rfl hc

lemma core_arithmetic_iff_lem_246 (ho : ∀ j, arithmeticAction st op true j ↔ ∃ s, matrix_linear_le_lem_1054 s = some j) (x : T → ArtinGaloisJoinNs l) (w : Λ → ArtinGaloisJoinNs l) :
    (∀ i, IsSaturated x (st i) (w i)) ↔ (∀ i, st i = none → w i = 0) ∧
      ∀ s, ((matrix_linear_le_lem_1054 s).bind (integrable_norm_eq_of_cont_compact_lem st)).elim 0 x = (IsCoreArithmeticIffPred60 e cd st op sum_eq_lem_636 matrix_linear_le_lem_1054 (.inr s)).elim 0 w := by
  refine ⟨fun H => ⟨fun i hi => by simpa [hi, IsSaturated] using H i, fun s => ?_⟩, fun H i => ?_⟩
  · rcases hs : matrix_linear_le_lem_1054 s with _ | c | i
    · simp [IsCoreArithmeticIffPred60, hs]
    · simpa [arithmeticAction, integrable_norm_eq_of_cont_compact_lem] using (ho _).2 ⟨s, hs⟩
    · have h1 := (ho _).2 ⟨s, hs⟩
      have h2 := H i
      rcases d : st i with _ | _ | _ <;> simp_all [arithmeticAction, integrable_norm_eq_of_cont_compact_lem, IsSaturated, IsCoreArithmeticIffPred60, coreArithmeticDef_2500]
  · rcases d : st i with _ | _ | u
    · exact H.1 i d
    · trivial
    · obtain ⟨s, hs⟩ := (ho (.inr i)).1 (by simp [arithmeticAction, integrable_norm_eq_of_cont_compact_lem, d])
      simpa [IsCoreArithmeticIffPred60, hs, integrable_norm_eq_of_cont_compact_lem, d, coreArithmeticDef_2500, IsSaturated, eq_comm] using H.2 s

lemma core_arithmetic_eq_of_inj_lem_54 [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (core_arithmetic_mem_lem_832 : cn none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (h : ∀ c, op c = 1 ∨ 𝓜.ArtinGaloisNs1958 Λ (op c))
    (hi : ∀ j, arithmeticAction st op false j ↔ ∃ s, sum_eq_lem_636 s = some j) (ho : ∀ j, arithmeticAction st op true j ↔ ∃ s, matrix_linear_le_lem_1054 s = some j)
    (hu : ∀ s s' j, sum_eq_lem_636 s = some j → sum_eq_lem_636 s' = some j → s = s') (x : T → ArtinGaloisJoinNs l) :
    PolynomialRingsNs1928 e cd (fun s => (sum_eq_lem_636 s).elim 0 (coreArithmeticDef_1980 e cd st op cn))
      (fun s k => (matrix_linear_le_lem_1054 s).elim 0 (coreArithmeticDef_1980 e cd st op cn) (.inr (.inr (0, k)))) (fun s => ((matrix_linear_le_lem_1054 s).bind (integrable_norm_eq_of_cont_compact_lem st)).elim 0 x) =
      ∑ w, propIndicator (∀ i, IsSaturated x (st i) (w i)) * ∏ c, op c w := by
  have e1 : ∀ (o : Option (C ⊕ Λ)) r, (fun k => o.elim 0 (coreArithmeticDef_1980 e cd st op cn) (.inr (.inr (r, k)))) =
      cn (o.bind (coreArithmeticDef_2500 e cd st op · r)) := by
    rintro (_ | _) _
    · exact core_arithmetic_mem_lem_832.symm
    · rfl
  have e2 : Sum.elim (fun (j : coreArithmeticDef_2402 × _) k => (sum_eq_lem_636 j.1).elim 0 (coreArithmeticDef_1980 e cd st op cn) (.inr (.inr (j.2, k))))
      (fun s k => (matrix_linear_le_lem_1054 s).elim 0 (coreArithmeticDef_1980 e cd st op cn) (.inr (.inr (0, k)))) =
      fun j => cn (IsCoreArithmeticIffPred60 e cd st op sum_eq_lem_636 matrix_linear_le_lem_1054 j) := by
    ext1 (_ | _) <;> exact e1 ..
  rw [PolynomialRingsNs1928, e2]
  simp only [core_arithmetic_eq_zero_lem_384 core_arithmetic_mem_lem_832, core_arithmetic_iff_lem_802 e cd st op sum_eq_lem_636 matrix_linear_le_lem_1054 hi ho]
  simp only [core_arithmetic_iff_lem_246 e cd st op sum_eq_lem_636 matrix_linear_le_lem_1054 ho, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  refine (sum_eq_lem_930 (fun w j => (IsCoreArithmeticIffPred60 e cd st op sum_eq_lem_636 matrix_linear_le_lem_1054 (.inl j)).elim 0 w)
    (fun w H => ⟨⟨w, H.1, fun _ => rfl, H.2⟩, prod_eq_of_inj_lem_6 e cd st op sum_eq_lem_636 matrix_linear_le_lem_1054 hc h0 h hi hu H.1⟩)
    (fun w w' H H' d => funext fun i => ?_) fun u ⟨w, h1, h2, h3⟩ => ?_).symm
  · by_cases hs : st i = none
    · rw [H.1 i hs, H'.1 i hs]
    · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
      simpa [IsCoreArithmeticIffPred60, hs, coreArithmeticDef_2500] using congrFun d (s, 0)
  · cases funext h2
    exact ⟨w, ⟨h1, h3⟩, rfl⟩

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3062
