module

public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearNs1520Part2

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
  by_cases hf : 𝓜.ArtinGaloisNs1958 Λ f
  · obtain ⟨k, arg, s, hs⟩ := hf
    exact ⟨cd k, fun q => Function.extend (e k) s 0 q.1 q.2, Function.extend (e k) arg default,
      fun hc _ w => by simp [hs, prodDef_4, hc.eq_iff, (e k).injective.extend_apply]⟩
  · exact ⟨0, 0, default, fun _ h => absurd h hf⟩

def coreArithmeticDef_2478 {Λ : Type} (f : (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) : Fin coreArithmeticDef_352 → F := (inj_exists_lem_30 e cd Λ f).choose
def coreArithmeticDef_880 {Λ : Type} (f : (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) : Fin (a + 1) × Fin l → F := (inj_exists_lem_30 e cd Λ
    f).choose_spec.choose
def injDef_26 {Λ : Type} (f : (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) : Fin (a + 1) → Option Λ :=
  (inj_exists_lem_30 e cd Λ f).choose_spec.choose_spec.choose
lemma core_arithmetic_eq_of_inj_lem_104 {Λ : Type} {f : (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494} (hc : cd.Injective) (h : 𝓜.ArtinGaloisNs1958 Λ f) (w : Λ → ArtinGaloisJoinNs
    l) :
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

lemma core_arithmetic_ne_lem_68 {i : Λ} (hi : st i = none) {b : Bool} {j : C ⊕ Λ} (hj : arithmeticAction st op b j) (r : Fin (a
    + 1)) :
    coreArithmeticDef_2500 e cd st op j r ≠ some i := by
  rcases j with c | j
  · simp only [coreArithmeticDef_2500, Sum.elim_inl]; split_ifs with h <;> aesop
  · rintro ⟨⟩; cases b <;> simp [arithmeticAction, integrable_norm_eq_of_cont_compact_lem, hi] at hj

lemma core_arithmetic_eq_of_inj_lem_42 {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) {c : C} (h : 𝓜.ArtinGaloisNs1958 Λ (op c)) {w : Λ
    → ArtinGaloisJoinNs l}
    (hw : ∀ i, st i = none → w i = 0) :
    prodDef_4 e cd (fun k => coreArithmeticDef_1980 e cd st op cn (.inl c) (.inl k)) (fun k => coreArithmeticDef_1980 e cd st op cn (.inl c)
      (.inr (.inl k)))
      (fun r => (coreArithmeticDef_2500 e cd st op (.inl c) r).elim 0 w) = op c w := by
  rw [core_arithmetic_eq_of_inj_lem_104 e cd hc h w]; congr 1; funext r; simp only [coreArithmeticDef_2500, Sum.elim_inl]; split_ifs <;> aesop

variable {coreArithmeticDef_2402 AbsAbsVariant : Type} [Fintype coreArithmeticDef_2402] [Fintype AbsAbsVariant] (sum_eq_lem_636 : coreArithmeticDef_2402 → Option (C ⊕ Λ)) (matrix_linear_le_lem_1054 : AbsAbsVariant → Option (C ⊕
    Λ))

def IsCoreArithmeticIffPred60 : coreArithmeticDef_2402 × Fin (a + 1) ⊕ AbsAbsVariant → Option Λ :=
  Sum.elim (fun j => (sum_eq_lem_636 j.1).bind (coreArithmeticDef_2500 e cd st op · j.2)) fun s => (matrix_linear_le_lem_1054 s).bind (coreArithmeticDef_2500 e cd st op · 0)

lemma core_arithmetic_iff_lem_802 (hi : ∀ j, arithmeticAction st op false j ↔ ∃ s, sum_eq_lem_636 s = some j) (ho : ∀ j, arithmeticAction st op true j ↔ ∃ s,
    matrix_linear_le_lem_1054 s = some j)
    (i : Λ) : (∀ j, IsCoreArithmeticIffPred60 e cd st op sum_eq_lem_636 matrix_linear_le_lem_1054 j ≠ some i) ↔ st i = none := by
  refine ⟨fun H => by_contra fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨s, hs'⟩ := (hi (.inr i)).1 hs
    exact H (.inl (s, 0)) (by simp [IsCoreArithmeticIffPred60, hs', coreArithmeticDef_2500])
  · rintro (⟨s, r⟩ | s) hj <;> obtain ⟨j, h1, h2⟩ := Option.bind_eq_some_iff.1 hj
    exacts [core_arithmetic_ne_lem_68 e cd st op hs ((hi j).2 ⟨s, h1⟩) r h2, core_arithmetic_ne_lem_68 e cd st op hs ((ho j).2
      ⟨s, h1⟩) 0 h2]

lemma prod_eq_of_inj_lem_6 [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) (h0 : ∀ k,
    cd k ≠ 0)
    (h : ∀ c, op c = 1 ∨ 𝓜.ArtinGaloisNs1958 Λ (op c)) (hi : ∀ j, arithmeticAction st op false j ↔ ∃ s, sum_eq_lem_636 s = some j)
    (hu : ∀ s s' j, sum_eq_lem_636 s = some j → sum_eq_lem_636 s' = some j → s = s') {w : Λ → ArtinGaloisJoinNs l} (hw : ∀ i, st i = none →
      w i = 0) :
    ∏ s, prodDef_4 e cd (fun k => (sum_eq_lem_636 s).elim 0 (coreArithmeticDef_1980 e cd st op cn) (.inl k))
      (fun k => (sum_eq_lem_636 s).elim 0 (coreArithmeticDef_1980 e cd st op cn) (.inr (.inl k)))
      (fun r => (IsCoreArithmeticIffPred60 e cd st op sum_eq_lem_636 matrix_linear_le_lem_1054 (.inl (s, r))).elim 0 w) = ∏ c, op c w := by
  trans ∏ s, (sum_eq_lem_636 s).elim 1 (Sum.elim (op · w) 1)
  · refine prod_congr rfl fun s _ => ?_
    rcases hs : sum_eq_lem_636 s with _ | c | i <;> try exact core_arithmetic_eq_lem_14944 e h0 _ _
    simp only [IsCoreArithmeticIffPred60, Sum.elim_inl, hs]
    exact core_arithmetic_eq_of_inj_lem_42 e cd st op hc ((h c).resolve_left ((hi _).2 ⟨s, hs⟩)) hw
  rw [← prod_filter_ne_one]
  refine (prod_image (f := fun o : Option (C ⊕ Λ) => o.elim 1 (Sum.elim (op · w) 1))
    fun s hs s' _ h' => ?_).symm.trans ((prod_subset (subset_univ _) fun o _ ho => ?_).trans
    (by simp))
  · rcases hj : sum_eq_lem_636 s with _ | j; · simp [hj] at hs
    exact hu s s' j hj (h' ▸ hj)
  · rcases o with _ | c | i <;> try rfl
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨s, hs⟩ := (hi (.inl c)).1 fun h1 => coeff_ne_zero_of_val_lem (by simp [h1])
    exact ho (mem_image.2 ⟨s, by simpa [hs] using coeff_ne_zero_of_val_lem, hs⟩)

lemma core_arithmetic_iff_lem_246 (ho : ∀ j, arithmeticAction st op true j ↔ ∃ s, matrix_linear_le_lem_1054 s = some j) (x : T → ArtinGaloisJoinNs l) (w : Λ → ArtinGaloisJoinNs l) :
    (∀ i, IsSaturated x (st i) (w i)) ↔ (∀ i, st i = none → w i = 0) ∧
      ∀ s, ((matrix_linear_le_lem_1054 s).bind (integrable_norm_eq_of_cont_compact_lem st)).elim 0 x = (IsCoreArithmeticIffPred60 e cd st op sum_eq_lem_636 matrix_linear_le_lem_1054 (.inr s)).elim 0 w := by
  constructor
  · refine fun H => ⟨fun i hi => by simpa [hi, IsSaturated] using H i, fun s => ?_⟩
    rcases hs : matrix_linear_le_lem_1054 s with _ | _ | i
    · simp [IsCoreArithmeticIffPred60, hs]
    · simpa [arithmeticAction, integrable_norm_eq_of_cont_compact_lem] using (ho _).2 ⟨s, hs⟩
    · have h1 := (ho _).2 ⟨s, hs⟩; have h2 := H i
      rcases hst : st i with _ | _ | t <;> simp_all [arithmeticAction, integrable_norm_eq_of_cont_compact_lem, IsCoreArithmeticIffPred60, coreArithmeticDef_2500, IsSaturated]
  · rintro ⟨h1, h2⟩ i; rcases hst : st i with _ | _ | t
    iterate 2 simp_all [IsSaturated]
    · obtain ⟨s, hs⟩ := (ho (.inr i)).1 (by simp [arithmeticAction, integrable_norm_eq_of_cont_compact_lem, hst])
      simpa [IsCoreArithmeticIffPred60, hs, integrable_norm_eq_of_cont_compact_lem, coreArithmeticDef_2500, hst, IsSaturated, eq_comm] using h2 s

lemma core_arithmetic_eq_of_inj_lem_54 [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (core_arithmetic_mem_lem_832 : cn none = 0) (hc :
    cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (h : ∀ c, op c = 1 ∨ 𝓜.ArtinGaloisNs1958 Λ (op c))
    (hi : ∀ j, arithmeticAction st op false j ↔ ∃ s, sum_eq_lem_636 s = some j) (ho : ∀ j, arithmeticAction st op true j ↔ ∃ s, matrix_linear_le_lem_1054 s =
      some j)
    (hu : ∀ s s' j, sum_eq_lem_636 s = some j → sum_eq_lem_636 s' = some j → s = s') (x : T → ArtinGaloisJoinNs l) :
    PolynomialRingsNs1928 e cd (fun s => (sum_eq_lem_636 s).elim 0 (coreArithmeticDef_1980 e cd st op cn))
      (fun s k => (matrix_linear_le_lem_1054 s).elim 0 (coreArithmeticDef_1980 e cd st op cn) (.inr (.inr (0, k)))) (fun s => ((matrix_linear_le_lem_1054 s).bind
        (integrable_norm_eq_of_cont_compact_lem st)).elim 0 x) =
      ∑ w, propIndicator (∀ i, IsSaturated x (st i) (w i)) * ∏ c, op c w := by
  have hS := core_arithmetic_iff_lem_246 e cd st op sum_eq_lem_636 matrix_linear_le_lem_1054 ho x
  simp only [PolynomialRingsNs1928, propIndicator, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine (congrArg (Finset.sum · _) (?_ : _ = image (fun w J => (IsCoreArithmeticIffPred60 e cd st op sum_eq_lem_636 matrix_linear_le_lem_1054 (.inl J)).elim
    0 w)
    (filter (fun w => ∀ i, IsSaturated x (st i) (w i)) univ))).trans ((sum_image fun w hw w' hw' h =>
    funext fun i => ?_).trans (sum_congr rfl fun w hw =>
    prod_eq_of_inj_lem_6 e cd st op sum_eq_lem_636 matrix_linear_le_lem_1054 hc h0 h hi hu ((hS w).1 (mem_filter.1 hw).2).1))
  · ext u; simp only [mem_filter, mem_univ, true_and, mem_image]
    refine (Iff.of_eq (congrArg (MatrixLinearNs942 · _) (funext₂ fun J k => ?_))).trans
      ((core_arithmetic_eq_zero_lem_384 core_arithmetic_mem_lem_832 (IsCoreArithmeticIffPred60 e cd st op sum_eq_lem_636 matrix_linear_le_lem_1054) _).trans ?_)
    · rcases J with ⟨s, r⟩ | s <;> simp only [IsCoreArithmeticIffPred60, Sum.elim_inl, Sum.elim_inr] <;>
        [cases sum_eq_lem_636 s; cases matrix_linear_le_lem_1054 s] <;> simp [coreArithmeticDef_1980, core_arithmetic_mem_lem_832]
    simp only [core_arithmetic_iff_lem_802 e cd st op sum_eq_lem_636 matrix_linear_le_lem_1054 hi ho]
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, hS, funext_iff, eq_comm, and_assoc, and_comm,
      and_left_comm]
  by_cases hs : st i = none
  · rw [((hS w).1 (by simpa using hw)).1 i hs, ((hS w').1 (by simpa using hw')).1 i hs]
  · obtain ⟨s, hs'⟩ := (hi (.inr i)).1 hs
    simpa [IsCoreArithmeticIffPred60, hs', coreArithmeticDef_2500] using congrFun h (s, 0)

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3062
