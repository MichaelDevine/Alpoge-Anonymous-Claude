module

public import Proofs.Measure.MeasurableMeasureIntegrable79

public import Proofs.LinearMap.LinearMapZmodPrimeEq4

import Proofs.Topology.FilterContinuousDistEqZero2

@[expose] public section

open MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs6342

open aux_sym_10020 AuxNs112

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {L : Type}

theorem lin_indep_zmod_lem_2 {i j : ℕ} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s u aux_sym_10045 => by
    simpa [e, h, h.symm] using And.intro (congrArg (· i) aux_sym_10045) (congrArg (· j) aux_sym_10045)

theorem aux_lem_9128 {X Y : AuxNs112 a} (h : AuxNs415 X Y) (i j : ℕ) : Y.auxDef_9106 i
    (X.f j) ∧ Y.auxDef_9106 i (X.h j) := by
  have hii : finsuppDef_53 p i (e p i) ≠ 0 := by simp
  refine ⟨h.of_zmod_lem_89 (aux_lem_23404 i) hii (aux_ne_zero_lem_5 j) ?_, h.of_zmod_lem_146 (aux_lem_23404 i) hii
      (aux_lem_23404 j) ?_⟩ <;>
  · by_cases hij : i = j
    · exact Or.inr ⟨1, by rw [one_smul, hij]⟩
    · exact Or.inl (by simp [hij, Ne.symm hij])

section Block

variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : AuxNs2807 t) {δ : AuxNs6406 p →* AuxNs6406 p}
    (hδ : AuxNs463 t Finset.univ δ)

include ht hδ

theorem aux_lem_6492 (X : AuxNs112 a) (l : L) :
    AuxNs3814 (a.comp δ) (fun d => X.F (aux_sym_2184 (t l) d)) fun φ => X.H (aux_decl_995 (t l) φ) := by
  have h_step_18443 : t l 0 ≠ t l 1 := (t l).injective.ne zero_ne_one
  have aux_sym_1889 : LinearIndependent (ZMod p) ![finsuppDef_53 p (t l 0), finsuppDef_53 p (t l 1)] :=
    LinearIndependent.pair_iff.2 fun s u aux_sym_10045 => by
      simpa [h_step_18443, h_step_18443.symm] using
        And.intro (LinearMap.congr_fun aux_sym_10045 (e p (t l 0))) (LinearMap.congr_fun aux_sym_10045 (e p (t l 1)))
  have span : ∀ {V : Type} [AddCommGroup V] [Module (ZMod p) V] (x y : V),
      Submodule.span (ZMod p) {x + y, y} = Submodule.span (ZMod p) {x, y} := fun {V} _ _ x y => by
    have m := fun {s : Set V} {z : V} (h : z ∈ s) => Submodule.subset_span (R := ZMod p) h
    apply le_antisymm <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      refine ⟨?_, m (by simp)⟩
    · exact Submodule.add_mem _ (m (by simp)) (m (by simp))
    · simpa using Submodule.sub_mem _ (m (Set.mem_insert (x + y) {y})) (m (by simp : y ∈ ({x + y, y} : Set _)))
  constructor
  · intro g d hd
    rw [AuxStruct247.aux_eq_lem_15653, X.fld_196 _ _ (aux_ne_zero_lem_704 hd), (hδ g).1 l (Finset.mem_univ _)]
  · intro g φ hφ
    rw [AuxStruct247.aux_eq_lem_15653, X.fld_2958 _ _ (hφ.aux_decl_995 _)]
    exact congrArg X.H (hδ.aux_decl_593 ht g l φ)
  · intro c d hc
    rw [map_smul, X.aux_sym_3689 _ _ hc]
  · intro c φ hc
    rw [show aux_decl_995 (t l) (c • φ) = c • aux_decl_995 (t l) φ from LinearMap.smul_comp _ _ _]
    exact X.aux_sym_6056 c _ hc
  · simpa using X.aux_eq_zero_lem_665 (aux_ne_zero_lem_5 (t l 0))
  · simpa using X.aux_sym_1109 (aux_lem_23404 (t l 0)) (by simp)
  · simpa using X.aux_sym_9629.eq_zero_of_lin_indep_zmod_lem_3 (lin_indep_zmod_lem_2 h_step_18443)
  · simpa [Ne.symm h_step_18443] using X.aux_sym_9629.aux_lem_32212 (aux_lem_23404 (t l 1)) (aux_ne_zero_lem_5 (t l 0))
  · simpa using X.aux_sym_9629.eq_zero_of_lin_indep_zmod_lem_2 (aux_lem_23404 _) (aux_lem_23404 _) aux_sym_1889
  · simpa using X.eq_of_submodule_lin_indep_lem_7 (LinearIndependent.pair_add_left_iff.mpr (lin_indep_zmod_lem_2 h_step_18443)) (span _ _)
  · rw [show aux_decl_995 (t l) (finsuppDef_53 p 0 + finsuppDef_53 p 1) = finsuppDef_53 p (t l 0) + finsuppDef_53 p (t l 1) by
      rw [← aux_eq_lem_6930, ← aux_eq_lem_6930]; exact LinearMap.add_comp _ _ _]
    simpa using X.eq_of_submodule_lin_indep_lem_2 (⟨fun e0 => by simpa [h_step_18443] using LinearMap.congr_fun e0 (e p (t l 0)),
      ((aux_lem_23404 (p := p) (t l 0)).2.and (aux_lem_23404 (p := p) (t l 1)).2).mono
          fun n hn => by
        rw [LinearMap.add_apply, hn.1, hn.2, add_zero]⟩) (aux_lem_23404 _)
            (LinearIndependent.pair_add_left_iff.mpr aux_sym_1889) (span _ _)

def aux_sym_55 (X : AuxNs112 a) (l : L) : AuxNs112 (a.comp δ) := (aux_lem_6492 ht hδ X l).aux_sym_7810

theorem aux_eq_lem_6081 (X : AuxNs112 a) (l : L) (i : ℕ) : (aux_sym_55 ht hδ X l).f i = X.f (t l i) := congrArg X.F
    (aux_eq_lem_5739 (t l) i)

theorem aux_eq_lem_2714 (X : AuxNs112 a) (l : L) (i : ℕ) : (aux_sym_55 ht hδ X l).h i = X.h (t l i) := congrArg X.H
    (aux_eq_lem_6930 (t l) i)

theorem aux_lem_18586 {X Y : AuxNs112 a} (h : AuxNs415 X Y) (l l' : L) : AuxNs415 (aux_sym_55 ht hδ X l)
    (aux_sym_55 ht hδ Y l') := by
  have key : ∀ j, (aux_sym_55 ht hδ Y l').auxDef_9106 0 ((aux_sym_55 ht hδ X l).f j) ∧
      (aux_sym_55 ht hδ Y l').auxDef_9106 0 ((aux_sym_55 ht hδ X l).h j) := fun j => by
    simp only [AuxNs112.auxDef_9106, aux_eq_lem_6081, aux_eq_lem_2714]
    exact aux_lem_9128 h _ _
  exact ⟨(key 0).1, (key 0).2, (key 1).1, (key 1).2⟩

theorem aux_eq_lem_5970 [DecidableEq L] {X Y : AuxNs112 a} (h : AuxNs415 X Y) (l l' : L) :
    aux_sym_1324 (aux_sym_55 ht hδ X l) (aux_sym_55 ht hδ Y l') = if l = l' then aux_sym_1324 X Y else 0 := by
  simp only [AuxNs112.aux_sym_1324, aux_eq_lem_6081]
  split_ifs with hl
  · subst hl
    exact h.aux_eq_lem_7142 (aux_ne_zero_lem_5 _)
  · exact h.eq_zero_of_lin_indep_zmod_lem_3 (lin_indep_zmod_lem_2 fun h' => Set.disjoint_left.1 (ht hl) ⟨0, rfl⟩ ⟨0, h'.symm⟩)

end Block

section Products

variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : aux_sym_4209 (p := p) → X}
  (hf : ∀ γ γ', aux_sym_6129 (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)

include supp hf

theorem aux_eq_lem_8063 {γ γ' h_step_32211 : aux_sym_4209} (h : ∀ μ, h_step_32211.1 μ = γ.1 μ + γ'.1 μ) : f h_step_32211 = f γ ⊞₂ f γ' := by
  have I := fun (γ γ' : aux_sym_4209 (p := p)) => AuxNs6342.aux_sym_75 supp γ.2 γ'.2
  have g : ∀ γ₀ : aux_sym_4209, ∫ μ, (h_step_32211.1 μ * γ₀.1 μ : ℝ) ∂m =
      ∫ μ, (γ.1 μ * γ₀.1 μ : ℝ) ∂m + ∫ μ, (γ'.1 μ * γ₀.1 μ : ℝ) ∂m := fun γ₀ => by
    rw [← integral_add (I _ _) (I _ _)]; congr 1; ext μ; simp only [h]; push_cast; ring
  have c : ∀ a b : aux_sym_4209 (p := p), ∫ μ, (a.1 μ * b.1 μ : ℝ) ∂m = ∫ μ, (b.1 μ * a.1 μ : ℝ) ∂m :=
    fun a b => by simp only [mul_comm]
  refine aux_sym_4249.aux_sym_10020.AuxNs3948.aux_eq_lem_10541 ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_left (aux_lem_27896 _ _ _) two_pos.le))
  rw [aux_eq_lem_15214, ← aux_sym_2604, ← aux_sym_2604, ← aux_sym_2604]
  simp only [hf, g, c γ h_step_32211, c γ' h_step_32211, c γ' γ]
  ring

omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem eq_of_nnreal_lem_531 {c : ℝ≥0} {γ γ' : aux_sym_4209} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have e1 : ∫ μ, (γ'.1 μ * γ'.1 μ : ℝ) ∂m = c ^ 2 * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]; congr 1; ext μ; simp [h]; ring
  have e2 : ∫ μ, (γ'.1 μ * γ.1 μ : ℝ) ∂m = c * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]; congr 1; ext μ; simp [h]; ring
  refine aux_sym_4249.aux_sym_10020.AuxNs3948.aux_eq_lem_10541 (le_of_eq ?_)
  rw [eq_of_nnreal_lem_359, hf, aux_eq_lem_14871, mul_pow, ← aux_sym_2604, ← aux_sym_2604, hf, hf, e1, e2]
  ring

end Products

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

def measureIntegralIndicatorDef (P : aux_sym_4209 (p := p) → AuxNs112 a) (m : Measure ℝ) [fin : IsFiniteMeasure m]
    (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : ∀ γ γ', AuxNs415 (P γ) (P γ'))
    (hip : ∀ γ γ', aux_sym_1324 (P γ) (P γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
    (aux_sym_4357 : ∀ (I : Set ℝ) (γ : aux_sym_4209), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (P γ).AuxNs5483) :
    AuxNs6157 (P (.const 1)) :=
  have h_step_45571 := fun γ γ' => ((hc γ γ').aux_eq_lem_5502 (aux_lem_23404 0)).trans (hip γ γ')
  { m := m, fin := fin, supp := supp, aux_sym_8338 := P, aux_sym_4277 := hip, one := ⟨rfl, rfl⟩, indicator_fld := aux_sym_4357
    add γ γ' _ h := ⟨hc γ γ', aux_eq_lem_8063 supp hip h, aux_eq_lem_8063 supp h_step_45571 h⟩
    smul _ _ _ h := ⟨eq_of_nnreal_lem_531 hip h, eq_of_nnreal_lem_531 h_step_45571 h⟩ }

variable [IsAlgClosed K]

private theorem sum_eq_zero_of_list_lem (hM : M.aux_sym_127 = 1) (X₀ : AuxNs112 a) (Y : L → AuxNs112 a)
    (hY : ∀ i j, AuxNs415 (Y i) (Y j)) (l : List L) (hl : l.Nodup) :
    ∃ Z : AuxNs112 a, (∀ d, Z.F d = (l.map fun i => (Y i).F d).foldr aux_sym_10020.box 0) ∧
      (∀ φ, Z.H φ = (l.map fun i => (Y i).H φ).foldr aux_sym_10020.box 0) ∧
      (∀ V : AuxNs112 a, (∀ i ∈ l, AuxNs415 (Y i) V) → AuxNs415 Z V ∧ aux_sym_1324 Z V =
          (l.map fun i => aux_sym_1324 (Y i) V).sum) ∧
      ((∀ i ∈ l, ∀ j ∈ l, i ≠ j → aux_sym_1324 (Y i) (Y j) = 0) → (∀ i ∈ l, (Y i).AuxNs5483) →
          Z.AuxNs5483) := by
  induction l with
  | nil =>
    refine ⟨0 • X₀, fun d => by simp, fun φ => by simp, fun V _ => ⟨?_, ?_⟩, fun _ _ =>
        AuxNs112.nnreal_lem_68 hM X₀⟩
    · have h0 := (AuxNs112.aux_sym_9629 V).smul 0 1
      rw [AuxNs112.nnreal_eq_lem] at h0
      simpa [AuxNs112.AuxNs415, AuxNs112.auxDef_9106] using h0
    · simp [AuxNs112.aux_sym_1324]
  | cons i l ih =>
    obtain ⟨Z, hF, hH, hC, hU⟩ := ih (List.nodup_cons.1 hl).2
    have h_step_12450 := hC (Y i) fun j _ => hY j i
    have hs := AuxNs112.aux_lem_16033 h_step_12450.1.symm
    refine ⟨(Y i).box Z h_step_12450.1.symm, fun d => by simp [hF], fun φ => by simp [hH], fun V hV => ?_,
        fun h_step_6597 h_step_51652 => ?_⟩
    · have h_step_14523 := hC V fun j hj => hV j (List.mem_cons_of_mem _ hj)
      refine ⟨hs.aux_sym_258 (hV i List.mem_cons_self) h_step_14523.1, ?_⟩
      rw [hs.aux_sym_1324 (hV i List.mem_cons_self) h_step_14523.1, h_step_14523.2, List.map_cons, List.sum_cons]
    · refine AuxNs112.AuxNs5483.aux_sym_39 hM hs ?_ (h_step_51652 i List.mem_cons_self)
        (hU (fun j hj k hk => h_step_6597 j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))
          fun j hj => h_step_51652 j (List.mem_cons_of_mem _ hj))
      have aux_sym_6647 : aux_sym_1324 Z (Y i) = 0 := by
        rw [h_step_12450.2]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact h_step_6597 j (List.mem_cons_of_mem _ hj) i List.mem_cons_self fun h =>
            (List.nodup_cons.1 hl).1 (h ▸ hj)
      rw [AuxNs112.aux_sym_1324, aux_sym_876]
      exact aux_sym_6647

theorem aux_lem_233 [Fintype L] (hM : M.aux_sym_127 = 1) (X₀ : AuxNs112 a) (Y : L → AuxNs112 a)
    (hc : ∀ i j, AuxNs415 (Y i) (Y j)) : ∃ Z : AuxNs112 a,
        (∀ d, Z.F d = aux_sym_4518 Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = aux_sym_4518 Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, AuxNs415 (Y i) V) → AuxNs415 Z V ∧ aux_sym_1324 Z V = ∑ i, aux_sym_1324 (Y i) V) ∧
      ((∀ i j, i ≠ j → aux_sym_1324 (Y i) (Y j) = 0) → (∀ i, (Y i).AuxNs5483) → Z.AuxNs5483) := by
  classical
  obtain ⟨Z, hF, hH, hC, hU⟩ := sum_eq_zero_of_list_lem hM X₀ Y hc Finset.univ.toList
      (Finset.nodup_toList _)
  refine ⟨Z, hF, hH, fun V hV => ?_, fun h_step_6597 h_step_51652 => hU (fun i _ j _ hij => h_step_6597 i j hij)
      fun i _ => h_step_51652 i⟩
  obtain ⟨h1, h2⟩ := hC V fun i _ => hV i
  exact ⟨h1, h2.trans (Finset.sum_map_toList _ _)⟩

end aux_sym_4249.aux_sym_1256.AuxNs6342
