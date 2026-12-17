module

public import Proofs.Measure.MeasurableMeasureIntegrable11
public import Proofs.LinearMap.LinearMapZmodPrimeEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6342
open aux_sym_10020 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {L : Type}

theorem lin_indep_zmod_lem_2 {i j : ℕ} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [h] using congrArg (finsuppDef_53 p i) hst, by simpa [h.symm] using congrArg (finsuppDef_53 p j) hst⟩

theorem aux_lem_9128 {X Y : AuxNs112 a} (h : AuxNs415 X Y) (i j : ℕ) : Y.auxDef_9106 i (X.f j) ∧ Y.auxDef_9106 i (X.h j) := by
  rcases eq_or_ne i j with rfl | ne
  · exact ⟨h.of_zmod_lem_89 (aux_lem_23404 i) (by simp) (aux_ne_zero_lem_5 i) (.inr ⟨1, (one_smul _ _).symm⟩),
      h.of_zmod_lem_146 (aux_lem_23404 i) (by simp) (aux_lem_23404 i) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
  · exact ⟨h.of_zmod_lem_89 (aux_lem_23404 i) (by simp) (aux_ne_zero_lem_5 j) (.inl (by simp [ne])),
      h.of_zmod_lem_146 (aux_lem_23404 i) (by simp) (aux_lem_23404 j) (.inl (by simp [ne.symm]))⟩

section Block
variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : AuxNs2807 t) {δ : AuxNs6406 p →* AuxNs6406 p} (hδ : AuxNs463 t Finset.univ δ)
include ht hδ
theorem aux_lem_6492 (X : AuxNs112 a) (l : L) :
    AuxNs3814 (a.comp δ) (fun d => X.F (aux_sym_2184 (t l) d)) fun φ => X.H (aux_decl_995 (t l) φ) :=
  { aux_lem_25652 X (t l) with
    fld_196 g d hd := by rw [AuxStruct247.aux_eq_lem_15653, X.fld_196 _ _ (aux_ne_zero_lem_704 hd), (hδ g).1 l (Finset.mem_univ l)]
    fld_2958 g φ hφ := (X.fld_2958 _ _ (hφ.aux_decl_995 _)).trans (congrArg X.H (hδ.aux_decl_593 ht g l φ)) }
def aux_sym_55 (X : AuxNs112 a) (l : L) : AuxNs112 (a.comp δ) := (aux_lem_6492 ht hδ X l).aux_sym_7810
theorem aux_eq_lem_6081 (X : AuxNs112 a) (l : L) (i : ℕ) : (aux_sym_55 ht hδ X l).f i = X.f (t l i) := aux_eq_lem_13953 X (t l) i
theorem aux_eq_lem_2714 (X : AuxNs112 a) (l : L) (i : ℕ) : (aux_sym_55 ht hδ X l).h i = X.h (t l i) := aux_eq_lem_2392 X (t l) i
theorem aux_lem_18586 {X Y : AuxNs112 a} (h : AuxNs415 X Y) (l l' : L) : AuxNs415 (aux_sym_55 ht hδ X l) (aux_sym_55 ht hδ Y l') := by
  simp only [AuxNs415, auxDef_9106, aux_eq_lem_6081, aux_eq_lem_2714]
  exact ⟨(aux_lem_9128 h _ _).1, (aux_lem_9128 h _ _).2, (aux_lem_9128 h _ _).1, (aux_lem_9128 h _ _).2⟩
theorem aux_eq_lem_5970 [DecidableEq L] {X Y : AuxNs112 a} (h : AuxNs415 X Y) (l l' : L) :
    aux_sym_1324 (aux_sym_55 ht hδ X l) (aux_sym_55 ht hδ Y l') = if l = l' then aux_sym_1324 X Y else 0 := by
  rw [aux_sym_1324, aux_eq_lem_6081, aux_eq_lem_6081]
  split_ifs with e
  · exact e ▸ h.aux_eq_lem_7142 (aux_ne_zero_lem_5 _)
  · exact h.eq_zero_of_lin_indep_zmod_lem_3 (lin_indep_zmod_lem_2 fun e' => Set.disjoint_left.1 (ht e) ⟨0, rfl⟩ ⟨0, e'.symm⟩)
end Block

section Products
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : aux_sym_4209 (p := p) → X}
  (hf : ∀ γ γ', aux_sym_6129 (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
include supp hf
theorem aux_eq_lem_8063 {γ γ' h_step_32211 : aux_sym_4209} (h : ∀ μ, h_step_32211.1 μ = γ.1 μ + γ'.1 μ) : f h_step_32211 = f γ ⊞₂ f γ' := by
  have add : ∀ η, aux_sym_6129 (f η) (f h_step_32211) = aux_sym_6129 (f η) (f γ) + aux_sym_6129 (f η) (f γ') := fun η => by
    rw [hf, hf, hf, ← integral_add (aux_sym_75 supp η.2 γ.2) (aux_sym_75 supp η.2 γ'.2)]
    simp only [h, NNReal.coe_add, mul_add]
  have sq : aux_sym_2804 (f γ ⊞₂ f γ') ^ 2 = aux_sym_2804 (f h_step_32211) ^ 2 := by
    rw [aux_eq_lem_15214, ← aux_sym_2604, ← aux_sym_2604, ← aux_sym_2604, add, aux_sym_876 (f h_step_32211), aux_sym_876 (f h_step_32211), add, add,
      aux_sym_876 (f γ') (f γ)]
    ring
  exact aux_eq_lem_16131 ((sq_le_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 sq.ge) (by rw [sq, ← aux_sym_2604, add])
omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem eq_of_nnreal_lem_531 {c : ℝ≥0} {γ γ' : aux_sym_4209} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have mul : ∀ η, aux_sym_6129 (f η) (f γ') = c * aux_sym_6129 (f η) (f γ) := fun η => by
    rw [hf, hf, ← integral_const_mul]
    simp only [h, NNReal.coe_mul, mul_left_comm]
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, aux_sym_3973, eq_of_nnreal_lem_359, mul, aux_sym_876 (f γ'), mul]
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
private theorem sum_eq_zero_of_list_lem (hM : M.aux_sym_127 = 1) (X₀ : AuxNs112 a) (Y : L → AuxNs112 a) (hc : ∀ i j, AuxNs415 (Y i) (Y j))
    {s : List L} (hs : s.Nodup) : ∃ Z : AuxNs112 a, (∀ d, Z.F d = (s.map fun i => (Y i).F d).foldr (· ⊞₂ ·) 0) ∧
      (∀ φ, Z.H φ = (s.map fun i => (Y i).H φ).foldr (· ⊞₂ ·) 0) ∧
      (∀ V, (∀ i, AuxNs415 (Y i) V) → AuxNs415 Z V ∧ aux_sym_1324 Z V = (s.map fun i => aux_sym_1324 (Y i) V).sum) ∧
      ((∀ i j, i ≠ j → aux_sym_1324 (Y i) (Y j) = 0) → (∀ i, (Y i).AuxNs5483) → Z.AuxNs5483) := by
  induction s with
  | nil =>
    refine ⟨(0 : ℝ≥0) • X₀, by simp, by simp, fun V _ => ⟨?_, by simp [aux_sym_1324, AuxNs112.f]⟩, fun _ _ => nnreal_lem_68 hM X₀⟩
    have : V.auxDef_9106 0 0 := (V.aux_sym_2786.aux_sym_6701 0).2 (by simp)
    simp only [AuxNs415, eq_of_nnreal_lem_293, eq_of_nnreal_lem_58, aux_sym_10020.nnreal_eq_zero_lem_2, this, and_self]
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.1 hs
    obtain ⟨Z, hF, hH, hV, hU⟩ := ih hs
    obtain ⟨aux_sym_6010, h_step_31458⟩ := hV (Y i) fun j => hc j i
    have sum := aux_lem_16033 aux_sym_6010.symm
    refine ⟨(Y i).box Z aux_sym_6010.symm, fun d => congrArg ((Y i).F d ⊞₂ ·) (hF d), fun φ => congrArg ((Y i).H φ ⊞₂ ·) (hH φ),
      fun V h => ⟨sum.aux_sym_258 (h i) (hV V h).1, ?_⟩, fun aux_sym_8686 aux_sym_4357 => AuxNs5483.aux_sym_39 hM sum ?_ (aux_sym_4357 i) (hU aux_sym_8686 aux_sym_4357)⟩
    · rw [sum.aux_sym_1324 (h i) (hV V h).1, (hV V h).2, List.map_cons, List.sum_cons]
    · rw [aux_sym_1324, aux_sym_876]
      refine h_step_31458.trans (List.sum_eq_zero fun x hx => ?_)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact aux_sym_8686 j i fun e => hi (e ▸ hj)

theorem aux_lem_233 [Fintype L] (hM : M.aux_sym_127 = 1) (X₀ : AuxNs112 a) (Y : L → AuxNs112 a)
    (hc : ∀ i j, AuxNs415 (Y i) (Y j)) : ∃ Z : AuxNs112 a, (∀ d, Z.F d = aux_sym_4518 Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = aux_sym_4518 Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, AuxNs415 (Y i) V) → AuxNs415 Z V ∧ aux_sym_1324 Z V = ∑ i, aux_sym_1324 (Y i) V) ∧
      ((∀ i j, i ≠ j → aux_sym_1324 (Y i) (Y j) = 0) → (∀ i, (Y i).AuxNs5483) → Z.AuxNs5483) := by
  simpa only [Finset.sum_map_toList, aux_sym_4518] using sum_eq_zero_of_list_lem hM X₀ Y hc (Finset.nodup_toList Finset.univ)

end aux_sym_4249.aux_sym_1256.AuxNs6342
