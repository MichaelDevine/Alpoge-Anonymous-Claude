module

public import Proofs.Measure.MeasureZmodPrimeLe17

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1594
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open AuxNs112

theorem aux_eq_lem_7105 {G : Type} [Group G] {M N : aux_sym_3844.{0} K} {a : AuxStruct247 G M} {b : AuxStruct247 G N} {i j : AuxNs651 a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨φ, _, _⟩ := i
  obtain ⟨ψ, _, _⟩ := j
  obtain rfl : φ = ψ := AuxStruct26.Hom.ext h
  rfl

theorem nnreal_exists_of_measure_lem (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, measureNnrealDef p m (l n) := by
  have dense : Dense {l : ℝ≥0 | measureNnrealDef p m l} := dense_iff_exists_between.2 fun s t h => by
    obtain ⟨x, hx, h₁, h₂⟩ := (((nnreal_of_measure_lem (p := p) m).image NNReal.toReal).dense_compl ℝ).exists_between
      (NNReal.coe_lt_coe.2 h)
    lift x to ℝ≥0 using s.2.trans h₁.le
    exact ⟨x, by_contra fun hn => hx ⟨x, hn, rfl⟩, h₁, h₂⟩
  obtain ⟨t, sub, count, ht⟩ := dense.exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := count.exists_eq_range ht.nonempty
  exact ⟨l, ht, fun n => sub ⟨n, rfl⟩⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem aux_lem_23739 {σ : AuxNs2746 K p} {Y P γ δ} (hY : σ.AuxNs346 Y γ) (hP : σ.AuxNs346 P δ) (hc : AuxNs415 Y P) (hu : P.AuxNs5483)
    (h : AuxNs6722 (σ.B.aux_sym_8338 γ) (σ.B.aux_sym_8338 δ)) : AuxNs6722 Y P := by
  refine ⟨hc, hu, (sq_eq_sq₀ (aux_sym_6881 _) dist_nonneg).1 ?_⟩
  change Y.S ^ 2 = aux_sym_10411 Y P ^ 2
  rw [σ.aux_lem_8327 hY, ← σ.B.aux_eq_lem_741 σ.S.tgt.one, h.eq, aux_lem_21209 h.compat, aux_lem_21209 hc, (hY.aux_sym_1814.aux_sym_258 hP.aux_sym_1814 hc).2,
    hY.aux_sym_1814.1, hP.aux_sym_1814.1, AuxNs1852.aux_sym_4638, AuxNs1852.aux_sym_4638, aux_eq_lem_5348, aux_eq_lem_5348]

structure Over (σ τ : AuxNs2746 K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.aux_decl_668 E.i
  aux_sym_8338 : ∀ γ, τ.B.aux_sym_8338 γ = (σ.B.aux_sym_8338 γ).aux_decl_668 E.i'
theorem aux_lem_27043 (σ : AuxNs2746 K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.aux_eq_lem_7663 σ.S.tgt.one _⟩
omit [IsAlgClosed K] in
theorem Over.aux_sym_10975 {σ τ : AuxNs2746 K p} {E : Ext σ.S τ.S} (h : Over σ τ E) {Y γ} (hY : σ.AuxNs346 Y γ) :
    τ.AuxNs346 (Y.aux_decl_668 E.i) γ :=
  ⟨h.X ▸ (aux_iff_lem_1316 E.i).2 hY.compat, h.aux_sym_8338 γ ▸ E.aux_sym_7052 hY.aux_sym_1814⟩

theorem aux_eq_lem_11031 (s : ℕ → AuxNs2746 K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : AuxNs2746 K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : AuxNs112 (s n).S.src.a), (Y.aux_decl_668 (E n).i).aux_decl_668 (L (n + 1)).i = Y.aux_decl_668 (L n).i := by
  obtain ⟨T, L, hL⟩ := aux_eq_lem_13631 (fun n => (s n).S) E
  have src : ∀ n (Y : AuxNs112 (s n).S.src.a), (Y.aux_decl_668 (E n).i).aux_decl_668 (L (n + 1)).i = Y.aux_decl_668 (L n).i := fun n Y =>
    congrArg Y.aux_decl_668 (aux_eq_lem_7105 (i := (E n).i.trans (L (n + 1)).i) (hL n).1)
  have tgt : ∀ n (Y : AuxNs112 (s n).S.tgt.a), (Y.aux_decl_668 (E n).i').aux_decl_668 (L (n + 1)).i' = Y.aux_decl_668 (L n).i' := fun n Y =>
    congrArg Y.aux_decl_668 (aux_eq_lem_7105 (i := (E n).i'.trans (L (n + 1)).i') (hL n).2)
  refine ⟨(s 0).push (L 0), L, fun n => ?_, src⟩
  induction n with
  | zero => exact aux_lem_27043 _ _
  | succ n ih => exact ⟨by rw [ih.X, (h n).X, src], fun γ => by rw [ih.aux_sym_8338, (h n).aux_sym_8338, tgt]⟩

end aux_sym_4249.aux_sym_1256.AuxNs1594
