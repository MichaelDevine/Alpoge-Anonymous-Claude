module

public import Proofs.Measure.MeasureZmodPrime127

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1594
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open AuxNs112
theorem aux_eq_lem_7105 {G : Type} [Group G] {M N : aux_sym_3844.{0} K} {a : AuxStruct247 G M} {b : AuxStruct247 G N}
    {i j : AuxNs651 a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨⟨f, _, _⟩, _, _⟩ := i
  obtain ⟨⟨g, _, _⟩, _, _⟩ := j
  obtain rfl : @f = @g := by
    funext ι _
    exact BoundedLatticeHom.ext (h ι)
  rfl
theorem nnreal_exists_of_measure_lem (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, measureNnrealDef p m (l n) := by
  obtain ⟨t, aux_sym_1270, htc, htd⟩ := (dense_biInter_of_isOpen (fun _ _ => isOpen_compl_singleton)
    (nnreal_of_measure_lem (p := p) m) fun x _ => dense_compl_singleton x).exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := htc.exists_eq_range htd.nonempty
  exact ⟨l, htd, fun n => not_not.1 fun h => Set.mem_iInter₂.1 (aux_sym_1270 ⟨n, rfl⟩) _ h rfl⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem aux_lem_23739 {σ : AuxNs2746 K p} {Y P γ δ} (hY : σ.AuxNs346 Y γ) (hP : σ.AuxNs346 P δ) (hc : AuxNs415 Y P)
    (hu : P.AuxNs5483) (h : AuxNs6722 (σ.B.aux_sym_8338 γ) (σ.B.aux_sym_8338 δ)) : AuxNs6722 Y P := by
  have e := hY.aux_sym_1814.aux_sym_258 hP.aux_sym_1814 hc
  have n : ∀ {Z γ}, σ.AuxNs346 Z γ → aux_sym_2804 ((σ.B.aux_sym_8338 γ).f 0) ^ 2 = aux_sym_2804 (Z.f 0) ^ 2 := fun h =>
    (aux_sym_2604 _).symm.trans ((h.aux_sym_1814.aux_sym_258 h.aux_sym_1814 (aux_sym_9629 _)).2.trans (aux_sym_2604 _))
  have hS : Y.S = (σ.B.aux_sym_8338 γ).S := (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1
    ((σ.aux_lem_8327 hY).trans (σ.B.aux_eq_lem_741 σ.S.tgt.one γ).symm)
  refine ⟨hc, hu, hS.trans (h.eq.trans ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_))⟩
  rw [← aux_sym_10411, ← aux_sym_10411, aux_lem_21209 hc, aux_lem_21209 e.1, e.2, n hY, n hP]
structure Over (σ τ : AuxNs2746 K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.aux_decl_668 E.i
  aux_sym_8338 : ∀ γ, τ.B.aux_sym_8338 γ = (σ.B.aux_sym_8338 γ).aux_decl_668 E.i'
theorem aux_lem_27043 (σ : AuxNs2746 K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.aux_eq_lem_7663 σ.S.tgt.one E.i'⟩
omit [IsAlgClosed K] in
theorem Over.aux_sym_10975 {σ τ : AuxNs2746 K p} {E : Ext σ.S τ.S} (h : Over σ τ E) {Y γ} (hY : σ.AuxNs346 Y γ) :
    τ.AuxNs346 (Y.aux_decl_668 E.i) γ :=
  ⟨by rw [h.X]; exact (aux_iff_lem_1316 E.i).2 hY.compat, by rw [h.aux_sym_8338]; exact E.aux_sym_7052 hY.aux_sym_1814⟩
theorem aux_eq_lem_11031 (s : ℕ → AuxNs2746 K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : AuxNs2746 K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : AuxNs112 (s n).S.src.a), (Y.aux_decl_668 (E n).i).aux_decl_668 (L (n + 1)).i = Y.aux_decl_668 (L n).i := by
  obtain ⟨T, L, hL⟩ := aux_eq_lem_13631 (fun n => (s n).S) E
  have k n : (E n).i.trans (L (n + 1)).i = (L n).i ∧ (E n).i'.trans (L (n + 1)).i' = (L n).i' :=
    ⟨aux_eq_lem_7105 (hL n).1, aux_eq_lem_7105 (hL n).2⟩
  have hX n : (s n).X.aux_decl_668 (L n).i = (s 0).X.aux_decl_668 (L 0).i ∧
      ∀ γ, ((s n).B.aux_sym_8338 γ).aux_decl_668 (L n).i' = ((s 0).B.aux_sym_8338 γ).aux_decl_668 (L 0).i' := by
    induction n with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ n ih =>
      exact ⟨by rw [(h n).X, ← ih.1, ← (k n).1]; rfl,
        fun γ => by rw [(h n).aux_sym_8338, ← ih.2, ← (k n).2]; rfl⟩
  exact ⟨(s 0).push (L 0), L, fun n => ⟨(hX n).1.symm, fun γ =>
    ((s 0).B.aux_eq_lem_7663 (s 0).S.tgt.one (L 0).i' γ).trans ((hX n).2 γ).symm⟩,
    fun n Y => congrArg Y.aux_decl_668 (k n).1⟩

end aux_sym_4249.aux_sym_1256.AuxNs1594
