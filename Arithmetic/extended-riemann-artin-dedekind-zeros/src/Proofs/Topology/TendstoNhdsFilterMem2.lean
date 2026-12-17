module
public import Proofs.Topology.FilterEnnrealEq

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D]


namespace TendstoNhdsNs

theorem mem_of_tendsto_nhds_lem_5 {T : aux_sym_223} {ι : Type} [Fintype ι] (X : ℕ → T.Sub ι) (Y : T.Sub ι)
    (hX : ∀ n, X n ∈ T.C ι) (h : Tendsto (fun n => T.rel (X n) Y + T.rel Y (X n)) atTop (𝓝 0)) :
    Y ∈ T.C ι := by
  have ho : T.o.pow ι ∈ T.C ι := aux_sym_223.aux_mem_lem_2553
  have hw : ∀ A A' P : T.Sub ι, T.rel (A ⊔ P) (A' ⊔ P) ≤ T.rel A A' := fun A A' P => by
    rw [aux_eq_lem_12186 A (le_sup_right : P ≤ A' ⊔ P)]
    exact aux_le_lem_3213 A le_sup_left
  have h_step_3053 : ∀ N : ℕ, Y ⊔ T.aux_sym_9569 N (T.o.pow ι) ∈ T.L ι := by
    intro N
    refine T.closed (fun n => X n ⊔ T.aux_sym_9569 N (T.o.pow ι)) _ (fun n => T.fld_2495 N _ (hX n)) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      (fun n => add_le_add (hw _ _ _) (hw _ _ _))
  have hcomp : ∀ n : ℕ, Y ⊔ T.aux_sym_9569 n (T.o.pow ι) =
      (Y ⊔ T.aux_sym_9569 (n + 1 : ℕ) (T.o.pow ι)) ⊔ T.aux_sym_9569 n (T.o.pow ι) := by
    intro n
    rw [sup_assoc, sup_eq_right.2 (aux_sym_223.aux_sym_9837 (by exact_mod_cast Nat.le_succ n) ho)]
  obtain ⟨Y', hY', h_step_50334⟩ := T.limit (fun n => Y ⊔ T.aux_sym_9569 n (T.o.pow ι)) h_step_3053 hcomp
  have h_step_49362 : ∀ n : ℕ, Y' ⊔ T.aux_sym_9569 n (T.o.pow ι) = Y ⊔ T.aux_sym_9569 n (T.o.pow ι) := h_step_50334
  have hb1 : ∀ n, T.rel Y' (X n) ≤ T.rel Y (X n) := fun n => by
    rw [T.aux_sym_3789 Y' hY' (X n) (hX n)]
    refine iSup_le fun φ => ?_
    rw [sup_right_comm, h_step_49362 φ, sup_right_comm, sup_assoc, aux_eq_lem_2032]
    exact aux_le_lem_3213 Y le_sup_left
  have hb2 : ∀ n, T.rel (X n) Y' ≤ T.rel (X n) Y := fun n => by
    rw [T.aux_sym_3789 (X n) (hX n) Y' hY']
    refine iSup_le fun φ => ?_
    rw [sup_assoc, h_step_49362 φ, aux_eq_lem_2032]
    exact aux_le_lem_3213 (X n) le_sup_left
  have h1 : T.rel Y' Y ≤ 0 := ge_of_tendsto' h fun n =>
    calc T.rel Y' Y ≤ T.rel Y' (X n) + T.rel (X n) Y := T.aux_le_lem_7259 _ _ _
      _ ≤ T.rel Y (X n) + T.rel (X n) Y := add_le_add (hb1 n) le_rfl
      _ = T.rel (X n) Y + T.rel Y (X n) := add_comm _ _
  have h2 : T.rel Y Y' ≤ 0 := ge_of_tendsto' h fun n =>
    calc T.rel Y Y' ≤ T.rel Y (X n) + T.rel (X n) Y' := T.aux_le_lem_7259 _ _ _
      _ ≤ T.rel Y (X n) + T.rel (X n) Y := add_le_add le_rfl (hb2 n)
      _ = T.rel (X n) Y + T.rel Y (X n) := add_comm _ _
  have e : Y = Y' := le_antisymm (T.strict (le_antisymm h2 bot_le)) (T.strict (le_antisymm h1 bot_le))
  rw [e]
  exact hY'

end TendstoNhdsNs

namespace AuxNs1813
variable {T : aux_sym_223} {ω : Module.Basis D ℤ O} {f : ℕ} {h_step_21536 : AuxNs5775 T ω f} {B : AuxNs3670 T ω f}

theorem mem_of_tendsto_nhds_lem_10 (hf : 0 < f) {ι : Type} [Fintype ι] (A : ℕ → h_step_21536.Q.toAuxStruct26.Sub ι) (A' : h_step_21536.Q.toAuxStruct26.Sub ι)
    (hA : ∀ n, A n ∈ aux_sym_2153 h_step_21536 B ι)
    (h : Tendsto (fun n => h_step_21536.Q.rel (A n) A' + h_step_21536.Q.rel A' (A n)) atTop (𝓝 0)) : A' ∈ aux_sym_2153 h_step_21536 B ι := by
  have hT : Tendsto (fun n => T.rel (h_step_21536.J ι (A n)) (h_step_21536.J ι A') + T.rel (h_step_21536.J ι A') (h_step_21536.J ι (A n)))
      atTop (𝓝 0) := by
    simp_rw [h_step_21536.ennreal_nnreal_fld, ← mul_add]
    simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.natCast_ne_top f))
  have hC : h_step_21536.J ι A' ∈ T.C (ι × D) := TendstoNhdsNs.mem_of_tendsto_nhds_lem_5 _ _ (fun n => (hA n).1.1) hT
  have hIn : B.AuxStruct101 (h_step_21536.J ι A') := by
    show Tendsto (fun φ : ℝ => T.rel (h_step_21536.J ι A') (T.aux_sym_9569 (-φ) (B.u ι))) atTop (𝓝 0)
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) (ε / 2) (ENNReal.half_pos hε.ne')).exists
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hA n).1.2) (ε / 2) (ENNReal.half_pos hε.ne')] with φ hφ
    calc T.rel (h_step_21536.J ι A') (T.aux_sym_9569 (-φ) (B.u ι))
        ≤ T.rel (h_step_21536.J ι A') (h_step_21536.J ι (A n)) + T.rel (h_step_21536.J ι (A n)) (T.aux_sym_9569 (-φ) (B.u ι)) := T.aux_le_lem_7259 _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (le_add_self.trans hn) hφ
      _ = ε := ENNReal.add_halves ε
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) 1 zero_lt_one).exists
  refine ⟨⟨hC, hIn⟩, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(hA n).2, ?_⟩)
    (T.aux_le_lem_7259 _ (h_step_21536.J ι (A n)) _)⟩
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hn)

theorem aux_eq_lem_12827 (hf : 0 < f) {ι : Type} [Fintype ι] (S : ℕ → h_step_21536.Q.toAuxStruct26.Sub ι) (hS : ∀ n, S n ∈ aux_sym_2153 h_step_21536 B ι)
    (h : ∀ n : ℕ, S n = S (n + 1) ⊔ aux_sym_1940 h_step_21536 (n : ℝ) ((h_step_21536.aux_sym_7042 B).pow ι)) :
    ∃ S' ∈ aux_sym_2308 h_step_21536 B ι, ∀ n : ℕ, S' ⊔ aux_sym_1940 h_step_21536 (n : ℝ) ((h_step_21536.aux_sym_7042 B).pow ι) = S n := by
  classical
  have ho : T.o.pow (ι × D) ∈ T.C (ι × D) := aux_sym_223.aux_mem_lem_2553
  have hu := B.aux_lem_7351 (κ := ι)
  have hu' := B.aux_mem_lem_1104 (κ := ι)
  have h_step_32548 : B.u' ι ≤ T.o.pow (ι × D) := (le_sup_right : B.u' ι ≤ B.u ι ⊔ B.u' ι).trans (B.sup ι).le
  have hXC : ∀ n, h_step_21536.J ι (S n) ∈ T.C (ι × D) := fun n => (hS n).1.1
  have h_step_5973 : ∀ n, B.AuxStruct101 (h_step_21536.J ι (S n)) := fun n => (hS n).1.2
  have hX : ∀ n : ℕ, h_step_21536.J ι (S n) = h_step_21536.J ι (S (n + 1)) ⊔ T.aux_sym_9569 n (B.u ι) := fun n => by
    rw [h n, h_step_21536.aux_eq_lem_515, aux_eq_lem_14047]
  have hanti : ∀ n, h_step_21536.J ι (S n) ≤ h_step_21536.J ι (S 0) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ k ih => exact (le_sup_left.trans (hX k).ge).trans ih
  have h_step_44003 : ∀ N : ℕ, h_step_21536.J ι (S N) ⊔ T.aux_sym_9569 N (B.u' ι) ∈ T.L (ι × D) := by
    intro N
    have h_step_16762 : h_step_21536.J ι (S N) ⊔ T.aux_sym_9569 N (B.u' ι) ∈ T.C (ι × D) := (T.C _).sup_mem (hXC N) (T.aux_sym_7336 _ _ hu')
    refine (aux_sym_223.aux_iff_lem_990 h_step_16762).2 ?_
    rw [← B.sup ι]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (aux_le_lem_3682 _ _ _)
    · exact ne_top_of_le_ne_top (hS N).2 (aux_le_lem_3213 _ le_sup_left)
    · refine ne_top_of_le_ne_top ?_ (aux_le_lem_3213 _ le_sup_right)
      rw [(B.pure' ι).aux_eq_lem_9031 (Nat.cast_nonneg N)]
      exact ENNReal.ofReal_ne_top
  have hcomp : ∀ n : ℕ, h_step_21536.J ι (S n) ⊔ T.aux_sym_9569 n (B.u' ι) =
      (h_step_21536.J ι (S (n + 1)) ⊔ T.aux_sym_9569 (n + 1 : ℕ) (B.u' ι)) ⊔ T.aux_sym_9569 n (T.o.pow (ι × D)) := by
    intro n
    rw [B.aux_eq_lem_2090, hX n]
    have hle : T.aux_sym_9569 ((n + 1 : ℕ) : ℝ) (B.u' ι) ≤ T.aux_sym_9569 n (B.u' ι) :=
      aux_sym_223.aux_sym_9837 (by exact_mod_cast Nat.le_succ n) hu'
    apply le_antisymm
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
        (le_sup_right.trans le_sup_right)
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (hle.trans le_sup_right))
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  obtain ⟨U, h_step_50695, h_step_46199⟩ := T.limit (fun N => h_step_21536.J ι (S N) ⊔ T.aux_sym_9569 N (B.u' ι)) h_step_44003 hcomp
  have h_step_18292 : ∀ n : ℕ, U ⊔ T.aux_sym_9569 n (T.o.pow (ι × D)) = h_step_21536.J ι (S n) ⊔ T.aux_sym_9569 n (B.u' ι) := h_step_46199
  have h_step_23455 : U ≤ h_step_21536.J ι (S 0) := by
    refine aux_sym_223.aux_le_lem_7928 h_step_50695 (hXC 0) fun φ => ?_
    calc U ≤ U ⊔ T.aux_sym_9569 φ (T.o.pow (ι × D)) := le_sup_left
      _ = h_step_21536.J ι (S φ) ⊔ T.aux_sym_9569 φ (B.u' ι) := h_step_18292 φ
      _ ≤ h_step_21536.J ι (S 0) ⊔ T.aux_sym_9569 φ (T.o.pow (ι × D)) :=
        sup_le_sup (hanti φ) ((aux_sym_223.aux_sym_4375 _ hu' ho).2 h_step_32548)
  have h_step_53467 : B.AuxStruct101 U := AuxNs3670.AuxStruct101.mono B (h_step_5973 0) h_step_23455
  have h_step_48043 : auxDef_13445 T ω U := fun a => by
    have h_step_28911 : ∀ φ : ℕ, auxDef_13445 T ω (h_step_21536.J ι (S φ) ⊔ T.aux_sym_9569 φ (B.u' ι)) := fun φ =>
      aux_lem_26153 T ω (h_step_21536.aux_lem_30144 _) (aux_lem_17426 hu' (B.fld_650 ι) _)
    refine aux_sym_223.aux_le_lem_7928 (T.matrix_fld_28 _ _ h_step_50695) h_step_50695 fun φ => ?_
    calc matrixDef_268 T ω a U ≤ matrixDef_268 T ω a (h_step_21536.J ι (S φ) ⊔ T.aux_sym_9569 φ (B.u' ι)) :=
          AuxStruct26.Sub.aux_lem_91 _ (le_sup_left.trans (h_step_18292 φ).le)
      _ ≤ h_step_21536.J ι (S φ) ⊔ T.aux_sym_9569 φ (B.u' ι) := h_step_28911 φ a
      _ = U ⊔ T.aux_sym_9569 φ (T.o.pow (ι × D)) := (h_step_18292 φ).symm
  have h_step_20974 : ∀ n : ℕ, U ⊔ T.aux_sym_9569 n (B.u ι) = h_step_21536.J ι (S n) := by
    intro n
    have h_step_37114 : B.AuxStruct101 (U ⊔ T.aux_sym_9569 n (B.u ι)) :=
      AuxNs3670.AuxStruct101.aux_decl_213 B h_step_53467 (AuxNs3670.AuxStruct101.aux_sym_9569 B hu (AuxNs3670.aux_lem_20516 B) _)
    have he : U ⊔ T.aux_sym_9569 n (B.u ι) ⊔ T.aux_sym_9569 n (B.u' ι) = h_step_21536.J ι (S n) ⊔ T.aux_sym_9569 n (B.u' ι) := by
      rw [sup_assoc, ← B.aux_eq_lem_2090, h_step_18292]
    have h1 := AuxNs3670.aux_eq_lem_11163 B h_step_37114 (h_step_5973 n) (n : ℝ)
    have h2 := AuxNs3670.aux_eq_lem_11163 B (h_step_5973 n) h_step_37114 (n : ℝ)
    rw [he, T.aux_sym_7315 (le_refl (h_step_21536.J ι (S n) ⊔ T.aux_sym_9569 n (B.u' ι)))] at h1 h2
    exact le_antisymm (T.strict h1.symm) (T.strict h2.symm)
  have aux_sym_5952 : h_step_21536.J ι (h_step_21536.auxDef_13705 U) = U := h_step_21536.aux_eq_lem_2246 h_step_48043
  refine ⟨h_step_21536.auxDef_13705 U, ?_, fun n => ?_⟩
  · refine ⟨?_, ?_⟩ <;> rw [aux_sym_5952]
    exacts [h_step_50695, h_step_53467]
  · apply (h_step_21536.J ι).injective
    rw [h_step_21536.aux_eq_lem_515, aux_eq_lem_14047, aux_sym_5952, h_step_20974 n]

end AuxNs1813

end aux_sym_9833.Field
