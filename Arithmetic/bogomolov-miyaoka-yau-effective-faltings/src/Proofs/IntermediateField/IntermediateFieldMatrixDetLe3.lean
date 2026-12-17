import Proofs.IntermediateField.IntermediateFieldPolyTraceEqZero
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank3
import Proofs.IntermediateField.IntermediateFieldSubmoduleLinearMap
import Proofs.IntermediateField.IntermediateFieldPolyTrace2
import Proofs.IntermediateField.IntermediateFieldFilterNnreal6

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open Module AuxNs6291 IntermediateField AuxNs5946 AuxNs6225 AuxNs6225.AuxStruct29 AuxNs6225.AuxNs96
open scoped Classical

namespace AuxNs6802

theorem of_finset_lem_15 {k : Type} [Field k] [CharZero k] (T : Finset k) : ∃ l ≤ T.card, ((l : ℕ) : k) ∉ T := by
  obtain ⟨c, h1, h2⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T)
    (t := (Finset.range (T.card + 1)).image Nat.cast) (by rw [Finset.card_image_of_injective _ Nat.cast_injective]; simp)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h1
  exact ⟨l, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl), h2⟩

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K]

theorem choose (cl : AuxNs2638) (aux_sym_3501 : AuxNs6813.algHomDef_105) (pd : FinrankAlgHomFinsetStruct k K) (fd : FinrankStruct k K) {u : K} {n : ℕ}
    (hj : ∀ c, u ≠ algebraMap k K c) (hn : aux_sym_7568 k u ≤ n) : ∃ (l l' : ℕ) (X : Frame k K) (s : ℕ) (b : Fin s → k),
      l ≤ 2 * aux_sym_2928 k K + 4 * n ∧ l' ≤ 2 * aux_sym_2928 k K + 4 * n ∧ s ≤ 2 * aux_sym_2928 k K + 4 * n + 2 ∧ aux_sym_7568 k X.x ≤ n ∧
      X.x = l' + (u - l)⁻¹ ∧ AuxNs364 X b ∧ auxDef_12222 2 X b ∧ ∀ i, b i ≠ 0 := by
  have := AuxNs699.fld_2218 (k := k) K
  have aux_sym_5212 (X : Frame k K) (h : aux_sym_7568 k X.x ≤ n) : X.K.support.card ≤ 2 * aux_sym_2928 k K + 4 * n := by
    have := fd.aux_sym_5212 X
    rw [show {P | X.K P ≠ 0} = ↑X.K.support by ext; simp, Set.ncard_coe_finset] at this
    omega
  obtain ⟨D₀, h₀⟩ := cl.aux_sym_4124 k K _ hj
  let Z : Frame k K := ⟨u, D₀, h₀⟩
  obtain ⟨l, aux_sym_3452, hl⟩ := of_finset_lem_15 (Z.K.support.image fun y => y.val u)
  have h1 : u - l ≠ 0 := sub_ne_zero.mpr (by simpa using hj l)
  obtain ⟨D, hD⟩ := cl.aux_sym_4124 k K (u - l)⁻¹ fun c hc => hj (l + c⁻¹) (by simp [← hc])
  let Y : Frame k K := ⟨_, D, hD⟩
  have aux_sym_5730 : aux_sym_7568 k (u - l)⁻¹ ≤ n := (pd.inv _).trans_le (le_trans (by simpa using alg_hom_le_lem_23 pd u l) hn)
  obtain ⟨l', bl', hl'⟩ := of_finset_lem_15 (Y.K.support.image fun y => -y.val (u - l)⁻¹)
  let X : Frame k K := ⟨l' + (u - l)⁻¹, D, by rw [map_add, hD, D.map_natCast, zero_add]⟩
  have dX : aux_sym_7568 k X.x ≤ n := (pd.add _ _).trans (by
    have := pd.const l'
    rw [map_natCast] at this
    omega)
  let B : Finset k := {1, 2} ∪ (X.K.support.filter fun y => y.aux_decl_218 0 X.x).image fun y => y.val X.x
  have hB (c) : c ∈ B ↔ c = 1 ∨ c = 2 ∨ ∃ y : aux_sym_9762 k K, y.aux_decl_218 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = c := by
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
      Finsupp.mem_support_iff, or_assoc, and_assoc, and_left_comm]
  refine ⟨l, l', X, B.card, fun i => B.equivFin.symm i, aux_sym_3452.trans (Finset.card_image_le.trans (aux_sym_5212 Z hn)),
    bl'.trans (Finset.card_image_le.trans (aux_sym_5212 Y aux_sym_5730)), ?_, dX, rfl,
    ⟨Subtype.val_injective.comp B.equivFin.symm.injective,
    ?_, fun y h h' => ⟨B.equivFin ⟨_, (hB _).mpr (.inr (.inr ⟨y, h, h', rfl⟩))⟩, by simp⟩, fun y => ?_⟩,
    fun i => ?_, fun i h => ?_⟩
  · exact (Finset.card_union_le _ _).trans ((add_le_add Finset.card_le_two (Finset.card_image_le.trans
      ((Finset.card_filter_le _ _).trans (aux_sym_5212 X dX)))).trans_eq (add_comm _ _))
  · exact (Finset.card_pair (by norm_num : (1 : k) ≠ 2)).ge.trans (Finset.card_le_card Finset.subset_union_left)
  · refine cl.aux_sym_3120 k K y _ _ _ (y.aux_lem_27824 (m := 0) (by omega) (by simpa using y.aux_sym_1816 cl.fld_124 l')) (.inr ?_)
    rw [y.aux_eq_lem_15486 cl.aux_sym_7194 h1]
    by_contra h
    have h2 := (aux_sym_3501 k K Z y).2.2 1 (-l) one_ne_zero
    rw [one_smul, map_neg, map_natCast, ← sub_eq_add_neg] at h2
    change y.aux_sym_61 (u - l) ≠ 0 → Z.K y = y.aux_sym_61 (u - l) - 1 at h2
    exact hl (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr (by omega),
      (AuxNs346.aux_sym_4252 cl (.inr (by rw [map_natCast]; omega))).2⟩)
  · rcases (hB _).mp (B.equivFin.symm i).2 with h | h | h
    exacts [.inl ⟨1, one_le_two, by simpa using h⟩, .inl ⟨2, le_rfl, by simpa using h⟩, .inr h]
  · rcases (hB _).mp (B.equivFin.symm i).2 with h' | h' | ⟨y, aux_sym_2778, y2, h_step_28263⟩
    · exact one_ne_zero (h'.symm.trans h)
    · exact two_ne_zero (h'.symm.trans h)
    · have := (AuxNs346.aux_sym_60 cl ⟨aux_sym_2778, h_step_28263.trans h⟩ (.const cl (l' : k))).2
      exact hl' (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr y2, by simpa [X, neg_eq_iff_eq_neg] using this⟩)

theorem aux_lem_23228 (aux_sym_2765 : linearMapDef_100) {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : AuxNs364 X b) {z : Fin 2 → K} {w r N : ℕ}
    {f : Fin r → K} (hf : AuxNs146 X w f) (aux_sym_3644 : ∀ φ ∈ X.R w 0,
      (∀ J : ℕ × ℕ × ℕ, J ≤ (N, N, N) → (J.1 : k) ∉ Set.range b → aux_sym_7527 X z J φ = 0) → φ = 0) :
    ∃ J : Fin r → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧
      (Matrix.of fun i j => aux_sym_7527 X z (J j) (f i)).det ≠ 0 := by
  have lin (J : ℕ × ℕ × ℕ) (aux_sym_5952 : (J.1 : k) ∉ Set.range b) (a : Fin r → k) :
      aux_sym_7527 X z J (∑ i, a i • f i) = ∑ i, a i * aux_sym_7527 X z J (f i) := by
    obtain ⟨μ, hμ⟩ := aux_sym_2765 k K X s b hb z J w aux_sym_5952
    rw [← hμ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (AuxNs146.aux_sym_208 hf i)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hμ _ (AuxNs146.aux_sym_208 hf i), smul_eq_mul]
  let C : Set (Fin r → k) :=
    {c | ∃ J : ℕ × ℕ × ℕ, (J ≤ (N, N, N) ∧ (J.1 : k) ∉ Set.range b) ∧ c = fun i => aux_sym_7527 X z J (f i)}
  have top : Submodule.span k C = ⊤ := by
    by_contra h
    obtain ⟨l, aux_sym_7933, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    have h1 := Fintype.linearIndependent_iff.mp hf.1 (fun i => l fun j => if i = j then 1 else 0)
      (aux_sym_3644 _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (AuxNs146.aux_sym_208 hf i))
        fun J hN aux_sym_5952 => by
          have := hl (Submodule.subset_span ⟨J, ⟨hN, aux_sym_5952⟩, rfl⟩)
          rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
          rw [lin J aux_sym_5952]
          exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans this)
    exact aux_sym_7933 (LinearMap.ext fun x => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [h1])
  have ex := Submodule.exists_fun_fin_finrank_span_eq k C
  rw [show finrank k (Submodule.span k C) = r by rw [top]; simp] at ex
  obtain ⟨g, g1, -, g2⟩ := ex
  choose J aux_sym_5952 hg using g1
  refine ⟨J, aux_sym_5952, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp ?_)).ne_zero⟩
  convert g2 using 1
  exact funext fun j => (hg j).symm

end AuxNs6802

theorem aux_sym_6654 : auxDef_9084 := by
  intro o aux_sym_9502 _ _
  have cl := o.aux_sym_6199.aux_sym_5632
  have re := aux_sym_7686 cl o.val.aux_sym_3699
  have aux_sym_2765 := aux_lem_26790 cl o.val.aux_sym_3699 re
  have aux_sym_1403 := aux_lem_19644 o.term.aux_sym_6674 aux_sym_2765 (aux_lem_24244 cl o.val o.val.aux_sym_8986 re)
  refine ⟨fun p => (2 * p.2.1 + p.2.2 + 1) * (2 * p.1 ^ 2 + 2 * p.1) +
    (2 * p.2.1 + p.2.2 + 1) * ((2 * p.1 ^ 2 + 4 * p.1 + 2) * p.1) +
    (p.1 * (p.1 + p.1 * (2 * p.1 * p.1)) + p.1 * (p.1 + p.1 * (2 * p.1 * p.1))) +
    (2 * p.1 ^ 2 + 4 * p.1 + 2 + 2 * p.1), by fun_prop, ?_⟩
  intro K _ _ _ z G g n n₀ n₁ N ⟨hz, aux_sym_4746, aux_sym_10825, G2⟩ hg h2 h₀ h₁ hN
  dsimp only at hN
  have pd := aux_sym_9502.aux_sym_7568 aux_sym_7787 K
  have fd := aux_sym_9502.form aux_sym_7787 K
  obtain ⟨hn, aux_sym_10007, j, hj⟩ := aux_sym_9502.aux_sym_3472 aux_sym_7787 K z G n hz aux_sym_4746 G2 aux_sym_10825
  obtain ⟨l, l', X, s, b, aux_sym_3452, bl', bs, dX, hx, hb, hex, aux_sym_8036⟩ := AuxNs6802.choose cl o.aux_sym_6199.fld_2115 pd fd hj (hn j)
  replace bs : s ≤ 2 * n ^ 2 + 4 * n + 2 := by omega
  have key (w : ℕ) : ∃ e : Fin (dim g w) → K, w ∈ aux_decl_303 n₀ n₁ → AuxNs146 X w e ∧ ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ,
      (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : aux_sym_7787) ∉ Set.range b) ∧
        ∀ i j, aux_sym_7527 X z (J j) (e i) = if i = j then 1 else 0 := by
    by_cases hw : w ∈ aux_decl_303 n₀ n₁
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    obtain ⟨aux_sym_3055, aux_sym_2416⟩ := aux_le_lem_923 h₀ h₁ hw
    obtain ⟨f, hf⟩ := (aux_lem_44 o.aux_sym_10485 X hg h2).2 w aux_sym_3055
    obtain ⟨J, h3, h4⟩ := AuxNs6802.aux_lem_23228 (N := N) aux_sym_2765 hb hf fun φ hφ =>
      AuxNs6802.aux_sym_6958 pd cl o.val re hb hz hn dX hφ (fd.form X w φ hφ) (le_trans (by gcongr) hN)
    obtain ⟨⟨e, h5, aux_sym_10106⟩, -⟩ := (aux_sym_1403 aux_sym_7787 K X s b hb z w _ f hf).2 J (fun j => (h3 j).2) h4
    exact ⟨e, fun _ => ⟨h5, J, h3, aux_sym_10106⟩⟩
  choose e he using key
  have rk : aux_sym_377 X ≤ n := (pd.rank _ (alg_hom_ne_lem_3 X)).1.symm.trans_le dX
  have aux_sym_4494 : s * (2 * n₀ + n₁ + 1) * aux_sym_377 X ≤ (2 * n₀ + n₁ + 1) * ((2 * n ^ 2 + 4 * n + 2) * n) := by
    rw [mul_comm s, mul_assoc]
    gcongr
  exact ⟨X, s, b, e, fun i => (hex i).imp_left fun ⟨m, h, h'⟩ => ⟨m, by omega, h'⟩, ⟨h2, h₀, h₁⟩, hg,
    ⟨j, l, l', by omega, by omega, hx⟩, hb, aux_sym_8036, ⟨by unfold AuxNs3805; omega, le_rfl⟩, he⟩

end aux_sym_5167.aux_sym_7037
