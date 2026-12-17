module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
open MvPolynomial

namespace MvpolyPolyNs8

def algHomDef_194 : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199 := renameEquiv ℚ (Equiv.swap 0 1)

lemma aux_eq_lem_7443 (z : ℚ × ℚ) : aux_sym_3472 algHomDef_194 z = (z.2, z.1) := by
  simp [aux_sym_3472, algHomDef_194, ev]

lemma aux_eq_zero_lem_1872 : aux_sym_3472 algHomDef_194 0 = 0 := by
  simp [aux_eq_lem_7443]

lemma aux_eq_lem_12874 (f : aux_sym_3199) : algHomDef_194 (algHomDef_194 f) = f := by
  simp only [algHomDef_194, renameEquiv_apply, rename_rename]
  convert rename_id_apply f
  ext i
  simp

lemma mvpoly_eq_lem_24 (f : aux_sym_3199) : (algHomDef_194 f).totalDegree = f.totalDegree := by
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  have h := totalDegree_rename_le (Equiv.swap (0 : Fin 2) 1) (algHomDef_194 f)
  rwa [show rename (Equiv.swap (0 : Fin 2) 1) (algHomDef_194 f) = f from aux_eq_lem_12874 f] at h

lemma aux_eq_lem_13978 (f : aux_sym_3199) : (algHomDef_194 f).degreeOf 0 = f.degreeOf 1 := by
  have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
  simpa [algHomDef_194] using h

lemma sum_lem_2 (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma mvpoly_lem_144 {f : aux_sym_3199} (hf : f ≠ 0) : AuxNs103 f 1 f.totalDegree := by
  refine ⟨fun m hm => ?_, ?_⟩
  · have h := le_totalDegree hm
    rw [sum_lem_2] at h
    simp only [wt, mul_one]
    exact_mod_cast h
  · have aux_sym_8036 : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, support_eq_empty])
    obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_sup f.support aux_sym_8036 (fun s => s.sum fun _ e => e)
    refine ⟨m, hm, ?_⟩
    rw [totalDegree, h, sum_lem_2]
    simp [wt]

lemma aux_ne_zero_lem_1045 {g : aux_sym_3199} {lam μ : ℚ} (h : AuxNs103 g lam μ) : g ≠ 0 := by
  rintro rfl
  obtain ⟨m, hm, -⟩ := h.2
  simp at hm

lemma aux_iff_lem_992 {z : ℚ × ℚ} {κ c : ℝ} :
    z ∈ AuxNs6656 1 κ c ↔ 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * z.2 ∧ c < z.2 := by
  simp [AuxNs6656]

lemma aux_iff_lem_1409 {z : ℚ × ℚ} {a κ c : ℝ} :
    z ∈ auxDef_6577 1 a κ c ↔ |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧ c < z.2 := by
  simp [auxDef_6577]

lemma aux_lem_5834 {f : aux_sym_3199} (h : f.degreeOf 1 ≤ 1) : auxDef_12235 f aux_sym_5642 := by
  refine ⟨algHomDef_194, 0, aux_eq_zero_lem_1872, by rw [aux_eq_lem_13978]; exact h,
    fun c hc => ⟨0, fun t ht => ?_⟩⟩
  rw [aux_eq_lem_7443]
  exact ⟨hc.le, ht.le⟩

lemma aux_lem_18127 {lam : ℚ} {a κ κ' c c' : ℝ} (hκ : κ ≤ κ') (hc : c' ≤ c) (hc0 : 0 ≤ c) :
    auxDef_6577 lam a κ c ⊆ auxDef_6577 lam a κ' c' := by
  rintro z ⟨h1, h2⟩
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg (by linarith) _)),
    hc.trans_lt h2⟩

lemma mem_of_finset_lem_80 (hL : auxDef_6153) (f : aux_sym_3199) {ι : Type*} (R : Finset ι) (T : ι → Set (ℚ × ℚ))
    (h : ∀ a ∈ R, auxDef_10555 f (T a)) : auxDef_10555 f (⋃ a ∈ R, T a) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    exact (hL f).1 _ _ (by simp) ((hL f).2.2 0).1
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hL f).2.1 _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma of_finset_lem_255 (hL : auxDef_6153) (f : aux_sym_3199) (lam : ℚ) (R : Finset ℝ)
    (h : ∀ a ∈ R, AuxNs3832 (auxDef_6577 lam a) (auxDef_10555 f)) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ ∀ a ∈ R, auxDef_10555 f (auxDef_6577 lam a κ c) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨κ, c, hκ, hc, hs⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    obtain ⟨h_step_32703, aux_sym_741, h_step_21035, hca, hA⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨min κ h_step_32703, max c aux_sym_741, lt_min hκ h_step_21035, lt_max_of_lt_left hc, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact (hL f).1 _ _ (aux_lem_18127 (min_le_right _ _) (le_max_right _ _)
        (le_max_of_le_right hca.le)) hA
    · exact (hL f).1 _ _ (aux_lem_18127 (min_le_left _ _) (le_max_left _ _)
        (le_max_of_le_left hc.le)) (hs b hb)

end MvpolyPolyNs8

open MvpolyPolyNs8 in
theorem aux_sym_8357 : auxDef_3454 := by
  intro hL hA hM hT hS h_step_22743 f hf
  by_cases aux_sym_2720 : AuxNs5216 f aux_sym_5642
  · exact Or.inr aux_sym_2720
  left
  by_cases hd : f.degreeOf 1 ≤ 1
  · exact absurd (Or.inl (aux_lem_5834 hd)) aux_sym_2720
  have aux_sym_5488 : 2 ≤ f.degreeOf 1 := by omega
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have htop : AuxNs103 f 1 (f.totalDegree : ℚ) := mvpoly_lem_144 aux_sym_706
  obtain ⟨h_step_29649, c1, h_step_9480, hc1, h1⟩ : AuxNs3832 (AuxNs6656 1) (auxDef_10555 f) := by
    have hsub : AuxNs3832 (AuxNs6656 1) (· ⊆ aux_sym_5642) := ⟨1, 1, one_pos, one_pos, fun z hz => by
      rw [aux_iff_lem_992] at hz
      have h0 : (0 : ℝ) ≤ z.2 := by linarith [hz.2.2]
      exact ⟨hz.1.le, by exact_mod_cast h0⟩⟩
    rcases h_step_22743 f 1 aux_sym_706 one_pos aux_sym_5642 hsub (Or.inl ⟨hf, le_rfl⟩) with h | h | h
    · exact h
    · exact absurd h aux_sym_2720
    · exact absurd ⟨hf, le_rfl⟩ h.1
  obtain ⟨h_step_34223, c2, h_step_38926, aux_sym_514, h2⟩ : AuxNs3832 (AuxNs6656 1) (auxDef_10555 (algHomDef_194 f)) := by
    have hg0 : algHomDef_194 f ≠ 0 := by
      intro h
      exact aux_sym_706 (by simpa using congrArg algHomDef_194.symm h)
    have hgd : 3 ≤ (algHomDef_194 f).totalDegree := by rwa [mvpoly_eq_lem_24]
    have hsub : AuxNs3832 (AuxNs6656 1) (· ⊆ aux_sym_3472 algHomDef_194 ⁻¹' aux_sym_5642) := ⟨1, 1, one_pos, one_pos, fun z hz => by
      rw [aux_iff_lem_992] at hz
      have h0 : (0 : ℝ) ≤ z.2 := by linarith [hz.2.2]
      rw [Set.mem_preimage, aux_eq_lem_7443]
      exact ⟨by exact_mod_cast h0, hz.1.le⟩⟩
    rcases h_step_22743 _ 1 hg0 one_pos _ hsub (Or.inl ⟨hgd, le_rfl⟩) with h | h | h
    · exact h
    · exact absurd ((hT algHomDef_194 f aux_sym_5642 aux_eq_zero_lem_1872).2.2.2.2.2.1 h) aux_sym_2720
    · exact absurd ⟨hgd, le_rfl⟩ h.1
  have h2' : auxDef_10555 f (aux_sym_3472 algHomDef_194 '' AuxNs6656 1 h_step_34223 c2) :=
    (hT algHomDef_194 f (AuxNs6656 1 h_step_34223 c2) aux_eq_zero_lem_1872).2.2.2.2.2.2
      (fun z => ⟨(z.2, z.1), by simp [aux_eq_lem_7443]⟩) h2
  set p := (aux_decl_391 f 1 (f.totalDegree : ℚ)).map (algebraMap ℚ ℝ)
  set R := p.roots.toFinset.filter (fun a => 0 < a ∧ 0 < aux_sym_199 f 1 (f.totalDegree : ℚ) a) with hR
  have h_step_26250 : ∀ a : ℝ, 0 < a → 0 < aux_sym_199 f 1 (f.totalDegree : ℚ) a → a ∈ R := by
    intro a ha hm
    have hm' := hm
    simp only [aux_sym_199] at hm'
    rw [Polynomial.rootMultiplicity_pos'] at hm'
    rw [hR, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots']
    exact ⟨hm', ha, hm⟩
  have h_step_22064 : ∀ a ∈ R, AuxNs3832 (auxDef_6577 1 a) (auxDef_10555 f) := by
    intro a ha
    obtain ⟨-, ha0, hm⟩ := Finset.mem_filter.1 ha
    have hsub : AuxNs3832 (auxDef_6577 1 a) (· ⊆ aux_sym_5642) := ⟨a / 2, 1, by positivity, one_pos, fun z hz => by
      rw [aux_iff_lem_1409] at hz
      have h' := (abs_le.1 hz.1).1
      have aux_sym_6589 : (0 : ℝ) < z.2 := by linarith [hz.2]
      have hav : 0 < a / 2 * (z.2 : ℝ) := by positivity
      have hu : (0 : ℝ) ≤ z.1 := by linarith
      exact ⟨by exact_mod_cast hu, by exact_mod_cast aux_sym_6589.le⟩⟩
    rcases hS f 1 _ a aux_sym_5642 htop one_pos ha0 hm hsub hf aux_sym_5488 (Or.inl le_rfl)
      (fun g n ν hg hn _ _ => h_step_22743 g n (aux_ne_zero_lem_1045 hg) (by exact_mod_cast hn)) with h | h
    · exact h
    · exact absurd h aux_sym_2720
  obtain ⟨h_step_965, aux_sym_10146, h_step_28503, hc3, h3⟩ := of_finset_lem_255 hL f 1 R h_step_22064
  have h_step_54981 : auxDef_10555 f (⋃ a ∈ R, auxDef_6577 1 a h_step_965 aux_sym_10146) := mem_of_finset_lem_80 hL f R _ h3
  set A : ℚ := (⌈1 / h_step_34223⌉₊ : ℚ) with h_step_53407
  have hA1 : 1 / h_step_34223 ≤ (A : ℝ) := by
    rw [h_step_53407, Rat.cast_natCast]
    exact Nat.le_ceil _
  have h_step_37854 : (0 : ℝ) ≤ A := by
    rw [h_step_53407, Rat.cast_natCast]
    positivity
  have hκ : 0 < min h_step_29649 h_step_965 := lt_min h_step_9480 h_step_28503
  obtain ⟨aux_sym_10046, h_step_8279, hdom⟩ := hA f 1 _ (min h_step_29649 h_step_965) A htop one_pos hκ
  have h4 : auxDef_10555 f
      (AuxNs6656 1 A aux_sym_10046 \ (AuxNs6656 1 (min h_step_29649 h_step_965) aux_sym_10046 ∪ auxDef_8276 f 1 f.totalDegree (min h_step_29649 h_step_965) aux_sym_10046)) := by
    refine hM f _ hdom (fun z hz => ?_) hf aux_sym_5488 (Or.inr ⟨A, fun z hz => ?_⟩)
    · have hz' := aux_iff_lem_992.1 hz.1
      have aux_sym_6589 : (0 : ℝ) < z.2 := by linarith [hz'.2.2]
      exact ⟨hz'.1, by exact_mod_cast aux_sym_6589⟩
    · have hz' := (aux_iff_lem_992.1 hz.1).2.1
      exact_mod_cast hz'
  set n : ℕ := ⌈max (max c1 c2) (max aux_sym_10146 aux_sym_10046)⌉₊
  have hnr : max (max c1 c2) (max aux_sym_10146 aux_sym_10046) ≤ (n : ℝ) := Nat.le_ceil _
  have hn1 : c1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnr
  have hn2 : c2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnr
  have hn3 : aux_sym_10146 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnr
  have h_step_29335 : aux_sym_10046 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnr
  have hcov : aux_sym_5642 ⊆ {z : ℚ × ℚ | |z.1| ≤ n} ∪ {z | |z.2| ≤ n} ∪ AuxNs6656 1 h_step_29649 c1 ∪
      aux_sym_3472 algHomDef_194 '' AuxNs6656 1 h_step_34223 c2 ∪
      (AuxNs6656 1 A aux_sym_10046 \ (AuxNs6656 1 (min h_step_29649 h_step_965) aux_sym_10046 ∪ auxDef_8276 f 1 f.totalDegree (min h_step_29649 h_step_965) aux_sym_10046)) ∪
      ⋃ a ∈ R, auxDef_6577 1 a h_step_965 aux_sym_10146 := by
    rintro z ⟨hu, aux_sym_6589⟩
    simp only [Set.mem_union]
    by_cases hu' : z.1 ≤ n
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (show |z.1| ≤ n by rwa [abs_of_nonneg hu])))))
    by_cases hv' : z.2 ≤ n
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (show |z.2| ≤ n by rwa [abs_of_nonneg aux_sym_6589])))))
    have aux_sym_9599 : (n : ℝ) < z.1 := by exact_mod_cast not_le.1 hu'
    have h_step_714 : (n : ℝ) < z.2 := by exact_mod_cast not_le.1 hv'
    have hu0 : (0 : ℝ) < z.1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have aux_sym_10642 : (0 : ℝ) < z.2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    by_cases h31 : (z.1 : ℝ) ≤ h_step_29649 * z.2
    · exact Or.inl (Or.inl (Or.inl (Or.inr
        (aux_iff_lem_992.2 ⟨by exact_mod_cast hu0, h31, by linarith⟩))))
    by_cases h42 : (z.2 : ℝ) ≤ h_step_34223 * z.1
    · refine Or.inl (Or.inl (Or.inr ⟨(z.2, z.1),
        aux_iff_lem_992.2 ⟨by exact_mod_cast aux_sym_10642, h42, by simp; linarith⟩,
        by simp [aux_eq_lem_7443]⟩))
    by_cases h_step_5714 : z ∈ auxDef_8276 f 1 f.totalDegree (min h_step_29649 h_step_965) aux_sym_10046
    · obtain ⟨a, ha, hm, hza⟩ := h_step_5714
      rw [aux_iff_lem_1409] at hza
      refine Or.inr (Set.mem_iUnion₂.2 ⟨a, h_step_26250 a ha hm, aux_iff_lem_1409.2 ⟨?_, by linarith⟩⟩)
      exact hza.1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) aux_sym_10642.le)
    · refine Or.inl (Or.inr ⟨aux_iff_lem_992.2 ⟨by exact_mod_cast hu0, ?_, by linarith⟩, ?_⟩)
      · have hk : 1 ≤ (A : ℝ) * h_step_34223 := by rwa [div_le_iff₀ h_step_38926] at hA1
        have hlt : h_step_34223 * (z.1 : ℝ) < z.2 := lt_of_not_ge h42
        calc (z.1 : ℝ) ≤ (A * h_step_34223) * z.1 := le_mul_of_one_le_left hu0.le hk
          _ = A * (h_step_34223 * z.1) := by ring
          _ ≤ A * z.2 := mul_le_mul_of_nonneg_left hlt.le h_step_37854
      · rintro (hz | hz)
        · have hz' := (aux_iff_lem_992.1 hz).2.1
          have : (min h_step_29649 h_step_965) * (z.2 : ℝ) ≤ h_step_29649 * z.2 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) aux_sym_10642.le
          exact h31 (by linarith)
        · exact h_step_5714 hz
  refine (hL f).1 _ _ hcov ?_
  exact (hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _
    ((hL f).2.2 n).1 ((hL f).2.2 n).2) h1) h2') h4) h_step_54981

end aux_sym_5167.AuxNs288.AuxNs4518
