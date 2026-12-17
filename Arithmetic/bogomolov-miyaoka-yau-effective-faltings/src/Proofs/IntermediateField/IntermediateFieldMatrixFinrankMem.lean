import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_4800

variable {L : Type} [Field L] (S : AuxNs5357 L) (w : S.aux_sym_10325 → ℚ)

theorem aux_mem_lem_1490 {β : S.aux_sym_10325} (h : β ∈ S.aux_decl_114) : S.aux_sym_2786 β ∈ S.aux_decl_114 := by
  simp only [AuxNs5357.aux_decl_114, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
  rw [S.aux_sym_5386]
  exact fun e => h e.symm

def aux_sym_2369 : (S.ι → ℚ) →ₗ[ℚ] (S.ι → ℚ) where
  toFun h i := ∑ β ∈ S.aux_decl_114 with β.1 = i, w β * (h β.1 - h (S.aux_sym_2786 β).1)
  map_add' h g := by
    funext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ => by ring
  map_smul' c h := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring

def aux_decl_350 : (S.ι → ℚ) →ₗ[ℚ] ℚ where
  toFun e := ∑ i, e i
  map_add' e f := by simp [Finset.sum_add_distrib]
  map_smul' c e := by simp [Finset.mul_sum]

theorem sum_eq_lem_703 (h : S.ι → ℚ) (i : S.ι) :
    aux_sym_2369 S w h i = ∑ β ∈ S.aux_decl_114 with β.1 = i, w β * (h β.1 - h (S.aux_sym_2786 β).1) := rfl

theorem aux_le_lem_46 (hw : ∀ β ∈ S.aux_decl_114, 0 < w β ∧ w (S.aux_sym_2786 β) = w β) :
    LinearMap.range (aux_sym_2369 S w) ≤ LinearMap.ker (aux_decl_350 S) := by
  rintro _ ⟨h, rfl⟩
  show ∑ i, aux_sym_2369 S w h i = 0
  simp only [sum_eq_lem_703]
  rw [Finset.sum_fiberwise S.aux_decl_114 (fun β => β.1) (fun β => w β * (h β.1 - h (S.aux_sym_2786 β).1))]
  have hs : ∑ β ∈ S.aux_decl_114, w β * h (S.aux_sym_2786 β).1 = ∑ β ∈ S.aux_decl_114, w β * h β.1 :=
    Finset.sum_nbij' S.aux_sym_2786 S.aux_sym_2786 (fun β hβ => aux_mem_lem_1490 S hβ) (fun β hβ => aux_mem_lem_1490 S hβ)
      (fun β _ => S.aux_sym_5386 β) (fun β _ => S.aux_sym_5386 β)
      (fun β hβ => by rw [(hw β hβ).2])
  simp only [mul_sub, Finset.sum_sub_distrib, hs, sub_self]

theorem aux_lem_5985 (hc : S.AuxNs4271) (hw : ∀ β ∈ S.aux_decl_114, 0 < w β ∧ w (S.aux_sym_2786 β) = w β)
    {h : S.ι → ℚ} (hh : aux_sym_2369 S w h = 0) (i j : S.ι) : h i = h j := by
  have := S.pos
  obtain ⟨m, hm⟩ := Finite.exists_max h
  have key : {i | h i = h m} = Set.univ := by
    refine hc _ ⟨m, rfl⟩ fun β hβ => ?_
    simp only [Set.mem_ofPred_eq] at hβ ⊢
    by_cases hn : β ∈ S.aux_decl_114
    · have h0 := congrFun hh β.1
      rw [sum_eq_lem_703, Pi.zero_apply] at h0
      have hnn : ∀ b ∈ S.aux_decl_114.filter (fun b => b.1 = β.1),
          0 ≤ w b * (h b.1 - h (S.aux_sym_2786 b).1) := by
        intro b hb
        rw [Finset.mem_filter] at hb
        refine mul_nonneg (hw b hb.1).1.le ?_
        rw [hb.2, hβ]
        linarith [hm (S.aux_sym_2786 b).1]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 β (Finset.mem_filter.2 ⟨hn, rfl⟩)
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (hw β hn).1.ne'
      · linarith
    · have ho : S.aux_sym_2786 β = β := by
        by_contra aux_sym_8036
        exact hn (by simp [AuxNs5357.aux_decl_114, aux_sym_8036])
      rw [ho]
      exact hβ
  have hi : i ∈ {i | h i = h m} := key ▸ Set.mem_univ i
  have hj : j ∈ {i | h i = h m} := key ▸ Set.mem_univ j
  exact hi.trans hj.symm

theorem finrank_linear_map_le_lem_4 (hc : S.AuxNs4271) (hw : ∀ β ∈ S.aux_decl_114, 0 < w β ∧ w (S.aux_sym_2786 β) = w β) :
    Module.finrank ℚ (LinearMap.ker (aux_sym_2369 S w)) ≤ 1 := by
  obtain ⟨i0⟩ := S.pos
  have aux_sym_8036 : (fun _ : S.ι => (1 : ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e i0)
  have hle : LinearMap.ker (aux_sym_2369 S w) ≤ Submodule.span ℚ {fun _ : S.ι => (1 : ℚ)} := by
    intro h hh
    rw [Submodule.mem_span_singleton]
    refine ⟨h i0, funext fun j => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    exact aux_lem_5985 S w hc hw (LinearMap.mem_ker.1 hh) i0 j
  exact (Submodule.finrank_mono hle).trans (finrank_span_singleton aux_sym_8036).le

theorem aux_eq_lem_109 (hc : S.AuxNs4271) (hw : ∀ β ∈ S.aux_decl_114, 0 < w β ∧ w (S.aux_sym_2786 β) = w β) :
    LinearMap.range (aux_sym_2369 S w) = LinearMap.ker (aux_decl_350 S) := by
  obtain ⟨i0⟩ := S.pos
  apply Submodule.eq_of_le_of_finrank_le (aux_le_lem_46 S w hw)
  have h1 := LinearMap.finrank_range_add_finrank_ker (aux_sym_2369 S w)
  have h2 := LinearMap.finrank_range_add_finrank_ker (aux_decl_350 S)
  have h3 : LinearMap.range (aux_decl_350 S) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨Pi.single i0 c, ?_⟩
    show ∑ i, Pi.single i0 c i = c
    simp
  rw [h3, finrank_top, Module.finrank_self] at h2
  have h4 := finrank_linear_map_le_lem_4 S w hc hw
  omega

end aux_sym_4800

theorem aux_sym_4800 : auxDef_10456 := by
  intro L _ S w e hc hw he
  have hm : e ∈ LinearMap.ker (aux_sym_4800.aux_decl_350 S) := he
  rw [← aux_sym_4800.aux_eq_lem_109 S w hc hw] at hm
  obtain ⟨h, hh⟩ := hm
  exact ⟨h, fun i => congrFun hh i⟩

end aux_sym_5167.AuxNs6225.AuxNs36
