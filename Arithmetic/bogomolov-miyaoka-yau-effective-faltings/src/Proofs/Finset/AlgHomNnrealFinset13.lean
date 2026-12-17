import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_2568 : auxDef_8581 := by
  intro T hb hI _ h1 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS E hE A hA φ hφ ha g hg'
  have hC := T.aux_sym_6199.aux_sym_5632
  have aux_sym_3452 := hb L Ω F t₀ hB X b S M hM.pre
  choose! a a1 a2 using ha
  choose! d d1 d2 using h1 L Ω F t₀ hB hg X b S M hM hS 30 (by norm_num) E hE
  choose ρ r1 u u1 v v1 r2 using fun β => (T.loc.split L Ω F t₀ hB X b S M hM.pre β).2 _ (((aux_sym_3452 30).1 g).mp hg' β)
  have a3 : ∀ β ∈ E, a β ∈ aux_decl_65 X b.1 2 := fun β h => (aux_sym_3452 2).2.2.1 (aux_subset_lem_163 (fun _ h => aux_mem_lem_519 (hA h)) (a1 β h))
  have m1 : ∑ β ∈ E, ρ β • (a β * d β) ∈ aux_sym_113 (aux_decl_53 b.1) (aux_decl_144 A (aux_decl_65 X b.1 30)) := sum_of_finset_lem_10 _ _ fun β h =>
    aux_sym_9718 (r1 β) (aux_lem_1107 (.mulRight Ω (d β)) (fun a h' => aux_mem_lem_519 (by exact ⟨a, h', _, d1 β h, rfl⟩)) (a1 β h))
  refine ⟨φ * g - ∑ β ∈ E, ρ β • (a β * d β), (aux_sym_3452 32).2.2.1 ?_, fun β hβ => ?_, by simpa using m1⟩
  · rw [sub_eq_add_neg, ← neg_one_smul Ω (_ : F)]
    refine aux_sym_10549 (aux_mem_lem_519 ((aux_sym_3452 2).2.2.2 30 ⟨φ, hφ, g, hg', rfl⟩)) (aux_sym_9718 (by simp) (aux_subset_lem_163 ?_ m1))
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact aux_mem_lem_519 ((aux_sym_3452 2).2.2.2 30 ⟨x, hA hx, y, hy, rfl⟩)
  obtain ⟨-, aux_sym_3336, aux_sym_7167, aux_sym_4350, -, aux_sym_725, -⟩ := hI L Ω F t₀ hB X b S M hM.pre β
  have aux_sym_5336 := Finset.sum_induction _ (auxDef_5431 M β) aux_sym_7167 aux_sym_3336 fun γ (h : γ ∈ E) =>
    aux_sym_4350 _ (aux_sym_725 (-ρ γ) (by simpa using r1 γ) _ (((aux_sym_3452 2).1 _).mp (a3 γ h) β)) _ (d2 γ h β hβ)
  convert aux_sym_7167 _ _ (aux_sym_7167 _ _ (aux_sym_4350 _ (((aux_sym_3452 30).1 g).mp hg' β) _ (a2 β hβ))
    (aux_sym_4350 _ (((aux_sym_3452 2).1 _).mp (a3 β hβ) β) _ ⟨_, u1 β, _, v1 β, rfl⟩)) aux_sym_5336 using 1
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, if_pos hβ, sub_mul,
    Finset.sum_mul, map_neg, neg_mul, Finset.sum_neg_distrib, Algebra.smul_def]
  rw [Finset.sum_congr rfl fun γ _ => show algebraMap Ω F (ρ γ) * (a γ * d γ) * M.gen X β ^ 32 =
    algebraMap Ω F (ρ γ) * (a γ * M.gen X β ^ 2) * (d γ * M.gen X β ^ 30) by ring]
  linear_combination a β * M.gen X β ^ 2 * r2 β

end aux_sym_5167.AuxNs6225.Loc
