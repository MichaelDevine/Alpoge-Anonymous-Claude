module
public import Proofs.CoreArithmetic.MatrixLinearNs8CoreArithmeticStruct524

public section

universe u

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MatrixLinearNs2248

variable {ι B : Type u} [CommRing B] {κ : Type*}

private theorem supp_coeff_mem_lem_10 {f g : matrixLinearDef_856 ι B} {a : ι → ℤ}
    (ha : a ∈ (f - g).coeff.support) : a ∈ f.coeff.support ∨ a ∈ g.coeff.support := by
  classical
  exact Finset.mem_union.1 (Finsupp.support_sub ha)

private theorem CoreArithmeticNs2174.core_arithmetic_prop_lem_12 {n : ℕ} {c d : Finset ι → κ → matrixLinearDef_856 ι B}
    (hc : CoreArithmeticNs2174 n c) (hd : CoreArithmeticNs2174 n d) : CoreArithmeticNs2174 n (c - d) where
  card_eq J matrix_eq_zero_lem_168 := by
    by_contra hn
    have hc0 : c J = 0 := by_contra fun h => hn (hc.card_eq J h)
    have core_arithmetic_exists_lem_828 : d J = 0 := by_contra fun h => hn (hd.card_eq J h)
    exact matrix_eq_zero_lem_168 (by simp [hc0, core_arithmetic_exists_lem_828])
  convex_measure_prop_lem_1182 J l a ha :=
    (supp_coeff_mem_lem_10 ha).elim (hc.convex_measure_prop_lem_1182 J l a) (hd.convex_measure_prop_lem_1182 J l a)

private theorem CoreArithmeticNs2596.core_arithmetic_prop_lem_12 [Fintype ι] {μ : κ → ℤ}
    {c d : Finset ι → κ → matrixLinearDef_856 ι B} (hc : CoreArithmeticNs2596 μ c)
    (hd : CoreArithmeticNs2596 μ d) : CoreArithmeticNs2596 μ (c - d) := fun J l a ha =>
  (supp_coeff_mem_lem_10 ha).elim (hc J l a) (hd J l a)

private theorem core_arithmetic_eq_lem_20886 [LinearOrder ι] {M : Type*} [AddCommGroup M] (c d : Finset ι → M) :
    IsCardSumLtPred (c - d) = IsCardSumLtPred c - IsCardSumLtPred d := by
  funext J
  simp [IsCardSumLtPred, smul_sub, Finset.sum_sub_distrib]

theorem core_arithmetic_eq_lem_6804 : IsCoreArithmeticEqPred3022.{u} := by
  intro h_diff_on_diff_hyp_6 hdiff hact hcomm hlift hloc h_step_hyp_56470 ι B _ _ _ _ C q n m d₀ hn hex core_arithmetic_exists_lem_630 c e hc hch he
    hce
  obtain ⟨e₁, he₁, h_le_hyp_13266, h_step_hyp_27128⟩ := hlift ι B C q (n + 1) m e he
    (hce ▸ (hdiff ι B _ n (C.mvpolyPolySubmoduleDef q m) c).2 hch)
  have h_eq_hyp_7052 := hdiff ι B _ (n + 1) (C.mvpolyPolySubmoduleDef (q + 1) m) e₁
  obtain ⟨u, hu, h_step_hyp_40394, h_step_hyp_13926⟩ : ∃ u, CoreArithmeticNs2174 (n + 2) u ∧
      CoreArithmeticNs2596 (C.mvpolyPolySubmoduleDef (q + 2) m) u ∧ C.matrixLinearDef_1014 (q + 1) u = IsCardSumLtPred e₁ := by
    by_cases hr : n + 2 ≤ Fintype.card ι
    · refine hloc ι B C q d₀ (hex hr) (n + 2) m _ (by omega) (h_eq_hyp_7052.1 he₁) (h_eq_hyp_7052.2 h_le_hyp_13266) ?_
      rw [(hcomm ι B C q).1, h_step_hyp_27128, ← hce, h_diff_on_diff_hyp_6]
    · refine ⟨0, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
        fun J l a ha => by simp at ha, ?_⟩
      funext J
      by_contra matrix_eq_zero_lem_168
      have := (h_eq_hyp_7052.1 he₁).card_eq J (Ne.symm (by simpa [matrixLinearDef_1014] using matrix_eq_zero_lem_168))
      have := J.card_le_univ
      omega
  obtain ⟨b', f', hb', h_step_hyp_8600, -, -, h_step_hyp_31418⟩ := core_arithmetic_exists_lem_630 e₁ u he₁ h_le_hyp_13266 hu h_step_hyp_13926.symm
  have h_step_hyp_48378 : IsCardSumLtPred (c - C.matrixLinearDef_1014 q b') = 0 := by
    rw [core_arithmetic_eq_lem_20886, ← (hcomm ι B C q).1, hce, ← h_step_hyp_27128, h_step_hyp_31418, (hcomm ι B C q).2.2,
      (hcomm ι B C q).2.1, add_sub_cancel_left]
  obtain ⟨b, hb, h_tendsto_hyp_68, hbc⟩ := h_step_hyp_56470 ι B _ n (C.mvpolyPolySubmoduleDef q m) _
    (hc.core_arithmetic_prop_lem_12 ((hact ι B C q n m b').1 hb')) (hch.core_arithmetic_prop_lem_12 ((hact ι B C q n m b').2 h_step_hyp_8600)) h_step_hyp_48378
    (fun h => by omega)
  exact ⟨b, b', hb, h_tendsto_hyp_68, hb', h_step_hyp_8600, by rw [hbc, sub_add_cancel]⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs8
