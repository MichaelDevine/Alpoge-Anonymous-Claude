import Proofs.WittVector.WittMvpolySubmodule7

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496

theorem aux_lem_33249 : wittPrimeDef_10 := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ
  have hR : AuxStruct45 fun (m : ℕ) (w : aux_sym_384 dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (finset_sum_le_lem_119 D β.1.2), hw.2⟩) (F.prod_mem_lem hR _ fun i _ => ?_)
  obtain ⟨g, -, hg⟩ := aux_lem_30607 hc.zero (β.1.2 + 1) (-wittDef_14 p i ξ) (n β i)
  rw [hg]
  refine aux_sym_8037 (fun s => ?_) g
  by_cases hs : p ^ (β.1.2 + 1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.aux_lem_26 β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le,
      fun β' hβ => Pi.single_eq_of_ne hβ _⟩

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
