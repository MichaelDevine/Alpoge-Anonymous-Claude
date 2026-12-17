module
public import Proofs.Finset.FinsetCardCoeff

public section

universe u

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open AuxNs5437

variable {ι B : Type u} [CommRing B] {κ : Type*}

private theorem coeff_mem_lem_17 {f g : auxDef_7772 ι B} {a : ι → ℤ}
    (ha : a ∈ (f - g).coeff.support) : a ∈ f.coeff.support ∨ a ∈ g.coeff.support := by
  classical
  exact Finset.mem_union.1 (Finsupp.support_sub ha)

private theorem AuxNs3712.aux_sym_60 {n : ℕ} {c d : Finset ι → κ → auxDef_7772 ι B}
    (hc : AuxNs3712 n c) (hd : AuxNs3712 n d) : AuxNs3712 n (c - d) where
  card_eq J aux_sym_5952 := by
    by_contra hn
    have hc0 : c J = 0 := by_contra fun h => hn (hc.card_eq J h)
    have aux_sym_6653 : d J = 0 := by_contra fun h => hn (hd.card_eq J h)
    exact aux_sym_5952 (by simp [hc0, aux_sym_6653])
  aux_sym_7447 J l a ha :=
    (coeff_mem_lem_17 ha).elim (hc.aux_sym_7447 J l a) (hd.aux_sym_7447 J l a)

private theorem AuxNs4429.aux_sym_60 [Fintype ι] {μ : κ → ℤ}
    {c d : Finset ι → κ → auxDef_7772 ι B} (hc : AuxNs4429 μ c)
    (hd : AuxNs4429 μ d) : AuxNs4429 μ (c - d) := fun J l a ha =>
  (coeff_mem_lem_17 ha).elim (hc J l a) (hd J l a)

private theorem eq_of_finset_lem_358 [LinearOrder ι] {M : Type*} [AddCommGroup M] (c d : Finset ι → M) :
    finsetCardSumDef_6 (c - d) = finsetCardSumDef_6 c - finsetCardSumDef_6 d := by
  funext J
  simp [finsetCardSumDef_6, smul_sub, Finset.sum_sub_distrib]

theorem aux_lem_8731 : auxDef_14035.{u} := by
  intro h_step_12493 hdiff hact hcomm hlift hloc h_step_49974 ι B _ _ _ _ C q n m d₀ hn hex aux_sym_5024 c e hc hch he
    hce
  obtain ⟨e₁, he₁, h_step_47846, h_step_23989⟩ := hlift ι B C q (n + 1) m e he
    (hce ▸ (hdiff ι B _ n (C.aux_decl_169 q m) c).2 hch)
  have h_step_40487 := hdiff ι B _ (n + 1) (C.aux_decl_169 (q + 1) m) e₁
  obtain ⟨u, hu, h_step_35656, h_step_12282⟩ : ∃ u, AuxNs3712 (n + 2) u ∧
      AuxNs4429 (C.aux_decl_169 (q + 2) m) u ∧ C.matrixFinsetDef_11 (q + 1) u = finsetCardSumDef_6 e₁ := by
    by_cases hr : n + 2 ≤ Fintype.card ι
    · refine hloc ι B C q d₀ (hex hr) (n + 2) m _ (by omega) (h_step_40487.1 he₁) (h_step_40487.2 h_step_47846) ?_
      rw [(hcomm ι B C q).1, h_step_23989, ← hce, h_step_12493]
    · refine ⟨0, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
        fun J l a ha => by simp at ha, ?_⟩
      funext J
      by_contra aux_sym_5952
      have := (h_step_40487.1 he₁).card_eq J (Ne.symm (by simpa [matrixFinsetDef_11] using aux_sym_5952))
      have := J.card_le_univ
      omega
  obtain ⟨b', f', hb', h_step_7572, -, -, h_step_27712⟩ := aux_sym_5024 e₁ u he₁ h_step_47846 hu h_step_12282.symm
  have h_step_42802 : finsetCardSumDef_6 (c - C.matrixFinsetDef_11 q b') = 0 := by
    rw [eq_of_finset_lem_358, ← (hcomm ι B C q).1, hce, ← h_step_23989, h_step_27712, (hcomm ι B C q).2.2,
      (hcomm ι B C q).2.1, add_sub_cancel_left]
  obtain ⟨b, hb, h_step_29025, hbc⟩ := h_step_49974 ι B _ n (C.aux_decl_169 q m) _
    (hc.aux_sym_60 ((hact ι B C q n m b').1 hb')) (hch.aux_sym_60 ((hact ι B C q n m b').2 h_step_7572)) h_step_42802
    (fun h => by omega)
  exact ⟨b, b', hb, h_step_29025, hb', h_step_7572, by rw [hbc, sub_add_cancel]⟩

end aux_sym_5167.aux_sym_6953.AuxNs41
