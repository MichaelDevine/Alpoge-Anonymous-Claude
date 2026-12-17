module

public import Proofs.Topology.ZmodPrimeFilter18
public import Proofs.WittVector.WittPrimeFilter3
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureFilterEnnrealEq11

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

private theorem eq_zero_of_prime_lem_21 {p : ℕ} [Fact p.Prime] {v : AuxNs5926 p} {l : ℕ} (c : AuxNs265 p) (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem ne_zero_of_prime_lem_9 {p : ℕ} [Fact p.Prime] {v : AuxNs5926 p} {l : ℕ} {c : AuxNs265 p} (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (eq_zero_of_prime_lem_21 c e)

theorem aux_lem_20357 (aux_sym_3399 : AuxNs5275) (h_step_22393 : AuxNs3981) (h_step_6839 : AuxNs6260) (fname : AuxNs4101)
    (h_step_21065 : AuxNs1029) (h_step_41012 : primeNnrealDef_8) (aux_sym_4681 : zmodPrimeListDef_3) (h_step_30211 : AuxNs6465) (h_step_40720 : AuxNs2766)
    (hz : AuxNs2258) (h_step_3781 : AuxNs1272) (h_step_53652 : primeDef_173) (h_step_44296 : AuxNs5755) : auxDef_7597 := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh h_step_27897
  obtain ⟨i, h_step_52682, h_step_18435, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (aux_sym_253 l)).support))
  have aux_sym_8999 : i ≠ 0 := fun e => h_step_52682 (e ▸ Finset.mem_insert_self _ _)
  have h_step_41242 : v i = 0 := by
    by_contra aux_sym_8036
    exact h_step_52682 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 aux_sym_8036)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (aux_sym_253 l) i = 0 := fun l hl => by
    by_contra aux_sym_8036
    exact h_step_52682 (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 aux_sym_8036⟩)))
  obtain ⟨s, hs⟩ := h_step_22393 p m i
  obtain ⟨h_step_51736, hu', hi', aux_sym_2955⟩ := h_step_6839 p m g v i h0 hg0 hgh hu
  obtain ⟨aux_sym_7136, e1⟩ := aux_sym_3399 p m Ω κ X Λ s i v j hs h0 h_step_41242 hu hj
  obtain ⟨h_step_20901, e2⟩ := aux_sym_3399 p m Ω κ X Λ s i (sumDef_236 g v) j hs h_step_51736 (hi' hgi) hu' hj
  have aux_sym_1032 := h_step_40720 lim aux_sym_4681 h_step_30211 hz h_step_41012 p W D S U lam m hU hI ok ι Ω κ X φ hφ link Λ.toWittListStruct h g s i
    ((p : AuxNs265 p) ^ (m + 1 - j) • v) hs aux_sym_8999 (eq_zero_of_prime_lem_21 _ h0) (eq_zero_of_prime_lem_21 _ h_step_41242) hg0 hgh
    (fun l hl => ⟨hgi l (ne_zero_of_prime_lem_9 hl), h_step_27897 l (ne_zero_of_prime_lem_9 hl)⟩) h_step_18435 hfix
  rw [aux_sym_2955] at aux_sym_1032
  have h_step_20839 : AuxNs3625 (aux_decl_292 (aux_sym_253 i : aux_sym_7019 p m) (m + 1 - j)) := .inl (aux_lem_21026 _ _)
  have h_step_50240 : AuxNs3625 (aux_sym_251 (aux_sym_253 i : aux_sym_7019 p m)) := .inl (Submodule.fg_span_singleton _)
  have on := h_step_21065 p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (aux_sym_2222 hφ) e1
  replace e2 := congrArg (aux_sym_2222 hφ) e2
  simp only [aux_sym_2222, aux_sym_3844.aux_sym_1736] at e1 e2
  rw [← aux_sym_2222, ← aux_sym_2222, ← aux_sym_2222, ← aux_sym_2222, link _ h_step_20839, link _ h_step_50240] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(h_step_53652 p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [aux_sym_1032] at e1
  refine h_step_44296 p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _) (fun n aux_sym_10764 hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (h_step_53652 p W h).2 n _ (hfix _ aux_sym_10764) (hfix _ hdn)
      (h_step_3781 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n aux_sym_7136 aux_sym_10764 hdn)
  · exact h_step_3781 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n h_step_20901 aux_sym_10764 hdn

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
