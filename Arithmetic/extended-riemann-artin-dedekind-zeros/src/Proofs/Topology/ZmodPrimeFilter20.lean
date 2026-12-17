module

public import Proofs.Topology.ZmodPrimeFilter18
public import Proofs.WittVector.WittSubmoduleLinearMapEqZero
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureAlgHomSubgroup2
public import Proofs.Matrix.MatrixLinIndepLinearMap4

@[expose] public section

open Filter
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs2766

open AuxNs3538

theorem aux_lem_9340 {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} (h : aux_sym_4202) {x y : W.M.F} {c : ℝ}
    (hn : aux_sym_7087 x y c) : aux_sym_7087 (h • x) (h • y) c :=
  (aux_iff_lem_240 (W.fld_1840 h)).2 hn


theorem of_prime_lem_28 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : aux_sym_4202} {g : aux_sym_2902 p m} {i k c : ℕ} {w : AuxNs5926 p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : aux_sym_192 g (hyp 1 0) = hyp 1 0) (hgi : g.1 (aux_sym_253 k) i = 0)
    (h_step_10227 : aux_decl_574 h (aux_sym_4243 ι (aux_sym_253 k : aux_sym_7019 p m)) = aux_sym_4243 ι (g.1 (aux_sym_253 k))) :
    let a : aux_sym_7019 p m := (p : ZMod (p ^ (m + 1))) ^ c • aux_sym_253 k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ aux_decl_574 h (aux_sym_4243 ι a) = aux_sym_4243 ι (g.1 a) := by
  intro a
  have aux_sym_6142 : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm aux_sym_6142), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact aux_eq_zero_lem_198 hH (off 0 (Ne.symm aux_sym_6142))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, _root_.smul_zero]
  · simp only [a, map_smul, aux_sym_4243, aux_sym_1256.aux_eq_lem_4425]
    funext ω
    have e := congrFun h_step_10227 ω
    simp only [aux_decl_574, Function.comp_apply, aux_sym_4243] at e ⊢
    rw [e]

end AuxNs2766

open AuxNs2766 AuxNs3538 in
theorem aux_lem_25780 : AuxNs2766 := by
  intro lim aux_sym_4681 h_step_30211 hz h_step_41012 p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs aux_sym_8999 hw0 hwi hg0 hH
    h_step_27897 h_step_18435 hfix
  obtain ⟨u, hu, huw⟩ := aux_sym_4681 p m w
  have aux_sym_2772 : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧
      aux_decl_574 h (aux_sym_4243 ι l.1) = aux_sym_4243 ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact of_prime_lem_28 hw0 hwi hk hH (h_step_27897 k hk).1 (h_step_27897 k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have h_step_19278 : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (aux_sym_2772 y hy).2.2.1
  have hc' : (wittListSumDef u').aux_decl_141 (m + 1) (sumDef_236 g w) :=
    aux_lem_1299 (aux_lem_413 (of_list_lem_11 g u)) (aux_lem_19525 g huw)
  have step : ∀ E, h • aux_sym_2222 hφ (X.a s • X.aux_sym_9569 E (listDef_31 E u)) = aux_sym_2222 hφ (X.a s • X.aux_sym_9569 E (listDef_31 E u')) :=
    fun E => by
      have e := h_step_30211 hz h_step_41012 p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E (listDef_31 E u) hs aux_sym_8999
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact aux_sym_2772 y hy) h_step_18435 hfix
      rw [e]
      simp [u', listDef_31, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (aux_sym_2772 l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (sumDef_236 g w) h_step_19278 hc'
  have t₁ : eventuallyFilterDef_6 p (fun E => aux_sym_2222 hφ (X.a s • X.aux_sym_9569 E (listDef_31 E u'))) (h • aux_sym_2222 hφ (X.a s • O.pt w)) :=
    ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact aux_lem_9340 h ((aux_iff_lem_240 hφ).2 (hE.smul _))⟩
  have t₂ : eventuallyFilterDef_6 p (fun E => aux_sym_2222 hφ (X.a s • X.aux_sym_9569 E (listDef_31 E u')))
      (aux_sym_2222 hφ (X.a s • O.pt (sumDef_236 g w))) :=
    ⟨c₂, h₂.mono fun E hE => (aux_iff_lem_240 hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
