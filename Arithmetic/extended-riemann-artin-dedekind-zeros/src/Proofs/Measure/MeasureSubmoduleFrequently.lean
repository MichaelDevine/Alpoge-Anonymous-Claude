module

public import Proofs.Measure.MeasureTendstoEventuallyEq3
public import Proofs.Measure.MeasurableMeasureTendstoEq4
import Proofs.Measure.MeasureFilterEnnrealLe6
import Proofs.Submodule.SubmoduleLinearMapTendstoIff2
import Proofs.Matrix.MatrixSubmoduleEnnrealEq9
import Proofs.General.NnrealEq10
import Proofs.Measure.MeasurableMeasureIntegrableIff3

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs5888

open aux_sym_10020 aux_sym_3844 AuxStruct26 AuxStruct26.Sub

variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

def auxDef_8186 (a b : M.F) (e : M.toAuxStruct26.subalgebraDef_25) : Prop :=
  e * e = e ∧ ∀ U, aux_sym_6440.AuxNs6352 a b U → U.linearMapDef_4 e ≤ U

def AuxNs435 (a b : M.F) (S : M.Sub ι) : Prop := ∀ e, auxDef_8186 a b e → S.linearMapDef_4 e ≤ S

theorem aux_lem_9494 : AuxNs435 a b (⊥ : M.Sub ι) := fun e _ => by rw [aux_eq_lem_4588]

theorem AuxNs435.aux_decl_213 {S T : M.Sub ι} (hS : AuxNs435 a b S) (hT : AuxNs435 a b T) : AuxNs435 a b (S ⊔ T) :=
  fun e he => by rw [aux_eq_lem_12968]; exact sup_le_sup (hS e he) (hT e he)

theorem aux_lem_30057 (v : ι → K) {U : M.Sub Unit} (hU : aux_sym_6440.AuxNs6352 a b U) : AuxNs435 a b (U.aux_sym_139 v) :=
  fun e he => by rw [AuxStruct26.Sub.aux_sym_139, Sub.eq_of_matrix_lem_313]; exact aux_lem_91 _ (he.2 U hU)

theorem aux_eq_lem_10554 (h : aux_sym_6440.aux_sym_9799 a b) (t : ℝ) :
    ∃ e, auxDef_8186 a b e ∧ linearMapDef_4 e ⊤ = a.step t := by
  obtain ⟨e, he, hA, hB⟩ := aux_eq_lem_443 (h.i_sup_mem_lem_5 t)
  refine ⟨e, ⟨he, fun U hU => ?_⟩, hA⟩
  set B' := ⨆ s ∈ Set.Ioi (-t), b.step s
  have h_step_5840 : ∀ w : Unit → M.W, (fun i => e.1 (w i)) ∈ (a.step t).1 :=
    fun w => hA ▸ ⟨w, trivial, rfl⟩
  have h_step_9125 : ∀ w : Unit → M.W, (fun i => (1 - e).1 (w i)) ∈ B'.1 := fun w => hB ▸ ⟨w, trivial, rfl⟩
  have kill : ∀ w : Unit → M.W, w ∈ B'.1 → (fun i => e.1 (w i)) = 0 := fun w hw =>
      funext fun i => by
    simpa [show (1 - e).1 = 1 - e.1 from rfl] using (aux_iff_lem_651
      (IsIdempotentElem.one_sub (show IsIdempotentElem e from he))).1 (hB ▸ hw) i
  have bound : ∀ r < t, a.aux_decl_3 {r} = 0 → aux_sym_6360 (U ⊔ U.linearMapDef_4 e) ≤ aux_sym_6360 U +
      (aux_sym_6360 (a.step r) - aux_sym_6360 (a.step t)) := by
    intro r hr hr0
    have aux_sym_1417 : a.step t ≤ a.step r := a.anti hr.le
    have h_step_12549 : b.step (-r) ≤ B' := le_iSup₂_of_le (-r) (neg_lt_neg hr) le_rfl
    have sub : U.linearMapDef_4 e ≤ U ⊔ (a.step r ⊓ B') := by
      rintro _ ⟨u, hu, rfl⟩
      rw [(h.aux_iff_lem_110 U).1 hU r hr0] at hu
      obtain ⟨u1, hu1, aux_sym_8753, hu2, rfl⟩ := Submodule.mem_sup.1 hu
      have aux_sym_5555 := congrFun (kill aux_sym_8753 (h_step_12549 hu2.2))
      have e1 : (fun i => e.1 ((u1 + aux_sym_8753) i)) = u1 - (u1 - fun i => e.1 (u1 i)) := funext fun i => by
        have := aux_sym_5555 i; simp only [Pi.add_apply, map_add, Pi.sub_apply, Pi.zero_apply] at this ⊢
        rw [this]; abel
      show (fun i => e.1 ((u1 + aux_sym_8753) i)) ∈ (U ⊔ a.step r ⊓ B').1
      rw [e1]
      exact Submodule.sub_mem_sup hu1.1
        ⟨Submodule.sub_mem _ hu1.2 (aux_sym_1417 (h_step_5840 u1)), by convert h_step_9125 u1 using 1⟩
    have hs : a.step t ⊔ a.step r ⊓ B' = a.step r := by
      rw [inf_comm, ← sup_inf_assoc_of_le _ aux_sym_1417, (h.i_sup_mem_lem_5 t).sup_eq_top, top_inf_eq]
    have m := aux_eq_lem_14465 (a.step t) (a.step r ⊓ B')
    rw [← inf_assoc, inf_eq_left.2 aux_sym_1417, (h.i_sup_mem_lem_5 t).inf_eq_bot, aux_eq_zero_lem_1398, hs] at m
    linarith [aux_le_lem_6733 U (a.step r ⊓ B'), aux_sym_4351.monotone (sup_le le_sup_left sub)]
  have aux_sym_2922 : ∃ᶠ r in 𝓝[<] t, a.aux_decl_3 {r} = 0 := Filter.frequently_iff.2 fun hV => by
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hV
    obtain ⟨r, hr, hlr, aux_sym_1417⟩ :=
      (MeasureTheory.Measure.dense_of_ae (aux_sym_6440.AuxNs820.aux_eq_zero_lem_966 a)).exists_between hl
    exact ⟨r, hsub ⟨hlr, aux_sym_1417⟩, hr⟩
  suffices hle : aux_sym_6360 (U ⊔ U.linearMapDef_4 e) ≤ aux_sym_6360 U from
    le_sup_right.trans (aux_eq_lem_8229 le_sup_left hle).symm.le
  by_contra! hlt
  have ev := ((aux_sym_6440.tendsto_nhds_lem_297 a t).sub_const (val (a.step t))).eventually
    (Iio_mem_nhds (show _ < aux_sym_6360 (U ⊔ U.linearMapDef_4 e) - aux_sym_6360 U by rw [sub_self]; exact sub_pos.2 hlt))
  obtain ⟨r, hr0, h_step_32379, hr⟩ := (aux_sym_2922.and_eventually (ev.and self_mem_nhdsWithin)).exists
  simp only [aux_eq_lem_4150] at h_step_32379
  linarith [bound r hr hr0]

theorem aux_eq_lem_14576 {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.toAuxStruct26.subalgebraDef_25} (he : e * e = e)
    (image : linearMapDef_4 e ⊤ = c') {S T : M.Sub ι} (hS : S.linearMapDef_4 e ≤ S) (hT : T.linearMapDef_4 e ≤ T) :
    auxDef_14174 h ι S ⊓ auxDef_14174 h ι T = auxDef_14174 h ι (S ⊓ T) := by
  have hE : (⊤ : M.Sub ι).linearMapDef_4 e = c'.pow ι := by rw [← aux_eq_lem_10144, Sub.aux_eq_lem_6720, image]
  have fix : ∀ x : ι → M.W, x ∈ (c'.pow ι).1 → (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((aux_iff_lem_651 he).1 (hE ▸ hx))
  have aux_sym_4705 : ∀ x : ι → M.W, (fun i => e.1 (x i)) ∈ (c'.pow ι).1 := fun x => hE ▸ ⟨x, trivial, rfl⟩
  have part : ∀ X : M.Sub ι, X.linearMapDef_4 e ≤ X → ∀ z : ι → M.W, z ∈ (X ⊓ c.pow ι ⊔ c'.pow ι).1 →
      (z - fun i => e.1 (z i)) ∈ (X ⊓ c.pow ι).1 := by
    intro X hX z hz
    obtain ⟨s, hs, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    have aux_sym_8090 : ((s + b) - fun i => e.1 ((s + b) i)) = s - fun i => e.1 (s i) := funext fun i => by
      have hi := congrFun (fix b hb) i
      simp only [Pi.add_apply, Pi.sub_apply, map_add] at hi ⊢; rw [hi]; abel
    rw [aux_sym_8090]
    exact Submodule.sub_mem _ hs ⟨hX ⟨s, hs.1, rfl⟩, aux_lem_22845 h (aux_sym_4705 s)⟩
  have norm : ∀ X : M.Sub ι, auxDef_14174 h ι X = auxDef_14174 h ι (X ⊓ c.pow ι ⊔ c'.pow ι) := fun X =>
    le_antisymm ((aux_iff_lem_315 h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))
      ((aux_iff_lem_315 h).2 inf_le_left)
  refine le_antisymm ?_ (le_inf ((auxDef_14174 h ι).monotone inf_le_left)
      ((auxDef_14174 h ι).monotone inf_le_right))
  rw [norm S, norm T, ← aux_eq_lem_16121 h le_sup_right, aux_iff_lem_315]
  intro z hz
  have h1 := part S hS z hz.1.1
  rw [← sub_add_cancel z fun i => e.1 (z i)]
  exact Submodule.add_mem_sup ⟨⟨h1.1, (part T hT z hz.1.2).1⟩, h1.2⟩ (aux_sym_4705 z)

theorem aux_lem_26924 (h : aux_sym_6440.aux_sym_9799 a b) (C : M.AuxNs3039)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : AuxNs435 a b S) (hT : AuxNs435 a b T) : aux_sym_6360 (C.auxDef_13070 ι S ⊓ C.auxDef_13070 ι T) =
        aux_sym_6360 (S ⊓ T) := by
  have aux_sym_2433 : ∀ j : Fin C.n, auxDef_14174 (C.aux_lem_13978 j) ι S ⊓ auxDef_14174 (C.aux_lem_13978 j) ι T =
      auxDef_14174 (C.aux_lem_13978 j) ι (S ⊓ T) := fun j => by
    rcases hC j.succ with e | e | ⟨t, e⟩
    · exact aux_eq_lem_14576 _ (mul_one 1) (by rw [Sub.aux_eq_lem_13938, e]) (Sub.aux_eq_lem_13938 S).le
        (Sub.aux_eq_lem_13938 T).le
    · exact aux_eq_lem_14576 _ (mul_zero 0) (by rw [Sub.aux_sym_7480, e])
        ((Sub.aux_sym_7480 S).trans_le bot_le) ((Sub.aux_sym_7480 T).trans_le bot_le)
    · obtain ⟨f, hf, im⟩ := aux_eq_lem_10554 h t
      exact aux_eq_lem_14576 _ hf.1 (im.trans e.symm) (hS f hf) (hT f hf)
  have := C.aux_lem_26924 (S ⊓ T) (S ⊓ T)
  simp only [inf_idem] at this
  rw [C.aux_lem_26924, Finset.sum_congr rfl fun j _ => by rw [aux_sym_2433 j], ← this]
  exact C.aux_sym_10573.aux_sym_6370 ι (S ⊓ T)

theorem aux_eq_lem_2209 (a : M.F) :
    ∃ (N : aux_sym_3844.{0} K) (d : AuxStruct334 M N) (a' : N.F), AuxNs2751 d a a' ∧
    ∀ b, aux_sym_6440.aux_sym_9799 a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), AuxNs435 a b S → AuxNs435 a b T →
      d.aux_sym_8744 ι (S ⊔ T) = d.aux_sym_8744 ι S ⊔ d.aux_sym_8744 ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, aux_sym_8744, -⟩ := filter_le_lem_3 M a
      (AuxStruct247.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', aux_sym_8744, fun b h ι _ S T hS hT => ?_⟩
  rw [U.aux_eq_lem_4615, U.aux_eq_lem_4615, U.aux_eq_lem_4615, ← U.aux_sym_7061]
  congr 1; funext i
  show (C i).auxDef_13070 ι (S ⊔ T) = (C i).auxDef_13070 ι S ⊔ (C i).auxDef_13070 ι T
  have l := fun X => (C i).aux_sym_10573.aux_sym_6370 ι X
  refine (aux_eq_lem_8229 (sup_le ((C i).auxDef_13070 ι |>.mono le_sup_left)
    ((C i).auxDef_13070 ι |>.mono le_sup_right)) ?_).symm
  have := aux_eq_lem_14465 ((C i).auxDef_13070 ι S) ((C i).auxDef_13070 ι T); have := aux_eq_lem_14465 S T
  have := l (S ⊔ T); have := l S; have := l T; have := aux_lem_26924 h (C i) (hC i) hS hT
  change aux_sym_6360 ((C i).auxDef_13070 ι (S ⊔ T)) ≤ _
  simp only [AuxNs3039.aux_sym_10573] at *
  linarith

theorem aux_eq_lem_12498 {v : ι → K} (aux_sym_6589 : v ≠ 0) (U : M.Sub Unit) : aux_sym_6360 (M := M) (U.aux_sym_139 v) = aux_sym_6360 U := by
  refine eq_of_matrix_lem_640 (bot_unique fun x hx => ?_) U
  obtain ⟨i, hi⟩ := Function.ne_iff.1 aux_sym_6589
  have h := congrFun (show aux_sym_47 M.W _ x = 0 from hx) i
  simp [aux_sym_9294] at h; show x = 0; funext u; exact h.resolve_left hi

theorem aux_lem_23537 (d : AuxStruct334 M N) (v : ι → K) (U : M.Sub Unit) : d.aux_sym_8744 ι (U.aux_sym_139 v) =
    (d.aux_sym_8744 Unit U).aux_sym_139 v := by
  by_cases aux_sym_6589 : v = 0
  · have h0 : ∀ {P : aux_sym_3844.{0} K} (W : P.Sub Unit), W.aux_sym_139 v = ⊥ := fun W => bot_unique fun x hx => by
      obtain ⟨w, -, rfl⟩ := aux_iff_lem_2056.1 hx; show _ = 0; funext i; simp [aux_sym_6589]
    rw [h0, h0, d.aux_eq_lem_2362]
  exact (aux_eq_lem_8229 (d.map_le _ U)
      ((le_of_eq (by rw [← aux_sym_139, ← aux_sym_139, aux_eq_lem_12498 aux_sym_6589, d.aux_sym_6370, d.aux_sym_6370, aux_eq_lem_12498 aux_sym_6589])))).symm

section Sum

variable {d : AuxStruct334 M N}
  (sup : ∀ S T : M.Sub ι, AuxNs435 a b S → AuxNs435 a b T → d.aux_sym_8744 ι (S ⊔ T) = d.aux_sym_8744 ι S ⊔ d.aux_sym_8744 ι T)

include sup

theorem i_sup_eq_lem_66 {κ : Type} [Fintype κ] (v : κ → ι → K) {U : κ → M.Sub Unit}
    (hU : ∀ i, aux_sym_6440.AuxNs6352 a b (U i)) :
    AuxNs435 a b (⨆ i, (U i).aux_sym_139 (v i) : M.Sub ι) ∧
      d.aux_sym_8744 ι (⨆ i, (U i).aux_sym_139 (v i)) = ⨆ i, ((d.aux_sym_8744 Unit (U i)).aux_sym_139 (v i) : N.Sub ι) := by
  classical
  have key : ∀ s : Finset κ, AuxNs435 a b (s.sup fun i => (U i).aux_sym_139 (v i)) ∧
      d.aux_sym_8744 ι (s.sup fun i => (U i).aux_sym_139 (v i)) = s.sup fun i =>
          ((d.aux_sym_8744 Unit (U i)).aux_sym_139 (v i) : N.Sub ι) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨aux_lem_9494, d.aux_eq_lem_2362⟩
    | insert j s hj ih =>
      rw [Finset.sup_insert, Finset.sup_insert]
      exact ⟨(aux_lem_30057 _ (hU j)).aux_decl_213 ih.1, by rw [sup _ _ (aux_lem_30057 _ (hU j)) ih.1, ih.2, aux_lem_23537]⟩
  simpa only [← Finset.sup_univ_eq_iSup] using key Finset.univ

end Sum

section AuxStruct114

variable {d : AuxStruct334 M N} {a' : N.F} (aux_sym_8744 : AuxNs2751 d a a') (h : aux_sym_6440.aux_sym_9799 a b)

include aux_sym_8744 h

theorem aux_eq_lem_16230 : d.aux_sym_4638 b = a' := by
  have h' := d.of_dist_lem_17 h (aux_sym_8744.aux_sym_6944 (by
    rw [show a ⊞₂ b = 0 from h, aux_eq_zero_lem_235, h.aux_eq_lem_14407 (aux_sym_6440.aux_sym_9799.aux_sym_5519 h)]; ring))
  exact aux_sym_8744.aux_sym_2786.aux_lem_114 (aux_sym_8744.aux_sym_10934 b) aux_sym_8744.aux_sym_2786.aux_lem_6816 (Eq.trans h'.symm (Eq.symm aux_sym_8744.aux_sym_2786.symm))

theorem aux_eq_lem_12862 {y : M.F} (hy : aux_sym_6440.AuxNs5301 a b y) : d.aux_sym_4638 (y ⊞₂ b) = d.aux_sym_4638 y ⊞₂ a' := by
  rw [d.aux_eq_lem_15705 (by rw [aux_eq_lem_16230 aux_sym_8744 h, aux_sym_8744.aux_sym_2786.aux_eq_lem_14407 (aux_sym_8744.aux_sym_10934 y), aux_sym_8744.aux_sym_4277, h.aux_eq_lem_14407 hy]),
    aux_eq_lem_16230 aux_sym_8744 h]

end AuxStruct114

theorem i_sup_lem_12 {a b b' : M.F} (h : aux_sym_6440.aux_sym_9799 a b) (h' : aux_sym_6440.aux_sym_9799 a b')
    {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, aux_sym_6440.AuxNs5301 a b (x i) ∧ aux_sym_6440.AuxNs5301 a b' (x i))
    (hy : ∀ k, aux_sym_6440.AuxNs5301 a b (y k) ∧ aux_sym_6440.AuxNs5301 a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    aux_sym_6360 (M := M) ((⨆ i, aux_sym_139 (v i) ((x i).step (α i))) ⊔ (⨆ k, aux_sym_139 (v' k) ((y k ⊞₂ b).step (β k)))) =
    aux_sym_6360 (M := M) ((⨆ i, aux_sym_139 (v i) ((x i).step (α i))) ⊔
             (⨆ k, aux_sym_139 (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', aux_sym_8744, sup⟩ := aux_eq_lem_2209 a
  have side : ∀ c, aux_sym_6440.aux_sym_9799 a c → (∀ i, aux_sym_6440.AuxNs5301 a c (x i)) → (∀ k, aux_sym_6440.AuxNs5301 a c (y k)) →
      aux_sym_6360 (M := M) ((⨆ i, aux_sym_139 (v i) ((x i).step (α i))) ⊔
               (⨆ k, aux_sym_139 (v' k) ((y k ⊞₂ c).step (β k)))) =
      aux_sym_6360 (M := N) ((⨆ i, aux_sym_139 (v i) ((d.aux_sym_4638 (x i)).step (α i))) ⊔
        (⨆ k, aux_sym_139 (v' k) ((d.aux_sym_4638 (y k) ⊞₂ a').step (β k)))) := by
    intro c hc hxc hyc
    have hX := i_sup_eq_lem_66 (sup c hc ρ) v (U := fun i => (x i).step (α i)) fun i => hxc i _
    have hY := i_sup_eq_lem_66 (sup c hc ρ) v' (U := fun k => (y k ⊞₂ c).step (β k))
      fun k => hc.aux_lem_29127 (hyc k) hc.aux_lem_6816 _
    rw [← d.aux_sym_6370, sup c hc ρ _ _ hX.1 hY.1, hX.2, hY.2]
    congr 2; exact iSup_congr fun k => by rw [← aux_eq_lem_12862 aux_sym_8744 hc (hyc k), AuxStruct334.aux_sym_1662]
  rw [side b h (fun i => (hx i).1) (fun k => (hy k).1), side b' h' (fun i => (hx i).2)
      (fun k => (hy k).2)]

end aux_sym_4249.aux_sym_1256.AuxNs5888
