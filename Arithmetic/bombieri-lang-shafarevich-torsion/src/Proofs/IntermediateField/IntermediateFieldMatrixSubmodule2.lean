import Proofs.Matrix.MatrixSubmoduleLinearMap15

namespace AuxNs4304.AuxNs255

open AuxNs2092.K Matrix SchemeGaloisNs aux_sym_9224.aux_sym_7783 IntermediateField

noncomputable def aux_sym_2098 (g k m : ℕ) (C : List ℕ) (W : List (List aux_sym_4014)) (ν : List aux_sym_4014) (V : List (List aux_sym_4014))
    (O : List aux_sym_4014) (F : List (List aux_sym_4014)) : AuxNs5881 g k m where
  classes := {a | (auxDef_227 g k a : ℕ) ∈ C}
  table l := aux_decl_158 (auxDef_227 _ _) (W.getD (auxDef_227 _ _ l) [])
  aux_sym_1156 := aux_decl_158 (auxDef_227 g 8) ν
  value i := aux_decl_158 (auxDef_227 _ _) (V.getD i [])
  origin i := O.getD i 0
  aux_sym_4531 := F.map (aux_decl_158 finFunctionFinEquiv)

variable {α : Type} [Primcodable α] {g k m n r s d : α → ℕ}

theorem computable_lem_604 (hg : Computable g) (hk : Computable k) :
    Computable fun a => auxDef_1742 (g a) (16 * k a) :=
  (mul (add hg (const 1)) (pow (mul (add hg (const 1)) (pow (mul (const 16) hk) (const 2))) hg)).of_eq fun _ =>
    (auxDef_1742.eq_1 ..).symm

theorem computable_lem_428 (hg : Computable g) (hk : Computable k) : Computable fun a => aux_sym_608 (g a) (k a) :=
  (mul (mul (const 16) hk) (computable_lem_604 hg hk)).of_eq fun _ => (aux_sym_608.eq_1 ..).symm

theorem eq_of_computable_lem_3 {x y c : α → ℕ} (hg : Computable g) (hr : Computable r) (hs : Computable s)
    (hx : Computable x) (hy : Computable y) (hc : Computable c) :
    ComputablePred fun a => lift (g a) (r a) (x a) = c a • lift (g a) (s a) (y a) :=
  (eq_of_computable_lem_4 hg hr hs hx hy hc (const 0)).of_eq fun _ => by simp only [zero_smul, add_zero, exists_const]

theorem eq_zero_of_computable_lem_2 {x : α → ℕ} (hg : Computable g) (hr : Computable r) (hx : Computable x) :
    ComputablePred fun a => lift (g a) (r a) (x a) = 0 :=
  (eq_of_computable_lem_3 hg hr hr hx hx (const 0)).of_eq fun _ => by rw [zero_smul]

variable [Primcodable aux_sym_4014] [ComputableClass] (D : SubmoduleListStruct) {C : α → List ℕ} {W V F : α → List (List aux_sym_4014)} {ν O : α → List aux_sym_4014}
  (hg : Computable g) (hk : Computable k) (hm : Computable m) (hn : Computable n) (hr : Computable r)
  (hs : Computable s) (hd : Computable d) (hC : Computable C) (hW : Computable W) (hV : Computable V)
  (hF : Computable F) (hν : Computable ν) (hO : Computable O)

omit [ComputableClass] in
include D hs hW hV in
theorem submodule_eq_lem_24 {ι : α → Type} (e : ∀ a, ι a ≃ Fin (s a)) : ComputablePred fun a =>
    Submodule.span aux_sym_4014 (aux_decl_158 (e a) '' {u | u ∈ V a}) = Submodule.span aux_sym_4014 (aux_decl_158 (e a) '' {u | u ∈ W a}) := by
  have k {V W : α → List (List aux_sym_4014)} (hV : Computable V) (hW : Computable W) := mem_of_computable_list_lem
    (r := fun a u => aux_decl_158 (e a) u ∈ Submodule.span aux_sym_4014 (aux_decl_158 (e a) '' {u | u ∈ W a}))
    ((aux_lem_18339 D.span (aux_sym_352 (hs.comp .fst) (aux_sym_352 .snd (hW.comp .fst)))).of_eq fun x => (submodule_lem_16 (e x.1)).symm) hV
  exact (aux_lem_30575 (k hV hW) (k hW hV)).of_eq fun a => by
    simp only [le_antisymm_iff, Submodule.span_le, Set.image_subset_iff]
    rfl

omit [ComputableClass] in
include D hg hk hm hr hs hC hW hV in
theorem submodule_mem_lem_37 : ComputablePred fun a =>
    Submodule.span aux_sym_4014 (Set.range fun i : Fin (m a) => aux_decl_158 (auxDef_227 (g a) (s a)) ((V a).getD i [])) =
      Submodule.span aux_sym_4014 ((fun b l => aux_decl_158 (auxDef_227 (g a) (r a)) ((W a).getD (auxDef_227 _ _ l) []) b) ''
        {b | ∀ z, (auxDef_227 (g a) (k a) z : ℕ) ∈ C a →
          (k a : ℤ) ∣ (aux_sym_6445.up b).1 ⬝ᵥ (aux_sym_6445.up z).2 - (aux_sym_6445.up b).2 ⬝ᵥ (aux_sym_6445.up z).1}) := by
  classical
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := aux_decl_90 .fst
  have p := mem_of_computable_lem (aux_lem_13042 (aux_mem_lem_410 .snd (hC.comp π)) (of_computable_lem_45 (natCast (hk.comp π))
    (computable_lem_821 (hg.comp π) (hr.comp π) (hk.comp π) (snd .fst) .snd))) ((computable_list_lem_3 hg hk).comp .fst)
  have c := map ((computable_list_lem_3 hg hs).comp .fst) (h := fun (x : α × ℕ) l => ((W x.1).getD l []).getD x.2 0)
    (by fun_prop)
  refine (submodule_eq_lem_24 D (mul (pow hs hg) (pow hs hg)) (aux_lem_24640 (computable_lem_159 (computable_list_lem_3 hg hr) p) c)
    (aux_lem_24640 (aux_lem_230 hm) (computable_lem_2 (hV.comp .fst) .snd (const [])))
      fun a => auxDef_227 (g a) (s a)).of_eq fun a => Eq.congr (congrArg _ ?_) (congrArg _ ?_)
  · simp [Set.ext_iff, Fin.exists_iff]
  · ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, List.mem_filter, exists_exists_and_eq_and, and_assoc,
      decide_eq_true_eq, ← list_iff_lem_3 (auxDef_227 _ _), ← list_iff_lem_7 (auxDef_227 _ _), ← aux_sym_1975,
      funext_iff, aux_decl_158, list_eq_lem_23]

include D hg hm hs hd hV hF in
theorem aux_iff_lem_934 : ComputablePred fun a => ∀ v : (Fin (d a) → Fin (m a)) → aux_sym_4014,
    (∀ l, ∑ μ, v μ * ∏ j, aux_decl_158 (auxDef_227 (g a) (s a)) ((V a).getD (μ j) []) l = 0) ↔
      v ∈ Submodule.span aux_sym_4014 {Q | Q ∈ (F a).map (aux_decl_158 finFunctionFinEquiv)} := by
  have c : Computable fun x : (α × ℕ) × ℕ =>
    ((List.range (d x.1.1)).map fun j => ((V x.1.1).getD (aux_sym_102 (m x.1.1) x.2 j) []).getD x.1.2 0).prod := by fun_prop
  have L := aux_lem_24640 (computable_list_lem_3 hg hs) (aux_lem_24640 (aux_lem_230 ((pow hm hd).comp .fst)) c)
  refine (aux_lem_18339 D.kernel (aux_sym_352 (pow hm hd) (aux_sym_352 L hF))).of_eq fun a => (submodule_iff_of_list_lem finFunctionFinEquiv).symm.trans
    (forall_congr' fun v => iff_congr ?_ (by simp only [List.mem_map]; rfl))
  have p : ∀ f : ℕ → aux_sym_4014, ((List.range (d a)).map f).prod = ∏ j : Fin (d a), f j := fun f => Finset.prod_range f
  simp only [List.forall_mem_map, ← list_iff_lem_7 (auxDef_227 _ _), dotProduct, aux_decl_158, list_eq_lem_23, p,
    aux_eq_lem_1175]

omit [ComputableClass] in
include hg hk hm hr hs hW hV hν hO in
theorem aux_eq_zero_lem_881 : ComputablePred fun a => ∀ l, aux_sym_6445.up l = 0 →
    (∀ i : Fin (m a), aux_decl_158 (auxDef_227 (g a) (s a)) ((V a).getD i []) l = (O a).getD i 0) ∧
      ∀ b b', aux_sym_6445.up b' = k a • aux_sym_6445.up b → aux_decl_158 (auxDef_227 (g a) (r a)) ((W a).getD (auxDef_227 _ _ l) []) b' =
        aux_decl_158 (auxDef_227 (g a) 8) (ν a) b := by
  have π : Computable fun x : ((α × ℕ) × ℕ) × ℕ => x.1.1.1 := aux_decl_90 (aux_decl_90 .fst)
  have p := aux_lem_13042 (eq_of_computable_lem_3 (hg.comp π) (hr.comp π) (const 8) .snd (snd .fst) (hk.comp π))
    (aux_eq_lem_7371 (computable_lem_2 (computable_lem_2 (hW.comp π) (snd (aux_decl_90 .fst)) (const [])) .snd (const 0)) (computable_lem_2 (hν.comp π) (snd .fst) (const 0)))
  have q := mem_of_computable_list_lem (r := fun (x : α × ℕ) i => ((V x.1).getD i []).getD x.2 0 = (O x.1).getD i 0)
    (aux_eq_lem_7371 (by fun_prop) (by fun_prop)) (aux_lem_230 (hm.comp .fst))
  refine (mem_of_computable_lem (aux_lem_13042 (eq_zero_of_computable_lem_2 (hg.comp .fst) (hs.comp .fst) .snd) (aux_lem_30575 q
    (mem_of_computable_lem (mem_of_computable_lem p ((computable_list_lem_3 hg hr).comp (aux_decl_90 .fst)))
      ((computable_list_lem_3 hg (const 8)).comp .fst)))) (computable_list_lem_3 hg hs)).of_eq fun a => ?_
  simp only [← list_iff_lem_7 (auxDef_227 _ _), ← list_iff_lem_7 (Equiv.refl (Fin (m a))), ← aux_sym_1975,
    aux_decl_158, Equiv.refl_apply]

omit [ComputableClass] in
include D hg hn hν in
theorem aux_lem_3764 : ComputablePred fun a => auxDef_9686 (n a) (aux_decl_158 (auxDef_227 (g a) 8) (ν a)) := by
  classical
  have c := computable_list_lem_3 hg (const 8)
  have p := eq_of_computable_lem_4 (hg.comp (aux_decl_90 (Computable.fst (α := α × ℕ)))) (const 8) (const 8) .snd (snd .fst)
    (const 1) (const 2)
  have L := aux_lem_24640 (computable_lem_159 (c.comp .fst) p) (computable_lem_2 (hν.comp (aux_decl_90 .fst)) .snd (const 0))
  have q := aux_lem_18339 D.aux_sym_1192
    (aux_sym_352 (hn.comp (aux_decl_90 .fst)) (aux_sym_352 (computable_lem_2 (hν.comp (aux_decl_90 .fst)) .snd (const 0)) (L.comp .fst)))
  refine (mem_of_computable_lem (mem_of_computable_lem q (c.comp .fst)) c).of_eq fun a => ?_
  simp only [← list_iff_lem_7 (auxDef_227 _ _), ← list_iff_lem_3 (auxDef_227 _ _), ← aux_sym_1975, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

include D hg hk hm hn hr hs hC hV in
theorem aux_lem_28529 : ComputablePred fun a => ∀ l z, (auxDef_227 (g a) (k a) z : ℕ) ∈ C a →
    ∀ t : (Fin (g a) → ℤ) × (Fin (g a) → ℤ), aux_sym_6445.up l = r a • (aux_sym_6445.up z + k a • t) →
      ∀ i j : Fin (m a), ringHomPrimeDef_8 (n a)
      (aux_decl_158 (auxDef_227 (g a) (s a)) ((V a).getD i []) l / aux_decl_158 (auxDef_227 (g a) (s a)) ((V a).getD j []) l) := by
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := aux_decl_90 .fst
  have u := aux_lem_18339 D.aux_sym_6812 (g := fun x : ((α × ℕ) × ℕ) × ℕ => (n x.1.1.1,
    ((V x.1.1.1).getD x.1.2 []).getD x.1.1.2 0 / ((V x.1.1.1).getD x.2 []).getD x.1.1.2 0)) (by fun_prop)
  have q := mem_of_computable_lem (mem_of_computable_lem u (aux_lem_230 (hm.comp π))) (aux_lem_230 (hm.comp .fst))
  refine (mem_of_computable_lem (mem_of_computable_lem (aux_lem_13042 (aux_mem_lem_410 .snd (hC.comp π)) (aux_lem_13042
    (eq_of_computable_lem_4 (hg.comp π) (hs.comp π) (hk.comp π) (snd .fst) .snd (hr.comp π) (hk.comp π))
      (aux_lem_18339 q .fst))) ((computable_list_lem_3 hg hk).comp .fst)) (computable_list_lem_3 hg hs)).of_eq fun a => ?_
  simp only [← list_iff_lem_7 (auxDef_227 _ _), ← list_iff_lem_7 (Equiv.refl (Fin (m a))), ← aux_sym_1975,
    aux_decl_158, Equiv.refl_apply, forall_exists_index]

include D hg hk hm hn hC hW hV hF hν hO in
theorem of_computable_lem_17 {β : α → aux_sym_4014} (hβ : Computable β) : ComputablePred fun a =>
    (aux_sym_2098 (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).AuxNs91 ℚ⟮β a⟯ (n a) := by
  have N := mul (const 16) hk
  have T := mul N (computable_lem_428 hg hk)
  have μ {l : α × ℕ → aux_sym_4014} (hl : Computable l) := aux_lem_18339 D.aux_sym_7810 (aux_sym_352 (hβ.comp .fst) hl)
  have z := aux_lem_10112 (r := fun a z => z ∈ C a ∧ lift (g a) (k a) z = 0) (aux_lem_30575 (aux_mem_lem_410 .snd (hC.comp .fst))
    (eq_zero_of_computable_lem_2 (hg.comp .fst) (hk.comp .fst) .snd)) (computable_list_lem_3 hg hk)
  have o := mem_of_computable_lem (μ (computable_lem_2 (hO.comp .fst) .snd (const 0))) (aux_lem_230 hm)
  have f := mem_of_computable_lem (mem_of_computable_lem (aux_lem_18339 D.aux_sym_7810 (aux_sym_352 (hβ.comp (aux_decl_90 .fst))
    (computable_lem_2 (snd .fst) .snd (const 0)))) (aux_lem_230 ((pow hm (computable_lem_604 hg hk)).comp .fst))) hF
  refine (aux_lem_30575 (aux_lem_30575 z (aux_lem_18339 D.table (aux_sym_352 (aux_sym_352 hg (aux_sym_352 N (computable_lem_428 hg hk))) hW))) (aux_lem_30575 (aux_lem_30575
    (submodule_mem_lem_37 D hg hk hm N T hC hW hV) (aux_iff_lem_934 D hg hm T (computable_lem_604 hg hk) hV hF))
      (aux_lem_30575 (aux_lem_30575 o f) (aux_lem_30575 (aux_eq_zero_lem_881 hg (mul (const 2) hk) hm N T hW hV hν hO) (aux_lem_30575
        (aux_lem_3764 D hg hn hν) (aux_lem_28529 D hg hk hm hn
          (mul (const 4) (computable_lem_428 hg hk)) T hC hV)))))).of_eq fun a => ?_
  simp only [← list_iff_lem_3 (auxDef_227 _ _), ← list_iff_lem_7 finFunctionFinEquiv,
    ← list_iff_lem_7 (Equiv.refl (Fin (m a))), ← aux_sym_1975]
  exact ⟨fun ⟨⟨p₁, p₂, _, _, p₃⟩, ⟨p₄, p₅⟩, ⟨p₆, h_step_268⟩, h_step_21737, p⟩ => ⟨fun e => p₂ (by simp [aux_sym_608, e]), p₁, p₃, p₄, p₅,
    ⟨p₆, List.forall_mem_map.2 h_step_268⟩, h_step_21737, p.1, p.2⟩, fun h => ⟨⟨h.zero_mem,
      by simp [aux_sym_608, auxDef_1742, h.ne_zero], by omega, dvd_mul_right _ _, h.aux_sym_6334⟩,
        ⟨h.aux_sym_2770, h.kernel⟩, ⟨h.aux_sym_1762.1, List.forall_mem_map.1 h.aux_sym_1762.2⟩,
        h.zero, h.aux_sym_5199, h.aux_sym_6812⟩⟩

end AuxNs4304.AuxNs255
