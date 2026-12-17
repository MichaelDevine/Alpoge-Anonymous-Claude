import Proofs.IntermediateField.IntermediateFieldMatrixComputableEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix5

namespace AuxNs4304.AuxNs255

open AuxNs2092.K Matrix SchemeGaloisNs aux_sym_9224.aux_sym_7783 IntermediateField

variable {α : Type} [Primcodable α] {g k m r s c q : α → ℕ}

theorem eq_of_computable_lem_8 {x : α → ℕ} (hg : Computable g) (hr : Computable r) (hx : Computable x)
    (hc : Computable c) : ComputablePred fun a => ∃ t, lift (g a) (r a) (x a) = c a • t :=
  (eq_of_computable_lem_4 hg hr hr hx hx hc (const 1)).of_eq fun a =>
    ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨t, h⟩ => ⟨t - lift (g a) (r a) (x a), by rwa [one_smul, add_sub_cancel]⟩⟩

variable [Primcodable aux_sym_4014] [ComputableClass] {β δ : α → aux_sym_4014} {C : α → List ℕ} {W V F : α → List (List aux_sym_4014)} {ν O : α → List aux_sym_4014}
  (hg : Computable g) (hδ : Computable δ)
include hg hδ

attribute [local irreducible] ringHomPrimeNormDef_5 ringHomPrimeNormDef_3

theorem eq_of_computable_lem_9 (hν : Computable ν) (hr : Computable r) (hc : Computable c) (hq : Computable q) :
    ComputablePred fun a => ∀ x y : aux_sym_6119 (Fin (g a)) (r a), (∃ t, aux_sym_6445.up x = c a • t) → (∃ t, aux_sym_6445.up y = c a • t) →
      ringHomPrimeNormDef_3 (δ a) (aux_decl_158 (auxDef_227 (g a) (r a)) (ν a) x)
        (aux_decl_158 (auxDef_227 (g a) (r a)) (ν a) '' {b' | ∃ t, aux_sym_6445.up b' = aux_sym_6445.up y + q a • t}) := by
  classical
  have n := computable_list_lem_3 hg hr
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := aux_decl_90 .fst
  have p := eq_of_computable_lem_4 (hg.comp π) (hr.comp π) (hr.comp π) .snd (snd .fst) (const 1) (hq.comp π)
  have L := aux_lem_24640 (computable_lem_159 (n.comp .fst) p) (computable_lem_2 (hν.comp π) .snd (const 0))
  have d := aux_lem_18339 list_mem_lem_12 (aux_sym_352 (hδ.comp π) (aux_sym_352 (computable_lem_2 (hν.comp π) .snd (const 0)) (L.comp .fst)))
  refine (mem_of_computable_lem (mem_of_computable_lem (aux_lem_13042 (eq_of_computable_lem_8 (hg.comp π) (hr.comp π) .snd (hc.comp π)) (aux_lem_13042
    (eq_of_computable_lem_8 (hg.comp π) (hr.comp π) (snd .fst) (hc.comp π)) d)) (n.comp .fst)) n).of_eq fun a => ?_
  simp only [← list_iff_lem_7 (auxDef_227 _ _), ← list_iff_lem_3 (auxDef_227 _ _), ← aux_sym_1975, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

theorem of_computable_lem_67 (hW : Computable W) (hk : Computable k) (hm : Computable m) (hβ : Computable β)
    (hC : Computable C) (hV : Computable V) : ComputablePred fun a =>
      (aux_sym_2098 (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).AuxStruct145 ℚ⟮β a⟯ (δ a) := by
  have N := mul (const 16) hk
  have T := mul N (computable_lem_428 hg hk)
  refine (aux_lem_30575 (mem_of_computable_lem (aux_lem_13042 (eq_zero_of_computable_lem_2 (hg.comp .fst) (T.comp .fst) .snd)
    (eq_of_computable_lem_9 (hg.comp .fst) (hδ.comp .fst) (computable_lem_2 (hW.comp .fst) .snd (const [])) (N.comp .fst)
      ((aux_decl_448 N (const 9)).comp .fst) ((aux_decl_448 N (const 3)).comp .fst))) (computable_list_lem_3 hg T))
        (eq_of_computable_lem_2 hg hδ hk hm (aux_decl_448 (mul (const 16) (computable_lem_428 hg hk)) (const 3)) T hβ hC
          hV)).of_eq fun a => ?_
  simp only [← list_iff_lem_7 (auxDef_227 _ _), ← aux_sym_1975]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.aux_sym_5199, h.fixed⟩⟩

end AuxNs255

open AuxNs255 SchemeGaloisNs aux_sym_9224.aux_sym_7783 IntermediateField

theorem aux_lem_21182 (h : ∀ [Primcodable aux_sym_4014], computableDef_38 → SubmoduleListStruct) : computableListDef_4 := by
  intro _ c
  classical
  have : ComputableClass := ⟨c.1, c.2⟩
  obtain ⟨S, hS, s⟩ := aux_sym_9224.AuxNs810.computable_list_iff_lem_5
  have π : Computable fun x : (((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2.1 := aux_decl_90 (snd .fst)
  have T := pow (mul (mul (const 16) (aux_decl_90 .snd)) (computable_lem_428 π (aux_decl_90 .snd))) π
  have H := aux_lem_230 (add (snd (Computable.snd (α := (aux_sym_4014 × aux_sym_4014) × ℕ) (β := ℕ × ℕ))) (const 1))
  have L := computable_of_list_lem_22 (computable_of_list_lem_25 H (computable_of_list_lem_25 H H)) (computable_of_list_lem_2 π
    (aux_decl_90 .snd) (aux_decl_90 (snd .snd)) (snd (snd .snd)) (mul T T) (computable_lem_604 π (aux_decl_90 .snd)) (hS.comp (snd (snd .fst))))
  have x : Computable fun x : (((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ × ℕ) × AuxNs44 => x.2.2 := snd .snd
  have v : ComputablePred fun x : (((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ × ℕ) × AuxNs44 =>
      (auxDef_96 x.1.2.1 x.2).AuxNs91 ℚ⟮x.1.1.1.1⟯ x.1.1.2 :=
    of_computable_lem_17 (h c) (aux_decl_90 (snd .fst)) (aux_decl_90 (aux_decl_90 .snd)) (snd (aux_decl_90 .snd)) (snd (aux_decl_90 .fst)) (aux_decl_90 (aux_decl_90 x))
      (aux_decl_90 (snd (aux_decl_90 x))) (aux_decl_90 (snd x)) (snd (snd (snd x))) (snd (snd (aux_decl_90 x))) (aux_decl_90 (snd (snd x)))
        (aux_decl_90 (aux_decl_90 (aux_decl_90 .fst)))
  have w : ComputablePred fun x : (((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ × ℕ) × AuxNs44 =>
      (auxDef_96 x.1.2.1 x.2).aux_decl_507 ℚ⟮x.1.1.1.1⟯ (2 * x.1.1.1.2) :=
    of_computable_lem_4 (aux_decl_90 (snd .fst)) (aux_sym_3692 (const 2) (snd (aux_decl_90 (aux_decl_90 .fst)))) (aux_decl_90 (aux_decl_90 .snd)) (snd (aux_decl_90 .snd))
      (aux_decl_90 (aux_decl_90 (aux_decl_90 .fst))) (aux_decl_90 (aux_decl_90 x)) (aux_decl_90 (snd x)) (snd (snd (aux_decl_90 x)))
  have u : ComputablePred fun x : (((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ × ℕ) × AuxNs44 =>
      (auxDef_96 x.1.2.1 x.2).AuxStruct145 ℚ⟮x.1.1.1.1⟯ (3 * x.1.1.1.2) :=
    of_computable_lem_67 (aux_decl_90 (snd .fst)) (aux_sym_3692 (const 3) (snd (aux_decl_90 (aux_decl_90 .fst)))) (aux_decl_90 (snd (aux_decl_90 x)))
      (aux_decl_90 (aux_decl_90 .snd)) (snd (aux_decl_90 .snd)) (aux_decl_90 (aux_decl_90 (aux_decl_90 .fst))) (aux_decl_90 (aux_decl_90 x)) (aux_decl_90 (snd x))
  refine ⟨_, aux_lem_24640 (computable_lem_159 L (aux_lem_30575 (aux_lem_30575 (aux_lem_25522 (const 9) (aux_decl_90 (aux_decl_90 .snd))) (aux_lem_30575 v (aux_lem_30575 w u)))
    (aux_eq_lem_7371 (aux_decl_250 (aux_decl_90 (snd (snd x)))) (snd (aux_decl_90 .snd)))))
    (aux_sym_352 (aux_decl_90 (snd (snd x))) (computable_of_list_lem_33 (computable_lem_604 (aux_decl_90 (snd .fst))
      (aux_decl_90 (aux_decl_90 .snd))) (snd (aux_decl_90 .snd)) (snd (snd (snd x))))), fun α δ n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c d v w u o => ?_⟩
  · rintro _ ⟨y, ⟨-, ⟨d, v, w, u⟩, l⟩, rfl⟩
    exact ⟨_, _, _, d, v, w, u, aux_sym_7209 l v⟩
  · obtain ⟨y, p, rfl⟩ := aux_lem_172 v fun z q => (s H z).2 (o.2 z q)
    have l := (aux_sym_9224.AuxNs3469.iff_of_list_lem_9.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩,
      ⟨d, v, w, u⟩, l⟩, aux_sym_7209 l v⟩

end AuxNs4304
