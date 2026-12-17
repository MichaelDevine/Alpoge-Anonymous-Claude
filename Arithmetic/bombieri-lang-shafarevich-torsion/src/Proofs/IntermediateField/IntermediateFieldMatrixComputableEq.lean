import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyIff
import Proofs.IntermediateField.IntermediateFieldComputableFinset

namespace AuxNs4304.AuxNs255

open AuxNs2092.K Matrix SchemeGaloisNs aux_sym_9224.aux_sym_7783 IntermediateField

variable {α : Type} [Primcodable α] [Primcodable aux_sym_4014] [ComputableClass] {g k m r s : α → ℕ} {β δ : α → aux_sym_4014}
  {C : α → List ℕ} {W V F : α → List (List aux_sym_4014)} {ν O : α → List aux_sym_4014} (hg : Computable g) (hδ : Computable δ)
include hg hδ

attribute [local irreducible] ringHomPrimeNormDef_5 ringHomPrimeNormDef_3

theorem eq_of_computable_lem_11 (hν : Computable ν) : ComputablePred fun a => ∀ x y : aux_sym_6119 (Fin (g a)) 8,
    ringHomPrimeNormDef_3 (δ a) (aux_decl_158 (auxDef_227 (g a) 8) (ν a) x)
      (aux_decl_158 (auxDef_227 (g a) 8) (ν a) '' {b' | ∃ t, aux_sym_6445.up b' = aux_sym_6445.up y + 2 • t}) := by
  classical
  have c := computable_list_lem_3 hg (const 8)
  have p := eq_of_computable_lem_4 (hg.comp (aux_decl_90 (Computable.fst (α := α × ℕ)))) (const 8) (const 8) .snd (snd .fst)
    (const 1) (const 2)
  have L := aux_lem_24640 (computable_lem_159 (c.comp .fst) p) (computable_lem_2 (hν.comp (aux_decl_90 .fst)) .snd (const 0))
  have q := aux_lem_18339 list_mem_lem_12
    (aux_sym_352 (hδ.comp (aux_decl_90 .fst)) (aux_sym_352 (computable_lem_2 (hν.comp (aux_decl_90 .fst)) .snd (const 0)) (L.comp .fst)))
  refine (mem_of_computable_lem (mem_of_computable_lem q (c.comp .fst)) c).of_eq fun a => ?_
  simp only [← list_iff_lem_7 (auxDef_227 _ _), ← list_iff_lem_3 (auxDef_227 _ _), ← aux_sym_1975, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

theorem eq_of_computable_lem_2 (hk : Computable k) (hm : Computable m) (hr : Computable r) (hs : Computable s)
    (hβ : Computable β) (hC : Computable C) (hV : Computable V) :
    ComputablePred fun a => ∀ l z, (auxDef_227 (g a) (k a) z : ℕ) ∈ C a →
      ∀ t : (Fin (g a) → ℤ) × (Fin (g a) → ℤ), aux_sym_6445.up l = r a • (aux_sym_6445.up z + k a • t) →
        ∀ i j : Fin (m a), ringHomPrimeNormDef_5 ℚ⟮β a⟯ (δ a)
          (aux_decl_158 (auxDef_227 (g a) (s a)) ((V a).getD i []) l / aux_decl_158 (auxDef_227 (g a) (s a)) ((V a).getD j []) l) := by
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := aux_decl_90 .fst
  have e : Computable fun x : ((α × ℕ) × ℕ) × ℕ =>
      ((V x.1.1.1).getD x.1.2 []).getD x.1.1.2 0 / ((V x.1.1.1).getD x.2 []).getD x.1.1.2 0 :=
    computable_lem_602 (computable_lem_2 (computable_lem_2 (hV.comp (aux_decl_90 (aux_decl_90 .fst))) (snd .fst) (const [])) (snd (aux_decl_90 .fst)) (const 0))
      (computable_lem_2 (computable_lem_2 (hV.comp (aux_decl_90 (aux_decl_90 .fst))) .snd (const [])) (snd (aux_decl_90 .fst)) (const 0))
  have u := aux_lem_18339 (aux_lem_23729 ⟨ComputableClass.add, ComputableClass.mul⟩)
    (aux_sym_352 (hβ.comp (aux_decl_90 (aux_decl_90 .fst))) (aux_sym_352 (hδ.comp (aux_decl_90 (aux_decl_90 .fst))) e))
  have q := mem_of_computable_lem (mem_of_computable_lem u (aux_lem_230 (hm.comp π))) (aux_lem_230 (hm.comp .fst))
  refine (mem_of_computable_lem (mem_of_computable_lem (aux_lem_13042 (aux_mem_lem_410 .snd (hC.comp π)) (aux_lem_13042
    (eq_of_computable_lem_4 (hg.comp π) (hs.comp π) (hk.comp π) (snd .fst) .snd (hr.comp π) (hk.comp π))
      (aux_lem_18339 q .fst))) ((computable_list_lem_3 hg hk).comp .fst)) (computable_list_lem_3 hg hs)).of_eq fun a => ?_
  simp only [← list_iff_lem_7 (auxDef_227 _ _), ← list_iff_lem_7 (Equiv.refl (Fin (m a))), ← aux_sym_1975,
    aux_decl_158, Equiv.refl_apply, forall_exists_index]

theorem of_computable_lem_4 (hk : Computable k) (hm : Computable m) (hβ : Computable β) (hC : Computable C)
    (hV : Computable V) (hν : Computable ν) : ComputablePred fun a =>
      (aux_sym_2098 (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).aux_decl_507 ℚ⟮β a⟯ (δ a) :=
  (aux_lem_30575 (eq_of_computable_lem_11 hg hδ hν) (eq_of_computable_lem_2 hg hδ hk hm
    (mul (const 4) (computable_lem_428 hg hk)) (mul (mul (const 16) hk) (computable_lem_428 hg hk)) hβ hC hV)).of_eq
      fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.aux_sym_5199, h.fixed⟩⟩

end AuxNs255

open AuxNs255 SchemeGaloisNs aux_sym_9224.aux_sym_7783 IntermediateField

theorem aux_lem_22625 (h : ∀ [Primcodable aux_sym_4014], computableDef_38 → SubmoduleListStruct) : computableListDef_5 := by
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
      (auxDef_96 x.1.2.1 x.2).aux_decl_507 ℚ⟮x.1.1.1.1⟯ x.1.1.1.2 :=
    of_computable_lem_4 (aux_decl_90 (snd .fst)) (snd (aux_decl_90 (aux_decl_90 .fst))) (aux_decl_90 (aux_decl_90 .snd)) (snd (aux_decl_90 .snd))
      (aux_decl_90 (aux_decl_90 (aux_decl_90 .fst))) (aux_decl_90 (aux_decl_90 x)) (aux_decl_90 (snd x)) (snd (snd (aux_decl_90 x)))
  refine ⟨_, aux_lem_24640 (computable_lem_159 L (aux_lem_30575 (aux_lem_30575 v w) (aux_eq_lem_7371 (aux_decl_250 (aux_decl_90 (snd (snd x)))) (snd (aux_decl_90 .snd)))))
    (aux_sym_352 (aux_decl_90 (snd (snd x))) (computable_of_list_lem_33 (computable_lem_604 (aux_decl_90 (snd .fst))
      (aux_decl_90 (aux_decl_90 .snd))) (snd (aux_decl_90 .snd)) (snd (snd (snd x))))), fun α δ n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c v w o => ?_⟩
  · rintro _ ⟨y, ⟨-, ⟨v, w⟩, l⟩, rfl⟩
    exact ⟨_, _, _, v, w, aux_sym_7209 l v⟩
  · obtain ⟨y, p, rfl⟩ := aux_lem_172 v fun z q => (s H z).2 (o.2 z q)
    have l := (aux_sym_9224.AuxNs3469.iff_of_list_lem_9.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩, ⟨v, w⟩, l⟩,
      aux_sym_7209 l v⟩

end AuxNs4304
