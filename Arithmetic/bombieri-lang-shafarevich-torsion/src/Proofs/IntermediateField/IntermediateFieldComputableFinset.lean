import Proofs.IntermediateField.IntermediateFieldMatrixSubmodule2

namespace AuxNs4304.AuxNs255

open AuxNs2092.K SchemeGaloisNs aux_sym_9224.aux_sym_7783 aux_sym_9224.AuxNs3469 IntermediateField

abbrev AuxNs44 : Type := (ℕ × ℕ) × (List ℕ × List (List aux_sym_4014) × List aux_sym_4014) × List (List aux_sym_4014) × List aux_sym_4014 × List (List aux_sym_4014)

noncomputable def auxDef_96 (g : ℕ) (x : AuxNs44) : AuxNs5881 g x.1.1 x.1.2 :=
  aux_sym_2098 g x.1.1 x.1.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def aux_sym_7203 (g k m j T d : ℕ) (S : List aux_sym_4014) : List AuxNs44 := [(k, m)] ×ˢ ((List.range (k ^ g * k ^ g)).sublists' ×ˢ
  aux_sym_6779 (aux_sym_6779 S ((16 * k) ^ g * (16 * k) ^ g)) T ×ˢ aux_sym_6779 S (8 ^ g * 8 ^ g)) ×ˢ
    aux_sym_6779 (aux_sym_6779 S T) m ×ˢ aux_sym_6779 S m ×ˢ aux_sym_6779 (aux_sym_6779 S (m ^ d)) j

noncomputable def aux_sym_10853 (d m : ℕ) (Q : List aux_sym_4014) : List (aux_sym_4014 × List ℕ) :=
  (List.range (m ^ d)).map fun c => (Q.getD c 0, (List.range d).map (aux_sym_102 m c))

theorem aux_sym_7209 {g n : ℕ} {x : AuxNs44} {K : AuxStruct297} (l : x.2.2.2.1.length = x.1.2) (v : (auxDef_96 g x).AuxNs91 K n)
    (A : AuxNs4256 K) (h : (auxDef_96 g x).AuxNs566 A) :
    AuxNs5676 (x.2.2.2.1, x.2.2.2.2.map (aux_sym_10853 (auxDef_1742 g (16 * x.1.1)) x.1.2)) A := by
  obtain ⟨⟨k, m⟩, c, V, O, F⟩ := x
  obtain rfl : O.length = m := l
  have o : O.get = fun i => O.getD i.1 0 := funext fun i => by simp
  obtain ⟨ch, p, q⟩ := h
  refine ⟨List.forall_mem_iff_get.2 (o ▸ v.aux_sym_1762.1), List.forall_mem_map.2 fun Q m => List.forall_mem_map.2
    ((list_iff_lem_7 finFunctionFinEquiv).1 (List.forall_mem_map.1 v.aux_sym_1762.2 Q m)), ch, o ▸ p, fun y =>
      (q y).trans (and_congr_right' (List.forall_mem_map.trans (Iff.symm (List.forall_mem_map.trans
        (forall₂_congr fun Q _ => Eq.congr_left (.symm ?_))))))⟩
  have s : ∀ t (f : ℕ → aux_sym_4014), ((List.range t).map f).sum = ∑ i : Fin t, f i := fun _ => Finset.sum_range
  have s' : ∀ t (f : ℕ → aux_sym_4014), ((List.range t).map f).prod = ∏ i : Fin t, f i := fun _ => Finset.prod_range
  simp only [aux_sym_10853, List.map_map, s, s', Function.comp_apply]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ fun μ => by
    simp only [aux_eq_lem_1175]
    simp [aux_decl_158]

theorem aux_lem_172 {g k m n : ℕ} {K : AuxStruct297} {c : AuxNs5881 g k m} (v : c.AuxNs91 K n) {S : List aux_sym_4014}
    (h : ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨ (∃ Q ∈ c.aux_sym_4531, ∃ μ, Q μ = z) → z ∈ S) :
    ∃ y, ((k, m), y) ∈ aux_sym_7203 g k m c.aux_sym_4531.length ((16 * k * aux_sym_608 g k) ^ g * (16 * k * aux_sym_608 g k) ^ g)
      (auxDef_1742 g (16 * k)) S ∧ auxDef_96 g ((k, m), y) = c := by
  classical
  have r {ι : Type} {t : ℕ} (e : ι ≃ Fin t) {w : ι → aux_sym_4014} (o : ∀ b, w b ∈ S) : ∃ u ∈ aux_sym_6779 S t, aux_decl_158 e u = w :=
    aux_lem_25038 e (ρ := id) 0 fun b => ⟨_, o b, rfl⟩
  have : NeZero (16 * k * aux_sym_608 g k) := ⟨by simp [aux_sym_608, auxDef_1742, v.ne_zero]⟩
  obtain ⟨z₁, z₂⟩ := v.zero 0 rfl
  have b {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, Nat.pos_of_ne_zero v.ne_zero]
  obtain ⟨W, w₁, w₂⟩ := aux_lem_25038 (auxDef_227 _ _) [] fun l => r (auxDef_227 _ _) fun b => h _ (.inl ⟨l, b, rfl⟩)
  obtain ⟨ν, n₁, n₂⟩ := r (auxDef_227 g 8) fun a => h _ (.inl ⟨_, _, z₂ a (fun i => ⟨_, b (i := a.1 i)⟩,
    fun i => ⟨_, b (i := a.2 i)⟩) (by simp [aux_sym_6445.up, funext_iff])⟩)
  obtain ⟨V, v₁, v₂⟩ := aux_lem_25038 (.refl _) [] fun i => r (auxDef_227 _ _) fun l => h _ (.inr (.inl ⟨i, l, rfl⟩))
  obtain ⟨O, o₁, o₂⟩ := r (.refl _) fun i => h _ (.inr (.inl ⟨i, _, z₁ i⟩))
  choose! f f₁ f₂ using fun Q (o : Q ∈ c.aux_sym_4531) => r finFunctionFinEquiv fun μ => h _ (.inr (.inr ⟨Q, o, μ, rfl⟩))
  refine ⟨(((List.range (k ^ g * k ^ g)).filter fun x => ∃ a ∈ c.classes, (auxDef_227 g k a : ℕ) = x, W, ν), V, O,
    c.aux_sym_4531.map f), ?_, ?_⟩
  · simp only [aux_sym_7203, List.mem_product, List.mem_singleton, List.mem_sublists', List.filter_sublist, w₁, n₁, v₁, o₁,
      true_and]
    exact iff_of_list_lem_9.2 ⟨List.length_map _, List.forall_mem_map.2 f₁⟩
  · cases c
    rw [auxDef_96, aux_sym_2098, AuxNs5881.mk.injEq]
    exact ⟨by simp [Fin.val_inj, -Prod.exists], w₂, n₂, v₂, o₂,
      List.map_map.trans ((List.map_congr_left f₂).trans (List.map_id' _))⟩

variable {α : Type} [Primcodable α]

theorem computable_of_list_lem_25 {β γ : Type} [Primcodable β] [Primcodable γ] {l : α → List β} {l' : α → List γ}
    (h : Computable l) (h' : Computable l') : Computable fun a => l a ×ˢ l' a :=
  computable_of_list_lem h (h := fun a b => (l' a).map (Prod.mk b)) (by fun_prop)

variable [Primcodable aux_sym_4014] {g k m j T d : α → ℕ}

theorem computable_of_list_lem_2 {S : α → List aux_sym_4014} (hg : Computable g) (hk : Computable k) (hm : Computable m)
    (hj : Computable j) (hT : Computable T) (hd : Computable d) (hS : Computable S) :
    Computable fun a => aux_sym_7203 (g a) (k a) (m a) (j a) (T a) (d a) (S a) :=
  have N := pow (mul (const 16) hk) hg
  (computable_of_list_lem_25 (aux_decl_83 (const []) (aux_sym_352 hk hm)) (computable_of_list_lem_25 (computable_of_list_lem_25
    (computable_lem_875 (computable_list_lem_3 hg hk)) (computable_of_list_lem_25 (computable_of_list_lem_23 (computable_of_list_lem_23 hS (mul N N)) hT)
      (computable_of_list_lem_23 hS (mul (pow (const 8) hg) (pow (const 8) hg))))) (computable_of_list_lem_25
        (computable_of_list_lem_23 (computable_of_list_lem_23 hS hT) hm) (computable_of_list_lem_25 (computable_of_list_lem_23 hS hm)
          (computable_of_list_lem_23 (computable_of_list_lem_23 hS (pow hm hd)) hj))))).of_eq fun _ => (aux_sym_7203.eq_1 ..).symm

theorem computable_of_list_lem_33 {F : α → List (List aux_sym_4014)} (hd : Computable d) (hm : Computable m) (hF : Computable F) :
    Computable fun a => (F a).map (aux_sym_10853 (d a) (m a)) := by
  have := pow hm hd
  unfold aux_sym_10853
  refine map hF (map (aux_lem_230 (this.comp .fst)) ?_)
  fun_prop

end AuxNs255

open AuxNs255 SchemeGaloisNs aux_sym_9224.aux_sym_7783 IntermediateField

theorem aux_lem_1525 (h : ∀ [Primcodable aux_sym_4014], computableDef_38 → SubmoduleListStruct) : computableListDef_15 := by
  intro _ c
  classical
  have : ComputableClass := ⟨c.1, c.2⟩
  obtain ⟨S, hS, s⟩ := aux_sym_9224.AuxNs810.computable_list_iff_lem_5
  have π : Computable fun x : ((aux_sym_4014 × ℕ) × ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2.1 := aux_decl_90 (snd .fst)
  have T := pow (mul (mul (const 16) (aux_decl_90 .snd)) (computable_lem_428 π (aux_decl_90 .snd))) π
  have H := aux_lem_230 (add (snd (Computable.snd (α := aux_sym_4014 × ℕ) (β := ℕ × ℕ))) (const 1))
  have L := computable_of_list_lem_22 (computable_of_list_lem_25 H (computable_of_list_lem_25 H H)) (computable_of_list_lem_2 π
    (aux_decl_90 .snd) (aux_decl_90 (snd .snd)) (snd (snd .snd)) (mul T T) (computable_lem_604 π (aux_decl_90 .snd)) (hS.comp (snd (snd .fst))))
  have x : Computable fun x : ((aux_sym_4014 × ℕ) × ℕ × ℕ) × AuxNs44 => x.2.2 := snd .snd
  have v : ComputablePred fun x : ((aux_sym_4014 × ℕ) × ℕ × ℕ) × AuxNs44 => (auxDef_96 x.1.2.1 x.2).AuxNs91 ℚ⟮x.1.1.1⟯ x.1.1.2 :=
    of_computable_lem_17 (h c) (aux_decl_90 (snd .fst)) (aux_decl_90 (aux_decl_90 .snd)) (snd (aux_decl_90 .snd)) (snd (aux_decl_90 .fst)) (aux_decl_90 (aux_decl_90 x))
      (aux_decl_90 (snd (aux_decl_90 x))) (aux_decl_90 (snd x)) (snd (snd (snd x))) (snd (snd (aux_decl_90 x))) (aux_decl_90 (snd (snd x))) (aux_decl_90 (aux_decl_90 .fst))
  refine ⟨_, aux_lem_24640 (computable_lem_159 L (aux_lem_30575 v (aux_eq_lem_7371 (aux_decl_250 (aux_decl_90 (snd (snd x)))) (snd (aux_decl_90 .snd)))))
    (aux_sym_352 (aux_decl_90 (snd (snd x))) (computable_of_list_lem_33 (computable_lem_604 (aux_decl_90 (snd .fst))
      (aux_decl_90 (aux_decl_90 .snd))) (snd (aux_decl_90 .snd)) (snd (snd (snd x))))), fun α n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c v o => ?_⟩
  · rintro _ ⟨y, ⟨-, v, l⟩, rfl⟩
    exact ⟨_, _, _, v, aux_sym_7209 l v⟩
  · obtain ⟨y, p, rfl⟩ := aux_lem_172 v fun z q => (s H z).2 (o.2 z q)
    have l := (aux_sym_9224.AuxNs3469.iff_of_list_lem_9.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩, v, l⟩,
      aux_sym_7209 l v⟩

end AuxNs4304
