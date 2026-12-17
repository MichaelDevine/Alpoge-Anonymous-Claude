import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff

namespace AuxNs4304

open AuxNs255 SchemeGaloisNs aux_sym_9224.aux_sym_7783 IntermediateField

variable [Primcodable aux_sym_4014]

attribute [local irreducible] AuxNs5881.aux_decl_673 in
theorem aux_lem_29210 [ComputableClass] : ComputablePred fun x : ((aux_sym_4014 × ℕ × ℕ) × ℕ) × AuxNs44 × AuxNs44 =>
    (auxDef_96 x.1.2 x.2.1).aux_decl_673 (auxDef_96 x.1.2 ((x.2.1.1.1, x.2.2.1.2), x.2.2.2)) ℚ⟮x.1.1.1⟯ x.1.1.2.1 x.1.1.2.2 :=
  have x : Computable fun x : ((aux_sym_4014 × ℕ × ℕ) × ℕ) × AuxNs44 × AuxNs44 => x.2.1 := aux_decl_90 .snd
  have y : Computable fun x : ((aux_sym_4014 × ℕ × ℕ) × ℕ) × AuxNs44 × AuxNs44 => x.2.2 := snd .snd
  (of_computable_lem_59 (C := fun x => x.2.1.2.1.1) (C' := fun x => x.2.2.2.1.1) (W := fun x => x.2.1.2.1.2.1)
    (W' := fun x => x.2.2.2.1.2.1) (F := fun x => x.2.1.2.2.2.2) (F' := fun x => x.2.2.2.2.2.2)
    (ν := fun x => x.2.1.2.1.2.2) (ν' := fun x => x.2.2.2.1.2.2) (snd .fst) (aux_decl_90 (aux_decl_90 x)) (snd (aux_decl_90 x)) (snd (aux_decl_90 y))
    (aux_decl_90 (snd (aux_decl_90 .fst))) (snd (snd (aux_decl_90 .fst))) (aux_decl_90 (aux_decl_90 .fst)) (aux_decl_90 (snd (snd x))) (aux_decl_90 (snd (snd y)))
    (aux_decl_90 (snd (snd (snd x)))) (aux_decl_90 (snd (snd (snd y))))).of_eq fun _ => Iff.rfl

structure AuxStruct19 (α δ ζ : aux_sym_4014) (n g k q R : ℕ) (x : AuxNs44) : Prop where
  exponent : x.1.1 = k
  length : x.2.2.2.1.length = x.1.2
  valid : (auxDef_96 g x).AuxNs91 ℚ⟮α⟯ n
  two : (auxDef_96 g x).aux_decl_507 ℚ⟮α⟯ (2 * δ)
  three : (auxDef_96 g x).AuxStruct145 ℚ⟮α⟯ (3 * δ)
  aux_sym_3124 : (auxDef_96 g x).AuxNs3805 ζ q R

theorem aux_lem_9206 (c : computableDef_38) (D : SubmoduleListStruct) :
    ∃ L : (((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ × ℕ) × ℕ × aux_sym_4014 × ℕ × ℕ → List AuxNs44, Computable L ∧ ∀ α δ n g H k ζ q R,
      (∀ x ∈ L ((((α, δ), n), g, H), k, ζ, q, R), AuxStruct19 α δ ζ n g k q R x) ∧
      ∀ m (c : AuxNs5881 g k m), c.AuxNs91 ℚ⟮α⟯ n → c.aux_decl_507 ℚ⟮α⟯ (2 * δ) → c.AuxStruct145 ℚ⟮α⟯ (3 * δ) → c.AuxNs3805 ζ q R →
        c.aux_sym_270 H → ∃ y, ((k, m), y) ∈ L ((((α, δ), n), g, H), k, ζ, q, R) ∧ auxDef_96 g ((k, m), y) = c := by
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
    of_computable_lem_17 D (aux_decl_90 (snd .fst)) (aux_decl_90 (aux_decl_90 .snd)) (snd (aux_decl_90 .snd)) (snd (aux_decl_90 .fst)) (aux_decl_90 (aux_decl_90 x))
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
  have L' := computable_lem_159 L (aux_lem_30575 (aux_lem_30575 v (aux_lem_30575 w u)) (aux_eq_lem_7371 (aux_decl_250 (aux_decl_90 (snd (snd x)))) (snd (aux_decl_90 .snd))))
  have y : Computable fun x : ((((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ × ℕ) × ℕ × aux_sym_4014 × ℕ × ℕ) × AuxNs44 => x.1.2.2 := snd (snd .fst)
  have f : ComputablePred fun x : ((((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ × ℕ) × ℕ × aux_sym_4014 × ℕ × ℕ) × AuxNs44 => x.2.1.1 ≠ 0 ∧
      (auxDef_96 x.1.1.2.1 x.2).AuxNs3805 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 :=
    ne_zero_of_computable_lem_2 (aux_decl_90 (snd (aux_decl_90 .fst))) (aux_decl_90 (aux_decl_90 .snd)) (aux_decl_90 (snd y)) (snd (snd y)) (aux_decl_90 y)
      (aux_decl_90 (aux_decl_90 (snd .snd))) (aux_decl_90 (snd (aux_decl_90 (snd .snd))))
  refine ⟨_, computable_lem_159 (L'.comp .fst) (aux_lem_30575 f (aux_eq_lem_7371 (aux_decl_90 (aux_decl_90 .snd)) (aux_decl_90 (snd .fst)))),
    fun α δ n g H k ζ q R => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq]
  refine ⟨fun y ⟨⟨_, ⟨v, w, u⟩, l⟩, f, e⟩ => ⟨e, l, v, w, u, f.2⟩, fun m c v w u f o => ?_⟩
  obtain ⟨y, p, rfl⟩ := aux_lem_172 v fun z q => (s H z).2 (o.2 z q)
  have l := (aux_sym_9224.AuxNs3469.iff_of_list_lem_9.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
    (List.mem_product.1 p).2).2).2).1).1
  have := o.1
  exact ⟨_, ⟨⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩,
    ⟨v, w, u⟩, l⟩, ⟨v.ne_zero, f⟩, trivial⟩, rfl⟩

theorem computable_ne_zero_lem (c : computableDef_38) :
    ∃ Z : ℕ → aux_sym_4014, Computable Z ∧ ∀ N, N ≠ 0 → IsPrimitiveRoot (Z N) N := by
  have : ComputableClass := ⟨c.1, c.2⟩
  obtain ⟨Z, aux_sym_5944, z⟩ := aux_lem_6996 (r := fun (N : ℕ) (ζ : aux_sym_4014) => ζ ^ N = 1 ∧ ∀ l ∈ List.range N, 0 < l → ¬ ζ ^ l = 1)
    (aux_lem_30575 (aux_eq_lem_7371 (aux_lem_15354 .snd .fst) (const 1)) (mem_of_computable_list_lem (r := fun (x : ℕ × aux_sym_4014) l => 0 < l → ¬ x.2 ^ l = 1)
      (aux_lem_13042 (aux_lem_30804 (const 0) .snd) (aux_eq_lem_7371 (aux_lem_15354 (snd .fst) .snd) (const 1)).not) (aux_lem_230 .fst))) fun N => by
    rcases eq_or_ne N 0 with rfl | o
    · exact ⟨1, pow_zero _, by simp⟩
    have := NeZero.mk o
    obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot aux_sym_4014 N
    exact ⟨ζ, h.pow_eq_one, fun l m p => h.pow_ne_one_of_pos_of_lt p.ne' (List.mem_range.1 m)⟩
  exact ⟨Z, aux_sym_5944, fun N o => .mk_of_lt _ o.bot_lt (z N).1 fun l p m => (z N).2 l (List.mem_range.2 m) p⟩

end AuxNs4304
