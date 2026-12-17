import Proofs.IntermediateField.IntermediateFieldMatrixComputableNeZero

namespace AuxNs4304

open AuxNs2092.K Matrix SchemeGaloisNs aux_sym_9224.aux_sym_7783 IntermediateField AuxNs255

theorem submodule_sum_iff_of_list_lem {X : Type} {m m' d : ℕ} (P : List X) (o : Fin m → aux_sym_4014) (v : Fin m → X → aux_sym_4014)
    (v' : Fin m' → X → aux_sym_4014) : (∃ G : Fin m' → (Fin d → Fin m) → aux_sym_4014, (∃ i, ∑ μ, G i μ * ∏ t, o (μ t) ≠ 0) ∧
      ∀ p ∈ P, ∀ i j, (∑ μ, G i μ * ∏ t, v (μ t) p) * v' j p = (∑ μ, G j μ * ∏ t, v (μ t) p) * v' i p) ↔
    ∃ i, (fun b : Fin m' × (Fin d → Fin m) => (if b.1 = i then 1 else 0) * ∏ t, o (b.2 t)) ∉ Submodule.span aux_sym_4014
      {r | ∃ p ∈ P, ∃ i j, (fun b : Fin m' × (Fin d → Fin m) =>
        ((if b.1 = i then v' j p else 0) - if b.1 = j then v' i p else 0) * ∏ t, v (b.2 t) p) = r} := by
  have e (G : Fin m' × (Fin d → Fin m) → aux_sym_4014) (i) (c : aux_sym_4014) (f : (Fin d → Fin m) → aux_sym_4014) :
      (G ⬝ᵥ fun b => (if b.1 = i then c else 0) * f b.2) = (∑ μ, G (i, μ) * f μ) * c := by
    simp [dotProduct, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc, mul_comm c]
  have e' (G : Fin m' × (Fin d → Fin m) → aux_sym_4014) (i j) (c c' : aux_sym_4014) (f : (Fin d → Fin m) → aux_sym_4014) :
      (G ⬝ᵥ fun b => ((if b.1 = i then c else 0) - if b.1 = j then c' else 0) * f b.2) =
        (∑ μ, G (i, μ) * f μ) * c - (∑ μ, G (j, μ) * f μ) * c' := by
    rw [← e, ← e, ← dotProduct_sub]
    exact congrArg _ (funext fun b => sub_mul _ _ _)
  simp only [aux_iff_lem_1391, not_forall, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  refine ⟨fun ⟨G, ⟨i, z⟩, h⟩ => ⟨i, fun b => G b.1 b.2, ?_, by rwa [e _ _ _ fun μ => ∏ t, o (μ t), mul_one]⟩,
    fun ⟨i, G, h, z⟩ => ⟨fun i μ => G (i, μ), ⟨i, by rwa [e _ _ _ fun μ => ∏ t, o (μ t), mul_one] at z⟩,
      fun p m i j => ?_⟩⟩
  · rintro _ p m i j rfl
    rw [e' _ _ _ _ _ fun μ => ∏ t, v (μ t) p, h p m, sub_self]
  · exact sub_eq_zero.1 ((e' G i j _ _ fun μ => ∏ t, v (μ t) p).symm.trans (h _ p m i j rfl))

noncomputable def aux_sym_201 (V : List (List aux_sym_4014)) (i l : ℕ) : aux_sym_4014 := (V.getD i []).getD l 0

theorem aux_mem_lem_2476 (V : List (List aux_sym_4014)) (i l : ℕ) : aux_sym_201 V i l ∈ 0 :: V.flatten := by
  unfold aux_sym_201
  rcases lt_or_ge l (V.getD i []).length with h | h
  · rcases lt_or_ge i V.length with k | k
    · refine .tail _ (List.mem_flatten.2 ⟨V.getD i [], ?_, List.getD_eq_getElem _ _ h ▸ List.getElem_mem h⟩)
      exact List.getD_eq_getElem _ _ k ▸ List.getElem_mem k
    · rw [List.getD_eq_default _ _ k] at h
      exact absurd h (Nat.not_lt_zero _)
  · exact List.getD_eq_default _ _ h ▸ .head _

section
variable {g s : ℕ} {P : List (ℕ × ℕ)} (h : P ⊆ List.range (s ^ g * s ^ g) ×ˢ List.range (s ^ g * s ^ g))
  {φ : ℕ × ℕ → Prop}

def aux_sym_1882 (g s : ℕ) (P : List (ℕ × ℕ)) : Set (aux_sym_6119 (Fin g) s × aux_sym_6119 (Fin g) s) :=
  {p | ((auxDef_227 g s p.1 : ℕ), (auxDef_227 g s p.2 : ℕ)) ∈ P}

include h

theorem aux_lem_24545 : (∀ p ∈ aux_sym_1882 g s P, φ (auxDef_227 g s p.1, auxDef_227 g s p.2)) ↔ ∀ p ∈ P, φ p := by
  refine ⟨fun k p m => ?_, fun k p m => k _ m⟩
  obtain ⟨a, b⟩ := List.mem_product.1 (h m)
  simpa using k ((auxDef_227 g s).symm ⟨_, List.mem_range.1 a⟩, (auxDef_227 g s).symm ⟨_, List.mem_range.1 b⟩)
    (by simpa [aux_sym_1882] using m)

theorem aux_iff_lem_643 : (∃ p ∈ aux_sym_1882 g s P, φ (auxDef_227 g s p.1, auxDef_227 g s p.2)) ↔ ∃ p ∈ P, φ p := by
  simpa using (aux_lem_24545 h (φ := fun p => ¬ φ p)).not

end

theorem aux_iff_lem_1840 {g k m m' q d : ℕ} (C C' W W' V V' F F' ν ν' O O') {P : List (ℕ × ℕ)}
    (h : P ⊆ List.range ((16 * k * aux_sym_608 g k) ^ g * (16 * k * aux_sym_608 g k) ^ g) ×ˢ
      List.range ((16 * k * aux_sym_608 g k) ^ g * (16 * k * aux_sym_608 g k) ^ g)) :
    (aux_sym_2098 g k m C W ν V O F).AuxNs2020 (aux_sym_2098 g k m' C' W' ν' V' O' F') q d (aux_sym_1882 _ _ P) ↔
      (∀ x ∈ List.range ((16 * k * aux_sym_608 g k) ^ g * (16 * k * aux_sym_608 g k) ^ g),
        (∃ t, lift g (16 * k * aux_sym_608 g k) x = q • t) → ∃ p ∈ P, p.1 = x) ∧
      ∃ G : Fin m' → (Fin d → Fin m) → aux_sym_4014, (∃ i, ∑ μ, G i μ * ∏ t, O.getD (μ t) 0 ≠ 0) ∧ ∀ p ∈ P, ∀ i j : Fin m',
        (∑ μ, G i μ * ∏ t, aux_sym_201 V (μ t) p.1) * aux_sym_201 V' j p.2 = (∑ μ, G j μ * ∏ t, aux_sym_201 V (μ t) p.1) * aux_sym_201 V' i p.2 := by
  refine and_congr ?_ (exists_congr fun G => and_congr_right' (aux_lem_24545 h (φ := fun p => ∀ i j : Fin m',
    (∑ μ, G i μ * ∏ t, aux_sym_201 V (μ t) p.1) * aux_sym_201 V' j p.2 = (∑ μ, G j μ * ∏ t, aux_sym_201 V (μ t) p.1) * aux_sym_201 V' i p.2)))
  simp only [← list_iff_lem_7 (auxDef_227 _ _), ← aux_sym_1975, ← aux_iff_lem_643 h]
  exact forall₂_congr fun l _ => ⟨fun ⟨_, m⟩ => ⟨_, m, rfl⟩,
    fun ⟨p, m, e⟩ => ⟨p.2, (auxDef_227 _ _).injective (Fin.ext e) ▸ m⟩⟩

variable [Primcodable aux_sym_4014] [ComputableClass] {α : Type} [Primcodable α] {g k m m' q d s : α → ℕ} {β : α → aux_sym_4014}
  {C C' : α → List ℕ} {W W' V V' F F' : α → List (List aux_sym_4014)} {ν ν' O O' : α → List aux_sym_4014} {P : α → List (ℕ × ℕ)}

omit [Primcodable aux_sym_4014] [ComputableClass] in
theorem aux_lem_5438 {σ : Type} [Primcodable σ] {l : α → List σ} {p : α × σ → Prop} (hp : ComputablePred p)
    (hl : Computable l) : ComputablePred fun a => ∃ b ∈ l a, p (a, b) := aux_lem_10112 (r := fun a b => p (a, b)) hp hl

omit [ComputableClass] in
theorem computable_lem_210 {i l : α → ℕ} (hV : Computable V) (hi : Computable i) (hl : Computable l) :
    Computable fun a => aux_sym_201 (V a) (i a) (l a) := computable_lem_2 (computable_lem_2 hV hi (const [])) hl (const 0)

theorem sum_prod_ne_zero_of_computable_lem (hm : Computable m) (hm' : Computable m') (hd : Computable d) (hV : Computable V)
    (hV' : Computable V') (hO : Computable O) (hP : Computable P) : ComputablePred fun a =>
      ∃ G : Fin (m' a) → (Fin (d a) → Fin (m a)) → aux_sym_4014, (∃ i, ∑ μ, G i μ * ∏ t, (O a).getD (μ t) 0 ≠ 0) ∧
        ∀ p ∈ P a, ∀ i j : Fin (m' a), (∑ μ, G i μ * ∏ t, aux_sym_201 (V a) (μ t) p.1) * aux_sym_201 (V' a) j p.2 =
          (∑ μ, G j μ * ∏ t, aux_sym_201 (V a) (μ t) p.1) * aux_sym_201 (V' a) i p.2 := by
  classical
  have n := pow hm hd
  have t := mul hm' n
  have one {σ : Type} [Primcodable σ] {π : σ → α} {i : σ → ℕ} {x : σ → aux_sym_4014} (hπ : Computable π) (hi : Computable i)
      (hx : Computable x) : Computable fun y : σ × ℕ => if y.2 / m (π y.1) ^ d (π y.1) = i y.1 then x y.1 else 0 :=
    aux_sym_9224.aux_sym_7783.aux_lem_591 (aux_eq_lem_7371 (aux_decl_448 .snd (n.comp (hπ.comp .fst))) (hi.comp .fst)) (hx.comp .fst) (const 0)
  have aux_sym_1611 {σ : Type} [Primcodable σ] {π : σ → α} (hπ : Computable π) : Computable fun y : (σ × ℕ) × ℕ =>
      aux_sym_102 (m (π y.1.1)) (y.1.2 % m (π y.1.1) ^ d (π y.1.1)) y.2 :=
    computable_lem_545 (hm.comp (hπ.comp (aux_decl_90 .fst))) (aux_lem_87 (snd .fst) (n.comp (hπ.comp (aux_decl_90 .fst)))) .snd
  have w := aux_lem_24640 (aux_lem_230 (t.comp (Computable.fst (β := ℕ)))) (aux_sym_3692 (one .fst .snd (const 1)) (prod_lem_3 (aux_lem_24640
    (aux_lem_230 (hd.comp (aux_decl_90 .fst))) (computable_lem_2 (hO.comp (aux_decl_90 (aux_decl_90 .fst))) (aux_sym_1611 .fst) (const 0)))))
  have x : Computable fun y : α × (ℕ × ℕ) × ℕ × ℕ => y.2.2 := snd .snd
  have R := aux_lem_24640 (computable_of_list_lem_25 hP (computable_of_list_lem_25 (aux_lem_230 hm') (aux_lem_230 hm')))
    (aux_lem_24640 (aux_lem_230 (t.comp .fst)) (aux_sym_3692 (computable_lem_420
      (one .fst (aux_decl_90 x) (computable_lem_210 (hV'.comp .fst) (snd x) (snd (aux_decl_90 .snd))))
      (one .fst (snd x) (computable_lem_210 (hV'.comp .fst) (aux_decl_90 x) (snd (aux_decl_90 .snd))))) (prod_lem_3 (aux_lem_24640
        (aux_lem_230 (hd.comp (aux_decl_90 .fst))) (computable_lem_210 (hV.comp (aux_decl_90 (aux_decl_90 .fst))) (aux_sym_1611 .fst) (aux_decl_90 (aux_decl_90 (snd (aux_decl_90 .fst)))))))))
  refine (aux_lem_5438 (mem_of_computable_list_lem_6 (t.comp .fst) w (R.comp .fst)).not (aux_lem_230 hm')).of_eq fun a => ?_
  let e : Fin (m' a) × (Fin (d a) → Fin (m a)) ≃ Fin (m' a * m a ^ d a) :=
    (Equiv.prodCongr (.refl _) finFunctionFinEquiv).trans finProdFinEquiv
  have e₁ (b) : (e b : ℕ) / m a ^ d a = b.1 :=
    congrArg (fun x : Fin _ × Fin _ => (x.1 : ℕ)) (finProdFinEquiv.symm_apply_apply (b.1, finFunctionFinEquiv b.2))
  have e₂ (b) : (e b : ℕ) % m a ^ d a = finFunctionFinEquiv b.2 :=
    congrArg (fun x : Fin _ × Fin _ => (x.2 : ℕ)) (finProdFinEquiv.symm_apply_apply (b.1, finFunctionFinEquiv b.2))
  have p : ∀ f : ℕ → aux_sym_4014, ((List.range (d a)).map f).prod = ∏ j : Fin (d a), f j := fun f => Finset.prod_range f
  refine .trans ?_ (submodule_sum_iff_of_list_lem (P a) (fun i => (O a).getD i 0) (fun i p => aux_sym_201 (V a) i p.1)
    fun i p => aux_sym_201 (V' a) i p.2).symm
  rw [← list_iff_lem_3 (Equiv.refl _)]
  refine exists_congr fun i => not_congr ((submodule_lem_16 e).symm.trans (iff_of_eq (congrArg₂ (fun S v => v ∈ Submodule.span aux_sym_4014 S) ?_ ?_)))
  · ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and]
    simp only [Prod.exists, List.mem_product, and_assoc, exists_and_left,
      ← list_iff_lem_3 (Equiv.refl (Fin (m' a))), Equiv.refl_apply]
    refine exists₂_congr fun x y => and_congr_right' (exists₂_congr fun i j => Eq.congr_left (funext fun b => ?_))
    simp only [AuxNs255.aux_decl_158, list_eq_lem_23, e₁, e₂, p, aux_eq_lem_1175, Fin.val_inj]
  · funext b
    simp only [Function.comp, aux_decl_546, list_eq_lem_23, e₁, e₂, p, aux_eq_lem_1175, Fin.val_inj, Equiv.refl_apply]

omit [Primcodable aux_sym_4014] [ComputableClass] in
theorem list_eq_of_computable_lem_4 (hg : Computable g) (hs : Computable s) (hq : Computable q) (hP : Computable P) :
    ComputablePred fun a => ∀ x ∈ List.range (s a ^ g a * s a ^ g a),
      (∃ t, lift (g a) (s a) x = q a • t) → ∃ p ∈ P a, p.1 = x :=
  mem_of_computable_lem (aux_lem_13042 (eq_of_computable_lem_8 (hg.comp .fst) (hs.comp .fst) .snd (hq.comp .fst))
    (aux_lem_5438 (aux_eq_lem_7371 (aux_decl_90 .snd) (snd .fst)) (hP.comp .fst))) (computable_list_lem_3 hg hs)

theorem eq_of_computable_lem_6 (hm : Computable m) (hm' : Computable m') (hβ : Computable β) (hV : Computable V)
    (hV' : Computable V') (hP : Computable P) : ComputablePred fun a => ∀ σ : AuxNs181 ℚ⟮β a⟯, ∀ p ∈ P a, ∃ p' ∈ P a,
      (∀ i j : Fin (m a), σ.1 (aux_sym_201 (V a) i p.1) * aux_sym_201 (V a) j p'.1 = σ.1 (aux_sym_201 (V a) j p.1) * aux_sym_201 (V a) i p'.1) ∧
      ∀ i j : Fin (m' a),
        σ.1 (aux_sym_201 (V' a) i p.2) * aux_sym_201 (V' a) j p'.2 = σ.1 (aux_sym_201 (V' a) j p.2) * aux_sym_201 (V' a) i p'.2 := by
  obtain ⟨I, hI, image⟩ := aux_sym_9224.AuxNs810.computable_list_iff_lem_2 aux_sym_9224.aux_lem_26308
  have f {V : α → List (List aux_sym_4014)} (h : Computable V) : Computable fun a => (0 : aux_sym_4014) :: (V a).flatten :=
    aux_decl_83 ((computable_of_list_lem_22 h .snd).of_eq fun _ => List.flatMap_id') (const 0)
  have Z := aux_lem_317 (f hV) (f hV')
  have π : Computable fun y : ((((α × List aux_sym_4014) × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => y.1.1.1.1.1 := aux_decl_90 (aux_decl_90 (aux_decl_90 (aux_decl_90 .fst)))
  have one {m : α → ℕ} {V : α → List (List aux_sym_4014)} (hm : Computable m) (hV : Computable V) {c : ℕ × ℕ → ℕ}
      (hc : Computable c) := mem_of_computable_lem (mem_of_computable_lem (aux_eq_lem_7371
        (aux_sym_3692 (computable_of_list_lem_29 (Z.comp π) (snd (aux_decl_90 (aux_decl_90 (aux_decl_90 .fst))))
          (computable_lem_210 (hV.comp π) (snd .fst) (hc.comp (snd (aux_decl_90 (aux_decl_90 .fst))))))
          (computable_lem_210 (hV.comp π) .snd (hc.comp (snd (aux_decl_90 .fst)))))
        (aux_sym_3692 (computable_of_list_lem_29 (Z.comp π) (snd (aux_decl_90 (aux_decl_90 (aux_decl_90 .fst))))
          (computable_lem_210 (hV.comp π) .snd (hc.comp (snd (aux_decl_90 (aux_decl_90 .fst))))))
          (computable_lem_210 (hV.comp π) (snd .fst) (hc.comp (snd (aux_decl_90 .fst))))))
      (aux_lem_230 (hm.comp (aux_decl_90 (aux_decl_90 (aux_decl_90 .fst)))))) (aux_lem_230 (hm.comp (aux_decl_90 (aux_decl_90 .fst))))
  refine (mem_of_computable_lem (mem_of_computable_lem (aux_lem_5438 (aux_lem_30575 (one hm hV .fst) (one hm' hV' .snd)) (hP.comp (aux_decl_90 .fst)))
    (hP.comp .fst)) (hI.comp (aux_sym_352 (aux_decl_83 (const []) hβ) Z))).of_eq fun a => ?_
  have fix (γ : RingAut aux_sym_4014) (h : γ (β a) = β a) : ∀ x ∈ ℚ⟮β a⟯, γ x = x := fun x hx => by
    induction hx using adjoin_induction <;> simp_all
  have l (γ : RingAut aux_sym_4014) (i x) := eq_of_list_lem_37 γ (List.mem_append_left (0 :: (V' a).flatten) (aux_mem_lem_2476 (V a) i x))
  have l' (γ : RingAut aux_sym_4014) (i x) := eq_of_list_lem_37 γ (List.mem_append_right (0 :: (V a).flatten) (aux_mem_lem_2476 (V' a) i x))
  simp only [image, forall_exists_index, and_imp, List.forall_mem_singleton, ← list_iff_lem_7 (Equiv.refl (Fin _)),
    Equiv.refl_apply]
  refine ⟨fun h σ => ?_, ?_⟩
  · simpa only [l, l'] using h _ σ.1 (σ.2 _ (mem_adjoin_simple_self ℚ _)) rfl
  · rintro h _ γ o rfl
    simpa only [l, l'] using h ⟨γ, fix γ o⟩

theorem of_computable_lem_59 (hg : Computable g) (hk : Computable k) (hm : Computable m) (hm' : Computable m')
    (hq : Computable q) (hd : Computable d) (hβ : Computable β) (hV : Computable V) (hV' : Computable V')
    (hO : Computable O) (h_step_27837 : Computable O') : ComputablePred fun a =>
      (aux_sym_2098 (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).aux_decl_673
        (aux_sym_2098 (g a) (k a) (m' a) (C' a) (W' a) (ν' a) (V' a) (O' a) (F' a)) ℚ⟮β a⟯ (q a) (d a) := by
  classical
  have M := computable_lem_428 hg hk
  have T := mul (mul (const 16) hk) M
  have n := computable_list_lem_3 hg T
  have π : Computable fun x : α × List (ℕ × ℕ) => x.1 := .fst
  have τ : Computable fun x : ((α × List (ℕ × ℕ)) × ℕ × ℕ) × ℕ × ℕ => x.1.1.1 := aux_decl_90 (aux_decl_90 .fst)
  have Q : Computable fun x : α × List (ℕ × ℕ) => x.2.map Prod.swap := aux_lem_24640 .snd (aux_sym_352 (snd .snd) (aux_decl_90 .snd))
  have zero := aux_lem_5438 (aux_lem_30575 (eq_zero_of_computable_lem_2 (hg.comp (aux_decl_90 .fst)) (T.comp (aux_decl_90 .fst)) (aux_decl_90 .snd))
    (eq_zero_of_computable_lem_2 (hg.comp (aux_decl_90 .fst)) (T.comp (aux_decl_90 .fst)) (snd .snd)))
    (Computable.snd (α := α) (β := List (ℕ × ℕ)))
  have c := (mul (mul (const 8) hk) M).comp τ
  have double := mem_of_computable_lem (aux_lem_5438 (aux_lem_30575
    (eq_of_computable_lem_4 (hg.comp τ) (T.comp τ) (T.comp τ) (aux_decl_90 .snd) (aux_decl_90 (snd .fst)) (const 2) c)
    (eq_of_computable_lem_4 (hg.comp τ) (T.comp τ) (T.comp τ) (snd .snd) (snd (snd .fst)) (const 2) c)) (snd .fst)) .snd
  refine (aux_lem_5438 (aux_lem_30575 (aux_lem_30575 zero double) (aux_lem_30575
    (eq_of_computable_lem_6 (hm.comp π) (hm'.comp π) (hβ.comp π) (hV.comp π) (hV'.comp π) .snd) (aux_lem_30575
      (aux_lem_30575 (list_eq_of_computable_lem_4 (hg.comp π) (T.comp π) (hq.comp π) .snd) (sum_prod_ne_zero_of_computable_lem (hm.comp π)
        (hm'.comp π) (hd.comp π) (hV.comp π) (hV'.comp π) (hO.comp π) .snd))
      (aux_lem_30575 (list_eq_of_computable_lem_4 (hg.comp π) (T.comp π) (hq.comp π) Q) (sum_prod_ne_zero_of_computable_lem (hm'.comp π)
        (hm.comp π) (hd.comp π) (hV'.comp π) (hV.comp π) (h_step_27837.comp π) Q)))))
    (computable_lem_875 (computable_of_list_lem_25 n n))).of_eq fun a => ?_
  dsimp only
  generalize hs : 16 * k a * aux_sym_608 (g a) (k a) = s
  generalize hL : List.range (s ^ g a * s ^ g a) ×ˢ List.range (s ^ g a * s ^ g a) = L
  subst hs
  have h_step_52826 {m m' : ℕ} (C C' W W' V V' F F' ν ν' O O') {P : List (ℕ × ℕ)} (h : P ⊆ L) :=
    aux_iff_lem_1840 (m := m) (m' := m') (q := q a) (d := d a) C C' W W' V V' F F' ν ν' O O' (hL ▸ h)
  have swap (P : List (ℕ × ℕ)) : Prod.swap ⁻¹' aux_sym_1882 (g a) (16 * k a * aux_sym_608 (g a) (k a)) P =
      aux_sym_1882 _ _ (P.map Prod.swap) := Set.ext fun p => by simp [aux_sym_1882]
  have aux_sym_2220 {P : List (ℕ × ℕ)} (h : P ⊆ L) : P.map Prod.swap ⊆ L := fun _ m => by
    obtain ⟨p, o, rfl⟩ := List.mem_map.1 m
    have := h o
    rw [← hL, List.mem_product] at this ⊢
    exact this.symm
  refine .trans (exists_congr fun P => and_congr List.mem_sublists' Iff.rfl) ⟨fun ⟨P, h, ⟨z, t⟩, u, v, w⟩ => ?_, fun ⟨S, l⟩ => ?_⟩
  · have h := h.subset
    refine ⟨aux_sym_1882 _ _ P, ?_, ?_, fun σ => ?_, (h_step_52826 _ _ _ _ _ _ _ _ _ _ _ _ h).2 v,
      swap P ▸ (h_step_52826 _ _ _ _ _ _ _ _ _ _ _ _ (aux_sym_2220 h)).2 w⟩
    · simpa only [← aux_iff_lem_643 (hL ▸ h), ← aux_sym_1975] using z
    · simpa only [← aux_lem_24545 (hL ▸ h), ← aux_iff_lem_643 (hL ▸ h), ← aux_sym_1975] using t
    · have := u σ
      simp only [← aux_lem_24545 (hL ▸ h), ← aux_iff_lem_643 (hL ▸ h)] at this
      exact this
  · obtain ⟨P, h, rfl⟩ : ∃ P : List (ℕ × ℕ), P.Sublist L ∧ aux_sym_1882 _ _ P = S :=
      ⟨L.filter fun x => ∃ p ∈ S, ((auxDef_227 _ _ p.1 : ℕ), (auxDef_227 _ _ p.2 : ℕ)) = x, List.filter_sublist,
        Set.ext fun p => by
          simp only [aux_sym_1882, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, ← hL, List.mem_product, List.mem_range,
            Fin.is_lt, true_and, Prod.mk.injEq, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq, ← Prod.ext_iff, exists_eq_right]⟩
    refine ⟨P, h, ⟨?_, ?_⟩, fun σ => ?_, (h_step_52826 _ _ _ _ _ _ _ _ _ _ _ _ h.subset).1 l.forward,
      (h_step_52826 _ _ _ _ _ _ _ _ _ _ _ _ (aux_sym_2220 h.subset)).1 (swap P ▸ l.backward)⟩
    · simpa only [← aux_iff_lem_643 (hL ▸ h.subset), ← aux_sym_1975] using l.zero
    · simpa only [← aux_lem_24545 (hL ▸ h.subset), ← aux_iff_lem_643 (hL ▸ h.subset), ← aux_sym_1975] using l.double
    · simp only [← aux_lem_24545 (hL ▸ h.subset), ← aux_iff_lem_643 (hL ▸ h.subset)]
      exact l.aux_sym_940 σ

end AuxNs4304
