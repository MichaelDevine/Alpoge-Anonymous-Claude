import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisNe

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix SchemesCurvesGaloisNs4 LinearRecurrenceNs142.LinearRecurrenceNatNs8 IntermediateField ArtinGaloisNs50

theorem submodule_abs_sum_iff_lem_2 {X : Type} {m m' d : ℕ} (P : List X) (o : Fin m → AlgebraicNumbers) (v : Fin m → X → AlgebraicNumbers)
    (v' : Fin m' → X → AlgebraicNumbers) : (∃ G : Fin m' → (Fin d → Fin m) → AlgebraicNumbers, (∃ i, ∑ μ, G i μ * ∏ t, o (μ t) ≠ 0) ∧
      ∀ p ∈ P, ∀ i j, (∑ μ, G i μ * ∏ t, v (μ t) p) * v' j p = (∑ μ, G j μ * ∏ t, v (μ t) p) * v' i p) ↔
    ∃ i, (fun b : Fin m' × (Fin d → Fin m) => (if b.1 = i then 1 else 0) * ∏ t, o (b.2 t)) ∉ Submodule.span AlgebraicNumbers
      {r | ∃ p ∈ P, ∃ i j, (fun b : Fin m' × (Fin d → Fin m) =>
        ((if b.1 = i then v' j p else 0) - if b.1 = j then v' i p else 0) * ∏ t, v (b.2 t) p) = r} := by
  have e (G : Fin m' × (Fin d → Fin m) → AlgebraicNumbers) (i) (c : AlgebraicNumbers) (f : (Fin d → Fin m) → AlgebraicNumbers) :
      (G ⬝ᵥ fun b => (if b.1 = i then c else 0) * f b.2) = (∑ μ, G (i, μ) * f μ) * c := by
    simp [dotProduct, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc, mul_comm c]
  have e' (G : Fin m' × (Fin d → Fin m) → AlgebraicNumbers) (i j) (c c' : AlgebraicNumbers) (f : (Fin d → Fin m) → AlgebraicNumbers) :
      (G ⬝ᵥ fun b => ((if b.1 = i then c else 0) - if b.1 = j then c' else 0) * f b.2) =
        (∑ μ, G (i, μ) * f μ) * c - (∑ μ, G (j, μ) * f μ) * c' := by
    rw [← e, ← e, ← dotProduct_sub]
    exact congrArg _ (funext fun b => sub_mul _ _ _)
  simp only [linear_recurrence_iff_lem_74, not_forall, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  refine ⟨fun ⟨G, ⟨i, z⟩, h⟩ => ⟨i, fun b => G b.1 b.2, ?_, by rwa [e _ _ _ fun μ => ∏ t, o (μ t), mul_one]⟩,
    fun ⟨i, G, h, z⟩ => ⟨fun i μ => G (i, μ), ⟨i, by rwa [e _ _ _ fun μ => ∏ t, o (μ t), mul_one] at z⟩,
      fun p m i j => ?_⟩⟩
  · rintro _ p m i j rfl
    rw [e' _ _ _ _ _ fun μ => ∏ t, v (μ t) p, h p m, sub_self]
  · exact sub_eq_zero.1 ((e' G i j _ _ fun μ => ∏ t, v (μ t) p).symm.trans (h _ p m i j rfl))

noncomputable def wittSubspaceDef_20 (V : List (List AlgebraicNumbers)) (i l : ℕ) : AlgebraicNumbers := (V.getD i []).getD l 0

theorem abs_eq_lem_1374 (V : List (List AlgebraicNumbers)) (i l : ℕ) : wittSubspaceDef_20 V i l ∈ 0 :: V.flatten := by
  unfold wittSubspaceDef_20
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

def absDef_100 (g s : ℕ) (P : List (ℕ × ℕ)) : Set (MatrixLinearNs1568 (Fin g) s × MatrixLinearNs1568 (Fin g) s) :=
  {p | ((linearRecurrenceDef_2 g s p.1 : ℕ), (linearRecurrenceDef_2 g s p.2 : ℕ)) ∈ P}

include h

theorem artin_galois_iff_lem_620 : (∀ p ∈ absDef_100 g s P, φ (linearRecurrenceDef_2 g s p.1, linearRecurrenceDef_2 g s p.2)) ↔ ∀ p ∈ P, φ p := by
  refine ⟨fun k p m => ?_, fun k p m => k _ m⟩
  obtain ⟨a, b⟩ := List.mem_product.1 (h m)
  simpa using k ((linearRecurrenceDef_2 g s).symm ⟨_, List.mem_range.1 a⟩, (linearRecurrenceDef_2 g s).symm ⟨_, List.mem_range.1 b⟩)
    (by simpa [absDef_100] using m)

theorem artin_galois_iff_lem_216 : (∃ p ∈ absDef_100 g s P, φ (linearRecurrenceDef_2 g s p.1, linearRecurrenceDef_2 g s p.2)) ↔ ∃ p ∈ P, φ p := by
  simpa using (artin_galois_iff_lem_620 h (φ := fun p => ¬ φ p)).not

end

theorem matrix_linear_iff_of_inj_lem_12 {g k m m' q d : ℕ} (C C' W W' V V' F F' ν ν' O O') {P : List (ℕ × ℕ)}
    (h : P ⊆ List.range ((16 * k * artinGaloisDef_112 g k) ^ g * (16 * k * artinGaloisDef_112 g k) ^ g) ×ˢ
      List.range ((16 * k * artinGaloisDef_112 g k) ^ g * (16 * k * artinGaloisDef_112 g k) ^ g)) :
    (matrixLinearDef_288 g k m C W ν V O F).PolynomialRingsNs640 (matrixLinearDef_288 g k m' C' W' ν' V' O' F') q d (absDef_100 _ _ P) ↔
      (∀ x ∈ List.range ((16 * k * artinGaloisDef_112 g k) ^ g * (16 * k * artinGaloisDef_112 g k) ^ g),
        (∃ t, lift g (16 * k * artinGaloisDef_112 g k) x = q • t) → ∃ p ∈ P, p.1 = x) ∧
      ∃ G : Fin m' → (Fin d → Fin m) → AlgebraicNumbers, (∃ i, ∑ μ, G i μ * ∏ t, O.getD (μ t) 0 ≠ 0) ∧ ∀ p ∈ P, ∀ i j : Fin m',
        (∑ μ, G i μ * ∏ t, wittSubspaceDef_20 V (μ t) p.1) * wittSubspaceDef_20 V' j p.2 = (∑ μ, G j μ * ∏ t, wittSubspaceDef_20 V (μ t) p.1) * wittSubspaceDef_20 V' i p.2 := by
  refine and_congr ?_ (exists_congr fun G => and_congr_right' (artin_galois_iff_lem_620 h (φ := fun p => ∀ i j : Fin m',
    (∑ μ, G i μ * ∏ t, wittSubspaceDef_20 V (μ t) p.1) * wittSubspaceDef_20 V' j p.2 = (∑ μ, G j μ * ∏ t, wittSubspaceDef_20 V (μ t) p.1) * wittSubspaceDef_20 V' i p.2)))
  simp only [← linear_recurrence_iff_lem_36 (linearRecurrenceDef_2 _ _), ← linear_recurrence_eq_lem_154, ← artin_galois_iff_lem_216 h]
  exact forall₂_congr fun l _ => ⟨fun ⟨_, m⟩ => ⟨_, m, rfl⟩,
    fun ⟨p, m, e⟩ => ⟨p.2, (linearRecurrenceDef_2 _ _).injective (Fin.ext e) ▸ m⟩⟩

variable [Primcodable AlgebraicNumbers] [ComputableTypeclass] {α : Type} [Primcodable α] {g k m m' q d s : α → ℕ} {β : α → AlgebraicNumbers}
  {C C' : α → List ℕ} {W W' V V' F F' : α → List (List AlgebraicNumbers)} {ν ν' O O' : α → List AlgebraicNumbers} {P : α → List (ℕ × ℕ)}

omit [Primcodable AlgebraicNumbers] [ComputableTypeclass] in
theorem core_arithmetic_le_lem_1182 {σ : Type} [Primcodable σ] {l : α → List σ} {p : α × σ → Prop} (hp : ComputablePred p)
    (hl : Computable l) : ComputablePred fun a => ∃ b ∈ l a, p (a, b) := computable_exists_lem_16 (r := fun a b => p (a, b)) hp hl

omit [ComputableTypeclass] in
theorem computable_eq_lem_352 {i l : α → ℕ} (hV : Computable V) (hi : Computable i) (hl : Computable l) :
    Computable fun a => wittSubspaceDef_20 (V a) (i a) (l a) := computable_eq_lem_20 (computable_eq_lem_20 hV hi (const [])) hl (const 0)

theorem sum_prod_eq_of_computable_lem (hm : Computable m) (hm' : Computable m') (hd : Computable d) (hV : Computable V)
    (hV' : Computable V') (hO : Computable O) (hP : Computable P) : ComputablePred fun a =>
      ∃ G : Fin (m' a) → (Fin (d a) → Fin (m a)) → AlgebraicNumbers, (∃ i, ∑ μ, G i μ * ∏ t, (O a).getD (μ t) 0 ≠ 0) ∧
        ∀ p ∈ P a, ∀ i j : Fin (m' a), (∑ μ, G i μ * ∏ t, wittSubspaceDef_20 (V a) (μ t) p.1) * wittSubspaceDef_20 (V' a) j p.2 =
          (∑ μ, G j μ * ∏ t, wittSubspaceDef_20 (V a) (μ t) p.1) * wittSubspaceDef_20 (V' a) i p.2 := by
  classical
  have n := pow hm hd
  have t := mul hm' n
  have one {σ : Type} [Primcodable σ] {π : σ → α} {i : σ → ℕ} {x : σ → AlgebraicNumbers} (hπ : Computable π) (hi : Computable i)
      (hx : Computable x) : Computable fun y : σ × ℕ => if y.2 / m (π y.1) ^ d (π y.1) = i y.1 then x y.1 else 0 :=
    LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_50 (computable_eq_lem_590 (core_arithmetic_eq_lem_300 .snd (n.comp (hπ.comp .fst))) (hi.comp .fst)) (hx.comp .fst) (const 0)
  have zmodZmodDef_58 {σ : Type} [Primcodable σ] {π : σ → α} (hπ : Computable π) : Computable fun y : (σ × ℕ) × ℕ =>
      IsCombinatoricsGraphIffPred (m (π y.1.1)) (y.1.2 % m (π y.1.1) ^ d (π y.1.1)) y.2 :=
    computable_eq_lem_850 (hm.comp (hπ.comp (computable_eq_lem_10 .fst))) (computable_eq_lem_4 (snd .fst) (n.comp (hπ.comp (computable_eq_lem_10 .fst)))) .snd
  have w := computable_eq_lem_996 (computable_eq_lem_14 (t.comp (Computable.fst (β := ℕ)))) (witt_subspace_eq_lem_1118 (one .fst .snd (const 1)) (card_abs_prod_mem_lem (computable_eq_lem_996
    (computable_eq_lem_14 (hd.comp (computable_eq_lem_10 .fst))) (computable_eq_lem_20 (hO.comp (computable_eq_lem_10 (computable_eq_lem_10 .fst))) (zmodZmodDef_58 .fst) (const 0)))))
  have x : Computable fun y : α × (ℕ × ℕ) × ℕ × ℕ => y.2.2 := snd .snd
  have R := computable_eq_lem_996 (computable_eq_lem_1038 hP (computable_eq_lem_1038 (computable_eq_lem_14 hm') (computable_eq_lem_14 hm')))
    (computable_eq_lem_996 (computable_eq_lem_14 (t.comp .fst)) (witt_subspace_eq_lem_1118 (computable_eq_lem_650
      (one .fst (computable_eq_lem_10 x) (computable_eq_lem_352 (hV'.comp .fst) (snd x) (snd (computable_eq_lem_10 .snd))))
      (one .fst (snd x) (computable_eq_lem_352 (hV'.comp .fst) (computable_eq_lem_10 x) (snd (computable_eq_lem_10 .snd))))) (card_abs_prod_mem_lem (computable_eq_lem_996
        (computable_eq_lem_14 (hd.comp (computable_eq_lem_10 .fst))) (computable_eq_lem_352 (hV.comp (computable_eq_lem_10 (computable_eq_lem_10 .fst))) (zmodZmodDef_58 .fst) (computable_eq_lem_10 (computable_eq_lem_10 (snd (computable_eq_lem_10 .fst)))))))))
  refine (core_arithmetic_le_lem_1182 (computable_abs_mem_lem_2 (t.comp .fst) w (R.comp .fst)).not (computable_eq_lem_14 hm')).of_eq fun a => ?_
  let e : Fin (m' a) × (Fin (d a) → Fin (m a)) ≃ Fin (m' a * m a ^ d a) :=
    (Equiv.prodCongr (.refl _) finFunctionFinEquiv).trans finProdFinEquiv
  have e₁ (b) : (e b : ℕ) / m a ^ d a = b.1 :=
    congrArg (fun x : Fin _ × Fin _ => (x.1 : ℕ)) (finProdFinEquiv.symm_apply_apply (b.1, finFunctionFinEquiv b.2))
  have e₂ (b) : (e b : ℕ) % m a ^ d a = finFunctionFinEquiv b.2 :=
    congrArg (fun x : Fin _ × Fin _ => (x.2 : ℕ)) (finProdFinEquiv.symm_apply_apply (b.1, finFunctionFinEquiv b.2))
  have p : ∀ f : ℕ → AlgebraicNumbers, ((List.range (d a)).map f).prod = ∏ j : Fin (d a), f j := fun f => Finset.prod_range f
  refine .trans ?_ (submodule_abs_sum_iff_lem_2 (P a) (fun i => (O a).getD i 0) (fun i p => wittSubspaceDef_20 (V a) i p.1)
    fun i p => wittSubspaceDef_20 (V' a) i p.2).symm
  rw [← linear_recurrence_iff_lem_8 (Equiv.refl _)]
  refine exists_congr fun i => not_congr ((submodule_abs_exists_lem_50 e).symm.trans (iff_of_eq (congrArg₂ (fun S v => v ∈ Submodule.span AlgebraicNumbers S) ?_ ?_)))
  · ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and]
    simp only [Prod.exists, List.mem_product, and_assoc, exists_and_left,
      ← linear_recurrence_iff_lem_8 (Equiv.refl (Fin (m' a))), Equiv.refl_apply]
    refine exists₂_congr fun x y => and_congr_right' (exists₂_congr fun i j => Eq.congr_left (funext fun b => ?_))
    simp only [ArtinGaloisNs50.core_arithmetic_eq_lem_110, linear_recurrence_exists_lem_70, e₁, e₂, p, linear_recurrence_eq_lem_64, Fin.val_inj]
  · funext b
    simp only [Function.comp, card_prod_exists_lem, linear_recurrence_exists_lem_70, e₁, e₂, p, linear_recurrence_eq_lem_64, Fin.val_inj, Equiv.refl_apply]

omit [Primcodable AlgebraicNumbers] [ComputableTypeclass] in
theorem computable_exists_lem_54 (hg : Computable g) (hs : Computable s) (hq : Computable q) (hP : Computable P) :
    ComputablePred fun a => ∀ x ∈ List.range (s a ^ g a * s a ^ g a),
      (∃ t, lift (g a) (s a) x = q a • t) → ∃ p ∈ P a, p.1 = x :=
  computable_mem_lem_2 (computable_iff_lem_10 (computable_exists_lem_36 (hg.comp .fst) (hs.comp .fst) .snd (hq.comp .fst))
    (core_arithmetic_le_lem_1182 (computable_eq_lem_590 (computable_eq_lem_10 .snd) (snd .fst)) (hP.comp .fst))) (computable_eq_lem_194 hg hs)

theorem artin_galois_eq_of_computable_lem_2 (hm : Computable m) (hm' : Computable m') (hβ : Computable β) (hV : Computable V)
    (hV' : Computable V') (hP : Computable P) : ComputablePred fun a => ∀ σ : CoreArithmeticNs92 ℚ⟮β a⟯, ∀ p ∈ P a, ∃ p' ∈ P a,
      (∀ i j : Fin (m a), σ.1 (wittSubspaceDef_20 (V a) i p.1) * wittSubspaceDef_20 (V a) j p'.1 = σ.1 (wittSubspaceDef_20 (V a) j p.1) * wittSubspaceDef_20 (V a) i p'.1) ∧
      ∀ i j : Fin (m' a),
        σ.1 (wittSubspaceDef_20 (V' a) i p.2) * wittSubspaceDef_20 (V' a) j p'.2 = σ.1 (wittSubspaceDef_20 (V' a) j p.2) * wittSubspaceDef_20 (V' a) i p'.2 := by
  obtain ⟨I, hI, image⟩ := LinearRecurrenceNs142.LinearRecurrenceNs24.linear_recurrence_mem_of_computable_lem LinearRecurrenceNs142.artin_galois_eq_lem_8308
  have f {V : α → List (List AlgebraicNumbers)} (h : Computable V) : Computable fun a => (0 : AlgebraicNumbers) :: (V a).flatten :=
    computable_eq_lem_6 ((computable_eq_lem_644 h .snd).of_eq fun _ => List.flatMap_id') (const 0)
  have Z := computable_eq_lem_22 (f hV) (f hV')
  have π : Computable fun y : ((((α × List AlgebraicNumbers) × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => y.1.1.1.1.1 := computable_eq_lem_10 (computable_eq_lem_10 (computable_eq_lem_10 (computable_eq_lem_10 .fst)))
  have one {m : α → ℕ} {V : α → List (List AlgebraicNumbers)} (hm : Computable m) (hV : Computable V) {c : ℕ × ℕ → ℕ}
      (hc : Computable c) := computable_mem_lem_2 (computable_mem_lem_2 (computable_eq_lem_590
        (witt_subspace_eq_lem_1118 (computable_eq_lem_1134 (Z.comp π) (snd (computable_eq_lem_10 (computable_eq_lem_10 (computable_eq_lem_10 .fst))))
          (computable_eq_lem_352 (hV.comp π) (snd .fst) (hc.comp (snd (computable_eq_lem_10 (computable_eq_lem_10 .fst))))))
          (computable_eq_lem_352 (hV.comp π) .snd (hc.comp (snd (computable_eq_lem_10 .fst)))))
        (witt_subspace_eq_lem_1118 (computable_eq_lem_1134 (Z.comp π) (snd (computable_eq_lem_10 (computable_eq_lem_10 (computable_eq_lem_10 .fst))))
          (computable_eq_lem_352 (hV.comp π) .snd (hc.comp (snd (computable_eq_lem_10 (computable_eq_lem_10 .fst))))))
          (computable_eq_lem_352 (hV.comp π) (snd .fst) (hc.comp (snd (computable_eq_lem_10 .fst))))))
      (computable_eq_lem_14 (hm.comp (computable_eq_lem_10 (computable_eq_lem_10 (computable_eq_lem_10 .fst)))))) (computable_eq_lem_14 (hm.comp (computable_eq_lem_10 (computable_eq_lem_10 .fst))))
  refine (computable_mem_lem_2 (computable_mem_lem_2 (core_arithmetic_le_lem_1182 (computable_eq_lem_1214 (one hm hV .fst) (one hm' hV' .snd)) (hP.comp (computable_eq_lem_10 .fst)))
    (hP.comp .fst)) (hI.comp (mvpoly_poly_eq_lem_28 (computable_eq_lem_6 (const []) hβ) Z))).of_eq fun a => ?_
  have fix (γ : RingAut AlgebraicNumbers) (h : γ (β a) = β a) : ∀ x ∈ ℚ⟮β a⟯, γ x = x := fun x hx => by
    induction hx using adjoin_induction <;> simp_all
  have l (γ : RingAut AlgebraicNumbers) (i x) := artin_galois_eq_lem_2212 γ (List.mem_append_left (0 :: (V' a).flatten) (abs_eq_lem_1374 (V a) i x))
  have l' (γ : RingAut AlgebraicNumbers) (i x) := artin_galois_eq_lem_2212 γ (List.mem_append_right (0 :: (V a).flatten) (abs_eq_lem_1374 (V' a) i x))
  simp only [image, forall_exists_index, and_imp, List.forall_mem_singleton, ← linear_recurrence_iff_lem_36 (Equiv.refl (Fin _)),
    Equiv.refl_apply]
  refine ⟨fun h σ => ?_, ?_⟩
  · simpa only [l, l'] using h _ σ.1 (σ.2 _ (mem_adjoin_simple_self ℚ _)) rfl
  · rintro h _ γ o rfl
    simpa only [l, l'] using h ⟨γ, fix γ o⟩

theorem computable_eq_lem_1234 (hg : Computable g) (hk : Computable k) (hm : Computable m) (hm' : Computable m')
    (hq : Computable q) (hd : Computable d) (hβ : Computable β) (hV : Computable V) (hV' : Computable V')
    (hO : Computable O) (h_eq_hyp_4800 : Computable O') : ComputablePred fun a =>
      (matrixLinearDef_288 (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).CoreArithmeticStruct220
        (matrixLinearDef_288 (g a) (k a) (m' a) (C' a) (W' a) (ν' a) (V' a) (O' a) (F' a)) ℚ⟮β a⟯ (q a) (d a) := by
  classical
  have M := computable_eq_lem_666 hg hk
  have T := mul (mul (const 16) hk) M
  have n := computable_eq_lem_194 hg T
  have π : Computable fun x : α × List (ℕ × ℕ) => x.1 := .fst
  have τ : Computable fun x : ((α × List (ℕ × ℕ)) × ℕ × ℕ) × ℕ × ℕ => x.1.1.1 := computable_eq_lem_10 (computable_eq_lem_10 .fst)
  have Q : Computable fun x : α × List (ℕ × ℕ) => x.2.map Prod.swap := computable_eq_lem_996 .snd (mvpoly_poly_eq_lem_28 (snd .snd) (computable_eq_lem_10 .snd))
  have zero := core_arithmetic_le_lem_1182 (computable_eq_lem_1214 (computable_eq_zero_lem_10 (hg.comp (computable_eq_lem_10 .fst)) (T.comp (computable_eq_lem_10 .fst)) (computable_eq_lem_10 .snd))
    (computable_eq_zero_lem_10 (hg.comp (computable_eq_lem_10 .fst)) (T.comp (computable_eq_lem_10 .fst)) (snd .snd)))
    (Computable.snd (α := α) (β := List (ℕ × ℕ)))
  have c := (mul (mul (const 8) hk) M).comp τ
  have double := computable_mem_lem_2 (core_arithmetic_le_lem_1182 (computable_eq_lem_1214
    (computable_exists_lem_14 (hg.comp τ) (T.comp τ) (T.comp τ) (computable_eq_lem_10 .snd) (computable_eq_lem_10 (snd .fst)) (const 2) c)
    (computable_exists_lem_14 (hg.comp τ) (T.comp τ) (T.comp τ) (snd .snd) (snd (snd .fst)) (const 2) c)) (snd .fst)) .snd
  refine (core_arithmetic_le_lem_1182 (computable_eq_lem_1214 (computable_eq_lem_1214 zero double) (computable_eq_lem_1214
    (artin_galois_eq_of_computable_lem_2 (hm.comp π) (hm'.comp π) (hβ.comp π) (hV.comp π) (hV'.comp π) .snd) (computable_eq_lem_1214
      (computable_eq_lem_1214 (computable_exists_lem_54 (hg.comp π) (T.comp π) (hq.comp π) .snd) (sum_prod_eq_of_computable_lem (hm.comp π)
        (hm'.comp π) (hd.comp π) (hV.comp π) (hV'.comp π) (hO.comp π) .snd))
      (computable_eq_lem_1214 (computable_exists_lem_54 (hg.comp π) (T.comp π) (hq.comp π) Q) (sum_prod_eq_of_computable_lem (hm'.comp π)
        (hm.comp π) (hd.comp π) (hV'.comp π) (hV.comp π) (h_eq_hyp_4800.comp π) Q)))))
    (computable_eq_lem_1342 (computable_eq_lem_1038 n n))).of_eq fun a => ?_
  dsimp only
  generalize hs : 16 * k a * artinGaloisDef_112 (g a) (k a) = s
  generalize hL : List.range (s ^ g a * s ^ g a) ×ˢ List.range (s ^ g a * s ^ g a) = L
  subst hs
  have h_subset_hyp_244 {m m' : ℕ} (C C' W W' V V' F F' ν ν' O O') {P : List (ℕ × ℕ)} (h : P ⊆ L) :=
    matrix_linear_iff_of_inj_lem_12 (m := m) (m' := m') (q := q a) (d := d a) C C' W W' V V' F F' ν ν' O O' (hL ▸ h)
  have swap (P : List (ℕ × ℕ)) : Prod.swap ⁻¹' absDef_100 (g a) (16 * k a * artinGaloisDef_112 (g a) (k a)) P =
      absDef_100 _ _ (P.map Prod.swap) := Set.ext fun p => by simp [absDef_100]
  have matrix_linear_eq_lem_2540 {P : List (ℕ × ℕ)} (h : P ⊆ L) : P.map Prod.swap ⊆ L := fun _ m => by
    obtain ⟨p, o, rfl⟩ := List.mem_map.1 m
    have := h o
    rw [← hL, List.mem_product] at this ⊢
    exact this.symm
  refine .trans (exists_congr fun P => and_congr List.mem_sublists' Iff.rfl) ⟨fun ⟨P, h, ⟨z, t⟩, u, v, w⟩ => ?_, fun ⟨S, l⟩ => ?_⟩
  · have h := h.subset
    refine ⟨absDef_100 _ _ P, ?_, ?_, fun σ => ?_, (h_subset_hyp_244 _ _ _ _ _ _ _ _ _ _ _ _ h).2 v,
      swap P ▸ (h_subset_hyp_244 _ _ _ _ _ _ _ _ _ _ _ _ (matrix_linear_eq_lem_2540 h)).2 w⟩
    · simpa only [← artin_galois_iff_lem_216 (hL ▸ h), ← linear_recurrence_eq_lem_154] using z
    · simpa only [← artin_galois_iff_lem_620 (hL ▸ h), ← artin_galois_iff_lem_216 (hL ▸ h), ← linear_recurrence_eq_lem_154] using t
    · have := u σ
      simp only [← artin_galois_iff_lem_620 (hL ▸ h), ← artin_galois_iff_lem_216 (hL ▸ h)] at this
      exact this
  · obtain ⟨P, h, rfl⟩ : ∃ P : List (ℕ × ℕ), P.Sublist L ∧ absDef_100 _ _ P = S :=
      ⟨L.filter fun x => ∃ p ∈ S, ((linearRecurrenceDef_2 _ _ p.1 : ℕ), (linearRecurrenceDef_2 _ _ p.2 : ℕ)) = x, List.filter_sublist,
        Set.ext fun p => by
          simp only [absDef_100, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, ← hL, List.mem_product, List.mem_range,
            Fin.is_lt, true_and, Prod.mk.injEq, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq, ← Prod.ext_iff, exists_eq_right]⟩
    refine ⟨P, h, ⟨?_, ?_⟩, fun σ => ?_, (h_subset_hyp_244 _ _ _ _ _ _ _ _ _ _ _ _ h.subset).1 l.forward,
      (h_subset_hyp_244 _ _ _ _ _ _ _ _ _ _ _ _ (matrix_linear_eq_lem_2540 h.subset)).1 (swap P ▸ l.backward)⟩
    · simpa only [← artin_galois_iff_lem_216 (hL ▸ h.subset), ← linear_recurrence_eq_lem_154] using l.zero
    · simpa only [← artin_galois_iff_lem_620 (hL ▸ h.subset), ← artin_galois_iff_lem_216 (hL ▸ h.subset), ← linear_recurrence_eq_lem_154] using l.double
    · simp only [← artin_galois_iff_lem_620 (hL ▸ h.subset), ← artin_galois_iff_lem_216 (hL ▸ h.subset)]
      exact l.schemes_curves_eq_lem_248 σ

end CoreArithmeticNs2522
