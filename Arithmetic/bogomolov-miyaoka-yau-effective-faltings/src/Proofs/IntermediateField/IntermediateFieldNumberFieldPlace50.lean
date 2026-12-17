import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open NumberField Module Real aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938

section AuxNs6858

private lemma aux_sym_6714 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

private lemma aux_le_lem_4312 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private lemma aux_le_lem_4163 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact aux_le_lem_4312 hG _)

private lemma aux_lem_1146 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) {n : ℕ} (Y : aux_sym_6047 n) {g : ℕ}
    (hn : n ≤ g) {x₀ : Y.K} (hx₀ : aux_sym_9536 g Y.τ x₀) (u : Fin n → Y.K)
    (hu : ∀ l, aux_sym_9536 g Y.τ (u l)) :
    aux_sym_9536 (G^[4] g) Y.τ (auxDef_13294 Y.D u) := by
  let B : AuxNs1828 := { K := Y.K, τ := Fin n, y := Y.τ, indep := Y.basis.1 }
  obtain ⟨h_step_32240, h_step_50180, -, -, -, -, -, h_step_10585, -⟩ := hL
  have hg1 : g ≤ G g := aux_le_lem_4312 hG g
  have hg2 : G g ≤ G (G g) := aux_le_lem_4312 hG _
  have hg3 : G (G g) ≤ G (G (G g)) := aux_le_lem_4312 hG _
  have h_step_484 := h_step_32240 B g x₀ x₀ hx₀ hx₀
  have aux_sym_3753 : aux_sym_9536 (G g) Y.τ ((1 : ℤ) : Y.K) := h_step_484.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
  have aux_sym_6647 : aux_sym_9536 (G g) Y.τ ((0 : ℤ) : Y.K) := h_step_484.2.2.2.2.2 0 (by simp)
  rw [Int.cast_one] at aux_sym_3753
  rw [Int.cast_zero] at aux_sym_6647
  have aux_sym_9871 : ∀ a, B.AuxStruct302 (G g) (fun i => Y.D a (B.y i)) := fun a =>
    ⟨(Fintype.card_fin n).le.trans (hn.trans hg1), (Fintype.card_fin n).le.trans (hn.trans hg1), fun i => by
      show aux_sym_9536 (G g) Y.τ (Y.D a (Y.τ i))
      rw [Y.dual a i]
      split_ifs
      exacts [aux_sym_3753, aux_sym_6647]⟩
  have h_step_1308 : ∀ a i, aux_sym_9536 (G (G (G g))) Y.τ (Y.D a (u i) / u i) := fun a i => by
    have hd : aux_sym_9536 (G (G g)) Y.τ (Y.D a (u i)) :=
      h_step_10585 B (G g) (Y.D a) (u i) (aux_sym_9871 a) (aux_sym_10705 hg1 (hu i))
    have hinv : aux_sym_9536 (G (G g)) Y.τ (u i)⁻¹ :=
      aux_sym_10705 hg2 (h_step_32240 B g (u i) (u i) (hu i) (hu i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (h_step_32240 B (G (G g)) _ _ hd hinv).2.1
  exact (h_step_50180 B (G (G (G g))) (Fin n)).2 (Matrix.of fun a i => Y.D a (u i) / u i)
    (by simpa using ((hn.trans hg1).trans hg2).trans hg3) (fun a i => h_step_1308 a i)

end AuxNs6858

section Restriction
variable {K L E : Type} [Field K] [Field L] [Field E]

private lemma aux_eq_lem_15912 (z : aux_sym_3292 K E) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [aux_sym_3292.val, h]

private lemma aux_eq_lem_11880 (z : aux_sym_3292 K E) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [aux_eq_lem_15912 z (z.A.add_mem hx hy), aux_eq_lem_15912 z hx, aux_eq_lem_15912 z hy, ← map_add]
  rfl

private lemma aux_eq_lem_12211 (z : aux_sym_3292 K E) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [aux_eq_lem_15912 z (z.A.mul_mem hx hy), aux_eq_lem_15912 z hx, aux_eq_lem_15912 z hy, ← map_mul]
  rfl

private lemma aux_eq_lem_7391 (z : aux_sym_3292 K E) {x : K} (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  rw [aux_eq_lem_15912 z (z.A.neg_mem hx), aux_eq_lem_15912 z hx, ← map_neg]
  rfl

private lemma aux_eq_lem_11384 (z : aux_sym_3292 K E) : z.val 1 = 1 := by
  rw [aux_eq_lem_15912 z z.A.one_mem, ← map_one z.φ]
  rfl

private lemma aux_eq_zero_lem_1261 (z : aux_sym_3292 K E) : z.val 0 = 0 := by
  rw [aux_eq_lem_15912 z z.A.zero_mem, ← map_zero z.φ]
  rfl

private def intermediateFieldRingHomDef_5 [CharZero E] (z : aux_sym_3292 K E) (ι : L →+* K) (M : IntermediateField ℚ E) : aux_sym_3292 L M where
  A :=
    { carrier := {y | ι y ∈ z.A ∧ z.val (ι y) ∈ M}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at *
        exact ⟨z.A.mul_mem ha.1 hb.1, by rw [aux_eq_lem_12211 z ha.1 hb.1]; exact M.mul_mem ha.2 hb.2⟩
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one]
        exact ⟨z.A.one_mem, by rw [aux_eq_lem_11384]; exact M.one_mem⟩
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact ⟨z.A.add_mem ha.1 hb.1, by rw [aux_eq_lem_11880 z ha.1 hb.1]; exact M.add_mem ha.2 hb.2⟩
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero]
        exact ⟨z.A.zero_mem, by rw [aux_eq_zero_lem_1261]; exact M.zero_mem⟩
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_neg] at *
        exact ⟨z.A.neg_mem ha.1, by rw [aux_eq_lem_7391 z ha.1]; exact M.neg_mem ha.2⟩ }
  φ :=
    { toFun := fun y => ⟨z.val (ι y), y.2.2⟩
      map_one' := Subtype.ext (by simp [aux_eq_lem_11384])
      map_mul' := fun a b => Subtype.ext (by
        show z.val (ι (a * b)) = z.val (ι a) * z.val (ι b)
        rw [map_mul, aux_eq_lem_12211 z a.2.1 b.2.1])
      map_zero' := Subtype.ext (by simp [aux_eq_zero_lem_1261])
      map_add' := fun a b => Subtype.ext (by
        show z.val (ι (a + b)) = z.val (ι a) + z.val (ι b)
        rw [map_add, aux_eq_lem_11880 z a.2.1 b.2.1]) }

private lemma eq_of_intermediate_field_ring_hom_lem_9 [CharZero E] (z : aux_sym_3292 K E) (ι : L →+* K) (M : IntermediateField ℚ E) {y : L}
    (hy : ι y ∈ z.A) (hM : z.val (ι y) ∈ M) :
    y ∈ (intermediateFieldRingHomDef_5 z ι M).A ∧ ((intermediateFieldRingHomDef_5 z ι M).val y : E) = z.val (ι y) := by
  have h : y ∈ (intermediateFieldRingHomDef_5 z ι M).A := ⟨hy, hM⟩
  refine ⟨h, ?_⟩
  simp only [aux_sym_3292.val, h, dite_true]
  rfl

end Restriction

private lemma aux_sym_5597 {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (N : ℕ) :
    v (N : E) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  simpa using FinitePlace.norm_le_one (K := E) (v := FinitePlace.maximalIdeal v) (N : 𝓞 E)

theorem aux_lem_7410 : auxDef_2211 := by
  intro h_step_23605 h_step_11635 G G' h_step_51950 h_step_4500 aux_sym_5794 aux_sym_9179 s n m X b F E _ _ _ _ z v hns hms hgen hfac hreg
  obtain ⟨Y, ι, r, w, b', h_step_29995, hw, h_step_5237, h_step_44515, rfl, hb'⟩ := hreg
  have hG := h_step_51950.1
  have hGG' : ∀ i ≤ 99, G^[i] s ≤ G' s := fun i hi =>
    (aux_le_lem_4163 hG hi s).trans (h_step_51950.2 s)
  obtain ⟨-, h_step_48409, h_step_15592, -⟩ := (h_step_23605 n X).1 Y ι h_step_29995
  set g := G^[5] s with hg
  have hsg : s ≤ g := aux_le_lem_4163 hG (i := 0) (by norm_num) s
  have h_step_33189 : G s ≤ g := aux_le_lem_4163 hG (i := 1) (by norm_num) s
  have h_step_45063 : g ≤ G' s := hGG' 5 (by norm_num)
  have h_step_53476 : G g ≤ G' s := by
    rw [hg, ← Function.iterate_succ_apply' G 5 s]; exact hGG' 6 (by norm_num)
  have h_step_520 : G s ≤ G' s := h_step_33189.trans h_step_45063
  set T : Set E := Set.range (z.val ∘ ι ∘ w)
  let M : IntermediateField ℚ E :=
    (IntermediateField.adjoin F T).toSubfield.toIntermediateField (fun q => by simp)
  have h_step_19325 : ∀ x, x ∈ M ↔ x ∈ IntermediateField.adjoin F T := fun x => Iff.rfl
  have h_step_26204 : ∀ y : Y.K, ι y ∈ gen (ι ∘ w) := by
    intro y
    have hy : y ∈ gen w := by rw [h_step_5237]; trivial
    have key : (gen w).map ι.toRatAlgHom = gen (ι ∘ w) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
    rw [← key]
    exact ⟨y, hy, rfl⟩
  have h_step_41736 : ∀ y : Y.K, aux_sym_9536 g Y.τ y → ι y ∈ z.A ∧ z.val (ι y) ∈ M := by
    intro y hy
    have h_step_44705 : aux_sym_9536 g X.τ (ι y) := (h_step_15592 g y).2 hy
    have h_step_43905 : X.AuxNs4317 z (G g) := fun f hf => hgen f (aux_sym_10705 h_step_53476 hf)
    have h_step_22745 := aux_sym_5794 g n X E z (hns.trans hsg) h_step_43905
    refine ⟨hgen _ (aux_sym_10705 h_step_45063 h_step_44705), ?_⟩
    have aux_sym_446 := (h_step_22745.2.2 (Fin r) (ι ∘ w)
      (fun i => aux_sym_10705 hsg ((h_step_15592 s (w i)).2 (hw.2 i)))).2
      (by simpa using hw.1.trans hsg) (ι y) (h_step_26204 y) h_step_44705
    have hle : Subfield.closure (Set.range (z.val ∘ (ι ∘ w))) ≤ (IntermediateField.adjoin F T).toSubfield :=
      Subfield.closure_le.mpr (IntermediateField.subset_adjoin F T)
    exact hle aux_sym_446
  set z' := intermediateFieldRingHomDef_5 z ι M
  have aux_sym_1515 : ∀ y, aux_sym_9536 g Y.τ y → y ∈ z'.A ∧ (z'.val y : E) = z.val (ι y) := fun y hy =>
    eq_of_intermediate_field_ring_hom_lem_9 z ι M (h_step_41736 y hy).1 (h_step_41736 y hy).2
  obtain ⟨w', k, hk, -, h_step_10227⟩ := (h_step_11635 E v).2 M
  obtain ⟨ϖ, h_step_47700, h_step_44170, h_step_14030, -⟩ := (h_step_11635 M w').1
  have h_step_16807 : ∀ x : M, v (x : E) = w' x ^ k := h_step_10227
  have hnorm : ∀ y, aux_sym_9536 g Y.τ y → v (z.val (ι y)) = w' (z'.val y) ^ k := fun y hy => by
    rw [← h_step_16807, (aux_sym_1515 y hy).2]
  have aux_sym_5417 : ∀ y, aux_sym_9536 g Y.τ y → log (v (z.val (ι y))) = k * log (w' (z'.val y)) := fun y hy => by
    rw [hnorm y hy, Real.log_pow]
  have h_step_9415 : ∀ y, aux_sym_9536 g Y.τ y → log⁺ (v (z.val (ι y))) = k * log⁺ (w' (z'.val y)) := fun y hy => by
    rw [hnorm y hy, Real.posLog_pow]
  have h_step_52697 : v (((G s).factorial : ℕ) : E) = 1 := by
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h_step_520
    have h := hfac
    rw [hq, Nat.cast_mul, map_mul] at h
    have h1 := aux_sym_5597 v (G s).factorial
    have h2 := aux_sym_5597 v q
    have h3 : 0 ≤ v (q : E) := apply_nonneg _ _
    have h4 : 0 ≤ v ((G s).factorial : E) := apply_nonneg _ _
    nlinarith
  have h_step_31212 : w' (((G s).factorial : ℕ) : M) = 1 := by
    have h := h_step_16807 ((G s).factorial : M)
    rw [show (((G s).factorial : M) : E) = ((G s).factorial : E) by push_cast; rfl, h_step_52697] at h
    exact (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) hk.ne').mp h.symm
  have hbound : log (aux_sym_9762.bound (Sum.inr w' : aux_sym_9762 M) (aux_decl_18 (G s))) = 0 := by
    simp [aux_sym_9762.bound, aux_sym_9762.norm, aux_decl_18, h_step_31212]
  have h_step_54980 : AuxNs4866 s Y.τ := ⟨Y.basis.1, hns, r, hw.1, w, hw.2, h_step_5237⟩
  have h_step_53670 : Y.AuxNs4317 z' (G s) := fun f hf => (aux_sym_1515 f (aux_sym_10705 h_step_33189 hf)).1
  obtain ⟨aux_sym_989, hbs, r₂, t, ht, htv, h_step_29658⟩ := hb'
  have h_step_31185 : Y.aux_sym_6738 Y.auxDef_6705 z'.val (.inr w') s m b' := by
    refine ⟨aux_sym_989, hbs, r₂, t, ht, fun j => ?_, h_step_29658⟩
    have h1 := htv j
    change v (z.val (ι (t j))) ≤ 1 at h1
    change w' (z'.val (t j)) ≤ 1
    rw [hnorm _ (aux_sym_10705 hsg (ht.2 j))] at h1
    exact (pow_le_one_iff_of_nonneg (apply_nonneg _ _) hk.ne').mp h1
  obtain ⟨u', ⟨h_step_14411, h_step_19278⟩, hineq⟩ := (aux_sym_9179 s n m Y b' M z' (.inr w') h_step_54980 hms h_step_53670).2 h_step_31185
  have hbg : aux_sym_9536 g Y.τ b' := aux_sym_10705 hsg hbs
  have h_step_48155 : ∀ l, aux_sym_9536 g Y.τ (u' l) := fun l => aux_sym_10705 h_step_33189 (h_step_14411 l)
  let B : AuxNs1828 := { K := Y.K, τ := Fin n, y := Y.τ, indep := Y.basis.1 }
  have h_step_55153 : ∀ l, aux_sym_9536 g Y.τ (Y.τ l) := fun l =>
    aux_sym_10705 h_step_33189 ((h_step_4500.1 B s b' b' hbs hbs).2.2.2.2.1 l)
  have h_step_39881 : aux_sym_9536 g Y.τ (auxDef_13294 Y.D u') := by
    have h := aux_lem_1146 hG h_step_4500 Y (hns.trans (aux_le_lem_4312 hG s))
      (aux_sym_10705 (aux_le_lem_4312 hG s) hbs) u' h_step_14411
    rwa [← Function.iterate_succ_apply G 4 s] at h
  set ring_hom_alg_hom_ne_zero_of_mvpoly_lem_2 := aux_sym_9762.normDef_23 (.inr v) (z.val ∘ (ι ∘ u')) with h_step_54840
  set aux_sym_1999 := aux_sym_9762.normDef_23 (.inr w') (z'.val ∘ u') with h_step_55410
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have key : ∀ c : ℝ, ring_hom_alg_hom_ne_zero_of_mvpoly_lem_2 ≤ k * aux_sym_1999 + c → log (v (z.val (ι b'))) ≤
      m * (X.normLogDef z (.inr v) (ι ∘ u') + c) + X.aux_sym_889 z (.inr v) m (ι b') / (s + 1) := by
    intro c hc
    have aux_sym_5370 : X.normLogDef z (.inr v) (ι ∘ u') = k * log (w' (z'.val (auxDef_13294 Y.D u'))) - ring_hom_alg_hom_ne_zero_of_mvpoly_lem_2 := by
      unfold aux_sym_6047.normLogDef
      rw [← h_step_48409]
      change log (v _) - _ = _
      rw [aux_sym_5417 _ h_step_39881]
    have aux_sym_2418 : X.aux_sym_889 z (.inr v) m (ι b') = k * Y.aux_sym_889 z' (.inr w') m b' := by
      unfold aux_sym_6047.aux_sym_889
      change log⁺ (v _) + 2 * m * ∑ l, log⁺ (v (z.val (X.τ l))) =
        k * (log⁺ (w' _) + 2 * m * ∑ l, log⁺ (w' (z'.val (Y.τ l))))
      have hτ : ∀ l, log⁺ (v (z.val (X.τ l))) = k * log⁺ (w' (z'.val (Y.τ l))) := fun l => by
        rw [← h_step_9415 _ (h_step_55153 l), ← congrFun h_step_29995 l]; rfl
      rw [h_step_9415 _ hbg, Finset.sum_congr rfl (fun l _ => hτ l), ← Finset.mul_sum]
      ring
    have h_step_54839 : log (w' (z'.val b')) ≤ m * (log (w' (z'.val (auxDef_13294 Y.D u'))) - aux_sym_1999) +
        Y.aux_sym_889 z' (.inr w') m b' / (s + 1) := by
      have h := hineq
      unfold aux_sym_6047.normLogDef at h
      rw [hbound, add_zero] at h
      exact h
    rw [aux_sym_5370, aux_sym_2418, aux_sym_5417 _ hbg, mul_div_assoc]
    have h1 := mul_le_mul_of_nonneg_left h_step_54839 aux_sym_6142
    have h2 := mul_le_mul_of_nonneg_left hc hm0
    nlinarith
  have hframe : X.AuxNs564 (G' s) (ι ∘ u') :=
    ⟨fun l => (h_step_15592 _ _).2 (aux_sym_10705 h_step_520 (h_step_14411 l)), by
      rw [← h_step_48409]; exact (map_ne_zero ι).mpr h_step_19278⟩
  have aux_sym_4750 : intermediateFieldAlgHomDef_19 F v (Set.range (z.val ∘ (ι ∘ u'))) := by
    intro a ha
    refine h_step_44515 a ((IntermediateField.adjoin_le_iff.mpr ?_) ha)
    rintro _ ⟨l, rfl⟩
    exact (h_step_19325 _).1 (h_step_41736 (u' l) (h_step_48155 l)).2
  by_cases aux_sym_3246 : ∀ l, w' (z'.val (u' l)) = 1
  · have hunit : ∀ l, v (z.val ((ι ∘ u') l)) = 1 := fun l => by
      change v (z.val (ι (u' l))) = 1
      rw [hnorm _ (h_step_48155 l), aux_sym_3246 l, one_pow]
    have h_step_43209 : aux_sym_1999 = 0 := by
      have hex : ¬ ∃ i, aux_sym_9762.norm (Sum.inr w' : aux_sym_9762 M) ((z'.val ∘ u') i) ≠ 1 :=
        fun ⟨i, hi⟩ => hi (aux_sym_3246 i)
      simp only [h_step_55410, aux_sym_9762.normDef_23, hex, ↓reduceIte]
    have h_step_44421 : ring_hom_alg_hom_ne_zero_of_mvpoly_lem_2 = 0 := by
      have hex : ¬ ∃ i, aux_sym_9762.norm (Sum.inr v : aux_sym_9762 E) ((z.val ∘ (ι ∘ u')) i) ≠ 1 :=
        fun ⟨i, hi⟩ => hi (hunit i)
      simp only [h_step_54840, aux_sym_9762.normDef_23, hex, ↓reduceIte]
    exact ⟨ι ∘ u', 0, hframe, aux_sym_4750, Or.inl ⟨rfl, hunit⟩, key 0 (by rw [h_step_43209, h_step_44421]; simp)⟩
  · simp only [not_forall] at aux_sym_3246
    have h_step_16881 : aux_sym_1999 = aux_sym_9762.aux_sym_4393 (.inr w') := by
      have hex : ∃ i, aux_sym_9762.norm (Sum.inr w' : aux_sym_9762 M) ((z'.val ∘ u') i) ≠ 1 := aux_sym_3246
      simp only [h_step_55410, aux_sym_9762.normDef_23, hex, ↓reduceIte]
    have h_step_21948 : 0 ≤ aux_sym_9762.aux_sym_4393 (.inr v : aux_sym_9762 E) := Real.log_natCast_nonneg _
    have h_step_42530 : ring_hom_alg_hom_ne_zero_of_mvpoly_lem_2 ≤ aux_sym_9762.aux_sym_4393 (.inr v) := by
      rw [h_step_54840, aux_sym_9762.normDef_23]
      split_ifs
      exacts [le_rfl, h_step_21948]
    obtain ⟨a, ha⟩ := h_step_44515 (ϖ : E) ((h_step_19325 _).1 ϖ.2)
    have h_step_28900 : v (ϖ : E) = w' ϖ ^ k := h_step_16807 ϖ
    have h_step_33482 : 0 < w' ϖ := FinitePlace.pos_iff.mpr h_step_47700
    refine ⟨ι ∘ u', aux_sym_9762.aux_sym_4393 (.inr v) - k * aux_sym_9762.aux_sym_4393 (.inr w'), hframe, aux_sym_4750, Or.inr ⟨a, ?_, ?_, ?_⟩,
      key _ (by rw [h_step_16881]; linarith)⟩
    · rintro rfl
      rw [map_zero, map_zero, h_step_28900] at ha
      exact (pow_ne_zero _ h_step_33482.ne') ha
    · rw [← ha, h_step_28900]
      exact pow_lt_one₀ h_step_33482.le h_step_44170 hk.ne'
    · rw [← ha, h_step_28900, Real.log_pow, h_step_14030]
      linarith

end aux_sym_5167.aux_sym_7962.Cone
