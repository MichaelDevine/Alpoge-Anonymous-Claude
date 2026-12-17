module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly33
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldMvpolyFinset12
public import Proofs.MvPolynomial.MvpolyPolyMatrix130

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs47
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

namespace AuxNs1821

theorem aeval_eq_of_derivation_lem_3 {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ]
    (D : Derivation R A A) (v : σ → A) (P : MvPolynomial σ R) :
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ o, aeval v p * aeval v (pderiv o (X i : MvPolynomial σ R)) * D (v o) =
        aeval v p * D (v i) := by
      rw [Finset.sum_eq_single i (fun o _ h => by rw [pderiv_X_of_ne (R := R) (Ne.symm h)]; simp) (by simp),
        pderiv_X_self, map_one, mul_one]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp_rw [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    rw [hX, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun o _ => by ring

theorem mvpoly_aeval_lem_17 {R ι σ : Type} [CommRing R] [Algebra R ℚ] [Fintype ι] [Fintype σ]
    (φ : σ → MvPolynomial ι ℚ) (P : MvPolynomial σ R) (x v : ι → ℚ) :
    ∑ l, v l * aeval x (pderiv l (aeval φ P)) =
      ∑ o, aeval x (aeval φ (pderiv o P)) * ∑ l, v l * aeval x (pderiv l (φ o)) := by
  have h : ∀ l, pderiv l (aeval φ P) = ∑ o, aeval φ (pderiv o P) * pderiv l (φ o) := fun l =>
    aeval_eq_of_derivation_lem_3 ((pderiv l : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)).restrictScalars R) φ P
  simp_rw [h, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun l _ => by ring

theorem mvpoly_aeval_eq_lem_130 {ι : Type} [Fintype ι] [DecidableEq ι] (x v : ι → ℚ) (i : ι) :
    ∑ l, v l * aeval x (pderiv l (X i : MvPolynomial ι ℚ)) = v i := by
  rw [Finset.sum_eq_single i (fun l _ h => by rw [pderiv_X_of_ne (Ne.symm h)]; simp) (by simp)]
  simp

theorem eq_of_mvpoly_lem_176 {σ F : Type} [Field F] [CharZero F] {p : MvPolynomial σ F}
    (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  refine totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_eq_zero_iff σ p).mpr fun m hm i => ?_)
  by_contra hi
  have h1 : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
  have h0 : (0 : MvPolynomial σ F).coeff (m - Finsupp.single i 1) = 0 := by simp
  rw [h i, h0, h1] at this
  have hpos : (((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : F) + 1 ≠ 0 := by
    exact Nat.cast_add_one_ne_zero _
  exact mul_ne_zero (mem_support_iff.mp hm) hpos this.symm

theorem mvpoly_lem_282 {σ F : Type} [Field F] {i : σ} {p : MvPolynomial σ F} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := fun m hm => by
    rw [mem_support_iff, coeff_pderiv] at hm
    have h1 := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
  obtain ⟨m, hm⟩ : (pderiv i p).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)
  have hle : (pderiv i p).totalDegree ≤ p.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  have := key m hm
  omega

theorem mvpoly_list_ne_zero_lem {ι F : Type} [Field F] [CharZero F] (p : ι → F) :
    ∀ (n : ℕ) (H : MvPolynomial ι F), H.totalDegree ≤ n → H ≠ 0 → eval p H = 0 →
      ∃ ℓ : List ι, ℓ.length ≤ n ∧ eval p (ℓ.foldr (fun i P => pderiv i P) H) = 0 ∧
        ∃ j, eval p (pderiv j (ℓ.foldr (fun i P => pderiv i P) H)) ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro H hd hH hp
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd)
    rw [hc, eval_C] at hp
    exact absurd (by rw [hc, hp, map_zero]) hH
  | succ n ih =>
    intro H hd hH hp
    by_cases hj : ∃ j, eval p (pderiv j H) ≠ 0
    · exact ⟨[], by simp, by simpa using hp, by simpa using hj⟩
    push Not at hj
    obtain ⟨j, hj'⟩ : ∃ j, pderiv j H ≠ 0 := by
      by_contra hc
      push Not at hc
      have hC := eq_of_mvpoly_lem_176 hc
      rw [hC, eval_C] at hp
      exact hH (by rw [hC, hp, map_zero])
    obtain ⟨ℓ, hl, h0, k, hk⟩ := ih (pderiv j H) (by have := mvpoly_lem_282 hj'; omega) hj' (hj j)
    refine ⟨ℓ ++ [j], by simp; omega, ?_, k, ?_⟩
    · simpa [List.foldr_append] using h0
    · simpa [List.foldr_append] using hk

variable {K F : Type} [Field K] [Field F]

theorem aux_sym_12 (z : AuxStruct13 K F) (a : z.A) : z.val a = z.φ a := by
  simp [AuxStruct13.val]

theorem aeval_eq_lem_158 (z : AuxStruct13 K F) {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (z.val ∘ w) P := by
  let w' : σ → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w P = ((aeval w' P : z.A) : K) :=
    (MvPolynomial.comp_aeval_apply w' (z.A.subtype.toIntAlgHom) P).symm
  refine ⟨h1 ▸ (aeval w' P).2, ?_⟩
  rw [h1, aux_sym_12]
  have h2 := MvPolynomial.comp_aeval_apply w' (z.φ.toIntAlgHom) P
  simp only [RingHom.toIntAlgHom_apply] at h2
  have h3 : (fun i => z.φ (w' i)) = z.val ∘ w := funext fun i => (aux_sym_12 z (w' i)).symm
  rw [h2, h3]

theorem sum_eq_lem_578 (z : AuxStruct13 K F) {σ : Type} [Fintype σ] (a b : σ → K) (ha : ∀ o, a o ∈ z.A)
    (hb : ∀ o, b o ∈ z.A) : z.val (∑ o, a o * b o) = ∑ o, z.val (a o) * z.val (b o) := by
  have : ∑ o, a o * b o = ((∑ o, (⟨a o, ha o⟩ : z.A) * ⟨b o, hb o⟩ : z.A) : K) := by simp
  rw [this, aux_sym_12, map_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [map_mul, ← aux_sym_12, ← aux_sym_12]

theorem aux_lem_319 (z : AuxStruct13 K F) : z.val 1 = 1 := by
  rw [show (1 : K) = ((1 : z.A) : K) from rfl, aux_sym_12, map_one]

theorem aux_sym_290 (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [show (0 : K) = ((0 : z.A) : K) from rfl, aux_sym_12, map_zero]

theorem det_eq_of_matrix_lem_29 (z : AuxStruct13 K F) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (hM : ∀ i j, M i j ∈ z.A) : z.val M.det = (Matrix.of fun i j => z.val (M i j)).det := by
  let M' : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = ((M'.det : z.A) : K) := by
    rw [show ((M'.det : z.A) : K) = z.A.subtype M'.det from rfl, RingHom.map_det]
    rfl
  rw [h1, aux_sym_12, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M']
  exact (aux_sym_12 z _).symm


theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aux_sym_2091 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

theorem of_number_field_lem_57 {σ τ F : Type} [Field F] [NumberField F] {e : ℕ} {R : ℝ} (f : σ → τ)
    (hf : Function.Injective f) (v : τ → F) (h : mvpolyDef_257 e R (v ∘ f)) : mvpolyDef_257 e R v := by
  classical
  obtain ⟨H, hH, hd, hc, aux_sym_398⟩ := h
  have hR : 0 ≤ R := by
    obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 hH)
    exact (aux_sym_6339 _).trans (hc α)
  refine ⟨rename f H, fun h0 => hH (rename_injective f hf (by rw [h0, map_zero])),
    (totalDegree_rename_le f H).trans hd, fun m => ?_, by rw [eval_rename]; exact aux_sym_398⟩
  by_cases hm : ∃ α, Finsupp.mapDomain f α = m
  · obtain ⟨α, rfl⟩ := hm
    rw [coeff_rename_mapDomain f hf]
    exact hc α
  · push Not at hm
    rw [coeff_rename_eq_zero f H m fun α hα => absurd hα (hm α), aux_sym_2091]
    exact hR

theorem aux_sym_10705 {τ A : Type} [CommRing A] {y : τ → A} {x : A} {a b : ℕ} (hx : aux_sym_9536 a y x)
    (hab : a ≤ b) : aux_sym_9536 b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, AuxNs3435.aux_sym_6714 hab hb, he⟩

theorem aux_lem_27905 {τ A : Type} [CommRing A] (y : τ → A) (n : ℤ) (hn : n.natAbs ≤ 2) :
    aux_sym_9536 2 y (n : A) := by
  refine ⟨X none - C n, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => n + 1) h
    simp at this
  · rw [sub_eq_add_neg]
    exact AuxNs3435.aux_lem_33424 (AuxNs3435.mvpoly_lem_226 none)
      (AuxNs3435.aux_lem_16499 (AuxNs3435.mvpoly_lem_66 (by simpa using hn)))

theorem aux_lem_13324 {τ A : Type} [CommRing A] (y : τ → A) (i : τ) : aux_sym_9536 2 y (y i) := by
  refine ⟨X none - X (some i), fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [sub_eq_add_neg]
    exact AuxNs3435.aux_lem_33424 (AuxNs3435.mvpoly_lem_226 none)
      (AuxNs3435.aux_lem_16499 (AuxNs3435.mvpoly_lem_226 (some i)))

theorem lin_indep_lem_53 (h_step_13557 : AuxNs5957.intermediateFieldDerivationDef_9) (h_step_47303 : aux_sym_6479.AuxNs370.intermediateFieldDerivationSumDef_2)
    (X : AuxStruct16) {b : ℕ} (t : Fin b → X.K) (ht : AlgebraicIndependent X.κ t) :
    LinearIndependent X.K (fun k l => X.D l (t k)) := by
  classical
  obtain ⟨S, hS, hB⟩ := exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) ht.to_subtype_range
  obtain ⟨D', hD'⟩ := h_step_13557 X.K X.κ S Subtype.val hB
  have aux_sym_4200 := h_step_47303 X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have hinj := ht.injective
  rw [Fintype.linearIndependent_iff]
  intro a ha k
  have hl : ∀ l, ∑ k', a k' * X.D l (t k') = 0 := fun l => by
    simpa using congrFun ha l
  set E := D' ⟨t k, hS ⟨k, rfl⟩⟩
  have hE : ∀ k', E (t k') = ∑ j, E (X.T j) * X.D j (t k') := fun k' => by
    conv_lhs => rw [aux_sym_4200 E fun x hx => hD'.1 _ x hx]
    simp
  have hδ : ∀ k', E (t k') = if k = k' then 1 else 0 := fun k' => by
    have := hD'.2 ⟨t k, hS ⟨k, rfl⟩⟩ ⟨t k', hS ⟨k', rfl⟩⟩
    simp only at this
    rw [this]
    congr 1
    exact propext ⟨fun h => hinj (Subtype.ext_iff.1 h), fun h => by rw [h]⟩
  calc a k = ∑ k', a k' * E (t k') := by simp [hδ]
    _ = ∑ j, E (X.T j) * ∑ k', a k' * X.D j (t k') := by
        simp_rw [hE, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [hl]

theorem aux_lem_18910 {K : Type} [Field K] {s b : ℕ} (c : Fin b → Fin s → K) (hc : LinearIndependent K c) :
    ∃ e : Fin b → Fin s, (Matrix.of fun a k => c k (e a)).det ≠ 0 := by
  classical
  let N : Matrix (Fin s) (Fin b) K := Matrix.of fun l k => c k l
  have hrank : N.transpose.rank = b := by
    have hT : N.transpose.row = c := by ext k l; rfl
    rw [Matrix.rank_eq_finrank_span_row, hT, finrank_span_eq_card hc]
    simp
  rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row] at hrank
  have htop : Submodule.span K (Set.range N.row) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank]; simp)
  obtain ⟨κ, a, ha, h_step_26873, hli⟩ := exists_linearIndependent' K N.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let B := Module.Basis.mk hli (by rw [h_step_26873, htop])
  have hcard : Fintype.card κ = b := by
    rw [← Module.finrank_eq_card_basis B]
    simp
  let e' : Fin b ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e', fun h0 => ?_⟩
  have hrows : LinearIndependent K (Matrix.of fun i k => c k ((a ∘ e') i)).row :=
    (hli.comp e' e'.injective)
  exact (Matrix.isUnit_iff_isUnit_det _).1 ((Matrix.linearIndependent_rows_iff_isUnit).1 hrows) |>.ne_zero h0

theorem sum_ne_zero_of_matrix_det_lem {s b : ℕ} (V : Fin s → Fin b → ℚ) (e : Fin b → Fin s)
    (he : (Matrix.of fun a k => V (e a) k).det ≠ 0) (h : Fin b → ℚ) (hh : h ≠ 0) :
    ∃ l, ∑ k, h k * V l k ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hh
  refine Matrix.eq_zero_of_mulVec_eq_zero he (funext fun a => ?_)
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  rw [← hc (e a)]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem aeval_eq_of_mvpoly_lem_232 {σ ι : Type} (φ : σ → MvPolynomial ι ℚ) (x : ι → ℚ) (Q : MvPolynomial σ ℤ) :
    aeval x (aeval φ Q) = aeval (fun o => aeval x (φ o)) Q :=
  MvPolynomial.comp_aeval_apply φ ((aeval x : MvPolynomial ι ℚ →ₐ[ℚ] ℚ).restrictScalars ℤ) Q

theorem aux_lem_22205 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {R R' : ℝ} {v : σ → F}
    (h : mvpolyDef_257 e R v) (he : e ≤ e') (hR : R ≤ R') : mvpolyDef_257 e' R' v := by
  obtain ⟨H, hH, hd, hc, aux_sym_398⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hR, aux_sym_398⟩

end AuxNs1821

open AuxNs1821 in
theorem aux_lem_20117 : AuxNs1821 := by
  intro h_step_13557 h_step_47303 G G' hL h_step_40194 aux_sym_5794 h_step_31211 X g b t r J h_step_41950 hti hsize hrel
  classical
  have hG : aux_sym_8606 G := hL.1
  obtain ⟨h_step_22883, h_step_44808, h_step_12022, h_step_17875⟩ := h_step_41950
  obtain ⟨_, h_step_50180, _, _, _, _, h_step_49297, h_step_3627, _⟩ := h_step_40194
  set L := G^[3] g with h_step_47527
  have h_step_54951 : g ≤ L := hG.aux_sym_582 3 g
  have h_step_52494 : G L ≤ G' g := hL.le (i := 4) (Function.iterate_succ_apply' G 3 g).symm.le (by norm_num)
  have aux_sym_5952 : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans h_step_12022.1
  have h_step_26195 : (G L : ℝ) ≤ G' g := by exact_mod_cast h_step_52494
  have h_step_46429 : X.AuxNs1374 L (G L) J := by
    refine ⟨⟨h_step_22883.indep, h_step_22883.base, h_step_22883.top, h_step_22883.card_le.trans h_step_54951,
      ⟨fun j => aux_sym_10705 (h_step_22883.size.1 j) h_step_54951, fun l => aux_sym_10705 (h_step_22883.size.2.1 l) h_step_54951,
        fun i => aux_sym_10705 (h_step_22883.size.2.2 i) h_step_54951⟩⟩,
      ⟨fun l => (h_step_44808.1 l).trans ?_, fun i => (h_step_44808.2 i).trans ?_⟩,
      ⟨h_step_26195.trans h_step_12022.1, fun k => (mul_le_mul_of_nonneg_right h_step_26195 (aux_sym_6339 _)).trans (h_step_12022.2 k)⟩,
      fun f hf => h_step_17875 f (aux_sym_10705 hf h_step_52494)⟩ <;>
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_54951) aux_sym_5952
  have hmem : ∀ f, aux_sym_9536 L X.y f → f ∈ X.z.A := fun f hf => h_step_46429.2.2.2 f (aux_sym_10705 hf (hG.aux_sym_117 L).le)
  have aux_sym_8036 : ∀ f, aux_sym_9536 L X.y f → f ≠ 0 → X.z.val f ≠ 0 := fun f hf h0 => ((aux_sym_5794 X L J).2 h_step_46429 f hf).1 h0
  let E : AuxNs1828 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, h_step_22883.indep⟩
  have hcard := h_step_22883.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have h_step_2695 : g + 2 ≤ G g := hG.aux_le_lem_2123 g
  have h_step_33573 : 2 * G g ≤ G^[2] g := by
    have := hG.aux_sym_266 (i := 1) (b := g) (x := G g) (y := G g) le_rfl le_rfl
    rw [two_mul]; exact this
  have h_step_3241 : ∀ l a, X.D l (X.c (X.j a)) = 0 := fun l a => X.vertical l _ (by
    rw [h_step_22883.base]; exact IntermediateField.subset_adjoin _ _ ⟨X.j a, rfl⟩)
  have aux_sym_10797 : ∀ l, E.AuxStruct302 (g + 2) (fun i => X.D l (E.y i)) := fun l => by
    refine ⟨by simp [E]; omega, by simp [E]; omega, fun i => ?_⟩
    rcases i with a | i
    · change aux_sym_9536 (g + 2) X.y (X.D l (X.c (X.j a)))
      rw [h_step_3241]
      exact aux_sym_10705 (by simpa using aux_lem_27905 X.y 0 (by norm_num)) (by omega)
    · change aux_sym_9536 (g + 2) X.y (X.D l (X.T i))
      rw [X.dual]
      split_ifs
      · exact aux_sym_10705 (by simpa using aux_lem_27905 X.y 1 (by norm_num)) (by omega)
      · exact aux_sym_10705 (by simpa using aux_lem_27905 X.y 0 (by norm_num)) (by omega)
  have h_step_21322 : ∀ l k, aux_sym_9536 (G (g + 2)) X.y (X.D l (t k)) := fun l k =>
    h_step_3627 E (g + 2) (X.D l) (t k) (aux_sym_10797 l) (aux_sym_10705 (hsize k) (by omega))
  have h_step_54358 : ∀ l k, aux_sym_9536 L X.y (X.D l (t k)) := fun l k =>
    aux_sym_10705 (h_step_21322 l k) (hG.up (hG.aux_le_lem_6 (i := 1) h_step_2695) (by norm_num))
  have hli := lin_indep_lem_53 h_step_13557 h_step_47303 X.toAuxStruct16 t hti
  have hbs : b ≤ X.s := by simpa using hli.fintype_card_le_finrank
  obtain ⟨e, he⟩ := aux_lem_18910 _ hli
  let aux_sym_8306 : Fin X.s → Fin b → ℚ := fun l k => X.z.val (X.D l (t k))
  have hV : (Matrix.of fun a k => aux_sym_8306 (e a) k).det ≠ 0 := by
    have aux_sym_2965 : aux_sym_9536 (G (G (g + 2))) X.y (Matrix.of fun a k => X.D (e a) (t k)).det :=
      (h_step_50180 E (G (g + 2)) (Fin b)).2 _ (by simp; have := hG.aux_sym_117 (g + 2); omega) fun a k => h_step_21322 _ _
    have := aux_sym_8036 _ (aux_sym_10705 aux_sym_2965 (hG.aux_le_lem_6 (i := 2) (hG.aux_le_lem_6 (i := 1) h_step_2695))) he
    rw [det_eq_of_matrix_lem_29 X.z (Matrix.of fun a k => X.D (e a) (t k)) fun a k => hmem _ (h_step_54358 _ _)] at this
    simpa [aux_sym_8306] using this
  let x : Fin b ⊕ Fin X.s → ℚ := Sum.elim (fun k => X.z.val (t k)) (fun i => X.z.val (X.T i))
  let aux_sym_6772 : Finset (Fin b ⊕ Fin X.s) := Finset.univ.map Function.Embedding.inl
  let eT : Fin b → aux_sym_6772 := fun k => ⟨Sum.inl k, by simp [aux_sym_6772]⟩
  have h_step_14050 : Function.Bijective eT := by
    refine ⟨fun k k' h => by simpa [eT] using h, fun u => ?_⟩
    obtain ⟨k, _, hk⟩ := Finset.mem_map.1 u.2
    exact ⟨k, Subtype.ext hk⟩
  have hTcard : aux_sym_6772.card ≤ g := by simp [aux_sym_6772]; omega
  obtain ⟨H₀, h_step_265, aux_sym_8921, h_step_36023, aux_sym_398⟩ := of_number_field_lem_57 eT h_step_14050.1 (fun u : aux_sym_6772 => x u) hrel
  obtain ⟨ℓ, hℓ, h0, aux_sym_3336, hj0⟩ := mvpoly_list_ne_zero_lem (fun u : aux_sym_6772 => x u) g H₀ aux_sym_8921 h_step_265 aux_sym_398
  set Q := ℓ.foldr (fun i P => pderiv i P) H₀ with hQ
  have aux_sym_7047 : (fun k => eval (fun u : aux_sym_6772 => x u) (pderiv (eT k) Q)) ≠ 0 := fun hz => by
    obtain ⟨k, hk⟩ := h_step_14050.2 aux_sym_3336
    exact hj0 (by rw [← hk]; exact congrFun hz k)
  obtain ⟨l, hl⟩ := sum_ne_zero_of_matrix_det_lem aux_sym_8306 e hV _ aux_sym_7047
  choose P hPb hP0 hP1 using fun k => h_step_49297 E g (t k) (hsize k)
  let aux_sym_7281 : Fin b → Option (Fin X.m ⊕ Fin X.s) → X.K := fun k o => o.elim (t k) X.y
  have hyA : ∀ k o, aux_sym_7281 k o ∈ X.z.A := fun k o => by
    rcases o with _ | a | i
    · exact hmem _ (aux_sym_10705 (hsize k) h_step_54951)
    · exact X.mem.1 _
    · exact X.mem.2.2 _
  have hyS : ∀ k o, aux_sym_9536 (2 * G g) X.y (aux_sym_7281 k o) := fun k o => by
    rcases o with _ | i
    · exact aux_sym_10705 (hsize k) (by omega)
    · exact aux_sym_10705 (aux_lem_13324 X.y i) (by omega)
  have h_step_109 : ∀ k o, aux_sym_9536 L X.y (aeval (aux_sym_7281 k) (pderiv o (P k))) := fun k o => by
    have hb1 : aux_sym_388 (2 * G g) (1 : MvPolynomial (Option (Fin X.m ⊕ Fin X.s)) ℤ) := by
      rw [← C_1]; exact AuxNs3435.mvpoly_lem_66 (by simpa using Nat.one_le_two_pow)
    have := (h_step_50180 E (2 * G g) (Option (Fin X.m ⊕ Fin X.s))).1 (aux_sym_7281 k) (aeval (aux_sym_7281 k) (pderiv o (P k))) (hyS k)
      ⟨pderiv o (P k), 1, AuxNs3435.mvpoly_lem_307 (hPb k) o, hb1, by simp, by simp⟩
    exact aux_sym_10705 this (hG.aux_le_lem_6 (i := 2) h_step_33573)
  let π := Fin X.m ⊕ H₀.support
  let p : π → ℚ := Sum.elim (fun a => X.z.val (X.c (X.j a))) (fun m => H₀.coeff m.1)
  let f : Fin b → Option (Fin X.m ⊕ Fin X.s) → π ⊕ (Fin b ⊕ Fin X.s) := fun k o =>
    o.elim (Sum.inr (Sum.inl k)) (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun i => Sum.inr (Sum.inr i)))
  let ρ : Fin b ⊕ Fin X.s → MvPolynomial (π ⊕ (Fin b ⊕ Fin X.s)) ℤ := Sum.elim (fun k => rename (f k) (P k))
    (fun i => if i = l then aux_sym_5167.AuxNs105.AuxNs2938.Core.AuxNs6131.mvpolyFinsetListDef (Fin X.m) H₀ ℓ else 0)
  let T' : Finset (Fin b ⊕ Fin X.s) := (Finset.univ.erase l).map Function.Embedding.inr
  have hT' : ∀ i, i ≠ l → Sum.inr i ∈ T' := fun i hi =>
    Finset.mem_map.2 ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩, rfl⟩
  have h_step_22441 : ∀ k, subst p (ρ (Sum.inl k)) =
      aeval (fun o => (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) : MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) (P k) :=
    fun k => by simp only [ρ, subst, Sum.elim_inl, aeval_rename]; rfl
  have hxk : ∀ k, (fun o => aeval x (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) : MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) =
      X.z.val ∘ aux_sym_7281 k := fun k => by
    funext o
    rcases o with _ | a | i <;> simp [f, p, x, aux_sym_7281, AuxStruct121.y]
  have h_step_25001 : subst p (ρ (Sum.inr l)) = rename Subtype.val Q := by
    simp only [ρ, Sum.elim_inr, ite_true]
    exact aux_sym_5167.AuxNs105.AuxNs2938.Core.AuxNs6131.mvpoly_coeff_of_finset_lem H₀ ℓ _
  have h_step_23601 : ∀ k, aeval (aux_sym_7281 k) (P k) = 0 := hP0
  have h_step_52600 : ∀ k, aeval (aux_sym_7281 k) (pderiv none (P k)) ≠ 0 := hP1
  have h_step_30606 : mvpolyFinsetAevalDef_14 T' (fun i => subst p (ρ i)) x := by
    refine ⟨fun i hi => ?_, fun v aux_sym_10642 aux_sym_6589 => ?_⟩
    · rcases i with k | i
      · dsimp only
        rw [h_step_22441 k, aeval_eq_of_mvpoly_lem_232, hxk k, ← (aeval_eq_lem_158 X.z _ (hyA k) _).2, h_step_23601 k, aux_sym_290]
      · have aux_sym_5033 : i = l := by
          by_contra h
          exact hi (hT' i h)
        dsimp only
        rw [aux_sym_5033, h_step_25001, aeval_rename]
        exact h0
    · have h_step_10227 : ∀ k, v (Sum.inl k) = v (Sum.inr l) * aux_sym_8306 l k := fun k => by
        have h1 := aux_sym_6589 (Sum.inl k) (by simp [T'])
        dsimp only at h1
        rw [h_step_22441 k, mvpoly_aeval_lem_17] at h1
        have hA : ∀ o, aeval x (aeval (fun o => (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) :
            MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) (pderiv o (P k))) = X.z.val (aeval (aux_sym_7281 k) (pderiv o (P k))) :=
          fun o => by rw [aeval_eq_of_mvpoly_lem_232, hxk k, (aeval_eq_lem_158 X.z _ (hyA k) _).2]
        have hW : ∀ o, ∑ u, v u * aeval x (pderiv u (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) :
            MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) = o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) :=
          fun o => by
            rcases o with _ | a | i
            · exact mvpoly_aeval_eq_lem_130 x v (Sum.inl k)
            · show ∑ u, v u * aeval x (pderiv u (C (p (Sum.inl a)))) = 0
              simp
            · exact mvpoly_aeval_eq_lem_130 x v (Sum.inr i)
        simp_rw [hA, hW] at h1
        have hD := aeval_eq_of_derivation_lem_3 ((X.D l).restrictScalars ℤ) (aux_sym_7281 k) (P k)
        rw [h_step_23601 k, map_zero] at hD
        have h_step_11398 : ∀ o, ((X.D l).restrictScalars ℤ) (aux_sym_7281 k o) ∈ X.z.A := fun o => by
          rcases o with _ | a | i
          · exact hmem _ (h_step_54358 l k)
          · show X.D l (X.c (X.j a)) ∈ X.z.A
            rw [h_step_3241]; exact zero_mem _
          · show X.D l (X.T i) ∈ X.z.A
            rw [X.dual]; split_ifs
            · exact one_mem _
            · exact zero_mem _
        have hU := congrArg X.z.val hD
        rw [aux_sym_290, sum_eq_lem_578 X.z _ _ (fun o => (aeval_eq_lem_158 X.z _ (hyA k) _).1) h_step_11398] at hU
        have hUo : ∀ o, X.z.val (((X.D l).restrictScalars ℤ) (aux_sym_7281 k o)) =
            o.elim (aux_sym_8306 l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0) := fun o => by
          rcases o with _ | a | i
          · rfl
          · show X.z.val (X.D l (X.c (X.j a))) = 0
            rw [h_step_3241, aux_sym_290]
          · show X.z.val (X.D l (X.T i)) = if l = i then 1 else 0
            rw [X.dual]; split_ifs
            · exact aux_lem_319 X.z
            · exact aux_sym_290 X.z
        simp_rw [hUo] at hU
        set c := v (Sum.inr l)
        have h_step_50466 : ∑ o, X.z.val (aeval (aux_sym_7281 k) (pderiv o (P k))) *
            (o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) -
              c * o.elim (aux_sym_8306 l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0)) = 0 := by
          have : ∀ o, X.z.val (aeval (aux_sym_7281 k) (pderiv o (P k))) *
              (o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) -
                c * o.elim (aux_sym_8306 l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0)) =
              X.z.val (aeval (aux_sym_7281 k) (pderiv o (P k))) *
                o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) -
              c * (X.z.val (aeval (aux_sym_7281 k) (pderiv o (P k))) *
                o.elim (aux_sym_8306 l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0)) := fun o => by ring
          rw [Finset.sum_congr rfl fun o _ => this o, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, ← hU]
          ring
        rw [Fintype.sum_option, Fintype.sum_sum_type] at h_step_50466
        have hz2 : ∀ i, X.z.val (aeval (aux_sym_7281 k) (pderiv (some (Sum.inr i)) (P k))) *
            (v (Sum.inr i) - c * (if l = i then 1 else 0)) = 0 := fun i => by
          by_cases hi : l = i
          · rw [ite_eq_left_iff.2 (fun h => absurd hi h) , ← hi]; ring
          · rw [ite_eq_right_iff.2 (fun h => absurd h hi), aux_sym_10642 _ (hT' i (Ne.symm hi))]; ring
        simp only [Option.elim, Sum.elim_inl, Sum.elim_inr, sub_zero, mul_zero,
          Finset.sum_const_zero, hz2, add_zero] at h_step_50466
        have hAn := aux_sym_8036 _ (h_step_109 k none) (h_step_52600 k)
        rw [(aeval_eq_lem_158 X.z _ (hyA k) _).2] at hAn
        rw [(aeval_eq_lem_158 X.z _ (hyA k) _).2] at h_step_50466
        have := (mul_eq_zero.1 h_step_50466).resolve_left hAn
        linarith
      have h2 := aux_sym_6589 (Sum.inr l) (by simp [T'])
      dsimp only at h2
      have h_step_55918 : ∀ R : MvPolynomial aux_sym_6772 ℚ, rename Subtype.val R =
          aeval (fun u : aux_sym_6772 => (MvPolynomial.X u.1 : MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) R := fun R => by
        rw [← aeval_X_left_apply (rename Subtype.val R), aeval_rename]; rfl
      rw [h_step_25001, h_step_55918, mvpoly_aeval_lem_17] at h2
      simp_rw [mvpoly_aeval_eq_lem_130] at h2
      have hB : ∀ u' : aux_sym_6772, aeval x (aeval (fun u : aux_sym_6772 => (MvPolynomial.X u.1 : MvPolynomial (Fin b ⊕ Fin X.s) ℚ))
          (pderiv u' Q)) = eval (fun u : aux_sym_6772 => x u) (pderiv u' Q) := fun u' => by
        rw [← h_step_55918, aeval_rename]
        rfl
      simp_rw [hB] at h2
      rw [← Fintype.sum_bijective eT h_step_14050 (fun k => eval (fun u : aux_sym_6772 => x u) (pderiv (eT k) Q) * v (Sum.inl k))
        (fun u' : aux_sym_6772 => eval (fun u : aux_sym_6772 => x u) (pderiv u' Q) * v u'.1) (fun k => rfl)] at h2
      simp_rw [h_step_10227] at h2
      have h3 : v (Sum.inr l) * ∑ k, eval (fun u : aux_sym_6772 => x u) (pderiv (eT k) Q) * aux_sym_8306 l k = 0 := by
        rw [Finset.mul_sum, ← h2]
        exact Finset.sum_congr rfl fun k _ => by ring
      have h_step_756 : v (Sum.inr l) = 0 := (mul_eq_zero.1 h3).resolve_right hl
      funext u
      rcases u with k | i
      · rw [h_step_10227, h_step_756, zero_mul]; rfl
      · by_cases hi : i = l
        · rw [hi, h_step_756]; rfl
        · exact aux_sym_10642 _ (hT' i hi)
  have h_step_15999 : G g ≤ L := hG.up (i := 1) (j := 3) (b := g) (x := G g) le_rfl (by norm_num)
  have hgg : g + g ≤ G g := hG.aux_sym_266 (i := 0) (b := g) (x := g) (y := g) le_rfl le_rfl
  have hL2 : b + X.s ≤ L := by omega
  have hN : (g + 1) ^ g ≤ G^[2] g :=
    hG.aux_sym_32 (i := 1) (le_trans (Nat.le_succ _) h_step_2695 : g + 1 ≤ G g) (hG.aux_sym_582 1 g)
  have hNN : (g + 1) ^ g * (g + 1) ^ g ≤ L := hG.aux_sym_351 (i := 2) hN hN
  have hbound : ∀ i, aux_sym_388 L (ρ i) := by
    intro i
    rcases i with k | i
    · exact AuxNs3435.aux_sym_6714 h_step_15999 (AuxNs3435.aux_sym_10023 (hPb k) (f k))
    · show aux_sym_388 L (if i = l then _ else 0)
      split_ifs
      · obtain ⟨h1, h2⟩ := aux_sym_5167.AuxNs105.AuxNs2938.Core.AuxNs6131.mvpoly_le_of_finset_card_lem (γ := Fin X.m) ℓ aux_sym_8921 hTcard hℓ
        exact ⟨h1.trans (by omega), h2.trans (hNN.trans Nat.lt_two_pow_self.le)⟩
      · exact AuxNs3435.mvpoly_lem_83 L
  have h_step_49832 := h_step_31211 L ℚ π (Fin b ⊕ Fin X.s) p T' ρ x (by simp; omega) hbound h_step_30606 (Sum.inr l)
  let φ : Option T' → Fin X.s := fun o => o.elim l fun u => u.1.elim (fun _ => l) id
  have h_step_10089 : ∀ u : T', ∃ i, i ≠ l ∧ u.1 = Sum.inr i := fun u => by
    obtain ⟨i, hi, hu⟩ := Finset.mem_map.1 u.2
    exact ⟨i, (Finset.mem_erase.1 hi).1, hu.symm⟩
  have hφ : Function.Injective φ := by
    intro o o' h
    rcases o with _ | u <;> rcases o' with _ | u'
    · rfl
    · obtain ⟨i', hi', hu'⟩ := h_step_10089 u'
      simp only [φ, Option.elim, hu', Sum.elim_inr, id] at h
      exact absurd h.symm hi'
    · obtain ⟨i, hi, hu⟩ := h_step_10089 u
      simp only [φ, Option.elim, hu, Sum.elim_inr, id] at h
      exact absurd h hi
    · obtain ⟨i, hi, hu⟩ := h_step_10089 u
      obtain ⟨i', hi', hu'⟩ := h_step_10089 u'
      simp only [φ, Option.elim, hu, hu', Sum.elim_inr, id] at h
      exact congrArg some (Subtype.ext (by rw [hu, hu', h]))
  have hcomp : (X.z.val ∘ X.T) ∘ φ = fun o : Option T' => o.elim (x (Sum.inr l)) fun u => x u := by
    funext o
    rcases o with _ | u
    · rfl
    · obtain ⟨i, hi, hu⟩ := h_step_10089 u
      simp [φ, hu, x]
  have h_step_26588 := of_number_field_lem_57 φ hφ (X.z.val ∘ X.T) (by rw [hcomp]; exact h_step_49832)
  refine aux_lem_22205 h_step_26588 h_step_52494 ?_
  set S := ∑ k, ht (X.z.val (X.c k)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => aux_sym_6339 _
  have hr0 : 0 ≤ r := by
    obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h_step_265)
    exact (aux_sym_6339 _).trans (h_step_36023 α)
  have h_step_39682 : ∑ a : Fin X.m, ht (X.z.val (X.c (X.j a))) ≤ g * S := by
    calc _ ≤ ∑ _a : Fin X.m, S := Finset.sum_le_sum fun a _ =>
          Finset.single_le_sum (f := fun k => ht (X.z.val (X.c k))) (fun k _ => aux_sym_6339 _)
            (Finset.mem_univ (X.j a))
      _ = X.m * S := by simp
      _ ≤ g * S := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : X.m ≤ g)) hS0
  have h_step_10244 : ∑ m : H₀.support, ht (H₀.coeff m.1) ≤ ((g + 1) ^ g : ℕ) * r := by
    calc _ ≤ ∑ _m : H₀.support, r := Finset.sum_le_sum fun m _ => h_step_36023 m.1
      _ = H₀.support.card * r := by simp
      _ ≤ ((g + 1) ^ g : ℕ) * r := mul_le_mul_of_nonneg_right
          (by exact_mod_cast aux_sym_5167.AuxNs105.AuxNs2938.Core.AuxNs6131.aux_le_lem_8643 aux_sym_8921 hTcard) hr0
  have h_step_27465 : ∑ k, ht (p k) =
      ∑ a : Fin X.m, ht (X.z.val (X.c (X.j a))) + ∑ m : H₀.support, ht (H₀.coeff m.1) :=
    Fintype.sum_sum_type _
  set N := (g + 1) ^ g with h_step_50861
  have hC : G L * (1 + g + N) ≤ G' g := by
    have h4 : G L ≤ G^[4] g := (Function.iterate_succ_apply' G 3 g).symm.le
    have h_step_44127 : 1 + g ≤ G^[2] g := hG.up (i := 1) (j := 2) (b := g) (x := 1 + g) (by show 1 + g ≤ G g; omega) (by norm_num)
    have h3 : 1 + g + N ≤ G^[4] g := hG.up (hG.aux_sym_266 (i := 2) h_step_44127 hN) (by norm_num)
    exact hL.le (hG.aux_sym_351 (i := 4) h4 h3) (by norm_num)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc (G L : ℝ) * (1 + ∑ k, ht (p k)) ≤ G L * ((1 + g + N) * (1 + r + S)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [h_step_27465]
        nlinarith [mul_nonneg hg0 hr0, mul_nonneg aux_sym_6804 hS0, mul_nonneg hg0 hS0, mul_nonneg aux_sym_6804 hr0]
    _ = ((G L * (1 + g + N) : ℕ) : ℝ) * (1 + r + S) := by push_cast; ring
    _ ≤ G' g * (1 + r + S) := mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity)

end aux_sym_5167.V.AuxNs1934.AuxNs47
