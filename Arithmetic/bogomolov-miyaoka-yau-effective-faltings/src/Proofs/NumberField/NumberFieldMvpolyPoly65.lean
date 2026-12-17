module

public import Proofs.NumberField.NumberFieldMvpolyPoly48
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq24
public import Proofs.MvPolynomial.MvpolyAlgHomLogEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs5666
open aux_sym_4157 NumberField Height MvPolynomial Module

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  simp [aux_sym_388, Nat.one_le_two_pow]

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : aux_sym_9536 g y x) (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, aux_sym_6714 hb hg, hx⟩

private theorem aux_lem_8754 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := aux_lem_31905 σ σ g g' P Q
  exact h hP hQ

private theorem prod_of_mvpoly_lem_2 {σ τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 g (f i)) : aux_sym_388 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := aux_lem_31905 σ τ g g 0 0
  exact (h s f hf).2

private theorem of_mvpoly_option_lem_19 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : aux_sym_388 g R) : AuxNs4315 g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := aux_lem_31905 σ σ g g 0 0
  exact h R hR

private theorem aeval_eval_of_mvpoly_lem_13 {σ A : Type} [CommRing A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim a v) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem aeval_ne_zero_lem_28 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  intro h
  rw [← MvPolynomial.aeval_map_algebraMap ℚ] at h
  refine hc (map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [algebraicIndependent_iff.1 hy _ h, map_zero]

private theorem aeval_eq_of_mvpoly_lem_144 {ι K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (Q : MvPolynomial ι ℤ) :
    aeval w Q ∈ z.A ∧ z.val (aeval w Q) = aeval (z.val ∘ w) Q := by
  classical
  set ψ : MvPolynomial ι ℤ →+* z.A := eval₂Hom (Int.castRingHom z.A) fun l => ⟨w l, hw l⟩
  have h1 : z.A.subtype.comp ψ = (aeval w).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ]
  have h2 : z.φ.comp ψ = (aeval (z.val ∘ w)).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ, AuxStruct13.val, hw l]
  have e : aeval w Q = ψ Q := (congrArg (· Q) h1).symm
  have hmem : aeval w Q ∈ z.A := e ▸ (ψ Q).2
  refine ⟨hmem, ?_⟩
  rw [AuxStruct13.val, dite_eq_left hmem, show (⟨aeval w Q, hmem⟩ : z.A) = ψ Q from Subtype.ext e]
  exact congrArg (· Q) h2

private theorem aux_sym_290 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [AuxStruct13.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

private theorem aux_lem_585 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a b : K}
    (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [AuxStruct13.val, dite_eq_left (z.A.mul_mem ha hb), AuxStruct13.val, dite_eq_left ha, AuxStruct13.val,
    dite_eq_left hb, ← map_mul]
  rfl

private theorem aux_lem_253 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a : K} (ha : a ≠ 0)
    (h : a ∈ z.A) (h' : a⁻¹ ∈ z.A) : z.val a ≠ 0 := by
  have e := congrArg z.φ (show (⟨a, h⟩ : z.A) * ⟨a⁻¹, h'⟩ = 1 from Subtype.ext (mul_inv_cancel₀ ha))
  rw [map_mul, map_one] at e
  rw [AuxStruct13.val, dite_eq_left h]
  exact left_ne_zero_of_mul_eq_one e

private theorem aux_le_lem_9068 {F : Type} [Field F] [AdmissibleAbsValues F] {N : ℕ}
    (v : Fin N → F) (i j : Fin N) : logHeight₁ (v i / v j) ≤ logHeight v := by
  rw [logHeight₁_div_eq_logHeight,
    show (![v i, v j] : Fin 2 → F) = v ∘ ![i, j] by ext k; fin_cases k <;> rfl]
  exact logHeight_comp_le _ _

private theorem finset_aeval_eq_of_mvpoly_lem {σ K : Type} [Field K] {N : ℕ} (x : σ → K) (f : Fin (N + 1) → K)
    (a b : Fin (N + 1) → MvPolynomial σ ℤ)
    (hab : ∀ i, aeval x (b i) * (f i / f 0) = aeval x (a i)) (i : Fin (N + 1)) :
    (∏ j, aeval x (b j)) / f 0 * f i = aeval x (a i * ∏ j ∈ Finset.univ.erase i, b j) := by
  rw [map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← hab i]
  ring

theorem aux_lem_1539 : AuxNs1176 := by
  intro G G' hG hL h_step_26073 hR g P T f h_step_55255 hind hq
  classical
  have h_step_2695 := hG.1
  obtain ⟨h_step_32240, h_step_50180, h_step_29959, -, -, -, -, -, h_step_51424, -⟩ := hL
  let E : AuxNs1828 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_step_55255.2.1 }
  set ρ : Fin P.n → P.K := fun i => f i.succ / f 0 with hρ
  have hxs : ∀ l, aux_sym_9536 g E.y (P.x l) := h_step_55255.2.2.1
  have h_step_38953 : ∀ i, aux_sym_9536 (G^[1] g) E.y (ρ i) := fun i =>
    (h_step_50180 E g (Fin (P.M + 1))).1 P.x (ρ i) hxs (hq i.succ)
  choose a b ha hb aux_sym_989 hab using hq
  set p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ :=
    fun i => a i * ∏ j ∈ Finset.univ.erase i, b j with hp
  set q : P.K := (∏ j, aeval P.x (b j)) / f 0 with h_step_34025
  have hqf : ∀ i, q * f i = aeval P.x (p i) := finset_aeval_eq_of_mvpoly_lem P.x f a b hab
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T h_step_55255.2.1.injective.of_comp
  have hg1 : g ≤ G^[1] g := h_step_2695.aux_sym_582 1 g
  have hn1 : P.n + 1 ≤ G^[1] g := by have := h_step_2695.aux_le_lem_2123 g; have := h_step_55255.1; simp; omega
  have hM1 : P.M + 1 ≤ G^[1] g := by have := h_step_2695.aux_le_lem_2123 g; have := h_step_55255.1; simp; omega
  have aux_sym_1930 : P.n ≤ G^[1] g := (Nat.le_succ _).trans hn1
  have h_step_37089 : P.n + (P.M + 1) + 1 ≤ G^[3] g :=
    h_step_2695.aux_sym_266 (h_step_2695.aux_sym_266 aux_sym_1930 hM1) ((by omega : 1 ≤ P.M + 1).trans (h_step_2695.up hM1 (by norm_num)))
  have hpb : ∀ i, aux_sym_388 (G^[3] g) (p i) := fun i => by
    refine aux_sym_6714 (aux_lem_8754 (ha i) (prod_of_mvpoly_lem_2 _ _ fun j _ => hb j)) ?_
    have hc : (Finset.univ.erase i).card ≤ G^[1] g := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]
      exact aux_sym_1930
    exact h_step_2695.aux_sym_266 (h_step_2695.up hg1 (by norm_num)) (h_step_2695.aux_sym_351 hc hg1)
  have h_step_32633 : ∀ l, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, R ≠ 0 ∧ aux_sym_388 (G^[2] g) R ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) R = 0 := fun l => by
    refine h_step_29959 E (G^[1] g) (Option (Fin P.n)) _ ⟨?_, ?_, ?_⟩ ?_
    · exact (Fintype.card_fin _).trans_le aux_sym_1930
    · simpa using hn1
    · rintro (_ | i)
      exacts [aux_sym_10705 (hxs l) hg1, h_step_38953 i]
    · intro hi
      refine aux_sym_5167.V.AuxNs1561.of_derivation_lem_22 P.aux_sym_1508 (Fin.cons (P.x l) ρ) ?_
      have e : (Fin.cons (P.x l) ρ : Fin (P.n + 1) → P.K) =
          (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) ∘ finSuccEquiv P.n := by
        ext k
        refine Fin.cases ?_ (fun i => ?_) k <;> simp
      rw [e]
      exact hi.comp _ (finSuccEquiv P.n).injective
  choose R h_step_12408 hRb h_step_33415 using h_step_32633
  set c : Fin (P.M + 1) → MvPolynomial (Fin P.n) ℤ :=
    fun l => (optionEquivLeft ℤ (Fin P.n) (R l)).leadingCoeff with hc
  have hc0 : ∀ l, c l ≠ 0 := fun l =>
    Polynomial.leadingCoeff_ne_zero.2 (by simpa using h_step_12408 l)
  have hcs : ∀ l, aux_sym_9536 (G^[4] g) E.y (aeval ρ (c l))⁻¹ := fun l => by
    have h1 : aux_sym_9536 (G^[3] g) E.y (aeval ρ (c l)) :=
      (h_step_50180 E (G^[2] g) (Fin P.n)).1 ρ _
        (fun i => aux_sym_10705 (h_step_38953 i) (h_step_2695.aux_sym_3857 (by norm_num) le_rfl))
        ⟨c l, 1, (of_mvpoly_option_lem_19 (hRb l)).2 _, aux_sym_413 _, by simp, by simp⟩
    exact (h_step_32240 E _ _ _ h1 h1).2.2.2.1
  have h_step_29679 : aux_sym_9536 (G^[5] g) E.y (aeval P.x (p 0))⁻¹ := by
    have h1 : aux_sym_9536 (G^[4] g) E.y (aeval P.x (p 0)) :=
      (h_step_50180 E (G^[3] g) (Fin (P.M + 1))).1 P.x _
        (fun l => aux_sym_10705 (hxs l) (h_step_2695.aux_sym_582 3 g))
        ⟨p 0, 1, hpb 0, aux_sym_413 _, by simp, by simp⟩
    exact (h_step_32240 E _ _ _ h1 h1).2.2.2.1
  set 𝒢 : Finset P.K := insert (aeval P.x (p 0))⁻¹
    (Finset.univ.image ρ ∪ Finset.univ.image fun l => (aeval ρ (c l))⁻¹) with h𝒢
  have h_step_34634 : Field.AuxNs1384 (G^[5] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have hcard : 𝒢.card ≤ P.n + (P.M + 1) + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_image_le.trans (by simp))
            (Finset.card_image_le.trans (by simp)))) 1)
      exact hcard.trans (h_step_2695.up h_step_37089 (by norm_num))
    · intro w hw
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hw
      rcases hw with rfl | ⟨i, -, rfl⟩ | ⟨l, -, rfl⟩
      · exact h_step_29679
      · exact aux_sym_10705 (h_step_38953 i) (h_step_2695.aux_sym_3857 (by norm_num) le_rfl)
      · exact aux_sym_10705 (hcs l) (h_step_2695.aux_sym_3857 (by norm_num) le_rfl)
  obtain ⟨h, h_step_28942, hhx, aux_sym_2202⟩ := h_step_26073 E (G^[5] g) (Fin (P.M + 1)) P.x 𝒢
    ⟨(Fintype.card_fin _).trans_le (h_step_2695.up aux_sym_1930 (by norm_num)),
      (Fintype.card_fin _).trans_le (h_step_2695.up hM1 (by norm_num)),
      fun l => aux_sym_10705 (hxs l) (h_step_2695.aux_sym_582 5 g)⟩ P.intermediate_field_fld_3 h_step_34634
  obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := h_step_51424 E (G^[6] g) (Fin (P.M + 1)) P.x T h rfl
    (fun l => aux_sym_10705 (hxs l) (h_step_2695.aux_sym_582 6 g)) h_step_28942 hhx
  refine ⟨p, q, fun i => ⟨aux_sym_6714 (hpb i) (hG.le le_rfl (by norm_num)), hqf i⟩, ?_⟩
  intro F _ _ y hy
  by_cases hhy : aeval y h = 0
  · exact Or.inl ⟨H, h_step_8519, aux_sym_6714 h_step_53716 (hG.le (i := 7) le_rfl (by norm_num)), h_step_21811 F y hy hhy⟩
  right
  obtain ⟨z, h_step_50332, hzx⟩ := aux_sym_2202 F y hy hhy
  have hxA : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
  have aux_sym_1515 : ∀ Q, z.val (aeval P.x Q) = aeval y Q := fun Q => by
    rw [(aeval_eq_of_mvpoly_lem_144 z P.x hxA Q).2]
    exact congrArg (aeval · Q) (funext fun l => (hzx l).2)
  have h_step_32397 : ∀ i, ρ i ∈ z.A := fun i =>
    h_step_50332 _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i))))
  have h_step_54585 : ∀ l, (aeval ρ (c l))⁻¹ ∈ z.A := fun l =>
    h_step_50332 _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ l))))
  set aux_sym_10818 : Fin (P.n + 1) → F := fun i => aeval y (p i) with hpy
  have h_step_4450 : ∀ i, logHeight₁ (z.val (ρ i)) ≤ logHeight aux_sym_10818 := fun i => by
    have aux_sym_706 : f 0 ≠ 0 := fun h0 => by
      have h := hind.transcendental i
      rw [show ρ i = 0 by simp [hρ, h0]] at h
      exact h isAlgebraic_zero
    have hp0 : aeval P.x (p 0) ≠ 0 := by
      rw [← hqf 0]
      exact mul_ne_zero (div_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => aux_sym_989 j) aux_sym_706) aux_sym_706
    have hrel : aeval P.x (p 0) * ρ i = aeval P.x (p i.succ) := by
      rw [← hqf 0, ← hqf i.succ, hρ]
      field_simp
    have h_step_40792 := (aeval_eq_of_mvpoly_lem_144 z P.x hxA (p 0)).1
    have hu0 : aux_sym_10818 0 ≠ 0 := by
      rw [show aux_sym_10818 0 = aeval y (p 0) from rfl, ← aux_sym_1515]
      exact aux_lem_253 z hp0 h_step_40792 (h_step_50332 _ (Finset.mem_insert_self _ _))
    have e : z.val (ρ i) = aux_sym_10818 i.succ / aux_sym_10818 0 := by
      rw [eq_div_iff hu0, show aux_sym_10818 i.succ = aeval y (p i.succ) from rfl,
        show aux_sym_10818 0 = aeval y (p 0) from rfl, ← aux_sym_1515, ← aux_sym_1515, ← hrel, aux_lem_585 z h_step_40792 (h_step_32397 i),
        mul_comm]
    rw [e]
    exact aux_le_lem_9068 aux_sym_10818 i.succ 0
  have aux_sym_5102 : ∀ l, ht (y l) ≤ G (G^[2] g) * (1 + ∑ i, ht (z.val (ρ i))) := fun l => by
    have h_step_19002 : ∀ o : Option (Fin P.n), o.elim (P.x l) ρ ∈ z.A := by
      rintro (_ | i)
      exacts [hxA l, h_step_32397 i]
    have h_step_47668 := (aeval_eq_of_mvpoly_lem_144 z _ h_step_19002 (R l)).2
    rw [h_step_33415 l, aux_sym_290] at h_step_47668
    have e : z.val ∘ (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) =
        fun o => o.elim (y l) (z.val ∘ ρ) := by
      funext o
      cases o <;> simp [(hzx l).2]
    rw [e, aeval_eval_of_mvpoly_lem_13] at h_step_47668
    refine hR (G^[2] g) F (Fin P.n) (z.val ∘ ρ) (y l) _ (of_mvpoly_option_lem_19 (hRb l))
      ⟨(optionEquivLeft ℤ (Fin P.n) (R l)).natDegree, ?_⟩ h_step_47668.symm
    have aux_sym_6589 := aeval_eq_of_mvpoly_lem_144 z ρ h_step_32397 (c l)
    change aeval (z.val ∘ ρ) (c l) ≠ 0
    rw [← aux_sym_6589.2]
    exact aux_lem_253 z (aeval_ne_zero_lem_28 hind (hc0 l)) aux_sym_6589.1 (h_step_54585 l)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_14704 : 0 ≤ logHeight aux_sym_10818 := logHeight_nonneg _
  set aux_sym_6164 : ℝ := (G (G^[2] g) : ℝ) with aux_sym_2909
  have aux_sym_2909 : 0 ≤ aux_sym_6164 := Nat.cast_nonneg _
  have h_step_40667 : ∀ l, logHeight₁ (y l) ≤ aux_sym_6164 * (finrank ℚ F + P.n * logHeight aux_sym_10818) := fun l => by
    have h2 : ∑ i, ht (z.val (ρ i)) ≤ P.n * (logHeight aux_sym_10818 / finrank ℚ F) :=
      (Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (h_step_4450 i) hd.le).trans
        (by simp)
    have h3 : logHeight₁ (y l) = finrank ℚ F * ht (y l) := by
      rw [ht]; field_simp
    rw [h3]
    calc (finrank ℚ F : ℝ) * ht (y l)
        ≤ finrank ℚ F * (aux_sym_6164 * (1 + P.n * (logHeight aux_sym_10818 / finrank ℚ F))) :=
          mul_le_mul_of_nonneg_left ((aux_sym_5102 l).trans
            (mul_le_mul_of_nonneg_left (by linarith) aux_sym_2909)) hd.le
      _ = aux_sym_6164 * (finrank ℚ F + P.n * logHeight aux_sym_10818) := by field_simp
  have hconst : (P.M + 1) * (P.n + 1) * G (G^[2] g) ≤ G' g := by
    have h4 : (P.M + 1) * (P.n + 1) ≤ G^[4] g :=
      h_step_2695.aux_sym_351 (h_step_2695.up hM1 (by norm_num : 1 ≤ 3)) (h_step_2695.up hn1 (by norm_num : 1 ≤ 3))
    have h3 : G (G^[2] g) ≤ G^[4] g :=
      h_step_2695.up (Function.iterate_succ_apply' G 2 g).ge (by norm_num : 3 ≤ 4)
    exact hG.le (h_step_2695.aux_sym_351 h4 h3) (by norm_num : 5 ≤ 99)
  calc logHeight y ≤ ∑ l, logHeight₁ (y l) := aux_sym_5167.V.AuxNs1561.sum_le_lem_110 y
    _ ≤ ∑ _l : Fin (P.M + 1), aux_sym_6164 * (finrank ℚ F + P.n * logHeight aux_sym_10818) :=
      Finset.sum_le_sum fun l _ => h_step_40667 l
    _ = (P.M + 1) * aux_sym_6164 * (finrank ℚ F + P.n * logHeight aux_sym_10818) := by simp; ring
    _ ≤ (P.M + 1) * aux_sym_6164 * ((P.n + 1) * (finrank ℚ F + logHeight aux_sym_10818)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = ((P.M + 1) * (P.n + 1) * G (G^[2] g) : ℕ) * (finrank ℚ F + logHeight aux_sym_10818) := by
      push_cast; ring
    _ ≤ G' g * (finrank ℚ F + logHeight aux_sym_10818) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hconst) (by positivity)

end aux_sym_5167.V.aux_sym_7037.AuxNs5666
