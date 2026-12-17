module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1488
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem of_mvpoly_lem_82 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

private theorem of_mvpoly_lem_131 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (f : σ → τ) :
    aux_sym_388 g (rename f P) :=
  (aux_lem_31905 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := hx
  exact ⟨H, h_step_8519, of_mvpoly_lem_82 h h_step_53716, h_step_39941⟩

private theorem aeval_eq_of_mvpoly_ring_hom_lem_21 {σ K₁ K₂ : Type} [CommRing K₁] [CommRing K₂] (f : K₁ →+* K₂)
    (u : σ → K₁) (H : MvPolynomial σ ℤ) : aeval (f ∘ u) H = f (aeval u H) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem aux_lem_27106 {σ τ K₁ K₂ : Type} [CommRing K₁] [CommRing K₂] (f : K₁ →+* K₂)
    (e : σ → τ) (he : Function.Injective e) {g : ℕ} {v : σ → K₁} {w : τ → K₂}
    (hw : ∀ i, w (e i) = f (v i)) {x : K₁}
    (h : aux_sym_9536 g v x) : aux_sym_9536 g w (f x) := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := h
  refine ⟨rename (Option.map e) H, ?_, of_mvpoly_lem_131 h_step_53716 _, ?_⟩
  · exact (rename_injective _ (Option.map_injective he)).ne_iff.2 h_step_8519
  · rw [aeval_rename]
    have : (fun o : Option τ => o.elim (f x) w) ∘ Option.map e = f ∘ fun o : Option σ => o.elim x v := by
      funext o; cases o <;> simp [hw]
    rw [this, aeval_eq_of_mvpoly_ring_hom_lem_21, h_step_39941, map_zero]

private theorem aux_lem_13324 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : aux_sym_9536 2 y (y i) := by
  refine ⟨X none - X (some i), sub_ne_zero.2 ((X_injective (R := ℤ)).ne (by simp)), ?_, by simp⟩
  have h1 := (aux_lem_31905 (Option τ) (Option τ) 1 1 (X none) (X none)).2.2.1 none
  have h2 := (aux_lem_31905 (Option τ) (Option τ) 1 1 (X none) (X none)).2.2.1 (some i)
  have h3 := (aux_lem_31905 (Option τ) (Option τ) 1 1 (X (some i)) (X none)).2.2.2.2.1 h2
  simpa [sub_eq_add_neg] using (aux_lem_31905 (Option τ) (Option τ) 1 1 (X none) (-X (some i))).2.2.2.2.2.1 h1 h3

private theorem aeval_eval_of_mvpoly_lem_13 {σ A : Type} [CommRing A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim a v) P = (optionEquivLeft ℤ σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem mvpoly_eval_le_lem_2 {R S σ τ : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* MvPolynomial τ S) (hf : ∀ r, (f r).totalDegree = 0) (v : σ → MvPolynomial τ S)
    (aux_sym_6589 : ∀ i, (v i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (eval₂Hom f v p).totalDegree ≤ p.totalDegree := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  calc _ ≤ (f (p.coeff a)).totalDegree + (∏ i ∈ a.support, v i ^ a i).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + ∑ i ∈ a.support, a i := by
        rw [hf]
        refine Nat.add_le_add_left ((totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => ?_)) _
        exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (a i) (aux_sym_6589 i))
    _ ≤ p.totalDegree := by simpa [Finsupp.sum] using le_totalDegree ha

private theorem aeval_ne_zero_of_mvpoly_poly_lem {E K n : Type} [Field E] [Field K] [Algebra E K] (ζ : n → K) (T : Finset n)
    (P : MvPolynomial n E) (L : MvPolynomial T E) (W : Polynomial (MvPolynomial T E))
    (aux_sym_5102 : W.eval₂ (aeval fun t : T => ζ t).toRingHom (aeval (fun t : T => ζ t) L * aeval ζ P) = 0)
    (hx : aeval (fun t : T => ζ t) L * aeval ζ P ≠ 0) (L' : Type) [Field L'] [Algebra E L'] (y : n → L')
    (hy : AuxNs2546 E ζ y) (hH : aeval (fun t : T => y t) W.trailingCoeff ≠ 0) : aeval y P ≠ 0 := by
  intro hP
  obtain ⟨m, hm⟩ : ∃ m, m = W.natTrailingDegree := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : Polynomial.X ^ m ∣ W :=
    Polynomial.X_pow_dvd_iff.2 fun _ hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hm ▸ hd)
  have aux_sym_2439 : q.coeff 0 = W.trailingCoeff := by
    rw [Polynomial.trailingCoeff, ← hm, hq]
    simp [Polynomial.coeff_X_pow_mul']
  have h_step_14307 : q.eval₂ (aeval fun t : T => ζ t).toRingHom (aeval (fun t : T => ζ t) L * aeval ζ P) = 0 := by
    rw [hq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at aux_sym_5102
    exact (mul_eq_zero.1 aux_sym_5102).resolve_left (pow_ne_zero _ hx)
  have key : ∀ {A : Type} [CommRing A] [Algebra E A] (v : n → A),
      aeval v ((q.map (rename (Subtype.val : T → n)).toRingHom).eval (rename Subtype.val L * P)) =
        q.eval₂ (aeval fun t : T => v t).toRingHom (aeval v (rename Subtype.val L * P)) := by
    intro A _ _ v
    rw [Polynomial.eval, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    congr 1
    exact MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp
  have h1 := key ζ
  rw [map_mul, aeval_rename] at h1
  have h2 := hy _ (h1.trans h_step_14307)
  rw [key, map_mul, hP, mul_zero, Polynomial.eval₂_at_zero, aux_sym_2439] at h2
  exact hH h2

private theorem sum_le_lem_198 {n : Type} (s : n →₀ ℕ) (l : n) : s l ≤ s.sum fun _ e => e := by
  by_cases h : l ∈ s.support
  · exact Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) h
  · simp [Finsupp.notMem_support_iff.1 h]

private theorem aux_le_lem_8643 {E n : Type} [CommSemiring E] [Fintype n] (P : MvPolynomial n E) {g d : ℕ}
    (hn : Fintype.card n ≤ g) (hd : P.totalDegree ≤ d) : Fintype.card P.support ≤ (d + 1) ^ g := by
  classical
  have hle : ∀ (s : P.support) (l : n), (s : n →₀ ℕ) l < d + 1 := fun s l =>
    Nat.lt_succ_of_le (((sum_le_lem_198 _ l).trans (le_totalDegree s.2)).trans hd)
  have hinj : Function.Injective fun s : P.support => fun l : n =>
      (⟨(s : n →₀ ℕ) l, hle s l⟩ : Fin (d + 1)) :=
    fun s s' h => Subtype.ext (Finsupp.ext fun l => by simpa using congrArg Fin.val (congrFun h l))
  calc Fintype.card P.support ≤ Fintype.card (n → Fin (d + 1)) := Fintype.card_le_of_injective _ hinj
    _ = (d + 1) ^ Fintype.card n := by simp
    _ ≤ (d + 1) ^ g := Nat.pow_le_pow_right (by omega) hn

private theorem mvpoly_poly_ne_zero_of_finset_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) {E K n : Type} [Field E]
    [CharZero E] [Field K] [Algebra E K] [Fintype n] (ζ : n → K) (T : Finset n) {g d : ℕ}
    (hn : Fintype.card n ≤ g) (hind : AlgebraicIndependent E fun t : T => ζ t)
    (hsize : ∀ l, aux_sym_9536 g (fun t : T => ζ t) (ζ l)) (P : MvPolynomial n E) (hd : P.totalDegree ≤ d)
    [CharZero K] :
    ∃ (W : Polynomial (MvPolynomial (P.support ⊕ T) ℚ)) (L : MvPolynomial T ℤ), W.Monic ∧
      (∀ k, (W.coeff k).totalDegree ≤ G^[5] (g + d + 1)) ∧ aeval (fun t : T => ζ t) L ≠ 0 ∧
      W.eval₂ (eval₂Hom ((C : K →+* MvPolynomial P.support K).comp (algebraMap ℚ K))
          (Sum.elim X fun t : T => C (ζ t)))
        (C (aeval (fun t : T => ζ t) L) *
          ∑ s : P.support, X s * C (aeval ζ (monomial (s : n →₀ ℕ) (1 : E)))) = 0 := by
  classical
  set b := g + d + 1
  have hgb : g ≤ b := by omega
  have h_step_36468 : AlgebraicIndependent ℚ fun t : T => ζ t := hind.restrictScalars (algebraMap ℚ E).injective
  have h_step_33863 : AlgebraicIndependent ℤ fun t : T => ζ t := hind.restrictScalars (algebraMap ℤ E).injective_int
  have hrel : ∀ l, ∃ R : MvPolynomial (Option T) ℤ, R ≠ 0 ∧ aux_sym_388 g R ∧
      aeval (fun o : Option T => o.elim (ζ l) fun t : T => ζ t) R = 0 := hsize
  choose R h_step_12408 hRb h_step_33415 using hrel
  set c : n → MvPolynomial T ℤ := fun l => (optionEquivLeft ℤ T (R l)).leadingCoeff with hc
  have hc0 : ∀ l, aeval (fun t : T => ζ t) (c l) ≠ 0 := by
    intro l h
    have aux_sym_8036 : c l ≠ 0 := by
      simp only [hc, ne_eq, Polynomial.leadingCoeff_eq_zero]
      exact fun h => h_step_12408 l ((optionEquivLeft ℤ T).injective (h.trans (map_zero _).symm))
    exact aux_sym_8036 ((injective_iff_map_eq_zero _).1 h_step_33863 _ h)
  have hcb : ∀ l, aux_sym_388 g (c l) := fun l =>
    ((aux_lem_31905 T T g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (R l) (hRb l)).2 _
  set aux_sym_1056 : MvPolynomial T ℤ := (∏ l, c l) ^ d with h_step_51729
  have h_step_2041 : aeval (fun t : T => ζ t) aux_sym_1056 ≠ 0 := by
    simp only [h_step_51729, map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hc0 l)
  let A := MvPolynomial P.support K
  obtain ⟨K', _, ι, hι⟩ : ∃ (K' : Type) (_ : Field K'), ∃ ι : A →+* K', Function.Injective ι :=
    ⟨FractionRing A, inferInstance, algebraMap A (FractionRing A), IsFractionRing.injective _ _⟩
  haveI : CharZero K' := (RingHom.charZero_iff hι).1 inferInstance
  let y : P.support ⊕ T → K' := Sum.elim (fun s => ι (X s)) fun t => ι (C (ζ t))
  have hy : AlgebraicIndependent ℚ y := by
    have h1 := AlgebraicIndependent.sumElim_comp h_step_36468 (MvPolynomial.algebraicIndependent_X P.support K)
    have key : ∀ p : MvPolynomial (P.support ⊕ T) ℚ,
        aeval y p = ι (aeval (Sum.elim X (algebraMap K A ∘ fun t : T => ζ t)) p) := by
      intro p
      rw [aeval_def, aeval_def, eval₂_comp_left]
      congr 1
      · exact RingHom.ext_rat _ _
      · funext i
        cases i <;> rfl
    show Function.Injective (aeval y)
    intro p q hpq
    exact h1 (hι (by rw [← key, ← key]; exact hpq))
  let aux_sym_8165 : AuxNs1828 := { K := K', τ := P.support ⊕ T, y := y, indep := hy }
  let w : n ⊕ P.support → K' := Sum.elim (fun l => ι (C (ζ l))) fun s => ι (X s)
  have h_step_18168 : 2 ≤ G^[3] b := le_trans (by norm_num) ((hG.aux_le_lem_4309 b).trans (hG.aux_sym_3857 (by norm_num) le_rfl))
  have hw : ∀ i, aux_sym_9536 (G^[3] b) aux_sym_8165.y (w i) := by
    rintro (l | s)
    · exact aux_sym_10705 (hgb.trans (hG.aux_sym_582 3 b))
        (aux_lem_27106 (ι.comp C) Sum.inr Sum.inr_injective (fun _ => rfl) (hsize l))
    · exact aux_sym_10705 h_step_18168 (aux_lem_13324 y (Sum.inl s))
  set xA : A := C (aeval (fun t : T => ζ t) aux_sym_1056) *
    ∑ s : P.support, X s * C (aeval ζ (monomial (s : n →₀ ℕ) (1 : E)))
    with hxA
  let a : MvPolynomial (n ⊕ P.support) ℤ := rename (fun t : T => (Sum.inl t.1 : n ⊕ P.support)) aux_sym_1056 *
    ∑ s : P.support, X (Sum.inr s) * rename Sum.inl (monomial (s : n →₀ ℕ) (1 : ℤ))
  have haw : aeval w a = ι xA := by
    have e1 : aeval w (rename (fun t : T => (Sum.inl t.1 : n ⊕ P.support)) aux_sym_1056) =
        ι (C (aeval (fun t : T => ζ t) aux_sym_1056)) := by
      rw [aeval_rename]
      exact aeval_eq_of_mvpoly_ring_hom_lem_21 (ι.comp C) (fun t : T => ζ t) aux_sym_1056
    have e2 : ∀ s : P.support, aeval w (X (Sum.inr s) * rename Sum.inl (monomial (s : n →₀ ℕ) (1 : ℤ))) =
        ι (X s * C (aeval ζ (monomial (s : n →₀ ℕ) (1 : E)))) := by
      intro s
      rw [map_mul, aeval_X, aeval_rename, map_mul]
      congr 1
      rw [show w ∘ Sum.inl = (ι.comp C) ∘ ζ from rfl, aeval_eq_of_mvpoly_ring_hom_lem_21]
      simp [aeval_monomial]
    simp only [a, hxA, map_mul, map_sum, e1, e2]
  have hS := aux_le_lem_8643 P hn hd
  have hab : aux_sym_388 (G^[3] b) a := by
    have aux_sym_8200 := ((aux_lem_31905 T n g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ c fun l _ => hcb l).2
    have aux_sym_5406 := (aux_lem_31905 T T (Finset.univ.card * g) 0 (∏ l, c l) 0).2.2.2.2.2.2.2.1 aux_sym_8200 d
    have h_step_55918 := of_mvpoly_lem_131 aux_sym_5406 fun t : T => (Sum.inl t.1 : n ⊕ P.support)
    have h_step_12338 : ∀ s : P.support, aux_sym_388 (1 + d)
        (X (Sum.inr s) * rename Sum.inl (monomial (s : n →₀ ℕ) (1 : ℤ)) :
          MvPolynomial (n ⊕ P.support) ℤ) := by
      intro s
      have hm : aux_sym_388 d (monomial (s : n →₀ ℕ) (1 : ℤ)) :=
        ⟨by rw [totalDegree_monomial _ one_ne_zero]; exact (le_totalDegree s.2).trans hd,
          by simp [support_monomial, Nat.one_le_two_pow]⟩
      exact (aux_lem_31905 (n ⊕ P.support) n 1 d _ _).2.2.2.2.2.2.1
        ((aux_lem_31905 (n ⊕ P.support) n 1 1 0 0).2.2.1 _) (of_mvpoly_lem_131 hm Sum.inl)
    have hsum := ((aux_lem_31905 (n ⊕ P.support) P.support (1 + d) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _
      fun s _ => h_step_12338 s).1
    have hmul := (aux_lem_31905 (n ⊕ P.support) n _ _ _ _).2.2.2.2.2.2.1 h_step_55918 hsum
    refine of_mvpoly_lem_82 ?_ hmul
    simp only [Finset.card_univ]
    have h1 : Fintype.card n * g ≤ G^[1] b := hG.aux_sym_351 (i := 0) (hn.trans hgb) hgb
    have h2 : d * (Fintype.card n * g) ≤ G^[2] b := hG.aux_sym_351 (hG.up (i := 0) (by omega : d ≤ b) (by norm_num)) h1
    have h3 : Fintype.card P.support ≤ G^[1] b := hS.trans (hG.aux_sym_32 (i := 0) (by omega : d + 1 ≤ b) hgb)
    have h4 : 1 + d + Fintype.card P.support ≤ G^[2] b :=
      hG.aux_sym_266 (hG.up (i := 0) (by omega : 1 + d ≤ b) (by norm_num)) h3
    exact hG.aux_sym_266 h2 h4
  have hq : AuxNs6360 (G^[3] b) w (ι xA) :=
    ⟨a, 1, hab, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp [haw]⟩
  have hx := (hL.2.1 aux_sym_8165 (G^[3] b) (n ⊕ P.support)).1 w (ι xA) hw hq
  rw [← Function.iterate_succ_apply' G 3 b] at hx
  let c₀ : Empty → K' := fun i => i.elim
  have hcard : Fintype.card (P.support ⊕ T) ≤ G^[4] b := by
    rw [Fintype.card_sum]
    have hT : Fintype.card T ≤ G^[1] b :=
      ((Fintype.card_subtype_le _).trans (hn.trans hgb)).trans (hG.aux_sym_582 1 b)
    exact hG.up (hG.aux_sym_266 (hS.trans (hG.aux_sym_32 (i := 0) (by omega : d + 1 ≤ b) hgb)) hT) (by norm_num)
  have aux_sym_9871 : aux_sym_8165.AuxStruct302 (G^[4] b) y :=
    ⟨hcard, hcard, fun i => aux_sym_10705 (h_step_18168.trans (hG.aux_sym_3857 (by norm_num) le_rfl)) (aux_lem_13324 y i)⟩
  have h_step_14967 : aux_sym_8165.AuxStruct302 (G^[4] b) c₀ := ⟨hcard, by simp, fun i => i.elim⟩
  have hint : IsIntegral (Algebra.adjoin (gen c₀) (Set.range y)) (ι xA) := by
    set aux_sym_5292 := Algebra.adjoin (gen c₀) (Set.range y)
    let θ : MvPolynomial T ℤ →+* aux_sym_5292 :=
      eval₂Hom (Int.castRingHom aux_sym_5292) fun t => ⟨y (Sum.inr t), Algebra.subset_adjoin ⟨_, rfl⟩⟩
    have hθ : ∀ p, ((θ p : aux_sym_5292) : K') = ι (C (aeval (fun t : T => ζ t) p)) := by
      intro p
      have e : (aux_sym_5292.val.toRingHom.comp θ) = (ι.comp C).comp (aeval fun t : T => ζ t).toRingHom :=
        MvPolynomial.ringHom_ext (fun r => by simp [θ]) fun t => by simp [θ, y]
      exact RingHom.congr_fun e p
    have hζ : ∀ l, IsIntegral aux_sym_5292 ((θ (c l) : K') * ι (C (ζ l))) := by
      intro l
      have aux_sym_8036 : θ (c l) ≠ 0 := fun h => hc0 l (C_injective P.support K (hι
        (show ι (C (aeval (fun t : T => ζ t) (c l))) = ι (C 0) by rw [← hθ, h]; simp)))
      have aux_sym_398 : ((optionEquivLeft ℤ T (R l)).map θ).eval₂ (algebraMap aux_sym_5292 K') (ι (C (ζ l))) = 0 := by
        rw [Polynomial.eval₂_map]
        have e : (algebraMap aux_sym_5292 K').comp θ = (ι.comp C).comp (aeval fun t : T => ζ t).toRingHom :=
          RingHom.ext hθ
        rw [e, show ι (C (ζ l)) = (ι.comp C) (ζ l) from rfl, ← Polynomial.hom_eval₂, ← aeval_eval_of_mvpoly_lem_13,
          h_step_33415 l, map_zero]
      have h := (algebraMap aux_sym_5292 K').isIntegralElem_leadingCoeff_mul _ _ aux_sym_398
      rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero θ (p := optionEquivLeft ℤ T (R l)) aux_sym_8036] at h
      exact h
    have hℓ : ∀ l, IsIntegral aux_sym_5292 ((∏ l', (θ (c l') : K')) * ι (C (ζ l))) := by
      intro l
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm (θ (c l) : K'), mul_assoc]
      exact (IsIntegral.prod _ fun l' _ => isIntegral_algebraMap (R := aux_sym_5292) (x := θ (c l'))).mul (hζ l)
    have h_step_44455 : ι xA = ∑ s : P.support, ι (X s) *
        ((∏ l, (θ (c l) : K')) ^ (d - (s : n →₀ ℕ).sum fun _ e => e) *
        ∏ l ∈ (s : n →₀ ℕ).support, ((∏ l', (θ (c l') : K')) * ι (C (ζ l))) ^ (s : n →₀ ℕ) l) := by
      have h_step_48013 : ι (C (aeval (fun t : T => ζ t) aux_sym_1056)) = (∏ l, (θ (c l) : K')) ^ d := by
        simp only [h_step_51729, map_pow, map_prod, hθ]
      rw [hxA, map_mul, h_step_48013, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, mul_left_comm]
      congr 1
      have hs : ((s : n →₀ ℕ).sum fun _ e => e) ≤ d := (le_totalDegree s.2).trans hd
      rw [Finset.prod_congr rfl fun l _ => mul_pow _ _ _, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← mul_assoc, ← pow_add]
      have hs' : d - ((s : n →₀ ℕ).sum fun _ e => e) +
          ∑ l ∈ (s : n →₀ ℕ).support, (s : n →₀ ℕ) l = d := by
        rw [show (∑ l ∈ (s : n →₀ ℕ).support, (s : n →₀ ℕ) l) = (s : n →₀ ℕ).sum fun _ e => e
          from rfl]
        omega
      rw [hs']
      congr 1
      simp [aeval_monomial, Finsupp.prod, map_prod]
    rw [h_step_44455]
    refine IsIntegral.sum _ fun s _ => ?_
    refine (isIntegral_algebraMap (R := aux_sym_5292)
      (x := (⟨ι (X s), Algebra.subset_adjoin ⟨Sum.inl s, rfl⟩⟩ : aux_sym_5292))).mul ?_
    exact ((IsIntegral.prod _ fun l _ => isIntegral_algebraMap (R := aux_sym_5292) (x := θ (c l))).pow _).mul
      (IsIntegral.prod _ fun l _ => (hℓ l).pow _)
  obtain ⟨W₀, h_step_12335, -, h_step_31691, h_step_48887⟩ :=
    hL.2.2.2.2.2.2.2.2.2.2.1 aux_sym_8165 (G^[4] b) Empty (P.support ⊕ T) c₀ y (ι xA) h_step_14967 aux_sym_9871 hx hint
  have hbot : gen c₀ ≤ ⊥ := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, _⟩; exact i.elim)
  let ρ : gen c₀ →+* ℚ :=
    (IntermediateField.botEquiv ℚ K').toRingHom.comp (IntermediateField.inclusion hbot).toRingHom
  have hρ : ∀ r : gen c₀, (r : K') = algebraMap ℚ K' (ρ r) := by
    intro r
    have e := (IntermediateField.botEquiv ℚ K').symm_apply_apply (IntermediateField.inclusion hbot r)
    rw [IntermediateField.botEquiv_symm] at e
    have e' := congrArg (fun z : (⊥ : IntermediateField ℚ K') => (z : K')) e
    simpa [ρ] using e'.symm
  refine ⟨W₀.map (MvPolynomial.map ρ), aux_sym_1056, h_step_12335.map _, fun k => ?_, h_step_2041, ?_⟩
  · have aux_sym_5060 : (MvPolynomial.map ρ : MvPolynomial (P.support ⊕ T) (gen c₀) →+* _) =
        eval₂Hom (C.comp ρ) X := MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp
    rw [Polynomial.coeff_map, aux_sym_5060]
    have h5 : G (G^[4] b) = G^[5] b := (Function.iterate_succ_apply' G 4 b).symm
    exact (mvpoly_eval_le_lem_2 (C.comp ρ) (fun r => by simp) X (fun i => by simp) _).trans
      (h5 ▸ (h_step_31691 k).1)
  · apply hι
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    convert h_step_48887 using 2
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp only [RingHom.comp_apply, MvPolynomial.map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_C]
      rw [IntermediateField.algebraMap_apply, hρ r]
      exact RingHom.congr_fun (RingHom.ext_rat ((ι.comp C).comp (algebraMap ℚ K)) (algebraMap ℚ K')) (ρ r)
    · cases i <;> simp [y, aux_sym_8165]

theorem mvpoly_aeval_ne_zero_of_finset_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) {E K n : Type} [Field E] [CharZero E]
    [Field K] [Algebra E K] [Fintype n] (ζ : n → K) (T : Finset n) {g d : ℕ} (hn : Fintype.card n ≤ g)
    (hind : AlgebraicIndependent E fun t : T => ζ t) (hsize : ∀ l, aux_sym_9536 g (fun t : T => ζ t) (ζ l))
    (P : MvPolynomial n E) (hd : P.totalDegree ≤ d) (hP : aeval ζ P ≠ 0) :
    ∃ H : MvPolynomial T E, H ≠ 0 ∧ H.totalDegree ≤ G^[20] (g + d + 1) ∧
      ∀ (L : Type) [Field L] [Algebra E L] (y : n → L), AuxNs2546 E ζ y →
        aeval (fun t : T => y t) H ≠ 0 → aeval y P ≠ 0 := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  obtain ⟨W, L, hW, h_step_16, h_step_14704, hWx⟩ := mvpoly_poly_ne_zero_of_finset_lem hG hL ζ T hn hind hsize P hd
  let φ : MvPolynomial (P.support ⊕ T) ℚ →+* MvPolynomial T E :=
    eval₂Hom ((C : E →+* MvPolynomial T E).comp (algebraMap ℚ E)) (Sum.elim (fun s => C (P.coeff s)) X)
  let L₁ : MvPolynomial T E := MvPolynomial.map (algebraMap ℤ E) L
  have hL₁ : aeval (fun t : T => ζ t) L₁ = aeval (fun t : T => ζ t) L := aeval_map_algebraMap E _ L
  refine ⟨(W.map φ).trailingCoeff, mt Polynomial.trailingCoeff_eq_zero.1 (hW.map φ).ne_zero, ?_, ?_⟩
  · rw [Polynomial.trailingCoeff, Polynomial.coeff_map]
    refine (mvpoly_eval_le_lem_2 _ (fun r => by simp) _ (by rintro (_ | _) <;> simp) _).trans ?_
    exact (h_step_16 _).trans (hG.aux_sym_3857 (by norm_num) le_rfl)
  · intro L' _ _ y hy hH
    refine aeval_ne_zero_of_mvpoly_poly_lem ζ T P L₁ (W.map φ) ?_ (by rw [hL₁]; exact mul_ne_zero h_step_14704 hP) L' y hy hH
    let ev : MvPolynomial P.support K →+* K := (aeval fun s : P.support => algebraMap E K (P.coeff s)).toRingHom
    have aux_sym_398 := congrArg ev hWx
    rw [map_zero, Polynomial.hom_eval₂] at aux_sym_398
    have hcomp : ev.comp (eval₂Hom ((C : K →+* MvPolynomial P.support K).comp (algebraMap ℚ K))
        (Sum.elim X fun t : T => C (ζ t))) = (aeval fun t : T => ζ t).toRingHom.comp φ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [ev, φ]
      · cases i <;> simp [ev, φ]
    have aux_sym_1515 : ev (C (aeval (fun t : T => ζ t) L) *
        ∑ s : P.support, X s * C (aeval ζ (monomial (s : n →₀ ℕ) (1 : E)))) =
          aeval (fun t : T => ζ t) L₁ * aeval ζ P := by
      simp only [ev, hL₁, map_mul, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_X]
      congr 1
      conv_rhs => rw [P.as_sum, map_sum, ← Finset.sum_coe_sort P.support]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [aeval_monomial, mul_comm]
    rw [Polynomial.eval₂_map, ← hcomp, ← aux_sym_1515]
    exact aux_sym_398

end AuxNs3019.AuxNs3294.AuxNs1488
