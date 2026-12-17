import Proofs.NumberField.NumberFieldPlaceValuation20
import Proofs.NumberField.NumberFieldPolyFinrank30

noncomputable section

namespace aux_sym_5167.AuxNs2095

open NumberField IsDedekindDomain Height Module aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

namespace AuxNs3472

open Polynomial

attribute [local simp] _root_.map_ofNat

variable {K : Type} [Field K]

lemma aux_eq_lem_989 {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (u : Fin 4 → R) : φ (auxDef_523 u) = auxDef_523 (fun i => φ (u i)) := by
  simp [auxDef_523, aux_sym_3862, _root_.map_ofNat]

variable (K) in
def aux_sym_1860 : MvPolynomial (Fin 3) K :=
  auxDef_523 ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
    -(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)]

lemma mvpoly_aeval_eq_lem_6 {R : Type} [CommRing R] [Algebra K R] (v : Fin 3 → R) :
    MvPolynomial.aeval v (aux_sym_1860 K) = auxDef_523 ![v 0, v 1, v 2, -(v 0 + v 1 + v 2)] := by
  rw [aux_sym_1860, aux_eq_lem_989]
  congr 1
  ext i
  fin_cases i <;> simp

lemma mvpoly_eval_eq_lem_6 (v : Fin 3 → K) :
    MvPolynomial.eval v (aux_sym_1860 K) = auxDef_523 ![v 0, v 1, v 2, -(v 0 + v 1 + v 2)] := by
  rw [← MvPolynomial.coe_aeval_eq_eval]
  exact mvpoly_aeval_eq_lem_6 v

lemma of_mvpoly_lem_246 {m p t : MvPolynomial (Fin 3) K} (hm : m.IsHomogeneous 2)
    (hp : p.IsHomogeneous 2) (ht : t.IsHomogeneous 2) : (aux_sym_3862 m p t).IsHomogeneous 8 := by
  have hc : ∀ c : K, (MvPolynomial.C c : MvPolynomial (Fin 3) K).IsHomogeneous 0 :=
    fun c => MvPolynomial.isHomogeneous_C _ _
  have e : aux_sym_3862 m p t = m ^ 4 - p * t * (MvPolynomial.C 5248 * m ^ 2 +
      MvPolynomial.C 81920 * m * (p + t) + MvPolynomial.C 262144 * (p ^ 2 + t ^ 2) +
      MvPolynomial.C 192512 * p * t) := by
    simp only [aux_sym_3862, _root_.map_ofNat]
  rw [e]
  exact (hm.pow 4).sub ((hp.mul ht).mul (((((hc _).mul (hm.pow 2)).add
    (((hc _).mul hm).mul (hp.add ht))).add ((hc _).mul ((hp.pow 2).add (ht.pow 2)))).add
    (((hc _).mul hp).mul ht)))

lemma aux_lem_7533 : (aux_sym_1860 K).IsHomogeneous 8 := by
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 3) K).IsHomogeneous 1 :=
    fun i => MvPolynomial.isHomogeneous_X _ _
  have hs : (-(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) :
      MvPolynomial (Fin 3) K).IsHomogeneous 1 := (((hX 0).add (hX 1)).add (hX 2)).neg
  have h4 : (MvPolynomial.C 4 : MvPolynomial (Fin 3) K).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have e : (4 : MvPolynomial (Fin 3) K) = MvPolynomial.C 4 :=
    (_root_.map_ofNat MvPolynomial.C 4).symm
  unfold aux_sym_1860 auxDef_523
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, e]
  exact of_mvpoly_lem_246 ((((hX 0).sub (hX 1)).pow 2).sub (h4.mul ((hX 2).mul hs)))
    ((hX 0).mul (hX 1)) ((hX 2).mul hs)

lemma mvpoly_poly_le_lem_12 (f : MvPolynomial (Fin 3) K) (w : Fin 3 → K[X])
    (hw : ∀ i, (w i).natDegree ≤ 1) : (MvPolynomial.aeval w f).natDegree ≤ f.totalDegree := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine natDegree_mul_le.trans ?_
  rw [Polynomial.algebraMap_eq, natDegree_C, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (w i ^ d i).natDegree ≤ ∑ i, d i :=
        Finset.sum_le_sum fun i _ => natDegree_pow_le.trans
          ((Nat.mul_le_mul_left _ (hw i)).trans (by simp))
    _ = d.sum (fun _ e => e) := (Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)).symm
    _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hd

lemma aeval_eq_of_ring_hom_lem {A R : Type} [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    (ψ : A →+* R) (hψ : ∀ c, ψ (algebraMap K A c) = algebraMap K R c) (w : Fin 3 → A)
    (f : MvPolynomial (Fin 3) K) :
    ψ (MvPolynomial.aeval w f) = MvPolynomial.aeval (fun i => ψ (w i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [hψ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma aux_lem_31775 {p q a b : K[X]} {n : K} (hn : n ≠ 0) (h : a * p + b * q = C n) :
    IsCoprime p q :=
  ⟨C n⁻¹ * a, C n⁻¹ * b, by
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ hn, C_1]⟩

lemma aux_sym_5767 [CharZero K] : Squarefree (X ^ 3 + X + 2 : K[X]) := by
  apply Polynomial.Separable.squarefree
  have hd : derivative (X ^ 3 + X + 2 : K[X]) = 3 * X ^ 2 + 1 := by
    simp [_root_.map_ofNat]
    norm_num
  show IsCoprime _ _
  rw [hd]
  exact aux_lem_31775 (a := 27 - 9 * X) (b := 3 * X ^ 2 - 9 * X + 2) (n := 56) (by norm_num)
    (by simp only [map_ofNat]; ring)

def aux_sym_2167 {R : Type} [CommRing R] (x y : R) : Fin 3 → R :=
  ![(x ^ 2 + 3 - 2 * y) ^ 2, (x ^ 2 + 3 + 2 * y) ^ 2, -2 * (x + 1) ^ 4]

lemma eq_of_ring_hom_lem_147 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x y : R) (i : Fin 3) :
    φ (aux_sym_2167 x y i) = aux_sym_2167 (φ x) (φ y) i := by
  fin_cases i <;> simp [aux_sym_2167, _root_.map_ofNat]

def ev {R : Type} [CommRing R] [Algebra K R] (x y : R) : K[X][X] →+* R :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap K R) x) y

lemma aux_lem_6943 {R : Type} [CommRing R] [Algebra K R] (x y : R) (c : K) :
    ev x y (algebraMap K K[X][X] c) = algebraMap K R c := by
  simp [ev, Polynomial.algebraMap_apply]

variable (K) in
def polyDef_119 : K[X][X] := X ^ 2 - C (X ^ 3 + X + 2)

lemma poly_eq_lem_132 : (polyDef_119 K).natDegree = 2 := natDegree_X_pow_sub_C

lemma aux_sym_4299 (F : K[X][X]) {R : Type} [CommRing R] [Algebra K R] (x y : R)
    (hxy : y ^ 2 = x ^ 3 + x + 2) :
    ev x y F = ((F %ₘ polyDef_119 K).coeff 1).eval₂ (algebraMap K R) x * y +
      ((F %ₘ polyDef_119 K).coeff 0).eval₂ (algebraMap K R) x := by
  have hD : (polyDef_119 K).Monic := monic_X_pow_sub_C _ two_ne_zero
  have aux_sym_8921 : (F %ₘ polyDef_119 K).natDegree ≤ 1 := by
    have h1 : polyDef_119 K ≠ 1 := by
      intro h
      have := congrArg natDegree h
      rw [poly_eq_lem_132, natDegree_one] at this
      exact two_ne_zero this
    have := natDegree_modByMonic_lt F hD h1
    rw [poly_eq_lem_132] at this
    omega
  have hz : ev x y (polyDef_119 K) = 0 := by
    have h1 : ev x y (C (X ^ 3 + X + 2 : K[X])) = x ^ 3 + x + 2 := by
      rw [ev, coe_eval₂RingHom, eval₂_C]
      simp
    have h2 : ev x y (X : K[X][X]) = y := by simp [ev]
    rw [polyDef_119, map_sub, map_pow, h1, h2, hxy, sub_self]
  conv_lhs => rw [← modByMonic_add_div F (polyDef_119 K)]
  rw [map_add, map_mul, hz, zero_mul, add_zero]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one aux_sym_8921]
  simp [ev]

lemma eq_zero_of_intermediate_field_poly_lem {L : Type} [Field L] [Algebra K L] {t y : L} (ht : Transcendental K t)
    (hadj : IntermediateField.adjoin K {t, y} = ⊤)
    (hfin : Module.finrank (IntermediateField.adjoin K {t}) L = 2) (a b : K[X])
    (h : b.eval₂ (algebraMap K L) t * y + a.eval₂ (algebraMap K L) t = 0) :
    a = 0 ∧ b = 0 := by
  have hmem : ∀ p : K[X], p.eval₂ (algebraMap K L) t ∈ IntermediateField.adjoin K {t} := by
    intro p
    rw [← aeval_def]
    exact IntermediateField.algebra_adjoin_le_adjoin K _ (aeval_mem_adjoin_singleton K t)
  by_cases hb : b = 0
  · subst hb
    refine ⟨?_, rfl⟩
    by_contra ha
    simp only [eval₂_zero, zero_mul, zero_add] at h
    exact ht ⟨a, ha, by rw [aeval_def]; exact h⟩
  · exfalso
    have hbt : b.eval₂ (algebraMap K L) t ≠ 0 :=
      fun h0 => ht ⟨b, hb, by rw [aeval_def]; exact h0⟩
    have hy : y = -(a.eval₂ (algebraMap K L) t) / b.eval₂ (algebraMap K L) t := by
      field_simp
      linear_combination h
    have h_step_2992 : y ∈ IntermediateField.adjoin K {t} := by
      rw [hy]
      exact div_mem (neg_mem (hmem a)) (hmem b)
    have htop : IntermediateField.adjoin K {t} = ⊤ := by
      rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
      intro z hz
      rcases hz with rfl | rfl
      · exact IntermediateField.mem_adjoin_simple_self K z
      · exact h_step_2992
    rw [IntermediateField.finrank_eq_one_iff_eq_top.2 htop] at hfin
    norm_num at hfin

lemma aux_eq_zero_lem_617 (h_step_6471 : AuxNs3403) {L : Type} [Field L] [CharZero L] (P : L × L)
    (hP : P ∈ aux_sym_7777 L) : auxDef_523 (aux_sym_187 P) = 0 := by
  let φ := algebraMap L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap φ.injective
  have hm : (φ P.1, φ P.2) ∈ aux_sym_7777 (AlgebraicClosure L) := by
    have h : P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 := hP
    show φ P.2 ^ 2 = φ P.1 ^ 3 + φ P.1 + 2
    rw [← map_pow, h]
    simp
  have h := ((h_step_6471 (AlgebraicClosure L) (aux_sym_187 (φ P.1, φ P.2))).2
    ⟨1, Or.inr ⟨_, hm, (one_smul _ _).symm⟩⟩).2
  have e : aux_sym_187 (φ P.1, φ P.2) = fun i => φ (aux_sym_187 P i) := by
    ext i
    fin_cases i <;> simp [aux_sym_187]
  rw [e, ← aux_eq_lem_989] at h
  exact (map_eq_zero_iff φ φ.injective).1 h

lemma aux_sym_9742 (h_step_6471 : AuxNs3403) (h_step_37631 : aux_sym_280) [CharZero K] [IsAlgClosed K]
    {f g : MvPolynomial (Fin 3) K} (hfg : aux_sym_1860 K = f * g) :
    (∀ P ∈ aux_sym_7777 K, MvPolynomial.eval (aux_sym_2167 P.1 P.2) f = 0) ∨
      (∀ P ∈ aux_sym_7777 K, MvPolynomial.eval (aux_sym_2167 P.1 P.2) g = 0) := by
  have aux_sym_8921 : 0 < (X ^ 3 + X + 2 : K[X]).natDegree := by
    have : (X ^ 3 + X + 2 : K[X]).natDegree = 3 := by compute_degree!
    omega
  obtain ⟨L, _, _, t, y, -, hd⟩ := h_step_37631 K (X ^ 3 + X + 2) aux_sym_5767 aux_sym_8921
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hy : y ^ 2 = t ^ 3 + t + 2 := by
    rw [hd.2.2.1]
    simp
  have h_step_46450 : MvPolynomial.aeval (aux_sym_2167 t y) (aux_sym_1860 K) = 0 := by
    rw [mvpoly_aeval_eq_lem_6]
    have h := aux_eq_zero_lem_617 h_step_6471 (t, y) hy
    convert h using 2
    ext i
    fin_cases i
    · simp [aux_sym_2167, aux_sym_187]
    · simp [aux_sym_2167, aux_sym_187]
    · simp [aux_sym_2167, aux_sym_187]
    · simp only [aux_sym_2167, aux_sym_187]
      simp
      linear_combination (-8) * hy
  rw [hfg, map_mul, mul_eq_zero] at h_step_46450
  have key : ∀ h : MvPolynomial (Fin 3) K, MvPolynomial.aeval (aux_sym_2167 t y) h = 0 →
      ∀ P ∈ aux_sym_7777 K, MvPolynomial.eval (aux_sym_2167 P.1 P.2) h = 0 := by
    intro h hh P hP
    have e1 : ∀ {R : Type} [CommRing R] [Algebra K R] (x z : R),
        ev x z (MvPolynomial.aeval (aux_sym_2167 (C X : K[X][X]) X) h) = MvPolynomial.aeval (aux_sym_2167 x z) h := by
      intro R _ _ x z
      rw [aeval_eq_of_ring_hom_lem (ev x z) (aux_lem_6943 x z)]
      have e2 : (fun i => ev x z (aux_sym_2167 (C X : K[X][X]) X i)) = aux_sym_2167 x z := by
        funext i
        rw [eq_of_ring_hom_lem_147]
        simp [ev]
      rw [e2]
    have hg := aux_sym_4299 (MvPolynomial.aeval (aux_sym_2167 (C X : K[X][X]) X) h) t y hy
    rw [e1, hh] at hg
    obtain ⟨ha, hb⟩ := eq_zero_of_intermediate_field_poly_lem hd.1 hd.2.1 hd.2.2.2 _ _ hg.symm
    have hP' : P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 := hP
    have := aux_sym_4299 (MvPolynomial.aeval (aux_sym_2167 (C X : K[X][X]) X) h) P.1 P.2 hP'
    rw [e1, ha, hb] at this
    simpa [MvPolynomial.coe_aeval_eq_eval] using this
  rcases h_step_46450 with h | h
  exacts [Or.inl (key f h), Or.inr (key g h)]

variable (K) in
def polyDef_20 : K[X] := (X ^ 4 - 80 * X ^ 3 + 2144 * X ^ 2 - 21760 * X + 1679616) *
  (X ^ 4 - 80 * X ^ 3 + 20064 * X ^ 2 - 738560 * X + 256)

lemma eval_eq_lem_25 (s : K) : auxDef_523 ![s, 40 - s, -8, -32] = 256 * (polyDef_20 K).eval s := by
  simp [auxDef_523, aux_sym_3862, polyDef_20]
  ring

lemma poly_eq_lem_58 : (polyDef_20 K).natDegree = 8 := by
  unfold polyDef_20
  compute_degree!

lemma aux_lem_3854 [CharZero K] : (polyDef_20 K).Separable := by
  have hd : derivative (polyDef_20 K) = 8 * X ^ 7 - 1120 * X ^ 6 + 171648 * X ^ 5 -
      12684800 * X ^ 4 + 422090752 * X ^ 3 - 6463365120 * X ^ 2 + 99542859776 * X -
      1240502763520 := by
    simp [polyDef_20]
    ring
  show IsCoprime _ _
  rw [hd]
  exact aux_lem_31775 (n := 59119635105892898007574118400) (by norm_num)
    (a := -568648 * X ^ 6 + 68237760 * X ^ 5 - 11193608064 * X ^ 4 + 713521285120 * X ^ 3 -
      22030436775936 * X ^ 2 + 339515220541440 * X - 7121789538304000)
    (b := 71081 * X ^ 7 - 9951340 * X ^ 6 + 1879139920 * X ^ 5 - 148108632000 * X ^ 4 +
      5609580972800 * X ^ 3 - 112338762368000 * X ^ 2 + 3297458159251456 * X -
      47660270564229120)
    (by simp only [polyDef_20, map_ofNat]; ring)

lemma aux_le_lem_201 (h_step_6471 : AuxNs3403) [CharZero K] [IsAlgClosed K] {f g : MvPolynomial (Fin 3) K}
    (hfg : aux_sym_1860 K = f * g) (hf : ∀ P ∈ aux_sym_7777 K, MvPolynomial.eval (aux_sym_2167 P.1 P.2) f = 0) :
    8 ≤ f.totalDegree := by
  let w : Fin 3 → K[X] := ![X, 40 - X, -8]
  have hw : ∀ i, (w i).natDegree ≤ 1 := by
    intro i
    fin_cases i
    · simp [w]
    · show (40 - X : K[X]).natDegree ≤ 1
      compute_degree!
    · simp [w]
  have aux_sym_398 : ∀ (s : K) (p : MvPolynomial (Fin 3) K),
      (MvPolynomial.aeval w p).eval s = MvPolynomial.eval ![s, 40 - s, -8] p := by
    intro s p
    have := aeval_eq_of_ring_hom_lem (Polynomial.evalRingHom s) (by simp) w p
    rw [coe_evalRingHom] at this
    rw [this, ← MvPolynomial.coe_aeval_eq_eval]
    have e2 : (fun i => (w i).eval s) = ![s, 40 - s, -8] := by
      funext i
      fin_cases i <;> simp [w]
    rw [e2]
    rfl
  have hO : ∀ s : K, MvPolynomial.eval ![s, 40 - s, -8] (aux_sym_1860 K) = 256 * (polyDef_20 K).eval s := by
    intro s
    rw [mvpoly_eval_eq_lem_6, ← eval_eq_lem_25]
    congr 1
    ext i
    fin_cases i <;> simp
    ring
  have aux_sym_8036 : polyDef_20 K ≠ 0 := by
    intro h
    have := poly_eq_lem_58 (K := K)
    rw [h, natDegree_zero] at this
    exact absurd this (by norm_num)
  have hcard : (polyDef_20 K).roots.card = 8 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, poly_eq_lem_58]
  by_contra hlt
  push Not at hlt
  have aux_sym_6075 : (MvPolynomial.aeval w f).natDegree ≤ 7 :=
    (mvpoly_poly_le_lem_12 f w hw).trans (by omega)
  by_cases h0 : MvPolynomial.aeval w f = 0
  · have := hO 0
    rw [← aux_sym_398, hfg, map_mul, h0, zero_mul, eval_zero] at this
    norm_num [polyDef_20] at this
  · have hsub : (polyDef_20 K).roots ≤ (MvPolynomial.aeval w f).roots := by
      rw [Multiset.le_iff_subset (nodup_roots aux_lem_3854)]
      intro s hs
      rw [mem_roots aux_sym_8036, IsRoot.def] at hs
      rw [mem_roots h0, IsRoot.def, aux_sym_398]
      have hu : ∑ i, (![s, 40 - s, -8, -32] : Fin 4 → K) i = 0 ∧
          auxDef_523 (![s, 40 - s, -8, -32] : Fin 4 → K) = 0 := by
        refine ⟨?_, ?_⟩
        · simp [Fin.sum_univ_four]
          ring
        · rw [eval_eq_lem_25, hs, mul_zero]
      obtain ⟨c, hc | ⟨P, hP, hc⟩⟩ := (h_step_6471 K _).1 hu
      · have := congrFun hc 3
        simp at this
      · have h3 := congrFun hc 3
        simp [aux_sym_187] at h3
        have hc1 : c = 1 := h3
        subst hc1
        have aux_sym_6589 : (![s, 40 - s, -8] : Fin 3 → K) = aux_sym_2167 P.1 P.2 := by
          funext i
          fin_cases i
          · simpa [aux_sym_2167, aux_sym_187] using congrFun hc 0
          · simpa [aux_sym_2167, aux_sym_187] using congrFun hc 1
          · simpa [aux_sym_2167, aux_sym_187] using congrFun hc 2
        rw [aux_sym_6589]
        exact hf P hP
    have := (Multiset.card_le_card hsub).trans (card_roots' _)
    omega

lemma aux_lem_27169 (h_step_6471 : AuxNs3403) (h_step_37631 : aux_sym_280) [CharZero K] [IsAlgClosed K] :
    Irreducible (aux_sym_1860 K) := by
  have aux_sym_8036 : aux_sym_1860 K ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval ![0, 40, -8]) h
    rw [mvpoly_eval_eq_lem_6] at this
    norm_num [auxDef_523, aux_sym_3862] at this
  refine irreducible_iff.2 ⟨fun hu => ?_, fun f g hfg => ?_⟩
  · have := hu.map (MvPolynomial.eval (0 : Fin 3 → K))
    rw [mvpoly_eval_eq_lem_6] at this
    simp [auxDef_523, aux_sym_3862] at this
  · have aux_sym_706 : f ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hfg
      exact aux_sym_8036 hfg
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hfg
      exact aux_sym_8036 hfg
    have h_step_25190 : f.totalDegree + g.totalDegree ≤ 8 := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain aux_sym_706 hg0, ← hfg]
      exact aux_lem_7533.totalDegree_le
    have aux_sym_9398 : ∀ h : MvPolynomial (Fin 3) K, h ≠ 0 → h.totalDegree = 0 → IsUnit h := by
      intro h h0 hd
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd
      rw [hd] at h0 ⊢
      refine (isUnit_iff_ne_zero.2 fun hc => h0 ?_).map MvPolynomial.C
      rw [hc, map_zero]
    rcases aux_sym_9742 h_step_6471 h_step_37631 hfg with h | h
    · have := aux_le_lem_201 h_step_6471 hfg h
      exact Or.inr (aux_sym_9398 g hg0 (by omega))
    · have := aux_le_lem_201 h_step_6471 (hfg.trans (mul_comm f g)) h
      exact Or.inl (aux_sym_9398 f aux_sym_706 (by omega))

lemma sum_eq_zero_lem [CharZero K] : Function.Injective fun j : Fin 3 =>
    {u : Fin 4 → K | ∑ i, u i = 0 ∧ auxDef_523 (u ∘ aux_sym_71 j) = 0} := by
  intro j j' h
  have hmem : (![1, 1, -2, 0] ∘ aux_sym_71 j : Fin 4 → K) ∈
      {u : Fin 4 → K | ∑ i, u i = 0 ∧ auxDef_523 (u ∘ aux_sym_71 j) = 0} := by
    fin_cases j <;>
      simp [aux_sym_71, auxDef_523, aux_sym_3862, Fin.sum_univ_four, Function.comp_def,
        Equiv.swap_apply_def] <;> norm_num
  simp only at h
  rw [h] at hmem
  fin_cases j <;> fin_cases j' <;> first
    | rfl
    | (simp [aux_sym_71, auxDef_523, aux_sym_3862, Fin.sum_univ_four, Function.comp_def,
        Equiv.swap_apply_def] at hmem; norm_num at hmem)

end AuxNs3472

theorem AuxNs3472 : auxDef_717 := by
  intro h_step_6471 h_step_37631 K _ _ _
  exact ⟨AuxNs3472.aux_lem_27169 h_step_6471 h_step_37631, AuxNs3472.sum_eq_zero_lem⟩

end aux_sym_5167.AuxNs2095
