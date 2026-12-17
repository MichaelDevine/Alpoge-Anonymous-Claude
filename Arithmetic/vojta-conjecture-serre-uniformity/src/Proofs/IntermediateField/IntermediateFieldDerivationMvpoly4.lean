module
public import Proofs.Derivation.DerivationMvpolyPoly27
public import Proofs.MvPolynomial.MvpolyFinsetCoeffEq16

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934
open aux_sym_5167.aux_sym_10678.AuxNs6472 (mvpolyCoeffSumDef_18)
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst intermediateFieldMvpolyAlgHomDef)
open Fintype (card)

namespace AuxNs5849

private theorem aux_lem_30828 {σ : Type} {X b b' : ℕ} (hX : 1 ≤ X) (hb : b ≤ b') {P : MvPolynomial σ ℤ}
    (hP : aux_sym_10678.AuxNs6472.aux_sym_270 X b P) : aux_sym_10678.AuxNs6472.aux_sym_270 X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

private theorem of_mvpoly_lem_327 {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {X b : ℕ}
    {P : MvPolynomial σ ℤ} (hP : aux_sym_10678.AuxNs6472.aux_sym_270 X b P) : aux_sym_10678.AuxNs6472.aux_sym_270 X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  have h : mvpolyCoeffSumDef_18 (rename f P) = mvpolyCoeffSumDef_18 P := by
    unfold mvpolyCoeffSumDef_18
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    simp only [coeff_rename_mapDomain f hf]
  rw [h]
  exact hP.2

private theorem aux_lem_12292 {σ : Type} {B b : ℕ} (hB : 1 ≤ B) (hb : 1 ≤ b) (i : σ) :
    aux_sym_10678.AuxNs6472.aux_sym_270 B b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  have h : mvpolyCoeffSumDef_18 (X i : MvPolynomial σ ℤ) = 1 := by
    rw [X, aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.aux_lem_10125]
    rfl
  rw [h]
  exact Nat.one_le_pow _ _ hB

private theorem aux_sym_7553 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem aux_eq_lem_10884 (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]

private theorem aux_lem_20031 {σ K : Type} [CommRing K] {y : σ → K} {f : K} {X L L' : ℕ} (hX : 1 ≤ X) (h : L ≤ L')
    (hf : AuxNs302 X L y f) : AuxNs302 X L' y f := by
  obtain ⟨P, hP, hs, h0⟩ := hf
  exact ⟨P, hP, aux_lem_30828 hX (aux_sym_7553 h) hs, h0⟩

private theorem aux_lem_33228 {σ σ' K : Type} [CommRing K] {y : σ → K} {y' : σ' → K} {g : σ → σ'}
    (hg : Function.Injective g) (hy : ∀ i, y' (g i) = y i) {X L : ℕ} {f : K} (hf : AuxNs302 X L y f) :
    AuxNs302 X L y' f := by
  obtain ⟨P, hP, hs, h0⟩ := hf
  refine ⟨rename (Option.map g) P, fun h => hP (rename_injective _ (Option.map_injective hg)
    (h.trans (map_zero _).symm)), of_mvpoly_lem_327 (Option.map_injective hg) hs, ?_⟩
  have hc : (fun o : Option σ' => o.elim f y') ∘ Option.map g = fun o => o.elim f y := by
    funext o
    cases o <;> simp [hy]
  rw [aeval_rename, hc]
  exact h0


section Simple
variable {σ K : Type} [Field K] (y : σ → K)

private def aux_sym_131 (P : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ P).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

private theorem aeval_eval_eq_of_mvpoly_lem_24 (x : K) (P : MvPolynomial (Option σ) ℤ) :
    (aux_sym_131 y P).eval x = aeval (fun o : Option σ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_131]
  | add p q hp hq => simp_all [aux_sym_131]
  | mul_X p n hp => cases n <;> simp_all [aux_sym_131]

private theorem mvpoly_eq_lem_208 (P : MvPolynomial (Option σ) ℤ) :
    aux_sym_131 y (pderiv none P) = (aux_sym_131 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_131]
  | add p q hp hq => simp_all [aux_sym_131]
  | mul_X p n hp => cases n <;> simp_all [aux_sym_131, Derivation.leibniz] <;> ring

private theorem mvpoly_le_lem_144 {τ : Type} (i : τ) {b : ℕ} {P : MvPolynomial τ ℤ} (hP : P.totalDegree ≤ b)
    (k : ℕ) : ((pderiv i)^[k] P).totalDegree ≤ b ∧ mvpolyCoeffSumDef_18 ((pderiv i)^[k] P) ≤ b ^ k * mvpolyCoeffSumDef_18 P := by
  induction k with
  | zero => exact ⟨hP, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.aux_sym_6705 _ i).trans ih.1,
      (aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.mvpoly_le_lem_128 _ i).trans ?_⟩
    calc _ ≤ b * (b ^ k * mvpolyCoeffSumDef_18 P) := Nat.mul_le_mul ih.1 ih.2
      _ = b ^ (k + 1) * mvpolyCoeffSumDef_18 P := by ring

private theorem aux_le_lem_7569 {X b k : ℕ} (hX : 2 ≤ X) (hk : k < b) : b ^ k * X ^ b ≤ X ^ (b * b) := by
  have hb : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
  calc b ^ k * X ^ b ≤ (X ^ b) ^ (b - 1) * X ^ b :=
        Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hb k).trans
          (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega)))
    _ = X ^ (b * b) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring

private theorem aux_sym_1058 [CharZero K] (hy : AlgebraicIndependent ℚ y) {X L : ℕ} (hX : 2 ≤ X) {f : K}
    (hf : AuxNs302 X L y f) : ∃ Q : MvPolynomial (Option σ) ℤ, aux_sym_10678.AuxNs6472.aux_sym_270 X (size (L + 1)) Q ∧
      aeval (fun o : Option σ => o.elim f y) Q = 0 ∧ aeval (fun o : Option σ => o.elim f y) (pderiv none Q) ≠ 0 := by
  obtain ⟨H, h_step_8519, hHs, h_step_39941⟩ := hf
  set q := aux_sym_131 y H with hq
  have hinj : Function.Injective (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    hy.restrictScalars (R := ℤ) (RingHom.injective_int (algebraMap ℤ ℚ))
  have aux_sym_2439 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr h_step_8519)
  have aux_sym_5102 : q.IsRoot f := by rw [Polynomial.IsRoot, hq, aeval_eval_eq_of_mvpoly_lem_24]; exact h_step_39941
  set m := q.rootMultiplicity f with h_step_20199
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos aux_sym_2439).mpr aux_sym_5102
  have aux_sym_8036 : (Polynomial.derivative^[m] q).eval f ≠ 0 := by
    rw [h_step_20199, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero f aux_sym_2439)
  have hmb : m ≤ size L := by
    have aux_sym_8921 : m ≤ q.natDegree := by
      by_contra h
      exact aux_sym_8036 (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine aux_sym_8921.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans hHs.1
  have h_step_25556 : ∀ k, aux_sym_131 y ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mvpoly_eq_lem_208, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := mvpoly_le_lem_144 none hHs.1 (m - 1)
    rw [aux_eq_lem_10884]
    refine ⟨h1.trans (Nat.le_mul_of_pos_right _ (by unfold size; positivity)), h2.trans ?_⟩
    exact (Nat.mul_le_mul_left _ hHs.2).trans (aux_le_lem_7569 hX (by omega))
  · rw [← aeval_eval_eq_of_mvpoly_lem_24, h_step_25556]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← aeval_eval_eq_of_mvpoly_lem_24, h_step_25556, Nat.succ_eq_add_one, hsucc]
    exact aux_sym_8036

end Simple

section Point

private theorem aux_sym_6400 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {w : K} (hw : w ∈ z.A) :
    z.val w = z.φ ⟨w, hw⟩ := by
  simp [AuxStruct13.val, hw]

private theorem aeval_eq_lem_158 {K F ι : Type} [Field K] [Field F] (z : AuxStruct13 K F) {y : ι → K} (hy : ∀ i, y i ∈ z.A)
    (P : MvPolynomial ι ℤ) : aeval y P ∈ z.A ∧ z.val (aeval y P) = aeval (z.val ∘ y) P := by
  set aux_sym_10926 : ι → z.A := fun i => ⟨y i, hy i⟩
  have h1 : ∀ P : MvPolynomial ι ℤ, aeval y P = ((aeval aux_sym_10926 P : z.A) : K) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, aux_sym_10926]
  have h2 : ∀ P : MvPolynomial ι ℤ, z.φ (aeval aux_sym_10926 P) = aeval (z.val ∘ y) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, aux_sym_10926, aux_sym_6400 z (hy n)]
  rw [h1]
  exact ⟨(aeval aux_sym_10926 P).2, by rw [aux_sym_6400 z (aeval aux_sym_10926 P).2]; exact h2 P⟩

private theorem sum_eq_lem_701 {τ R : Type} [Fintype τ] [DecidableEq τ] [CommRing R] (U : Finset τ) (v B : τ → R)
    (aux_sym_6589 : ∀ l ∈ U, v l = 0) : ∑ l, v l * B l = ∑ l : {l // l ∉ U}, B l * v l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ U)]
  rw [Finset.sum_eq_zero (fun l _ => by simp [aux_sym_6589 l l.2]), zero_add]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem eq_zero_of_finset_sum_lem_2 {K F τ : Type} [Field K] [Field F] [Fintype τ] (z : AuxStruct13 K F) (U : Finset τ)
    (A : τ → τ → K) (hA : ∀ i l, A i l ∈ z.A)
    (hF : ∀ v : τ → F, (∀ l ∈ U, v l = 0) → (∀ i ∉ U, ∑ l, v l * z.val (A i l) = 0) → v = 0)
    (w : τ → K) (hw : ∀ l ∈ U, w l = 0) (hs : ∀ i ∉ U, ∑ l, w l * A i l = 0) : w = 0 := by
  classical
  let aux_sym_10643 : Matrix {l // l ∉ U} {l // l ∉ U} z.A := fun i l => ⟨A i l, hA i l⟩
  have aux_sym_6395 : aux_sym_10643.det ≠ 0 := by
    intro h0
    have hF0 : (z.φ.mapMatrix aux_sym_10643).det = 0 := by rw [← RingHom.map_det, h0, map_zero]
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hF0
    set v : τ → F := fun l => if h : l ∈ U then 0 else u ⟨l, h⟩
    have aux_sym_10642 : ∀ l ∈ U, v l = 0 := fun l hl => by simp [v, hl]
    have aux_sym_6589 : v = 0 := by
      refine hF v aux_sym_10642 (fun i hi => ?_)
      rw [sum_eq_lem_701 U v _ aux_sym_10642]
      have aux_sym_10077 := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, RingHom.mapMatrix_apply, Matrix.map_apply] at aux_sym_10077
      rw [← aux_sym_10077]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, aux_sym_6400 z (hA i l), aux_sym_10643]
    exact hu0 (funext fun l => by simpa [v, l.2] using congrFun aux_sym_6589 l)
  have hK : ((z.A.subtype).mapMatrix aux_sym_10643).det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h
    exact aux_sym_6395 (Subtype.ext (by simpa using h))
  have hw' : (fun l : {l // l ∉ U} => w l) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hK (funext fun i => ?_)
    have h := hs i i.2
    rw [sum_eq_lem_701 U w _ hw] at h
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact h
  funext l
  by_cases hl : l ∈ U
  · exact hw l hl
  · exact congrFun hw' ⟨l, hl⟩

end Point

private theorem mvpoly_sum_eq_lem_22 {α ι F : Type} [Fintype α] [Fintype ι] [Field F] {f : α → ι}
    (hf : Function.Injective f) (v w : ι → F) (p : MvPolynomial α ℤ) :
    ∑ l, v l * aeval w (pderiv l (rename f p)) = ∑ a, v (f a) * aeval (w ∘ f) (pderiv a p) := by
  classical
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun a => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (vars_rename f p h)
    exact hl ⟨a, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

private theorem aux_sym_2151 {π ι F : Type} [Field F] (p : π → F) (x : ι → F) (q : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p q) = aeval (Sum.elim p x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

private theorem mvpoly_lem_10 {π ι F : Type} [Field F] (p : π → F) (l : ι) (q : MvPolynomial (π ⊕ ι) ℤ) :
    pderiv l (subst p q) = subst p (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

private theorem intermediate_field_lem_65 {σ K : Type} [Field K] [CharZero K] {y : σ → K} {X L : ℕ} {f : K}
    (hy : AlgebraicIndependent ℚ y) (hf : AuxNs302 X L y f) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) f := by
  obtain ⟨H, hH, -, aux_sym_6647⟩ := hf
  by_contra hna
  have aux_sym_6778 : Transcendental (Algebra.adjoin ℚ (Set.range y)) f := fun halg =>
    hna (IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range y)) halg)
  have hind := (AlgebraicIndependent.option_iff_transcendental hy f).2 aux_sym_6778
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hind.eq_zero_of_aeval_eq_zero _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact aux_sym_6647)
  exact hH (MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (by rw [h0, map_zero]))

private theorem of_ring_hom_lem_178 {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B)
    {E : IntermediateField ℚ A} {E' : IntermediateField ℚ B} (h : ∀ y ∈ E, φ y ∈ E') {x : A}
    (hx : IsAlgebraic E x) : IsAlgebraic E' (φ x) := by
  obtain ⟨q, hq, h_step_14307⟩ := hx
  let ψ : E →+* E' :=
    { toFun := fun y => ⟨φ y, h y y.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ (a : A) b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ (a : A) b) }
  refine ⟨q.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).2 hq, ?_⟩
  have hcomp : (algebraMap E' B).comp ψ = φ.comp (algebraMap E A) := by ext y; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, h_step_14307,
    map_zero]

private def intermediateFieldRingHomAlgHomDef_7 {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B) (M : Subfield B) :
    IntermediateField ℚ A :=
  (Subfield.comap φ M).toIntermediateField fun q => by
    rw [eq_ratCast (algebraMap ℚ A) q]
    show φ q ∈ M
    rw [map_ratCast]
    exact SubfieldClass.ratCast_mem M q

end AuxNs5849

open AuxNs5849 in
theorem aux_sym_7168 : AuxNs5849 := by
  intro h_step_18731 hDE hDX h_step_39188 F₀ F _ _ _ _ 𝒢 a X L π τ _ _ p U ρ ω hsa h_step_4123 hX hcard hp hρ het
  classical
  let z₀ : AuxStruct13 𝒢.K F := ⟨𝒢.z.A, (algebraMap F₀ F).comp 𝒢.z.φ⟩
  have hz₀ : ∀ x, z₀.val x = algebraMap F₀ F (𝒢.z.val x) := by
    intro x
    by_cases hx : x ∈ 𝒢.z.A
    · rw [aux_sym_6400 z₀ hx, aux_sym_6400 𝒢.z hx]
      rfl
    · simp [AuxStruct13.val, hx, z₀]
  have h_step_47661 : mvpolyFinsetAevalDef_14 U (fun i => subst (z₀.val ∘ p) (ρ i)) ω := by
    have hc : z₀.val ∘ p = fun k => algebraMap F₀ F (𝒢.z.val (p k)) := funext fun k => hz₀ (p k)
    rw [hc]
    exact het
  obtain ⟨K', hK', hA', x', z', hloc, aux_sym_1515, hx', heq, hind, htop⟩ :=
    h_step_18731 𝒢.K F π τ z₀ p U ρ ω (fun k => (hp k).1) 𝒢.aux_sym_4111 h_step_47661
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap 𝒢.K K').injective
  have hxA : ∀ t, x' t ∈ z'.A := fun t => (hx' t).1
  have h_step_47421 : ∀ k, algebraMap 𝒢.K K' (p k) ∈ z'.A := fun k => (aux_sym_1515 _ (hp k).1).1
  let eq : Fin 𝒢.s ⊕ U ≃ Fin (𝒢.s + U.card) := (Equiv.sumCongr (Equiv.refl _) U.equivFin).trans finSumFinEquiv
  let y₀ : Fin 𝒢.s ⊕ U → K' := Sum.elim (fun i => algebraMap 𝒢.K K' (𝒢.T i)) fun u => x' u
  let T' : Fin (𝒢.s + U.card) → K' := fun k => y₀ (eq.symm k)
  have h_step_39840 : ∀ w, T' (eq w) = y₀ w := fun w => by simp [T']
  have h_step_8167 : ∀ k, T' k ∈ z'.A := by
    intro k
    show y₀ (eq.symm k) ∈ z'.A
    generalize eq.symm k = w
    rcases w with i | u
    · exact (aux_sym_1515 _ (𝒢.mem i)).1
    · exact hxA u
  let A : τ → τ → K' := fun i l => aeval (Sum.elim (algebraMap 𝒢.K K' ∘ p) x') (pderiv (Sum.inr l) (ρ i))
  have hyA : ∀ l, Sum.elim (algebraMap 𝒢.K K' ∘ p) x' l ∈ z'.A := by
    rintro (k | t)
    · exact h_step_47421 k
    · exact hxA t
  have hyV : z'.val ∘ Sum.elim (algebraMap 𝒢.K K' ∘ p) x' = Sum.elim (z₀.val ∘ p) ω := by
    funext l
    rcases l with k | t
    · exact (aux_sym_1515 _ (hp k).1).2
    · exact (hx' t).2
  have aux_sym_5181 : ∀ w : τ → K', (∀ l ∈ U, w l = 0) → (∀ i ∉ U, ∑ l, w l * A i l = 0) → w = 0 := by
    refine eq_zero_of_finset_sum_lem_2 z' U A (fun i l => (aeval_eq_lem_158 z' hyA _).1) fun v aux_sym_6589 hs => h_step_47661.2 v aux_sym_6589 fun i hi => ?_
    refine (Finset.sum_congr rfl fun l _ => ?_).trans (hs i hi)
    show v l * aeval ω (pderiv l (subst (z₀.val ∘ p) (ρ i))) = v l * z'.val (A i l)
    rw [mvpoly_lem_10, aux_sym_2151, (aeval_eq_lem_158 z' hyA _).2, hyV]
  have hQ : ∀ k, ∃ Q : MvPolynomial (Option (Fin 𝒢.s)) ℤ, aux_sym_10678.AuxNs6472.aux_sym_270 X (size (L + 1)) Q ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T) Q = 0 ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T) (pderiv none Q) ≠ 0 :=
    fun k => aux_sym_1058 𝒢.T 𝒢.basis.1 hX (hp k).2
  choose Q hQs h_step_17208 h_step_8187 using hQ
  let T₀ : Finset (Fin 𝒢.s ⊕ (π ⊕ τ)) := (Finset.univ : Finset (Fin 𝒢.s)).disjSum ((∅ : Finset π).disjSum U)
  let aux_sym_3939 : π → Option (Fin 𝒢.s) → Fin 𝒢.s ⊕ (π ⊕ τ) := fun k o => o.elim (Sum.inr (Sum.inl k)) Sum.inl
  have h_step_40333 : ∀ k, Function.Injective (aux_sym_3939 k) := by
    intro k o o' h
    cases o <;> cases o' <;> simp_all [aux_sym_3939]
  let ρ' : Fin 𝒢.s ⊕ (π ⊕ τ) → MvPolynomial (Fin 𝒢.s ⊕ (π ⊕ τ)) ℤ :=
    Sum.elim (fun _ => 0) (Sum.elim (fun k => rename (aux_sym_3939 k) (Q k)) fun t => rename Sum.inr (ρ t))
  let aux_sym_4166 : Fin 𝒢.s ⊕ (π ⊕ τ) → K' :=
    Sum.elim (fun i => algebraMap 𝒢.K K' (𝒢.T i)) (Sum.elim (fun k => algebraMap 𝒢.K K' (p k)) x')
  have h_step_35587 : ∀ k, aux_sym_4166 ∘ aux_sym_3939 k = algebraMap 𝒢.K K' ∘ fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T := by
    intro k
    funext o
    cases o <;> rfl
  have h_step_21874 : aux_sym_4166 ∘ Sum.inr = Sum.elim (algebraMap 𝒢.K K' ∘ p) x' := by
    funext l
    cases l <;> rfl
  have h_step_1183 : ∀ i, (Sum.inl i : Fin 𝒢.s ⊕ (π ⊕ τ)) ∈ T₀ := fun i => by simp [T₀]
  have h_step_31358 : ∀ k, (Sum.inr (Sum.inl k) : Fin 𝒢.s ⊕ (π ⊕ τ)) ∉ T₀ := fun k => by simp [T₀]
  have h_step_49995 : ∀ t, (Sum.inr (Sum.inr t) : Fin 𝒢.s ⊕ (π ⊕ τ)) ∈ T₀ ↔ t ∈ U := fun t => by simp [T₀]
  have h_step_26414 : mvpolyFinsetAevalDef_14 T₀ ρ' aux_sym_4166 := by
    refine ⟨?_, fun v aux_sym_6589 hs => ?_⟩
    · rintro (i | k | t) hi
      · exact absurd (h_step_1183 i) hi
      · show aeval aux_sym_4166 (rename (aux_sym_3939 k) (Q k)) = 0
        rw [aeval_rename, h_step_35587, MvPolynomial.aeval_algebraMap_apply, h_step_17208, map_zero]
      · show aeval aux_sym_4166 (rename Sum.inr (ρ t)) = 0
        rw [aeval_rename, h_step_21874]
        exact heq t fun h => hi ((h_step_49995 t).2 h)
    · have hk : ∀ k, v (Sum.inr (Sum.inl k)) = 0 := by
        intro k
        have h := hs _ (h_step_31358 k)
        change ∑ l, v l * aeval aux_sym_4166 (pderiv l (rename (aux_sym_3939 k) (Q k))) = 0 at h
        rw [mvpoly_sum_eq_lem_22 (h_step_40333 k), h_step_35587, Fintype.sum_option] at h
        simp only [MvPolynomial.aeval_algebraMap_apply] at h
        rw [Finset.sum_eq_zero (fun i _ => by simp [aux_sym_3939, aux_sym_6589 _ (h_step_1183 i)]), add_zero] at h
        exact (mul_eq_zero.1 h).resolve_right ((map_ne_zero _).2 (h_step_8187 k))
      have ht : (fun t => v (Sum.inr (Sum.inr t))) = 0 := by
        refine aux_sym_5181 _ (fun l hl => aux_sym_6589 _ ((h_step_49995 l).2 hl)) fun i hi => ?_
        have h := hs _ fun h => hi ((h_step_49995 i).1 h)
        change ∑ l, v l * aeval aux_sym_4166 (pderiv l (rename Sum.inr (ρ i))) = 0 at h
        rw [mvpoly_sum_eq_lem_22 Sum.inr_injective, h_step_21874, Fintype.sum_sum_type,
          Finset.sum_eq_zero (fun k _ => by simp [hk k]), zero_add] at h
        exact h
      funext l
      rcases l with i | k | t
      · exact aux_sym_6589 _ (h_step_1183 i)
      · exact hk k
      · exact congrFun ht t
  have h_step_24792 : card (Fin 𝒢.s ⊕ (π ⊕ τ)) ≤ 2 ^ (a + 2) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have h1 := a.lt_two_pow_self
    rw [show 2 ^ (a + 2) = 4 * 2 ^ a by ring]
    generalize 2 ^ a = N at h1 hcard ⊢
    omega
  have h_step_41736 : ∀ i, aux_sym_10678.AuxNs6472.aux_sym_270 X (size (L + 1)) (ρ' i) := by
    rintro (i | k | t)
    · exact ⟨by simp [ρ'], by simp [ρ', mvpolyCoeffSumDef_18]⟩
    · exact of_mvpoly_lem_327 (h_step_40333 k) (hQs k)
    · exact of_mvpoly_lem_327 Sum.inr_injective (aux_lem_30828 (by omega) (aux_sym_7553 (by omega)) (hρ t))
  let φ : Fin 𝒢.s ⊕ U → T₀ :=
    Sum.elim (fun i => ⟨Sum.inl i, h_step_1183 i⟩) fun u => ⟨Sum.inr (Sum.inr u.1), (h_step_49995 u).2 u.2⟩
  have hφ : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro (i | u) (i' | u') h <;> simp [φ] at h ⊢
      · exact h
      · exact h
    · rintro ⟨i | k | t, hm⟩
      · exact ⟨Sum.inl i, rfl⟩
      · exact absurd hm (h_step_31358 k)
      · exact ⟨Sum.inr ⟨t, (h_step_49995 t).1 hm⟩, rfl⟩
  let e₀ := Equiv.ofBijective φ hφ
  have hsize : ∀ t, AuxNs302 X (L + aux_sym_4185 a 1) T' (x' t) := by
    intro t
    have h := h_step_39188 a X (L + 1) K' (Fin 𝒢.s ⊕ (π ⊕ τ)) T₀ ρ' (MvPolynomial.X (Sum.inr (Sum.inr t))) aux_sym_4166 h_step_24792
      (by omega) hX h_step_41736 (aux_lem_12292 (by omega) (by unfold size; exact Nat.one_le_two_pow) _) h_step_26414
    rw [aeval_X] at h
    refine aux_lem_20031 (by omega) (by simp only [aux_sym_4185, pow_one]; omega)
      (aux_lem_33228 (g := fun t => eq (e₀.symm t)) (fun t t' h => e₀.symm.injective (eq.injective h))
        (fun t => ?_) h)
    rw [h_step_39840]
    conv_rhs => rw [← e₀.apply_symm_apply t]
    generalize e₀.symm t = w
    rcases w with i | u <;> rfl
  have h_step_29254 : AlgebraicIndependent ℚ T' := by
    have hs := AlgebraicIndependent.sumElim_comp 𝒢.basis.1 hind
    convert hs.comp (fun k => (eq.symm k).swap) (fun k k' h => eq.symm.injective (by simpa using congrArg Sum.swap h))
      using 1
    funext k
    simp only [T', Function.comp_apply]
    generalize eq.symm k = w
    rcases w with i | u <;> rfl
  have hbasis : IsTranscendenceBasis ℚ T' := by
    refine h_step_29254.isTranscendenceBasis_iff_isAlgebraic.2
      (IntermediateField.isAlgebraic_adjoin_iff_top.mp ⟨fun f => ?_⟩)
    let M : Subfield K' := (algebraicClosure (IntermediateField.adjoin ℚ (Set.range T')) K').toSubfield
    have hK : ∀ f : 𝒢.K, algebraMap 𝒢.K K' f ∈ M := by
      intro f
      have hf : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range 𝒢.T)) f :=
        (IntermediateField.isAlgebraic_adjoin_iff_top.mpr 𝒢.basis.isAlgebraic).isAlgebraic f
      refine mem_algebraicClosure_iff.2 (of_ring_hom_lem_178 (algebraMap 𝒢.K K') (fun y hy => ?_) hf)
      have hle : IntermediateField.adjoin ℚ (Set.range 𝒢.T) ≤
          intermediateFieldRingHomAlgHomDef_7 (algebraMap 𝒢.K K') (IntermediateField.adjoin ℚ (Set.range T')).toSubfield := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact IntermediateField.subset_adjoin _ _ ⟨eq (Sum.inl i), h_step_39840 _⟩
      exact hle hy
    have hN : IntermediateField.adjoin 𝒢.K (Set.range x') ≤ M.toIntermediateField hK := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨t, rfl⟩
      exact mem_algebraicClosure_iff.2 (intermediate_field_lem_65 h_step_29254 (hsize t))
    exact mem_algebraicClosure_iff.1 (hN (htop ▸ IntermediateField.mem_top : f ∈ _))
  obtain ⟨D', -, hD'⟩ := hDE K' ⊥ (𝒢.s + U.card) T'
    ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K')).mp hbasis)
  have h_step_43002 : Subfield.closure (z'.A : Set K') = ⊤ := by
    have h_step_46499 : ∀ f : 𝒢.K, algebraMap 𝒢.K K' f ∈ Subfield.closure (z'.A : Set K') := by
      have hle : Subfield.closure (𝒢.z.A : Set 𝒢.K) ≤
          (Subfield.closure (z'.A : Set K')).comap (algebraMap 𝒢.K K') := by
        rw [Subfield.closure_le]
        intro f hf
        exact Subfield.subset_closure (aux_sym_1515 f hf).1
      intro f
      have hf : f ∈ Subfield.closure (𝒢.z.A : Set 𝒢.K) := by rw [𝒢.aux_sym_4111]; exact Subfield.mem_top f
      exact hle hf
    rw [eq_top_iff]
    intro f _
    have hf : f ∈ IntermediateField.adjoin 𝒢.K (Set.range x') := htop ▸ IntermediateField.mem_top
    have hle : (IntermediateField.adjoin 𝒢.K (Set.range x')).toSubfield ≤ Subfield.closure (z'.A : Set K') := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨g, rfl⟩ | ⟨t, rfl⟩)
      · exact h_step_46499 g
      · exact Subfield.subset_closure (hxA t)
    exact hle hf
  let 𝒢' : Germ F :=
    { K := K', s := 𝒢.s + U.card, T := T', basis := hbasis, D := D', dual := hD', z := z', isLocal := hloc,
      aux_sym_4111 := h_step_43002, mem := h_step_8167 }
  have hderiv : ∀ (k : Fin (𝒢.s + U.card)) (δ : Derivation ℚ 𝒢.K 𝒢.K),
      (∀ l, D' k (T' (eq (Sum.inl l))) = algebraMap 𝒢.K K' (δ (𝒢.T l))) →
      ∀ x, D' k (algebraMap 𝒢.K K' x) = algebraMap 𝒢.K K' (δ x) := by
    intro k δ hT x
    let d : Derivation ℚ 𝒢.K K' := (D' k).compAlgebraMap 𝒢.K - (Algebra.linearMap 𝒢.K K').compDer δ
    have hd : d = 0 := hDX 𝒢.K ⊥ K' (Fin 𝒢.s) 𝒢.T
      ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ 𝒢.K)).mp 𝒢.basis) d
      (fun y hy => by
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hy
        exact d.map_algebraMap q)
      (fun l => by
        have h := hT l
        simp only [h_step_39840, y₀, Sum.elim_inl] at h
        simp [d, h])
    have h := congrArg (fun d' : Derivation ℚ 𝒢.K K' => d' x) hd
    simp only [d, Derivation.zero_apply] at h
    simpa [sub_eq_zero] using h
  let ε : 𝒢.AuxNs447 𝒢' :=
    { j := algebraMap 𝒢.K K'
      e := ⟨fun i => eq (Sum.inl i), fun i i' h => Sum.inl_injective (eq.injective h)⟩
      coord := fun i => h_step_39840 (Sum.inl i)
      val := fun x hx => ⟨(aux_sym_1515 x hx).1, (aux_sym_1515 x hx).2.trans (hz₀ x)⟩
      deriv := fun x => ⟨fun i => hderiv (eq (Sum.inl i)) (𝒢.D i) (fun l => by
          rw [hD', 𝒢.dual]
          by_cases h : i = l
          · subst h
            simp
          · have h' : eq (Sum.inl i) ≠ eq (Sum.inl l) := fun h' => h (Sum.inl_injective (eq.injective h'))
            simp [h, h']) x,
        fun k hk => by
          have h := hderiv k 0 (fun l => by
            have aux_sym_8910 : k ≠ eq (Sum.inl l) := fun h' => hk ⟨l, h'.symm⟩
            simp [hD', aux_sym_8910]) x
          simpa using h⟩ }
  exact ⟨𝒢', ε, x', eq, fun t => ⟨⟨hxA t, hsize t⟩, (hx' t).2⟩, fun i => rfl, fun u => h_step_39840 (Sum.inr u),
    fun t ht => heq t ht⟩

end aux_sym_5167.V.AuxNs1303
