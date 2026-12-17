module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly58

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs2066.AuxNs3913
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open Fintype (card)

section Linear
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
  (c : γ → S) (t : Fin s → S) (ϑ : S)

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_lem_185 (l : σ ⊕ Fin r) :
    ∃ β : γ ⊕ Fin s → S, ∀ z, 𝒮.auxDef_7086 c t ϑ z l = ∑ m, z m * β m := by
  let e := fun (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) m =>
    mvpolyPolyEvalDef_14 c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv m b))
  let w := mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative 𝒮.W)
  refine ⟨fun m => (e (𝒮.A l) m - mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative (𝒮.A l)) * e 𝒮.W m / w) /
      mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) - (e 𝒮.B m - mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative 𝒮.B) * e 𝒮.W m / w) /
      mvpolyPolyEvalDef_14 c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [AuxNs1544.auxDef_7086, AuxNs1544.AuxNs336, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [e, w]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem sum_lem_114 (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ (Sum.elim z y) l - 𝒮.auxDef_7086 c t ϑ (Sum.elim z y') l =
      ∑ j, (y j - y' j) * 𝒮.auxDef_7086 c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  obtain ⟨β, hβ⟩ := sum_eq_lem_185 𝒮 c t ϑ l
  simp only [hβ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
  simp only [Pi.single_eq_same, one_mul]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem sum_lem_236 (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ (Sum.elim z y) l * 𝒮.aux_sym_14 c t ϑ I -
        ∑ i, 𝒮.auxDef_7086 c t ϑ (Sum.elim z y) (I i) * 𝒮.aux_sym_14 c t ϑ (Function.update I i l) =
      𝒮.auxDef_7086 c t ϑ (Sum.elim z y') l * 𝒮.aux_sym_14 c t ϑ I -
        ∑ i, 𝒮.auxDef_7086 c t ϑ (Sum.elim z y') (I i) * 𝒮.aux_sym_14 c t ϑ (Function.update I i l) := by
  classical
  set T : Fin s → σ ⊕ Fin r → S := fun j l => 𝒮.auxDef_7086 c t ϑ (Sum.elim 0 (Pi.single j 1)) l with hT
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => T j (I i) with hM
  have h_step_19501 : 𝒮.aux_sym_14 c t ϑ I = M.det := rfl
  have h_step_28212 : ∀ i, 𝒮.aux_sym_14 c t ϑ (Function.update I i l) = (M.updateCol i fun j => T j l).det := by
    intro i
    unfold AuxNs1544.aux_sym_14
    congr 1
    ext j i'
    by_cases h : i' = i
    · subst h; simp [M, T]
    · simp [M, T, h, Function.update_apply]
  have h_step_36781 : ∀ j, ∑ i, M j i * (M.updateCol i fun j => T j l).det = T j l * M.det := by
    intro j
    have := congr_fun (Matrix.mulVec_cramer M fun j => T j l) j
    simp only [Matrix.mulVec, dotProduct, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this, mul_comm]
  have hd : ∀ l', 𝒮.auxDef_7086 c t ϑ (Sum.elim z y) l' =
      𝒮.auxDef_7086 c t ϑ (Sum.elim z y') l' + ∑ j, (y j - y' j) * T j l' := by
    intro l'
    rw [← sum_lem_114 𝒮 c t ϑ z y y' l']
    ring
  simp_rw [h_step_28212, h_step_19501, hd]
  have hsum : ∑ i, (∑ j, (y j - y' j) * T j (I i)) * (M.updateCol i fun j => T j l).det =
      ∑ j, (y j - y' j) * (T j l * M.det) := by
    simp_rw [← h_step_36781, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [M, Matrix.of_apply]
    ring
  simp_rw [add_mul, Finset.sum_add_distrib, hsum, Finset.sum_mul]
  simp_rw [mul_assoc]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem sum_lem_237 (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S)
    (aux_sym_6589 : ∀ j, 𝒮.auxDef_7086 c t ϑ (Sum.elim z y) (I j) = 0) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ (Sum.elim z y) l * 𝒮.aux_sym_14 c t ϑ I =
      𝒮.auxDef_7086 c t ϑ (Sum.elim z y') l * 𝒮.aux_sym_14 c t ϑ I -
        ∑ i, 𝒮.auxDef_7086 c t ϑ (Sum.elim z y') (I i) * 𝒮.aux_sym_14 c t ϑ (Function.update I i l) := by
  rw [← sum_lem_236 𝒮 c t ϑ I z y y' l]
  simp [aux_sym_6589]

end Linear

section mvpolyRingHomFinsetDef
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
  (aux_sym_3549 : γ → k)

def subst (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  h.eval₂ (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (aux_sym_3549 g)) (fun i => X (some i)))) (X none)

def aux_sym_296 {S : Type} (t : Fin s → S) (ϑ : S) : Option (Fin s) → S := fun o => Option.elim o ϑ t

omit [Fintype γ] in
theorem aux_sym_9346 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyEvalDef_14 (algebraMap k S ∘ aux_sym_3549) t ϑ h = aeval (aux_sym_296 t ϑ) (subst aux_sym_3549 h) := by
  unfold mvpolyPolyEvalDef_14 aux_sym_296 subst
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n; simp [aux_sym_636]
    · intro i; cases i <;> simp [aux_sym_636]
  · simp

def mvpolyPolyOptionDef_7 (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  ∑ m, C (ζ m) * subst aux_sym_3549 (h.sum fun n b => Polynomial.monomial n (pderiv m b))

def mvpolyPolyDef_31 (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  mvpolyPolyOptionDef_7 aux_sym_3549 ζ h * subst aux_sym_3549 (Polynomial.derivative 𝒮.W) - subst aux_sym_3549 (Polynomial.derivative h) * mvpolyPolyOptionDef_7 aux_sym_3549 ζ 𝒮.W

theorem mvpoly_poly_eq_lem_97 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∑ m, (algebraMap k S ∘ ζ) m * mvpolyPolyEvalDef_14 (algebraMap k S ∘ aux_sym_3549) t ϑ
        (h.sum fun n b => Polynomial.monomial n (pderiv m b)) = aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_7 aux_sym_3549 ζ h) := by
  simp [mvpolyPolyOptionDef_7, map_sum, aux_sym_9346]

omit [Fintype σ] [DecidableEq σ] in
theorem poly_alg_hom_eq_of_mvpoly_lem_6 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : aeval (aux_sym_296 t ϑ) (subst aux_sym_3549 (Polynomial.derivative 𝒮.W)) ≠ 0) :
    𝒮.AuxNs336 (algebraMap k S ∘ aux_sym_3549) t ϑ (algebraMap k S ∘ ζ) h *
        aeval (aux_sym_296 t ϑ) (subst aux_sym_3549 (Polynomial.derivative 𝒮.W)) = aeval (aux_sym_296 t ϑ) (mvpolyPolyDef_31 𝒮 aux_sym_3549 ζ h) := by
  have e := mvpoly_poly_eq_lem_97 aux_sym_3549 t ϑ ζ
  simp only [AuxNs1544.AuxNs336, aux_sym_9346] at *
  rw [e, e, mvpolyPolyDef_31, map_sub, map_mul, map_mul]
  field_simp

def mvpolyPolyOptionDef_5 : MvPolynomial (Option (Fin s)) k :=
  subst aux_sym_3549 (Polynomial.derivative 𝒮.W) * subst aux_sym_3549 𝒮.B * ∏ l, subst aux_sym_3549 (𝒮.A l)

def mvpolyDef_26 (ζ : γ ⊕ Fin s → k) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (mvpolyPolyDef_31 𝒮 aux_sym_3549 ζ (𝒮.A l) * subst aux_sym_3549 𝒮.B - mvpolyPolyDef_31 𝒮 aux_sym_3549 ζ 𝒮.B * subst aux_sym_3549 (𝒮.A l)) *
    ∏ l' ∈ Finset.univ.erase l, subst aux_sym_3549 (𝒮.A l')

theorem aux_sym_4411 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (hP : aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549) ≠ 0) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 (algebraMap k S ∘ aux_sym_3549) t ϑ (algebraMap k S ∘ ζ) l * aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549) =
      aeval (aux_sym_296 t ϑ) (mvpolyDef_26 𝒮 aux_sym_3549 ζ l) := by
  have aux_sym_8200 := Finset.mul_prod_erase Finset.univ (fun l => aeval (aux_sym_296 t ϑ) (subst aux_sym_3549 (𝒮.A l)))
    (Finset.mem_univ l)
  simp only [mvpolyPolyOptionDef_5, map_mul, map_prod] at hP
  rw [← aux_sym_8200] at hP
  have hw : aeval (aux_sym_296 t ϑ) (subst aux_sym_3549 (Polynomial.derivative 𝒮.W)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hb : aeval (aux_sym_296 t ϑ) (subst aux_sym_3549 𝒮.B) ≠ 0 := by
    intro h; apply hP; simp [h]
  have ha : aeval (aux_sym_296 t ϑ) (subst aux_sym_3549 (𝒮.A l)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hA := poly_alg_hom_eq_of_mvpoly_lem_6 𝒮 aux_sym_3549 t ϑ ζ (𝒮.A l) hw
  have hB := poly_alg_hom_eq_of_mvpoly_lem_6 𝒮 aux_sym_3549 t ϑ ζ 𝒮.B hw
  simp only [AuxNs1544.auxDef_7086, mvpolyPolyOptionDef_5, mvpolyDef_26, aux_sym_9346, map_mul, map_sub, map_prod]
  rw [← aux_sym_8200, ← hA, ← hB]
  field_simp

def mvpolyMatrixDetDef_27 (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (Matrix.of fun j i => mvpolyDef_26 𝒮 aux_sym_3549 (Sum.elim 0 (Pi.single j 1)) (I i)).det

theorem alg_hom_aeval_lem_5 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (hP : aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549) ≠ 0) (I : Fin s → σ ⊕ Fin r) :
    𝒮.aux_sym_14 (algebraMap k S ∘ aux_sym_3549) t ϑ I * aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549) ^ s =
      aeval (aux_sym_296 t ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I) := by
  have hz : ∀ j : Fin s, (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → S) =
      algebraMap k S ∘ (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → k) := by
    intro j; funext x
    cases x with
    | inl g => simp
    | inr i => by_cases h : i = j <;> simp [h]
  have hs : (aeval (aux_sym_296 t ϑ)) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549) ^ s = (aeval (aux_sym_296 t ϑ)) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549) ^ card (Fin s) := by
    rw [Fintype.card_fin]
  rw [AuxNs1544.aux_sym_14, mvpolyMatrixDetDef_27, AlgHom.map_det, mul_comm, hs, ← Matrix.det_smul]
  congr 1
  ext j i
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, AlgHom.mapMatrix_apply, Matrix.map_apply]
  rw [hz j, mul_comm, aux_sym_4411 𝒮 aux_sym_3549 t ϑ _ hP]

def mvpolyOptionSumDef_4 (aux_sym_6987 : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  mvpolyDef_26 𝒮 aux_sym_3549 (Sum.elim aux_sym_6987 0) l * mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I -
    ∑ i, mvpolyDef_26 𝒮 aux_sym_3549 (Sum.elim aux_sym_6987 0) (I i) * mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 (Function.update I i l)

theorem alg_hom_aeval_lem_4 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (aux_sym_6987 : γ → k)
    (hP : aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549) ≠ 0) (I : Fin s → σ ⊕ Fin r) (y : Fin s → S)
    (aux_sym_6589 : ∀ j, 𝒮.auxDef_7086 (algebraMap k S ∘ aux_sym_3549) t ϑ (Sum.elim (algebraMap k S ∘ aux_sym_6987) y) (I j) = 0)
    (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 (algebraMap k S ∘ aux_sym_3549) t ϑ (Sum.elim (algebraMap k S ∘ aux_sym_6987) y) l *
        aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549 * mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I) =
      aeval (aux_sym_296 t ϑ) (mvpolyOptionSumDef_4 𝒮 aux_sym_3549 aux_sym_6987 I l) := by
  have hw0 : (Sum.elim (algebraMap k S ∘ aux_sym_6987) 0 : γ ⊕ Fin s → S) = algebraMap k S ∘ Sum.elim aux_sym_6987 0 := by
    funext x; cases x <;> simp
  have hC := sum_lem_237 𝒮 (algebraMap k S ∘ aux_sym_3549) t ϑ I (algebraMap k S ∘ aux_sym_6987) y 0 aux_sym_6589 l
  rw [hw0] at hC
  have hm := alg_hom_aeval_lem_5 𝒮 aux_sym_3549 t ϑ hP
  have hn := aux_sym_4411 𝒮 aux_sym_3549 t ϑ (Sum.elim aux_sym_6987 0) hP
  have hsum : ∑ i, aeval (aux_sym_296 t ϑ) (mvpolyDef_26 𝒮 aux_sym_3549 (Sum.elim aux_sym_6987 0) (I i)) *
      aeval (aux_sym_296 t ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 (Function.update I i l)) =
      (aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549) ^ s * aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549)) *
        ∑ i, 𝒮.auxDef_7086 (algebraMap k S ∘ aux_sym_3549) t ϑ (algebraMap k S ∘ Sum.elim aux_sym_6987 0) (I i) *
          𝒮.aux_sym_14 (algebraMap k S ∘ aux_sym_3549) t ϑ (Function.update I i l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hn, ← hm]
    ring
  simp only [mvpolyOptionSumDef_4, map_mul, map_sub, map_sum]
  rw [hsum, ← hn, ← hm]
  linear_combination (aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549) ^ s * aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549)) * hC

end mvpolyRingHomFinsetDef

section Clear
variable {k R S ι : Type} [Field k] [CommRing R] [Algebra k R] [Field S] [Algebra k S]

def aux_sym_5556 (M : ℕ) (p : MvPolynomial ι k) (u : ι → R) (d : R) : R :=
  ∑ m ∈ p.support, algebraMap k R (p.coeff m) * m.prod (fun i e => u i ^ e) * d ^ (M - m.degree)

def aux_decl_544 (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (num : Option ι → R) (d : R) : R :=
  ∑ n ∈ Finset.range (N + 1), aux_sym_5556 M (Q.coeff n) (num ∘ some) d * num none ^ n * d ^ (N - n)

theorem aux_eq_lem_12127 (φ : R →ₐ[k] S) (M : ℕ) (p : MvPolynomial ι k) (hp : p.totalDegree ≤ M) (u : ι → R) (d : R)
    (hd : φ d ≠ 0) : φ (aux_sym_5556 M p u d) = φ d ^ M * aeval (fun i => φ (u i) / φ d) p := by
  rw [aux_sym_5556, map_sum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have aux_sym_8921 : m.degree ≤ M := (le_totalDegree hm).trans hp
  have aux_sym_8200 : ∏ i ∈ m.support, (φ (u i) / φ d) ^ m i =
      (∏ i ∈ m.support, φ (u i) ^ m i) / φ d ^ m.degree := by
    simp_rw [div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [aux_sym_8200, map_mul, map_mul, map_pow, AlgHom.commutes, Finsupp.prod, map_prod]
  simp_rw [map_pow]
  rw [← Nat.sub_add_cancel aux_sym_8921, pow_add, Nat.add_sub_cancel]
  field_simp

theorem aeval_eval_eq_of_mvpoly_lem_68 (φ : R →ₐ[k] S) (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (hN : Q.natDegree ≤ N)
    (hM : ∀ n, (Q.coeff n).totalDegree ≤ M) (num : Option ι → R) (d : R) (hd : φ d ≠ 0) :
    φ (aux_decl_544 Q N M num d) = φ d ^ (M + N) *
      Q.eval₂ (aeval fun i => φ (num (some i)) / φ d).toRingHom (φ (num none) / φ d) := by
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hN), aux_decl_544, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [map_mul, map_mul, map_pow, map_pow, aux_eq_lem_12127 φ M _ (hM n) _ d hd]
  simp only [Function.comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← Nat.sub_add_cancel hn', pow_add (φ d) M, pow_add, Nat.add_sub_cancel, div_pow]
  field_simp

theorem mvpoly_coeff_le_of_poly_lem_10 {p q : Polynomial (MvPolynomial ι k)} {a b : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (hq : ∀ n, (q.coeff n).totalDegree ≤ b) (n : ℕ) :
    ((p * q).coeff n).totalDegree ≤ a + b := by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (add_le_add (hp _) (hq _))

theorem mvpoly_coeff_le_of_poly_lem_9 {α : Type} (s : Finset α) (f : α → Polynomial (MvPolynomial ι k)) (b : α → ℕ)
    (hf : ∀ j ∈ s, ∀ n, ((f j).coeff n).totalDegree ≤ b j) (n : ℕ) :
    ((∏ j ∈ s, f j).coeff n).totalDegree ≤ ∑ j ∈ s, b j := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mvpoly_coeff_le_of_poly_lem_10 (hf j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hf j' (Finset.mem_insert_of_mem hj')) n

theorem mvpoly_poly_le_lem_41 {p : Polynomial (MvPolynomial ι k)} {a : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (m n : ℕ) : ((p * Polynomial.X ^ m).coeff n).totalDegree ≤ a := by
  rw [Polynomial.coeff_mul_X_pow']
  split_ifs
  · exact hp _
  · simp

theorem poly_eq_of_mvpoly_lem_7 {Q : Polynomial (MvPolynomial ι k)} {N : ℕ} (hQ : Q.Monic) (hN : Q.natDegree ≤ N) :
    (Q * Polynomial.X ^ (N - Q.natDegree)).Monic ∧ (Q * Polynomial.X ^ (N - Q.natDegree)).natDegree = N := by
  refine ⟨hQ.mul (Polynomial.monic_X_pow _), ?_⟩
  rw [hQ.natDegree_mul (Polynomial.monic_X_pow _), Polynomial.natDegree_X_pow]
  omega

omit [Algebra k S] in
theorem coeff_eval_eq_of_mvpoly_lem_11 (f : MvPolynomial ι k →+* S) {Q : Polynomial (MvPolynomial ι k)} {N : ℕ}
    (hQ : Q.Monic) (hN : Q.natDegree = N) (x : S) :
    Q.eval₂ f x = x ^ N + ∑ j : Fin N, f (Q.coeff j) * x ^ (j : ℕ) := by
  rw [Polynomial.eval₂_eq_sum_range' f (n := N + 1) (by omega), Finset.sum_range_succ,
    Fin.sum_univ_eq_sum_range (fun j => f (Q.coeff j) * x ^ j)]
  have h1 : Q.coeff N = 1 := by rw [← hN]; exact hQ.coeff_natDegree
  rw [h1, map_one, one_mul, add_comm]
end Clear
end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs2066.AuxNs3913
