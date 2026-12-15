import Proofs.WittSubspace.WittSubspaceNs392DefsWittSubspace748

open MvPolynomial
open scoped ENNReal

noncomputable section
namespace Arithmetic2.WittSubspaceNs392
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

namespace PolynomialRingsLinearNs2

variable {m : ℕ}

def artinGaloisDef_50 (l : Fin 2) (j : Fin (m + 1)) : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) := ⟨(l, j), j.2⟩

def polynomialRingsDef_808 (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) (l : Fin 2) (j : Fin (m + 1)) : ℕ := b (artinGaloisDef_50 l j)

def polynomialRingsDef_816 (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1)) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    (![(Fin.cons c α : Fin (m + 1) → ℕ), (Fin.cons c' α' : Fin (m + 1) → ℕ)] v.1.1) ⟨v.1.2, v.2⟩

theorem polynomial_rings_eq_lem_1084 (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    polynomialRingsDef_808 (polynomialRingsDef_816 c α c' α') 0 = Fin.cons c α := rfl

theorem polynomial_rings_eq_lem_2786 (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    polynomialRingsDef_808 (polynomialRingsDef_816 c α c' α') 1 = Fin.cons c' α' := rfl

theorem polynomial_rings_eq_lem_5068 {b b' : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))} (h : ∀ l, polynomialRingsDef_808 b l = polynomialRingsDef_808 b' l) : b = b' := by
  ext ⟨⟨l, j⟩, hj⟩
  exact congrFun (h l) ⟨j, hj⟩

theorem polynomial_rings_eq_lem_5926 (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    b = polynomialRingsDef_816 (polynomialRingsDef_808 b 0 0) (Fin.tail (polynomialRingsDef_808 b 0)) (polynomialRingsDef_808 b 1 0) (Fin.tail (polynomialRingsDef_808 b 1)) := by
  refine polynomial_rings_eq_lem_5068 fun l => ?_
  fin_cases l
  · exact (Fin.cons_self_tail (polynomialRingsDef_808 b 0)).symm
  · exact (Fin.cons_self_tail (polynomialRingsDef_808 b 1)).symm

theorem witt_subspace_eq_of_sum_lem_14 {M : Type*} [AddCommMonoid M] (w : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → M) (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    Finsupp.weight w b = ∑ l : Fin 2, ∑ j : Fin (m + 1), polynomialRingsDef_808 b l j • w (artinGaloisDef_50 l j) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

theorem polynomial_rings_prop_of_sum_lem_8 (p : ℕ) (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) (l : Fin 2) :
    absDef_436 p b l = ∑ j : Fin (m + 1), polynomialRingsDef_808 b l j * p ^ (j : ℕ) := by
  rw [absDef_436, witt_subspace_eq_of_sum_lem_14]
  fin_cases l <;> simp [artinGaloisDef_50]

theorem inj_card_abs_le_lem (p : ℕ) (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) (l : Fin 2) :
    absDef_436 p b l = polynomialRingsDef_808 b l 0 + IsAbsPropPred p (Fin.tail (polynomialRingsDef_808 b l)) := by
  rw [polynomial_rings_prop_of_sum_lem_8, Fin.sum_univ_succ, IsAbsPropPred]
  simp [Fin.tail, mul_comm]

theorem polynomial_rings_eq_lem_6658 (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    absDef_436 p (polynomialRingsDef_816 c α c' α') 0 = c + IsAbsPropPred p α ∧ absDef_436 p (polynomialRingsDef_816 c α c' α') 1 = c' + IsAbsPropPred p α' := by
  refine ⟨?_, ?_⟩ <;> simp only [inj_card_abs_le_lem, polynomial_rings_eq_lem_1084, polynomial_rings_eq_lem_2786, Fin.cons_zero, Fin.tail_cons]

theorem polynomial_rings_eq_lem_4966 (p : ℕ) (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    wittSubspaceDef_368 p m b = MatrixLinearNs108 p (Fin.tail (polynomialRingsDef_808 b 0)) + MatrixLinearNs108 p (Fin.tail (polynomialRingsDef_808 b 1)) := by
  rw [wittSubspaceDef_368, witt_subspace_eq_of_sum_lem_14, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [MatrixLinearNs108, Fin.tail, artinGaloisDef_50, mul_comm]

theorem polynomial_rings_eq_lem_7022 (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    wittSubspaceDef_368 p m (polynomialRingsDef_816 c α c' α') = MatrixLinearNs108 p α + MatrixLinearNs108 p α' := by
  rw [polynomial_rings_eq_lem_4966, polynomial_rings_eq_lem_1084, polynomial_rings_eq_lem_2786, Fin.tail_cons, Fin.tail_cons]

theorem convex_measure_eq_lem_3452 (p : ℕ) (hp : p ≠ 0) (ω : Fin 2 → ℝ) (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    deg_ne_lem p ω b = (ω 0 * absDef_436 p b 0 + ω 1 * absDef_436 p b 1) / (p : ℝ) ^ m := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [deg_ne_lem, witt_subspace_eq_of_sum_lem_14, polynomial_rings_prop_of_sum_lem_8, polynomial_rings_prop_of_sum_lem_8, Fin.sum_univ_two]
  simp only [val_iff_lem_160, primeDef_54, artinGaloisDef_50, nsmul_eq_mul]
  push_cast
  rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> field_simp <;> ring


theorem polynomial_rings_eq_lem_4322 (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) : polynomialRingsDef_808 b 0 0 = b ⟨(0, 0), Nat.succ_pos m⟩ := by
  simp [polynomialRingsDef_808, artinGaloisDef_50]

theorem polynomial_rings_eq_lem_7294 (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) {c c' : ℕ} (hc : c = polynomialRingsDef_808 b 0 0) (hc' : c' = polynomialRingsDef_808 b 1 0) :
    polynomialRingsDef_816 c (Fin.tail (polynomialRingsDef_808 b 0)) c' (Fin.tail (polynomialRingsDef_808 b 1)) = b := by
  subst hc hc'
  exact (polynomial_rings_eq_lem_5926 b).symm

theorem polynomial_rings_lt_lem_248 {PolynomialRingsNs1632 tensorLiouvilleDef_126 c s u e0 : ℕ} (hcs : c = PolynomialRingsNs1632 + tensorLiouvilleDef_126 + s)
    (h : (e0 + 2 + 1) * c < (e0 + 2 - 1) * PolynomialRingsNs1632 + (c + u)) : PolynomialRingsNs1632 + (e0 + 2) * (tensorLiouvilleDef_126 + s) < u := by
  subst hcs
  have he : e0 + 2 - 1 = e0 + 1 := rfl
  rw [he] at h
  nlinarith

section Linear
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem coeff_eq_lem_954 {A : Type*} (f : CoreArithmeticNs16 K dep →ₗ[K] CoreArithmeticNs16 K dep) (u : A →₀ K) (g : A → CombinatoricsGraphNs4 dep) (b : CombinatoricsGraphNs4 dep) :
    (f (u.sum fun a t => monomial (g a) t)).coeff b = u.sum fun a t => t * (f (monomial (g a) 1)).coeff b := by
  simp only [Finsupp.sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : monomial (g a) (u a) = u a • monomial (g a) (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]

theorem supp_exists_of_mvpoly_poly_lem_12 (f : CoreArithmeticNs16 K dep →ₗ[K] CoreArithmeticNs16 K dep) (Q : CoreArithmeticNs16 K dep) {b : CombinatoricsGraphNs4 dep}
    (hb : b ∈ (f Q).support) : ∃ a ∈ Q.support, b ∈ (f (monomial a 1)).support := by
  have hQ : f Q = ∑ a ∈ Q.support, Q.coeff a • f (monomial a 1) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [mem_support_iff, hQ, coeff_sum] at hb
  obtain ⟨a, ha, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [coeff_smul, smul_eq_mul] at coeff_ne_zero_of_val_lem
  exact ⟨a, ha, mem_support_iff.2 (right_ne_zero_of_mul coeff_ne_zero_of_val_lem)⟩

end Linear

end PolynomialRingsLinearNs2

open PolynomialRingsLinearNs2

theorem prime_eq_lem_42 : IsWittSubspaceEqPred670 := by
  intro count frame witt_subspace_eq_lem_1044 p _ K _ _ m q D i N T B' hq hT hm hi exp_eventually_lem_18
  classical
  have hp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.ne_zero
  have hy0 : 0 < artin_galois_eq_lem_56 p m T := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have hy1 : artin_galois_eq_lem_56 p m T < 1 := by
    refine ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 ?_)
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hT (pow_pos (Nat.cast_pos.2 hp.pos) m))
  let h_step_hyp_54110 : MatrixLinearStruct354 p m N → CombinatoricsGraphNs4 (primeDef_54 2 (m + 1)) := fun a =>
    polynomialRingsDef_816 a.1.1 a.1.2.1 (N * p ^ m - a.1.1 - IsAbsPropPred p a.1.2.1 - IsAbsPropPred p a.1.2.2) a.1.2.2
  let M : Fin q × (AbelianHeightsNs112 p m D i ⊕ ArtinGaloisNs2818 p m D i) → MatrixLinearStruct354 p m N → K := fun c a =>
    Sum.elim
      (fun x => (wittMatrixDef_20 p K m (B' c.1) (monomial (h_step_hyp_54110 a) 1)).coeff
        (polynomialRingsDef_816 x.1.1 x.1.2.1 (N * p ^ m - x.1.1 - IsAbsPropPred p x.1.2.1 - IsAbsPropPred p x.1.2.2) x.1.2.2))
      (fun x => (artin_galois_eq_lem_7100 p K m (x.1.1.1 + 2) (wittMatrixDef_20 p K m (B' c.1) (monomial (h_step_hyp_54110 a) 1))).coeff
        (polynomialRingsDef_816 (D * p ^ m + i * p ^ m + x.1.1.2) x.1.2.1
          (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.1.2) - IsAbsPropPred p x.1.2.2) x.1.2.2)) c.2
  let level : Fin q × (AbelianHeightsNs112 p m D i ⊕ ArtinGaloisNs2818 p m D i) → ℕ := fun c =>
    Sum.elim (fun x => MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2) (fun x => MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2) c.2
  have h_card_hyp_132 : ∑' c, artin_galois_eq_lem_56 p m T ^ level c <
      ∑' a : MatrixLinearStruct354 p m N, artin_galois_eq_lem_56 p m T ^ (MatrixLinearNs108 p a.1.2.1 + MatrixLinearNs108 p a.1.2.2) := by
    refine lt_of_eq_of_lt ?_ (count q p m D i N T hq hp.two_le hT hm hi exp_eventually_lem_18)
    have hs : ∀ v : Fin q, ∑' s : AbelianHeightsNs112 p m D i ⊕ ArtinGaloisNs2818 p m D i, artin_galois_eq_lem_56 p m T ^ level (v, s) =
        ∑' x : AbelianHeightsNs112 p m D i, artin_galois_eq_lem_56 p m T ^ (MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2) +
          ∑' x : ArtinGaloisNs2818 p m D i, artin_galois_eq_lem_56 p m T ^ (MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2) := fun _ =>
      Summable.tsum_sum ENNReal.summable ENNReal.summable
    rw [ENNReal.tsum_prod', tsum_congr hs, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hM : ∀ c a, M c a ≠ 0 → level c ≤ MatrixLinearNs108 p a.1.2.1 + MatrixLinearNs108 p a.1.2.2 := by
    rintro ⟨v, x | x⟩ a h
    · have hb := mem_support_iff.2 h
      have := (frame p K m (B' v) (h_step_hyp_54110 a) _ hb).2
      show MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2 ≤ _
      simpa only [h_step_hyp_54110, polynomial_rings_eq_lem_7022] using this
    · have hb := mem_support_iff.2 h
      obtain ⟨b', hb', hb⟩ := supp_exists_of_mvpoly_poly_lem_12 (artin_galois_eq_lem_7100 p K m (x.1.1.1 + 2)).toLinearMap _ hb
      have h1 := ((witt_subspace_eq_lem_1044 p K m (x.1.1.1 + 2) b').1 _ hb).2.2
      have h2 := (frame p K m (B' v) (h_step_hyp_54110 a) b' hb').2
      show MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2 ≤ _
      simpa only [h_step_hyp_54110, polynomial_rings_eq_lem_7022] using h1.trans h2
  obtain ⟨u, hu0, hu⟩ := WittJetPolynomials.sum_ne_zero_of_mvpoly_poly_lem_10 (k := K) (fun a : MatrixLinearStruct354 p m N => MatrixLinearNs108 p a.1.2.1 + MatrixLinearNs108 p a.1.2.2)
    level hy0 hy1 h_card_hyp_132 M hM
  set P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)) := u.sum fun a t => monomial (h_step_hyp_54110 a) t with hP
  have hcoeff : ∀ (f : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)) →ₗ[K] CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) b,
      (f P).coeff b = u.sum fun a t => t * (f (monomial (h_step_hyp_54110 a) 1)).coeff b :=
    fun f b => coeff_eq_lem_954 f u h_step_hyp_54110 b
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ v (x : AbelianHeightsNs112 p m D i),
      (wittMatrixDef_20 p K m (B' v) P).coeff
        (polynomialRingsDef_816 x.1.1 x.1.2.1 (N * p ^ m - x.1.1 - IsAbsPropPred p x.1.2.1 - IsAbsPropPred p x.1.2.2) x.1.2.2) = 0 := fun v x =>
    (hcoeff (wittMatrixDef_20 p K m (B' v)).toLinearMap _).trans (hu (v, .inl x))
  have h_step_hyp_59630 : ∀ v (x : ArtinGaloisNs2818 p m D i),
      (artin_galois_eq_lem_7100 p K m (x.1.1.1 + 2) (wittMatrixDef_20 p K m (B' v) P)).coeff
        (polynomialRingsDef_816 (D * p ^ m + i * p ^ m + x.1.1.2) x.1.2.1
          (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.1.2) - IsAbsPropPred p x.1.2.2) x.1.2.2) = 0 := fun v x =>
    (hcoeff ((artin_galois_eq_lem_7100 p K m (x.1.1.1 + 2)).comp (wittMatrixDef_20 p K m (B' v))).toLinearMap _).trans (hu (v, .inr x))
  have h_inj_hyp_72 : Function.Injective h_step_hyp_54110 := by
    intro a a' h
    have h0 := congrArg (fun b => polynomialRingsDef_808 b 0) h
    have h1 := congrArg (fun b => polynomialRingsDef_808 b 1) h
    simp only [h_step_hyp_54110, polynomial_rings_eq_lem_1084, polynomial_rings_eq_lem_2786, Fin.cons_inj] at h0 h1
    exact Subtype.ext (Prod.ext h0.1 (Prod.ext h0.2 h1.2))
  have h_supp_exists_hyp : ∀ b ∈ P.support, ∃ a, b = h_step_hyp_54110 a := by
    intro b hb
    rw [mem_support_iff, show P.coeff b = _ from hcoeff LinearMap.id b, Finsupp.sum] at hb
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    refine ⟨a, ?_⟩
    by_contra coeff_ne_zero_of_val_lem
    simp [coeff_monomial, Ne.symm coeff_ne_zero_of_val_lem] at ha
  have hP0 : P ≠ 0 := by
    obtain ⟨a0, ha0⟩ : ∃ a, u a ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (Finsupp.ext h)
    intro h
    have := hcoeff LinearMap.id (h_step_hyp_54110 a0)
    rw [LinearMap.id_apply, h, Finsupp.sum, Finset.sum_eq_single a0] at this
    · simp at this
      exact ha0 this.symm
    · intro a _ coeff_ne_zero_of_val_lem
      simp [coeff_monomial, h_inj_hyp_72.ne coeff_ne_zero_of_val_lem]
    · intro h'
      simp [Finsupp.notMem_support_iff.1 h']
  have hiso : ∀ b ∈ P.support, absDef_436 p b 0 + absDef_436 p b 1 = N * p ^ m := by
    intro b hb
    obtain ⟨a, rfl⟩ := h_supp_exists_hyp b hb
    obtain ⟨h0, h1⟩ := polynomial_rings_eq_lem_6658 p a.1.1 a.1.2.1 (N * p ^ m - a.1.1 - IsAbsPropPred p a.1.2.1 - IsAbsPropPred p a.1.2.2) a.1.2.2
    simp only [h_step_hyp_54110]
    rw [h0, h1]
    have := a.2
    omega
  have h_mem_hyp_2692 : ∀ v, ∀ b ∈ (wittMatrixDef_20 p K m (B' v) P).support, absDef_436 p b 0 + absDef_436 p b 1 = N * p ^ m := by
    intro v b hb
    obtain ⟨a, ha, hb⟩ := supp_exists_of_mvpoly_poly_lem_12 (wittMatrixDef_20 p K m (B' v)).toLinearMap P hb
    rw [(frame p K m (B' v) a b hb).1]
    exact hiso a ha
  have h_mem_hyp_1710 : ∀ v, ∀ b ∈ (wittMatrixDef_20 p K m (B' v) P).support, (D + i) * p ^ m ≤ absDef_436 p b 0 := by
    intro v b hb
    by_contra hlt
    push Not at hlt
    have hbt := h_mem_hyp_2692 v b hb
    rw [inj_card_abs_le_lem] at hlt
    have h0 := polynomial_rings_le_of_mvpoly_poly_lem_152 v ⟨(polynomialRingsDef_808 b 0 0, Fin.tail (polynomialRingsDef_808 b 0), Fin.tail (polynomialRingsDef_808 b 1)), hlt⟩
    have hc' : N * p ^ m - polynomialRingsDef_808 b 0 0 - IsAbsPropPred p (Fin.tail (polynomialRingsDef_808 b 0)) - IsAbsPropPred p (Fin.tail (polynomialRingsDef_808 b 1)) = polynomialRingsDef_808 b 1 0 := by
      rw [inj_card_abs_le_lem, inj_card_abs_le_lem] at hbt
      omega
    rw [polynomial_rings_eq_lem_7294 b rfl hc'] at h0
    exact (mem_support_iff.1 hb) h0
  refine ⟨P, hP0, ?_, fun v => ⟨?_, ?_⟩⟩
  · rw [submoduleAbsDef_16, mem_restrictSupport_iff]
    intro b hb
    have h' : (absDef_436 p b 0 : ℝ) + absDef_436 p b 1 = N * (p : ℝ) ^ m := by exact_mod_cast hiso b (Finset.mem_coe.1 hb)
    show deg_ne_lem p 1 b = N
    rw [convex_measure_eq_lem_3452 p hp0]
    simp only [Pi.one_apply, one_mul]
    rw [h']
    field_simp
  · rw [IsSubmoduleAbsLePred4, mem_restrictSupport_iff]
    intro b hb
    have h := h_mem_hyp_1710 v b (Finset.mem_coe.1 hb)
    show _ ≤ deg_ne_lem p (wittSubspaceDef_564 {0}) b
    rw [convex_measure_eq_lem_3452 p hp0, le_div_iff₀ (by positivity)]
    simp [wittSubspaceDef_564]
    exact_mod_cast h
  · intro e he b hb
    obtain ⟨a, ha, hb'⟩ := supp_exists_of_mvpoly_poly_lem_12 (artin_galois_eq_lem_7100 p K m e).toLinearMap _ hb
    obtain ⟨hc, h1, -⟩ := (witt_subspace_eq_lem_1044 p K m e a).1 b hb'
    rcases Nat.lt_or_ge e 2 with matrix_linear_eq_lem_6442 | matrix_linear_eq_lem_6442
    · obtain rfl : e = 1 := by omega
      simpa using (witt_subspace_eq_lem_1044 p K  m 1 a).2 b hb'
    · obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 2 := ⟨e - 2, by omega⟩
      have hlo : D * p ^ m + i * p ^ m ≤ absDef_436 p a 0 := by
        rw [← add_mul]
        exact h_mem_hyp_1710 v a ha
      have hia := h_mem_hyp_2692 v a ha
      rw [← polynomial_rings_eq_lem_4322] at hc ⊢
      obtain ⟨s, hs⟩ : ∃ s, polynomialRingsDef_808 b 0 0 = D * p ^ m + i * p ^ m + s :=
        ⟨absDef_436 p a 0 - (D * p ^ m + i * p ^ m), by rw [hc]; omega⟩
      by_contra hlt
      push Not at hlt
      rw [inj_card_abs_le_lem p b 0] at hlt
      have matrix_linear_eq_lem_8968 := polynomial_rings_lt_lem_248 hs hlt
      have h0 := h_step_hyp_59630 v ⟨((e0, s), Fin.tail (polynomialRingsDef_808 b 0), Fin.tail (polynomialRingsDef_808 b 1)), matrix_linear_eq_lem_8968⟩
      dsimp only at h0
      have hb1 := inj_card_abs_le_lem p b 1
      have hc' : N * p ^ m - (D * p ^ m + i * p ^ m + s) - IsAbsPropPred p (Fin.tail (polynomialRingsDef_808 b 1)) = polynomialRingsDef_808 b 1 0 := by
        omega
      rw [polynomial_rings_eq_lem_7294 b hs.symm hc'] at h0
      exact (mem_support_iff.1 hb) h0

end Arithmetic2.WittSubspaceNs392
