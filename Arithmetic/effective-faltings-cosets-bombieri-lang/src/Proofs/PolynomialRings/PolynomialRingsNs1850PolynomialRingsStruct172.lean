module
public import Proofs.WittSubspace.EffectiveFormTangent2
public import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1850
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]

abbrev PolynomialRingsStruct172 (ι : Type) (T : Finset ι) (r : ℕ) : Type :=
  {i : ι // i ∉ T} ⊕ (Fin (r + 1) × Fin (r + 1) × Bool)

def polynomialRingsDef_76 (T : Finset ι) (r : ℕ) (i : ι) : T ⊕ PolynomialRingsStruct172 ι T r :=
  if h : i ∈ T then .inl ⟨i, h⟩ else .inr (.inl ⟨i, h⟩)

def mvpolyPolyAbsDef_22 (T : Finset ι) {r : ℕ} (b l : Fin (r + 1)) (β : Bool) : T ⊕ PolynomialRingsStruct172 ι T r :=
  .inr (.inr (b, l, β))

open Classical in
def mvpolyPolyAbsDef_44 (T : Finset ι) (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) {r : ℕ} (wittSubspaceDef_1026 : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) : PolynomialRingsStruct172 ι T r → MvPolynomial (T ⊕ PolynomialRingsStruct172 ι T r) ℤ
  | .inl i => rename (polynomialRingsDef_76 T r) (mvpoly_poly_fld_6 i)
  | .inr (b, l, false) => if z b = 0 then X (mvpolyPolyAbsDef_22 T b l false) else
      X (polynomialRingsDef_76 T r (wittSubspaceDef_1026 b)) * X (mvpolyPolyAbsDef_22 T b l false) - X (polynomialRingsDef_76 T r (wittSubspaceDef_1026 l))
  | .inr (b, l, true) => X (mvpolyPolyAbsDef_22 T b l true) - 1 - X (mvpolyPolyAbsDef_22 T b l false)

def absAbsDef_6 (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F) : T ⊕ PolynomialRingsStruct172 ι T r → F
  | .inl t => x t
  | .inr (.inl i) => x i
  | .inr (.inr (b, l, false)) => z l / z b
  | .inr (.inr (b, l, true)) => 1 + z l / z b

def absDef_472 (T : Finset ι) {r : ℕ} (v : T → ι → F) (wittSubspaceDef_1026 : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) (s : T) : T ⊕ PolynomialRingsStruct172 ι T r → F
  | .inl t => if s = t then 1 else 0
  | .inr (.inl i) => v s i
  | .inr (.inr (b, l, _)) => (v s (wittSubspaceDef_1026 l) - z l / z b * v s (wittSubspaceDef_1026 b)) / z b

omit [Fintype ι] in
private theorem polynomial_rings_eq_lem_2734 (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F)
    (i : ι) : absAbsDef_6 T x z (polynomialRingsDef_76 T r i) = x i := by
  unfold polynomialRingsDef_76; split_ifs <;> rfl

omit [Fintype ι] in
private theorem polynomial_rings_eq_lem_1272 (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F) :
    absAbsDef_6 T x z ∘ polynomialRingsDef_76 T r = x :=
  funext (polynomial_rings_eq_lem_2734 T x z)

omit [Fintype ι] in
private theorem inj_ne_lem_4 (T : Finset ι) (r : ℕ) : Function.Injective (polynomialRingsDef_76 T r) := by
  intro i j h
  unfold polynomialRingsDef_76 at h
  split_ifs at h <;> simp_all

omit [Fintype ι] in
private theorem polynomial_rings_ne_lem_24 (T : Finset ι) (r : ℕ) (i : ι)
    (k : Fin (r + 1) × Fin (r + 1) × Bool) : polynomialRingsDef_76 T r i ≠ .inr (.inr k) := by
  unfold polynomialRingsDef_76; split_ifs <;> simp

omit [Fintype ι] in
private theorem polynomial_rings_eq_lem_7322 (T : Finset ι) (r : ℕ) (t : T) : polynomialRingsDef_76 T r (t : ι) = .inl t := by
  simp [polynomialRingsDef_76, t.2]

omit [Fintype ι] in
private theorem polynomial_rings_eq_lem_326 (T : Finset ι) (r : ℕ) (i : {i : ι // i ∉ T}) :
    polynomialRingsDef_76 T r (i : ι) = .inr (.inl i) := by
  simp [polynomialRingsDef_76, i.2]

omit [Fintype ι] in
private theorem polynomial_rings_eq_lem_4066 (T : Finset ι) {r : ℕ} (v : T → ι → F) (wittSubspaceDef_1026 : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0) (s : T) (i : ι) :
    absDef_472 T v wittSubspaceDef_1026 z s (polynomialRingsDef_76 T r i) = v s i := by
  unfold polynomialRingsDef_76
  split_ifs with h
  · exact (hv1 s ⟨i, h⟩).symm
  · rfl

private theorem deriv_eq_zero_of_mvpoly_poly_lem_52 {σ τ : Type} (f : σ → τ) (k : τ) (hk : ∀ i, f i ≠ k)
    (p : MvPolynomial σ ℤ) : pderiv k (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a h => simp [Derivation.leibniz, h, hk a]

private theorem mvpoly_poly_deriv_eq_lem_156 {σ : Type} [DecidableEq σ] (y : σ → F) (j k : σ) :
    aeval y (pderiv j (X k : MvPolynomial σ ℤ)) = if k = j then 1 else 0 := by
  rw [pderiv_X, Pi.single_apply]; split_ifs <;> simp

omit [Fintype ι] in
private theorem deriv_eq_of_mvpoly_poly_lem_204 (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (P : MvPolynomial ι ℤ) (t : T) :
    aeval (absAbsDef_6 T x z) (pderiv (.inl t) (rename (polynomialRingsDef_76 T r) P)) =
      aeval x (pderiv (t : ι) P) := by
  rw [← polynomial_rings_eq_lem_7322 T r t, pderiv_rename (inj_ne_lem_4 T r), aeval_rename, polynomial_rings_eq_lem_1272]

omit [Fintype ι] in
private theorem deriv_eq_of_mvpoly_poly_lem_178 (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (P : MvPolynomial ι ℤ) (k : {i : ι // i ∉ T}) :
    aeval (absAbsDef_6 T x z) (pderiv (.inr (.inl k)) (rename (polynomialRingsDef_76 T r) P)) =
      aeval x (pderiv (k : ι) P) := by
  rw [← polynomial_rings_eq_lem_326 T r k, pderiv_rename (inj_ne_lem_4 T r), aeval_rename,
    polynomial_rings_eq_lem_1272]

omit [Fintype ι] in
private theorem deriv_eq_zero_of_mvpoly_poly_lem_46 (T : Finset ι) {r : ℕ} (P : MvPolynomial ι ℤ)
    (k : Fin (r + 1) × Fin (r + 1) × Bool) :
    pderiv (.inr (.inr k)) (rename (polynomialRingsDef_76 T r) P) = 0 :=
  deriv_eq_zero_of_mvpoly_poly_lem_52 _ _ (fun i => polynomial_rings_ne_lem_24 T r i k) P

theorem polynomial_rings_prop_of_mvpoly_poly_lem_562 (T : Finset ι) (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x) {r : ℕ} (wittSubspaceDef_1026 : Fin (r + 1) → ι) (z : Fin (r + 1) → F)
    (hxc : ∀ l, x (wittSubspaceDef_1026 l) = z l) (v : T → ι → F)
    (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0)
    (core_arithmetic_eq_lem_15176 : ∀ s, ∀ i ∉ T, ∑ j, v s j * aeval x (pderiv j (mvpoly_poly_fld_6 i)) = 0) :
    Arithmetic2.V.EffectiveForm.Tangent2 (mvpolyPolyAbsDef_44 T mvpoly_poly_fld_6 wittSubspaceDef_1026 z) (absAbsDef_6 T x z) (absDef_472 T v wittSubspaceDef_1026 z) := by
  have hcomp := polynomial_rings_eq_lem_1272 T (r := r) x z
  refine ⟨?_, ?_, fun s t => rfl, ?_⟩
  · rintro (i | ⟨b, l, _ | _⟩)
    · simp [mvpolyPolyAbsDef_44, aeval_rename, hcomp, hx.1 i i.2]
    · by_cases hb : z b = 0
      · simp [mvpolyPolyAbsDef_44, hb, mvpolyPolyAbsDef_22, absAbsDef_6]
      · simp only [mvpolyPolyAbsDef_44, hb, ↓reduceIte, map_sub, map_mul, aeval_X, polynomial_rings_eq_lem_2734, hxc,
          mvpolyPolyAbsDef_22]
        change z b * (z l / z b) - z l = 0
        rw [mul_div_cancel₀ _ hb, sub_self]
    · simp [mvpolyPolyAbsDef_44, mvpolyPolyAbsDef_22, absAbsDef_6]
  · intro diff_det_eq_of_matrix_lem_6
    obtain ⟨u, hu, h_det_hyp_42⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr diff_det_eq_of_matrix_lem_6
    apply hu
    have artin_galois_le_lem_3434 : ∀ j,
        ∑ k, aeval (absAbsDef_6 T x z) (pderiv (.inr k) (mvpolyPolyAbsDef_44 T mvpoly_poly_fld_6 wittSubspaceDef_1026 z j)) * u k = 0 :=
      fun j => by simpa [Matrix.mulVec, dotProduct] using congrFun h_det_hyp_42 j
    have tensorLiouvilleDef_128 : ∀ i, u (.inl i) = 0 := by
      have hw := hx.2 (fun l => if h : l ∈ T then 0 else u (.inl ⟨l, h⟩))
        (fun l hl => by simp [hl])
        (fun i hi => by
          have h := artin_galois_le_lem_3434 (.inl ⟨i, hi⟩)
          rw [Fintype.sum_sum_type] at h
          simp only [mvpolyPolyAbsDef_44, deriv_eq_of_mvpoly_poly_lem_178, deriv_eq_zero_of_mvpoly_poly_lem_46, map_zero, zero_mul,
            Finset.sum_const_zero, add_zero] at h
          rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
            Finset.sum_eq_zero (fun k _ => by simp [k.2]), zero_add, ← h]
          exact Fintype.sum_equiv (Equiv.refl _) _ _ fun k => by simp [k.2, mul_comm])
      intro i
      simpa [i.2] using congrFun hw i
    have hquot : ∀ b l, u (.inr (b, l, false)) = 0 := by
      intro b l
      have h := artin_galois_le_lem_3434 (.inr (b, l, false))
      rw [Fintype.sum_sum_type] at h
      by_cases hb : z b = 0
      · simpa [mvpolyPolyAbsDef_44, hb, mvpolyPolyAbsDef_22, -pderiv_X, mvpoly_poly_deriv_eq_lem_156, tensorLiouvilleDef_128] using h
      · simpa [mvpolyPolyAbsDef_44, hb, mvpolyPolyAbsDef_22, -pderiv_X, mvpoly_poly_deriv_eq_lem_156, Derivation.leibniz, tensorLiouvilleDef_128,
          polynomial_rings_ne_lem_24, polynomial_rings_eq_lem_2734, hxc] using h
    have hshift : ∀ b l, u (.inr (b, l, true)) = 0 := by
      intro b l
      have h := artin_galois_le_lem_3434 (.inr (b, l, true))
      rw [Fintype.sum_sum_type] at h
      simpa [mvpolyPolyAbsDef_44, mvpolyPolyAbsDef_22, -pderiv_X, mvpoly_poly_deriv_eq_lem_156, tensorLiouvilleDef_128, hquot, Finset.sum_sub_distrib,
        sub_mul] using h
    funext j
    rcases j with i | ⟨b, l, _ | _⟩
    · exact tensorLiouvilleDef_128 i
    · exact hquot b l
    · exact hshift b l
  · intro s j
    rcases j with i | ⟨b, l, _ | _⟩
    · simp only [mvpolyPolyAbsDef_44]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [deriv_eq_of_mvpoly_poly_lem_204, deriv_eq_of_mvpoly_poly_lem_178, deriv_eq_zero_of_mvpoly_poly_lem_46, map_zero,
        mul_zero, Finset.sum_const_zero, add_zero]
      have h := core_arithmetic_eq_lem_15176 s i i.2
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at h
      rw [← h]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun t _ => ?_
        rw [hv1]
        rfl
      · exact Fintype.sum_equiv (Equiv.refl _) _ _ fun k => rfl
    · by_cases hb : z b = 0
      · simp [mvpolyPolyAbsDef_44, hb, mvpolyPolyAbsDef_22, -pderiv_X, mvpoly_poly_deriv_eq_lem_156, absDef_472]
      · simp only [mvpolyPolyAbsDef_44, hb, ↓reduceIte, mvpolyPolyAbsDef_22, map_sub, Derivation.leibniz, smul_eq_mul,
          map_add, map_mul, aeval_X, polynomial_rings_eq_lem_2734, hxc, mvpoly_poly_deriv_eq_lem_156, mul_ite, mul_one,
          mul_zero, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, polynomial_rings_eq_lem_4066 T v wittSubspaceDef_1026 z hv1]
        change (v s (wittSubspaceDef_1026 l) - z l / z b * v s (wittSubspaceDef_1026 b)) / z b * z b + v s (wittSubspaceDef_1026 b) * (z l / z b) -
          v s (wittSubspaceDef_1026 l) = 0
        field_simp
        ring
    · simp [mvpolyPolyAbsDef_44, mvpolyPolyAbsDef_22, -pderiv_X, mvpoly_poly_deriv_eq_lem_156, absDef_472, mul_sub,
        Finset.sum_sub_distrib]

omit [Fintype ι] in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_918 (T : Finset ι) (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) {m : ℕ}
    (hm : ∀ i ∉ T, Bounded2 m (mvpoly_poly_fld_6 i)) {r : ℕ} (wittSubspaceDef_1026 : Fin (r + 1) → ι) (z : Fin (r + 1) → F)
    (j : PolynomialRingsStruct172 ι T r) : Bounded2 (m + 3) (mvpolyPolyAbsDef_44 T mvpoly_poly_fld_6 wittSubspaceDef_1026 z j) := by
  rcases j with i | ⟨b, l, _ | _⟩
  · exact ((hm i i.2).rename _).mono (by omega)
  · by_cases hb : z b = 0
    · simp only [mvpolyPolyAbsDef_44, hb, ↓reduceIte]
      exact (mvpoly_poly_inj_le_lem_8 _).mono (by omega)
    · simp only [mvpolyPolyAbsDef_44, hb, ↓reduceIte]
      exact (((mvpoly_poly_inj_le_lem_8 _).mul (mvpoly_poly_inj_le_lem_8 _)).core_arithmetic_prop_lem_12 ((mvpoly_poly_inj_le_lem_8 _).mono (by norm_num))).mono
        (by omega)
  · exact (((mvpoly_poly_inj_le_lem_8 _).core_arithmetic_prop_lem_12 (mvpoly_poly_eq_lem_34 1)).core_arithmetic_prop_lem_12 ((mvpoly_poly_inj_le_lem_8 _).mono (by norm_num))).mono
      (by omega)

theorem card_eq_lem_116 (T : Finset ι) (r : ℕ) :
    Fintype.card (T ⊕ PolynomialRingsStruct172 ι T r) = Fintype.card ι + 2 * (r + 1) ^ 2 := by
  have hT := Finset.card_le_univ T
  have hr : (r + 1) * ((r + 1) * 2) = 2 * (r + 1) ^ 2 := by ring
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_coe, Fintype.card_subtype_compl]
  omega

end Corollaries.GeneratedCotangent.PolynomialRingsNs1850
