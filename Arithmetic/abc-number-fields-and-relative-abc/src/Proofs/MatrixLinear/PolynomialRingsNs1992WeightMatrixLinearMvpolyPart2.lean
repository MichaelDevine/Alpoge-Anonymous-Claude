import Proofs.MatrixLinear.PolynomialRingsNs1992WittSubspaceStruct322Part2
import Proofs.MatrixLinear.PolynomialRingsNs1992MvpolyPolySubmodulePart3

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992

section Weight

variable {φ S : Type} [CommRing S] (u : φ → ℕ)

private theorem matrix_linear_prop_of_mvpoly_poly_lem_440 {p q : MvPolynomial φ S} {y : ℕ} (hp : PolynomialRingsNs1378 u p y)
    (hq : PolynomialRingsNs1378 u q y) :
    PolynomialRingsNs1378 u (p + q) y := by
  classical
  intro b hb
  rcases Finset.mem_union.1 (MvPolynomial.support_add hb) with h | h
  exacts [hp b h, hq b h]

private theorem matrix_linear_prop_of_mvpoly_poly_lem_128 {p q : MvPolynomial φ S} {y y' : ℕ} (hp : PolynomialRingsNs1378 u p y)
    (hq : PolynomialRingsNs1378 u q y') :
    PolynomialRingsNs1378 u (p * q) (y + y') := by
  classical
  intro b hb
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hb)
  rw [map_add]
  exact add_le_add (hp c hc) (hq d hd)

private theorem matrix_linear_prop_of_mvpoly_poly_lem_196 {p : MvPolynomial φ S} {y y' : ℕ} (hp : PolynomialRingsNs1378 u p y) (h : y ≤ y') :
    PolynomialRingsNs1378 u p y' :=
  fun b hb => (hp b hb).trans h

private theorem mvpoly_poly_supp_eq_lem_2 (c : S) : PolynomialRingsNs1378 u (C c : MvPolynomial φ S) 0 := by
  classical
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

private theorem matrix_linear_prop_of_mvpoly_poly_lem_236 {p : MvPolynomial φ S} {y : ℕ} (hp : PolynomialRingsNs1378 u p y) (n : ℕ) :
    PolynomialRingsNs1378 u (p ^ n) (n * y) := by
  induction n with
  | zero => simpa using mvpoly_poly_supp_eq_lem_2 u (1 : S)
  | succ n ih => simpa [pow_succ, add_mul] using matrix_linear_prop_of_mvpoly_poly_lem_128 u ih hp

private theorem mvpoly_poly_eq_lem_768 (v : φ) : PolynomialRingsNs1378 u (X v : MvPolynomial φ S) (u v) := by
  classical
  intro b hb
  have hX : (X v : MvPolynomial φ S) = monomial (Finsupp.single v 1) 1 := rfl
  rw [hX] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem sum_prop_of_abs_lem {ι : Type} (s : Finset ι) (p : ι → MvPolynomial φ S) {y : ℕ}
    (hp : ∀ i ∈ s, PolynomialRingsNs1378 u (p i) y) : PolynomialRingsNs1378 u (∑ i ∈ s, p i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro b hb; simp at hb
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact matrix_linear_prop_of_mvpoly_poly_lem_440 u (hp i (Finset.mem_insert_self _ _))
        (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

private theorem matrix_linear_prop_of_mvpoly_poly_lem_374 (v : φ) (core_arithmetic_eq_lem_15176 : 0 < u v) {q : MvPolynomial φ S}
    (hq : PolynomialRingsNs1378 u (q - X v) (u v - 1)) (a : ℕ) : PolynomialRingsNs1378 u (q ^ a - X v ^ a) (a * u v - 1) := by
  obtain ⟨w', hw'⟩ : ∃ w', u v = w' + 1 := ⟨u v - 1, by omega⟩
  have hq' : q = (q - X v) + X v := by ring
  rw [hq', add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
  refine sum_prop_of_abs_lem u _ _ fun m hm => ?_
  have hm : m + 1 ≤ a := Finset.mem_range.1 hm
  obtain ⟨k, rfl⟩ : ∃ k, a = m + 1 + k := ⟨a - (m + 1), by omega⟩
  have h1 := matrix_linear_prop_of_mvpoly_poly_lem_128 u (matrix_linear_prop_of_mvpoly_poly_lem_128 u (matrix_linear_prop_of_mvpoly_poly_lem_236 u hq (m + 1))
      (matrix_linear_prop_of_mvpoly_poly_lem_236 u (mvpoly_poly_eq_lem_768 u v) (m + 1 + k - (m + 1))))
    (by simpa using mvpoly_poly_supp_eq_lem_2 u ((m + 1 + k).choose (m + 1) : S))
  refine matrix_linear_prop_of_mvpoly_poly_lem_196 u (by simpa using h1) ?_
  rw [hw']
  simp only [Nat.add_sub_cancel]
  apply Nat.le_sub_of_add_le
  nlinarith

end Weight

section Abstract

variable {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]

private theorem matrix_linear_le_of_submodule_lem_38 (T : Submodule R A) (F : ℕ → Submodule R A) (g : ℕ) (hg : 0 < g)
    (hmul : ∀ y y', F y * F y' ≤ F (y + y')) (hmono : ∀ {y y'}, y ≤ y' → F y ≤ F y')
    (hT : ∀ n, T ^ n ≤ F (n * g)) (n : ℕ) :
    (T ⊔ F (g - 1)) ^ (n + 1) ≤ T ^ (n + 1) ⊔ F ((n + 1) * g - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n + 1 + 1) * g = (n + 1) * g + g := by rw [add_mul, one_mul]
    have h_step_hyp_8726 : T ≤ F g := by simpa using hT 1
    have hgn : g ≤ (n + 1) * g := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans (Submodule.mul_le.2 fun x hx y hy => ?_)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, ht, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    have e1 : p * t ∈ T ^ (n + 1 + 1) := by rw [pow_succ]; exact Submodule.mul_mem_mul hp ht
    have e2 : p * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul (hT _ hp) hc))
    have matrix_linear_eq_lem_9940 : q * t ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq (h_step_hyp_8726 ht)))
    have matrix_linear_eq_lem_662 : q * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq hc))
    rw [mul_add (p + q) t c, add_mul p q t, add_mul p q c]
    exact add_mem (add_mem (Submodule.mem_sup_left e1) (Submodule.mem_sup_right matrix_linear_eq_lem_9940))
      (add_mem (Submodule.mem_sup_right e2) (Submodule.mem_sup_right matrix_linear_eq_lem_662))

end Abstract

section Ring

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]

private def mvpolyPolyMvpolyDef_350 (h_step_hyp_36816 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (MvPolynomial.mapAlgHom Polynomial.CAlgHom).comp h_step_hyp_36816

private def mvpolyPolyMvpolyDef_250 (h_step_hyp_36816 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    Polynomial (MvPolynomial φ L) →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  Polynomial.eval₂AlgHom (mvpolyPolyMvpolyDef_350 h_step_hyp_36816) (C Polynomial.X) fun _ => Commute.all _ _

private def mvpolyPolyMvpolyDef_228 (h_step_hyp_36816 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₗ[K] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (LinearMap.mulLeft K (C Polynomial.X)).comp ((mvpolyPolyMvpolyDef_350 h_step_hyp_36816).restrictScalars K).toLinearMap

private def mvpolyPolySubmoduleDef_22 (h_step_hyp_36816 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))
    (U : Submodule K (MvPolynomial φ L)) :
    Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
  Submodule.span _ (U.map (mvpolyPolyMvpolyDef_228 h_step_hyp_36816) : Set (MvPolynomial φ (Polynomial (MvPolynomial φ L))))

variable (h_step_hyp_36816 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))

private theorem mvpoly_poly_eq_lem_976 (q : MvPolynomial φ L) : mvpolyPolyMvpolyDef_350 h_step_hyp_36816 q =
    MvPolynomial.map Polynomial.C (h_step_hyp_36816 q) := rfl

private theorem mvpoly_poly_eq_lem_1516 (q : MvPolynomial φ L) : mvpolyPolyMvpolyDef_250 h_step_hyp_36816 (Polynomial.C q) =
    mvpolyPolyMvpolyDef_350 h_step_hyp_36816 q := by
  simp [mvpolyPolyMvpolyDef_250]

private theorem poly_eq_of_mvpoly_lem_10 (q : MvPolynomial φ L) :
    mvpolyPolyMvpolyDef_250 h_step_hyp_36816 (Polynomial.monomial 1 q) = C Polynomial.X * mvpolyPolyMvpolyDef_350 h_step_hyp_36816 q := by
  simp [mvpolyPolyMvpolyDef_250, mul_comm]

private theorem poly_mem_of_mvpoly_lem_6 {U : Submodule K (MvPolynomial φ L)} {q : MvPolynomial φ L} (hq : q ∈ U) :
    C Polynomial.X * mvpolyPolyMvpolyDef_350 h_step_hyp_36816 q ∈ mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U :=
  Submodule.subset_span ⟨q, hq, rfl⟩

private theorem matrix_linear_eq_of_mvpoly_poly_lem_58 {U : Submodule K (MvPolynomial φ L)} (hU : U.FG) : (mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U).FG := by
  obtain ⟨S, hS⟩ := hU.map (mvpolyPolyMvpolyDef_228 h_step_hyp_36816)
  refine ⟨S, ?_⟩
  rw [mvpolyPolySubmoduleDef_22, ← hS, Submodule.span_span_of_tower K]

variable (w : φ → ℕ) (g : ℕ)

private theorem mvpoly_poly_exists_lem_24 {U : Submodule K (MvPolynomial φ L)}
    (hU : Ideal.span (U : Set (MvPolynomial φ L)) = ⊤) :
    ∃ y, (C Polynomial.X : MvPolynomial φ (Polynomial (MvPolynomial φ L))) ∈ mvpolyPolySubmoduleDef_2 w g
        (mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U) y := by
  classical
  have hbound : ∀ q : MvPolynomial φ (MvPolynomial φ L), ∃ y, PolynomialRingsNs1378 w q y :=
    fun q => ⟨q.support.sup (weight w), fun b hb => Finset.le_sup hb⟩
  let J : Ideal (MvPolynomial φ L) :=
    { carrier := {q | ∃ y, C Polynomial.X * mvpolyPolyMvpolyDef_350 h_step_hyp_36816 q ∈ mvpolyPolySubmoduleDef_2 w g (mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U) y}
      add_mem' := by
        rintro q q' ⟨y, hy⟩ ⟨y', hy'⟩
        refine ⟨y + y', ?_⟩
        rw [map_add, mul_add]
        exact add_mem (matrix_linear_le_lem_1972 _ _ _ (Nat.le_add_right _ _) hy)
          (matrix_linear_le_lem_1972 _ _ _ (Nat.le_add_left _ _) hy')
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c q ⟨y, hy⟩
        obtain ⟨y', hy'⟩ := hbound (h_step_hyp_36816 c)
        refine ⟨y' + y, ?_⟩
        have e : C Polynomial.X * mvpolyPolyMvpolyDef_350 h_step_hyp_36816 (c • q) =
            mvpolyPolyMvpolyDef_350 h_step_hyp_36816 c * (C Polynomial.X * mvpolyPolyMvpolyDef_350 h_step_hyp_36816 q) := by
          rw [smul_eq_mul, map_mul]; ring
        rw [e]
        exact matrix_linear_le_lem_1198 _ _ _ _ _
            (Submodule.mul_mem_mul (mvpoly_poly_mem_lem_142 _ _ _ hy') hy) }
  have h_le_hyp_2596 : Ideal.span (U : Set (MvPolynomial φ L)) ≤ J := by
    refine Ideal.span_le.2 fun q hq => ?_
    exact ⟨g, matrix_linear_le_lem_2334 _ _ _ (poly_mem_of_mvpoly_lem_6 h_step_hyp_36816 hq)⟩
  obtain ⟨y, hy⟩ : (1 : MvPolynomial φ L) ∈ J := h_le_hyp_2596 (hU ▸ Submodule.mem_top)
  exact ⟨y, by simpa using hy⟩

end Ring

section Relation

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (h_step_hyp_36816 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem mvpoly_poly_eq_lem_100 (v : φ) : mvpolyPolyMvpolyDef_250 h_step_hyp_36816 (Polynomial.C (X v ^ a v)) =
    X v ^ a v + MvPolynomial.map Polynomial.C (h_step_hyp_36816 (X v) ^ a v - X v ^ a v) := by
  rw [mvpoly_poly_eq_lem_1516, mvpoly_poly_eq_lem_976]
  simp only [map_pow, map_sub, MvPolynomial.map_X]
  ring

private theorem matrix_linear_le_lem_792 (prod_prop_lem : ∀ v, a v * w v = g)
    (hlead : ∀ v, PolynomialRingsNs1378 w (h_step_hyp_36816 (X v) - X v) (w v - 1)) :
    mvpolyPolySubmoduleDef_8 U a ≤ ((mvpolyPolySubmoduleDef_2 w g (mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U) g).restrictScalars K).comap
        ((mvpolyPolyMvpolyDef_250 h_step_hyp_36816).restrictScalars K).toLinearMap := by
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x hx => ?_)
  · rintro _ ⟨v, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars']
    rw [mvpoly_poly_eq_lem_1516, mvpoly_poly_eq_lem_976, map_pow]
    refine mvpoly_poly_mem_lem_142 _ _ _ ?_
    have hw : PolynomialRingsNs1378 w (h_step_hyp_36816 (X v)) (w v) := by
      have := matrix_linear_prop_of_mvpoly_poly_lem_440 w (matrix_linear_prop_of_mvpoly_poly_lem_196 _ (hlead v) (Nat.sub_le _ _)) (mvpoly_poly_eq_lem_768 w v)
      simpa using this
    have := matrix_linear_prop_of_mvpoly_poly_lem_236 w hw (a v)
    rwa [prod_prop_lem v] at this
  · simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars', LinearMap.coe_restrictScalars]
    rw [poly_eq_of_mvpoly_lem_10]
    exact matrix_linear_le_lem_2334 _ _ _ (poly_mem_of_mvpoly_lem_6 h_step_hyp_36816 hx)

private theorem mvpoly_poly_submodule_le_lem (prod_prop_lem : ∀ v, a v * w v = g)
    (hlead : ∀ v, PolynomialRingsNs1378 w (h_step_hyp_36816 (X v) - X v) (w v - 1))
    (n : ℕ) : Submodule.span L (mvpolyPolySubmoduleDef_8 U a : Set (Polynomial (MvPolynomial φ L))) ^ n ≤
      ((mvpolyPolySubmoduleDef_2 w g (mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U) (n * g)).restrictScalars L).comap
          (mvpolyPolyMvpolyDef_250 h_step_hyp_36816).toLinearMap := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
        map_one, zero_mul]
    simpa using mvpoly_poly_mem_lem_142 w g (mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U) (mvpoly_poly_supp_eq_lem_2 w (1 : MvPolynomial φ L))
  | succ n ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    have hy' : mvpolyPolyMvpolyDef_250 h_step_hyp_36816 y ∈ mvpolyPolySubmoduleDef_2 w g (mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U) g :=
      (Submodule.span_le (p := ((mvpolyPolySubmoduleDef_2 w g (mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U) g).restrictScalars L).comap
          (mvpolyPolyMvpolyDef_250 h_step_hyp_36816).toLinearMap)).2
        (fun z hz => by
          have := matrix_linear_le_lem_792 h_step_hyp_36816 w g a prod_prop_lem hlead hz
          simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
              AlgHom.toLinearMap_apply,
            AlgHom.coe_restrictScalars'] at this ⊢
          exact this) hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
        map_mul]
    rw [add_mul, one_mul]
    exact matrix_linear_le_lem_1198 _ _ _ _ _ (Submodule.mul_mem_mul (ih hx) hy')

end Relation

section Power

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (h_step_hyp_36816 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem matrix_linear_prop_lem_92 (hg : 0 < g) (prod_prop_lem : ∀ v, a v * w v = g)
    (hlead : ∀ v, PolynomialRingsNs1378 w (h_step_hyp_36816 (X v) - X v) (w v - 1)) (v : φ) :
    PolynomialRingsNs1378 w (h_step_hyp_36816 (X v) ^ a v - X v ^ a v) (g - 1) := by
  have hw : 0 < w v := Nat.pos_of_ne_zero fun h => by
    have := prod_prop_lem v; rw [h, mul_zero] at this; omega
  have := matrix_linear_prop_of_mvpoly_poly_lem_374 w v hw (hlead v) (a v)
  rwa [prod_prop_lem v] at this

private theorem matrix_linear_prop_of_mvpoly_poly_lem_170 (hg : 0 < g) (prod_prop_lem : ∀ v, a v * w v = g)
    (hlead : ∀ v, PolynomialRingsNs1378 w (h_step_hyp_36816 (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L)
    (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (mvpolyPolySubmoduleDef_8 U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (mvpolyPolySubmoduleDef_8 U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (mvpolyPolySubmoduleDef_8 U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L))))
    (hI0 : C Polynomial.X * mvpolyPolyMvpolyDef_350 h_step_hyp_36816 f₀ ∈ I)
    (h_eq_hyp_6924 : ∀ v, X v ^ a v + C Polynomial.X * mvpolyPolyMvpolyDef_350 h_step_hyp_36816 (h v) ∈ I) :
    Submodule.span L (mvpolyPolySubmoduleDef_8 U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ mvpolyPolySubmoduleDef_2 w g (mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U)
          ((s + 1) * g - 1)).restrictScalars L).comap
        (mvpolyPolyMvpolyDef_250 h_step_hyp_36816).toLinearMap := by
  have hV : Submodule.span L (insert (Polynomial.monomial 1 f₀)
      (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ mvpolyPolySubmoduleDef_2 w g (mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U)
          (g - 1)).restrictScalars L).comap (mvpolyPolyMvpolyDef_250 h_step_hyp_36816).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨v, rfl⟩)
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
          AlgHom.toLinearMap_apply]
      rw [poly_eq_of_mvpoly_lem_10]
      exact Submodule.mem_sup_left hI0
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
          AlgHom.toLinearMap_apply]
      rw [map_add, mvpoly_poly_eq_lem_100, poly_eq_of_mvpoly_lem_10]
      rw [show X v ^ a v + MvPolynomial.map Polynomial.C (h_step_hyp_36816 (X v) ^ a v - X v ^ a v) +
          C Polynomial.X * mvpolyPolyMvpolyDef_350 h_step_hyp_36816 (h v) = (X v ^ a v + C Polynomial.X * mvpolyPolyMvpolyDef_350 h_step_hyp_36816 (h v)) +
          MvPolynomial.map Polynomial.C (h_step_hyp_36816 (X v) ^ a v - X v ^ a v) by ring]
      exact Submodule.add_mem_sup (h_eq_hyp_6924 v)
        (mvpoly_poly_mem_lem_142 _ _ _ (matrix_linear_prop_lem_92 h_step_hyp_36816 w g a hg prod_prop_lem hlead v))
  refine hs.trans (sup_le ?_ (iSup₂_le fun j hj => ?_))
  · rw [Submodule.mul_le]
    intro x hx y hy
    have hx' := hV hx
    have hy' := mvpoly_poly_submodule_le_lem h_step_hyp_36816 w g a prod_prop_lem hlead s hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply] at hx' hy' ⊢
    rw [map_mul]
    obtain ⟨i, hi, e, he, h_eq_hyp_2712⟩ := Submodule.mem_sup.1 hx'
    rw [← h_eq_hyp_2712, add_mul i e]
    refine Submodule.add_mem_sup (I.mul_mem_right _ hi) ?_
    refine matrix_linear_le_lem_1972 _ _ _ ?_
        (matrix_linear_le_lem_1198 _ _ _ _ _ (Submodule.mul_mem_mul he hy'))
    rw [add_mul s 1 g, one_mul]
    omega
  · intro x hx
    have := mvpoly_poly_submodule_le_lem h_step_hyp_36816 w g a prod_prop_lem hlead j hx
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply] at this ⊢
    refine Submodule.mem_sup_right (matrix_linear_le_lem_1972 _ _ _ ?_ this)
    have := Nat.mul_le_mul_right g hj
    rw [add_mul s 1 g, one_mul]
    omega

private theorem matrix_linear_prop_of_mvpoly_poly_lem_468 (hg : 0 < g) (prod_prop_lem : ∀ v, a v * w v = g)
    (hlead : ∀ v, PolynomialRingsNs1378 w (h_step_hyp_36816 (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L)
    (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (mvpolyPolySubmoduleDef_8 U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (mvpolyPolySubmoduleDef_8 U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (mvpolyPolySubmoduleDef_8 U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L))))
    (hI0 : C Polynomial.X * mvpolyPolyMvpolyDef_350 h_step_hyp_36816 f₀ ∈ I)
    (h_eq_hyp_6924 : ∀ v, X v ^ a v + C Polynomial.X * mvpolyPolyMvpolyDef_350 h_step_hyp_36816 (h v) ∈ I) :
    (Submodule.span (MvPolynomial φ L) (Set.range fun v =>
        (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U) ^ (s + 1) ≤
      I.restrictScalars (MvPolynomial φ L) ⊔ mvpolyPolySubmoduleDef_2 w g (mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U)
          ((s + 1) * g - 1) := by
  let T : Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
      Submodule.span _
    ((Submodule.span L (mvpolyPolySubmoduleDef_8 U a : Set (Polynomial (MvPolynomial φ L)))).map
        (mvpolyPolyMvpolyDef_250 h_step_hyp_36816).toLinearMap : Set _)
  have h_step_hyp_29812 : ∀ y ∈ Submodule.span L (mvpolyPolySubmoduleDef_8 U a : Set (Polynomial (MvPolynomial φ L))),
      mvpolyPolyMvpolyDef_250 h_step_hyp_36816 y ∈ T :=
    fun y hy => Submodule.subset_span (Submodule.mem_map_of_mem hy)
  have h_step_hyp_19836 : ∀ n, T ^ n ≤ mvpolyPolySubmoduleDef_2 w g (mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U) (n * g) := by
    intro n
    refine (Submodule.span_pow _ _).le.trans
        ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact mvpoly_poly_submodule_le_lem h_step_hyp_36816 w g a prod_prop_lem hlead n hy
  have val_fld_5822 : Submodule.span (MvPolynomial φ L) (Set.range fun v =>
      (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U ≤
      T ⊔ mvpolyPolySubmoduleDef_2 w g (mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U) (g - 1) := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      have hY : (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L))) =
          mvpolyPolyMvpolyDef_250 h_step_hyp_36816 (Polynomial.C (X v ^ a v)) -
          MvPolynomial.map Polynomial.C (h_step_hyp_36816 (X v) ^ a v - X v ^ a v) := by
        rw [mvpoly_poly_eq_lem_100]; ring
      simp only [SetLike.mem_coe]
      rw [hY]
      exact Submodule.sub_mem_sup (h_step_hyp_29812 _ (Submodule.subset_span (Submodule.mem_sup_left
        (Submodule.subset_span ⟨v, rfl⟩))))
        (mvpoly_poly_mem_lem_142 _ _ _ (matrix_linear_prop_lem_92 h_step_hyp_36816 w g a hg prod_prop_lem hlead v))
    · rintro _ ⟨q, hq, rfl⟩
      refine Submodule.mem_sup_left ?_
      have e : mvpolyPolyMvpolyDef_228 (K := K) h_step_hyp_36816 q = mvpolyPolyMvpolyDef_250 h_step_hyp_36816 (Polynomial.monomial 1 q) := by
        rw [poly_eq_of_mvpoly_lem_10]; rfl
      rw [e]
      exact h_step_hyp_29812 _ (Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_map_of_mem hq)))
  have val_fld_5644 : T ^ (s + 1) ≤ I.restrictScalars (MvPolynomial φ L) ⊔ mvpolyPolySubmoduleDef_2 w g (mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U)
      ((s + 1) * g - 1) := by
    refine (Submodule.span_pow _ _).le.trans
        ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact matrix_linear_prop_of_mvpoly_poly_lem_170 h_step_hyp_36816 w g a hg prod_prop_lem hlead f₀ h s hs I hI0 h_eq_hyp_6924 hy
  calc _ ≤ (T ⊔ mvpolyPolySubmoduleDef_2 w g (mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U) (g - 1)) ^ (s + 1) := pow_le_pow_left' val_fld_5822 _
    _ ≤ T ^ (s + 1) ⊔ mvpolyPolySubmoduleDef_2 w g (mvpolyPolySubmoduleDef_22 h_step_hyp_36816 U) ((s + 1) * g - 1) :=
      matrix_linear_le_of_submodule_lem_38 T _ g hg (matrix_linear_le_lem_1198 _ _ _) (matrix_linear_le_lem_1972 _ _ _) h_step_hyp_19836 s
    _ ≤ _ := sup_le val_fld_5644 le_sup_right

end Power

theorem matrix_linear_lt_lem_288 : IsPolynomialRingsEqPred268 := by
  intro h_lin_indep_not_hyp hnorm σ φ K _ _ _ _ w f τ U a γ g h_finite_hyp_38
  classical
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) h_finite_hyp_38.lt
  have ha : ∀ v, a v ≠ 0 := fun v h => by have := h_finite_hyp_38.box v; rw [h, zero_mul] at this; omega
  obtain ⟨f₁, hf₁, h₁, s, hh₁, hs⟩ := mvpoly_poly_submodule_exists_lem_16 (K := K)
      (L := WittSubspaceStruct322 f K) h_lin_indep_not_hyp hnorm
    (U.map (polyDef_68 f).toLinearMap) (h_finite_hyp_38.fg.map _) a ha
  obtain ⟨f₀, hf₀, rfl⟩ := Submodule.mem_map.1 hf₁
  choose h hh h_le_hyp_12652 using fun v => Submodule.mem_map.1 (hh₁ v)
  simp only [AlgHom.toLinearMap_apply] at hs h_le_hyp_12652
  have hlift : ∀ Q, mvpolyPolyDef_932 f (IsIdealCardAbsExistsPred τ Q) =
      C Polynomial.X * mvpolyPolyMvpolyDef_350 (mvpolyPolyMvpolyDef_96 f τ) (polyDef_68 f Q) := by
    intro Q
    rw [mvpoly_poly_eq_lem_976, mvpoly_poly_eq_lem_134 f τ h_finite_hyp_38.shift.base]
    simp only [mvpolyPolyDef_932, IsIdealCardAbsExistsPred, map_mul, MvPolynomial.map_C, Polynomial.coe_mapRingHom,
        Polynomial.map_X,
      MvPolynomial.map_map]
    rw [show (Polynomial.mapRingHom (polyDef_68 f (K := K)).toRingHom).comp Polynomial.C =
        Polynomial.C.comp (polyDef_68 f (K := K)).toRingHom from RingHom.ext fun x =>
            Polynomial.map_C _]
  have hlead : ∀ v, PolynomialRingsNs1378 (w ∘ f) (mvpolyPolyMvpolyDef_96 f τ (X v) - X v) ((w ∘ f) v - 1) := by
    intro v β hβ
    have h1 : mvpolyPolyMvpolyDef_96 f τ (X v) - X v =
        MvPolynomial.map (polyDef_68 f (K := K)).toRingHom (τ (X (f v)) - X v) := by
      simp [mvpolyPolyMvpolyDef_96, map_sub]
    rw [h1] at hβ
    have := h_finite_hyp_38.shift.lead v β (MvPolynomial.support_map_subset _ _ hβ)
    simp only [Function.comp_apply]
    omega
  have h_mem_hyp_2074 : Ideal.span ((U.map (polyDef_68 f).toLinearMap :
      Submodule K (MvPolynomial φ (WittSubspaceStruct322 f K))) :
      Set (MvPolynomial φ (WittSubspaceStruct322 f K))) = ⊤ := by
    obtain ⟨R, hR, h_step_hyp_14068, hRs⟩ := h_finite_hyp_38.IsAbsExistsPred210
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (matrix_linear_prop_of_mvpoly_poly_lem_308 f h_step_hyp_14068 hRs)
    rw [Submodule.map_coe, AlgHom.coe_toLinearMap, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hR
  let G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    insert (IsIdealCardAbsExistsPred τ f₀) (Set.range fun v => X v ^ a v + IsIdealCardAbsExistsPred τ (h v))
  have hI0 : C Polynomial.X * mvpolyPolyMvpolyDef_350 (mvpolyPolyMvpolyDef_96 f τ) (polyDef_68 f f₀) ∈ Ideal.span
      (mvpolyPolyDef_932 f '' G) := by
    rw [← hlift]
    exact Ideal.subset_span ⟨_, Set.mem_insert _ _, rfl⟩
  have h_eq_hyp_6924 : ∀ v, X v ^ a v + C Polynomial.X * mvpolyPolyMvpolyDef_350 (mvpolyPolyMvpolyDef_96 f τ) (h₁ v) ∈ Ideal.span
      (mvpolyPolyDef_932 f '' G) := by
    intro v
    rw [← h_le_hyp_12652 v, ← hlift]
    have e : mvpolyPolyDef_932 f (X v ^ a v + IsIdealCardAbsExistsPred τ (h v)) =
        X v ^ a v + mvpolyPolyDef_932 f (IsIdealCardAbsExistsPred τ (h v)) := by
      simp [mvpolyPolyDef_932]
    rw [← e]
    exact Ideal.subset_span ⟨_, Set.mem_insert_of_mem _ ⟨v, rfl⟩, rfl⟩
  obtain ⟨p, hp, hpI⟩ := mvpoly_poly_prop_lem_30 (w ∘ f) g _ a s _ hg h_finite_hyp_38.box
    (matrix_linear_eq_of_mvpoly_poly_lem_58 (mvpolyPolyMvpolyDef_96 f τ) (h_finite_hyp_38.fg.map _))
    (matrix_linear_prop_of_mvpoly_poly_lem_468 (mvpolyPolyMvpolyDef_96 f τ) (w ∘ f) g a hg h_finite_hyp_38.box hlead _ h₁ s hs _ hI0 h_eq_hyp_6924)
    (mvpoly_poly_exists_lem_24 (mvpolyPolyMvpolyDef_96 f τ) (w ∘ f) g h_mem_hyp_2074)
  obtain ⟨M, prop_fld_1538, hMs, hMI⟩ := mvpoly_poly_ideal_ne_zero_lem f G p hp hpI
  exact ⟨f₀, hf₀, h, M, hh, prop_fld_1538, hMs, hMI⟩

end Arithmetic2.PolynomialRingsNs1992
