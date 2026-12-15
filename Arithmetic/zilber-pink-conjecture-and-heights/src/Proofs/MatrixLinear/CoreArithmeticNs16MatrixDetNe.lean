import Mathlib
import Proofs.MatrixLinear.MCardStruct150
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.CoreArithmeticNs16
open PureShimura.ArtinGaloisNs1350 MvPolynomial

theorem matrix_det_ne_zero_of_lin_indep_lem_12 {K Y : Type} [Field K] : ∀ (r : ℕ) (f : Fin r → Y → K), LinearIndependent K f →
    ∃ y : Fin r → Y, (Matrix.of fun i j => f i (y j)).det ≠ 0
  | 0, _, _ => ⟨Fin.elim0, by simp⟩
  | r + 1, f, hf => by
    obtain ⟨y, hy⟩ := matrix_det_ne_zero_of_lin_indep_lem_12 r (fun i => f (Fin.castSucc i)) (hf.comp _ (Fin.castSucc_injective r))
    let c : Fin (r + 1) → K := fun i => (-1) ^ (i + Fin.last r : ℕ) *
      (Matrix.of fun a b => f (i.succAbove a) (y b)).det
    have hc : c (Fin.last r) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
      simpa [Fin.succAbove_last] using hy
    have hg : (∑ i, c i • f i) ≠ 0 := fun h => hc (Fintype.linearIndependent_iff.1 hf c h _)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hg
    refine ⟨Fin.snoc (α := fun _ => Y) y x, ?_⟩
    rw [Matrix.det_succ_column _ (Fin.last r)]
    convert hx using 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : (Matrix.of fun i j => f i (Fin.snoc (α := fun _ => Y) y x j)).submatrix i.succAbove
        (Fin.last r).succAbove = Matrix.of fun a b => f (i.succAbove a) (y b) := by
      ext a b; simp [Fin.succAbove_last]
    rw [hs]; simp only [Matrix.of_apply, Fin.snoc_last]; ring

theorem lin_indep_submodule_inj_exists_lem {K Y ι : Type} [Field K] [Fintype ι] (v : ι → Y → K) :
    ∃ (r : ℕ) (σ : Fin r → ι), LinearIndependent K (fun j => v (σ j)) ∧ Function.Injective σ ∧
      ∀ c, v c ∈ Submodule.span K (Set.range fun j => v (σ j)) := by
  obtain ⟨b, hb, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent K (Set.range v)
  have hfin : b.Finite := (Set.finite_range v).subset hb
  haveI : Fintype b := hfin.fintype
  let e := Fintype.equivFin b
  have hmem : ∀ j : Fin (Fintype.card b), ∃ c, v c = ((e.symm j : b) : Y → K) := fun j => hb (e.symm j).2
  choose σ hσ using hmem
  have hvs : (fun j => v (σ j)) = fun j => ((e.symm j : b) : Y → K) := funext hσ
  have h_lin_indep_hyp_58 : LinearIndependent K fun j => v (σ j) := by
    rw [hvs]; exact hli.comp _ e.symm.injective
  refine ⟨_, σ, h_lin_indep_hyp_58, fun i j h => h_lin_indep_hyp_58.injective (by simp only [h]), fun c => ?_⟩
  have hr : Set.range (fun j => v (σ j)) = b := by
    rw [hvs]; ext u; constructor
    · rintro ⟨j, rfl⟩; exact (e.symm j).2
    · intro hu; exact ⟨e ⟨u, hu⟩, by simp⟩
  rw [hr, mvpoly_poly_submodule_exists_lem_6]; exact Submodule.subset_span ⟨c, rfl⟩

theorem val_lt_lem_148 {V : ValuationSubring ℂ} {x y : ℂ} (hx : V.valuation x ≤ 1) (hy : V.valuation y < 1) :
    V.valuation (x * y) < 1 := by
  rw [Valuation.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy

theorem val_eq_of_prime_lem_2 {n : ℤ} {p : ℕ} (hp : p.Prime) (h0 : n ≠ 0) (hn : |n| < p) (V : ValuationSubring ℂ)
    (hV : V.valuation (p : ℂ) < 1) : V.valuation (n : ℂ) = 1 := by
  have hle : ∀ k : ℤ, V.valuation (k : ℂ) ≤ 1 := fun k => (V.valuation_le_one_iff _).2 (intCast_mem V k)
  refine le_antisymm (hle n) (not_lt.1 fun hlt => ?_)
  have hcop : IsCoprime (p : ℤ) n := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hnd : ¬ p ∣ n.natAbs := fun hd => by
      have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 h0) hd
      have h2 : (n.natAbs : ℤ) < p := by rw [Int.natCast_natAbs]; exact hn
      omega
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hnd
  obtain ⟨u, w, huw⟩ := hcop
  have h1 : ((u * p + w * n : ℤ) : ℂ) = 1 := by rw [huw]; simp
  have h2 : V.valuation ((u * p + w * n : ℤ) : ℂ) < 1 := by
    push_cast
    refine Valuation.map_add_lt _ (val_lt_lem_148 (hle u) (by exact_mod_cast hV)) (val_lt_lem_148 (hle w) hlt)
  rw [h1, Valuation.map_one] at h2
  exact lt_irrefl _ h2

theorem val_mem_lem_14 {y : ℂ} (h : IsIntegral ℤ y) (V : ValuationSubring ℂ) : y ∈ V := by
  have h' : IsIntegral (V.valuation.integer) y := h.tower_top
  have := (Valuation.integer.integers V.valuation).mem_of_integral h'
  exact (V.valuation_le_one_iff _).1 this

theorem matrix_linear_mem_of_prime_val_lem_2 {R : ℕ} {z : ℂ} (hz : PolynomialRingsNs410 R z) {p : ℕ} (hp : p.Prime) (h_eq_hyp_7056 : R < p) (V : ValuationSubring ℂ)
    (hV : V.valuation (p : ℂ) < 1) : z ∈ V := by
  obtain ⟨P, hP0, -, hPc, hPz⟩ := hz
  have hlc : V.valuation (P.leadingCoeff : ℂ) = 1 :=
    val_eq_of_prime_lem_2 hp (Polynomial.leadingCoeff_ne_zero.2 hP0) (lt_of_le_of_lt (hPc P.natDegree) (by exact_mod_cast h_eq_hyp_7056)) V hV
  have hmem : P.leadingCoeff • z ∈ V := val_mem_lem_14 (isIntegral_leadingCoeff_smul (p := P) (x := z) hPz) V
  rw [zsmul_eq_mul, ← V.valuation_le_one_iff, Valuation.map_mul, hlc, one_mul] at hmem
  exact (V.valuation_le_one_iff _).1 hmem

theorem matrix_linear_mem_lem_178 {R : ℕ} {z : ℂ} (h : PolynomialRingsNs410 R z) : z ∈ AlgebraicNumbers := by
  obtain ⟨P, hP0, -, -, hPz⟩ := h
  have : IsAlgebraic ℤ z := ⟨P, hP0, hPz⟩
  exact (this.extendScalars (algebraMap ℤ ℚ).injective_int).isIntegral

section
variable {T : CombinatoricsGraphNs618}

theorem matrix_linear_eq_zero_lem_1246 (f : T.R) (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 := T.ind {f} ((linearIndepOn_singleton_iff AlgebraicNumbers).2 hf)
  exact (linearIndepOn_singleton_iff ℂ).1 h1 (funext fun x => h x)

theorem matrix_linear_eq_of_mvpoly_poly_lem_234 {κ : Type} (z : κ → T.R) (x : T.X) (P : MvPolynomial κ AlgebraicNumbers) :
    T.ev x (aeval z P) = aeval (fun i => T.ev x (z i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem matrix_linear_eq_of_mvpoly_poly_lem_604 {κ : Type} {Q : MvPolynomial κ AlgebraicNumbers} {j : ℕ} (hQ : Q.IsHomogeneous j) (c : ℂ) (w : κ → ℂ) :
    aeval (c • w) Q = c ^ j * aeval w Q := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have IsPolyCoeffNatDegLePred6 : m.degree = j := by
    have := hQ (mem_support_iff.1 hm)
    rw [Finsupp.degree_eq_weight_one]; exact this
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← Finsupp.degree_apply, IsPolyCoeffNatDegLePred6]; ring

theorem matrix_linear_prop_of_mvpoly_poly_lem_130 {κ : Type} (z : κ → T.R) (hz : ∀ i, T.PolynomialRingsNs64 1 (z i)) {Q : MvPolynomial κ AlgebraicNumbers} {j : ℕ}
    (hQ : Q.IsHomogeneous j) : T.PolynomialRingsNs64 j (aeval z Q) := by
  intro s x
  show T.ev (s • x) (aeval z Q) = s.1 ^ j * T.ev x (aeval z Q)
  rw [matrix_linear_eq_of_mvpoly_poly_lem_234, matrix_linear_eq_of_mvpoly_poly_lem_234]
  have : (fun i => T.ev (s • x) (z i)) = s.1 • fun i => T.ev x (z i) := by
    funext i; simpa [Pi.smul_apply] using hz i s x
  rw [this, matrix_linear_eq_of_mvpoly_poly_lem_604 hQ]

theorem matrix_linear_eq_of_mvpoly_poly_lem_38 {κ : Type} (z : κ → T.R) (hz : ∀ i, T.PolynomialRingsNs64 1 (z i)) (d : ℕ) (P : MvPolynomial κ AlgebraicNumbers)
    (h : T.PolynomialRingsNs64 d (aeval z P)) : aeval z P = aeval z (homogeneousComponent d P) := by
  classical
  set N := max P.totalDegree d + 1 with hN
  have hP : P = ∑ j ∈ Finset.range N, homogeneousComponent j P := by
    conv_lhs => rw [← sum_homogeneousComponent P]
    refine Finset.sum_subset (fun j hj => ?_) (fun j hj hj' => ?_)
    · simp only [Finset.mem_range] at hj ⊢; omega
    · simp only [Finset.mem_range] at hj hj'
      exact homogeneousComponent_eq_zero _ _ (by omega)
  rw [← sub_eq_zero]
  refine matrix_linear_eq_zero_lem_1246 _ fun x => ?_
  have hsum : ∀ y, T.ev y (aeval z P) =
      ∑ j ∈ Finset.range N, T.ev y (aeval z (homogeneousComponent j P)) := by
    intro y; conv_lhs => rw [hP]
    rw [map_sum, map_sum]
  have mvpoly_poly_supp_mem_lem_114 : ∀ j (s : ℂˣ), T.ev (s • x) (aeval z (homogeneousComponent j P)) =
      s.1 ^ j * T.ev x (aeval z (homogeneousComponent j P)) :=
    fun j s => matrix_linear_prop_of_mvpoly_poly_lem_130 z hz (homogeneousComponent_isHomogeneous j P) s x
  have key : ∀ s : ℂ, s ≠ 0 → ∑ j ∈ Finset.range N,
      T.ev x (aeval z (homogeneousComponent j P)) * (s ^ j - s ^ d) = 0 := by
    intro s hs
    have h1 : T.ev (Units.mk0 s hs • x) (aeval z P) = s ^ d * T.ev x (aeval z P) := h (Units.mk0 s hs) x
    rw [hsum, hsum] at h1
    simp only [mvpoly_poly_supp_mem_lem_114, Units.val_mk0] at h1
    rw [← sub_eq_zero] at h1
    rw [← h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range N,
    Polynomial.C (T.ev x (aeval z (homogeneousComponent j P))) * (Polynomial.X ^ j - Polynomial.X ^ d)
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (fun s (hs : s ≠ 0) => ?_) (Set.finite_singleton (0 : ℂ)).infinite_compl
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    exact key s hs
  have hc0 : ∀ j ∈ Finset.range N, j ≠ d → T.ev x (aeval z (homogeneousComponent j P)) = 0 := by
    intro j hj h_lt_hyp_170
    have h2 := congrArg (fun q => Polynomial.coeff q j) hQ
    simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, h_lt_hyp_170, hj, mul_sub] using h2
  have hd : d ∈ Finset.range N := by simp only [Finset.mem_range, N]; omega
  rw [map_sub, hsum x, Finset.sum_eq_single d (fun j hj h_lt_hyp_170 => hc0 j hj h_lt_hyp_170) (fun h => absurd hd h)]
  exact sub_self _

end

def IsDegIffPred (κ : Type) [Fintype κ] (d : ℕ) : Finset (κ →₀ ℕ) := by
  classical exact ((Finset.univ : Finset (κ → Fin (d + 1))).image
    fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)).filter fun c => c.degree = d

theorem deg_iff_lem_2 {κ : Type} [Fintype κ] {d : ℕ} {c : κ →₀ ℕ} : c ∈ IsDegIffPred κ d ↔ c.degree = d := by
  classical
  unfold IsDegIffPred
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Finset.mem_image.2 ⟨fun i => ⟨c i, ?_⟩, Finset.mem_univ _, ?_⟩, h⟩⟩
  · have : c i ≤ c.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · ext i; simp

theorem mvpoly_poly_card_le_lem_28 {κ : Type} [Fintype κ] (d : ℕ) : (IsDegIffPred κ d).card ≤ (d + 1) ^ Fintype.card κ := by
  classical
  unfold IsDegIffPred
  refine (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans ?_)
  simp

theorem coeff_sum_mem_of_mvpoly_poly_lem_30 {κ : Type} [Fintype κ] (d : ℕ) (P : MvPolynomial κ AlgebraicNumbers) :
    homogeneousComponent d P = ∑ c ∈ IsDegIffPred κ d, monomial c (P.coeff c) := by
  classical
  ext c'
  rw [coeff_homogeneousComponent, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : c'.degree = d
  · rw [if_pos h, if_pos (deg_iff_lem_2.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (deg_iff_lem_2.1 h'))]

theorem matrix_linear_eq_of_card_lem {R : ℕ} {κ : Type} [Fintype κ] (hκ : Fintype.card κ ≤ R) (w : κ → ℂ) (hw : ∀ k, PolynomialRingsNs410 R (w k))
    (c : κ →₀ ℕ) (hc : ∀ k, c k ≤ R) : PolynomialRingsNs410 (PolynomialRingsNs274.tensorPower^[8] R) (c.prod fun k n => w k ^ n) := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k, PolynomialRingsNs410 (PolynomialRingsNs274.tensorPower^[4] R) (w k ^ c k) := by
    intro k
    have := PolynomialRingsNs274.prod_le_of_card_lem_2 (s := Finset.range (c k)) (f := fun _ => w k) (by simpa using hc k) (fun _ _ => hw k)
    simpa using this
  have := PolynomialRingsNs274.prod_le_of_card_lem_2 (s := c.support) (f := fun k => w k ^ c k) (R := PolynomialRingsNs274.tensorPower^[4] R)
    ((Finset.card_le_univ _).trans (hκ.trans (PolynomialRingsNs274.polynomial_rings_le_lem_384 4 R))) (fun k _ => deriv_coeff_nat_deg_le_lem_6 k)
  simpa [Finsupp.prod, ← Function.iterate_add_apply] using this

theorem det_prop_of_matrix_lem_50 {R r : ℕ} (hB : ContainsSpecialLinear R) (hr : r ≤ PolynomialRingsNs274.tensorPower R) (M : Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i j, PolynomialRingsNs410 (PolynomialRingsNs274.tensorPower^[8] R) (M i j)) : PolynomialRingsNs410 (PolynomialRingsNs274.tensorPower^[20] R) M.det := by
  have h2 : ∀ k, 2 ≤ PolynomialRingsNs274.tensorPower^[k] R := fun k => le_trans (by unfold ContainsSpecialLinear at hB; omega) (PolynomialRingsNs274.polynomial_rings_le_lem_384 k R)
  rw [Matrix.det_apply]
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ τ : Equiv.Perm (Fin r), PolynomialRingsNs410 (PolynomialRingsNs274.tensorPower^[12] R) (∏ i, M (τ i) i) := by
    intro τ
    have := PolynomialRingsNs274.prod_le_of_card_lem_2 (s := Finset.univ) (f := fun i => M (τ i) i) (R := PolynomialRingsNs274.tensorPower^[8] R)
      (by simpa using hr.trans (PolynomialRingsNs274.polynomial_rings_le_lem_1484 (k := 1) (l := 8) (by norm_num) R)) (fun i _ => hM _ _)
    simpa [← Function.iterate_add_apply] using this
  have h_abs_hyp_36 : ∀ τ : Equiv.Perm (Fin r), PolynomialRingsNs410 (PolynomialRingsNs274.tensorPower^[16] R) (Equiv.Perm.sign τ • ∏ i, M (τ i) i) := by
    intro τ
    rw [Units.smul_def, zsmul_eq_mul]
    have hs : PolynomialRingsNs410 (PolynomialRingsNs274.tensorPower^[12] R) (((Equiv.Perm.sign τ : ℤ) : ℂ)) := by
      refine PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 ?_ (le_trans (by norm_num : (1 : ℕ) ≤ 2) (h2 12))
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;>
        simp only [Units.val_one, Units.val_neg, abs_neg, abs_one] <;>
        exact_mod_cast le_trans (by norm_num : (1 : ℕ) ≤ 2) (h2 12)
    have := PolynomialRingsNs274.card_sum_le_lem_134 hs (mvpoly_poly_tot_deg_le_lem_206 τ) (h2 12)
    simpa [← Function.iterate_add_apply] using this
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin r))).card ≤ PolynomialRingsNs274.tensorPower^[16] R := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact (PolynomialRingsNs274.polynomial_rings_le_lem_838 r).trans ((PolynomialRingsNs274.submodule_abs_le_lem_32 hr).trans (PolynomialRingsNs274.polynomial_rings_le_lem_1484 (by norm_num : 2 ≤ 16) R))
  have := PolynomialRingsNs274.card_sum_prod_le_lem_10 (s := Finset.univ) (R := PolynomialRingsNs274.tensorPower^[16] R) (f := fun τ => Equiv.Perm.sign τ • ∏ i, M (τ i) i)
    hcard (fun τ _ => h_abs_hyp_36 τ)
  simpa [← Function.iterate_add_apply] using this

theorem matrix_linear_eq_lem_11272 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : IsMatrixLinearEqZeroPred14 F := by
  classical
  intro T m R hM d hd X hX H p hp h_eq_hyp_7056 V hV a hda core_arithmetic_eq_lem_15176
  obtain ⟨hB, hκ, -⟩ := hM
  have hA : ∀ k ≤ 16384, PolynomialRingsNs274.tensorPower^[k] R ≤ F R := fun k hk =>
    (PolynomialRingsNs274.mvpoly_poly_le_lem_174 hB hk).trans ((Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le)
      (by norm_num : 1 ≤ 9) R).trans (g.le R))
  have h_step_hyp_29856 : R < p := lt_of_le_of_lt (hA 0 (by norm_num) : R ≤ F R) h_eq_hyp_7056
  have matrix_linear_ne_zero_lem_686 : ∀ x ∈ X, ∀ i, PolynomialRingsNs410 R (T.ev x (m.z i)) := fun x hx i => hX x hx (i, ())
  have hqb : ∀ x ∈ X, ∀ i, T.ev x (m.z i) ∈ AlgebraicNumbers := fun x hx i => matrix_linear_mem_lem_178 (matrix_linear_ne_zero_lem_686 x hx i)
  have h_norm_le_hyp_4 : ∀ x ∈ X, ∀ i, T.ev x (m.z i) ∈ V := fun x hx i => matrix_linear_mem_of_prime_val_lem_2 (matrix_linear_ne_zero_lem_686 x hx i) hp h_step_hyp_29856 V hV
  have hadj : ∀ b : m.A V ⊤, b.1 ∈ Algebra.adjoin AlgebraicNumbers (Set.range m.z) := by
    intro b
    have hle : m.A V ⊤ ≤ (Algebra.adjoin AlgebraicNumbers (Set.range m.z)).toSubring := by
      refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨q, -, rfl⟩; exact Subalgebra.algebraMap_mem _ q
      · rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨i, rfl⟩
    exact hle b.2
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ AlgebraicNumbers, aeval m.z P = a.1 := by
    have := hadj a
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  have h_eq_hyp_4996 := matrix_linear_eq_of_mvpoly_poly_lem_38 m.z m.matrix_linear_mem_lem_1776 d P (by rw [hP]; exact hda)
  have haM : a.1 = ∑ c ∈ IsDegIffPred m.κ d, algebraMap AlgebraicNumbers T.R (P.coeff c) * m.prod_eq_lem_2 c := by
    rw [← hP, h_eq_hyp_4996, coeff_sum_mem_of_mvpoly_poly_lem_30, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [aeval_monomial]; rfl
  have hcle : ∀ c ∈ IsDegIffPred m.κ d, ∀ k, c k ≤ R := by
    intro c hc k
    have : c k ≤ c.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [deg_iff_lem_2.1 hc] at this; omega
  let matrixLinearDef_1020 : X → m.κ → AlgebraicNumbers := fun x i => ⟨T.ev x.1 (m.z i), hqb x.1 x.2 i⟩
  let val_le_lem_110 : IsDegIffPred m.κ d → X → AlgebraicNumbers := fun c x => c.1.prod fun i k => matrixLinearDef_1020 x i ^ k
  have hvf : ∀ c x, algebraMap AlgebraicNumbers ℂ (val_le_lem_110 c x) = T.ev x.1 (m.prod_eq_lem_2 c.1) := by
    intro c x
    simp only [val_le_lem_110, CombinatoricsGraphNs618.MatrixLinearNs1644.prod_eq_lem_2, Finsupp.prod, map_prod, map_pow]
    rfl
  let va : X → AlgebraicNumbers := fun x => ∑ c : IsDegIffPred m.κ d, P.coeff c.1 * val_le_lem_110 c x
  have hva : ∀ x : X, algebraMap AlgebraicNumbers ℂ (va x) = T.ev x.1 a.1 := by
    intro x
    rw [haM, ← Finset.sum_coe_sort (IsDegIffPred m.κ d) (fun c => algebraMap AlgebraicNumbers T.R (P.coeff c) * m.prod_eq_lem_2 c),
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, map_mul, hvf, AlgHom.commutes]
  obtain ⟨r, σ, hli, hσ, h_mem_hyp_2074⟩ := lin_indep_submodule_inj_exists_lem (K := AlgebraicNumbers) (Y := X) val_le_lem_110
  obtain ⟨y, hy⟩ := matrix_det_ne_zero_of_lin_indep_lem_12 r (fun j => val_le_lem_110 (σ j)) hli
  have hmem : va ∈ Submodule.span AlgebraicNumbers (Set.range fun j => val_le_lem_110 (σ j)) := by
    have : va = ∑ c : IsDegIffPred m.κ d, P.coeff c.1 • val_le_lem_110 c := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, va]
    rw [this]; exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (h_mem_hyp_2074 c)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicNumbers).1 hmem
  have zmodDef_48 : ∀ x, va x = ∑ i, μ i * val_le_lem_110 (σ i) x := fun x => by
    rw [← hμ]; simp [Finset.sum_apply]
  set f : T.R := a.1 - ∑ i, algebraMap AlgebraicNumbers T.R (μ i) * m.prod_eq_lem_2 (σ i).1 with hf
  have h_mem_hyp_1588 : ∀ c, m.prod_eq_lem_2 c ∈ Algebra.adjoin AlgebraicNumbers (Set.range m.z) := by
    intro c; unfold CombinatoricsGraphNs618.MatrixLinearNs1644.prod_eq_lem_2 Finsupp.prod
    exact Subalgebra.prod_mem _ fun k _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self k)) _
  have h_mem_hyp_4 : ∀ c ∈ IsDegIffPred m.κ d, T.PolynomialRingsNs64 d (m.prod_eq_lem_2 c) := by
    intro c hc
    have := matrix_linear_prop_of_mvpoly_poly_lem_130 m.z m.matrix_linear_mem_lem_1776 (isHomogeneous_monomial (1 : AlgebraicNumbers) (deg_iff_lem_2.1 hc))
    rwa [aeval_monomial, map_one, one_mul] at this
  have hfix : f ∈ T.polynomial_rings_exists_lem m.Γ := (m.full f).2 (Subalgebra.sub_mem _ (hadj a)
    (Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (h_mem_hyp_1588 _)))
  have hDf : T.PolynomialRingsNs64 d f := by
    intro s x
    show T.ev (s • x) f = s.1 ^ d * T.ev x f
    have ha' : T.ev (s • x) a.1 = s.1 ^ d * T.ev x a.1 := hda s x
    simp only [hf, map_sub, map_sum, map_mul, AlgHom.commutes]
    rw [ha', mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show T.ev (s • x) (m.prod_eq_lem_2 (σ i).1) = s.1 ^ d * T.ev x (m.prod_eq_lem_2 (σ i).1) from h_mem_hyp_4 _ (σ i).2 s x]
    ring
  have h_mem_hyp_1406 : ∀ x ∈ X, T.ev x f = 0 := by
    intro x hx
    simp only [hf, map_sub, map_sum, map_mul, AlgHom.commutes]
    rw [← hva ⟨x, hx⟩, zmodDef_48 ⟨x, hx⟩, map_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hvf]
  set M : Matrix (Fin r) (Fin r) AlgebraicNumbers := Matrix.of fun i j => val_le_lem_110 (σ i) (y j) with h_step_hyp_22732
  have hvm : Matrix.vecMul μ M = fun j => va (y j) := by
    funext j
    simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply]
    rw [zmodDef_48]
  have diff_det_eq_of_matrix_lem_6 : IsUnit M.det := isUnit_iff_ne_zero.2 hy
  have h_ne_zero_hyp_1484 : μ = Matrix.vecMul (fun j => va (y j)) M⁻¹ := by
    rw [← hvm, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ diff_det_eq_of_matrix_lem_6, Matrix.vecMul_one]
  have h_exp_hyp_50 : ∀ i j, algebraMap AlgebraicNumbers ℂ (M i j) = (σ i).1.prod fun k n => T.ev (y j).1 (m.z k) ^ n := by
    intro i j
    simp only [M, Matrix.of_apply, val_le_lem_110, Finsupp.prod, map_prod, map_pow]
    rfl
  have h_eq_hyp_9254 : ∀ i j, algebraMap AlgebraicNumbers ℂ (M i j) ∈ V := by
    intro i j
    rw [h_exp_hyp_50]
    simp only [Finsupp.prod]
    exact prod_mem fun k _ => pow_mem (h_norm_le_hyp_4 _ (y j).2 k) _
  have hr : r ≤ PolynomialRingsNs274.tensorPower R := by
    have h1 : r ≤ (IsDegIffPred m.κ d).card := by
      simpa using Fintype.card_le_of_injective σ hσ
    exact h1.trans ((mvpoly_poly_card_le_lem_28 d).trans (PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem (by omega) (by omega)))
  have h_step_hyp_10758 : PolynomialRingsNs410 (PolynomialRingsNs274.tensorPower^[20] R) (M.map (algebraMap AlgebraicNumbers ℂ)).det := by
    refine det_prop_of_matrix_lem_50 hB hr _ fun i j => ?_
    rw [Matrix.map_apply, h_exp_hyp_50]
    exact matrix_linear_eq_of_card_lem hκ _ (fun k => matrix_linear_ne_zero_lem_686 _ (y j).2 k) _ (hcle _ (σ i).2)
  have hδ : algebraMap AlgebraicNumbers ℂ M.det = (M.map (algebraMap AlgebraicNumbers ℂ)).det := RingHom.map_det _ _
  have h_step_hyp_6860 : (algebraMap AlgebraicNumbers ℂ M.det)⁻¹ ∈ V := by
    rw [hδ]
    exact matrix_linear_mem_of_prime_val_lem_2 (PolynomialRingsNs274.poly_coeff_nat_deg_ne_zero_lem h_step_hyp_10758) hp (lt_of_le_of_lt (hA 20 (by norm_num)) h_eq_hyp_7056) V hV
  have hinv : ∀ i j, algebraMap AlgebraicNumbers ℂ (M⁻¹ i j) ∈ V := by
    intro i j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, map_mul, Ring.inverse_eq_inv', map_inv₀]
    refine mul_mem h_step_hyp_6860 ?_
    let MatrixLinearNs2048 : Matrix (Fin r) (Fin r) V.toSubring := Matrix.of fun i j => ⟨_, h_eq_hyp_9254 i j⟩
    have h1 : (algebraMap AlgebraicNumbers ℂ).mapMatrix M = V.toSubring.subtype.mapMatrix MatrixLinearNs2048 := by ext i j; rfl
    have h2 := congrFun (congrFun (RingHom.map_adjugate (algebraMap AlgebraicNumbers ℂ) M) i) j
    rw [h1, ← RingHom.map_adjugate] at h2
    have h3 : algebraMap AlgebraicNumbers ℂ (M.adjugate i j) = (MatrixLinearNs2048.adjugate i j : ℂ) := h2
    rw [h3]; exact (MatrixLinearNs2048.adjugate i j).2
  have h_val_hyp_204 : ∀ i, V.valuation (algebraMap AlgebraicNumbers ℂ (μ i)) < 1 := by
    intro i
    rw [h_ne_zero_hyp_1484]
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul]
    refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
    rw [mul_comm]
    refine val_lt_lem_148 ((V.valuation_le_one_iff _).2 (hinv j i)) ?_
    rw [hva]; exact core_arithmetic_eq_lem_15176 _ (y j).2
  have hfin : a.1 = ∑ i, algebraMap AlgebraicNumbers T.R (μ i) * m.prod_eq_lem_2 (σ i).1 := sub_eq_zero.1 (H f hfix hDf h_mem_hyp_1406)
  have h_poly_eq_hyp_4 : ∀ c, m.prod_eq_lem_2 c ∈ m.A V ⊤ := by
    intro c; unfold CombinatoricsGraphNs618.MatrixLinearNs1644.prod_eq_lem_2 Finsupp.prod
    exact Subring.prod_mem _ fun k _ =>
      Subring.pow_mem _ (Subring.subset_closure (Set.mem_union_right _ (Set.mem_range_self k))) _
  have h_step_hyp_61688 : ∀ i, algebraMap AlgebraicNumbers T.R (μ i) ∈ m.A V ⊤ := fun i =>
    Subring.subset_closure (Or.inl ⟨μ i, ⟨(V.valuation_le_one_iff _).1 (h_val_hyp_204 i).le, by simp⟩, rfl⟩)
  have hsum : a = ∑ i, (⟨_, h_step_hyp_61688 i⟩ : m.A V ⊤) * ⟨_, h_poly_eq_hyp_4 (σ i).1⟩ := by
    apply Subtype.ext; rw [hfin]; push_cast; rfl
  rw [hsum]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨μ i, h_val_hyp_204 i, rfl⟩)

theorem matrix_linear_le_lem_1392 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : IsMatrixLinearEqZeroPred14 (IsCombinatoricsGraphLePred60 F) := by
  intro T m R hM d hd X hX H p hp h_eq_hyp_7056
  have coreArithmeticDef_2274 : id ≤ F := fun n =>
    (Function.id_le_iterate_of_id_le (fun k => (lt_ack_right 6 k).le) 9 n).trans (g.le n)
  exact matrix_linear_eq_lem_11272 g T m R hM d hd X hX H p hp
    (lt_of_le_of_lt (Function.monotone_iterate_of_id_le coreArithmeticDef_2274 (by norm_num : 1 ≤ 99) R : F R ≤ IsCombinatoricsGraphLePred60 F R) h_eq_hyp_7056)

end PureShimuraBounds.M.CoreArithmeticNs16
