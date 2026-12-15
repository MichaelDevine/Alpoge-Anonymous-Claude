module
public import Proofs.ArtinGalois.ArtinGaloisNs2960ArtinGaloisNs2150

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open MvPolynomial IntermediateField
namespace ArtinGaloisNs3100

variable {s : ℕ}

theorem artin_galois_eq_lem_4278 (X b : ℕ) : PolynomialRingsNs56 X b (0 : artinGaloisDef_1112 s) := by
  intro χ r hr _
  simp only [map_zero, norm_zero]
  exact pow_nonneg (mul_nonneg (Nat.cast_nonneg X) (by linarith)) b

theorem artin_galois_eq_lem_1448 {X : ℕ} (hX : 1 ≤ X) (b : ℕ) : PolynomialRingsNs56 X b (1 : artinGaloisDef_1112 s) := by
  intro χ r hr _
  simp only [map_one, norm_one]
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  exact one_le_pow₀ (by nlinarith)

theorem abs_sum_lt_lem_14 (hH : IsMvpolyPolyLePred26) {X h : ℕ} (hX : 2 ≤ X) (n : ℕ) (f : ℕ → artinGaloisDef_1112 s)
    (hf : ∀ i < n, PolynomialRingsNs56 X h (f i)) : PolynomialRingsNs56 X (h + n) (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simpa using artin_galois_eq_lem_4278 X h
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun i hi => hf i (by omega)
    have h2 := hf n (by omega)
    exact (hH s X _ _ _ 0 hX).1 ((hH s X (h + n) h _ _ hX).2.2.1 h1 h2) (by omega)

theorem abs_sum_lt_lem (hH : IsMvpolyPolyLePred26) {X b : ℕ} (hX : 2 ≤ X) {y : artinGaloisDef_1112 s} (hy : PolynomialRingsNs56 X b y) (k : ℕ) :
    PolynomialRingsNs56 X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using artin_galois_eq_lem_1448 (s := s) (by omega) 0
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact (hH s X (k * b) b _ _ hX).2.2.2.1 ih hy

theorem coeff_nat_deg_prop_lem_8 (hH : IsMvpolyPolyLePred26) {X a b : ℕ} (hX : 2 ≤ X) {Θ : artinGaloisDef_1112 s}
    (hΘ : PolynomialRingsNs56 X b Θ) (hw : ∀ k, ConvexMeasurePermNs X a ((minpoly (mvpolyPolyDef_380 s) Θ).coeff k)) (i : ℕ) :
    PolynomialRingsNs56 X ((minpoly (mvpolyPolyDef_380 s) Θ).natDegree * (a + b + 1)) ((minpolyDiv (mvpolyPolyDef_380 s) Θ).coeff i) := by
  have hint : IsIntegral (mvpolyPolyDef_380 s) Θ := integralClosure.isIntegral Θ
  have key : ∀ k i, (minpoly (mvpolyPolyDef_380 s) Θ).natDegree ≤ i + k →
      PolynomialRingsNs56 X (k * (a + b + 1)) ((minpolyDiv (mvpolyPolyDef_380 s) Θ).coeff i) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (natDegree_minpolyDiv_lt hint) (by omega))]
      exact artin_galois_eq_lem_4278 X _
    | succ k ih =>
      intro i hi
      rw [coeff_minpolyDiv]
      have h1 := (hH s X a a 0 0 hX).2.2.2.2.1 _ (hw (i + 1))
      have h2 := (hH s X (k * (a + b + 1)) b _ _ hX).2.2.2.1 (ih (i + 1) (by omega)) hΘ
      have h3 := (hH s X a (k * (a + b + 1) + b) _ _ hX).2.2.1 h1 h2
      refine (hH s X _ _ _ 0 hX).1 h3 ?_
      rw [add_mul, one_mul]
      generalize k * (a + b + 1) = m
      omega
  exact key _ i (by omega)

theorem artin_galois_eq_of_inj_lem_52 {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) (hf : Function.Injective f) (x : S) :
    (minpolyDiv R x).map (f : S →+* T) = minpolyDiv R (f x) := by
  unfold minpolyDiv
  rw [Polynomial.map_divByMonic _ (Polynomial.monic_X_sub_C x), Polynomial.map_map, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, f.comp_algebraMap, minpoly.algHom_eq f hf]
  rfl

theorem poly_deriv_prop_of_separable_sum_lem {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) (x : L) :
    x = ∑ i : Fin pb.dim, Algebra.trace F L (x * ((minpolyDiv F pb.gen).coeff i /
      Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)))) • pb.gen ^ (i : ℕ) := by
  conv_lhs => rw [← pb.basis.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerBasis.coe_basis, ← Module.Basis.traceDual_powerBasis_eq, ← Algebra.traceForm_apply]
  congr 1
  conv_lhs => rw [← pb.basis.traceDual_traceDual]
  rw [Module.Basis.traceDual_repr_apply]

abbrev matrixLinearDef_20 (Θ : artinGaloisDef_1112 s) : artinGaloisDef_666 s := (Θ : artinGaloisDef_666 s)

theorem coeff_eq_lem_1014 (Θ : artinGaloisDef_1112 s) (i : ℕ) :
    (((minpolyDiv (mvpolyPolyDef_380 s) Θ).coeff i : artinGaloisDef_1112 s) : artinGaloisDef_666 s) =
      (((minpolyDiv (artinGaloisDef_1536 s) (AdjoinSimple.gen (artinGaloisDef_1536 s) (matrixLinearDef_20 Θ))).coeff i : (artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯) :
        artinGaloisDef_666 s) := by
  have h1 := congrArg (fun p => Polynomial.coeff p i) (artin_galois_eq_of_inj_lem_52 (artinGaloisDef_1112 s).val Subtype.val_injective Θ)
  have h3 := congrArg (fun p => Polynomial.coeff p i)
    (artin_galois_eq_of_inj_lem_52 ((artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯).val Subtype.val_injective (AdjoinSimple.gen (artinGaloisDef_1536 s) (matrixLinearDef_20 Θ)))
  simp only [Polynomial.coeff_map] at h1 h3
  have h2 : minpolyDiv (mvpolyPolyDef_380 s) (matrixLinearDef_20 Θ) = minpolyDiv (artinGaloisDef_1536 s) (matrixLinearDef_20 Θ) :=
    minpolyDiv_eq_of_isIntegrallyClosed (K := artinGaloisDef_1536 s) Θ.2
  exact h1.trans ((congrArg (fun p => Polynomial.coeff p i) h2).trans h3.symm)

theorem poly_deriv_eq_lem_28 (Θ : artinGaloisDef_1112 s) :
    ((Polynomial.aeval Θ (Polynomial.derivative (minpoly (mvpolyPolyDef_380 s) Θ)) : artinGaloisDef_1112 s) : artinGaloisDef_666 s) =
      ((Polynomial.aeval (AdjoinSimple.gen (artinGaloisDef_1536 s) (matrixLinearDef_20 Θ))
        (Polynomial.derivative (minpoly (artinGaloisDef_1536 s) (AdjoinSimple.gen (artinGaloisDef_1536 s) (matrixLinearDef_20 Θ)))) :
          (artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯) : artinGaloisDef_666 s) := by
  have e1 := Polynomial.aeval_algHom_apply (artinGaloisDef_1112 s).val Θ (Polynomial.derivative (minpoly (mvpolyPolyDef_380 s) Θ))
  have e2 := Polynomial.aeval_algHom_apply ((artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯).val (AdjoinSimple.gen (artinGaloisDef_1536 s) (matrixLinearDef_20 Θ))
    (Polynomial.derivative (minpoly (artinGaloisDef_1536 s) (AdjoinSimple.gen (artinGaloisDef_1536 s) (matrixLinearDef_20 Θ))))
  simp only [Subalgebra.coe_val, IntermediateField.coe_val] at e1 e2
  have m1 : minpoly (mvpolyPolyDef_380 s) Θ = minpoly (mvpolyPolyDef_380 s) (matrixLinearDef_20 Θ) :=
    (minpoly.algHom_eq (artinGaloisDef_1112 s).val Subtype.val_injective Θ).symm
  have log_sum_prod_exists_lem : minpoly (artinGaloisDef_1536 s) (AdjoinSimple.gen (artinGaloisDef_1536 s) (matrixLinearDef_20 Θ)) = minpoly (artinGaloisDef_1536 s) (matrixLinearDef_20 Θ) :=
    (minpoly.algHom_eq ((artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯).val Subtype.val_injective _).symm
  rw [← e1, ← e2, m1, log_sum_prod_exists_lem, minpoly.isIntegrallyClosed_eq_field_fractions' (artinGaloisDef_1536 s) Θ.2,
    Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  rfl

theorem poly_deriv_mem_of_separable_lem {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) (x y : L) :
    Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)) * y * x = ∑ i ∈ Finset.range pb.dim,
      algebraMap F L (Algebra.trace F L (x * (minpolyDiv F pb.gen).coeff i * y)) * pb.gen ^ i := by
  have h0 : Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F pb.gen).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have e : ∀ w c : L, w ≠ 0 → w * y * x * (c / w) = x * c * y := fun w c hw => by
    rw [mul_div_assoc', div_eq_iff hw]
    ring
  refine (poly_deriv_prop_of_separable_sum_lem pb _).trans ?_
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [e _ _ h0, Algebra.smul_def]

theorem polynomial_rings_prop_lem_292 (Θ : artinGaloisDef_1112 s) : IsIntegral (artinGaloisDef_1536 s) (matrixLinearDef_20 Θ) :=
  (Θ.2 : IsIntegral (mvpolyPolyDef_380 s) (matrixLinearDef_20 Θ)).tower_top

theorem nat_deg_eq_lem_82 (Θ : artinGaloisDef_1112 s) :
    (minpoly (artinGaloisDef_1536 s) (matrixLinearDef_20 Θ)).natDegree = (minpoly (mvpolyPolyDef_380 s) Θ).natDegree := by
  have int : IsIntegral (mvpolyPolyDef_380 s) (matrixLinearDef_20 Θ) := Θ.2
  have m : minpoly (mvpolyPolyDef_380 s) Θ = minpoly (mvpolyPolyDef_380 s) (matrixLinearDef_20 Θ) :=
    (minpoly.algHom_eq (artinGaloisDef_1112 s).val Subtype.val_injective Θ).symm
  rw [m, minpoly.isIntegrallyClosed_eq_field_fractions' (artinGaloisDef_1536 s) int, (minpoly.monic int).natDegree_map]

theorem coeff_mem_of_witt_lem_26 {Θ x y : artinGaloisDef_1112 s} (hx : (x : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯)
    (hy : (y : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯) (i : ℕ) :
    ((x * (minpolyDiv (mvpolyPolyDef_380 s) Θ).coeff i * y : artinGaloisDef_1112 s) : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯ := by
  have hb : (((minpolyDiv (mvpolyPolyDef_380 s) Θ).coeff i : artinGaloisDef_1112 s) : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯ := by
    rw [coeff_eq_lem_1014]
    exact Subtype.mem _
  exact mul_mem (mul_mem hx hb) hy

theorem poly_deriv_nat_deg_mem_lem {Θ x y : artinGaloisDef_1112 s} (hx : (x : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯)
    (hy : (y : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯) {P : ℕ → mvpolyPolyDef_380 s}
    (hP : ∀ i, algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) (P i) =
      Algebra.trace (artinGaloisDef_1536 s) (artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯ ⟨_, coeff_mem_of_witt_lem_26 hx hy i⟩) :
    Polynomial.aeval Θ (Polynomial.derivative (minpoly (mvpolyPolyDef_380 s) Θ)) * y * x =
      ∑ i ∈ Finset.range (minpoly (mvpolyPolyDef_380 s) Θ).natDegree, artinGaloisDef_46 (P i) * Θ ^ i := by
  haveI : FiniteDimensional (artinGaloisDef_1536 s) (artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯ := adjoin.finiteDimensional (polynomial_rings_prop_lem_292 Θ)
  have h := poly_deriv_mem_of_separable_lem (adjoin.powerBasis (polynomial_rings_prop_lem_292 Θ)) ⟨x, hx⟩ ⟨y, hy⟩
  have e : ∀ i, (⟨x, hx⟩ * (minpolyDiv (artinGaloisDef_1536 s) (adjoin.powerBasis (polynomial_rings_prop_lem_292 Θ)).gen).coeff i * ⟨y, hy⟩ :
      (artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯) = ⟨_, coeff_mem_of_witt_lem_26 hx hy i⟩ := fun i =>
    Subtype.ext (congrArg (fun t : artinGaloisDef_666 s => (x : artinGaloisDef_666 s) * t * y) (coeff_eq_lem_1014 Θ i).symm)
  have dim : (adjoin.powerBasis (polynomial_rings_prop_lem_292 Θ)).dim = (minpoly (mvpolyPolyDef_380 s) Θ).natDegree :=
    nat_deg_eq_lem_82 Θ
  rw [Finset.sum_congr rfl fun i _ => by rw [e i, ← hP i], dim] at h
  have h' := congrArg ((artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯).val h
  rw [map_sum] at h'
  refine Subtype.ext ((congrArg (fun t : artinGaloisDef_666 s => t * y * x) (poly_deriv_eq_lem_28 Θ)).trans
    (h'.trans (Eq.trans ?_ (map_sum (artinGaloisDef_1112 s).val _ _).symm)))
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow]
  rfl

theorem convex_measure_le_lem_1580 {σ : Type} {X a b : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : ConvexMeasurePermNs X a P) (hab : a ≤ b) :
    ConvexMeasurePermNs X b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by omega) hab)⟩

def artinGaloisDef_1566 (b : ℕ) : ℕ := b * ((b + 1) * (b * b + b) + b + 1)

def artinGaloisDef_1414 (b : ℕ) : ℕ := 2 * (b * (artinGaloisDef_1566 b + b * b + b) + b)

def matrixLinearDef_866 (b : ℕ) : ℕ := (b + 1) * (b + artinGaloisDef_1566 b + artinGaloisDef_1414 b + b)

theorem artin_galois_prop_lem_2220 (hH : IsMvpolyPolyLePred26) (hC : IsCoeffTotDegLePred) (hM : IsFinrankNatDegExistsPred6) {G : ℕ → ℕ}
    (hG : ∀ b, matrixLinearDef_866 b ≤ G b) : IsPolyDerivNatDegExistsPred G := by
  intro X b s Θ hX hs hΘ hn
  haveI : FiniteDimensional (artinGaloisDef_1536 s) (artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯ := adjoin.finiteDimensional (polynomial_rings_prop_lem_292 Θ)
  have rank : Module.finrank (artinGaloisDef_1536 s) (artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯ ≤ b := by
    rw [adjoin.finrank (polynomial_rings_prop_lem_292 Θ), nat_deg_eq_lem_82]
    exact hn
  have mono : ∀ {a c : ℕ} {y : artinGaloisDef_1112 s}, PolynomialRingsNs56 X a y → a ≤ c → PolynomialRingsNs56 X c y := fun h hac => (hH s X _ _ _ 0 hX).1 h hac
  have mul : ∀ {a c : ℕ} {y y' : artinGaloisDef_1112 s}, PolynomialRingsNs56 X a y → PolynomialRingsNs56 X c y' → PolynomialRingsNs56 X (a + c) (y * y') :=
    fun h h' => (hH s X _ _ _ _ hX).2.2.2.1 h h'
  have quot : ∀ i, PolynomialRingsNs56 X (artinGaloisDef_1566 b) ((minpolyDiv (mvpolyPolyDef_380 s) Θ).coeff i) := fun i => by
    refine mono (coeff_nat_deg_prop_lem_8 hH hX hΘ
      (hM X b b s _ Θ (mem_adjoin_simple_self (artinGaloisDef_1536 s) (matrixLinearDef_20 Θ)) hX rank hΘ).1.2 i) ?_
    rw [artinGaloisDef_1566]
    gcongr
  have deriv : PolynomialRingsNs56 X (artinGaloisDef_1566 b + b * b + b)
      (Polynomial.aeval Θ (Polynomial.derivative (minpoly (mvpolyPolyDef_380 s) Θ))) := by
    rw [← eval_minpolyDiv_self, Polynomial.eval_eq_sum_range'
      ((natDegree_minpolyDiv_lt (integralClosure.isIntegral Θ)).trans_le hn)]
    exact abs_sum_lt_lem_14 hH hX b _ fun i hi =>
      mul (quot i) (mono (abs_sum_lt_lem hH hX hΘ i) (Nat.mul_le_mul_right b hi.le))
  have mem : ((Polynomial.aeval Θ (Polynomial.derivative (minpoly (mvpolyPolyDef_380 s) Θ)) : artinGaloisDef_1112 s) : artinGaloisDef_666 s) ∈
      (artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯ := by
    rw [poly_deriv_eq_lem_28]
    exact Subtype.mem _
  have ne : Polynomial.aeval Θ (Polynomial.derivative (minpoly (mvpolyPolyDef_380 s) Θ)) ≠ 0 := fun h0 => by
    have h := poly_deriv_eq_lem_28 Θ
    rw [h0] at h
    exact (Algebra.IsSeparable.isSeparable (artinGaloisDef_1536 s) (AdjoinSimple.gen (artinGaloisDef_1536 s) (matrixLinearDef_20 Θ))).aeval_derivative_ne_zero
      (minpoly.aeval _ _) (Subtype.ext h.symm)
  obtain ⟨ν, y', hy', hν, h_lt_hyp_468, h_step_hyp_24422, h_step_hyp_5202⟩ := (hM X _ b s _ _ mem hX rank deriv).2.2.2
  have expand : ∀ (x : artinGaloisDef_1112 s) (h : ℕ), (x : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮matrixLinearDef_20 Θ⟯ → PolynomialRingsNs56 X h x →
      ∃ e : Polynomial (mvpolyPolyDef_380 s), MatrixLinearNs2674 X ((b + 1) * (h + artinGaloisDef_1566 b + artinGaloisDef_1414 b + b)) e ∧
        artinGaloisDef_46 ν * x = Polynomial.aeval Θ e := fun x h hx matrixLinearDef_1608 => by
    choose P hP artinGaloisDef_1286 using fun i =>
      (hM X _ b s _ _ (coeff_mem_of_witt_lem_26 hx hy' i) hX rank (mul (mul matrixLinearDef_1608 (quot i)) h_step_hyp_5202)).2.2.1
    have coeff : ∀ k, (∑ i ∈ Finset.range (minpoly (mvpolyPolyDef_380 s) Θ).natDegree,
        Polynomial.C (P i) * Polynomial.X ^ i).coeff k = if k < (minpoly (mvpolyPolyDef_380 s) Θ).natDegree then P k else 0 :=
      fun k => by
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    have hb : b ≤ (b + 1) * (h + artinGaloisDef_1566 b + artinGaloisDef_1414 b + b) :=
      (Nat.le_add_left b _).trans (Nat.le_mul_of_pos_left _ b.succ_pos)
    refine ⟨∑ i ∈ Finset.range (minpoly (mvpolyPolyDef_380 s) Θ).natDegree, Polynomial.C (P i) * Polynomial.X ^ i,
      ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k => ?_⟩, ?_⟩
    · rw [coeff, if_neg (not_lt.2 ((hn.trans hb).trans hk.le))]
    · rw [coeff]
      split_ifs
      · refine convex_measure_le_lem_1580 hX (hC X _ s (P k) hX (artinGaloisDef_1286 k)).2.2 ?_
        rw [add_one_mul, add_comm]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _
      · exact ⟨by simp, by simp [mvpolyPolySuppDef_48]⟩
    · rw [hν, poly_deriv_nat_deg_mem_lem hx hy' hP]
      simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  refine ⟨ν, h_lt_hyp_468 ne, convex_measure_le_lem_1580 hX (hC X _ s ν hX h_step_hyp_24422).2.2 (le_trans ?_ (hG b)), ?_, fun y hy IsMatrixSumEqPred2 => ?_⟩
  · change artinGaloisDef_1414 b + s * artinGaloisDef_1414 b ≤ _
    rw [matrixLinearDef_866, ← one_add_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  · obtain ⟨e, -, he⟩ := expand y' _ hy' h_step_hyp_5202
    refine ⟨e, ?_⟩
    rw [← he, map_pow]
    linear_combination (-artinGaloisDef_46 ν) * hν
  · obtain ⟨e, polynomial_rings_eq_lem_2330, he⟩ := expand y b hy IsMatrixSumEqPred2
    exact ⟨e, ⟨polynomial_rings_eq_lem_2330.1.trans (hG b), fun k => convex_measure_le_lem_1580 hX (polynomial_rings_eq_lem_2330.2 k) (hG b)⟩, he⟩

end ArtinGaloisNs3100

theorem artin_galois_eq_lem_4044 : IsArtinGaloisEqPred1178 := fun hH _ hC hM =>
  ⟨ArtinGaloisNs3100.matrixLinearDef_866, fun _ _ hG => ArtinGaloisNs3100.artin_galois_prop_lem_2220 hH hC hM hG⟩

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
