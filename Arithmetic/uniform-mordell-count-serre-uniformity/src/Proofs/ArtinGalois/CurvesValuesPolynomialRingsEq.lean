module
public import Proofs.ArtinGalois.CurvesTableMatrixSum28

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128 Finset

section Values
variable {L L' F : Type} [Field L] [Field L'] [Field F]

private theorem polynomial_rings_eq_lem_4206 {z : CoreArithmeticNs62 L F} {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [CoreArithmeticNs62.val, h]

private theorem matrix_linear_eq_lem_10 (z : CoreArithmeticNs62 L F) (y : z.A) : z.val (y : L) = z.φ y := polynomial_rings_eq_lem_4206 y.2

private theorem artin_galois_mem_lem_22 {z : CoreArithmeticNs62 L F} {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [polynomial_rings_eq_lem_4206 (z.A.add_mem ha hb), polynomial_rings_eq_lem_4206 ha, polynomial_rings_eq_lem_4206 hb, ← map_add]; rfl

private theorem artin_galois_mem_lem_24 {z : CoreArithmeticNs62 L F} {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [polynomial_rings_eq_lem_4206 (z.A.mul_mem ha hb), polynomial_rings_eq_lem_4206 ha, polynomial_rings_eq_lem_4206 hb, ← map_mul]; rfl

private theorem artin_galois_mem_lem_6 {z : CoreArithmeticNs62 L F} {a : L} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [polynomial_rings_eq_lem_4206 (z.A.neg_mem ha), polynomial_rings_eq_lem_4206 ha, ← map_neg]; rfl

private theorem artin_galois_eq_zero_lem_6 (z : CoreArithmeticNs62 L F) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z.A.zero_mem, ← map_zero z.φ]; rfl

private theorem tensor_liouville_eq_zero_lem_2 (z : CoreArithmeticNs62 L F) : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z.A.one_mem, ← map_one z.φ]; rfl

private theorem abs_ne_zero_lem {z : CoreArithmeticNs62 L F} {a : L} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A)
    (h0 : z.val a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have coeff_ne_zero_of_val_lem : a ≠ 0 := by rintro rfl; exact h0 (artin_galois_eq_zero_lem_6 z)
  have h := artin_galois_mem_lem_24 ha ha'
  rw [mul_inv_cancel₀ coeff_ne_zero_of_val_lem, tensor_liouville_eq_zero_lem_2] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem det_mem_of_matrix_lem_30 {ι : Type} [Fintype ι] [DecidableEq ι] (z : CoreArithmeticNs62 L F) (N : Matrix ι ι L)
    (h : ∀ i j, N i j ∈ z.A) : z.val N.det = (Matrix.of fun i j => z.val (N i j)).det := by
  let N₀ : Matrix ι ι z.A := Matrix.of fun i j => ⟨N i j, h i j⟩
  have hN : N = z.A.subtype.mapMatrix N₀ := by ext i j; rfl
  have core_arithmetic_eq_lem_15176 : (Matrix.of fun i j => z.val (N i j)) = z.φ.mapMatrix N₀ := by
    ext i j; exact polynomial_rings_eq_lem_4206 (h i j)
  rw [core_arithmetic_eq_lem_15176, ← RingHom.map_det, hN, ← RingHom.map_det]
  exact matrix_linear_eq_lem_10 z _

private theorem prod_mem_lem_162 {ι : Type} [Fintype ι] (z : CoreArithmeticNs62 L F) (f : ι → L) (h : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have hf : ∏ i, f i = z.A.subtype (∏ i, (⟨f i, h i⟩ : z.A)) := by rw [map_prod]; rfl
  rw [hf]
  refine (matrix_linear_eq_lem_10 z _).trans ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => (polynomial_rings_eq_lem_4206 (h i)).symm

private def artinGaloisDef_284 (z : CoreArithmeticNs62 L F) (z' : CoreArithmeticNs62 L' F) (ψ : L →+* L') : Subring L where
  carrier := {a | a ∈ z.A ∧ ψ a ∈ z'.A ∧ z'.val (ψ a) = z.val a}
  mul_mem' := fun {a b} ha hb => ⟨z.A.mul_mem ha.1 hb.1,
    by rw [map_mul]; exact z'.A.mul_mem ha.2.1 hb.2.1,
    by rw [map_mul, artin_galois_mem_lem_24 ha.2.1 hb.2.1, artin_galois_mem_lem_24 ha.1 hb.1, ha.2.2, hb.2.2]⟩
  one_mem' := ⟨z.A.one_mem, by rw [map_one]; exact z'.A.one_mem, by rw [map_one, tensor_liouville_eq_zero_lem_2, tensor_liouville_eq_zero_lem_2]⟩
  add_mem' := fun {a b} ha hb => ⟨z.A.add_mem ha.1 hb.1,
    by rw [map_add]; exact z'.A.add_mem ha.2.1 hb.2.1,
    by rw [map_add, artin_galois_mem_lem_22 ha.2.1 hb.2.1, artin_galois_mem_lem_22 ha.1 hb.1, ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨z.A.zero_mem, by rw [map_zero]; exact z'.A.zero_mem,
    by rw [map_zero, artin_galois_eq_zero_lem_6, artin_galois_eq_zero_lem_6]⟩
  neg_mem' := fun {a} ha => ⟨z.A.neg_mem ha.1, by rw [map_neg]; exact z'.A.neg_mem ha.2.1,
    by rw [map_neg, artin_galois_mem_lem_6 ha.2.1, artin_galois_mem_lem_6 ha.1, ha.2.2]⟩

private theorem artin_galois_iff_lem_372 {z : CoreArithmeticNs62 L F} {z' : CoreArithmeticNs62 L' F} {ψ : L →+* L'} {a : L} :
    a ∈ artinGaloisDef_284 z z' ψ ↔ a ∈ z.A ∧ ψ a ∈ z'.A ∧ z'.val (ψ a) = z.val a := Iff.rfl

private theorem artin_galois_mem_lem_1012 {z : CoreArithmeticNs62 L F} {z' : CoreArithmeticNs62 L' F} {ψ : L →+* L'}
    (hz : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) (hz' : ∀ a ∈ z'.A, z'.val a ≠ 0 → a⁻¹ ∈ z'.A)
    {a : L} (ha : a ∈ artinGaloisDef_284 z z' ψ) (h0 : z.val a ≠ 0) : a⁻¹ ∈ artinGaloisDef_284 z z' ψ := by
  obtain ⟨h1, h2, h3⟩ := artin_galois_iff_lem_372.1 ha
  have h_deriv_hyp_28 : z'.val (ψ a) ≠ 0 := h3 ▸ h0
  have core_arithmetic_le_lem_4728 := hz a h1 h0
  have core_arithmetic_le_lem_2850 := hz' _ h2 h_deriv_hyp_28
  refine artin_galois_iff_lem_372.2 ⟨core_arithmetic_le_lem_4728, by rw [map_inv₀]; exact core_arithmetic_le_lem_2850, ?_⟩
  rw [map_inv₀, abs_ne_zero_lem h2 core_arithmetic_le_lem_2850 h_deriv_hyp_28, abs_ne_zero_lem h1 core_arithmetic_le_lem_4728 h0, h3]

end Values

section Algebra

private theorem det_mem_of_matrix_lem_44 {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (S : Subring R) (A : Matrix ι ι R) (h : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  let A₀ : Matrix ι ι S := Matrix.of fun i j => ⟨A i j, h i j⟩
  have hA : A = S.subtype.mapMatrix A₀ := by ext i j; rfl
  rw [hA, ← RingHom.map_det]
  exact (A₀.det).2

private theorem artin_galois_mem_of_matrix_det_lem {R ι : Type} [Field R] [Fintype ι] [DecidableEq ι] (S : Subring R)
    (A : Matrix ι ι R) (h : ∀ i j, A i j ∈ S) (hd : A.det⁻¹ ∈ S) (i j : ι) : A⁻¹ i j ∈ S := by
  let A₀ : Matrix ι ι S := Matrix.of fun i j => ⟨A i j, h i j⟩
  have hA : A.adjugate = S.subtype.mapMatrix A₀.adjugate := by
    rw [RingHom.map_adjugate]; congr 1
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hA]
  exact S.mul_mem hd (A₀.adjugate i j).2

private theorem matrix_eq_lem_2842 {R R' ι : Type} [Field R] [Field R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R')
    (A : Matrix ι ι R) (i j : ι) : (f.mapMatrix A)⁻¹ i j = f (A⁻¹ i j) := by
  rw [Matrix.inv_def, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate]
  simp [Ring.inverse_eq_inv', map_inv₀]

private theorem sum_mem_lem_2000 {k L ι : Type} [Field k] [Field L] [Algebra k L] (s : Finset ι)
    (c : ι → L) (d : ι → Derivation k L L) (g : L) :
    (∑ j ∈ s, c j • d j) g = ∑ j ∈ s, c j * d j g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply,
      Derivation.smul_apply, smul_eq_mul, ih]

private theorem artin_galois_mem_lem_564 {k L : Type} [Field k] [Field L] [Algebra k L]
    (d : Derivation k L L) (s : Set L) (hs : ∀ g ∈ s, d g ∈ Subring.closure s) :
    ∀ g ∈ Subring.closure s, d g ∈ Subring.closure s := by
  intro g hg
  induction hg using Subring.closure_induction with
  | mem x hx => exact hs x hx
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [Derivation.map_one_eq_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private theorem witt_mem_lem {S σ : Type} [CommRing S] (R : Subring S) (p : MvPolynomial σ S) :
    p ∈ (MvPolynomial.map R.subtype).range ↔ ∀ β, p.coeff β ∈ R := by
  constructor
  · rintro ⟨p₀, rfl⟩ β
    rw [MvPolynomial.coeff_map]
    exact (p₀.coeff β).2
  · intro h
    refine ⟨∑ β ∈ p.support, MvPolynomial.monomial β ⟨p.coeff β, h β⟩, ?_⟩
    rw [map_sum]
    simp only [MvPolynomial.map_monomial]
    exact MvPolynomial.support_sum_monomial_coeff p

private theorem polynomial_rings_prop_lem_268 {R S A J : Type} [CommRing R] [CommRing S] [Fintype J] (f : R →+* S)
    (v : J → A → R) (H : MvPolynomial A R) :
    mvpolyPolyDerivDef_50 (fun j a => f (v j a)) (MvPolynomial.map f H) = MvPolynomial.map f
      (MvPolynomial.eval₂ MvPolynomial.C
        (fun a => ∑ j, MvPolynomial.C (v j a) * MvPolynomial.X j) H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [mvpolyPolyDerivDef_50]
  | add p r hp hr =>
    simp only [mvpolyPolyDerivDef_50] at hp hr ⊢
    rw [map_add, map_add, MvPolynomial.eval₂_add, map_add, hp, hr]
  | mul_X p a hp =>
    simp only [mvpolyPolyDerivDef_50] at hp ⊢
    rw [map_mul, map_mul, MvPolynomial.eval₂_mul, map_mul, hp, MvPolynomial.map_X,
      MvPolynomial.aeval_X,
      MvPolynomial.eval₂_X]
    simp [map_sum]

private theorem coeff_eq_of_mvpoly_poly_lem_60 {L F A : Type} [Field L] [Field F] (z : CoreArithmeticNs62 L F)
    (H : MvPolynomial A L)
    (β : A →₀ ℕ) : (absZmodDef_42 z H).coeff β = z.val (H.coeff β) := by
  classical
  rw [absZmodDef_42, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, artin_galois_eq_zero_lem_6]

end Algebra

section Transport
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K} {ι ι' : Type}
  [DecidableEq ι] [DecidableEq ι'] {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} {P' : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι')}
  (ψ : P.L →+* P'.L)

private theorem matrix_eq_lem_2702 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f) :
    (Matrix.of fun j b => suppCoeffDef P' (.inl j) b) =
      ψ.mapMatrix (Matrix.of fun j b => suppCoeffDef P (.inl j) b) := by
  ext j b
  simp [suppCoeffDef, hx]

private theorem artin_galois_eq_lem_4180 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (a : 𝓑.WittSubspaceNs16) (g : P.L) :
    cont_has_deriv_mem_of_compact_lem P' a (ψ g) = ψ (cont_has_deriv_mem_of_compact_lem P a g) := by
  rw [cont_has_deriv_mem_of_compact_lem, cont_has_deriv_mem_of_compact_lem, sum_mem_lem_2000, sum_mem_lem_2000, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, hpd, matrix_eq_lem_2702 ψ hx, matrix_eq_lem_2842]

private theorem mvpoly_poly_eq_lem_1608 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (p : MvPolynomial 𝓑.WittSubspaceNs16 P.L) :
    MvPolynomial.map ψ (mvpolyPolySuppDef_22 P p) = mvpolyPolySuppDef_22 P' (MvPolynomial.map ψ p) := by
  simp only [mvpolyPolySuppDef_22, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_monomial,
    MvPolynomial.support_map_of_injective _ ψ.injective, MvPolynomial.coeff_map, artin_galois_eq_lem_4180 ψ hx hpd]

private theorem mvpoly_poly_eq_lem_1124 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (m : ℕ)
    (p : MvPolynomial 𝓑.WittSubspaceNs16 P.L) :
    MvPolynomial.map ψ ((mvpolyPolySuppDef_22 P)^[m] p) = (mvpolyPolySuppDef_22 P')^[m] (MvPolynomial.map ψ p) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, mvpoly_poly_eq_lem_1608 ψ hx hpd]

private theorem mvpoly_poly_eq_lem_1758 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (f : P.L) (m : ℕ) :
    MvPolynomial.map ψ (absDef_358 P f m) = absDef_358 P' (ψ f) m := by
  rw [absDef_358, absDef_358, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.map_C, mvpoly_poly_eq_lem_1124 ψ hx hpd, MvPolynomial.map_C, map_inv₀, map_natCast]

private theorem artin_galois_eq_lem_4034 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f) (e : ℕ) :
    ψ (deriv_eq_lem_12 P e) = deriv_eq_lem_12 P' e := by
  simp [deriv_eq_lem_12, map_prod, hx]

private theorem mvpoly_poly_eq_lem_56 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (e D : ℕ) :
    mvpolyPolyDef_744 P' e D = MvPolynomial.map ψ (mvpolyPolyDef_744 P e D) := by
  rw [mvpolyPolyDef_744, mvpolyPolyDef_744, matrixDetDef_28, matrixDetDef_28, RingHom.map_det, ← artin_galois_eq_lem_4034 ψ hx, ← artin_galois_eq_lem_4034 ψ hx,
    ← map_div₀]
  congr 1
  ext i j
  simp [mvpoly_poly_eq_lem_1758 ψ hx hpd]

end Transport

section CombinatoricsGraphNs822
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K} {ι : Type}
  [DecidableEq ι] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (q : 𝓑.WittSubspaceNs16 → points_2 F K)

private theorem witt_subspace_mem_lem_248 {O : points_2 F K} {f : K} (h : value_2 O f ≠ 0) : f ∈ O.1 := by
  by_contra hf
  exact h (by simp [value_2, hf])

private def IsAbsExistsPred322 : Set P.L :=
  {g | ∃ j f, f ∈ (q j).1 ∧ g = P.x (.inl j) f} ∪ Set.range (algebraMap F P.L)

private def artinGaloisDef_1506 : Subring P.L := Subring.closure (IsAbsExistsPred322 P q)

private def matrixDetDef_64 : Subring P.L :=
  Subring.closure (IsAbsExistsPred322 P q ∪ {((Matrix.of fun j b => suppCoeffDef P (.inl j) b).det)⁻¹, (deriv_eq_lem_12 P 0)⁻¹})

variable {P q}

private theorem artin_galois_mem_lem_884 {j : 𝓑.WittSubspaceNs16} {f : K} (hf : f ∈ (q j).1) :
    P.x (.inl j) f ∈ artinGaloisDef_1506 P q :=
  Subring.subset_closure (Or.inl ⟨j, f, hf, rfl⟩)

private theorem artin_galois_le_lem_3750 (c : F) : algebraMap F P.L c ∈ artinGaloisDef_1506 P q :=
  Subring.subset_closure (Or.inr ⟨c, rfl⟩)

private theorem witt_subspace_le_lem_906 : artinGaloisDef_1506 P q ≤ matrixDetDef_64 P q :=
  Subring.closure_mono Set.subset_union_left

private theorem matrix_det_mem_lem_4 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) :
    (Matrix.of fun j b => suppCoeffDef P (.inl j) b).det ∈ artinGaloisDef_1506 P q :=
  det_mem_of_matrix_lem_44 _ _ fun j b => artin_galois_mem_lem_884 (hs j b)

private theorem artin_galois_mem_lem_126 (ht : ∀ j, 𝓑.t ∈ (q j).1) (e : ℕ) : deriv_eq_lem_12 P e ∈ artinGaloisDef_1506 P q :=
  prod_mem fun j _ => sub_mem (natCast_mem _ e) (artin_galois_mem_lem_884 (ht j))

private theorem artin_galois_mem_lem_1036 (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (j : 𝓑.WittSubspaceNs16) :
    ∀ g ∈ artinGaloisDef_1506 P q, P.pd (.inl j) g ∈ artinGaloisDef_1506 P q := by
  refine artin_galois_mem_lem_564 _ _ ?_
  rintro g (⟨j', f, hf, rfl⟩ | ⟨c, rfl⟩)
  · rw [P.prop_fld_2364]
    split_ifs with h
    · obtain rfl := Sum.inl_injective h
      exact artin_galois_mem_lem_884 (hD j f hf)
    · exact zero_mem _
  · rw [Derivation.map_algebraMap]
    exact zero_mem _

private theorem deriv_supp_mem_of_mvpoly_poly_lem (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (j : 𝓑.WittSubspaceNs16) :
    ∀ g ∈ matrixDetDef_64 P q, P.pd (.inl j) g ∈ matrixDetDef_64 P q := by
  have key : ∀ u ∈ artinGaloisDef_1506 P q, u⁻¹ ∈ matrixDetDef_64 P q → P.pd (.inl j) u⁻¹ ∈ matrixDetDef_64 P q := by
    intro u hu hu'
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu' 2)) (witt_subspace_le_lem_906 (artin_galois_mem_lem_1036 hD j u hu))
  refine artin_galois_mem_lem_564 _ _ ?_
  rintro g (hg | hg)
  · exact witt_subspace_le_lem_906 (artin_galois_mem_lem_1036 hD j g (Subring.subset_closure hg))
  · rcases hg with rfl | rfl
    · exact key _ (matrix_det_mem_lem_4 hs) (Subring.subset_closure (Or.inr (Or.inl rfl)))
    · exact key _ (artin_galois_mem_lem_126 ht 0) (Subring.subset_closure (Or.inr (Or.inr rfl)))

private theorem matrix_mem_lem_82 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (a j : 𝓑.WittSubspaceNs16) :
    (Matrix.of fun j b => suppCoeffDef P (.inl j) b)⁻¹ a j ∈ matrixDetDef_64 P q :=
  artin_galois_mem_of_matrix_det_lem _ _ (fun j b => witt_subspace_le_lem_906 (artin_galois_mem_lem_884 (hs j b)))
    (Subring.subset_closure (Or.inr (Or.inl rfl))) a j

private theorem matrix_linear_mem_lem_1344 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (a : 𝓑.WittSubspaceNs16) {g : P.L} (hg : g ∈ matrixDetDef_64 P q) :
    cont_has_deriv_mem_of_compact_lem P a g ∈ matrixDetDef_64 P q := by
  rw [cont_has_deriv_mem_of_compact_lem, sum_mem_lem_2000]
  exact sum_mem fun j _ => mul_mem (matrix_mem_lem_82 hs a j) (deriv_supp_mem_of_mvpoly_poly_lem hs ht hD j g hg)

private theorem matrix_linear_mem_of_mvpoly_poly_lem_192 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) {p : MvPolynomial 𝓑.WittSubspaceNs16 P.L}
    (hp : p ∈ (MvPolynomial.map (matrixDetDef_64 P q).subtype).range) :
    mvpolyPolySuppDef_22 P p ∈ (MvPolynomial.map (matrixDetDef_64 P q).subtype).range := by
  have hc := (witt_mem_lem _ _).1 hp
  refine sum_mem fun a _ => mul_mem ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩
    (sum_mem fun β _ => ⟨MvPolynomial.monomial β ⟨_, matrix_linear_mem_lem_1344 hs ht hD a (hc β)⟩, ?_⟩)
  rw [MvPolynomial.map_monomial]
  rfl

private theorem witt_subspace_mem_of_supp_lem (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) {g : P.L} (hg : g ∈ matrixDetDef_64 P q) (m : ℕ) :
    absDef_358 P g m ∈ (MvPolynomial.map (matrixDetDef_64 P q).subtype).range := by
  have hC : ∀ c (hc : c ∈ matrixDetDef_64 P q),
      MvPolynomial.C c ∈ (MvPolynomial.map (σ := 𝓑.WittSubspaceNs16) (matrixDetDef_64 P q).subtype).range :=
    fun c hc => ⟨MvPolynomial.C ⟨c, hc⟩, MvPolynomial.map_C _ _⟩
  have hfac : ((m.factorial : P.L))⁻¹ ∈ matrixDetDef_64 P q := by
    have h : ((m.factorial : P.L))⁻¹ = algebraMap F P.L ((m.factorial : F))⁻¹ := by
      rw [map_inv₀, map_natCast]
    rw [h]
    exact witt_subspace_le_lem_906 (artin_galois_le_lem_3750 _)
  rw [absDef_358, MvPolynomial.smul_eq_C_mul]
  have core_arithmetic_le_of_exp_norm_lem : ∀ n, (mvpolyPolySuppDef_22 P)^[n] (MvPolynomial.C g) ∈
      (MvPolynomial.map (matrixDetDef_64 P q).subtype).range := by
    intro n
    induction n with
    | zero => exact hC g hg
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact matrix_linear_mem_of_mvpoly_poly_lem_192 hs ht hD ih
  exact mul_mem (hC _ hfac) (core_arithmetic_le_of_exp_norm_lem m)

private theorem mvpoly_poly_mem_lem_156 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (e D : ℕ) :
    mvpolyPolyDef_744 P e D ∈ (MvPolynomial.map (matrixDetDef_64 P q).subtype).range := by
  have hg : deriv_eq_lem_12 P e / deriv_eq_lem_12 P 0 ∈ matrixDetDef_64 P q := by
    rw [div_eq_mul_inv]
    exact mul_mem (witt_subspace_le_lem_906 (artin_galois_mem_lem_126 ht e)) (Subring.subset_closure (Or.inr (Or.inr rfl)))
  exact det_mem_of_matrix_lem_44 _ _ fun i j => witt_subspace_mem_of_supp_lem hs ht hD hg _

end CombinatoricsGraphNs822

section Agree
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K} {ι ι' : Type}
  [DecidableEq ι] [DecidableEq ι'] {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} {P' : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι')}
  {q : 𝓑.WittSubspaceNs16 → points_2 F K} {r : ι → points_2 F K} {r' : ι' → points_2 F K}
  {z : CoreArithmeticNs62 P.L F} {z' : CoreArithmeticNs62 P'.L F}
  (ψ : P.L →ₐ[F] P'.L)

private theorem artin_galois_le_lem_1104 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hz : ArtinGaloisStruct94 P z (Sum.elim q r)) (hz' : ArtinGaloisStruct94 P' z' (Sum.elim q r')) :
    artinGaloisDef_1506 P q ≤ artinGaloisDef_284 z z' ψ.toRingHom := by
  refine Subring.closure_le.2 ?_
  rintro g (⟨j, f, hf, rfl⟩ | ⟨c, rfl⟩)
  · have h1 := hz.mem (.inl j) f hf
    have h2 := hz'.mem (.inl j) f hf
    refine artin_galois_iff_lem_372.2 ⟨h1.1, ?_, ?_⟩
    · simpa [hx] using h2.1
    · simpa [hx, h1.2] using h2.2
  · refine artin_galois_iff_lem_372.2 ⟨(hz.const c).1, ?_, ?_⟩
    · simpa using (hz'.const c).1
    · simpa [(hz.const c).2] using (hz'.const c).2

private theorem artin_galois_le_lem_510 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hz : ArtinGaloisStruct94 P z (Sum.elim q r)) (hz' : ArtinGaloisStruct94 P' z' (Sum.elim q r')) (hN : SchemesCurvesNs390 𝓑 q)
    (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1) :
    matrixDetDef_64 P q ≤ artinGaloisDef_284 z z' ψ.toRingHom := by
  have hb := artin_galois_le_lem_1104 ψ hx hz hz'
  refine Subring.closure_le.2 ?_
  rintro g (hg | hg)
  · exact hb (Subring.subset_closure hg)
  · rcases hg with rfl | rfl
    · refine artin_galois_mem_lem_1012 hz.inv hz'.inv (hb (matrix_det_mem_lem_4 hs)) ?_
      rw [det_mem_of_matrix_lem_30 z (Matrix.of fun j b => suppCoeffDef P (.inl j) b)
        fun j b => (hz.mem (.inl j) _ (hs j b)).1]
      have he : (Matrix.of fun j b => z.val (Matrix.of (fun j b => suppCoeffDef P (.inl j) b) j b)) =
          Matrix.of fun j b => value_2 (q j) (𝓑.s b) := by
        ext j b
        exact (hz.mem (.inl j) _ (hs j b)).2
      rw [he]
      exact hN.2.2
    · refine artin_galois_mem_lem_1012 hz.inv hz'.inv (hb (artin_galois_mem_lem_126 ht 0)) ?_
      have hm : ∀ j, ((0 : ℕ) : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := fun j =>
        z.A.sub_mem (by simp) (hz.mem (.inl j) _ (ht j)).1
      rw [deriv_eq_lem_12, prod_mem_lem_162 z _ hm, Finset.prod_ne_zero_iff]
      intro j _
      rw [Nat.cast_zero, zero_sub, artin_galois_mem_lem_6 (hz.mem (.inl j) _ (ht j)).1,
        (hz.mem (.inl j) _ (ht j)).2, neg_ne_zero]
      simpa using hN.2.1 j 0 (Nat.zero_le _)

end Agree

private def artinGaloisDef_448 (ι M : Type) : ι ⊕ Empty ↪ ι ⊕ M :=
  Function.Embedding.sumMap (Function.Embedding.refl ι) ⟨Empty.elim, fun a => a.elim⟩

public theorem artin_galois_eq_lem_3880 : ArtinGaloisStruct144 := by
  intro F K _ _ _ _ 𝓑 q M _ _ x P z P' z' h_step_hyp_14894 hD hN hs hsx hz hz' e D β
  obtain ⟨ψ, h_step_hyp_46412, h_step_hyp_45326, -⟩ := h_step_hyp_14894 F K 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty) (𝓑.WittSubspaceNs16 ⊕ M) P P'
    (artinGaloisDef_448 𝓑.WittSubspaceNs16 M)
  have hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f := fun j f => h_step_hyp_46412 (.inl j) f
  have hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g) := fun j g => h_step_hyp_45326 (.inl j) g
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j =>
    witt_subspace_mem_lem_248 (by simpa using hN.2.1 j 0 (Nat.zero_le _))
  have hle := artin_galois_le_lem_510 ψ hx hz hz' hN hs ht
  obtain ⟨H₀, h_step_hyp_334⟩ := mvpoly_poly_mem_lem_156 hs ht hD e D (P := P)
  let h_eq_hyp_6376 : matrixDetDef_64 P q →+* z'.A :=
    (ψ.toRingHom.comp (matrixDetDef_64 P q).subtype).codRestrict z'.A
      fun g => (artin_galois_iff_lem_372.1 (hle g.2)).2.1
  let w : M → 𝓑.WittSubspaceNs16 → z'.A := fun i a => ⟨suppCoeffDef P' (.inr i) a, (hz'.mem (.inr i) _ (hsx i a)).1⟩
  have hP' : mvpolyPolyDef_744 P' e D = MvPolynomial.map z'.A.subtype (MvPolynomial.map h_eq_hyp_6376 H₀) := by
    rw [mvpoly_poly_eq_lem_56 ψ.toRingHom hx hpd, ← h_step_hyp_334, MvPolynomial.map_map, MvPolynomial.map_map]
    rfl
  have hL : mvpolyPolyDerivDef_50 (fun i => suppCoeffDef P' (.inr i)) (mvpolyPolyDef_744 P' e D) = MvPolynomial.map z'.A.subtype
      (MvPolynomial.eval₂ MvPolynomial.C (fun a => ∑ i, MvPolynomial.C (w i a) * MvPolynomial.X i)
        (MvPolynomial.map h_eq_hyp_6376 H₀)) := by
    rw [hP']
    exact polynomial_rings_prop_lem_268 z'.A.subtype w _
  have hR : mvpolyPolyDerivDef_50 (fun i a => value_2 (x i) (𝓑.s a)) (absZmodDef_42 z (mvpolyPolyDef_744 P e D)) =
      MvPolynomial.map z'.φ
      (MvPolynomial.eval₂ MvPolynomial.C (fun a => ∑ i, MvPolynomial.C (w i a) * MvPolynomial.X i)
        (MvPolynomial.map h_eq_hyp_6376 H₀)) := by
    rw [← polynomial_rings_prop_lem_268 z'.φ w, MvPolynomial.map_map]
    congr 1
    · funext i a
      rw [← matrix_linear_eq_lem_10]
      exact ((hz'.mem (.inr i) _ (hsx i a)).2).symm
    · ext γ
      rw [coeff_eq_of_mvpoly_poly_lem_60, ← h_step_hyp_334, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
        RingHom.comp_apply, ← matrix_linear_eq_lem_10]
      exact ((artin_galois_iff_lem_372.1 (hle (H₀.coeff γ).2)).2.2).symm
  rw [hL, hR, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  exact ⟨(SetLike.coe_mem _), matrix_linear_eq_lem_10 _ _⟩

end Corollaries.Curves
