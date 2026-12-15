import Proofs.SchemesCurves.ArtinGaloisNs2366AnalyticNeZero

open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.ArtinGaloisNs2366

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : artinGaloisDef_782 →+* ℂ}
    {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ →
    ℂ}
  {K F : artinGaloisDef_1604}
section
variable {A R σ M : Type} [CommRing A] [CommRing R] [AddCommMonoid M]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_78 (g : A →+* R)
    (χ : Multiplicative M →* R)
    {w : σ → M} {p : MvPolynomial σ A}
    {d : M} (hp : IsWeightedHomogeneous w p d) (v : σ → R) :
    eval₂ g (fun s => χ (.ofAdd (w s)) * v s) p = χ (.ofAdd d) * eval₂ g v p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← hp (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum, ofAdd_sum, map_prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ofAdd_nsmul, map_pow]
  ring

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1042 (g : A →+* R) {p : MvPolynomial σ A} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : R)
    (v : σ → R) : eval₂ g (c • v) p = c ^ d * eval₂ g v p := by
  have := witt_subspace_eq_of_mvpoly_poly_lem_78 g (powersHom R c) hp v
  simp only [Pi.one_apply, powersHom_apply, toAdd_ofAdd, pow_one] at this
  exact this

private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_40 (g : A →+* R) {p : MvPolynomial (Σ _ : Fin 3, σ) A}
    {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, σ => Finsupp.single s.1 1) p d)
    (c : Fin 3 → R) (v : Fin 3 → σ → R) (h : eval₂ g (fun s => v s.1 s.2) p = 0) :
    eval₂ g (fun s => (c s.1 • v s.1) s.2) p = 0 := by
  let χ : Multiplicative (Fin 3 →₀ ℕ) →* R :=
    { toFun := fun a => ∏ j, c j ^ a.toAdd j
      map_one' := by simp
      map_mul' := fun a b => by simp [pow_add, Finset.prod_mul_distrib] }
  have := witt_subspace_eq_of_mvpoly_poly_lem_78 g χ hp fun s => v s.1 s.2
  rw [h, mul_zero] at this
  rw [← this]
  congr 1
  ext s
  simp [χ, Finsupp.single_apply, pow_ite]

private theorem weighted_homog_prop_of_mvpoly_poly_lem_74 {τ N : Type} [AddCommMonoid N] (φ : M →+ N)
    {w : σ →
    M} {w' : τ → N}
    {k : σ → τ} (hk : ∀ s, w' (k s) = φ (w s)) {p : MvPolynomial σ A} {d : M}
    (hp : IsWeightedHomogeneous w p d) : IsWeightedHomogeneous w' (rename k p) (φ d) := by
  intro m hm
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero k p m hm
  rw [← hp hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul ..), map_finsuppSum]
  simp only [hk, map_nsmul]

theorem diff_eq_of_mvpoly_poly_lem_24 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : A →+* ℂ)
    {v : X → σ → ℂ} (h : ∀ s, Differentiable ℂ fun x => v x s) (p : MvPolynomial σ A) :
    Differentiable ℂ fun x => eval₂ g (v x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p s hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (h s)

end

private theorem witt_subspace_eq_of_mvpoly_poly_lem_116 {σ : Type} (y : σ →
    artinGaloisDef_782) (p : MvPolynomial σ artinGaloisDef_782) :
    eval₂ e (fun s => e (y s)) p = e (eval y p) := by
  rw [← eval₂_id, eval₂_comp_left, RingHom.comp_id]
  rfl

private theorem witt_subspace_eq_lem_3158 {σ : Type} {y y' : σ →
    artinGaloisDef_782} {c : ℂ} (h0 : y' ≠ 0)
    (h : (fun i => e (y i)) = c • fun i => e (y' i)) : ∃ c' : artinGaloisDef_782, y = c' • y' := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  refine ⟨y j / y' j, funext fun i => e.injective ?_⟩
  have a := congrFun h i
  have b := congrFun h j
  have : e (y' j) ≠ 0 := (map_ne_zero e).2 hj
  simp only [Pi.smul_apply, smul_eq_mul] at a b ⊢
  rw [map_mul, map_div₀, a, b, mul_div_cancel_right₀ _ this]

variable (e f) in
def IsWittSubspaceExistsPred292 (z : E) (y : ι → artinGaloisDef_782) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ f z = c • fun i => e (y i)

section
variable (h : SchemesCurvesNs270 e Λ f) {z w : E} {y y' : ι → artinGaloisDef_782}
include h
omit [FiniteDimensional ℂ E]

private theorem witt_subspace_prop_lem_318 {c : ℂ} (k : f z = c • fun i => e (y i)) :
    IsWittSubspaceExistsPred292 e f z y :=
  ⟨c, fun c0 => h.ne z (by rw [k, c0, zero_smul]), k⟩

private theorem witt_subspace_ne_zero_lem_32 (k : IsWittSubspaceExistsPred292 e f z y) : y ≠ 0 := by
  rintro rfl
  obtain ⟨c, -, k⟩ := k
  exact h.ne z (k.trans (funext fun i => by simp))

private theorem witt_subspace_eq_lem_1178 (k : IsWittSubspaceExistsPred292 e f z y)
    (k' : IsWittSubspaceExistsPred292 e f w y') {a : artinGaloisDef_782} (ha : y = a • y') :
    (z : E ⧸ Λ) = w := by
  obtain ⟨c, -, k⟩ := k
  obtain ⟨c', c0, k'⟩ := k'
  refine QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj z w).1 ⟨c * e a / c', ?_⟩)
  rw [k, k', ha]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  field_simp

private theorem witt_subspace_prop_lem_534 (k : IsWittSubspaceExistsPred292 e f z y)
    (k' : (w : E ⧸ Λ) = z) :
    IsWittSubspaceExistsPred292 e f w y := by
  obtain ⟨c, -, k⟩ := k
  obtain ⟨a, ha⟩ := (h.inj w z).2 (QuotientAddGroup.eq_iff_sub_mem.1 k')
  exact witt_subspace_prop_lem_318 h (by rw [ha, k, smul_smul])

omit h [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] in
private theorem witt_subspace_eq_lem_3150 (k : IsWittSubspaceExistsPred292 e f z y)
    (k' : IsWittSubspaceExistsPred292 e f z y') (h0 : y' ≠ 0) : ∃ a : artinGaloisDef_782, y = a • y' := by
  obtain ⟨c, c0, k⟩ := k
  obtain ⟨c', -, k'⟩ := k'
  exact witt_subspace_eq_lem_3158 (e := e) (c := c⁻¹ * c') h0 (by
    rw [mul_smul, ← k', k, inv_smul_smul₀ c0])

private theorem witt_subspace_eq_lem_1872 {σ : RingAut ℂ} {φ : E ⧸ Λ →+ E ⧸ Λ}
    (v : IsSchemesCurvesPropPred30 f σ φ)
    {g : RingAut artinGaloisDef_782}
    (hg : ∀ a, σ (e a) = e (g a)) (k : IsWittSubspaceExistsPred292 e f z y) (k' : φ z = w) :
    IsWittSubspaceExistsPred292 e f w fun i => g (y i) := by
  obtain ⟨c, c0, k⟩ := k
  obtain ⟨a, ha⟩ := v z w k'
  have a0 : a ≠ 0 := by
    rintro rfl
    exact h.ne z (funext fun i => σ.injective (by simpa using congrFun ha i))
  refine witt_subspace_prop_lem_318 h (c := a⁻¹ * σ c) ?_
  rw [mul_smul, eq_inv_smul_iff₀ a0, ← ha, k]
  ext i
  simp [hg]

end

private theorem witt_subspace_iff_lem_126 (h : SchemesCurvesNs270 e Λ f) :
    ∃ G : AddSubgroup (E ⧸ Λ), ∀ z : E, (z : E ⧸ Λ) ∈ G ↔ ∃ y, IsWittSubspaceExistsPred292 e f z y := by
  let T : (Fin 2 → E) →L[ℂ] E := .proj 0 - .proj 1
  refine ⟨AddSubgroup.ofSub {a | ∃ y, IsWittSubspaceExistsPred292 e f a.out y} ⟨0, ?_⟩ fun a ⟨y, hy⟩ b ⟨y',
    hy'⟩ => ?_,
    fun z => exists_congr fun y =>
      ⟨fun k => witt_subspace_prop_lem_534 h k (Quotient.out_eq _).symm,
      fun k => witt_subspace_prop_lem_534 h k (Quotient.out_eq _)⟩⟩
  · obtain ⟨c, y, k⟩ := h.alg 0 1 one_ne_zero (by simp)
    exact ⟨y, witt_subspace_prop_lem_534 h (witt_subspace_prop_lem_318 h k)
      (Quotient.out_eq _)⟩
  · obtain ⟨c, y'', k⟩ :=
      h.schemes_curves_exists_lem_276 h T (fun z hz => sub_mem (hz 0) (hz 1)) (z := ![a.out, b.out])
      (Fin.forall_fin_two.2 ⟨hy.imp fun _ k => ⟨_, k.2⟩, hy'.imp fun _ k => ⟨_, k.2⟩⟩)
    refine ⟨y'', witt_subspace_prop_lem_534 h (witt_subspace_prop_lem_318 h k)
      ((Quotient.out_eq _).trans ?_)⟩
    show _ = ((a.out - b.out : E) : E ⧸ Λ)
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq', sub_eq_add_neg]

private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_10 (h : SchemesCurvesNs270 e Λ f)
    {p : MvPolynomial ι artinGaloisDef_782}
    (k : ∀ z y, IsWittSubspaceExistsPred292 e f z y → ∀ c : artinGaloisDef_782, eval (c • y) p = 0) (c : ℂ) (z : E) :
    eval₂ e (c • f z) p = 0 := by
  have d := diff_eq_of_mvpoly_poly_lem_24 e (v := fun z => c • f z)
    (fun s => (differentiable_pi.1 h.diff s).const_smul c) p
  refine congrFun (d.continuous.ext_on h.abs_exists_lem_46 continuous_const fun z ⟨n, n0, hn⟩ => ?_) z
  obtain ⟨a, y, hy⟩ := h.alg z n n0 hn
  let Q : Polynomial ℂ := eval₂ (Polynomial.C.comp e)
    (fun i => Polynomial.X * Polynomial.C (e (y i))) p
  have hQ : ∀ t, Q.eval t = eval₂ e (t • fun i => e (y i)) p := fun t => by
    rw [← Polynomial.coe_evalRingHom, eval₂_comp_left]
    congr 1 <;> ext <;> simp
    exact mul_comm _ _
  have : Q = 0 := Q.eq_zero_of_infinite_isRoot ((Set.infinite_range_of_injective
    (Nat.cast_injective (R := ℂ))).mono (by
      rintro _ ⟨m, rfl⟩
      have := congrArg e (k z y (witt_subspace_prop_lem_318 h hy) m)
      rw [← witt_subspace_eq_of_mvpoly_poly_lem_116, map_zero] at this
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hQ, ← this]
      congr 1
      ext i
      simp))
  show eval₂ e (c • f z) p = 0
  rw [hy, smul_smul, ← hQ, this, Polynomial.eval_zero]

omit [FiniteDimensional ℂ E] in
private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem (h : SchemesCurvesNs270 e Λ f)
    {p q : MvPolynomial ι artinGaloisDef_782}
    (k : ∀ (c : ℂ) z, eval₂ e (c • f z) (p * q) = 0) :
    (∀ (c : ℂ) z, eval₂ e (c • f z) p = 0) ∨ ∀ (c : ℂ) z, eval₂ e (c • f z) q = 0 := by
  by_contra! n
  obtain ⟨⟨c, z, h1⟩, c', z', h2⟩ := n
  have d : ∀ r : MvPolynomial ι artinGaloisDef_782, AnalyticOnNhd ℂ
      (fun t : ℂ => eval₂ e ((c + t * (c' - c)) • f (z + t • (z' - z))) r) Set.univ := fun r =>
    Complex.analyticOnNhd_univ_iff_differentiable.2 (diff_eq_of_mvpoly_poly_lem_24 e
      (fun s => by
      have := differentiable_pi.1 h.diff s
      simp only [Pi.smul_apply, smul_eq_mul]
      exact Differentiable.mul (by fun_prop) (this.comp (by fun_prop))) r)
  rcases (d p).eq_zero_or_eq_zero_of_mul_eq_zero (d q) (fun t _ => by
    rw [← eval₂_mul, k]) isPreconnected_univ with a | a
  · exact h1 (by simpa using a 0 trivial)
  · exact h2 (by simpa using a 1 trivial)

section
variable {A : SchemesCurvesPointsNs K} {c : SchemesCurvesNs208 A.X ι} {x : SchemesCurvesStruct92 A → ι →
    artinGaloisDef_782} {u : E → SchemesCurvesPointsNs2 A (e.comp (algebraMap K artinGaloisDef_782))}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] in
private theorem witt_subspace_eq_lem_2338 (hu : ∀ z, c.SchemesCurvesNs540 (u z).schemesCurvesDef (f z))
    {P : SchemesCurvesPointsNs2 A (e.comp (algebraMap K artinGaloisDef_782))} {y : ι → ℂ}
    {a : ℂ} {z : E} (k : c.SchemesCurvesNs540 P.schemesCurvesDef y) (r : y = a • f z) : P = u z := by
  have a0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨j, -, n, -⟩ := k
    simp [r] at n
  exact SchemesCurvesNs208.SchemesCurvesNs540.ext c k ((SchemesCurvesNs208.SchemesCurvesNs540.schemes_curves_eq_lem_2854 c (hu z)).2
    ⟨Units.mk0 a a0, r⟩)

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] in
private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_70 (fl : ∀ P Q, ∃ z w, ∀ j : Fin 3, ∃ a : ℂ,
      (fun i => e (x (![P, Q, P + Q] j) i)) = a • f (![z, w, z + w] j))
    {q : MvPolynomial (Σ _ : Fin 3, ι) artinGaloisDef_782} {d : Fin 3 →₀ ℕ}
    (hq : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) q d)
    (k : ∀ z w, eval₂ e (fun s => f (![z, w, z + w] s.1) s.2) q = 0) (P Q : SchemesCurvesStruct92 A) :
    eval (fun s => x (![P, Q, P + Q] s.1) s.2) q = 0 := by
  obtain ⟨z, w, ha⟩ := fl P Q
  choose a ha using ha
  refine e.injective ?_
  rw [← witt_subspace_eq_of_mvpoly_poly_lem_116, map_zero, ← witt_subspace_eq_zero_of_mvpoly_poly_lem_40 e hq a (fun j =>
    f (![z, w, z + w] j)) (k z w)]
  congr 1
  ext s
  exact congrFun (ha s.1) s.2

variable (h : SchemesCurvesNs270 e Λ f) (t2 : ∀ P, c.SchemesCurvesNs540 P.schemesCurvesDef (x P))
  (fl : ∀ P Q, ∃ z w, ∀ j : Fin 3, ∃ a : ℂ, (fun i => e (x (![P, Q, P + Q] j) i)) = a • f (![z, w,
    z + w] j))
  (hu : ∀ z, c.SchemesCurvesNs540 (u z).schemesCurvesDef (f z))
include h t2 fl hu

private theorem witt_subspace_eq_lem_300 (z w : E) : u (z + w) = u z + u w := by
  obtain ⟨y, hy⟩ := c.matrix_linear_exists_lem_1376 (u z + u w).schemesCurvesDef
  obtain ⟨p, d, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h.schemes_curves_eq_lem_3394 h (.proj 0 + .proj 1 : (Fin 2 → E) →L[ℂ] E)
    (fun z hz => add_mem (hz 0) (hz 1)) ![z, w]
  let k : (Σ _ : Fin 2, ι) → Σ _ : Fin 3, ι := fun s => ⟨s.1.castSucc, s.2⟩
  have hq : ∀ i j, IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1)
      (rename k (p i) * X ⟨2, j⟩) (d.mapDomain Fin.castSucc + Finsupp.single 2 1) := fun i j => by
    have a1 := weighted_homog_prop_of_mvpoly_poly_lem_74 (Finsupp.mapDomain.addMonoidHom
      (Fin.castSucc (n := 2)))
      (w' := fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) (k := k)
      (fun s => (Finsupp.mapDomain_single (f := Fin.castSucc) (a := s.1) (b := 1)).symm) (p1 i)
    have a2 := isWeightedHomogeneous_X artinGaloisDef_782
      (fun s : Σ _ : Fin 3, ι => (Finsupp.single s.1 1 : Fin 3 →₀ ℕ)) ⟨2, j⟩
    exact a1.mul a2
  have ev : ∀ (v : Fin 3 → ι → ℂ) (z : Fin 2 → E), (∀ j, v j.castSucc = f (z j)) → ∀ i,
      eval₂ e (fun s => v s.1 s.2) (rename k (p i)) = eval₂ e (fun s => f (z s.1) s.2) (p i) :=
    fun v z core_arithmetic_eq_lem_15176 i => by
      rw [eval₂_rename]
      congr 1
      ext s
      exact congrFun (core_arithmetic_eq_lem_15176 s.1) s.2
  have hq' : ∀ i j, IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1)
      (rename k (p i) * X ⟨2, j⟩ - rename k (p j) * X ⟨2, i⟩)
      (d.mapDomain Fin.castSucc + Finsupp.single 2 1) := fun i j =>
    (mem_weightedHomogeneousSubmodule artinGaloisDef_782 _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule artinGaloisDef_782 _ _ _).2 (hq i j))
      ((mem_weightedHomogeneousSubmodule artinGaloisDef_782 _ _ _).2 (hq j i)))
  have matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : ∀ (z w : E) (y : ι → ℂ) (a : ℂ), (fun k => eval₂ e (fun s : Σ _ : Fin 2, ι =>
      f (![z, w] s.1) s.2) (p k)) = a • f (z + w) → ∀ i j, eval₂ e (fun s => ![f z, f w, y] s.1 s.2)
        (rename k (p i) * X ⟨2, j⟩ - rename k (p j) * X ⟨2, i⟩) =
          a * f (z + w) i * y j - a * f (z + w) j * y i := fun z w y a ha i j => by
    have := ev ![f z, f w, y] ![z, w] (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [eval₂_sub, eval₂_mul, eval₂_mul, this, this, eval₂_X, eval₂_X, congrFun ha i,
      congrFun ha j]
    rfl
  have coeff_eq_lem_556 : ∀ j, c.SchemesCurvesNs540 (![u z, u w, u z + u w] j).schemesCurvesDef (![f z, f w, y] j) := fun j => by
    fin_cases j
    exacts [hu z, hu w, hy]
  have r := fun i j => schemes_curves_prop_of_mvpoly_poly_lem_112 c t2 (hq' i j) (witt_subspace_eq_zero_of_mvpoly_poly_lem_70 fl
    (hq' i j) fun z w => by
    obtain ⟨a, ha⟩ := core_arithmetic_ne_zero_lem_70 ![z, w]
    have e1 : (fun s : Σ _ : Fin 3, ι => f (![z, w, z + w] s.1) s.2) =
        fun s => ![f z, f w, f (z + w)] s.1 s.2 := by
      ext ⟨j, i⟩
      fin_cases j <;> rfl
    rw [e1, matrix_linear_ne_zero_of_mvpoly_poly_lem_16 z w _ a ha]
    ring) ℂ e (u z) (u w) coeff_eq_lem_556
  obtain ⟨a, ha⟩ := core_arithmetic_ne_zero_lem_70 ![z, w]
  have a0 : a ≠ 0 := by
    rintro rfl
    exact p2 (ha.trans (zero_smul _ _))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne (z + w))
  refine (witt_subspace_eq_lem_2338 hu hy (a := y i / f (z + w) i) (funext fun j => ?_)).symm
  have t := (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 z w y a ha i j).symm.trans (r i j)
  replace hi : f (z + w) i ≠ 0 := hi
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  exact mul_left_cancel₀ a0 (by linear_combination t)

private theorem witt_subspace_prop_lem_118 :
    ∃ u : E →+ SchemesCurvesPointsNs2 A (e.comp (algebraMap K artinGaloisDef_782)), SchemesCurvesNs624 e A c Λ f u := by
  have add := witt_subspace_eq_lem_300 h t2 fl hu
  refine ⟨AddMonoidHom.mk' u add, fun P => ?_, AddSubgroup.ext fun z => ?_, hu⟩
  · obtain ⟨y, hy⟩ := c.matrix_linear_exists_lem_1376 P.schemesCurvesDef
    obtain ⟨y', hy'⟩ := c.matrix_linear_exists_lem_1376 (P + P).schemesCurvesDef
    obtain ⟨z, a, r⟩ := h.schemes_curves_exists_of_mvpoly_poly_lem_12 (y := y) (by
      rintro rfl
      obtain ⟨j, -, n, -⟩ := hy
      simp at n) fun p d hp k => by
        have hq := weighted_homog_prop_of_mvpoly_poly_lem_74 (Finsupp.singleAddHom (0 : Fin 3))
          (w' := fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) (k := Sigma.mk 0)
          (fun s => rfl) hp
        have := schemes_curves_prop_of_mvpoly_poly_lem_112 c t2 hq (witt_subspace_eq_zero_of_mvpoly_poly_lem_70 fl hq fun z w => by
          rw [eval₂_rename]; exact k z) ℂ e P P
          (y := ![y, y, y']) fun j => by
            fin_cases j
            exacts [hy, hy, hy']
        rwa [eval₂_rename] at this
    exact ⟨z, (witt_subspace_eq_lem_2338 hu hy r).symm⟩
  · rw [AddMonoidHom.mem_ker, ← map_zero (AddMonoidHom.mk' u add), ← sub_zero z, ← h.inj, sub_zero]
    refine ⟨fun k => ?_, fun ⟨a, r⟩ => witt_subspace_eq_lem_2338 hu (hu z) r⟩
    replace k : u z = u 0 := k
    obtain ⟨a, r⟩ := (SchemesCurvesNs208.SchemesCurvesNs540.schemes_curves_eq_lem_2854 c (hu 0)).1 (k ▸ hu z)
    exact ⟨a, r⟩

end

theorem SchemesCurvesNs270.surj_exists_lem_12 (h : SchemesCurvesNs270 e Λ f) (K : artinGaloisDef_1604)
    (hK : ∀ σ : RingAut ℂ, (∀ x ∈ K, σ (e x) = e x) → ∃ φ : E ⧸ Λ →+ E ⧸ Λ, IsSchemesCurvesPropPred30 f σ φ) :
    ∃ (A : SchemesCurvesPointsNs K) (c : SchemesCurvesNs208 A.X ι) (u : E →+ SchemesCurvesPointsNs2 A
      (e.comp (algebraMap K artinGaloisDef_782))),
      SchemesCurvesNs624 e A c Λ f u := by
  classical
  obtain ⟨G, hG⟩ := witt_subspace_iff_lem_126 h
  have rep : ∀ a : G, ((a.1.out : E) : E ⧸ Λ) = a.1 := fun a => Quotient.out_eq _
  choose x hx' using fun a : G => (hG a.1.out).1 ((rep a).symm ▸ a.2)
  have hx : ∀ (a : G) (z : E), (z : E ⧸ Λ) = a.1 → IsWittSubspaceExistsPred292 e f z (x a) := fun a z k =>
    witt_subspace_prop_lem_534 h (hx' a) (k.trans (rep a).symm)
  have x0 : ∀ a, x a ≠ 0 := fun a => witt_subspace_ne_zero_lem_32 h (hx' a)
  have up : ∀ z y, IsWittSubspaceExistsPred292 e f z y → ∃ (a : G) (c : artinGaloisDef_782), a.1 = z ∧ y = c • x a :=
    fun z y k =>
    (witt_subspace_eq_lem_3150 k (hx ⟨z, (hG z).2 ⟨y, k⟩⟩ z rfl) (x0 _)).elim fun c hc =>
      ⟨_, c, rfl, hc⟩
  choose σ hσ using fun g : primeDef_158 K => artin_galois_eq_lem_8552 e g.1
  choose φ hφ using fun g : primeDef_158 K => hK (σ g) fun a ha => by rw [hσ, g.2 a ha]
  have key : ∀ (g : primeDef_158 K) {z w : E} {y}, IsWittSubspaceExistsPred292 e f z y → φ g z = w →
      IsWittSubspaceExistsPred292 e f w fun i => g.1 (y i) :=
        fun g _ _ _ => witt_subspace_eq_lem_1872 h (hφ g) (hσ g)
  have artin_galois_eq_lem_4406 : ∀ (g : primeDef_158 K) (a : G), IsWittSubspaceExistsPred292 e f (φ g a.1).out fun i =>
    g.1 (x a i) := fun g a =>
    key g (hx' a) (by rw [rep, QuotientAddGroup.out_eq'])
  have mem : ∀ (g : primeDef_158 K) (a : G), φ g a.1 ∈ G := fun g a =>
    QuotientAddGroup.out_eq' (φ g a.1) ▸ (hG _).2 ⟨_, artin_galois_eq_lem_4406 g a⟩
  let _ : DistribMulAction (primeDef_158 K) G :=
    { smul := fun g a => ⟨φ g a.1, mem g a⟩
      one_smul := fun a => Subtype.ext ((QuotientAddGroup.out_eq' _).symm.trans
        ((witt_subspace_eq_lem_1178 h (artin_galois_eq_lem_4406 1 a) (hx' a) (one_smul _ _).symm).trans
          (rep a)))
      mul_smul := fun g g' a => Subtype.ext ((QuotientAddGroup.out_eq' _).symm.trans
        ((witt_subspace_eq_lem_1178 h (artin_galois_eq_lem_4406 (g * g') a)
          (key g (artin_galois_eq_lem_4406 g' a) (w := (φ g (φ g' a.1)).out)
          (by rw [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq']))
          (one_smul _ _).symm).trans (QuotientAddGroup.out_eq' _)))
      smul_zero := fun g => Subtype.ext (map_zero (φ g))
      smul_add := fun g a b => Subtype.ext (map_add (φ g) a.1 b.1) }
  have matrix_det_eq_lem_252 : ∀ p : MvPolynomial ι artinGaloisDef_782, (∀ a (c : artinGaloisDef_782), eval (c • x a) p = 0) ↔
      ∀ (c : ℂ) z, eval₂ e (c • f z) p = 0 := fun p => by
    refine ⟨fun k => witt_subspace_eq_zero_of_mvpoly_poly_lem_10 h fun z y r c => ?_, fun k a c =>
      e.injective ?_⟩
    · obtain ⟨a, c', -, rfl⟩ := up z y r
      rw [smul_smul, k]
    · obtain ⟨c', c0, r⟩ := hx' a
      rw [← witt_subspace_eq_of_mvpoly_poly_lem_116, map_zero, ← k (e c * c'⁻¹) a.1.out, r, mul_smul,
        inv_smul_smul₀ c0]
      congr 1
      ext i
      simp
  have abs_eq_zero_lem_278 : ∀ {p : MvPolynomial ι artinGaloisDef_782} {d}, p.IsHomogeneous d →
    (∀ z, eval₂ e (f z) p = 0) →
      ∀ a (c : artinGaloisDef_782), eval (c • x a) p = 0 := fun hp k => (matrix_det_eq_lem_252 _).2 fun c z => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1042 e hp, k, mul_zero]
  have mvpolyPolyIdealDef_138 : ArtinGaloisNs1646 K x :=
    { nonempty := ⟨0⟩
      ne := x0
      inj := fun a b c k => Subtype.ext ((rep a).symm.trans
        ((witt_subspace_eq_lem_1178 h (hx' a) (hx' b) k).trans (rep b)))
      smul := fun g a => witt_subspace_eq_lem_3150 (artin_galois_eq_lem_4406 g a) (hx' (g • a)) (x0 _)
      closed := fun y sumDef_200 k => by
        obtain ⟨z, c, hc⟩ := h.schemes_curves_exists_of_mvpoly_poly_lem_12 (y := fun i => e (y i))
          (fun n => sumDef_200 (funext fun i => e.injective ((congrFun n i).trans (map_zero e).symm)))
          fun p d hp r => by rw [witt_subspace_eq_of_mvpoly_poly_lem_116, k p (abs_eq_zero_lem_278 hp r), map_zero]
        have c0 : c ≠ 0 := by
          rintro rfl
          exact sumDef_200 (funext fun i => e.injective (by simpa using congrFun hc i))
        obtain ⟨a, c', -, r⟩ :=
          up z y (witt_subspace_prop_lem_318 h (c := c⁻¹) (by rw [hc, inv_smul_smul₀ c0]))
        exact ⟨a, c', r⟩
      complex_analytic_eq_zero_of_mvpoly_poly_lem_12 := fun p q k => (witt_subspace_eq_zero_of_mvpoly_poly_lem h ((matrix_det_eq_lem_252 _).1 k)).imp (matrix_det_eq_lem_252 _).2 (matrix_det_eq_lem_252 _).2 }
  have flip : ∀ (a : G) (z : E), (z : E ⧸ Λ) = a.1 →
      ∃ c : ℂ, c ≠ 0 ∧ (fun i => e (x a i)) = c • f z := fun a z k => by
    obtain ⟨c, c0, r⟩ := hx a z k
    exact ⟨c⁻¹, inv_ne_zero c0, by rw [r, inv_smul_smul₀ c0]⟩
  obtain ⟨A, c, θ, -, t2, matrix_linear_le_lem_2088⟩ := mvpolyPolyIdealDef_138.core_arithmetic_exists_of_discr_finrank_lem fun a₀ => by
    obtain ⟨p, d, p1, p2, core_arithmetic_ne_zero_lem_70⟩ :=
      ((h.schemes_curves_eq_lem_3394 h (.proj 0 - .proj 1 : (Fin 2 → E) →L[ℂ] E)
      fun z hz => sub_mem (hz 0) (hz 1)).congr
      (x' := fun (a : G × G) (j : Fin 2) i => e (x (![a.1, a.2] j) i))
      (y' := fun a i => e (x (a.1 - a.2) i)) fun a => ⟨![a.1.1.out, a.2.1.out],
        Fin.forall_fin_two.2 ⟨flip _ _ (rep _), flip _ _ (rep _)⟩,
        (hx (a.1 - a.2) (a.1.1.out - a.2.1.out) (by
          rw [QuotientAddGroup.mk_sub, rep, rep]; rfl)).imp fun _ k => k.2⟩) a₀
    simp only [witt_subspace_eq_of_mvpoly_poly_lem_116] at p2 core_arithmetic_ne_zero_lem_70
    exact ⟨p, d, p1, fun n => p2 (funext fun k => (congrArg e (congrFun n k)).trans (map_zero e)),
      fun a => (core_arithmetic_ne_zero_lem_70 a).elim fun _ r => witt_subspace_eq_lem_3158 (x0 _) r⟩
  have unit : ∀ z, ∃ j, IsUnit (f z j) := fun z =>
    (Function.ne_iff.1 (h.ne z)).imp fun _ k => Ne.isUnit k
  choose u hu using fun z =>
    (matrix_linear_le_lem_2088 ℂ (e.comp (algebraMap K artinGaloisDef_782)) (f z) (unit z)).2 fun p d hp k => by
    have := (matrix_det_eq_lem_252 (map (algebraMap K artinGaloisDef_782) p)).1 (fun a c => by
      rw [MvPolynomial.eval_map, polynomial_rings_eq_of_mvpoly_poly_lem_1042 _ hp, k, mul_zero]) 1 z
    rwa [one_smul, eval₂_map] at this
  refine ⟨A, c, witt_subspace_prop_lem_118 h t2 (fun P Q => ⟨(θ P).1.out, (θ Q).1.out,
    fun j => ?_⟩) hu⟩
  refine (flip _ _ ?_).imp fun _ k => k.2
  fin_cases j
  · exact rep _
  · exact rep _
  · show (((θ P).1.out + (θ Q).1.out : E) : E ⧸ Λ) = (θ (P + Q)).1
    rw [QuotientAddGroup.mk_add, rep, rep, map_add]
    rfl

end ExplicitBounds.ArtinGaloisNs2366
