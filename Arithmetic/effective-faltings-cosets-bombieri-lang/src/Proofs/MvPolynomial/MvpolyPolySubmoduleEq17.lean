import Proofs.Scheme.SchemeMvpolyPoly4

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5197

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : auxDef_6726 →+* ℂ}
    {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ →
    ℂ}
  {K F : intermediateFieldDef_80}
section
variable {A R σ M : Type} [CommRing A] [CommRing R] [AddCommMonoid M]

private theorem eval_eq_of_mvpoly_ring_hom_lem_6 (g : A →+* R)
    (χ : Multiplicative M →* R)
    {w : σ → M} {p : MvPolynomial σ A}
    {d : M} (hp : IsWeightedHomogeneous w p d) (v : σ → R) :
    eval₂ g (fun s => χ (.ofAdd (w s)) * v s) p = χ (.ofAdd d) * eval₂ g v p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← hp (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum, ofAdd_sum, map_prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ofAdd_nsmul, map_pow]
  ring

theorem eval_eq_of_mvpoly_ring_hom_lem_26 (g : A →+* R) {p : MvPolynomial σ A} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : R)
    (v : σ → R) : eval₂ g (c • v) p = c ^ d * eval₂ g v p := by
  have := eval_eq_of_mvpoly_ring_hom_lem_6 g (powersHom R c) hp v
  simp only [Pi.one_apply, powersHom_apply, toAdd_ofAdd, pow_one] at this
  exact this

private theorem eval_eq_zero_of_mvpoly_ring_hom_lem_6 (g : A →+* R) {p : MvPolynomial (Σ _ : Fin 3, σ) A}
    {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, σ => Finsupp.single s.1 1) p d)
    (c : Fin 3 → R) (v : Fin 3 → σ → R) (h : eval₂ g (fun s => v s.1 s.2) p = 0) :
    eval₂ g (fun s => (c s.1 • v s.1) s.2) p = 0 := by
  let χ : Multiplicative (Fin 3 →₀ ℕ) →* R :=
    { toFun := fun a => ∏ j, c j ^ a.toAdd j
      map_one' := by simp
      map_mul' := fun a b => by simp [pow_add, Finset.prod_mul_distrib] }
  have := eval_eq_of_mvpoly_ring_hom_lem_6 g χ hp fun s => v s.1 s.2
  rw [h, mul_zero] at this
  rw [← this]
  congr 1
  ext s
  simp [χ, Finsupp.single_apply, pow_ite]

private theorem of_mvpoly_lem_336 {τ N : Type} [AddCommMonoid N] (φ : M →+ N)
    {w : σ →
    M} {w' : τ → N}
    {k : σ → τ} (hk : ∀ s, w' (k s) = φ (w s)) {p : MvPolynomial σ A} {d : M}
    (hp : IsWeightedHomogeneous w p d) : IsWeightedHomogeneous w' (rename k p) (φ d) := by
  intro m hm
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero k p m hm
  rw [← hp hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul ..), map_finsuppSum]
  simp only [hk, map_nsmul]

theorem complex_deriv_of_mvpoly_lem_26 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : A →+* ℂ)
    {v : X → σ → ℂ} (h : ∀ s, Differentiable ℂ fun x => v x s) (p : MvPolynomial σ A) :
    Differentiable ℂ fun x => eval₂ g (v x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p s hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (h s)

end

private theorem eval_eq_of_mvpoly_lem_19 {σ : Type} (y : σ →
    auxDef_6726) (p : MvPolynomial σ auxDef_6726) :
    eval₂ e (fun s => e (y s)) p = e (eval y p) := by
  rw [← eval₂_id, eval₂_comp_left, RingHom.comp_id]
  rfl

private theorem eq_of_complex_lem_993 {σ : Type} {y y' : σ →
    auxDef_6726} {c : ℂ} (h0 : y' ≠ 0)
    (h : (fun i => e (y i)) = c • fun i => e (y' i)) : ∃ c' : auxDef_6726, y = c' • y' := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  refine ⟨y j / y' j, funext fun i => e.injective ?_⟩
  have a := congrFun h i
  have b := congrFun h j
  have : e (y' j) ≠ 0 := (map_ne_zero e).2 hj
  simp only [Pi.smul_apply, smul_eq_mul] at a b ⊢
  rw [map_mul, map_div₀, a, b, mul_div_cancel_right₀ _ this]

variable (e f) in
def complexDef_599 (z : E) (y : ι → auxDef_6726) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ f z = c • fun i => e (y i)

section
variable (h : AuxNs1904 e Λ f) {z w : E} {y y' : ι → auxDef_6726}
include h
omit [FiniteDimensional ℂ E]

private theorem of_complex_lem_288 {c : ℂ} (k : f z = c • fun i => e (y i)) :
    complexDef_599 e f z y :=
  ⟨c, fun c0 => h.ne z (by rw [k, c0, zero_smul]), k⟩

private theorem aux_ne_zero_lem_156 (k : complexDef_599 e f z y) : y ≠ 0 := by
  rintro rfl
  obtain ⟨c, -, k⟩ := k
  exact h.ne z (k.trans (funext fun i => by simp))

private theorem aux_eq_lem_5637 (k : complexDef_599 e f z y)
    (k' : complexDef_599 e f w y') {a : auxDef_6726} (ha : y = a • y') :
    (z : E ⧸ Λ) = w := by
  obtain ⟨c, -, k⟩ := k
  obtain ⟨c', c0, k'⟩ := k'
  refine QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj z w).1 ⟨c * e a / c', ?_⟩)
  rw [k, k', ha]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  field_simp

private theorem aux_lem_17887 (k : complexDef_599 e f z y)
    (k' : (w : E ⧸ Λ) = z) :
    complexDef_599 e f w y := by
  obtain ⟨c, -, k⟩ := k
  obtain ⟨a, ha⟩ := (h.inj w z).2 (QuotientAddGroup.eq_iff_sub_mem.1 k')
  exact of_complex_lem_288 h (by rw [ha, k, smul_smul])

omit h [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] in
private theorem aux_eq_lem_14653 (k : complexDef_599 e f z y)
    (k' : complexDef_599 e f z y') (h0 : y' ≠ 0) : ∃ a : auxDef_6726, y = a • y' := by
  obtain ⟨c, c0, k⟩ := k
  obtain ⟨c', -, k'⟩ := k'
  exact eq_of_complex_lem_993 (e := e) (c := c⁻¹ * c') h0 (by
    rw [mul_smul, ← k', k, inv_smul_smul₀ c0])

private theorem of_complex_lem_467 {σ : RingAut ℂ} {φ : E ⧸ Λ →+ E ⧸ Λ}
    (v : complexDef_164 f σ φ)
    {g : RingAut auxDef_6726}
    (hg : ∀ a, σ (e a) = e (g a)) (k : complexDef_599 e f z y) (k' : φ z = w) :
    complexDef_599 e f w fun i => g (y i) := by
  obtain ⟨c, c0, k⟩ := k
  obtain ⟨a, ha⟩ := v z w k'
  have a0 : a ≠ 0 := by
    rintro rfl
    exact h.ne z (funext fun i => σ.injective (by simpa using congrFun ha i))
  refine of_complex_lem_288 h (c := a⁻¹ * σ c) ?_
  rw [mul_smul, eq_inv_smul_iff₀ a0, ← ha, k]
  ext i
  simp [hg]

end

private theorem aux_iff_lem_1967 (h : AuxNs1904 e Λ f) :
    ∃ G : AddSubgroup (E ⧸ Λ), ∀ z : E, (z : E ⧸ Λ) ∈ G ↔ ∃ y, complexDef_599 e f z y := by
  let T : (Fin 2 → E) →L[ℂ] E := .proj 0 - .proj 1
  refine ⟨AddSubgroup.ofSub {a | ∃ y, complexDef_599 e f a.out y} ⟨0, ?_⟩ fun a ⟨y, hy⟩ b ⟨y',
    hy'⟩ => ?_,
    fun z => exists_congr fun y =>
      ⟨fun k => aux_lem_17887 h k (Quotient.out_eq _).symm,
      fun k => aux_lem_17887 h k (Quotient.out_eq _)⟩⟩
  · obtain ⟨c, y, k⟩ := h.alg 0 1 one_ne_zero (by simp)
    exact ⟨y, aux_lem_17887 h (of_complex_lem_288 h k)
      (Quotient.out_eq _)⟩
  · obtain ⟨c, y'', k⟩ :=
      h.complex_eq_lem_654 h T (fun z hz => sub_mem (hz 0) (hz 1)) (z := ![a.out, b.out])
      (Fin.forall_fin_two.2 ⟨hy.imp fun _ k => ⟨_, k.2⟩, hy'.imp fun _ k => ⟨_, k.2⟩⟩)
    refine ⟨y'', aux_lem_17887 h (of_complex_lem_288 h k)
      ((Quotient.out_eq _).trans ?_)⟩
    show _ = ((a.out - b.out : E) : E ⧸ Λ)
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq', sub_eq_add_neg]

private theorem eval_eq_zero_of_mvpoly_complex_lem_6 (h : AuxNs1904 e Λ f)
    {p : MvPolynomial ι auxDef_6726}
    (k : ∀ z y, complexDef_599 e f z y → ∀ c : auxDef_6726, eval (c • y) p = 0) (c : ℂ) (z : E) :
    eval₂ e (c • f z) p = 0 := by
  have d := complex_deriv_of_mvpoly_lem_26 e (v := fun z => c • f z)
    (fun s => (differentiable_pi.1 h.diff s).const_smul c) p
  refine congrFun (d.continuous.ext_on h.aux_ne_zero_lem_110 continuous_const fun z ⟨n, n0, hn⟩ => ?_) z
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
      have := congrArg e (k z y (of_complex_lem_288 h hy) m)
      rw [← eval_eq_of_mvpoly_lem_19, map_zero] at this
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hQ, ← this]
      congr 1
      ext i
      simp))
  show eval₂ e (c • f z) p = 0
  rw [hy, smul_smul, ← hQ, this, Polynomial.eval_zero]

omit [FiniteDimensional ℂ E] in
private theorem complex_eval_eq_zero_of_mvpoly_lem (h : AuxNs1904 e Λ f)
    {p q : MvPolynomial ι auxDef_6726}
    (k : ∀ (c : ℂ) z, eval₂ e (c • f z) (p * q) = 0) :
    (∀ (c : ℂ) z, eval₂ e (c • f z) p = 0) ∨ ∀ (c : ℂ) z, eval₂ e (c • f z) q = 0 := by
  by_contra! n
  obtain ⟨⟨c, z, h1⟩, c', z', h2⟩ := n
  have d : ∀ r : MvPolynomial ι auxDef_6726, AnalyticOnNhd ℂ
      (fun t : ℂ => eval₂ e ((c + t * (c' - c)) • f (z + t • (z' - z))) r) Set.univ := fun r =>
    Complex.analyticOnNhd_univ_iff_differentiable.2 (complex_deriv_of_mvpoly_lem_26 e
      (fun s => by
      have := differentiable_pi.1 h.diff s
      simp only [Pi.smul_apply, smul_eq_mul]
      exact Differentiable.mul (by fun_prop) (this.comp (by fun_prop))) r)
  rcases (d p).eq_zero_or_eq_zero_of_mul_eq_zero (d q) (fun t _ => by
    rw [← eval₂_mul, k]) isPreconnected_univ with a | a
  · exact h1 (by simpa using a 0 trivial)
  · exact h2 (by simpa using a 1 trivial)

section
variable {A : AuxNs4790 K} {c : AuxNs1505 A.X ι} {x : auxDef_4766 A → ι →
    auxDef_6726} {u : E → AuxNs5425 A (e.comp (algebraMap K auxDef_6726))}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] in
private theorem eq_of_alg_hom_complex_lem_12 (hu : ∀ z, c.AuxNs3792 (u z).schemeRingHomDef (f z))
    {P : AuxNs5425 A (e.comp (algebraMap K auxDef_6726))} {y : ι → ℂ}
    {a : ℂ} {z : E} (k : c.AuxNs3792 P.schemeRingHomDef y) (r : y = a • f z) : P = u z := by
  have a0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨j, -, n, -⟩ := k
    simp [r] at n
  exact AuxNs1505.AuxNs3792.ext c k ((AuxNs1505.AuxNs3792.iff_of_scheme_lem_14 c (hu z)).2
    ⟨Units.mk0 a a0, r⟩)

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] in
private theorem eval_eq_zero_of_mvpoly_complex_lem_34 (fl : ∀ P Q, ∃ z w, ∀ j : Fin 3, ∃ a : ℂ,
      (fun i => e (x (![P, Q, P + Q] j) i)) = a • f (![z, w, z + w] j))
    {q : MvPolynomial (Σ _ : Fin 3, ι) auxDef_6726} {d : Fin 3 →₀ ℕ}
    (hq : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) q d)
    (k : ∀ z w, eval₂ e (fun s => f (![z, w, z + w] s.1) s.2) q = 0) (P Q : auxDef_4766 A) :
    eval (fun s => x (![P, Q, P + Q] s.1) s.2) q = 0 := by
  obtain ⟨z, w, ha⟩ := fl P Q
  choose a ha using ha
  refine e.injective ?_
  rw [← eval_eq_of_mvpoly_lem_19, map_zero, ← eval_eq_zero_of_mvpoly_ring_hom_lem_6 e hq a (fun j =>
    f (![z, w, z + w] j)) (k z w)]
  congr 1
  ext s
  exact congrFun (ha s.1) s.2

variable (h : AuxNs1904 e Λ f) (t2 : ∀ P, c.AuxNs3792 P.schemeRingHomDef (x P))
  (fl : ∀ P Q, ∃ z w, ∀ j : Fin 3, ∃ a : ℂ, (fun i => e (x (![P, Q, P + Q] j) i)) = a • f (![z, w,
    z + w] j))
  (hu : ∀ z, c.AuxNs3792 (u z).schemeRingHomDef (f z))
include h t2 fl hu

private theorem aux_eq_lem_1621 (z w : E) : u (z + w) = u z + u w := by
  obtain ⟨y, hy⟩ := c.aux_lem_29750 (u z + u w).schemeRingHomDef
  obtain ⟨p, d, p1, p2, aux_sym_838⟩ := h.of_complex_lem_801 h (.proj 0 + .proj 1 : (Fin 2 → E) →L[ℂ] E)
    (fun z hz => add_mem (hz 0) (hz 1)) ![z, w]
  let k : (Σ _ : Fin 2, ι) → Σ _ : Fin 3, ι := fun s => ⟨s.1.castSucc, s.2⟩
  have hq : ∀ i j, IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1)
      (rename k (p i) * X ⟨2, j⟩) (d.mapDomain Fin.castSucc + Finsupp.single 2 1) := fun i j => by
    have a1 := of_mvpoly_lem_336 (Finsupp.mapDomain.addMonoidHom
      (Fin.castSucc (n := 2)))
      (w' := fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) (k := k)
      (fun s => (Finsupp.mapDomain_single (f := Fin.castSucc) (a := s.1) (b := 1)).symm) (p1 i)
    have a2 := isWeightedHomogeneous_X auxDef_6726
      (fun s : Σ _ : Fin 3, ι => (Finsupp.single s.1 1 : Fin 3 →₀ ℕ)) ⟨2, j⟩
    exact a1.mul a2
  have ev : ∀ (v : Fin 3 → ι → ℂ) (z : Fin 2 → E), (∀ j, v j.castSucc = f (z j)) → ∀ i,
      eval₂ e (fun s => v s.1 s.2) (rename k (p i)) = eval₂ e (fun s => f (z s.1) s.2) (p i) :=
    fun v z aux_sym_6589 i => by
      rw [eval₂_rename]
      congr 1
      ext s
      exact congrFun (aux_sym_6589 s.1) s.2
  have hq' : ∀ i j, IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1)
      (rename k (p i) * X ⟨2, j⟩ - rename k (p j) * X ⟨2, i⟩)
      (d.mapDomain Fin.castSucc + Finsupp.single 2 1) := fun i j =>
    (mem_weightedHomogeneousSubmodule auxDef_6726 _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule auxDef_6726 _ _ _).2 (hq i j))
      ((mem_weightedHomogeneousSubmodule auxDef_6726 _ _ _).2 (hq j i)))
  have aux_sym_6025 : ∀ (z w : E) (y : ι → ℂ) (a : ℂ), (fun k => eval₂ e (fun s : Σ _ : Fin 2, ι =>
      f (![z, w] s.1) s.2) (p k)) = a • f (z + w) → ∀ i j, eval₂ e (fun s => ![f z, f w, y] s.1 s.2)
        (rename k (p i) * X ⟨2, j⟩ - rename k (p j) * X ⟨2, i⟩) =
          a * f (z + w) i * y j - a * f (z + w) j * y i := fun z w y a ha i j => by
    have := ev ![f z, f w, y] ![z, w] (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [eval₂_sub, eval₂_mul, eval₂_mul, this, this, eval₂_X, eval₂_X, congrFun ha i,
      congrFun ha j]
    rfl
  have aux_sym_5930 : ∀ j, c.AuxNs3792 (![u z, u w, u z + u w] j).schemeRingHomDef (![f z, f w, y] j) := fun j => by
    fin_cases j
    exacts [hu z, hu w, hy]
  have r := fun i j => eval_eq_zero_of_mvpoly_ring_hom_lem_9 c t2 (hq' i j) (eval_eq_zero_of_mvpoly_complex_lem_34 fl
    (hq' i j) fun z w => by
    obtain ⟨a, ha⟩ := aux_sym_838 ![z, w]
    have e1 : (fun s : Σ _ : Fin 3, ι => f (![z, w, z + w] s.1) s.2) =
        fun s => ![f z, f w, f (z + w)] s.1 s.2 := by
      ext ⟨j, i⟩
      fin_cases j <;> rfl
    rw [e1, aux_sym_6025 z w _ a ha]
    ring) ℂ e (u z) (u w) aux_sym_5930
  obtain ⟨a, ha⟩ := aux_sym_838 ![z, w]
  have a0 : a ≠ 0 := by
    rintro rfl
    exact p2 (ha.trans (zero_smul _ _))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne (z + w))
  refine (eq_of_alg_hom_complex_lem_12 hu hy (a := y i / f (z + w) i) (funext fun j => ?_)).symm
  have t := (aux_sym_6025 z w y a ha i j).symm.trans (r i j)
  replace hi : f (z + w) i ≠ 0 := hi
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  exact mul_left_cancel₀ a0 (by linear_combination t)

private theorem alg_hom_exists_lem_2 :
    ∃ u : E →+ AuxNs5425 A (e.comp (algebraMap K auxDef_6726)), AuxNs4450 e A c Λ f u := by
  have add := aux_eq_lem_1621 h t2 fl hu
  refine ⟨AddMonoidHom.mk' u add, fun P => ?_, AddSubgroup.ext fun z => ?_, hu⟩
  · obtain ⟨y, hy⟩ := c.aux_lem_29750 P.schemeRingHomDef
    obtain ⟨y', hy'⟩ := c.aux_lem_29750 (P + P).schemeRingHomDef
    obtain ⟨z, a, r⟩ := h.complex_eq_of_mvpoly_eval_lem_8 (y := y) (by
      rintro rfl
      obtain ⟨j, -, n, -⟩ := hy
      simp at n) fun p d hp k => by
        have hq := of_mvpoly_lem_336 (Finsupp.singleAddHom (0 : Fin 3))
          (w' := fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) (k := Sigma.mk 0)
          (fun s => rfl) hp
        have := eval_eq_zero_of_mvpoly_ring_hom_lem_9 c t2 hq (eval_eq_zero_of_mvpoly_complex_lem_34 fl hq fun z w => by
          rw [eval₂_rename]; exact k z) ℂ e P P
          (y := ![y, y, y']) fun j => by
            fin_cases j
            exacts [hy, hy, hy']
        rwa [eval₂_rename] at this
    exact ⟨z, (eq_of_alg_hom_complex_lem_12 hu hy r).symm⟩
  · rw [AddMonoidHom.mem_ker, ← map_zero (AddMonoidHom.mk' u add), ← sub_zero z, ← h.inj, sub_zero]
    refine ⟨fun k => ?_, fun ⟨a, r⟩ => eq_of_alg_hom_complex_lem_12 hu (hu z) r⟩
    replace k : u z = u 0 := k
    obtain ⟨a, r⟩ := (AuxNs1505.AuxNs3792.iff_of_scheme_lem_14 c (hu 0)).1 (k ▸ hu z)
    exact ⟨a, r⟩

end

theorem AuxNs1904.alg_hom_exists_of_complex_lem (h : AuxNs1904 e Λ f) (K : intermediateFieldDef_80)
    (hK : ∀ σ : RingAut ℂ, (∀ x ∈ K, σ (e x) = e x) → ∃ φ : E ⧸ Λ →+ E ⧸ Λ, complexDef_164 f σ φ) :
    ∃ (A : AuxNs4790 K) (c : AuxNs1505 A.X ι) (u : E →+ AuxNs5425 A
      (e.comp (algebraMap K auxDef_6726))),
      AuxNs4450 e A c Λ f u := by
  classical
  obtain ⟨G, hG⟩ := aux_iff_lem_1967 h
  have rep : ∀ a : G, ((a.1.out : E) : E ⧸ Λ) = a.1 := fun a => Quotient.out_eq _
  choose x hx' using fun a : G => (hG a.1.out).1 ((rep a).symm ▸ a.2)
  have hx : ∀ (a : G) (z : E), (z : E ⧸ Λ) = a.1 → complexDef_599 e f z (x a) := fun a z k =>
    aux_lem_17887 h (hx' a) (k.trans (rep a).symm)
  have x0 : ∀ a, x a ≠ 0 := fun a => aux_ne_zero_lem_156 h (hx' a)
  have up : ∀ z y, complexDef_599 e f z y → ∃ (a : G) (c : auxDef_6726), a.1 = z ∧ y = c • x a :=
    fun z y k =>
    (aux_eq_lem_14653 k (hx ⟨z, (hG z).2 ⟨y, k⟩⟩ z rfl) (x0 _)).elim fun c hc =>
      ⟨_, c, rfl, hc⟩
  choose σ hσ using fun g : auxDef_8156 K => eq_of_ring_hom_lem_367 e g.1
  choose φ hφ using fun g : auxDef_8156 K => hK (σ g) fun a ha => by rw [hσ, g.2 a ha]
  have key : ∀ (g : auxDef_8156 K) {z w : E} {y}, complexDef_599 e f z y → φ g z = w →
      complexDef_599 e f w fun i => g.1 (y i) :=
        fun g _ _ _ => of_complex_lem_467 h (hφ g) (hσ g)
  have aux_sym_4918 : ∀ (g : auxDef_8156 K) (a : G), complexDef_599 e f (φ g a.1).out fun i =>
    g.1 (x a i) := fun g a =>
    key g (hx' a) (by rw [rep, QuotientAddGroup.out_eq'])
  have mem : ∀ (g : auxDef_8156 K) (a : G), φ g a.1 ∈ G := fun g a =>
    QuotientAddGroup.out_eq' (φ g a.1) ▸ (hG _).2 ⟨_, aux_sym_4918 g a⟩
  let _ : DistribMulAction (auxDef_8156 K) G :=
    { smul := fun g a => ⟨φ g a.1, mem g a⟩
      one_smul := fun a => Subtype.ext ((QuotientAddGroup.out_eq' _).symm.trans
        ((aux_eq_lem_5637 h (aux_sym_4918 1 a) (hx' a) (one_smul _ _).symm).trans
          (rep a)))
      mul_smul := fun g g' a => Subtype.ext ((QuotientAddGroup.out_eq' _).symm.trans
        ((aux_eq_lem_5637 h (aux_sym_4918 (g * g') a)
          (key g (aux_sym_4918 g' a) (w := (φ g (φ g' a.1)).out)
          (by rw [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq']))
          (one_smul _ _).symm).trans (QuotientAddGroup.out_eq' _)))
      smul_zero := fun g => Subtype.ext (map_zero (φ g))
      smul_add := fun g a b => Subtype.ext (map_add (φ g) a.1 b.1) }
  have aux_sym_7754 : ∀ p : MvPolynomial ι auxDef_6726, (∀ a (c : auxDef_6726), eval (c • x a) p = 0) ↔
      ∀ (c : ℂ) z, eval₂ e (c • f z) p = 0 := fun p => by
    refine ⟨fun k => eval_eq_zero_of_mvpoly_complex_lem_6 h fun z y r c => ?_, fun k a c =>
      e.injective ?_⟩
    · obtain ⟨a, c', -, rfl⟩ := up z y r
      rw [smul_smul, k]
    · obtain ⟨c', c0, r⟩ := hx' a
      rw [← eval_eq_of_mvpoly_lem_19, map_zero, ← k (e c * c'⁻¹) a.1.out, r, mul_smul,
        inv_smul_smul₀ c0]
      congr 1
      ext i
      simp
  have aux_sym_6615 : ∀ {p : MvPolynomial ι auxDef_6726} {d}, p.IsHomogeneous d →
    (∀ z, eval₂ e (f z) p = 0) →
      ∀ a (c : auxDef_6726), eval (c • x a) p = 0 := fun hp k => (aux_sym_7754 _).2 fun c z => by
    rw [eval_eq_of_mvpoly_ring_hom_lem_26 e hp, k, mul_zero]
  have aux_sym_6886 : AuxNs3679 K x :=
    { nonempty := ⟨0⟩
      ne := x0
      inj := fun a b c k => Subtype.ext ((rep a).symm.trans
        ((aux_eq_lem_5637 h (hx' a) (hx' b) k).trans (rep b)))
      smul := fun g a => aux_eq_lem_14653 (aux_sym_4918 g a) (hx' (g • a)) (x0 _)
      closed := fun y aux_sym_3129 k => by
        obtain ⟨z, c, hc⟩ := h.complex_eq_of_mvpoly_eval_lem_8 (y := fun i => e (y i))
          (fun n => aux_sym_3129 (funext fun i => e.injective ((congrFun n i).trans (map_zero e).symm)))
          fun p d hp r => by rw [eval_eq_of_mvpoly_lem_19, k p (aux_sym_6615 hp r), map_zero]
        have c0 : c ≠ 0 := by
          rintro rfl
          exact aux_sym_3129 (funext fun i => e.injective (by simpa using congrFun hc i))
        obtain ⟨a, c', -, r⟩ :=
          up z y (of_complex_lem_288 h (c := c⁻¹) (by rw [hc, inv_smul_smul₀ c0]))
        exact ⟨a, c', r⟩
      aux_sym_4779 := fun p q k => (complex_eval_eq_zero_of_mvpoly_lem h ((aux_sym_7754 _).1 k)).imp (aux_sym_7754 _).2 (aux_sym_7754 _).2 }
  have flip : ∀ (a : G) (z : E), (z : E ⧸ Λ) = a.1 →
      ∃ c : ℂ, c ≠ 0 ∧ (fun i => e (x a i)) = c • f z := fun a z k => by
    obtain ⟨c, c0, r⟩ := hx a z k
    exact ⟨c⁻¹, inv_ne_zero c0, by rw [r, inv_smul_smul₀ c0]⟩
  obtain ⟨A, c, θ, -, t2, aux_sym_9222⟩ := aux_sym_6886.aux_lem_18434 fun a₀ => by
    obtain ⟨p, d, p1, p2, aux_sym_838⟩ :=
      ((h.of_complex_lem_801 h (.proj 0 - .proj 1 : (Fin 2 → E) →L[ℂ] E)
      fun z hz => sub_mem (hz 0) (hz 1)).congr
      (x' := fun (a : G × G) (j : Fin 2) i => e (x (![a.1, a.2] j) i))
      (y' := fun a i => e (x (a.1 - a.2) i)) fun a => ⟨![a.1.1.out, a.2.1.out],
        Fin.forall_fin_two.2 ⟨flip _ _ (rep _), flip _ _ (rep _)⟩,
        (hx (a.1 - a.2) (a.1.1.out - a.2.1.out) (by
          rw [QuotientAddGroup.mk_sub, rep, rep]; rfl)).imp fun _ k => k.2⟩) a₀
    simp only [eval_eq_of_mvpoly_lem_19] at p2 aux_sym_838
    exact ⟨p, d, p1, fun n => p2 (funext fun k => (congrArg e (congrFun n k)).trans (map_zero e)),
      fun a => (aux_sym_838 a).elim fun _ r => eq_of_complex_lem_993 (x0 _) r⟩
  have unit : ∀ z, ∃ j, IsUnit (f z j) := fun z =>
    (Function.ne_iff.1 (h.ne z)).imp fun _ k => Ne.isUnit k
  choose u hu using fun z =>
    (aux_sym_9222 ℂ (e.comp (algebraMap K auxDef_6726)) (f z) (unit z)).2 fun p d hp k => by
    have := (aux_sym_7754 (map (algebraMap K auxDef_6726) p)).1 (fun a c => by
      rw [MvPolynomial.eval_map, eval_eq_of_mvpoly_ring_hom_lem_26 _ hp, k, mul_zero]) 1 z
    rwa [one_smul, eval₂_map] at this
  refine ⟨A, c, alg_hom_exists_lem_2 h t2 (fun P Q => ⟨(θ P).1.out, (θ Q).1.out,
    fun j => ?_⟩) hu⟩
  refine (flip _ _ ?_).imp fun _ k => k.2
  fin_cases j
  · exact rep _
  · exact rep _
  · show (((θ P).1.out + (θ Q).1.out : E) : E ⧸ Λ) = (θ (P + Q)).1
    rw [QuotientAddGroup.mk_add, rep, rep, map_add]
    rfl

end aux_sym_4781.AuxNs5197
