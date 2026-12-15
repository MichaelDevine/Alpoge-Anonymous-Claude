module
public import Proofs.MatrixLinear.CoreArithmeticNs172CombinatoricsGraphNs372
public import Proofs.PolynomialRings.CoreArithmeticNs172PrimeZmodEq
public import Proofs.CoreArithmetic.CoreArithmeticNs172CoreArithmeticEqPart3

@[expose] public section

namespace Corollaries.CoreArithmeticNs172

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section h_step_hyp_33074

variable {p : ℕ}

private theorem polynomial_rings_prop_lem_430 {A : ℕ} {F : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : PolynomialRingsNs2194 p A F φ) : PolynomialRingsNs2194 p A (-F) (-φ) := by
  refine ⟨h.1.neg, fun τ => ?_⟩
  simpa [neg_mul, mul_neg] using (h.2 τ).neg

private theorem polynomial_rings_eq_lem_3336 (r : ℂ) (φ : ℕ → ℂ) (h0 : φ 0 = r)
    (h : ∀ n, n ≠ 0 → φ n = 0) : PolynomialRingsNs2194 p 0 (fun _ => r) φ := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  have := hasSum_single (f := fun n => φ n * Function.Periodic.qParam p τ ^ n) 0
    (fun b hb => by simp [h b hb])
  simpa [h0] using this

private theorem polynomial_rings_eq_lem_2660 {A : ℕ} {F F' : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : PolynomialRingsNs2194 p A F φ) (h' : PolynomialRingsNs2194 p A F' φ) : F = F' := by
  funext τ
  exact mul_left_cancel₀ (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))
    ((h.2 τ).unique (h'.2 τ))

variable [Fact (1 < p)]

private theorem polynomial_rings_le_lem_342 {A : ℕ} {F : ℍ → ℂ} {c : ℕ → matrixZmodPrimeDef p}
    (h : PolynomialRingsNs2194 p A F fun k => (c k : ℂ)) (B : ℕ) :
    PolynomialRingsNs2194 p (A + B) F
      fun k => ((if B ≤ k then c (k - B) else 0 : matrixZmodPrimeDef p) : ℂ) := by
  have : NeZero p := ⟨(matrix_linear_eq_lem_8250 p).ne_zero⟩
  have e : (fun k => ((if B ≤ k then c (k - B) else 0 : matrixZmodPrimeDef p) : ℂ)) =
      fun n => if B ≤ n then (c (n - B) : ℂ) else 0 := by
    funext k
    split_ifs <;> simp
  rw [e]
  exact h.shift B

variable (σ : matrixZmodPrimeDef p ≃+* matrixZmodPrimeDef p)

private theorem polynomial_rings_le_lem_186 {A : ℕ} {F : ℍ → ℂ} {c : ℕ → matrixZmodPrimeDef p}
    (h : PolynomialRingsNs2194 p A F fun k => (σ (c k) : ℂ)) (B : ℕ) :
    PolynomialRingsNs2194 p (A + B) F fun k => (σ (if B ≤ k then c (k - B) else 0) : ℂ) := by
  have e : (fun k => (σ (if B ≤ k then c (k - B) else 0) : ℂ)) =
      fun k => ((if B ≤ k then σ (c (k - B)) else 0 : matrixZmodPrimeDef p) : ℂ) := by
    funext k
    split_ifs <;> simp
  rw [e]
  exact polynomial_rings_le_lem_342 (c := fun k => σ (c k)) h B

private def IsAbsExistsPred68 : Set ((ℍ → ℂ) × (ℍ → ℂ)) :=
  {x | ∃ (A : ℕ) (c : ℕ → matrixZmodPrimeDef p), PolynomialRingsNs2194 p A x.1 (fun k => (c k : ℂ)) ∧
    PolynomialRingsNs2194 p A x.2 fun k => (σ (c k) : ℂ)}

private theorem polynomial_rings_eq_lem_2158 {A : ℕ} {x : (ℍ → ℂ) × (ℍ → ℂ)} {c : ℕ → matrixZmodPrimeDef p}
    (h₁ : PolynomialRingsNs2194 p A x.1 fun k => (c k : ℂ))
    (h₂ : PolynomialRingsNs2194 p A x.2 fun k => (σ (c k) : ℂ)) (B : ℕ) :
    ∃ c' : ℕ → matrixZmodPrimeDef p, PolynomialRingsNs2194 p (A + B) x.1 (fun k => (c' k : ℂ)) ∧
      PolynomialRingsNs2194 p (A + B) x.2 fun k => (σ (c' k) : ℂ) :=
  ⟨_, polynomial_rings_le_lem_342 h₁ B, polynomial_rings_le_lem_186 σ h₂ B⟩

private theorem polynomial_rings_mem_lem_78 (r : matrixZmodPrimeDef p) :
    ((fun _ => (r : ℂ)), (fun _ => (σ r : ℂ))) ∈ IsAbsExistsPred68 σ := by
  refine ⟨0, fun n => if n = 0 then r else 0, ?_, ?_⟩
  · exact polynomial_rings_eq_lem_3336 _ _ (by simp) (fun n hn => by simp [hn])
  · exact polynomial_rings_eq_lem_3336 _ _ (by simp) (fun n hn => by simp [hn])

private def polynomialRingsDef_1054 : Subring ((ℍ → ℂ) × (ℍ → ℂ)) where
  carrier := IsAbsExistsPred68 σ
  mul_mem' := by
    have : NeZero p := ⟨(matrix_linear_eq_lem_8250 p).ne_zero⟩
    rintro x y ⟨A, c, hx₁, hx₂⟩ ⟨B, d, hy₁, hy₂⟩
    refine ⟨A + B, fun n => ∑ i ∈ Finset.range (n + 1), c i * d (n - i), ?_, ?_⟩
    · convert hx₁.mul hy₁ using 1
      funext n
      simp
    · convert hx₂.mul hy₂ using 1
      funext n
      simp
  one_mem' := by
    have := polynomial_rings_mem_lem_78 σ 1
    simp only [map_one, OneMemClass.coe_one] at this
    exact this
  add_mem' := by
    have : NeZero p := ⟨(matrix_linear_eq_lem_8250 p).ne_zero⟩
    rintro x y ⟨A, c, hx₁, hx₂⟩ ⟨B, d, hy₁, hy₂⟩
    obtain ⟨c', hc₁, hc₂⟩ := polynomial_rings_eq_lem_2158 σ hx₁ hx₂ B
    obtain ⟨d', hd₁, hd₂⟩ := polynomial_rings_eq_lem_2158 σ hy₁ hy₂ A
    rw [Nat.add_comm B A] at hd₁ hd₂
    refine ⟨A + B, c' + d', ?_, ?_⟩
    · convert hc₁.add hd₁ using 1
    · convert hc₂.add hd₂ using 1
      funext n
      simp
  zero_mem' := by
    have := polynomial_rings_mem_lem_78 σ 0
    simp only [map_zero, ZeroMemClass.coe_zero] at this
    exact this
  neg_mem' := by
    rintro x ⟨A, c, hx₁, hx₂⟩
    refine ⟨A, -c, ?_, ?_⟩
    · convert polynomial_rings_prop_lem_430 hx₁ using 1
    · convert polynomial_rings_prop_lem_430 hx₂ using 1
      funext n
      simp

private theorem polynomial_rings_eq_lem_294 {x y : (ℍ → ℂ) × (ℍ → ℂ)} (hx : x ∈ IsAbsExistsPred68 σ)
    (hy : y ∈ IsAbsExistsPred68 σ) (h : x.1 = y.1) : x.2 = y.2 := by
  have : NeZero p := ⟨(matrix_linear_eq_lem_8250 p).ne_zero⟩
  obtain ⟨A, c, hx₁, hx₂⟩ := hx
  obtain ⟨B, d, hy₁, hy₂⟩ := hy
  obtain ⟨c', hc₁, hc₂⟩ := polynomial_rings_eq_lem_2158 σ hx₁ hx₂ B
  obtain ⟨d', hd₁, hd₂⟩ := polynomial_rings_eq_lem_2158 σ hy₁ hy₂ A
  rw [Nat.add_comm B A] at hd₁ hd₂
  rw [h] at hc₁
  have e := hc₁.convex_measure_mem_lem_14 hd₁
  have e' : c' = d' := funext fun k => Subtype.ext (by simpa using congrFun e k)
  subst e'
  exact polynomial_rings_eq_lem_2660 hc₂ hd₂

end h_step_hyp_33074

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_292 (h_le_hyp_14504 : IsAbelianHeightsExistsPred18) {p : ℕ} [Fact (1 < p)]
    {ι : Type} [Fintype ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → matrixZmodPrimeDef p) (M : ℕ)
    (hf : ∀ a, PolynomialRingsNs2194 p M (f a) fun k => (β a k : ℂ))
    (σ : matrixZmodPrimeDef p ≃+* matrixZmodPrimeDef p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (S : Finset (Equiv.Perm ι)) (H : MvPolynomial (Option ι) (Polynomial (matrixZmodPrimeDef p)))
    (hH : ∀ τ : ℍ, ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (matrixZmodPrimeDef p).subtype (discrMatrixDef τ)) H)
    (τ : ℍ) :
    ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (l (e a)) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (matrixZmodPrimeDef p).subtype (discrMatrixDef τ))
        (MvPolynomial.map
          (Polynomial.mapRingHom (σ : matrixZmodPrimeDef p →+* matrixZmodPrimeDef p)) H) := by
  let G := polynomialRingsDef_1054 σ
  let F : ι → G := fun b => ⟨(f b, f (l b)), M, β b, hf b, by simpa only [hl] using hf (l b)⟩
  let Q : MvPolynomial (Option ι) G :=
    ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (F (e a)))
  let ψ₁ : ℍ → G →+* ℂ := fun t => ((Pi.evalRingHom (fun _ : ℍ => ℂ) t).comp
    (RingHom.fst (ℍ → ℂ) (ℍ → ℂ))).comp G.subtype
  let ψ₂ : ℍ → G →+* ℂ := fun t => ((Pi.evalRingHom (fun _ : ℍ => ℂ) t).comp
    (RingHom.snd (ℍ → ℂ) (ℍ → ℂ))).comp G.subtype
  have h₁ : ∀ t, MvPolynomial.map (ψ₁ t) Q = ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (e a) t)) := by
    intro t
    simp [Q, map_prod, MvPolynomial.map_X, MvPolynomial.map_C, ψ₁, F]
  have h₂ : MvPolynomial.map (ψ₂ τ) Q = ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (l (e a)) τ)) := by
    simp [Q, map_prod, MvPolynomial.map_X, MvPolynomial.map_C, ψ₂, F]
  rw [← h₂]
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  have hx : (Q.coeff m : (ℍ → ℂ) × (ℍ → ℂ)).1 =
      fun t => Polynomial.aeval (discrMatrixDef t) (H.coeff m) := by
    funext t
    have := congrArg (fun P : MvPolynomial (Option ι) ℂ => P.coeff m) ((h₁ t).trans (hH t))
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at this
    exact this
  obtain ⟨A, c, hc₁, hc₂⟩ := (Q.coeff m).2
  rw [hx] at hc₁
  have hy : ((fun t => Polynomial.aeval (discrMatrixDef t) (H.coeff m)),
      fun t => Polynomial.aeval (discrMatrixDef t) ((H.coeff m).map
        (σ : matrixZmodPrimeDef p →+* matrixZmodPrimeDef p))) ∈ IsAbsExistsPred68 σ :=
    ⟨A, c, hc₁, poly_eq_of_prime_lem_4 h_le_hyp_14504 _ A c hc₁ σ⟩
  have := polynomial_rings_eq_lem_294 σ (Q.coeff m).2 hy hx
  exact congrFun this τ

private theorem polynomial_rings_prop_of_prime_lem_50 (h_le_hyp_14504 : IsAbelianHeightsExistsPred18) {p : ℕ} [Fact (1 < p)]
    {ι : Type} [Fintype ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → matrixZmodPrimeDef p) (M : ℕ)
    (hf : ∀ a, PolynomialRingsNs2194 p M (f a) fun k => (β a k : ℂ))
    (σ : matrixZmodPrimeDef p ≃+* matrixZmodPrimeDef p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (E : Subfield ℂ) (hE : ∀ x ∈ matrixZmodPrimeDef p, x ∈ E) (s : E →+* ℂ)
    (hs : ∀ x (hx : x ∈ matrixZmodPrimeDef p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ τ' : ℍ) (core_arithmetic_eq_lem_15176 : ∀ a, f a τ₀ ∈ E) (hj : discrMatrixDef τ₀ ∈ E)
    (hj' : discrMatrixDef τ' = s ⟨discrMatrixDef τ₀, hj⟩)
    (S : Finset (Equiv.Perm ι)) (hS : 1 ∈ S)
    (H : MvPolynomial (Option ι) (Polynomial (matrixZmodPrimeDef p)))
    (hH : ∀ τ : ℍ, ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (matrixZmodPrimeDef p).subtype (discrMatrixDef τ)) H) :
    ∃ e ∈ S, ∀ a, s ⟨f (e a) τ₀, core_arithmetic_eq_lem_15176 _⟩ = f (l a) τ' := by
  classical
  have hrel := polynomial_rings_prop_of_mvpoly_poly_lem_292 h_le_hyp_14504 f β M hf σ l hl S H hH τ'
  let incl : matrixZmodPrimeDef p →+* E :=
    (matrixZmodPrimeDef p).subtype.codRestrict E fun x => hE x x.2
  let ε : Polynomial (matrixZmodPrimeDef p) →+* E := Polynomial.eval₂RingHom incl ⟨discrMatrixDef τ₀, hj⟩
  have hε : E.subtype.comp ε = Polynomial.eval₂RingHom (matrixZmodPrimeDef p).subtype (discrMatrixDef τ₀) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [ε, incl]
      rfl
    · simp [ε]
  have h_norm_lt_hyp_12 : s.comp ε = (Polynomial.eval₂RingHom (matrixZmodPrimeDef p).subtype (discrMatrixDef τ')).comp
      (Polynomial.mapRingHom (σ : matrixZmodPrimeDef p →+* matrixZmodPrimeDef p)) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.coe_mapRingHom, Polynomial.map_C, RingHom.coe_coe, Polynomial.eval₂_C,
        Subring.subtype_apply]
      change s (Polynomial.eval₂ incl _ (Polynomial.C r)) = _
      rw [Polynomial.eval₂_C]
      exact hs r r.2
    · simpa [ε] using hj'.symm
  let MatrixLinearNs776 : MvPolynomial (Option ι) E := ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
    MvPolynomial.X (some a) * MvPolynomial.C (⟨f (e a) τ₀, core_arithmetic_eq_lem_15176 _⟩ : E))
  have h_ne_zero_hyp_1314 : MatrixLinearNs776 = MvPolynomial.map ε H := by
    apply MvPolynomial.map_injective E.subtype Subtype.val_injective
    rw [MvPolynomial.map_map, hε, ← hH τ₀]
    simp [MatrixLinearNs776, map_prod, MvPolynomial.map_X, MvPolynomial.map_C]
  have h_eq_hyp_1326 : ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
      MvPolynomial.C (s ⟨f (e a) τ₀, core_arithmetic_eq_lem_15176 _⟩)) = ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (l (e a)) τ')) := by
    rw [hrel, MvPolynomial.map_map, ← h_norm_lt_hyp_12, ← MvPolynomial.map_map, ← h_ne_zero_hyp_1314]
    simp [MatrixLinearNs776, map_prod, MvPolynomial.map_X, MvPolynomial.map_C]
  let w : Option ι → MvPolynomial ι ℂ := fun o =>
    o.elim (∑ a, MvPolynomial.X a * MvPolynomial.C (f (l a) τ')) MvPolynomial.X
  have hz := congrArg (MvPolynomial.aeval w) h_eq_hyp_1326
  have hR : MvPolynomial.aeval w (∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (l (e a)) τ'))) = 0 := by
    rw [map_prod]
    refine Finset.prod_eq_zero hS ?_
    simp [w]
  rw [hR, map_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨e, he, h_step_hyp_40174⟩ := hz
  refine ⟨e, he, fun a => ?_⟩
  have : f (l a) τ' - s ⟨f (e a) τ₀, core_arithmetic_eq_lem_15176 _⟩ = 0 := by
    simpa [w] using congrArg (MvPolynomial.eval fun b => if b = a then (1 : ℂ) else 0) h_step_hyp_40174
  exact (sub_eq_zero.1 this).symm

theorem polynomial_rings_prop_of_prime_lem_24 (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_le_hyp_14504 : IsAbelianHeightsExistsPred18) {p : ℕ} [Fact (1 < p)]
    {ι : Type} [Finite ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → matrixZmodPrimeDef p)
    (M : ℕ) (hf : ∀ a, PolynomialRingsNs2194 p M (f a) fun k => (β a k : ℂ))
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ)
    (σ : matrixZmodPrimeDef p ≃+* matrixZmodPrimeDef p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (E : Subfield ℂ) (hE : ∀ x ∈ matrixZmodPrimeDef p, x ∈ E) (s : E →+* ℂ)
    (hs : ∀ x (hx : x ∈ matrixZmodPrimeDef p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ τ' : ℍ) (core_arithmetic_eq_lem_15176 : ∀ a, f a τ₀ ∈ E) (hj : discrMatrixDef τ₀ ∈ E)
    (hj' : discrMatrixDef τ' = s ⟨discrMatrixDef τ₀, hj⟩) :
    ∃ g : SL(2, ℤ), ∀ a, s ⟨f (g • a) τ₀, core_arithmetic_eq_lem_15176 _⟩ = f (l a) τ' := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨H, hH⟩ := h_step_hyp_22306 (matrixZmodPrimeDef p) ι p M f (matrix_linear_eq_lem_8250 p).pos
    (fun a => ⟨fun k => (β a k : ℂ), fun k => (β a k).2, hf a⟩) hinv
  obtain ⟨e, he, h_dvd_hyp_70⟩ := polynomial_rings_prop_of_prime_lem_50 h_le_hyp_14504 f β M hf σ l hl E hE s hs τ₀ τ' core_arithmetic_eq_lem_15176 hj hj' _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => by simp⟩) H hH
  obtain ⟨g, hg⟩ := (Finset.mem_filter.1 he).2
  refine ⟨g, fun a => ?_⟩
  rw [← h_dvd_hyp_70 a, hg a]

end Corollaries.CoreArithmeticNs172
