module
public import Proofs.Matrix.MatrixDetRingHomDefs
public import Proofs.MvPolynomial.MvpolyMatrixDet166
public import Proofs.Polynomial.PolyMatrixRingHomEq8

@[expose] public section

namespace AuxNs3019.AuxNs345

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section h_step_29146

variable {p : ℕ}

private theorem of_complex_lem_178 {A : ℕ} {F : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : AuxNs6518 p A F φ) : AuxNs6518 p A (-F) (-φ) := by
  refine ⟨h.1.neg, fun τ => ?_⟩
  simpa [neg_mul, mul_neg] using (h.2 τ).neg

private theorem of_complex_lem_398 (r : ℂ) (φ : ℕ → ℂ) (h0 : φ 0 = r)
    (h : ∀ n, n ≠ 0 → φ n = 0) : AuxNs6518 p 0 (fun _ => r) φ := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  have := hasSum_single (f := fun n => φ n * Function.Periodic.qParam p τ ^ n) 0
    (fun b hb => by simp [h b hb])
  simpa [h0] using this

private theorem eq_of_complex_lem_382 {A : ℕ} {F F' : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : AuxNs6518 p A F φ) (h' : AuxNs6518 p A F' φ) : F = F' := by
  funext τ
  exact mul_left_cancel₀ (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))
    ((h.2 τ).unique (h'.2 τ))

variable [Fact (1 < p)]

private theorem complex_le_lem_9 {A : ℕ} {F : ℍ → ℂ} {c : ℕ → aux_sym_540 p}
    (h : AuxNs6518 p A F fun k => (c k : ℂ)) (B : ℕ) :
    AuxNs6518 p (A + B) F
      fun k => ((if B ≤ k then c (k - B) else 0 : aux_sym_540 p) : ℂ) := by
  have : NeZero p := ⟨(aux_lem_19523 p).ne_zero⟩
  have e : (fun k => ((if B ≤ k then c (k - B) else 0 : aux_sym_540 p) : ℂ)) =
      fun n => if B ≤ n then (c (n - B) : ℂ) else 0 := by
    funext k
    split_ifs <;> simp
  rw [e]
  exact h.shift B

variable (σ : aux_sym_540 p ≃+* aux_sym_540 p)

private theorem complex_le_lem_4 {A : ℕ} {F : ℍ → ℂ} {c : ℕ → aux_sym_540 p}
    (h : AuxNs6518 p A F fun k => (σ (c k) : ℂ)) (B : ℕ) :
    AuxNs6518 p (A + B) F fun k => (σ (if B ≤ k then c (k - B) else 0) : ℂ) := by
  have e : (fun k => (σ (if B ≤ k then c (k - B) else 0) : ℂ)) =
      fun k => ((if B ≤ k then σ (c (k - B)) else 0 : aux_sym_540 p) : ℂ) := by
    funext k
    split_ifs <;> simp
  rw [e]
  exact complex_le_lem_9 (c := fun k => σ (c k)) h B

private def complexDef_90 : Set ((ℍ → ℂ) × (ℍ → ℂ)) :=
  {x | ∃ (A : ℕ) (c : ℕ → aux_sym_540 p), AuxNs6518 p A x.1 (fun k => (c k : ℂ)) ∧
    AuxNs6518 p A x.2 fun k => (σ (c k) : ℂ)}

private theorem exists_of_complex_lem_14 {A : ℕ} {x : (ℍ → ℂ) × (ℍ → ℂ)} {c : ℕ → aux_sym_540 p}
    (h₁ : AuxNs6518 p A x.1 fun k => (c k : ℂ))
    (h₂ : AuxNs6518 p A x.2 fun k => (σ (c k) : ℂ)) (B : ℕ) :
    ∃ c' : ℕ → aux_sym_540 p, AuxNs6518 p (A + B) x.1 (fun k => (c' k : ℂ)) ∧
      AuxNs6518 p (A + B) x.2 fun k => (σ (c' k) : ℂ) :=
  ⟨_, complex_le_lem_9 h₁ B, complex_le_lem_4 σ h₂ B⟩

private theorem complex_mem_lem_10 (r : aux_sym_540 p) :
    ((fun _ => (r : ℂ)), (fun _ => (σ r : ℂ))) ∈ complexDef_90 σ := by
  refine ⟨0, fun n => if n = 0 then r else 0, ?_, ?_⟩
  · exact of_complex_lem_398 _ _ (by simp) (fun n hn => by simp [hn])
  · exact of_complex_lem_398 _ _ (by simp) (fun n hn => by simp [hn])

private def subringComplexFinsetDef : Subring ((ℍ → ℂ) × (ℍ → ℂ)) where
  carrier := complexDef_90 σ
  mul_mem' := by
    have : NeZero p := ⟨(aux_lem_19523 p).ne_zero⟩
    rintro x y ⟨A, c, hx₁, hx₂⟩ ⟨B, d, hy₁, hy₂⟩
    refine ⟨A + B, fun n => ∑ i ∈ Finset.range (n + 1), c i * d (n - i), ?_, ?_⟩
    · convert hx₁.mul hy₁ using 1
      funext n
      simp
    · convert hx₂.mul hy₂ using 1
      funext n
      simp
  one_mem' := by
    have := complex_mem_lem_10 σ 1
    simp only [map_one, OneMemClass.coe_one] at this
    exact this
  add_mem' := by
    have : NeZero p := ⟨(aux_lem_19523 p).ne_zero⟩
    rintro x y ⟨A, c, hx₁, hx₂⟩ ⟨B, d, hy₁, hy₂⟩
    obtain ⟨c', hc₁, hc₂⟩ := exists_of_complex_lem_14 σ hx₁ hx₂ B
    obtain ⟨d', hd₁, hd₂⟩ := exists_of_complex_lem_14 σ hy₁ hy₂ A
    rw [Nat.add_comm B A] at hd₁ hd₂
    refine ⟨A + B, c' + d', ?_, ?_⟩
    · convert hc₁.add hd₁ using 1
    · convert hc₂.add hd₂ using 1
      funext n
      simp
  zero_mem' := by
    have := complex_mem_lem_10 σ 0
    simp only [map_zero, ZeroMemClass.coe_zero] at this
    exact this
  neg_mem' := by
    rintro x ⟨A, c, hx₁, hx₂⟩
    refine ⟨A, -c, ?_, ?_⟩
    · convert of_complex_lem_178 hx₁ using 1
    · convert of_complex_lem_178 hx₂ using 1
      funext n
      simp

private theorem eq_of_complex_lem_42 {x y : (ℍ → ℂ) × (ℍ → ℂ)} (hx : x ∈ complexDef_90 σ)
    (hy : y ∈ complexDef_90 σ) (h : x.1 = y.1) : x.2 = y.2 := by
  have : NeZero p := ⟨(aux_lem_19523 p).ne_zero⟩
  obtain ⟨A, c, hx₁, hx₂⟩ := hx
  obtain ⟨B, d, hy₁, hy₂⟩ := hy
  obtain ⟨c', hc₁, hc₂⟩ := exists_of_complex_lem_14 σ hx₁ hx₂ B
  obtain ⟨d', hd₁, hd₂⟩ := exists_of_complex_lem_14 σ hy₁ hy₂ A
  rw [Nat.add_comm B A] at hd₁ hd₂
  rw [h] at hc₁
  have e := hc₁.aux_lem_392 hd₁
  have e' : c' = d' := funext fun k => Subtype.ext (by simpa using congrFun e k)
  subst e'
  exact eq_of_complex_lem_382 hc₂ hd₂

end h_step_29146

private theorem mvpoly_poly_mem_of_complex_lem_2 (h_step_52469 : complexDef_59) {p : ℕ} [Fact (1 < p)]
    {ι : Type} [Fintype ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → aux_sym_540 p) (M : ℕ)
    (hf : ∀ a, AuxNs6518 p M (f a) fun k => (β a k : ℂ))
    (σ : aux_sym_540 p ≃+* aux_sym_540 p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (S : Finset (Equiv.Perm ι)) (H : MvPolynomial (Option ι) (Polynomial (aux_sym_540 p)))
    (hH : ∀ τ : ℍ, ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (aux_sym_540 p).subtype (aux_sym_10519 τ)) H)
    (τ : ℍ) :
    ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (l (e a)) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (aux_sym_540 p).subtype (aux_sym_10519 τ))
        (MvPolynomial.map
          (Polynomial.mapRingHom (σ : aux_sym_540 p →+* aux_sym_540 p)) H) := by
  let G := subringComplexFinsetDef σ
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
      fun t => Polynomial.aeval (aux_sym_10519 t) (H.coeff m) := by
    funext t
    have := congrArg (fun P : MvPolynomial (Option ι) ℂ => P.coeff m) ((h₁ t).trans (hH t))
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at this
    exact this
  obtain ⟨A, c, hc₁, hc₂⟩ := (Q.coeff m).2
  rw [hx] at hc₁
  have hy : ((fun t => Polynomial.aeval (aux_sym_10519 t) (H.coeff m)),
      fun t => Polynomial.aeval (aux_sym_10519 t) ((H.coeff m).map
        (σ : aux_sym_540 p →+* aux_sym_540 p))) ∈ complexDef_90 σ :=
    ⟨A, c, hc₁, poly_ring_hom_lem_4 h_step_52469 _ A c hc₁ σ⟩
  have := eq_of_complex_lem_42 σ (Q.coeff m).2 hy hx
  exact congrFun this τ

private theorem eq_of_mvpoly_poly_lem_45 (h_step_52469 : complexDef_59) {p : ℕ} [Fact (1 < p)]
    {ι : Type} [Fintype ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → aux_sym_540 p) (M : ℕ)
    (hf : ∀ a, AuxNs6518 p M (f a) fun k => (β a k : ℂ))
    (σ : aux_sym_540 p ≃+* aux_sym_540 p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (E : Subfield ℂ) (hE : ∀ x ∈ aux_sym_540 p, x ∈ E) (s : E →+* ℂ)
    (hs : ∀ x (hx : x ∈ aux_sym_540 p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ τ' : ℍ) (aux_sym_6589 : ∀ a, f a τ₀ ∈ E) (hj : aux_sym_10519 τ₀ ∈ E)
    (hj' : aux_sym_10519 τ' = s ⟨aux_sym_10519 τ₀, hj⟩)
    (S : Finset (Equiv.Perm ι)) (hS : 1 ∈ S)
    (H : MvPolynomial (Option ι) (Polynomial (aux_sym_540 p)))
    (hH : ∀ τ : ℍ, ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (aux_sym_540 p).subtype (aux_sym_10519 τ)) H) :
    ∃ e ∈ S, ∀ a, s ⟨f (e a) τ₀, aux_sym_6589 _⟩ = f (l a) τ' := by
  classical
  have hrel := mvpoly_poly_mem_of_complex_lem_2 h_step_52469 f β M hf σ l hl S H hH τ'
  let incl : aux_sym_540 p →+* E :=
    (aux_sym_540 p).subtype.codRestrict E fun x => hE x x.2
  let ε : Polynomial (aux_sym_540 p) →+* E := Polynomial.eval₂RingHom incl ⟨aux_sym_10519 τ₀, hj⟩
  have hε : E.subtype.comp ε = Polynomial.eval₂RingHom (aux_sym_540 p).subtype (aux_sym_10519 τ₀) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [ε, incl]
      rfl
    · simp [ε]
  have h_step_11817 : s.comp ε = (Polynomial.eval₂RingHom (aux_sym_540 p).subtype (aux_sym_10519 τ')).comp
      (Polynomial.mapRingHom (σ : aux_sym_540 p →+* aux_sym_540 p)) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.coe_mapRingHom, Polynomial.map_C, RingHom.coe_coe, Polynomial.eval₂_C,
        Subring.subtype_apply]
      change s (Polynomial.eval₂ incl _ (Polynomial.C r)) = _
      rw [Polynomial.eval₂_C]
      exact hs r r.2
    · simpa [ε] using hj'.symm
  let aux_sym_2723 : MvPolynomial (Option ι) E := ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
    MvPolynomial.X (some a) * MvPolynomial.C (⟨f (e a) τ₀, aux_sym_6589 _⟩ : E))
  have h_step_36498 : aux_sym_2723 = MvPolynomial.map ε H := by
    apply MvPolynomial.map_injective E.subtype Subtype.val_injective
    rw [MvPolynomial.map_map, hε, ← hH τ₀]
    simp [aux_sym_2723, map_prod, MvPolynomial.map_X, MvPolynomial.map_C]
  have h_step_7688 : ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
      MvPolynomial.C (s ⟨f (e a) τ₀, aux_sym_6589 _⟩)) = ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (l (e a)) τ')) := by
    rw [hrel, MvPolynomial.map_map, ← h_step_11817, ← MvPolynomial.map_map, ← h_step_36498]
    simp [aux_sym_2723, map_prod, MvPolynomial.map_X, MvPolynomial.map_C]
  let w : Option ι → MvPolynomial ι ℂ := fun o =>
    o.elim (∑ a, MvPolynomial.X a * MvPolynomial.C (f (l a) τ')) MvPolynomial.X
  have hz := congrArg (MvPolynomial.aeval w) h_step_7688
  have hR : MvPolynomial.aeval w (∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (l (e a)) τ'))) = 0 := by
    rw [map_prod]
    refine Finset.prod_eq_zero hS ?_
    simp [w]
  rw [hR, map_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨e, he, h_step_35465⟩ := hz
  refine ⟨e, he, fun a => ?_⟩
  have : f (l a) τ' - s ⟨f (e a) τ₀, aux_sym_6589 _⟩ = 0 := by
    simpa [w] using congrArg (MvPolynomial.eval fun b => if b = a then (1 : ℂ) else 0) h_step_35465
  exact (sub_eq_zero.1 this).symm

theorem eq_of_ring_hom_subfield_lem_2 (h_step_19722 : mvpolyPolyRingHomDef) (h_step_52469 : complexDef_59) {p : ℕ} [Fact (1 < p)]
    {ι : Type} [Finite ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → aux_sym_540 p)
    (M : ℕ) (hf : ∀ a, AuxNs6518 p M (f a) fun k => (β a k : ℂ))
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ)
    (σ : aux_sym_540 p ≃+* aux_sym_540 p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (E : Subfield ℂ) (hE : ∀ x ∈ aux_sym_540 p, x ∈ E) (s : E →+* ℂ)
    (hs : ∀ x (hx : x ∈ aux_sym_540 p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ τ' : ℍ) (aux_sym_6589 : ∀ a, f a τ₀ ∈ E) (hj : aux_sym_10519 τ₀ ∈ E)
    (hj' : aux_sym_10519 τ' = s ⟨aux_sym_10519 τ₀, hj⟩) :
    ∃ g : SL(2, ℤ), ∀ a, s ⟨f (g • a) τ₀, aux_sym_6589 _⟩ = f (l a) τ' := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨H, hH⟩ := h_step_19722 (aux_sym_540 p) ι p M f (aux_lem_19523 p).pos
    (fun a => ⟨fun k => (β a k : ℂ), fun k => (β a k).2, hf a⟩) hinv
  obtain ⟨e, he, h_step_15935⟩ := eq_of_mvpoly_poly_lem_45 h_step_52469 f β M hf σ l hl E hE s hs τ₀ τ' aux_sym_6589 hj hj' _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => by simp⟩) H hH
  obtain ⟨g, hg⟩ := (Finset.mem_filter.1 he).2
  refine ⟨g, fun a => ?_⟩
  rw [← h_step_15935 a, hg a]

end AuxNs3019.AuxNs345
