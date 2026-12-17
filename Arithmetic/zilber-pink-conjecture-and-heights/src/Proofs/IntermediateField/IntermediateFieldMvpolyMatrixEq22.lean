import Proofs.Galois.GaloisIntermediateFieldMvpoly2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_7103.AuxStruct4
open Matrix Complex MvPolynomial aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_2281.B aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.H
open aux_sym_6671.aux_sym_7103 hiding aux_sym_1701
open aux_sym_6671.aux_sym_7103.P
open aux_sym_6671.aux_sym_2902 (aux_decl_357 SL complexDef_375 auxDef_628 aux_lem_30736 aux_lem_4726 aux_sym_6933 aux_sym_6724 aux_sym_9260)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_7230 aux_sym_911 aux_lem_7174)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open scoped IntermediateField

theorem eq_of_ring_hom_complex_lem_10 {D : AuxStruct54} (C : D.AuxNs171) (c : AuxStruct68 D) {k R : ℕ} (wz : auxDef_628) (aux_sym_8253 : complexDef_375) (w : AuxStruct23.aux_sym_7418 D 3 (C.θ 3) k) {z ζ : ℂ}
    (hq : aux_sym_4729.aux_sym_7103.aux_sym_4462 C c k R z) (aux_sym_9820 : aux_sym_2361 C ζ) (hK : aux_sym_4729.aux_sym_7103.aux_sym_9700 R ≤ ℚ⟮ζ⟯) (σ : ℂ ≃+* ℂ) (x x' : aux_sym_3583 D.n ℝ) (e : σ ζ = ζ)
    (h : C.aux_sym_2561 σ 1 3 x x') : ∃ s r, Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1) := by
  obtain ⟨s, r, a⟩ := aux_sym_43 C c wz aux_sym_8253 three_pos dvd_rfl w (aux_sym_1011 aux_sym_9820.2 e) h
  obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ h.choose_spec.1
  obtain ⟨I, hI⟩ : ∃ I, aux_sym_6671.aux_sym_2902.aux_decl_357 c (aux_sym_5344 C ∘ I) x ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1 c x hx).2
  obtain ⟨Q, hQ, aux_sym_5078, aux_sym_1855⟩ := hq.2 I
  have mQ : map (σ : ℂ →+* ℂ) Q = Q := MvPolynomial.ext _ _ fun ν => by
    rw [coeff_map]; exact aux_sym_1011 (hK (IntermediateField.subset_adjoin _ _ (aux_sym_5078 ν))) e
  have h1 := aux_sym_1855 x' hx'
  rw [show C.θ 3 x' = s • fun i => σ (C.θ 3 x i) from funext a.2.2.1, aux_sym_4804.aux_lem_5346 hQ, ← mQ, ← aux_lem_7174, ← aux_sym_1855 x hx,
    show aux_sym_6671.aux_sym_2902.aux_decl_357 c (aux_sym_5344 C ∘ I) x' = r * σ (aux_sym_6671.aux_sym_2902.aux_decl_357 c (aux_sym_5344 C ∘ I) x) from a.2.2.2 I, map_mul, map_pow] at h1
  refine ⟨s, r, a, mul_right_cancel₀ (pow_ne_zero k ((map_ne_zero σ).2 hI)) ?_⟩
  linear_combination h1

theorem aux_lem_29855 (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (cn : auxDef_10560) (lv : aux_sym_6671.F.aux_sym_3085) (wo : aux_sym_298.complexDef_385) (wz : auxDef_628) (aux_sym_8253 : complexDef_375) (sl : SL) :
    aux_sym_4729.aux_sym_7103.auxDef_8201 := fun D C c k w R z ζ hq aux_sym_9820 hK => by
  have H := eq_of_ring_hom_complex_lem_10 C c wz aux_sym_8253 w hq aux_sym_9820 hK
  have z0 : z ≠ 0 := hq.1
  refine ⟨aux_sym_9820, hq.1, fun σ u α β M e a b p U => ?_⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  replace H := fun x x' v (m : C.AuxNs1714 σ x x' v) => H σ x x' e ⟨v, m, (C.wf _ _ _ _ m).2.2.1⟩
  replace wz : ∀ x ∈ D.X, ∃ I, aux_sym_6671.aux_sym_2902.aux_decl_357 c (aux_sym_5344 C ∘ I) x ≠ 0 := fun x h => (wz D 3 _ _ _ three_pos dvd_rfl B c x h).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := aux_lt_lem_659 c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := aux_lt_lem_659 c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * M := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * M := (d₁.mul_right _).mul_right _
  have f₀ : ∀ i, D.AuxStruct153 (M₁ * M₂ * M) k (aux_sym_5344 C i) := fun i => of_complex_lem_968 lv d₃ (of_complex_lem_817 w i)
  replace f₁ := fun i => of_complex_lem_968 lv ((dvd_mul_right M₁ M₂).mul_right M) (f₁ i)
  replace f₂ := fun i => of_complex_lem_968 lv ((dvd_mul_left M₂ M₁).mul_right M) (f₂ i)
  have J : ∀ x x', C.aux_sym_2561 σ u M x x' → ∀ w (ι : Type) (F F' : ι → aux_sym_3583 D.n ℝ → ℂ), 
      (∀ i, D.AuxStruct153 (M₁ * M₂ * M) w (F i) ∧ D.AuxStruct153 (M₁ * M₂ * M) w (F' i)) →
      (∀ x x', C.aux_sym_2561 σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧ ∀ i, F' i x' = s * σ (F i x)) → ∀ I J : Fin (c.N + 1) → ι,
        σ (aux_sym_6671.aux_sym_2902.aux_decl_357 c (F ∘ I) x) * aux_sym_6671.aux_sym_2902.aux_decl_357 c (F' ∘ J) x' = σ (aux_sym_6671.aux_sym_2902.aux_decl_357 c (F ∘ J) x) * aux_sym_6671.aux_sym_2902.aux_decl_357 c (F' ∘ I) x' := fun x x' ⟨v, m, g⟩ w ι F F' f q =>
    aux_sym_8253 D C c σ x x' v _ w ι F F' p₃ d₃ m f fun y y' r =>
      let ⟨v', m', g'⟩ := ((aux_sym_2902.aux_lem_419 D (aux_sym_2902.auxDef_13783 C) σ x x' v m).2.2.2 _ y y' p₃ d₃ r).1 M (dvd_mul_left _ _)
      let ⟨s, s0, h⟩ := q y y' ⟨v', m', aux_lem_30736 g' g⟩
      ⟨s, s0, funext h⟩
  have n := fun x (h : x ∈ D.X) => (map_ne_zero σ).2 (aux_sym_6258 cn a h)
  have T : ∀ x ∈ D.X, ∀ x' s r, Sc C c 3 σ (aux_sym_192 D α x) (aux_sym_192 D β x') s r → ∀ i, aux_sym_273 β k (aux_sym_5344 C i) x' =
      s * σ (D.aux_sym_9256 (aux_decl_38 α) x) ^ k / D.aux_sym_9256 (aux_decl_38 β) x' ^ k * σ (aux_sym_273 α k (aux_sym_5344 C i) x) := fun x h x' s r q i => by
    have := n x h
    rw [aux_sym_6671.aux_sym_7103.aux_sym_273, aux_sym_6671.aux_sym_7103.aux_sym_273, show aux_sym_5344 C i (aux_sym_192 D β x') = s * σ (aux_sym_5344 C i (aux_sym_192 D α x)) from q.2.2.1 i, map_div₀, map_pow]
    field_simp
  have aux_sym_10678 : ∀ x x', C.aux_sym_2561 σ u M x x' → ∃ s r, (Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1)) ∧
      ∀ i, aux_sym_273 β k (aux_sym_5344 C i) x' = s * σ (aux_sym_273 α k (aux_sym_5344 C i) x) := fun x x' m => by
    obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ m.choose_spec.1
    obtain ⟨s, r, q, q'⟩ := H _ _ _ m.choose_spec.1
    obtain ⟨s₁, r₁, q₁, q₁'⟩ := H _ _ _ (U x x' m).choose_spec
    obtain ⟨i, hi⟩ : ∃ i, aux_sym_5344 C i x ≠ 0 := Function.ne_iff.1 (B.model.ne x hx)
    obtain ⟨j, hj⟩ : ∃ i, aux_sym_5344 C i (aux_sym_192 D α x) ≠ 0 := Function.ne_iff.1 (B.model.ne _ (aux_decl_812 a hx))
    obtain ⟨I, hI⟩ := wz _ (aux_decl_812 a hx)
    obtain ⟨I', hI'⟩ := wz x hx
    have E := J x x' m (k + k) _ (fun (p : _ × _) x => aux_sym_5344 C p.1 x * aux_sym_273 α k (aux_sym_5344 C p.2) x)
      (fun p x => aux_sym_5344 C p.1 x * aux_sym_273 β k (aux_sym_5344 C p.2) x) (fun p => ⟨aux_lem_6664 (f₀ _) (f₁ _), aux_lem_6664 (f₀ _) (f₂ _)⟩) (fun y y' m => by
        obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ m.choose_spec.1
        obtain ⟨s, r, q, -⟩ := H _ _ _ m.choose_spec.1
        obtain ⟨s₁, r₁, q₁, -⟩ := H _ _ _ (U y y' m).choose_spec
        exact ⟨_, mul_ne_zero q.1 (div_ne_zero (mul_ne_zero q₁.1 (pow_ne_zero k (n y hy))) (pow_ne_zero k (aux_sym_6258 cn b hy'))),
          fun p => by rw [T y hy y' _ _ q₁, show aux_sym_5344 C p.1 y' = s * σ (aux_sym_5344 C p.1 y) from q.2.2.1 _, map_mul, mul_mul_mul_comm]⟩)
      (fun l => (I' l, j)) fun l => (i, I l)
    have aux_sym_3055 : ∀ γ, (∀ i, D.aux_sym_8435 (aux_sym_273 γ k (aux_sym_5344 C i))) → D.AuxNs199 D γ → ∀ y ∈ D.X,
        aux_sym_6671.aux_sym_2902.aux_decl_357 c ((fun (p : _ × _) x => aux_sym_5344 C p.1 x * aux_sym_273 γ k (aux_sym_5344 C p.2) x) ∘ fun l => (I' l, j)) y =
          aux_sym_273 γ k (aux_sym_5344 C j) y ^ (c.N + 1) * aux_sym_6671.aux_sym_2902.aux_decl_357 c (aux_decl_176 C 3 ∘ I') y ∧
        aux_sym_6671.aux_sym_2902.aux_decl_357 c ((fun (p : _ × _) x => aux_sym_5344 C p.1 x * aux_sym_273 γ k (aux_sym_5344 C p.2) x) ∘ fun l => (i, I l)) y = aux_decl_176 C 3 i y ^ (c.N + 1) *
          (aux_sym_6671.aux_sym_2902.aux_decl_357 c (aux_decl_176 C 3 ∘ I) (aux_sym_192 D γ y) / D.aux_sym_9256 (aux_decl_38 γ) y ^ ((c.N + 1) * k + 1)) := fun γ o g y h =>
      ⟨(aux_eq_lem_1532 c (fun _ _ _ => mul_comm _ _) h).trans (aux_eq_lem_6319 c hc ce cn (F := aux_sym_5344 C ∘ I') h (o j) fun _ => (f₀ _).1.1),
        (aux_eq_lem_6319 c hc ce cn (F := fun l => aux_sym_273 γ k (aux_sym_5344 C (I l))) h (f₀ i).1.1 fun _ => o _).trans
          (congrArg _ (aux_eq_lem_2836 c hc ce cn (F := aux_sym_5344 C ∘ I) g h fun _ => (f₀ _).1.1))⟩
    obtain ⟨e1, e2⟩ := aux_sym_3055 α (fun i => (f₁ i).1.1) a x hx
    obtain ⟨aux_sym_7858, aux_sym_755⟩ := aux_sym_3055 β (fun i => (f₂ i).1.1) b x' hx'
    rw [e1, e2, aux_sym_7858, aux_sym_755, T x hx x' _ _ q₁, q.2.2.1, q.2.2.2, q₁.2.2.2] at E
    refine ⟨s, r, ⟨q, q'⟩, fun l => (T x hx x' _ _ q₁ l).trans (congrArg (· * _) (aux_sym_9247 q.1 q₁.1 (n x hx) (aux_sym_6258 cn b hx')
      ((map_ne_zero σ).2 z0) q' q₁' rfl (mul_left_cancel₀ ((map_ne_zero σ).2 (mul_ne_zero (mul_ne_zero hI hI') (pow_ne_zero
        (c.N + 1) (mul_ne_zero hi (div_ne_zero hj (pow_ne_zero k (aux_sym_6258 cn a hx))))))) ?_)))⟩
    generalize s₁ * σ (D.aux_sym_9256 (aux_decl_38 α) x) ^ k / D.aux_sym_9256 (aux_decl_38 β) x' ^ k = t at E ⊢
    change σ (aux_sym_6671.aux_sym_2902.aux_decl_357 c (aux_decl_176 C 3 ∘ I) (aux_sym_192 D α x) * aux_sym_6671.aux_sym_2902.aux_decl_357 c (aux_decl_176 C 3 ∘ I') x * (aux_decl_176 C 3 i x * aux_sym_273 α k (aux_sym_5344 C j) x) ^ (c.N + 1)) * _ =
      σ (aux_sym_6671.aux_sym_2902.aux_decl_357 c (aux_decl_176 C 3 ∘ I) (aux_sym_192 D α x) * aux_sym_6671.aux_sym_2902.aux_decl_357 c (aux_decl_176 C 3 ∘ I') x * (aux_decl_176 C 3 i x * aux_sym_273 α k (aux_sym_5344 C j) x) ^ (c.N + 1)) * _
    simp only [map_mul, map_pow, map_div₀, mul_pow] at E ⊢
    linear_combination E
  intro x x' m
  obtain ⟨s, r, ⟨q, q'⟩, t⟩ := aux_sym_10678 x x' m
  obtain ⟨I, hI⟩ := wz x (C.wf _ _ _ _ m.choose_spec.1).1
  have E := aux_lem_15327 (J x x' m k _ (Sum.elim (aux_sym_5344 C) fun i => aux_sym_273 α k (aux_sym_5344 C i)) (Sum.elim (aux_sym_5344 C) fun i => aux_sym_273 β k (aux_sym_5344 C i))
    (Sum.rec (fun i => ⟨f₀ i, f₀ i⟩) fun i => ⟨f₁ i, f₂ i⟩) fun y y' m =>
      let ⟨s, _, q, t⟩ := aux_sym_10678 y y' m; ⟨s, q.1.1, Sum.rec q.1.2.2.1 t⟩) (I := .inl ∘ I) hI (q.2.2.2 I)
  refine ⟨s, q.1, fun i => ⟨q.2.2.1 i, t i⟩, fun a => ?_⟩
  have e1 := E (Function.update (.inl ∘ a.1) a.2.1 (.inr a.2.2))
  simp only [Function.comp_update] at e1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w.1.ne'
  rw [aux_sym_6671.aux_sym_7103.aux_sym_1749, aux_sym_6671.aux_sym_7103.aux_sym_1749, show aux_sym_6671.aux_sym_2902.aux_decl_357 c (aux_sym_5344 C ∘ a.1) x' = r * σ (aux_sym_6671.aux_sym_2902.aux_decl_357 c (aux_sym_5344 C ∘ a.1) x) from q.2.2.2 _, show aux_sym_6671.aux_sym_2902.aux_decl_357 c (Function.update (aux_sym_5344 C ∘ a.1) a.2.1
    (aux_sym_273 β (k + 1) (aux_sym_5344 C a.2.2))) x' = r * σ (aux_sym_6671.aux_sym_2902.aux_decl_357 c (Function.update (aux_sym_5344 C ∘ a.1) a.2.1 (aux_sym_273 α (k + 1) (aux_sym_5344 C a.2.2))) x) from e1,
    map_mul, map_mul, map_pow, ← mul_assoc (s ^ _), mul_comm (s ^ _), ← q', Nat.add_sub_cancel]
  ring

end aux_sym_4729.aux_sym_7103.AuxStruct4
