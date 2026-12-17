module
public import Proofs.NumberField.NumberFieldPlaceMvpoly55
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_7037

abbrev AuxNs978 (ζ φ : Type) : Type :=
  (φ × Bool) × Bool ⊕ (φ × Bool) × Bool × ζ ⊕ (φ × Bool) ⊕ (φ × Bool) ⊕ Fin 3

abbrev AuxNs6056 (ι φ : Type) : Type := ι ⊕ φ ⊕ (φ × Bool) × Bool ⊕ Fin 2

namespace AuxNs978
variable {ζ φ : Type}

abbrev auxDef_9111 (f : φ × Bool) (s : Bool) : AuxNs978 ζ φ := .inl (f, s)
abbrev auxDef_1074 (f : φ × Bool) (s : Bool) (i : ζ) : AuxNs978 ζ φ := .inr (.inl (f, s, i))
abbrev auxDef_1588 (f : φ × Bool) : AuxNs978 ζ φ := .inr (.inr (.inl f))
abbrev auxDef_9681 (f : φ × Bool) : AuxNs978 ζ φ := .inr (.inr (.inr (.inl f)))
abbrev auxDef_10085 : AuxNs978 ζ φ := .inr (.inr (.inr (.inr 0)))
abbrev auxDef_9307 : AuxNs978 ζ φ := .inr (.inr (.inr (.inr 1)))
abbrev auxDef_1537 : AuxNs978 ζ φ := .inr (.inr (.inr (.inr 2)))

end AuxNs978

namespace AuxNs6056
variable {ι φ : Type}

abbrev auxDef_8768 (l : ι) : AuxNs6056 ι φ := .inl l
abbrev auxDef_2449 (f : φ) : AuxNs6056 ι φ := .inr (.inl f)
abbrev auxDef_9712 (f : φ × Bool) (s : Bool) : AuxNs6056 ι φ := .inr (.inr (.inl (f, s)))
abbrev auxDef_2769 : AuxNs6056 ι φ := .inr (.inr (.inr 0))
abbrev auxDef_3481 : AuxNs6056 ι φ := .inr (.inr (.inr 1))

end AuxNs6056

open AuxNs978 AuxNs6056

variable {ι ζ φ : Type} [Fintype φ]

def mvpolySumDef_6 (A : ℕ) : MvPolynomial (AuxNs978 ζ φ ⊕ AuxNs6056 ι φ) ℤ :=
  ∑ f : φ × Bool, X (.inl (auxDef_1588 f)) * X (.inl (auxDef_9111 f true)) ^ A * X (.inr (auxDef_2449 f.1))

abbrev auxDef_13645 (ζ φ : Type) : Type :=
  φ ⊕ (φ × Bool) × Bool ⊕ Bool ⊕ (φ × Bool) × Bool × ζ ⊕ Unit

def mvpolySumDef_16 (z : φ → ζ → ι) (β : φ → ι) (A : ℕ) :
    auxDef_13645 ζ φ → MvPolynomial (AuxNs978 ζ φ ⊕ AuxNs6056 ι φ) ℤ
  | .inl f => X (.inr (auxDef_2449 f)) * X (.inr (auxDef_8768 (β f))) - 1
  | .inr (.inl q) => X (.inl (auxDef_9111 q.1 q.2)) * X (.inr (auxDef_9712 q.1 q.2)) - 1
  | .inr (.inr (.inl false)) => X (.inl auxDef_9307) * X (.inr auxDef_2769) - 1
  | .inr (.inr (.inl true)) => X (.inr auxDef_3481) * mvpolySumDef_6 A - 1
  | .inr (.inr (.inr (.inl q))) => X (.inl (auxDef_1074 q.1 q.2.1 q.2.2)) -
      X (.inl (auxDef_9111 q.1 q.2.1)) * X (.inr (auxDef_8768 (z q.1.1 q.2.2)))
  | .inr (.inr (.inr (.inr _))) => X (.inl auxDef_9307) * mvpolySumDef_6 A - X (.inl auxDef_10085) *
      (∑ f : φ × Bool, X (.inl (auxDef_9681 f)) * X (.inl (auxDef_9111 f false)) ^ A *
        X (.inr (auxDef_2449 f.1)) + X (.inl auxDef_1537) * mvpolySumDef_6 A)

def mvpolyDef_144 (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι) (A : ℕ) :
    Set (MvPolynomial (AuxNs978 ζ φ ⊕ AuxNs6056 ι φ) ℤ) :=
  rename (fun l => Sum.inr (auxDef_8768 l)) '' S ∪ Set.range (mvpolySumDef_16 z β A)

theorem ideal_iff_of_mvpoly_lem {σ R : Type} [CommRing R] (T : Set (MvPolynomial σ ℤ)) (x : σ → R) :
    mvpolyIdealAevalDef_10 (Ideal.span T) x ↔ mvpolyAevalDef_105 T x := by
  refine ⟨fun h q hq => h q (Ideal.subset_span hq), fun h q hq => ?_⟩
  have hle : Ideal.span T ≤ RingHom.ker (aeval x : MvPolynomial σ ℤ →ₐ[ℤ] R).toRingHom :=
    Ideal.span_le.2 fun q hq => (RingHom.mem_ker).2 (h q hq)
  exact (RingHom.mem_ker).1 (hle hq)

theorem aeval_iff_of_mvpoly_lem_23 {R : Type} [CommRing R] {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {A : ℕ} (x : AuxNs978 ζ φ ⊕ AuxNs6056 ι φ → R) :
    mvpolyAevalDef_105 (mvpolyDef_144 S z β A) x ↔
      mvpolyAevalDef_105 S (fun l => x (.inr (auxDef_8768 l))) ∧ ∀ r, aeval x (mvpolySumDef_16 z β A r) = 0 := by
  refine ⟨fun h => ⟨fun q hq => ?_, fun r => h _ (Or.inr ⟨r, rfl⟩)⟩, ?_⟩
  · have := h _ (Or.inl ⟨q, hq, rfl⟩)
    rwa [aeval_rename] at this
  · rintro ⟨hS, hr⟩ _ (⟨q, hq, rfl⟩ | ⟨r, rfl⟩)
    · rw [aeval_rename]
      exact hS q hq
    · exact hr r

theorem of_number_field_mvpoly_lem_5 {F : Type} [Field F] [NumberField F] {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {A : ℕ} {t : ι → F} (hS : mvpolyAevalDef_105 S t) (hβ : ∀ f, t (β f) ≠ 0)
    {n : φ × Bool → Bool → 𝓞 F} {w : φ × Bool → Bool → ζ → 𝓞 F} {y c : φ × Bool → 𝓞 F}
    {U M μ : 𝓞 F} {Θ : F} (hn : ∀ f s, n f s ≠ 0)
    (hw : ∀ f s i, (w f s i : F) = n f s * t (z f.1 i))
    (hM : M ≠ 0) (hΘ : Θ = ∑ f, (y f : F) * n f true ^ A / t (β f.1)) (h_step_23845 : Θ ≠ 0)
    (hrel : (M : F) * Θ = U * (∑ f, (c f : F) * n f false ^ A / t (β f.1) + μ * Θ)) :
    mvpolyAevalDef_105 (mvpolyDef_144 S z β A)
      (Sum.elim (fun l : AuxNs978 ζ φ => ((Sum.elim (fun q => n q.1 q.2) <|
        Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]) l : F))
      (Sum.elim t <| Sum.elim (fun f => (t (β f))⁻¹) <|
        Sum.elim (fun q => ((n q.1 q.2 : F))⁻¹) ![(M : F)⁻¹, Θ⁻¹])) := by
  have aux_sym_1930 : ∀ f s, (n f s : F) ≠ 0 := fun f s => by exact_mod_cast hn f s
  have aux_sym_7333 : (M : F) ≠ 0 := by exact_mod_cast hM
  refine (aeval_iff_of_mvpoly_lem_23 _).2 ⟨hS, ?_⟩
  have hθ : aeval (Sum.elim (fun l : AuxNs978 ζ φ => ((Sum.elim (fun q => n q.1 q.2) <|
        Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]) l : F))
      (Sum.elim t <| Sum.elim (fun f => (t (β f))⁻¹) <|
        Sum.elim (fun q => ((n q.1 q.2 : F))⁻¹) ![(M : F)⁻¹, Θ⁻¹]))
      (mvpolySumDef_6 A : MvPolynomial (AuxNs978 ζ φ ⊕ AuxNs6056 ι φ) ℤ) = Θ := by
    simp [mvpolySumDef_6, hΘ, div_eq_mul_inv]
  rintro (f | q | (_ | _) | q | _) <;>
    simp only [mvpolySumDef_16, map_sub, map_add, map_mul, map_one, aeval_X, hθ]
  · simp [hβ]
  · simp [aux_sym_1930]
  · simp [aux_sym_7333]
  · simp [h_step_23845]
  · simp [hw]
  · rw [sub_eq_zero]
    simpa [map_sum, div_eq_mul_inv] using hrel

section degrees
variable {p : ℕ} {L K : Type} [Field K]

private theorem coeff_lem_32 (l : L) :
    (aux_sym_3790 p (fun _ : L => 2) K l).coeff 0 = X (⟨(l, 0), two_pos⟩ : aux_sym_384 fun _ : L => 2) := by
  simp [aux_sym_3790]
  rfl

private def auxDef_7583 (p : ℕ) (K : Type) [Field K] (l : L) : AuxStruct4 K fun _ : L => 2 :=
  (aux_sym_3790 p (fun _ : L => 2) K l).coeff 0 ^ p

private theorem aux_eq_lem_2330 [Fact p.Prime] {S : Type} [CommRing S] [Algebra K S] (x : aux_sym_3628 p L S)
    (l : L) : ev K _ x (auxDef_7583 p K l) = (x l).coeff 0 ^ p := by
  rw [auxDef_7583, map_pow, coeff_lem_32]
  exact congrArg (· ^ p) (aeval_X _ _)

private theorem aux_mem_lem_1315 [Fact p.Prime] (ω : L → ℝ) (l : L) :
    auxDef_7583 p K l ∈ submoduleDef_45 p (fun _ : L => 2) K ω (ω l) := by
  refine aux_sym_6919.2 fun a ha => ?_
  have aux_sym_6589 : a ∈ (X (⟨(l, 0), two_pos⟩ : aux_sym_384 fun _ : L => 2) ^ p : AuxStruct4 K fun _ : L => 2).support := by
    rwa [auxDef_7583, coeff_lem_32] at ha
  rw [support_X_pow] at aux_sym_6589
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finset.mem_singleton.1 aux_sym_6589]
  unfold aux_sym_377
  erw [Finsupp.weight_single]
  simp only [aux_sym_3308, nsmul_eq_mul]
  refine le_of_eq ?_
  field_simp
  ring

private theorem mem_of_prime_lem_80 [Fact p.Prime] {ω : L → ℝ} {s γ : ℝ} (h : ∀ l, ω l ≤ s)
    {Q : AuxStruct4 K fun _ : L => 2} (hQ : Q ∈ submoduleDef_85 p (fun _ : L => 2) K 1 γ) :
    Q ∈ submoduleDef_45 p (fun _ : L => 2) K ω (s * γ) := by
  refine aux_sym_6919.2 fun a ha => (aux_lem_31732 h a).trans_eq ?_
  rw [← aux_iff_lem_956.1 hQ a ha, aux_sym_377, aux_sym_377, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum,
    Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [nsmul_eq_mul, Pi.one_apply]; ring

private theorem aux_mem_lem_966 [Fact p.Prime] {ω : L → ℝ} {γ γ' : ℝ} {Q : AuxStruct4 K fun _ : L => 2}
    (hQ : Q ∈ submoduleDef_45 p (fun _ : L => 2) K ω γ) (h : γ ≤ γ') : Q ∈ submoduleDef_45 p (fun _ : L => 2) K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

end degrees

private def aux_sym_1404 (f : φ × Bool) (s : Bool) : Option ζ → AuxNs978 ζ φ :=
  fun o => o.elim (auxDef_9111 f s) (auxDef_1074 f s)

omit [Fintype φ] in
private theorem aux_injective_lem_282 (f : φ × Bool) (s : Bool) :
    Function.Injective (aux_sym_1404 (ζ := ζ) f s) := by
  rintro (_ | i) (_ | j) h <;> simp_all [aux_sym_1404]

private theorem coeff_ne_zero_of_witt_lem {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Nontrivial S]
    {a b : WittVector p S} (h : a * b = 1) : a.coeff 0 ≠ 0 := by
  intro h0
  have := congrArg (fun c : WittVector p S => c.coeff 0) h
  simp [WittVector.mul_coeff_zero, h0] at this

open aux_sym_1256 (aux_sym_7932) in
theorem ideal_of_mvpoly_lem [Finite ζ] (aux_sym_6476 : AuxNs210) {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {k : ℕ} (h_step_39156 : mvpolyIdealPrimeDef_2 (Ideal.span S) z β k) {k' : ℕ}
    {τ : AuxNs978 ζ φ → ℝ} {s γ : ℝ} (hk' : 2 * k + 3 ≤ k')
    (h_step_52148 : ∀ f, τ (auxDef_9111 f true) ≤ s ∧ ∀ i, τ (auxDef_1074 f true i) ≤ s)
    (h_step_17397 : ∀ f, τ auxDef_9307 + τ (auxDef_1588 f) + 2 * k * s ≤ γ) :
    mvpolyIdealPrimeDef_7 (Ideal.span (mvpolyDef_144 S z β (2 * k))) auxDef_10085 k' τ γ := by
  intro p _ hp x₀ hx₀
  classical
  have := Fintype.ofFinite ζ
  have aux_sym_8661 : auxDef_132 p (aux_sym_7932 p) 2 := (aux_sym_6476 p (aux_sym_7932 p) 2).2.2.2.2
  have h_step_19381 : wittDef_12 p (aux_sym_7932 p) 2 := (aux_sym_6476 p (aux_sym_7932 p) 2).2.2.2.1
  let aux_sym_2567 : WittVector p (aux_sym_7932 p) →+* aux_sym_7932 p := (frobenius (aux_sym_7932 p) p).comp WittVector.constantCoeff
  have hbw : ∀ a, aux_sym_2567 a = a.coeff 0 ^ p := fun a => by
    simp [aux_sym_2567, frobenius_def, WittVector.constantCoeff_apply]
  have hθ : ∀ x : aux_sym_3628 p (AuxNs978 ζ φ ⊕ AuxNs6056 ι φ) (aux_sym_7932 p), aeval x (mvpolySumDef_6 (2 * k)) =
      ∑ f : φ × Bool, x (.inl (auxDef_1588 f)) * x (.inl (auxDef_9111 f true)) ^ (2 * k) *
        x (.inr (auxDef_2449 f.1)) := fun x => by
    simp [mvpolySumDef_6]
  have h_step_46701 : ∀ x : aux_sym_3628 p (AuxNs978 ζ φ ⊕ AuxNs6056 ι φ) (aux_sym_7932 p),
      mvpolyIdealAevalDef_10 (Ideal.span (mvpolyDef_144 S z β (2 * k))) x →
      mvpolyIdealAevalDef_10 (Ideal.span S) (fun l => x (.inr (auxDef_8768 l))) ∧
      (∀ f s, x (.inl (auxDef_9111 f s)) * x (.inr (auxDef_9712 f s)) = 1) ∧
      (∀ f, x (.inr (auxDef_2449 f)) * x (.inr (auxDef_8768 (β f))) = 1) ∧
      (∀ f s i, x (.inl (auxDef_1074 f s i)) =
        x (.inl (auxDef_9111 f s)) * x (.inr (auxDef_8768 (z f.1 i)))) ∧
      x (.inl auxDef_9307) * x (.inr auxDef_2769) = 1 ∧
      x (.inr auxDef_3481) * aeval x (mvpolySumDef_6 (2 * k)) = 1 ∧
      x (.inl auxDef_9307) * aeval x (mvpolySumDef_6 (2 * k)) = x (.inl auxDef_10085) *
        (∑ f : φ × Bool, x (.inl (auxDef_9681 f)) * x (.inl (auxDef_9111 f false)) ^ (2 * k) *
          x (.inr (auxDef_2449 f.1)) + x (.inl auxDef_1537) * aeval x (mvpolySumDef_6 (2 * k))) := by
    intro x hx
    obtain ⟨hS, h⟩ := (aeval_iff_of_mvpoly_lem_23 x).1 ((ideal_iff_of_mvpoly_lem _ x).1 hx)
    refine ⟨(ideal_iff_of_mvpoly_lem _ _).2 hS, fun f s => ?_, fun f => ?_, fun f s i => ?_, ?_, ?_, ?_⟩
    · simpa [mvpolySumDef_16, sub_eq_zero] using h (.inr (.inl (f, s)))
    · simpa [mvpolySumDef_16, sub_eq_zero] using h (.inl f)
    · simpa [mvpolySumDef_16, sub_eq_zero] using h (.inr (.inr (.inr (.inl (f, s, i)))))
    · simpa [mvpolySumDef_16, sub_eq_zero] using h (.inr (.inr (.inl false)))
    · simpa [mvpolySumDef_16, sub_eq_zero] using h (.inr (.inr (.inl true)))
    · simpa [mvpolySumDef_16, sub_eq_zero] using h (.inr (.inr (.inr (.inr ()))))
  have hβ : ∀ x : aux_sym_3628 p (AuxNs978 ζ φ ⊕ AuxNs6056 ι φ) (aux_sym_7932 p),
      mvpolyIdealAevalDef_10 (Ideal.span (mvpolyDef_144 S z β (2 * k))) x →
      ∀ f, (x (.inr (auxDef_8768 (β f)))).coeff 0 ≠ 0 := fun x hx f =>
    coeff_ne_zero_of_witt_lem ((mul_comm _ _).trans ((h_step_46701 x hx).2.2.1 f))
  have hkp : k < p := by omega
  obtain ⟨R, h_step_51560, h_step_52994, h_step_45235⟩ := h_step_39156 p hkp _ (h_step_46701 x₀ hx₀).1 (hβ x₀ hx₀)
  choose R' h_step_27039 h_step_48106 h_step_21308 using fun f => aux_sym_8661 k (R f) two_pos (h_step_51560 f)
  let Q : φ × Bool → Bool → AuxStruct4 (aux_sym_7932 p) fun _ : AuxNs978 ζ φ => 2 :=
    fun f s => pull p (aux_sym_7932 p) 2 (aux_sym_1404 f s) (R' f.1)
  have h_step_18299 : ∀ x : aux_sym_3628 p (AuxNs978 ζ φ ⊕ AuxNs6056 ι φ) (aux_sym_7932 p),
      mvpolyIdealAevalDef_10 (Ideal.span (mvpolyDef_144 S z β (2 * k))) x → ∀ f s,
      ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (Q f s) =
        aux_sym_2567 (x (.inl (auxDef_9111 f s))) ^ (2 * k) * aux_sym_2567 (x (.inr (auxDef_2449 f.1))) *
          aux_sym_530 p z β R (fun l => x (.inr (auxDef_8768 l))) f.1 := by
    intro x hx f s
    obtain ⟨-, hden, h_step_29826, aux_sym_8200, -⟩ := h_step_46701 x hx
    have hb := congrArg aux_sym_2567 (h_step_29826 f.1)
    rw [map_mul, map_one] at hb
    have h1 := (h_step_19381 _ (aux_injective_lem_282 (ζ := ζ) f s)).2.2.1 (aux_sym_7932 p)
      (fun l => x (.inl l)) (R' f.1)
    have h2 := h_step_21308 f.1 (aux_sym_7932 p) ((fun l => x (.inl l)) ∘ aux_sym_1404 f s)
      (fun i => x (.inr (auxDef_8768 (z f.1 i)))) (coeff_ne_zero_of_witt_lem (hden f s)) (aux_sym_8200 f s)
    have h_step_36715 : ∀ c b t e : aux_sym_7932 p, b * t = 1 → c * e = c * b * (t * e) := fun c b t e h => by
      linear_combination (-(c * e)) * h
    change ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (pull p (aux_sym_7932 p) 2 (aux_sym_1404 f s) (R' f.1)) = _
    rw [h1, h2, aux_sym_530, show p ^ (2 - 1) = p by norm_num]
    simp only [hbw] at hb ⊢
    exact h_step_36715 _ _ _ _ hb
  obtain ⟨f₀⟩ : Nonempty φ := by
    by_contra hφ
    rw [not_nonempty_iff] at hφ
    have h := (h_step_46701 x₀ hx₀).2.2.2.2.2.1
    simp [hθ] at h
  have hsum : ∀ x : aux_sym_3628 p (AuxNs978 ζ φ ⊕ AuxNs6056 ι φ) (aux_sym_7932 p),
      mvpolyIdealAevalDef_10 (Ideal.span (mvpolyDef_144 S z β (2 * k))) x →
      ∀ (c : φ × Bool → AuxNs978 ζ φ) (s : Bool),
      ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (∑ f, auxDef_7583 p (aux_sym_7932 p) (c f) * Q f s) =
        (∑ f : φ × Bool, aux_sym_2567 (x (.inl (c f))) * aux_sym_2567 (x (.inl (auxDef_9111 f s))) ^ (2 * k) *
          aux_sym_2567 (x (.inr (auxDef_2449 f.1)))) *
          aux_sym_530 p z β R (fun l => x (.inr (auxDef_8768 l))) f₀ := by
    intro x hx c s
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_mul, aux_eq_lem_2330, ← hbw, h_step_18299 x hx f s,
      h_step_45235 _ (h_step_46701 x hx).1 (hβ x hx) f.1 f₀]
    ring
  have h_step_7079 : ∀ x : aux_sym_3628 p (AuxNs978 ζ φ ⊕ AuxNs6056 ι φ) (aux_sym_7932 p),
      aux_sym_2567 (aeval x (mvpolySumDef_6 (2 * k))) = ∑ f : φ × Bool, aux_sym_2567 (x (.inl (auxDef_1588 f))) *
        aux_sym_2567 (x (.inl (auxDef_9111 f true))) ^ (2 * k) * aux_sym_2567 (x (.inr (auxDef_2449 f.1))) := fun x => by
    rw [hθ]
    simp only [map_sum, map_mul, map_pow]
  have h_step_55097 : ∀ f, Q f true ∈ submoduleDef_45 p _ (aux_sym_7932 p) τ (s * ((2 * k : ℕ) : ℝ)) := fun f =>
    (h_step_19381 _ (aux_injective_lem_282 f true)).1 τ _ _ (mem_of_prime_lem_80 (fun o => by
      cases o with
      | none => exact (h_step_52148 f).1
      | some i => exact (h_step_52148 f).2 i) (h_step_27039 f.1))
  have h_step_2384 : ∀ f s, Q f s ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (1 * ((2 * k : ℕ) : ℝ)) := fun f s =>
    (h_step_19381 _ (aux_injective_lem_282 f s)).1 1 _ _ (mem_of_prime_lem_80 (fun _ => le_rfl) (h_step_27039 f.1))
  have h_step_4429 : (2 * k + 3 : ℝ) ≤ k' := by exact_mod_cast hk'
  have aux_sym_8921 : ∀ f s, auxDef_7583 p (aux_sym_7932 p) (auxDef_1588 f) * Q f s ∈
      submoduleDef_45 p _ (aux_sym_7932 p) 1 (1 + 1 * ((2 * k : ℕ) : ℝ)) := fun f s =>
    aux_sym_3570 (aux_mem_lem_1315 1 _) (h_step_2384 f s)
  refine ⟨auxDef_7583 p _ auxDef_9307 * ∑ f, auxDef_7583 p _ (auxDef_1588 f) * Q f true,
    ∑ f, auxDef_7583 p _ (auxDef_9681 f) * Q f false +
      auxDef_7583 p _ auxDef_1537 * ∑ f, auxDef_7583 p _ (auxDef_1588 f) * Q f true, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun f _ => aux_mem_lem_966 (aux_sym_3570 (aux_mem_lem_1315 τ _)
      (aux_sym_3570 (aux_mem_lem_1315 τ _) (h_step_55097 f))) ?_
    have := h_step_17397 f
    push_cast
    linarith
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun f _ => aux_mem_lem_966 (aux_sym_3570 (aux_mem_lem_1315 1 _) (aux_sym_8921 f true)) ?_
    push_cast
    simp only [Pi.one_apply]
    linarith
  · refine add_mem (Submodule.sum_mem _ fun f _ =>
      aux_mem_lem_966 (aux_sym_3570 (aux_mem_lem_1315 1 _) (h_step_2384 f false)) ?_) ?_
    · push_cast
      simp only [Pi.one_apply]
      linarith
    · rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun f _ =>
        aux_mem_lem_966 (aux_sym_3570 (aux_mem_lem_1315 1 _) (aux_sym_8921 f true)) ?_
      push_cast
      simp only [Pi.one_apply]
      linarith
  · obtain ⟨-, -, -, -, aux_sym_3024, hinv, -⟩ := h_step_46701 x₀ hx₀
    have hM := congrArg aux_sym_2567 aux_sym_3024
    have hΘ := congrArg aux_sym_2567 hinv
    rw [map_mul, map_one] at hM hΘ
    rw [h_step_7079] at hΘ
    rw [map_mul, aux_eq_lem_2330, ← hbw, hsum x₀ hx₀]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hM)
      (mul_ne_zero (right_ne_zero_of_mul_eq_one hΘ) (h_step_52994 f₀))
  · intro x hx
    have hrel := congrArg aux_sym_2567 (h_step_46701 x hx).2.2.2.2.2.2
    simp only [map_mul, map_add, map_sum, map_pow, h_step_7079] at hrel
    rw [map_mul, map_add, map_mul, aux_eq_lem_2330, aux_eq_lem_2330, ← hbw, ← hbw, ← hbw,
      hsum x hx, hsum x hx]
    linear_combination aux_sym_530 p z β R (fun l => x (.inr (auxDef_8768 l))) f₀ * hrel

section sizes
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

omit [Fintype φ]

private theorem aux_sym_6714 (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

private theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 0 0 0 0).2.2.1 i

private theorem aux_sym_413 : aux_sym_388 0 (1 : MvPolynomial σ ℤ) := by
  simpa using (aux_lem_31905 σ σ 0 0 0 0).2.2.2.1 1 (by norm_num)

private theorem aux_lem_27481 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) : aux_sym_388 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (aux_lem_31905 σ σ g g P (-Q)).2.2.2.2.2.1 hP ((aux_lem_31905 σ σ g g Q Q).2.2.2.2.1 hQ)

private theorem aux_lem_33424 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) : aux_sym_388 (g + 1) (P + Q) :=
  (aux_lem_31905 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem aux_lem_8754 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem mvpoly_lem_317 (a b c : σ) (A : ℕ) :
    aux_sym_388 (A + 2) (X a * X b ^ A * X c : MvPolynomial σ ℤ) := by
  have h := aux_lem_8754 (aux_lem_8754 (mvpoly_lem_226 a)
    ((aux_lem_31905 σ σ 1 1 (X b) (X b)).2.2.2.2.2.2.2.1 (mvpoly_lem_226 b) A)) (mvpoly_lem_226 c)
  exact aux_sym_6714 (by omega) h

private theorem sum_of_mvpoly_lem_2 {τ : Type} [Fintype τ] (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i, aux_sym_388 g (f i)) : aux_sym_388 (g + Fintype.card τ) (∑ i, f i) :=
  (aux_lem_31905 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f (fun i _ => hf i) |>.1

end sizes

theorem of_mvpoly_card_lem_14 {S : Set (MvPolynomial ι ℤ)} {z : φ → ζ → ι} {β : φ → ι}
    {A g g' : ℕ} (hS : mvpolyDef_104 g S) (hg : g ≤ g')
    (hA : A + Fintype.card (φ × Bool) + 6 ≤ g') : mvpolyDef_104 g' (mvpolyDef_144 S z β A) := by
  set c := Fintype.card (φ × Bool)
  have hθ : aux_sym_388 (A + 2 + c)
      (mvpolySumDef_6 A : MvPolynomial (AuxNs978 ζ φ ⊕ AuxNs6056 ι φ) ℤ) :=
    sum_of_mvpoly_lem_2 _ fun _ => mvpoly_lem_317 _ _ _ A
  have aux_sym_8200 : ∀ a b : AuxNs978 ζ φ ⊕ AuxNs6056 ι φ, aux_sym_388 2 (X a * X b : MvPolynomial _ ℤ) :=
    fun a b => aux_lem_8754 (mvpoly_lem_226 a) (mvpoly_lem_226 b)
  have hunit : ∀ a b : AuxNs978 ζ φ ⊕ AuxNs6056 ι φ,
      aux_sym_388 g' (X a * X b - 1 : MvPolynomial _ ℤ) := fun a b =>
    aux_sym_6714 (by omega) (aux_lem_27481 (aux_sym_8200 a b) (aux_sym_6714 (by omega) aux_sym_413))
  rintro _ (⟨q, hq, rfl⟩ | ⟨r, rfl⟩)
  · exact aux_sym_6714 hg ((aux_lem_31905 ι _ g g q q).2.2.2.2.2.2.2.2.2.1 (hS q hq) _)
  rcases r with f | q | (_ | _) | q | _
  · exact hunit _ _
  · exact hunit _ _
  · exact hunit _ _
  · exact aux_sym_6714 (by omega) (aux_lem_27481 (aux_lem_8754 (mvpoly_lem_226 _) hθ)
      (aux_sym_6714 (by omega) aux_sym_413))
  · exact aux_sym_6714 (by omega) (aux_lem_27481 (aux_sym_6714 (by omega) (mvpoly_lem_226 _))
      (aux_sym_8200 _ _))
  · have hsum : aux_sym_388 (A + 2 + c) (∑ f : φ × Bool, X (.inl (auxDef_9681 f)) *
        X (.inl (auxDef_9111 f false)) ^ A * X (.inr (auxDef_2449 f.1)) :
          MvPolynomial (AuxNs978 ζ φ ⊕ AuxNs6056 ι φ) ℤ) :=
      sum_of_mvpoly_lem_2 _ fun _ => mvpoly_lem_317 _ _ _ A
    have h_step_53620 : aux_sym_388 (1 + (A + 2 + c)) (X (.inl auxDef_1537) * mvpolySumDef_6 A :
        MvPolynomial (AuxNs978 ζ φ ⊕ AuxNs6056 ι φ) ℤ) := aux_lem_8754 (mvpoly_lem_226 _) hθ
    have aux_sym_7472 := aux_lem_33424 (aux_sym_6714 (show A + 2 + c ≤ 1 + (A + 2 + c) by omega) hsum) h_step_53620
    have hU := aux_lem_8754 (mvpoly_lem_226 (σ := AuxNs978 ζ φ ⊕ AuxNs6056 ι φ) (.inl auxDef_10085)) aux_sym_7472
    have hM : aux_sym_388 (1 + (A + 2 + c)) (X (.inl auxDef_9307) * mvpolySumDef_6 A :
        MvPolynomial (AuxNs978 ζ φ ⊕ AuxNs6056 ι φ) ℤ) := aux_lem_8754 (mvpoly_lem_226 _) hθ
    have h := aux_lem_27481 (aux_sym_6714 (show 1 + (A + 2 + c) ≤ 1 + (1 + (A + 2 + c) + 1) by omega)
      hM) hU
    simp only [mvpolySumDef_16]
    exact aux_sym_6714 (by omega) h

omit [Fintype φ] in
theorem card_lem_113 [Fintype ι] [Fintype ζ] [Fintype φ] :
    Fintype.card (AuxNs978 ζ φ) + Fintype.card (AuxNs6056 ι φ) =
      13 * Fintype.card φ + 4 * Fintype.card φ * Fintype.card ζ + Fintype.card ι + 5 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

end aux_sym_5167.aux_sym_3096.aux_sym_7037
