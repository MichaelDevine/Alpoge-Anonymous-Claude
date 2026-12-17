module
public import Proofs.NumberField.NumberFieldMvpolyMatrix37
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6565
open MvPolynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Module Fintype Matrix

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem of_mvpoly_poly_lem_7 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : AuxNs4315 g q) : AuxNs4315 g' q :=
  ⟨hq.1.trans h, fun k => aux_sym_6714 h (hq.2 k)⟩

theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F}
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, aux_sym_6714 h hb, hz⟩

theorem aux_lem_20419 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {t : σ → A}
    (ht : aux_sym_6190 e t) : aux_sym_6190 e (f ∘ t) := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  refine ⟨H, h0, hb, ?_⟩
  have : aeval (f ∘ t) H = f (aeval t H) := by
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  rw [this, hz, map_zero]

theorem of_mvpoly_ideal_lem_22 {σ : Type} {g g' : ℕ} (h : g ≤ g') {I : Ideal (MvPolynomial σ ℤ)}
    (hI : AuxNs2876.AuxNs5196 g I) : AuxNs2876.AuxNs5196 g' I := by
  obtain ⟨f, hf, h_step_26873⟩ := hI
  refine ⟨fun j => if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < g
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, aux_sym_6714 h (hf _).2⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [aux_sym_388]⟩
  · obtain ⟨a, ha⟩ := h_step_26873 F hF
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
    have hle : Ideal.span (Set.range f) ≤ Ideal.span (Set.range fun j : Fin g' =>
        if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0) := by
      refine Ideal.span_mono ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨j, j.2.trans_le h⟩, ?_⟩
      simp [j.2]
    refine ⟨a, ?_⟩
    have : Nat.factorial g' ^ a • F = ((q ^ a : ℕ) : MvPolynomial σ ℤ) * (Nat.factorial g ^ a • F) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, hq, mul_pow]
      push_cast
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hle ha)

variable {𝒞 : Cone} {g : ℕ} {𝓗 : aux_sym_3661 𝒞 g}

theorem aux_lem_20031 {s s' : ℕ} (h : s ≤ s') (hS : 𝓗.AuxNs302 s) : 𝓗.AuxNs302 s' where
  aux_sym_9480 := hS.aux_sym_9480.trans h
  aux_sym_4531 := ⟨fun f => aux_sym_6714 h (hS.aux_sym_4531.1 f), fun E => aux_sym_6714 h (hS.aux_sym_4531.2.1 E),
    fun a e e' c => aux_sym_6714 h (hS.aux_sym_4531.2.2.1 a e e' c), fun α => aux_sym_6714 h (hS.aux_sym_4531.2.2.2 α)⟩
  generated := of_mvpoly_ideal_lem_22 h hS.generated
  integral := fun y =>
    let ⟨q, hq, hb, hI⟩ := hS.integral y
    ⟨q, hq, of_mvpoly_poly_lem_7 h hb, hI⟩

theorem aux_lem_1095 {b s s' : ℕ} (h : s ≤ s') (hC : 𝓗.AuxNs4590 b s) : 𝓗.AuxNs4590 b s' :=
  fun p _ hp => hC p (h.trans_lt hp)

theorem aux_lem_6294 {s s' : ℕ} (h : s ≤ s') {E : AuxNs1828} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {aux_sym_1508 : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hG : AuxNs4317 s E w a₀ T aux_sym_1508 x v) : AuxNs4317 s' E w a₀ T aux_sym_1508 x v where
  aux_sym_425 := ⟨hG.aux_sym_425.1.trans h, hG.aux_sym_425.2.1.trans h, fun l => aux_lem_7501 h (hG.aux_sym_425.2.2 l)⟩
  one := hG.one
  free := hG.free
  dual := hG.dual
  aux_sym_3745 := hG.aux_sym_3745

theorem aux_lem_9164 {τ τ' K F : Type} [CommRing K] [CommRing F] (f : τ' → τ) {w : τ → K} {w' : τ → F}
    (h : AuxNs3351 w w') : AuxNs3351 (w ∘ f) (w' ∘ f) := fun P hP => by
  have := h (rename f P) (by rw [aeval_rename]; exact hP)
  rwa [aeval_rename] at this

theorem of_derivation_lem_111 {s : ℕ} {E : AuxNs1828} [DecidableEq E.τ] {θ η F : Type} [Fintype θ] [Fintype η] [Field F]
    {w : θ ⊕ η → E.K} {a₀ : θ} {T : E.τ → θ} {aux_sym_1508 : E.τ → Derivation ℚ E.K E.K} {x : θ ⊕ η → F}
    {v : E.τ → θ ⊕ η → F} (hG : AuxNs4317 s E w (.inl a₀) (.inl ∘ T) aux_sym_1508 x v) :
    AuxNs4317 s E (w ∘ .inl) a₀ T aux_sym_1508 (x ∘ .inl) (fun t => v t ∘ .inl) where
  aux_sym_425 := ⟨hG.aux_sym_425.1, le_trans (by rw [Fintype.card_sum]; exact Nat.le_add_right _ _) hG.aux_sym_425.2.1,
    fun l => hG.aux_sym_425.2.2 (.inl l)⟩
  one := hG.one
  free := hG.free
  dual := hG.dual
  aux_sym_3745 := by
    have := aux_lem_9164 (Sum.map Sum.inl (Prod.map id Sum.inl)) hG.aux_sym_3745
    convert this using 1 <;> funext q <;> rcases q with q | q <;> rfl

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6565
