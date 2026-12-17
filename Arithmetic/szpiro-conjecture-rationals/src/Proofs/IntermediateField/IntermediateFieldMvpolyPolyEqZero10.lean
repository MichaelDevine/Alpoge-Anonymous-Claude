module
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open Polynomial IntermediateField

namespace IntermediateFieldMvpolyNs22

theorem aux_lem_25001 {P K Φ : Type} [CommRing P] [Field K] (i : P →+* K) (θ : K) (W : P[X])
    (hW : ∀ e : P[X], e.eval₂ i θ = 0 ↔ W ∣ e) {dl : P} (hdl : i dl ≠ 0) {el : Φ → P[X]} {f : Φ → K}
    (hf : ∀ φ, i dl * f φ = (el φ).eval₂ i θ) :
    ∃ (A : Type) (_ : CommRing A) (ι : A →+* K) (c : P →+* A) (x : Φ → A), Function.Injective ι ∧
      (∀ p, ι (c p) = i p) ∧ (∀ φ, ι (x φ) = f φ) ∧ ∀ (S : Type) [CommRing S] (i' : P →+* S) (θ' : S) (v : Φ → S),
        IsUnit (i' dl) → W.eval₂ i' θ' = 0 → (∀ φ, i' dl * v φ = (el φ).eval₂ i' θ') →
        ∃ ρ : A →+* S, (∀ p, ρ (c p) = i' p) ∧ ∀ φ, ρ (x φ) = v φ := by
  have key : ∀ (S : Type) [CommRing S] (i' : P →+* S) (θ' : S) (v : Φ → S), IsUnit (i' dl) → W.eval₂ i' θ' = 0 →
      (∀ φ, i' dl * v φ = (el φ).eval₂ i' θ') → ∃ ρ : Localization.Away (AdjoinRoot.of W dl) →+* S,
        (∀ e, ρ (algebraMap (AdjoinRoot W) _ (AdjoinRoot.mk W e)) = e.eval₂ i' θ') ∧
        ∀ φ, ρ (algebraMap (AdjoinRoot W) _ (AdjoinRoot.mk W (el φ)) *
          IsLocalization.Away.invSelf (AdjoinRoot.of W dl)) = v φ := by
    intro S _ i' θ' v h₁ h₂ h₃
    have hu : IsUnit (AdjoinRoot.lift i' θ' h₂ (AdjoinRoot.of W dl)) := by rwa [AdjoinRoot.lift_of]
    refine ⟨IsLocalization.Away.lift _ hu, fun e => by rw [IsLocalization.Away.lift_eq, AdjoinRoot.lift_mk], fun φ => ?_⟩
    have := congrArg (IsLocalization.Away.lift (S := Localization.Away (AdjoinRoot.of W dl)) _ hu)
      (IsLocalization.Away.mul_invSelf (AdjoinRoot.of W dl))
    rw [map_mul, map_one, IsLocalization.Away.lift_eq, AdjoinRoot.lift_of] at this
    rw [map_mul, IsLocalization.Away.lift_eq, AdjoinRoot.lift_mk, ← h₃, mul_right_comm, this, one_mul]
  obtain ⟨ι, h₁, h₂⟩ := key K i θ f hdl.isUnit ((hW W).2 dvd_rfl) hf
  refine ⟨_, inferInstance, ι, (algebraMap (AdjoinRoot W) _).comp (AdjoinRoot.of W), _,
    (injective_iff_map_eq_zero ι).2 fun z hz => ?_, fun p => (h₁ (C p)).trans (eval₂_C _ _), h₂,
    fun S _ i' θ' v a₁ a₂ a₃ => (key S i' θ' v a₁ a₂ a₃).imp fun ρ h => ⟨fun p => (h.1 (C p)).trans (eval₂_C _ _), h.2⟩⟩
  obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj (Submonoid.powers (AdjoinRoot.of W dl)) z
  obtain ⟨e, rfl⟩ := AdjoinRoot.mk_surjective a
  have h0 := congrArg ι h
  rw [map_mul, hz, zero_mul, h₁] at h0
  rw [AdjoinRoot.mk_eq_zero.2 ((hW e).1 h0.symm), map_zero] at h
  exact (IsLocalization.map_units _ m).mul_left_eq_zero.1 h

variable {s : ℕ}

theorem aux_injective_lem_388 : Function.Injective (ringHomDef (s := s)) := fun a b h =>
  IsFractionRing.injective (mvpolyDef_89 s) (localizationDef_13 s) ((algebraMap (localizationDef_13 s) (auxDef_5737 s)).injective (by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact congrArg Subtype.val h))

theorem aeval_eq_lem_38 (y : auxDef_9537 s) (q : (mvpolyDef_89 s)[X]) : ((aeval y q : auxDef_9537 s) : auxDef_5737 s) = aeval (y : auxDef_5737 s) q :=
  (aeval_algHom_apply (integralClosure (mvpolyDef_89 s) (auxDef_5737 s)).val y q).symm

theorem alg_hom_eq_lem_46 (y : auxDef_9537 s) :
    minpoly (localizationDef_13 s) (y : auxDef_5737 s) = (minpoly (mvpolyDef_89 s) y).map (algebraMap (mvpolyDef_89 s) (localizationDef_13 s)) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' (localizationDef_13 s) y.2]
  exact congrArg _ (minpoly.algebraMap_eq Subtype.val_injective y)

theorem of_aeval_lem_13 {y : auxDef_9537 s} {q : (mvpolyDef_89 s)[X]} (h : aeval y q = 0) : minpoly (mvpolyDef_89 s) y ∣ q := by
  refine (map_dvd_map _ (IsFractionRing.injective (mvpolyDef_89 s) (localizationDef_13 s))
    (minpoly.monic (integralClosure.isIntegral y))).1 ?_
  rw [← alg_hom_eq_lem_46]
  exact minpoly.dvd _ _ (by rw [aeval_map_algebraMap, ← aeval_eq_lem_38, h]; rfl)

theorem aux_sym_7186 {y : auxDef_9537 s} {ν : mvpolyDef_89 s}
    (h : ∃ e : (mvpolyDef_89 s)[X], aeval y (minpoly (mvpolyDef_89 s) y).derivative * aeval y e = ringHomDef (ν ^ 2)) :
    ∃ e q : (mvpolyDef_89 s)[X], q * minpoly (mvpolyDef_89 s) y + e * (minpoly (mvpolyDef_89 s) y).derivative = C (ν ^ 2) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨q, hq⟩ := of_aeval_lem_13 (y := y) (q := C (ν ^ 2) - (minpoly (mvpolyDef_89 s) y).derivative * e)
    (by rw [map_sub, map_mul, aeval_C, he, sub_self])
  exact ⟨e, q, by linear_combination -hq⟩

theorem aux_lem_159 (hR : AuxNs4139) (Θ : auxDef_9537 s) (e : (mvpolyDef_89 s)[X]) (χ : auxDef_9537 s →+* ℂ) {c : ℂ}
    (hc : ((minpoly (mvpolyDef_89 s) (aeval Θ e)).map (χ.comp ringHomDef)).IsRoot c) :
    ∃ ϑ, ((minpoly (mvpolyDef_89 s) Θ).map (χ.comp ringHomDef)).IsRoot ϑ ∧ c = e.eval₂ (χ.comp ringHomDef) ϑ := by
  obtain ⟨w, hw, rfl⟩ := hR s ((minpoly (mvpolyDef_89 s) (aeval Θ e)).map ringHomDef) χ c
    ((minpoly.monic (integralClosure.isIntegral _)).map _) (by rwa [Polynomial.map_map])
  rw [IsRoot, eval_map, ← aeval_def] at hw
  obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root' (K := localizationDef_13 s) (x := (w : auxDef_5737 s))
    (Algebra.IsAlgebraic.isAlgebraic ((aeval Θ e : auxDef_9537 s) : auxDef_5737 s))
    (by rw [alg_hom_eq_lem_46, aeval_map_algebraMap, ← aeval_eq_lem_38, hw]; rfl)
  obtain ⟨aux_sym_2771, h_step_42604⟩ : ∃ aux_sym_2771 : auxDef_9537 s, (aux_sym_2771 : auxDef_5737 s) = τ Θ :=
    ⟨⟨τ Θ, IsIntegral.map (τ.restrictScalars (mvpolyDef_89 s)).toAlgHom Θ.2⟩, rfl⟩
  have conj : ∀ q : (mvpolyDef_89 s)[X], ((aeval aux_sym_2771 q : auxDef_9537 s) : auxDef_5737 s) = τ (aeval Θ q : auxDef_9537 s) := fun q => by
    rw [aeval_eq_lem_38, aeval_eq_lem_38, h_step_42604]
    exact aeval_algHom_apply (τ.restrictScalars (mvpolyDef_89 s)) _ q
  have ev : ∀ q : (mvpolyDef_89 s)[X], q.eval₂ (χ.comp ringHomDef) (χ aux_sym_2771) = χ (aeval aux_sym_2771 q) := fun q => by
    rw [aeval_def, hom_eval₂]
  refine ⟨χ aux_sym_2771, ?_, by rw [ev, Subtype.ext ((conj e).trans hτ)]⟩
  have : aeval aux_sym_2771 (minpoly (mvpolyDef_89 s) Θ) = 0 := Subtype.ext (by rw [conj, minpoly.aeval]; exact map_zero τ)
  rw [IsRoot, eval_map, ev, this, map_zero]

theorem card_prod_mem_of_finset_lem_10 (hH : auxDef_4380) {X c : ℕ} (hX : 2 ≤ X) {ι : Type} (t : Finset ι) {y : ι → auxDef_9537 s}
    (h : ∀ i, AuxNs211 X c (y i)) : AuxNs211 X (t.card * c) (∏ i ∈ t, y i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact fun χ r _ _ => by simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact (hH s X _ _ _ _ hX).2.2.2.1 (h a) ih
end IntermediateFieldMvpolyNs22
open IntermediateFieldMvpolyNs22

def auxDef_6040 (G : ℕ → ℕ) (b : ℕ) : ℕ :=
  let b₁ := b + 2 * (b * b + b) + b * (2 * (b * b + b))
  let b₂ := G b₁ + b₁
  (b + 1) * ((b + 1) * (b₂ + b * G b₂))

theorem aux_lem_2920 (hH : auxDef_4380) (hR : AuxNs4139) (hC : mvpolyCoeffDef_16) (hM : polyTraceFinrankDef) {G G' : ℕ → ℕ}
    (hG : polyAevalDef_3 G) (hG' : ∀ b, auxDef_6040 G b ≤ G' b) : polyCardDef_4 G' := by
  classical
  intro X b s Φ _ Θ f hX hs hΦ hΘ aux_sym_8921 hf
  have hn := hG' b
  simp only [auxDef_6040] at hn
  generalize G' b = n at hn ⊢
  have int : IsIntegral (localizationDef_13 s) (Θ : auxDef_5737 s) := Algebra.IsIntegral.isIntegral _
  have fin := adjoin.finiteDimensional int
  have rk : Module.finrank (localizationDef_13 s) (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯ ≤ b := by
    rw [adjoin.finrank int, alg_hom_eq_lem_46]
    exact natDegree_map_le.trans aux_sym_8921
  have mono : ∀ {a a' : ℕ} {y : auxDef_9537 s}, AuxNs211 X a y → a ≤ a' → AuxNs211 X a' y := fun {a a' y} => (hH s X a a' y y hX).1
  have mul : ∀ {a a' : ℕ} {y y' : auxDef_9537 s}, AuxNs211 X a y → AuxNs211 X a' y' → AuxNs211 X (a + a') (y * y') :=
    fun {a a' y y'} => (hH s X a a' y y' hX).2.2.2.1
  have h_step_39229 : ∀ {a : ℕ} {P : mvpolyDef_89 s}, aux_sym_270 X a P → AuxNs211 X a (ringHomDef P) := fun {a P} => (hH s X a a 0 0 hX).2.2.2.2.1 P
  have aux_sym_10448 : ∀ {a : ℕ} {P : mvpolyDef_89 s}, aux_sym_270 X a P → a ≤ n → aux_sym_270 X n P := fun h ha =>
    ⟨h.1.trans ha, h.2.trans (Nat.pow_le_pow_right (by omega) ha)⟩
  have aux_sym_5299 : ∀ {a : ℕ} {q : (mvpolyDef_89 s)[X]}, AuxNs6277 X a q → a ≤ n → AuxNs6277 X n q := fun h ha =>
    ⟨h.1.trans ha, fun k => aux_sym_10448 (h.2 k) ha⟩
  have base : ∀ P : mvpolyDef_89 s, ((ringHomDef P : auxDef_9537 s) : auxDef_5737 s) ∈ (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯ := fun P =>
    (algebraMap (mvpolyDef_89 s) (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯ P).2
  choose y z aux_sym_3184 aux_sym_7081 hy hz z0 hyz using hf
  choose P z' h_step_8552 hP P0 hP' hz' using fun φ => (hM X b b s _ (z φ) (aux_sym_7081 φ) hX rk (hz φ)).2.2.2
  generalize 2 * (b * b + b) = c at hn hP' hz'
  have prod : ∀ {a : ℕ} (t : Finset Φ) {Q : Φ → mvpolyDef_89 s}, (∀ φ, AuxNs211 X a (ringHomDef (Q φ))) →
      AuxNs211 X (b * a) (ringHomDef (∏ φ ∈ t, Q φ)) := fun t Q h => by
    rw [map_prod]
    exact mono (card_prod_mem_of_finset_lem_10 hH hX t h) (Nat.mul_le_mul_right _ ((Finset.card_le_univ t).trans hΦ))
  have hY := fun φ => mul (mul (hy φ) (hz' φ)) (prod (Finset.univ.erase φ) hP')
  have h_step_51329 : ∀ φ, ((y φ * z' φ * ringHomDef (∏ ψ ∈ Finset.univ.erase φ, P ψ) : auxDef_9537 s) : auxDef_5737 s) ∈
    (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯ := fun φ => mul_mem (mul_mem (aux_sym_3184 φ) (h_step_8552 φ)) (base _)
  have h_step_50477 := mono (prod Finset.univ hP') (Nat.le_add_left _ (b + c))
  have l₁ : b ≤ b + c + b * c := by omega
  generalize b + c + b * c = b₁ at hn hY h_step_50477 l₁
  obtain ⟨ν, h_step_5294, νs, h_step_47696, hν⟩ := hG X b₁ s Θ hX (hs.trans l₁) (mono hΘ l₁) (aux_sym_8921.trans l₁)
  choose el aux_lem_31456 h_step_16731 using fun φ => hν _ (h_step_51329 φ) (hY φ)
  have hw : ∀ φ, AuxNs211 X (G b₁ + b₁) (aeval Θ (el φ)) := fun φ => h_step_16731 φ ▸ mul (h_step_39229 νs) (hY φ)
  have aux_sym_10673 : ∀ φ, ((aeval Θ (el φ) : auxDef_9537 s) : auxDef_5737 s) ∈ (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯ := fun φ =>
    h_step_16731 φ ▸ mul_mem (base ν) (h_step_51329 φ)
  have hdl : AuxNs211 X (G b₁ + b₁) (ringHomDef (ν * ∏ φ, P φ)) := by
    rw [map_mul]
    exact mul (h_step_39229 νs) h_step_50477
  have l₂ : b ≤ G b₁ + b₁ ∧ G b₁ ≤ G b₁ + b₁ := by omega
  generalize G b₁ + b₁ = b₂ at hn hw hdl l₂
  have aux_sym_4542 := fun φ => hM X b₂ b s _ _ (aux_sym_10673 φ) hX rk (hw φ)
  choose μ aux_sym_3731 μs h_step_27198 _ using fun φ => hG X b₂ s _ hX (hs.trans l₂.1) (hw φ) ((aux_sym_4542 φ).2.1.trans l₂.1)
  have hδ : AuxNs211 X (b₂ + b * G b₂) (ringHomDef (ν * (∏ φ, P φ) * ∏ φ, μ φ)) := by
    rw [map_mul]
    exact mul hdl (prod _ fun φ => h_step_39229 (μs φ))
  have l₃ : b₂ ≤ b₂ + b * G b₂ := Nat.le_add_right _ _
  generalize b₂ + b * G b₂ = b₃ at hn hδ l₃
  have n₁ : b₃ + s * b₃ ≤ n := le_trans (by nlinarith [Nat.mul_le_mul_right b₃ hs, Nat.zero_le (b * (b * b₃))]) hn
  have n₂ : ∀ a ≤ b₃, (s + 1) * (b * a + b) ≤ n := fun a ha => le_trans (Nat.mul_le_mul (by omega)
    (by nlinarith [Nat.mul_le_mul_left b ha, l₂.1.trans l₃])) hn
  have h_step_42993 : ν * ∏ φ, P φ ≠ 0 := mul_ne_zero h_step_5294 (Finset.prod_ne_zero_iff.2 fun φ _ => P0 φ (z0 φ))
  have rel : ∀ φ, ((ringHomDef (ν * ∏ φ, P φ) : auxDef_9537 s) : auxDef_5737 s) * (f φ : auxDef_5737 s) = (aeval Θ (el φ) : auxDef_9537 s) :=
    fun φ => by
      rw [← h_step_16731, ← Finset.mul_prod_erase _ P (Finset.mem_univ φ), map_mul, map_mul, hP]
      simp only [MulMemClass.coe_mul]
      rw [← hyz]
      ring
  have ev : ∀ e : (mvpolyDef_89 s)[X], ((e.eval₂ (algebraMap (mvpolyDef_89 s) (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯)
      (AdjoinSimple.gen (localizationDef_13 s) (Θ : auxDef_5737 s)) : (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯) : auxDef_5737 s) =
      (aeval Θ e : auxDef_9537 s) := fun e => by
    rw [aeval_eq_lem_38]
    exact hom_eval₂ e _ (algebraMap (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯ (auxDef_5737 s)) _
  obtain ⟨A, _, ι, c', x, inj, h₁, h₂, h₃⟩ := aux_lem_25001 (algebraMap (mvpolyDef_89 s) (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯)
    (AdjoinSimple.gen (localizationDef_13 s) (Θ : auxDef_5737 s)) (minpoly (mvpolyDef_89 s) Θ)
    (fun e => ⟨fun h => of_aeval_lem_13 (Subtype.ext (by rw [← ev, h]; rfl)), fun ⟨q, hq⟩ => Subtype.ext (by
      rw [ev, hq, map_mul, minpoly.aeval, zero_mul]; rfl)⟩)
    (dl := ν * ∏ φ, P φ) (fun h => h_step_42993 (aux_injective_lem_388 (Subtype.ext ((congrArg Subtype.val h).trans
      (by rw [map_zero]; rfl))))) (el := el) (f := f) fun φ => Subtype.ext ((rel φ).trans (ev _).symm)
  refine ⟨{
    dl := ν * ∏ φ, P φ
    δ := ν * (∏ φ, P φ) * ∏ φ, μ φ
    el := el
    small := ⟨aux_sym_10448 (hC X _ s _ hX (mono hdl l₃)).2.2 n₁, aux_sym_10448 (hC X _ s _ hX hδ).2.2 n₁,
      aux_sym_5299 (hM X b b s _ Θ (mem_adjoin_simple_self _ _) hX rk hΘ).1 (n₂ b (l₂.1.trans l₃)),
      fun φ => ⟨aux_sym_5299 (aux_lem_31456 φ) (by omega), aux_sym_5299 (aux_sym_4542 φ).1 (n₂ b₂ l₃)⟩⟩
    ne := ⟨mul_ne_zero h_step_42993 (Finset.prod_ne_zero_iff.2 fun φ _ => aux_sym_3731 φ), dvd_mul_right _ _⟩
    rel := rel
    A := A
    ι := ι
    inj := inj
    T := fun i => c' (MvPolynomial.X i)
    x := x
    lift := ⟨fun i => h₁ _, h₂⟩
    spec := fun S _ T ϑ v a₁ a₂ a₃ => ⟨?_, fun φ => ?_, (h₃ S _ ϑ v a₁ a₂ a₃).imp fun ρ h =>
      ⟨fun i => (h.1 _).trans (MvPolynomial.aeval_X T i), h.2⟩⟩
    sep := fun χ hχ φ => ⟨?_, fun c hc => aux_lem_159 hR Θ _ χ hc⟩ }⟩
  · obtain ⟨e, q, h⟩ := aux_sym_7186 h_step_47696
    have := congrArg (eval₂ (MvPolynomial.aeval T).toRingHom ϑ) h
    rw [eval₂_add, eval₂_mul, eval₂_mul, a₂, mul_zero, zero_add, eval₂_C, map_pow] at this
    rw [map_mul] at a₁
    exact isUnit_of_mul_isUnit_right (this ▸ (isUnit_of_mul_isUnit_left a₁).pow 2)
  · obtain ⟨q, hq⟩ := of_aeval_lem_13 (y := Θ) (q := (minpoly (mvpolyDef_89 s) (aeval Θ (el φ))).comp (el φ))
      (by rw [aeval_comp, minpoly.aeval])
    rw [← eval₂_comp, hq, eval₂_mul, a₂, zero_mul]
  · obtain ⟨e, q, h⟩ := aux_sym_7186 (h_step_27198 φ)
    have h0 : χ.comp ringHomDef (μ φ ^ 2) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ (ne_zero_of_dvd_ne_zero hχ
        (map_dvd (χ.comp ringHomDef) ((Finset.dvd_prod_of_mem μ (Finset.mem_univ φ)).mul_left _)))
    have := congrArg (Polynomial.map (χ.comp ringHomDef)) h
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map] at this
    refine ⟨C (χ.comp ringHomDef (μ φ ^ 2))⁻¹ * q.map (χ.comp ringHomDef), C (χ.comp ringHomDef (μ φ ^ 2))⁻¹ * e.map (χ.comp ringHomDef), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, this, ← C_mul, inv_mul_cancel₀ h0, C_1]

theorem aux_lem_16070 : auxDef_7756 := by
  rintro _ hH _ _ _ hR hC hM ⟨G, hG⟩
  exact ⟨auxDef_6040 (partialSups G), fun G' _ h =>
    aux_lem_2920 hH hR hC hM (hG _ (partialSups G).monotone (le_partialSups G)) h⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472
