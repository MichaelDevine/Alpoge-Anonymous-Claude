module
public import Proofs.ArtinGalois.ArtinGaloisNs2960ArtinGaloisNs2150

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Polynomial IntermediateField

namespace ArtinGaloisNs1202

theorem artin_galois_iff_lem_636 {P K Φ : Type} [CommRing P] [Field K] (i : P →+* K) (θ : K) (W : P[X])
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

theorem inj_eq_lem_554 : Function.Injective (artinGaloisDef_46 (s := s)) := fun a b h =>
  IsFractionRing.injective (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) ((algebraMap (artinGaloisDef_1536 s) (artinGaloisDef_666 s)).injective (by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact congrArg Subtype.val h))

theorem mvpoly_poly_exists_lem_72 (y : artinGaloisDef_1112 s) (q : (mvpolyPolyDef_380 s)[X]) : ((aeval y q : artinGaloisDef_1112 s) : artinGaloisDef_666 s) = aeval (y : artinGaloisDef_666 s) q :=
  (aeval_algHom_apply (integralClosure (mvpolyPolyDef_380 s) (artinGaloisDef_666 s)).val y q).symm

theorem artin_galois_eq_lem_1164 (y : artinGaloisDef_1112 s) :
    minpoly (artinGaloisDef_1536 s) (y : artinGaloisDef_666 s) = (minpoly (mvpolyPolyDef_380 s) y).map (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s)) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' (artinGaloisDef_1536 s) y.2]
  exact congrArg _ (minpoly.algebraMap_eq Subtype.val_injective y)

theorem deriv_exists_lem_24 {y : artinGaloisDef_1112 s} {q : (mvpolyPolyDef_380 s)[X]} (h : aeval y q = 0) : minpoly (mvpolyPolyDef_380 s) y ∣ q := by
  refine (map_dvd_map _ (IsFractionRing.injective (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s))
    (minpoly.monic (integralClosure.isIntegral y))).1 ?_
  rw [← artin_galois_eq_lem_1164]
  exact minpoly.dvd _ _ (by rw [aeval_map_algebraMap, ← mvpoly_poly_exists_lem_72, h]; rfl)

theorem coeff_sum_eq_zero_of_nat_deg_lem_2 {y : artinGaloisDef_1112 s} {ν : mvpolyPolyDef_380 s}
    (h : ∃ e : (mvpolyPolyDef_380 s)[X], aeval y (minpoly (mvpolyPolyDef_380 s) y).derivative * aeval y e = artinGaloisDef_46 (ν ^ 2)) :
    ∃ e q : (mvpolyPolyDef_380 s)[X], q * minpoly (mvpolyPolyDef_380 s) y + e * (minpoly (mvpolyPolyDef_380 s) y).derivative = C (ν ^ 2) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨q, hq⟩ := deriv_exists_lem_24 (y := y) (q := C (ν ^ 2) - (minpoly (mvpolyPolyDef_380 s) y).derivative * e)
    (by rw [map_sub, map_mul, aeval_C, he, sub_self])
  exact ⟨e, q, by linear_combination -hq⟩

theorem polynomial_rings_ne_zero_lem_2 (hR : WittSubspaceNs704) (Θ : artinGaloisDef_1112 s) (e : (mvpolyPolyDef_380 s)[X]) (χ : artinGaloisDef_1112 s →+* ℂ) {c : ℂ}
    (hc : ((minpoly (mvpolyPolyDef_380 s) (aeval Θ e)).map (χ.comp artinGaloisDef_46)).IsRoot c) :
    ∃ ϑ, ((minpoly (mvpolyPolyDef_380 s) Θ).map (χ.comp artinGaloisDef_46)).IsRoot ϑ ∧ c = e.eval₂ (χ.comp artinGaloisDef_46) ϑ := by
  obtain ⟨w, hw, rfl⟩ := hR s ((minpoly (mvpolyPolyDef_380 s) (aeval Θ e)).map artinGaloisDef_46) χ c
    ((minpoly.monic (integralClosure.isIntegral _)).map _) (by rwa [Polynomial.map_map])
  rw [IsRoot, eval_map, ← aeval_def] at hw
  obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root' (K := artinGaloisDef_1536 s) (x := (w : artinGaloisDef_666 s))
    (Algebra.IsAlgebraic.isAlgebraic ((aeval Θ e : artinGaloisDef_1112 s) : artinGaloisDef_666 s))
    (by rw [artin_galois_eq_lem_1164, aeval_map_algebraMap, ← mvpoly_poly_exists_lem_72, hw]; rfl)
  obtain ⟨witt_fld, h_ne_zero_hyp_1552⟩ : ∃ witt_fld : artinGaloisDef_1112 s, (witt_fld : artinGaloisDef_666 s) = τ Θ :=
    ⟨⟨τ Θ, IsIntegral.map (τ.restrictScalars (mvpolyPolyDef_380 s)).toAlgHom Θ.2⟩, rfl⟩
  have conj : ∀ q : (mvpolyPolyDef_380 s)[X], ((aeval witt_fld q : artinGaloisDef_1112 s) : artinGaloisDef_666 s) = τ (aeval Θ q : artinGaloisDef_1112 s) := fun q => by
    rw [mvpoly_poly_exists_lem_72, mvpoly_poly_exists_lem_72, h_ne_zero_hyp_1552]
    exact aeval_algHom_apply (τ.restrictScalars (mvpolyPolyDef_380 s)) _ q
  have ev : ∀ q : (mvpolyPolyDef_380 s)[X], q.eval₂ (χ.comp artinGaloisDef_46) (χ witt_fld) = χ (aeval witt_fld q) := fun q => by
    rw [aeval_def, hom_eval₂]
  refine ⟨χ witt_fld, ?_, by rw [ev, Subtype.ext ((conj e).trans hτ)]⟩
  have : aeval witt_fld (minpoly (mvpolyPolyDef_380 s) Θ) = 0 := Subtype.ext (by rw [conj, minpoly.aeval]; exact map_zero τ)
  rw [IsRoot, eval_map, ev, this, map_zero]

theorem card_prod_mem_lem_54 (hH : IsMvpolyPolyLePred26) {X c : ℕ} (hX : 2 ≤ X) {ι : Type} (t : Finset ι) {y : ι → artinGaloisDef_1112 s}
    (h : ∀ i, PolynomialRingsNs56 X c (y i)) : PolynomialRingsNs56 X (t.card * c) (∏ i ∈ t, y i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact fun χ r _ _ => by simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact (hH s X _ _ _ _ hX).2.2.2.1 (h a) ih
end ArtinGaloisNs1202
open ArtinGaloisNs1202

def artinGaloisDef_700 (G : ℕ → ℕ) (b : ℕ) : ℕ :=
  let b₁ := b + 2 * (b * b + b) + b * (2 * (b * b + b))
  let b₂ := G b₁ + b₁
  (b + 1) * ((b + 1) * (b₂ + b * G b₂))

theorem artin_galois_prop_lem_262 (hH : IsMvpolyPolyLePred26) (hR : WittSubspaceNs704) (hC : IsCoeffTotDegLePred) (hM : IsFinrankNatDegExistsPred6) {G G' : ℕ → ℕ}
    (hG : IsPolyDerivNatDegExistsPred G) (hG' : ∀ b, artinGaloisDef_700 G b ≤ G' b) : IsCardNatDegLePred2 G' := by
  classical
  intro X b s Φ _ Θ f hX hs hΦ hΘ IsPolyCoeffNatDegLePred6 hf
  have hn := hG' b
  simp only [artinGaloisDef_700] at hn
  generalize G' b = n at hn ⊢
  have int : IsIntegral (artinGaloisDef_1536 s) (Θ : artinGaloisDef_666 s) := Algebra.IsIntegral.isIntegral _
  have fin := adjoin.finiteDimensional int
  have rk : Module.finrank (artinGaloisDef_1536 s) (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯ ≤ b := by
    rw [adjoin.finrank int, artin_galois_eq_lem_1164]
    exact natDegree_map_le.trans IsPolyCoeffNatDegLePred6
  have mono : ∀ {a a' : ℕ} {y : artinGaloisDef_1112 s}, PolynomialRingsNs56 X a y → a ≤ a' → PolynomialRingsNs56 X a' y := fun {a a' y} => (hH s X a a' y y hX).1
  have mul : ∀ {a a' : ℕ} {y y' : artinGaloisDef_1112 s}, PolynomialRingsNs56 X a y → PolynomialRingsNs56 X a' y' → PolynomialRingsNs56 X (a + a') (y * y') :=
    fun {a a' y y'} => (hH s X a a' y y' hX).2.2.2.1
  have h_step_hyp_44412 : ∀ {a : ℕ} {P : mvpolyPolyDef_380 s}, ConvexMeasurePermNs X a P → PolynomialRingsNs56 X a (artinGaloisDef_46 P) := fun {a P} => (hH s X a a 0 0 hX).2.2.2.2.1 P
  have matrix_linear_le_lem_2338 : ∀ {a : ℕ} {P : mvpolyPolyDef_380 s}, ConvexMeasurePermNs X a P → a ≤ n → ConvexMeasurePermNs X n P := fun h ha =>
    ⟨h.1.trans ha, h.2.trans (Nat.pow_le_pow_right (by omega) ha)⟩
  have poly_deriv_ne_zero_lem_10 : ∀ {a : ℕ} {q : (mvpolyPolyDef_380 s)[X]}, MatrixLinearNs2674 X a q → a ≤ n → MatrixLinearNs2674 X n q := fun h ha =>
    ⟨h.1.trans ha, fun k => matrix_linear_le_lem_2338 (h.2 k) ha⟩
  have base : ∀ P : mvpolyPolyDef_380 s, ((artinGaloisDef_46 P : artinGaloisDef_1112 s) : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯ := fun P =>
    (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯ P).2
  choose y z prodDef_40 matrixMatrixDef_208 hy hz z0 hyz using hf
  choose P z' h_step_hyp_9724 hP P0 hP' hz' using fun φ => (hM X b b s _ (z φ) (matrixMatrixDef_208 φ) hX rk (hz φ)).2.2.2
  generalize 2 * (b * b + b) = c at hn hP' hz'
  have prod : ∀ {a : ℕ} (t : Finset Φ) {Q : Φ → mvpolyPolyDef_380 s}, (∀ φ, PolynomialRingsNs56 X a (artinGaloisDef_46 (Q φ))) →
      PolynomialRingsNs56 X (b * a) (artinGaloisDef_46 (∏ φ ∈ t, Q φ)) := fun t Q h => by
    rw [map_prod]
    exact mono (card_prod_mem_lem_54 hH hX t h) (Nat.mul_le_mul_right _ ((Finset.card_le_univ t).trans hΦ))
  have hY := fun φ => mul (mul (hy φ) (hz' φ)) (prod (Finset.univ.erase φ) hP')
  have h_mem_hyp_3988 : ∀ φ, ((y φ * z' φ * artinGaloisDef_46 (∏ ψ ∈ Finset.univ.erase φ, P ψ) : artinGaloisDef_1112 s) : artinGaloisDef_666 s) ∈
    (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯ := fun φ => mul_mem (mul_mem (prodDef_40 φ) (h_step_hyp_9724 φ)) (base _)
  have h_prod_le_hyp_18 := mono (prod Finset.univ hP') (Nat.le_add_left _ (b + c))
  have l₁ : b ≤ b + c + b * c := by omega
  generalize b + c + b * c = b₁ at hn hY h_prod_le_hyp_18 l₁
  obtain ⟨ν, h_lt_hyp_206, νs, h_step_hyp_53882, hν⟩ := hG X b₁ s Θ hX (hs.trans l₁) (mono hΘ l₁) (IsPolyCoeffNatDegLePred6.trans l₁)
  choose el polynomial_rings_eq_lem_6994 h_le_hyp_4608 using fun φ => hν _ (h_mem_hyp_3988 φ) (hY φ)
  have hw : ∀ φ, PolynomialRingsNs56 X (G b₁ + b₁) (aeval Θ (el φ)) := fun φ => h_le_hyp_4608 φ ▸ mul (h_step_hyp_44412 νs) (hY φ)
  have matrix_linear_mem_lem_2754 : ∀ φ, ((aeval Θ (el φ) : artinGaloisDef_1112 s) : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯ := fun φ =>
    h_le_hyp_4608 φ ▸ mul_mem (base ν) (h_mem_hyp_3988 φ)
  have hdl : PolynomialRingsNs56 X (G b₁ + b₁) (artinGaloisDef_46 (ν * ∏ φ, P φ)) := by
    rw [map_mul]
    exact mul (h_step_hyp_44412 νs) h_prod_le_hyp_18
  have l₂ : b ≤ G b₁ + b₁ ∧ G b₁ ≤ G b₁ + b₁ := by omega
  generalize G b₁ + b₁ = b₂ at hn hw hdl l₂
  have submodule_eq_lem_196 := fun φ => hM X b₂ b s _ _ (matrix_linear_mem_lem_2754 φ) hX rk (hw φ)
  choose μ core_arithmetic_ne_zero_lem_264 μs h_step_hyp_30812 _ using fun φ => hG X b₂ s _ hX (hs.trans l₂.1) (hw φ) ((submodule_eq_lem_196 φ).2.1.trans l₂.1)
  have hδ : PolynomialRingsNs56 X (b₂ + b * G b₂) (artinGaloisDef_46 (ν * (∏ φ, P φ) * ∏ φ, μ φ)) := by
    rw [map_mul]
    exact mul hdl (prod _ fun φ => h_step_hyp_44412 (μs φ))
  have l₃ : b₂ ≤ b₂ + b * G b₂ := Nat.le_add_right _ _
  generalize b₂ + b * G b₂ = b₃ at hn hδ l₃
  have n₁ : b₃ + s * b₃ ≤ n := le_trans (by nlinarith [Nat.mul_le_mul_right b₃ hs, Nat.zero_le (b * (b * b₃))]) hn
  have n₂ : ∀ a ≤ b₃, (s + 1) * (b * a + b) ≤ n := fun a ha => le_trans (Nat.mul_le_mul (by omega)
    (by nlinarith [Nat.mul_le_mul_left b ha, l₂.1.trans l₃])) hn
  have h_prod_ne_zero_hyp_12 : ν * ∏ φ, P φ ≠ 0 := mul_ne_zero h_lt_hyp_206 (Finset.prod_ne_zero_iff.2 fun φ _ => P0 φ (z0 φ))
  have rel : ∀ φ, ((artinGaloisDef_46 (ν * ∏ φ, P φ) : artinGaloisDef_1112 s) : artinGaloisDef_666 s) * (f φ : artinGaloisDef_666 s) = (aeval Θ (el φ) : artinGaloisDef_1112 s) :=
    fun φ => by
      rw [← h_le_hyp_4608, ← Finset.mul_prod_erase _ P (Finset.mem_univ φ), map_mul, map_mul, hP]
      simp only [MulMemClass.coe_mul]
      rw [← hyz]
      ring
  have ev : ∀ e : (mvpolyPolyDef_380 s)[X], ((e.eval₂ (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯)
      (AdjoinSimple.gen (artinGaloisDef_1536 s) (Θ : artinGaloisDef_666 s)) : (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯) : artinGaloisDef_666 s) =
      (aeval Θ e : artinGaloisDef_1112 s) := fun e => by
    rw [mvpoly_poly_exists_lem_72]
    exact hom_eval₂ e _ (algebraMap (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯ (artinGaloisDef_666 s)) _
  obtain ⟨A, _, ι, c', x, inj, h₁, h₂, h₃⟩ := artin_galois_iff_lem_636 (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯)
    (AdjoinSimple.gen (artinGaloisDef_1536 s) (Θ : artinGaloisDef_666 s)) (minpoly (mvpolyPolyDef_380 s) Θ)
    (fun e => ⟨fun h => deriv_exists_lem_24 (Subtype.ext (by rw [← ev, h]; rfl)), fun ⟨q, hq⟩ => Subtype.ext (by
      rw [ev, hq, map_mul, minpoly.aeval, zero_mul]; rfl)⟩)
    (dl := ν * ∏ φ, P φ) (fun h => h_prod_ne_zero_hyp_12 (inj_eq_lem_554 (Subtype.ext ((congrArg Subtype.val h).trans
      (by rw [map_zero]; rfl))))) (el := el) (f := f) fun φ => Subtype.ext ((rel φ).trans (ev _).symm)
  refine ⟨{
    dl := ν * ∏ φ, P φ
    δ := ν * (∏ φ, P φ) * ∏ φ, μ φ
    el := el
    small := ⟨matrix_linear_le_lem_2338 (hC X _ s _ hX (mono hdl l₃)).2.2 n₁, matrix_linear_le_lem_2338 (hC X _ s _ hX hδ).2.2 n₁,
      poly_deriv_ne_zero_lem_10 (hM X b b s _ Θ (mem_adjoin_simple_self _ _) hX rk hΘ).1 (n₂ b (l₂.1.trans l₃)),
      fun φ => ⟨poly_deriv_ne_zero_lem_10 (polynomial_rings_eq_lem_6994 φ) (by omega), poly_deriv_ne_zero_lem_10 (submodule_eq_lem_196 φ).1 (n₂ b₂ l₃)⟩⟩
    ne := ⟨mul_ne_zero h_prod_ne_zero_hyp_12 (Finset.prod_ne_zero_iff.2 fun φ _ => core_arithmetic_ne_zero_lem_264 φ), dvd_mul_right _ _⟩
    rel := rel
    A := A
    ι := ι
    inj := inj
    T := fun i => c' (MvPolynomial.X i)
    x := x
    lift := ⟨fun i => h₁ _, h₂⟩
    spec := fun S _ T ϑ v a₁ a₂ a₃ => ⟨?_, fun φ => ?_, (h₃ S _ ϑ v a₁ a₂ a₃).imp fun ρ h =>
      ⟨fun i => (h.1 _).trans (MvPolynomial.aeval_X T i), h.2⟩⟩
    sep := fun χ hχ φ => ⟨?_, fun c hc => polynomial_rings_ne_zero_lem_2 hR Θ _ χ hc⟩ }⟩
  · obtain ⟨e, q, h⟩ := coeff_sum_eq_zero_of_nat_deg_lem_2 h_step_hyp_53882
    have := congrArg (eval₂ (MvPolynomial.aeval T).toRingHom ϑ) h
    rw [eval₂_add, eval₂_mul, eval₂_mul, a₂, mul_zero, zero_add, eval₂_C, map_pow] at this
    rw [map_mul] at a₁
    exact isUnit_of_mul_isUnit_right (this ▸ (isUnit_of_mul_isUnit_left a₁).pow 2)
  · obtain ⟨q, hq⟩ := deriv_exists_lem_24 (y := Θ) (q := (minpoly (mvpolyPolyDef_380 s) (aeval Θ (el φ))).comp (el φ))
      (by rw [aeval_comp, minpoly.aeval])
    rw [← eval₂_comp, hq, eval₂_mul, a₂, zero_mul]
  · obtain ⟨e, q, h⟩ := coeff_sum_eq_zero_of_nat_deg_lem_2 (h_step_hyp_30812 φ)
    have h0 : χ.comp artinGaloisDef_46 (μ φ ^ 2) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ (ne_zero_of_dvd_ne_zero hχ
        (map_dvd (χ.comp artinGaloisDef_46) ((Finset.dvd_prod_of_mem μ (Finset.mem_univ φ)).mul_left _)))
    have := congrArg (Polynomial.map (χ.comp artinGaloisDef_46)) h
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map] at this
    refine ⟨C (χ.comp artinGaloisDef_46 (μ φ ^ 2))⁻¹ * q.map (χ.comp artinGaloisDef_46), C (χ.comp artinGaloisDef_46 (μ φ ^ 2))⁻¹ * e.map (χ.comp artinGaloisDef_46), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, this, ← C_mul, inv_mul_cancel₀ h0, C_1]

theorem artin_galois_eq_lem_4970 : IsArtinGaloisEqPred1198 := by
  rintro _ hH _ _ _ hR hC hM ⟨G, hG⟩
  exact ⟨artinGaloisDef_700 (partialSups G), fun G' _ h =>
    artin_galois_prop_lem_262 hH hR hC hM (hG _ (partialSups G).monotone (le_partialSups G)) h⟩

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
