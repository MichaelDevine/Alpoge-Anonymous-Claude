import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace MatrixLinearNs660

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem val_eq_lem {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (h1 : x ∈ O)
    (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  have a1 := (O.valuation_le_one_iff x).2 h1
  have a2 := (O.valuation_le_one_iff _).2 h2
  have hm : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  refine le_antisymm a1 ?_
  calc (1 : O.ValueGroup) = O.valuation x * O.valuation x⁻¹ := hm.symm
    _ ≤ O.valuation x := mul_le_of_le_one_right' a2

theorem val_eq_of_ideal_prime_lem {Y : ArtinGaloisNs80 L K} {b : Fin (Y.M + 1)} {IsMvpolyPolyIdealExistsPred44 : ValuationSubring K}
    {c1 : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)} (h_step_hyp_37896 : (IsMvpolyPolyIdealExistsPred44 : Set K) = Y.localRing b c1)
    {α : Y.artin_galois_eq_lem_7100 b} (hα : α ∉ c1.asIdeal) : IsMvpolyPolyIdealExistsPred44.valuation (α : K) = 1 := by
  refine val_eq_lem (zmod_exists_lem_38 hα) ?_ ?_
  · rw [← SetLike.mem_coe, h_step_hyp_37896]; exact ideal_prime_mem_lem_18 c1 α.2
  · rw [← SetLike.mem_coe, h_step_hyp_37896]; exact artin_galois_mem_of_ideal_prime_lem_4 hα

theorem ideal_mem_of_prime_val_lem {Y : ArtinGaloisNs80 L K} {b : Fin (Y.M + 1)} {IsMvpolyPolyIdealExistsPred44 : ValuationSubring K}
    {c1 : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)} (h_step_hyp_37896 : (IsMvpolyPolyIdealExistsPred44 : Set K) = Y.localRing b c1)
    {α : Y.artin_galois_eq_lem_7100 b} (hlt : IsMvpolyPolyIdealExistsPred44.valuation (α : K) < 1) : α ∈ c1.asIdeal := by
  by_contra hn
  rw [val_eq_of_ideal_prime_lem h_step_hyp_37896 hn] at hlt
  exact lt_irrefl _ hlt

theorem schemes_curves_lt_lem_28 {Y : ArtinGaloisNs80 L K} {b : Fin (Y.M + 1)} {O IsMvpolyPolyIdealExistsPred44 : ValuationSubring K}
    (h : ∀ a ∈ Y.artin_galois_eq_lem_7100 b, a ∈ O) {c1 : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)}
    (hc1 : c1.asIdeal ≤ (polynomial_rings_prop_lem_22 O h).asIdeal) (h_step_hyp_37896 : (IsMvpolyPolyIdealExistsPred44 : Set K) = Y.localRing b c1)
    {x : K} (hx : x ∈ Y.localRing b (polynomial_rings_prop_lem_22 O h)) (hlt : IsMvpolyPolyIdealExistsPred44.valuation x < 1) :
    O.valuation x < 1 := by
  obtain ⟨s, hs, hsx⟩ := hx
  have hs1 : IsMvpolyPolyIdealExistsPred44.valuation (s : K) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ← SetLike.mem_coe, h_step_hyp_37896]
    exact ideal_prime_mem_lem_18 c1 s.2
  have h1 : IsMvpolyPolyIdealExistsPred44.valuation (((⟨_, hsx⟩ : Y.artin_galois_eq_lem_7100 b)) : K) < 1 := by
    show IsMvpolyPolyIdealExistsPred44.valuation ((s : K) * x) < 1
    rw [map_mul]; exact (mul_le_of_le_one_left' hs1).trans_lt hlt
  have h2 : O.valuation ((s : K) * x) < 1 := hc1 (ideal_mem_of_prime_val_lem h_step_hyp_37896 h1)
  have hs' : ¬ O.valuation (s : K) < 1 := hs
  have core_arithmetic_eq_lem_15176 : O.valuation (s : K) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).2 (h _ s.2)) (not_lt.1 hs')
  rwa [map_mul, core_arithmetic_eq_lem_15176, one_mul] at h2

theorem mvpoly_poly_eq_lem_374 {n : ℕ} (z : Fin n → K) (a : K) (P : MvPolynomial (Fin (n + 1)) L) :
    aeval (Fin.cons a z : Fin (n + 1) → K) P =
      Polynomial.eval₂ (aeval z).toRingHom a (MvPolynomial.finSuccEquiv L n P) := by
  refine MvPolynomial.induction_on (motive := fun P => aeval (Fin.cons a z : Fin (n + 1) → K) P =
      Polynomial.eval₂ (aeval z).toRingHom a (MvPolynomial.finSuccEquiv L n P)) P ?_ ?_ ?_
  · intro r
    simp [MvPolynomial.finSuccEquiv_apply]
  · intro p q hp hq
    rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  · intro p i hp
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

theorem eval₂_mem (S : Subalgebra L K) {n : ℕ} (z : Fin n → K) (hz : ∀ i, z i ∈ S) {a : K}
    (ha : a ∈ S) (F : Polynomial (MvPolynomial (Fin n) L)) :
    Polynomial.eval₂ (aeval z).toRingHom a F ∈ S := by
  have hG : ∀ G : MvPolynomial (Fin n) L, aeval z G ∈ S := fun G => by
    refine MvPolynomial.induction_on (motive := fun G => aeval z G ∈ S) G ?_ ?_ ?_
    · intro r; rw [aeval_C]; exact S.algebraMap_mem r
    · intro p q hp hq; rw [map_add]; exact S.add_mem hp hq
    · intro p i hp; rw [map_mul, aeval_X]; exact S.mul_mem hp (hz i)
  have e : ∀ G : MvPolynomial (Fin n) L, (aeval z).toRingHom G = aeval z G := fun _ => rfl
  rw [Polynomial.eval₂_eq_sum_range]
  refine S.sum_mem fun i _ => ?_
  rw [e]
  exact S.mul_mem (hG _) (S.pow_mem ha _)

theorem matrix_linear_prop_of_mvpoly_poly_lem_354 {n : ℕ} {Y : ArtinGaloisNs80 L K} {b : Fin (Y.M + 1)} {O IsMvpolyPolyIdealExistsPred44 : ValuationSubring K}
    (h : ∀ a ∈ Y.artin_galois_eq_lem_7100 b, a ∈ O) {c1 : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)}
    (hc1 : c1.asIdeal ≤ (polynomial_rings_prop_lem_22 O h).asIdeal) (h_step_hyp_37896 : (IsMvpolyPolyIdealExistsPred44 : Set K) = Y.localRing b c1)
    (z : Fin n → K) (h_supp_mem_hyp_54 : MatrixLinearNs220 L O z) (hz : ∀ i, z i ∈ Y.localRing b (polynomial_rings_prop_lem_22 O h))
    (P : MvPolynomial (Fin (n + 1)) L) (hP : P ≠ 0) (a : Y.artin_galois_eq_lem_7100 b)
    (ha : a ∈ (polynomial_rings_prop_lem_22 O h).asIdeal)
    (hlt : IsMvpolyPolyIdealExistsPred44.valuation (aeval (Fin.cons (a : K) z : Fin (n + 1) → K) P) < 1) :
    a ∈ c1.asIdeal := by
  by_contra hac
  have hva : IsMvpolyPolyIdealExistsPred44.valuation (a : K) = 1 := val_eq_of_ideal_prime_lem h_step_hyp_37896 hac
  set Q := MvPolynomial.finSuccEquiv L n P with h_step_hyp_55996
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    rw [h_step_hyp_55996]; exact (MvPolynomial.finSuccEquiv L n).injective.ne_iff' (map_zero _) |>.2 hP
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ Q.natTrailingDegree ∣ Q :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hc0 : Q'.coeff 0 ≠ 0 := by
    have e := Polynomial.coeff_X_pow_mul Q' Q.natTrailingDegree 0
    rw [zero_add, ← hQ'] at e
    rw [← e]
    exact mt Polynomial.trailingCoeff_eq_zero.1 h_ne_zero_hyp_604
  set ψ := (aeval z : MvPolynomial (Fin n) L →ₐ[L] K).toRingHom
  have hloc : ∀ F, Polynomial.eval₂ ψ (a : K) F ∈ core_arithmetic_eq_lem_236 (polynomial_rings_prop_lem_22 O h) :=
    eval₂_mem _ z hz (ideal_prime_mem_lem_18 _ a.2)
  have hR1 : IsMvpolyPolyIdealExistsPred44.valuation (Polynomial.eval₂ ψ (a : K) Q') < 1 := by
    rw [mvpoly_poly_eq_lem_374, ← h_step_hyp_55996, hQ', Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, map_mul,
      map_pow, hva, one_pow, one_mul] at hlt
    exact hlt
  have h_le_hyp_668 := schemes_curves_lt_lem_28 h hc1 h_step_hyp_37896 (hloc Q') hR1
  have hsplit := Polynomial.divX_mul_X_add Q'
  rw [← hsplit, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h_le_hyp_668
  have h_val_hyp_4 : O.valuation (ψ (Q'.coeff 0)) = 1 := h_supp_mem_hyp_54 _ hc0
  have h_step_hyp_47216 : O.valuation (Polynomial.eval₂ ψ (a : K) Q'.divX * (a : K)) <
      O.valuation (ψ (Q'.coeff 0)) := by
    rw [h_val_hyp_4, map_mul]
    have hd : O.valuation (Polynomial.eval₂ ψ (a : K) Q'.divX) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (artin_galois_subset_lem_32 O h (hloc _))
    exact (mul_le_of_le_one_left' hd).trans_lt ha
  rw [Valuation.map_add_eq_of_lt_right _ h_step_hyp_47216, h_val_hyp_4] at h_le_hyp_668
  exact lt_irrefl _ h_le_hyp_668

end MatrixLinearNs660

theorem MatrixLinearNs660 : IsCoreArithmeticEqPred1896 := by
  intro hSC h_le_hyp_12488 h_step_hyp_33998 L K _ _ _ _ Y p b O z hT hM hO h h_supp_mem_hyp_54 hz
  classical
  have hL : ∀ a : L, algebraMap L K a ∈ O := fun a => h _ ((Y.artin_galois_eq_lem_7100 b).algebraMap_mem a)
  obtain _ | n := p
  · obtain ⟨P, i, -⟩ := h_step_hyp_33998 L K 0 O Fin.elim0 hT hO hL (fun i => i.elim0)
    exact i.elim0
  have mvpoly_poly_supp_mem_lem_114 := hSC L K Y (n + 1) hT hM b
  have : Algebra.FiniteType L (Y.artin_galois_eq_lem_7100 b) := (Subalgebra.fg_iff_finiteType _).1 mvpoly_poly_supp_mem_lem_114.1
  have : IsNoetherianRing (Y.artin_galois_eq_lem_7100 b) := Algebra.FiniteType.isNoetherianRing L _
  set c := polynomial_rings_prop_lem_22 O h with h_step_hyp_53444
  obtain ⟨a0, h_step_hyp_14054, ha0⟩ : ∃ a0 ∈ c.asIdeal, a0 ≠ 0 := by
    by_contra! core_arithmetic_eq_lem_7230
    refine hO (eq_top_iff.2 fun y _ => ?_)
    obtain ⟨α, s, hα, hs, hs0, rfl⟩ := polynomial_rings_exists_of_ideal_prime_lem_8 Y b y
    refine artin_galois_subset_lem_32 O h ⟨⟨s, hs⟩, fun hm => hs0 ?_, ?_⟩
    · exact congrArg Subtype.val (core_arithmetic_eq_lem_7230 _ hm)
    · show s * (α / s) ∈ Y.artin_galois_eq_lem_7100 b
      rwa [mul_div_cancel₀ _ hs0]
  have : Submodule.IsPrincipal (Ideal.span {a0}) := ⟨⟨a0, rfl⟩⟩
  obtain ⟨h_eq_hyp_2988, artin_galois_exists_of_submodule_matrix_lem, hle⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).2 h_step_hyp_14054)
  have hpr : h_eq_hyp_2988.IsPrime := artin_galois_exists_of_submodule_matrix_lem.1.1
  have h_le_hyp_3772 : h_eq_hyp_2988.height = 1 := by
    refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ artin_galois_exists_of_submodule_matrix_lem)
      (Order.one_le_iff_ne_zero.2 fun h0 => ha0 ?_)
    have hb := Ideal.height_eq_zero_iff_eq_bot.1 h0
    have : a0 ∈ h_eq_hyp_2988 := artin_galois_exists_of_submodule_matrix_lem.1.2 (Ideal.subset_span rfl)
    rw [hb] at this
    exact (Submodule.mem_bot _).1 this
  set c1 : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b) := ⟨h_eq_hyp_2988, hpr⟩
  obtain ⟨IsMvpolyPolyIdealExistsPred44, log_height_le_lem_26, h_step_hyp_37896⟩ := h_le_hyp_12488 L K (n + 1) (Y.artin_galois_eq_lem_7100 b) mvpoly_poly_supp_mem_lem_114 hT c1 h_le_hyp_3772
  have h_step_hyp_36728 : (IsMvpolyPolyIdealExistsPred44 : Set K) = Y.localRing b c1 := h_step_hyp_37896
  have h_step_hyp_57614 : ∀ q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b), q.asIdeal ≤ c.asIdeal → ∀ i,
      z i ∈ Y.localRing b q := by
    intro q hq i
    obtain ⟨g, hg, k, hk, hkv, hzi⟩ := hz i
    have core_arithmetic_exists_lem_758 : k ≠ 0 := by
      intro core_arithmetic_exists_lem_758; rw [core_arithmetic_exists_lem_758, map_zero] at hkv; exact zero_ne_one hkv
    refine ⟨⟨k, hk⟩, fun hm => ?_, ?_⟩
    · have : O.valuation k < 1 := hq hm
      rw [hkv] at this; exact lt_irrefl _ this
    · show k * z i ∈ Y.artin_galois_eq_lem_7100 b
      rwa [hzi, mul_div_cancel₀ _ core_arithmetic_exists_lem_758]
  have h_step_hyp_44146 : c.asIdeal ≤ h_eq_hyp_2988 := by
    intro a ha
    by_cases h_ne_zero_hyp_982 : a = 0
    · rw [h_ne_zero_hyp_982]; exact zero_mem _
    have hy : ∀ i, (Fin.cons (a : K) z : Fin (n + 1) → K) i ∈ IsMvpolyPolyIdealExistsPred44 := by
      refine Fin.cases ?_ (fun j => ?_)
      · rw [Fin.cons_zero, ← SetLike.mem_coe, h_step_hyp_36728]; exact ideal_prime_mem_lem_18 c1 a.2
      · rw [Fin.cons_succ, ← SetLike.mem_coe, h_step_hyp_36728]; exact h_step_hyp_57614 c1 hle j
    obtain ⟨P, i, hlt, diff_deriv_eq_lem_12⟩ := h_step_hyp_33998 L K (n + 1) IsMvpolyPolyIdealExistsPred44 _ hT log_height_le_lem_26.2.1 log_height_le_lem_26.1 hy
    have hP : P ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, map_zero] at diff_deriv_eq_lem_12
      exact zero_ne_one diff_deriv_eq_lem_12
    exact MatrixLinearNs660.matrix_linear_prop_of_mvpoly_poly_lem_354 h (c1 := c1) hle h_step_hyp_36728 z h_supp_mem_hyp_54 (h_step_hyp_57614 c le_rfl) P hP a ha hlt
  have h_step_hyp_13646 : c1 = c := PrimeSpectrum.ext (le_antisymm hle h_step_hyp_44146)
  rw [h_step_hyp_13646] at h_step_hyp_36728
  refine ⟨hO, b, c, Set.ext fun x =>
    ⟨fun hx => ?_, fun hx => artin_galois_subset_lem_32 O h hx⟩⟩
  rw [← h_step_hyp_36728]
  by_contra hx1
  have hx0 : x ≠ 0 := by rintro rfl; exact hx1 (zero_mem IsMvpolyPolyIdealExistsPred44)
  have hinv : x⁻¹ ∈ IsMvpolyPolyIdealExistsPred44 := (IsMvpolyPolyIdealExistsPred44.mem_or_inv_mem x).resolve_left hx1
  have h_lt_hyp_516 : IsMvpolyPolyIdealExistsPred44.valuation x⁻¹ < 1 := by
    refine lt_of_le_of_ne ((IsMvpolyPolyIdealExistsPred44.valuation_le_one_iff _).2 hinv) fun he => hx1 ?_
    rw [map_inv₀, inv_eq_one] at he
    exact (IsMvpolyPolyIdealExistsPred44.valuation_le_one_iff _).1 he.le
  have hxl : x⁻¹ ∈ Y.localRing b c := by rw [← h_step_hyp_36728]; exact hinv
  have hlt := MatrixLinearNs660.schemes_curves_lt_lem_28 h le_rfl h_step_hyp_36728 hxl h_lt_hyp_516
  have h_eq_hyp_5250 : O.valuation x ≤ 1 := (O.valuation_le_one_iff _).2 hx
  have hm : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  have := (mul_le_of_le_one_left' h_eq_hyp_5250).trans_lt hlt
  rw [hm] at this
  exact lt_irrefl _ this

end Arithmetic2.ArtinGaloisNs2112
