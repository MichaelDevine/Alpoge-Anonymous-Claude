import Proofs.ArtinGalois.ArtinGaloisNs2428ArtinGaloisMvpoly
import Proofs.TensorLiouville.TensorLiouvilleNs46CoreArithmeticInj

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042.ArtinGaloisNs2428
open MvPolynomial IntermediateField MatrixLinearSysNs
noncomputable section
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {S : ArtinGaloisNs1976 k} {O V : ValuationSubring Ω}
  {x x' : S.ι → Ω} {y y' : ℤ → S.ι → Ω} {D D' : Ideal S.R}

theorem artin_galois_le_of_prime_lem_26 (hS : S.ArtinGaloisNs2378) (l : ℕ) (h : D.IsPrime) (h' : S.I ≤ D) : S.Loc l D (S.core_arithmetic_eq_lem_236 l D) ∧ 0 < S.core_arithmetic_eq_lem_236 l D ∧
    S.core_arithmetic_eq_lem_236 l D ≤ S.d ^ (l * S.n) ∧ ∀ e, S.Loc l D e → S.core_arithmetic_eq_lem_236 l D = e := by
  obtain ⟨e, h1, h2, h3, h4⟩ := S.polynomial_rings_exists_of_ideal_prime_lem_4 hS l h h'
  have : S.core_arithmetic_eq_lem_236 l D = e := h4 _ (Nat.sInf_mem (s := {e | S.Loc l D e}) ⟨e, h3⟩)
  rw [this]
  exact ⟨h3, h1, h2, fun e' he => (h4 e' he).symm⟩
theorem prime_iff_lem_46 (h : D.IsPrime) (h' : S.I ≤ D) (l : ℕ) : (S.push^[l] D).IsPrime ∧ S.I ≤ S.push^[l] D ∧
    (S.ArtinGaloisNs28 (S.push^[l] D) ↔ S.ArtinGaloisNs28 D) := by
  induction l with
  | zero => exact ⟨h, h', Iff.rfl⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    have := ih.1
    exact ⟨Ideal.comap_isPrime _ _, fun P hP => ih.2.1 (S.maps P hP), (S.polynomial_rings_iff_of_ideal_prime_lem ih.1 ih.2.1).trans ih.2.2⟩
theorem artin_galois_eq_of_prime_lem_128 (hS : S.ArtinGaloisNs2378) (h : D.IsPrime) (h' : S.I ≤ D) (a b : ℕ) :
    S.core_arithmetic_eq_lem_236 (a + b) D = S.core_arithmetic_eq_lem_236 a D * S.core_arithmetic_eq_lem_236 b (S.push^[a] D) ∧ S.core_arithmetic_eq_lem_236 0 D = 1 := by
  have hp := prime_iff_lem_46 h h' a
  refine ⟨(artin_galois_le_of_prime_lem_26 hS _ h h').2.2.2 _ (S.polynomial_rings_prop_of_ideal_lem_36 hS (artin_galois_le_of_prime_lem_26 hS a h h').1 (artin_galois_le_of_prime_lem_26 hS b hp.1 hp.2.1).1), ?_⟩
  have := artin_galois_le_of_prime_lem_26 hS 0 h h'
  have h2 := this.2.2.1
  rw [zero_mul, pow_zero] at h2
  exact le_antisymm h2 this.2.1
omit [IsAlgClosed k] in
theorem artin_galois_mem_of_mvpoly_poly_lem_90 {ι : Type} {t : ι → Ω} (hO : Over k O) (ht : ∀ i, t i ∈ O) (P : MvPolynomial ι k) : aeval t P ∈ O :=
  matrix_linear_mem_lem_26 hO ht (polynomial_rings_mem_of_mvpoly_poly_lem_116 t P)
omit [IsAlgClosed k] in
theorem abs_eq_lem_1006 (h : IsMvpolyPolyPropPred34 O x D) (l : ℕ) : IsMvpolyPolyPropPred34 O (S.matrix_linear_exists_lem_20^[l] x) (S.push^[l] D) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨ih.1, fun i => artin_galois_mem_of_mvpoly_poly_lem_90 ih.1 ih.2.1 _, fun P => (ih.2.2 (bind₁ S.F P)).trans ?_⟩
    rw [aeval_bind₁]; rfl
omit [IsAlgClosed k] in
theorem abs_exists_lem_398 (h : S.IsIdealEqPred10 y) (b : ℤ) (l : ℕ) : S.matrix_linear_exists_lem_20^[l] (y b) = y (b - l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, ← h.2 (b - (l + 1 : ℕ))]
    congr 2; push_cast; ring
omit [IsAlgClosed k] in
theorem exp_le_of_measurable_lem (h : S.PolynomialRingsNs34 y y') (b : ℤ) : ∃ l₀ : ℕ, ∀ l ≥ l₀, S.matrix_linear_exists_lem_20^[l] (y' b) = S.matrix_linear_exists_lem_20^[l] (y b) := by
  obtain ⟨a, ha⟩ := h.meet
  refine ⟨(b - a).toNat, fun l hl => ?_⟩
  rw [abs_exists_lem_398 h.val_fld_2856, abs_exists_lem_398 h.val_fld_5460, show b - l = a - ((a - (b - l)).toNat : ℤ) by omega, ← abs_exists_lem_398 h.val_fld_2856,
    ← abs_exists_lem_398 h.val_fld_5460, ha]
theorem artin_galois_iff_lem_806 (h : S.ArtinGaloisNs2186 x) (h' : S.ArtinGaloisNs2186 x') {l l' : ℕ} (he : S.matrix_linear_exists_lem_20^[l] x = S.matrix_linear_exists_lem_20^[l'] x') (a : Ω) :
    IsIntegral (polynomial_rings_eq_lem_3886 k x) a ↔ IsIntegral (polynomial_rings_eq_lem_3886 k x') a := by
  have : ∀ (x : S.ι → Ω) (l : ℕ), S.ArtinGaloisNs2186 x → (IsIntegral (polynomial_rings_eq_lem_3886 k x) a ↔ IsIntegral (polynomial_rings_eq_lem_3886 k (S.matrix_linear_exists_lem_20^[l] x)) a) := fun x l h =>
    ⟨polynomial_rings_prop_lem_1674 (abs_eq_lem_110 h l),
      polynomial_rings_prop_lem_1674 fun j => isIntegral_algebraMap (x := (⟨_, complex_analytic_mem_of_ideal_lem x l j⟩ : polynomial_rings_eq_lem_3886 k x))⟩
  rw [this x l h, this x' l' h', he]
omit [IsAlgClosed k] in
theorem artin_galois_eq_of_mvpoly_poly_lem_50 (P : MvPolynomial (ℤ × S.ι) k) : ∀ᶠ b in Filter.atTop, ∃ P' : S.R, ∀ w : ℤ → S.ι → Ω, S.IsIdealEqPred10 w →
    aeval (fun p : ℤ × S.ι => w p.1 p.2) P = aeval (w b) P' := by
  have hX : ∀ (l : ℕ) (i), ∃ P' : S.R, ∀ x : S.ι → Ω, S.matrix_linear_exists_lem_20^[l] x i = aeval x P' := fun l => by
    induction l with
    | zero => exact fun i => ⟨X i, fun x => by simp⟩
    | succ l ih =>
      intro i
      obtain ⟨P, hP⟩ := ih i
      exact ⟨bind₁ S.F P, fun x => by rw [Function.iterate_succ_apply, hP, aeval_bind₁]; rfl⟩
  induction P using MvPolynomial.induction_on with
  | C a => exact Filter.Eventually.of_forall fun b => ⟨C a, fun w _ => by simp⟩
  | add p q hp hq =>
    filter_upwards [hp, hq] with b ⟨p', h1⟩ ⟨q', h2⟩
    exact ⟨p' + q', fun w hw => by rw [map_add, map_add, h1 w hw, h2 w hw]⟩
  | mul_X p n hp =>
    filter_upwards [hp, Filter.eventually_ge_atTop n.1] with b ⟨p', h1⟩ hb
    obtain ⟨q', h2⟩ := hX (b - n.1).toNat n.2
    refine ⟨p' * q', fun w hw => ?_⟩
    rw [map_mul, map_mul, h1 w hw, ← h2, abs_exists_lem_398 hw, aeval_X, show b - ((b - n.1).toNat : ℤ) = n.1 by omega]
theorem artin_galois_eq_lem_3956 [IsAlgClosed Ω] (h_step_hyp_61992 : S.WittSubspaceNs1056 Ω) (h : S.IsIdealEqPred10 y) (h' : S.IsIdealEqPred10 y') :
    ∃ τ : Ω ≃ₐ[k] Ω, ∀ b, τ ∘ y b = y' b := by
  have ha : ∀ w : ℤ → S.ι → Ω, S.IsIdealEqPred10 w → Algebra.IsAlgebraic (deriv_eq_lem_6 k fun p : ℤ × S.ι => w p.1 p.2) Ω := fun w hw =>
    artin_galois_le_lem_2018 (adjoin.mono k _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨(0, i), rfl⟩)) (h_step_hyp_61992 _ (hw.1 0))
  obtain ⟨τ, hτ⟩ := polynomial_rings_eq_lem_1838 (k := k) (Ideal.ext fun P => by
    obtain ⟨b, P', hP⟩ := (artin_galois_eq_of_mvpoly_poly_lem_50 (Ω := Ω) P).exists
    have := SetLike.ext_iff.1 ((h.1 b).trans (h'.1 b).symm) P'
    simp only [polyIdealPrimeDef, RingHom.mem_ker] at this ⊢
    rw [hP y h, hP y' h', this]) (ha y h) (ha y' h')
  exact ⟨τ, fun b => funext fun i => congrFun hτ (b, i)⟩
omit [IsAlgClosed k] in
theorem artin_galois_eq_lem_1896 {ι L : Type} [Field L] [Algebra k L] (f : L →ₐ[k] Ω) (w : ι → L) : polyIdealPrimeDef k (f ∘ w) = polyIdealPrimeDef k w := by
  ext P
  simp only [polyIdealPrimeDef, RingHom.mem_ker]
  rw [show aeval (f ∘ w) P = f (aeval w P) from (comp_aeval_apply w f P).symm, map_eq_zero]
omit [IsAlgClosed k] in
theorem artin_galois_eq_lem_4142 {ι : Type} (τ : Ω ≃ₐ[k] Ω) (w : ι → Ω) : polyIdealPrimeDef k (τ ∘ w) = polyIdealPrimeDef k w := artin_galois_eq_lem_1896 (τ : Ω →ₐ[k] Ω) w
theorem artin_galois_eq_lem_10290 (h : S.IsIdealEqPred10 y) (τ : Ω ≃ₐ[k] Ω) (c : ℤ) : S.IsIdealEqPred10 fun b => τ ∘ y (b + c) := by
  refine ⟨fun b => (artin_galois_eq_lem_4142 τ _).trans (h.1 _), fun b => ?_⟩
  show S.matrix_linear_exists_lem_20^[1] (τ ∘ y (b + 1 + c)) = τ ∘ y (b + c)
  rw [abs_eq_lem_1366, abs_exists_lem_398 h]
  congr 2; push_cast; ring
theorem artin_galois_eq_lem_1840 (hS : S.ArtinGaloisNs2378) (h : S.PolynomialRingsNs34 y y') (τ : Ω ≃ₐ[k] Ω) (c : ℤ) :
    S.PolynomialRingsNs34 (fun b => τ ∘ y (b + c)) fun b => τ ∘ y' (b + c) :=
  ArtinGaloisNs1976.PolynomialRingsNs34.polynomial_rings_prop_lem_1618 S hS h (artin_galois_eq_lem_10290 h.val_fld_2856 τ c) (artin_galois_eq_lem_10290 h.val_fld_5460 τ c) c fun b => by
    rw [← Sum.comp_elim, artin_galois_eq_lem_4142]
omit [IsAlgClosed k] in
theorem artin_galois_exists_lem_104 (h : S.IsIdealEqPred10 y) : S.PolynomialRingsNs34 y y :=
  ⟨h, h, ⟨0, rfl⟩, ∅, Set.finite_empty, fun _ _ _ _ _ _ _ _ _ => ⟨fun a ha => ⟨a, ha, rfl⟩, fun a ha => ⟨a, ha, rfl⟩⟩⟩
theorem artin_galois_eq_lem_2576 [IsAlgClosed Ω] (h_step_hyp_61992 : S.WittSubspaceNs1056 Ω) (h : S.GeneralPosition x) (h' : S.GeneralPosition x') (hc : IsMvpolyPolyPropPred34 V x D) (hc' : IsMvpolyPolyPropPred34 O x' D') (hle : D ≤ D') :
    ∃ τ : Ω ≃ₐ[k] Ω, τ ∘ x = x' ∧ Below k x V (O.comap (τ : Ω →+* Ω)) := by
  obtain ⟨τ, hτ⟩ := polynomial_rings_eq_lem_1838 (k := k) (h.trans h'.symm) (h_step_hyp_61992 _ h) (h_step_hyp_61992 _ h')
  rw [← hτ] at hc'
  have h0 := (artin_galois_iff_of_mvpoly_poly_lem_60 τ _ _).2 hc'
  obtain ⟨ρ, h1, h2⟩ := tac_step_4 (V := V) (O := O.comap (τ : Ω →+* Ω)) (polynomial_rings_eq_lem_3886 k x) (polynomial_rings_eq_lem_812 h) (artin_galois_eq_lem_10560 (h_step_hyp_61992 _ h))
    (fun a ha => by obtain ⟨P, rfl⟩ := mvpoly_poly_eq_lem_1820.1 ha; exact artin_galois_mem_of_mvpoly_poly_lem_90 hc.1 hc.2.1 P)
    (fun a ha => by obtain ⟨P, rfl⟩ := mvpoly_poly_eq_lem_1820.1 ha; exact artin_galois_mem_of_mvpoly_poly_lem_90 h0.1 h0.2.1 P)
    (fun a ha core_arithmetic_eq_lem_15176 => by obtain ⟨P, rfl⟩ := mvpoly_poly_eq_lem_1820.1 ha; exact (h0.2.2 P).1 (hle ((hc.2.2 P).2 core_arithmetic_eq_lem_15176)))
  refine ⟨τ * ρ, ?_, fun a ha core_arithmetic_eq_lem_15176 => (val_iff_lem_372 _ _ _).2 ((val_iff_lem_372 (τ : Ω →+* Ω) O (ρ a)).1 (h2 a ha core_arithmetic_eq_lem_15176))⟩
  rw [← hτ]; funext i
  show τ (ρ (x i)) = τ (x i)
  rw [h1 _ (Algebra.subset_adjoin ⟨i, rfl⟩)]
theorem matrix_linear_exists_lem_390 [IsAlgClosed Ω] (h_step_hyp_61992 : S.WittSubspaceNs1056 Ω) (h : S.GeneralPosition x) (hc : IsMvpolyPolyPropPred34 O x D') (hD : D.IsPrime) (hI : S.I ≤ D)
    (hle : D ≤ D') : ∃ V, IsMvpolyPolyPropPred34 V x D ∧ Below k x V O := by
  obtain ⟨V, hV⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_490 x hD (h.le.trans hI)
  obtain ⟨τ, h1, h2⟩ := artin_galois_eq_lem_2576 h_step_hyp_61992 h h hV hc hle
  have h3 : ∀ i, τ.symm (x i) = x i := fun i => τ.symm_apply_eq.2 (congrFun h1 i).symm
  refine ⟨V.comap (τ.symm : Ω →+* Ω), (artin_galois_iff_of_mvpoly_poly_lem_60 τ.symm _ _).2 (by rwa [show τ.symm ∘ x = x from funext h3]),
    fun a ha core_arithmetic_eq_lem_15176 => ?_⟩
  have := (val_iff_lem_372 _ _ _).1 (h2 _ (artin_galois_prop_lem_14 h3 ha) ((val_iff_lem_372 _ _ _).1 core_arithmetic_eq_lem_15176))
  simpa using this
theorem artin_galois_mem_lem_454 (h : S.GeneralPosition x) (ha : Algebra.IsAlgebraic (S.polynomialRingsDef_528 x) Ω) : S.WittSubspaceNs1056 Ω := fun x' h' => by
  have e1 := trdeg_add_eq k (S.polynomialRingsDef_528 x) (A := Ω)
  have e2 := trdeg_add_eq k (S.polynomialRingsDef_528 x') (A := Ω)
  have matrix_linear_eq_lem_9940 : Algebra.trdeg k (S.polynomialRingsDef_528 x) = S.n := (S.prime_iff_lem_2 (polynomial_rings_eq_lem_3632 h)).1 h
  have matrix_linear_eq_lem_662 : Algebra.trdeg k (S.polynomialRingsDef_528 x') = S.n := (S.prime_iff_lem_2 (polynomial_rings_eq_lem_3632 h')).1 h'
  rw [trdeg_eq_zero (A := Ω), matrix_linear_eq_lem_9940] at e1
  rw [matrix_linear_eq_lem_662, ← e1, add_comm, add_comm _ 0, Cardinal.add_nat_inj] at e2
  exact trdeg_eq_zero_iff.1 e2
theorem artin_galois_eq_lem_4696 (S : ArtinGaloisNs1976 k) (l : ℕ) : S.push^[l] S.I = S.I := by
  obtain ⟨L, _, _, w, hw, -⟩ := S.prod_eq_zero_of_coeff_lem
  have := abs_mem_lem_274 w l
  rw [(abs_iff_lem_86 (polynomial_rings_eq_lem_3632 hw) l).2 hw, hw] at this
  exact this.symm
theorem abs_eq_lem_828 (hS : S.ArtinGaloisNs2378) : {c | S.ArtinGaloisNs28 c ∧ S.CoreArithmeticPointsNs c}.Finite := by
  obtain ⟨Δ, h1, -, h2, -⟩ := S.IdealPrimeNcardStruct hS
  exact (S.abs_mem_lem_112 (g := bind₁ S.F Δ) fun h => h1 ((artin_galois_eq_lem_4696 S 1).le h)).subset fun c hc =>
    ⟨hc.1, h2 c hc.1.1 hc.1.2.1 hc.2⟩
omit [IsAlgClosed k] in
theorem artin_galois_subset_lem_36 {l l' : ℕ} (h : l ≤ l') : S.sum_ne_zero_of_abs_lem O l x ⊆ S.sum_ne_zero_of_abs_lem O l' x := fun w hw => by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact ⟨hw.1, by rw [Function.iterate_add_apply, Function.iterate_add_apply, hw.2.1], hw.2.2⟩
theorem artin_galois_lt_lem_514 [IsAlgClosed Ω] (hS : S.ArtinGaloisNs2378) (h : S.GeneralPosition x) (hc : IsMvpolyPolyPropPred34 V x D) (hc' : IsMvpolyPolyPropPred34 O x D') (hb : Below k x V O) {l : ℕ}
    (h₁ : x' ∈ S.sum_ne_zero_of_abs_lem O l x) (h₂ : x' ∉ S.sum_ne_zero_of_abs_lem V l x) : S.core_arithmetic_eq_lem_236 l D < S.core_arithmetic_eq_lem_236 l D' := by
  have hX : ∀ (w : S.ι → Ω) (i), IsIntegral (polynomial_rings_eq_lem_3886 k w) (w i) := fun w i => by simpa using polynomial_rings_mem_of_mvpoly_poly_lem_116 (k := k) w (X i)
  rw [← (artin_galois_le_of_prime_lem_26 hS l (prime_le_of_mvpoly_poly_lem hc).1 ((polynomial_rings_eq_lem_3632 h).trans (prime_le_of_mvpoly_poly_lem hc).2)).1 Ω x V h hc,
    ← (artin_galois_le_of_prime_lem_26 hS l (prime_le_of_mvpoly_poly_lem hc').1 ((polynomial_rings_eq_lem_3632 h).trans (prime_le_of_mvpoly_poly_lem hc').2)).1 Ω x O h hc']
  refine Set.ncard_lt_ncard ⟨fun w hw => ⟨hw.1, hw.2.1, fun i => hb _ ?_ (hw.2.2 i)⟩, fun hs => h₂ (hs h₁)⟩
    ((S.abs_eq_lem_744 l _).subset fun w hw => ⟨hw.1, hw.2.1⟩)
  exact ((artin_galois_iff_lem_806 hw.1 (polynomial_rings_eq_lem_3632 h) hw.2.1 _).1 (hX w i)).sub (hX x i)
omit [IsAlgClosed k] in
theorem artin_galois_eq_lem_8970 (τ : Ω ≃ₐ[k] Ω) (x : S.ι → Ω) : S.polynomialRingsDef_528 (τ ∘ x) = (S.polynomialRingsDef_528 x).map (τ : Ω →ₐ[k] Ω) := by
  rw [ArtinGaloisNs1976.polynomialRingsDef_528, ArtinGaloisNs1976.polynomialRingsDef_528, adjoin_map, Set.range_comp]; rfl
omit [IsAlgClosed k] in
theorem artin_galois_eq_lem_7074 (τ : Ω ≃ₐ[k] Ω) (h : S.ArtinGaloisNs1938 x x' D) : S.ArtinGaloisNs1938 (τ ∘ x) (τ ∘ x') D := by
  intro O D' h1 h2 h3 a ha
  rw [artin_galois_eq_lem_8970] at ha ⊢
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨r, b, hb, e⟩ := h _ D' h1 h2 ((artin_galois_iff_of_mvpoly_poly_lem_60 τ _ _).2 h3) a ha
  refine ⟨r, τ b, ⟨b, hb, rfl⟩, ?_⟩
  rw [← map_pow] at e
  have := le_antisymm ((val_iff_lem_42 _ _ _ _).1 e.le) ((val_iff_lem_42 _ _ _ _).1 e.ge)
  simpa using this
omit [IsAlgClosed k] in
theorem artin_galois_eq_of_ideal_lem_28 {C : Set (Ideal S.R)} {i : ℕ} (h : S.WittSubspaceNs64 C (S.push^[i] D)) : S.WittSubspaceNs64 C D := fun j c hc e =>
  h (i + j) c hc (by rw [Function.iterate_add_apply, e])

end
end ArtinGaloisNs3042.ArtinGaloisNs2428
