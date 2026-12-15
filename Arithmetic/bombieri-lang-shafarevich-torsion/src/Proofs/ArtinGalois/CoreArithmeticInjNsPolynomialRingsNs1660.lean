import Proofs.WittSubspace.CoreArithmeticInjNsArtinGaloisEq
import Proofs.CoreArithmetic.CoreArithmeticInjNsCoreArithmeticLe

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs1650 MatrixLinearNs1270)

section
variable {m n : ℕ} {L : Type} [Field L] [CharZero L] {S : Fin m → ℂ} {X Z N : ℕ} {T : Fin (n + 1) → L}
  {ξ : Fin m → L}

def PolynomialRingsNs1660 (E : IntermediateField (CoreArithmeticNs98 T) L) (ev : mvpolyPolyDef_588 T →+* ℂ) (w : ValuationSubring ℂ) : Subring L where
  carrier := {f | ∃ α ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T, α ∈ E ∧ w.valuation (val ev α) = 1 ∧ α * f ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T}
  mul_mem' := by
    rintro a b ⟨α, h1, h2, h3, h4⟩ ⟨β, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩
    refine ⟨α * β, mul_mem h1 linear_recurrence_eq_lem_486, mul_mem h2 linear_recurrence_eq_lem_500, ?_, ?_⟩
    · rw [CurveReduction.artin_galois_mem_lem_24 _ (CurveReduction.artin_galois_mem_lem_1018 h1) (CurveReduction.artin_galois_mem_lem_1018 linear_recurrence_eq_lem_486), map_mul, h3, linear_recurrence_eq_lem_320, one_mul]
    · rw [mul_mul_mul_comm]; exact mul_mem h4 linear_recurrence_eq_lem_844
  add_mem' := by
    rintro a b ⟨α, h1, h2, h3, h4⟩ ⟨β, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩
    refine ⟨α * β, mul_mem h1 linear_recurrence_eq_lem_486, mul_mem h2 linear_recurrence_eq_lem_500, ?_, ?_⟩
    · rw [CurveReduction.artin_galois_mem_lem_24 _ (CurveReduction.artin_galois_mem_lem_1018 h1) (CurveReduction.artin_galois_mem_lem_1018 linear_recurrence_eq_lem_486), map_mul, h3, linear_recurrence_eq_lem_320, one_mul]
    · have : α * β * (a + b) = β * (α * a) + α * (β * b) := by ring
      rw [this]; exact add_mem (mul_mem linear_recurrence_eq_lem_486 h4) (mul_mem h1 linear_recurrence_eq_lem_844)
  one_mem' := ⟨1, one_mem _, one_mem _, by simp, by simpa using one_mem (polynomial_rings_mem_of_mvpoly_poly_lem_112 T)⟩
  zero_mem' := ⟨1, one_mem _, one_mem _, by simp, by simpa using zero_mem (polynomial_rings_mem_of_mvpoly_poly_lem_112 T)⟩
  neg_mem' := by
    rintro a ⟨α, h1, h2, h3, h4⟩
    exact ⟨α, h1, h2, h3, by rw [mul_neg]; exact neg_mem h4⟩
variable {E : IntermediateField (CoreArithmeticNs98 T) L} {ev : mvpolyPolyDef_588 T →+* ℂ} {w : ValuationSubring ℂ}

lemma artin_galois_mem_of_val_lem_38 {k : ℕ} (hk : w.valuation (k : ℂ) = 1) {f : L} (h : k * f ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) : f ∈ PolynomialRingsNs1660 E ev w :=
  ⟨k, natCast_mem _ k, natCast_mem _ k, by rwa [CurveReduction.sum_mem_lem], h⟩
lemma artin_galois_le_lem_1480 {f : L} (h : f ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) : f ∈ PolynomialRingsNs1660 E ev w := artin_galois_mem_of_val_lem_38 (k := 1) (by simp) (by simpa using h)
lemma val_le_lem_220 {O : ValuationSubring L} (hT : ∀ i, T i ∈ O) (h : IsArtinGaloisPropPred116 T E ev w O) : PolynomialRingsNs1660 E ev w ≤ O.toSubring := by
  rintro f ⟨α, h1, h2, h3, h4⟩
  have a1 : O.valuation α = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (CurveReduction.artin_galois_iff_lem_48.1 h1 O hT))
    (not_lt.1 fun c => (h α h1 h2 c).ne h3)
  have := (O.valuation_le_one_iff _).2 (CurveReduction.artin_galois_iff_lem_48.1 h4 O hT)
  rw [map_mul, a1, one_mul] at this
  exact (O.valuation_le_one_iff _).1 this
lemma val_le_lem_78 (h : ArtinGaloisNs80 S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) {f a b : L} (hf : f ∈ PolynomialRingsNs1660 E ev w) (ha : a ∈ mvpolyPolyDef_588 T)
    (hb : b ∈ mvpolyPolyDef_588 T) (e : f * b = a) : w.valuation (val ev a) ≤ w.valuation (val ev b) := by
  obtain ⟨α, h1, -, h3, h4⟩ := hf
  have : val ev (α * a) = val ev (α * f * b) := by rw [mul_assoc, e]
  rw [CurveReduction.artin_galois_mem_lem_24 _ (CurveReduction.artin_galois_mem_lem_1018 h1) ha, CurveReduction.artin_galois_mem_lem_24 _ (CurveReduction.artin_galois_mem_lem_1018 h4) hb] at this
  have t := congrArg w.valuation this
  rw [map_mul, map_mul, h3, one_mul] at t
  rw [t]; exact mul_le_of_le_one_left' (matrix_linear_mem_of_coeff_lem h w hw h4)
lemma val_lt_lem_106 {O : ValuationSubring L} (hT : ∀ i, T i ∈ O) (h : IsArtinGaloisPropPred116 T E ev w O) {f : L} (hf : f ∈ PolynomialRingsNs1660 E ev w)
    (hE : f ∈ E) (hq : f ∈ mvpolyPolyDef_588 T) (h0 : O.valuation f < 1) : w.valuation (val ev f) < 1 := by
  obtain ⟨α, h1, h2, h3, h4⟩ := hf
  have := h _ h4 (mul_mem h2 hE) (by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (CurveReduction.artin_galois_iff_lem_48.1 h1 O hT))).trans_lt h0)
  rwa [CurveReduction.artin_galois_mem_lem_24 _ (CurveReduction.artin_galois_mem_lem_1018 h1) hq, map_mul, h3, one_mul] at this
lemma val_mem_lem_18 (h : ArtinGaloisNs80 S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) : IsLocalRing ↥(PolynomialRingsNs1660 E ev w ⊓ E.toSubring) := by
  have k : ∀ (f : ↥(PolynomialRingsNs1660 E ev w ⊓ E.toSubring)) α, α ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T → α ∈ E → α * f ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T →
      w.valuation (val ev (α * f)) = 1 → IsUnit f := fun f α h1 h2 h4 e => by
    have linear_recurrence_eq_lem_96 : (f : L) ≠ 0 := fun c => by simp [c] at e
    exact IsUnit.of_mul_eq_one ⟨(f : L)⁻¹, ⟨α * f, h4, mul_mem h2 f.2.2, e, by rwa [mul_inv_cancel_right₀ linear_recurrence_eq_lem_96]⟩,
      E.inv_mem f.2.2⟩ (Subtype.ext (mul_inv_cancel₀ linear_recurrence_eq_lem_96))
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => ?_
  obtain ⟨α, h1, h2, h3, h4⟩ := f.2.1
  rcases (matrix_linear_mem_of_coeff_lem h w hw h4).eq_or_lt with e | e
  · exact .inl (k f α h1 h2 h4 e)
  · have : α * ((1 - f : ↥(PolynomialRingsNs1660 E ev w ⊓ E.toSubring)) : L) = α - α * f := by push_cast; ring
    refine .inr (k _ α h1 h2 (this ▸ sub_mem h1 h4) ?_)
    rw [this, CurveReduction.artin_galois_mem_lem_14 _ (CurveReduction.artin_galois_mem_lem_1018 h1) (CurveReduction.artin_galois_mem_lem_1018 h4), Valuation.map_sub_eq_of_lt_left _ (h3 ▸ e), h3]
lemma mvpoly_poly_mem_lem_60 (σ : L ≃ₐ[CoreArithmeticNs98 T] L) (i : Fin (n + 1)) : σ (T i) = T i :=
  σ.commutes ⟨T i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
lemma core_arithmetic_mem_lem_746 {O : ValuationSubring L} (hO : CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O) (i : Fin (n + 1)) : T i ∈ O := by
  simpa using (hO (MvPolynomial.X i)).1
lemma artin_galois_mem_of_mvpoly_poly_lem_62 {O : ValuationSubring L} (hO : CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O) (σ : L ≃ₐ[CoreArithmeticNs98 T] L)
    (i : Fin (n + 1)) : T i ∈ mvpoly_poly_coeff_ne_zero_lem O σ := by
  change σ (T i) ∈ O
  rw [mvpoly_poly_mem_lem_60]; exact core_arithmetic_mem_lem_746 hO i

variable [IsAlgClosed L] [FiniteDimensional (CoreArithmeticNs98 T) E] {O : ValuationSubring L}
lemma matrix_linear_prop_lem_120 (H : CurveReduction.IsIdealPrimeValExistsPred) (h : ArtinGaloisNs80 S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) (hO : CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O)
    {f : L} (hE : f ∈ E) {k : ℕ} (hf : T 0 ^ k * f ∈ PolynomialRingsNs1660 E ev w)
    (ht : ∀ σ : L ≃ₐ[CoreArithmeticNs98 T] L, IsArtinGaloisPropPred116 T E ev w (mvpoly_poly_coeff_ne_zero_lem O σ) → σ f ∈ O) : f ∈ PolynomialRingsNs1660 E ev w := by
  obtain ⟨α, h1, h2, h3, h4⟩ := hf
  let φ : polynomial_rings_mem_of_mvpoly_poly_lem_112 T →+* w := (ev.comp (Subring.inclusion fun _ => CurveReduction.artin_galois_mem_lem_1018)).codRestrict w fun x => by
    have := matrix_linear_mem_of_coeff_lem h w hw x.2
    rw [CurveReduction.artin_galois_eq_lem_2930 _ (CurveReduction.artin_galois_mem_lem_1018 x.2)] at this
    exact (w.valuation_le_one_iff _).1 this
  have hm : ∀ (a : L) (ha : a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T), (⟨a, ha⟩ : polynomial_rings_mem_of_mvpoly_poly_lem_112 T) ∈ (IsLocalRing.maximalIdeal w).comap φ ↔
      w.valuation (val ev a) < 1 := fun a ha => by
    rw [CurveReduction.artin_galois_eq_lem_2930 _ (CurveReduction.artin_galois_mem_lem_1018 ha)]; exact w.valuation_lt_one_iff (φ ⟨a, ha⟩)
  have alg : Algebra.IsAlgebraic (CoreArithmeticNs98 T) L := h.basis.isAlgebraic_field
  have : IsAlgClosure (CoreArithmeticNs98 T) L := ⟨inferInstance, alg⟩
  obtain ⟨β, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := H n L T h.basis O E ((IsLocalRing.maximalIdeal w).comap φ) ⟨α * f, mul_mem h2 hE⟩ k
    inferInstance hO (by rw [mul_left_comm]; exact h4) fun ι hι => by
      let σ : L ≃ₐ[CoreArithmeticNs98 T] L := AlgEquiv.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
      have e : ∀ b : E, σ b = ι b := fun b => ι.liftNormal_commutes L b
      have mvpolyPolyDef_720 : IsArtinGaloisPropPred116 T E ev w (mvpoly_poly_coeff_ne_zero_lem O σ) := fun a ha abs_le_lem_1766 c =>
        (hm a ha).1 (hι ⟨a, abs_le_lem_1766⟩ ha (e ⟨a, abs_le_lem_1766⟩ ▸ (val_iff_lem_312 O _ a).1 c))
      rw [← e]
      change σ (α * f) ∈ O
      rw [map_mul]
      exact mul_mem (CurveReduction.artin_galois_iff_lem_48.1 h1 _ (artin_galois_mem_of_mvpoly_poly_lem_62 hO σ) : α ∈ mvpoly_poly_coeff_ne_zero_lem O σ) (ht σ mvpolyPolyDef_720)
  refine ⟨β * α, mul_mem linear_recurrence_eq_lem_486 h1, mul_mem β.2 h2, ?_, by rw [mul_assoc]; exact linear_recurrence_eq_lem_320⟩
  rw [CurveReduction.artin_galois_mem_lem_24 _ (CurveReduction.artin_galois_mem_lem_1018 linear_recurrence_eq_lem_486) (CurveReduction.artin_galois_mem_lem_1018 h1), map_mul, h3, mul_one]
  exact le_antisymm (matrix_linear_mem_of_coeff_lem h w hw linear_recurrence_eq_lem_486) (not_lt.1 fun c => linear_recurrence_eq_lem_500 ((hm _ linear_recurrence_eq_lem_486).2 c))
lemma artin_galois_mem_of_mvpoly_poly_lem_12 (H : CurveReduction.IsIdealPrimeValExistsPred) (h : ArtinGaloisNs80 S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) (hO : CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O)
    {z q : L} (hz : z ∈ PolynomialRingsNs1660 E ev w) (hq : q ∈ PolynomialRingsNs1660 E ev w) (e : T 0 = z * q) {f : L} (hE : f ∈ E) {k : ℕ}
    (hf : z ^ k * f ∈ PolynomialRingsNs1660 E ev w)
    (ht : ∀ σ : L ≃ₐ[CoreArithmeticNs98 T] L, O.valuation (σ z) < 1 → IsArtinGaloisPropPred116 T E ev w (mvpoly_poly_coeff_ne_zero_lem O σ) → σ f ∈ O) : f ∈ PolynomialRingsNs1660 E ev w := by
  refine matrix_linear_prop_lem_120 H h hw hO hE (k := k) ?_ fun σ mvpolyPolyDef_720 => ?_
  · rw [e, mul_pow, mul_right_comm]; exact mul_mem hf (pow_mem hq k)
  · have le := val_le_lem_220 (artin_galois_mem_of_mvpoly_poly_lem_62 hO σ) mvpolyPolyDef_720
    rcases ((O.valuation_le_one_iff (σ z)).2 (le hz)).eq_or_lt with c | c
    · have := (O.valuation_le_one_iff (σ (z ^ k * f))).2 (le hf)
      rwa [map_mul, map_pow, map_mul, map_pow, c, one_pow, one_mul, O.valuation_le_one_iff] at this
    · exact ht σ c mvpolyPolyDef_720
end

theorem artin_galois_mem_lem_688 (H : CurveReduction.IsIdealPrimeValExistsPred) : IsValExistsPred78 := by
  intro m n L _ _ _ S X Z T ξ ev N i₀ Q E _ O w ψ M h e prop_fld_264 h_step_hyp_27436 h_step_hyp_57740 hO hN hw ht
  have x : ∀ i, ξ i ∈ PolynomialRingsNs1660 E ev w := fun i => artin_galois_mem_of_val_lem_38 hN (h.hs i).1
  have q := CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 _ x Q
  have z0 : ξ i₀ ≠ 0 := left_ne_zero_of_mul (e ▸ h.basis.1.ne_zero 0)
  have abs_mem_lem_412 := pow_ne_zero M z0
  have := artin_galois_mem_of_mvpoly_poly_lem_12 H h hw hO (x i₀) q e (div_mem h_step_hyp_27436 (pow_mem prop_fld_264 M)) (k := M)
    (by rw [mul_div_cancel₀ _ abs_mem_lem_412]; exact artin_galois_le_lem_1480 h_step_hyp_57740) fun σ c mvpolyPolyDef_720 => by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_div₀, map_pow,
        div_le_one₀ (pow_pos (by simpa [zero_lt_iff] using z0) M)]
      refine (ht σ c mvpolyPolyDef_720).trans (pow_le_pow_left₀ zero_le' ?_ M)
      rw [← mvpoly_poly_mem_lem_60 σ 0, e, map_mul, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (val_le_lem_220 (artin_galois_mem_of_mvpoly_poly_lem_62 hO σ) mvpolyPolyDef_720 q))
  have r := val_le_lem_78 h hw this (CurveReduction.artin_galois_mem_lem_1018 h_step_hyp_57740) (pow_mem (mvpoly_poly_mem_lem_266 h i₀) M) (div_mul_cancel₀ _ abs_mem_lem_412)
  rwa [CurveReduction.artin_galois_eq_zero_lem_8 _ (mvpoly_poly_mem_lem_266 h i₀), h.mvpoly_poly_eq_lem_994, map_pow] at r

theorem artin_galois_lt_lem_884 (artin_galois_eq_lem_9628 : IsPolynomialRingsExistsPred418) (deg : IsArtinGaloisExistsPred578) (H : CurveReduction.IsIdealPrimeValExistsPred) (sys : IsCoreArithmeticLtPred76) : IsMvpolyPolyPrimeNeZeroPred16 := by
  intro g M m n hM L _ _ _ I c₀ t τ τ' S X Z T ξ ev N l G v v' w O D hl ho ok gt z0 hN hw mm hO hz mvpolyPolyDef_720 ex
  have M0 : 0 < M := hM.2.1.choose_spec.1.1
  have h := D.mod
  obtain ⟨_, hs⟩ := artin_galois_eq_lem_9628 g M m n hM.1 M0
  obtain ⟨hζ, hU, -⟩ := hs L I c₀ S X Z T ξ ev N l G h D.two ho ok
  obtain ⟨_, hd⟩ := deg g M m n hM
  have fd := (hd L I c₀ S X Z T ξ ev N l G h D.two hl.pos ok).1
  obtain ⟨v2, finrank_log_ne_zero_of_inf_place_lem⟩ := artin_galois_le_lem_2382 w.valuation (by simpa using abs_ne_zero_lem_220 w.valuation 2) (abs_ne_zero_lem_220 w.valuation N) hN
  have polynomial_rings_eq_of_inj_prod_lem : w.valuation ((2 ^ g * N : ℕ) : ℂ) = 1 := by push_cast; rw [map_mul, map_pow, v2, finrank_log_ne_zero_of_inf_place_lem]; simp
  have matrixLinearDef_936 : 2 ^ g * N ≠ 0 := by have := h.pos; positivity
  have x : ∀ i, ξ i ∈ PolynomialRingsNs1660 (G.K T ξ) ev w := fun i => artin_galois_mem_of_val_lem_38 finrank_log_ne_zero_of_inf_place_lem (h.hs i).1
  have u1 : ∀ a, G.U a ∈ PolynomialRingsNs1660 (G.K T ξ) ev w := fun a => artin_galois_mem_of_val_lem_38 polynomial_rings_eq_of_inj_prod_lem (by push_cast; exact (hU a).1)
  have core_arithmetic_eq_lem_20322 : ∀ a, G.U' a ∈ PolynomialRingsNs1660 (G.K T ξ) ev w := fun a => artin_galois_mem_of_val_lem_38 polynomial_rings_eq_of_inj_prod_lem (by push_cast; exact (hU a).2)
  have witt_subspace_eq_lem_336 : ∀ a, G.U a ∈ mvpolyPolyDef_588 T := fun a => witt_subspace_mem_lem_138 matrixLinearDef_936 (by push_cast; exact (hU a).1)
  have core_arithmetic_exists_lem_182 : ∀ a, G.U' a ∈ mvpolyPolyDef_588 T := fun a => witt_subspace_mem_lem_138 matrixLinearDef_936 (by push_cast; exact (hU a).2)
  have h_step_hyp_17430 : ∀ i, ξ i ∈ G.K T ξ := fun i => IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
  have e1 : ∀ a, G.U a ∈ G.K T ξ := fun a => IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, rfl⟩))
  have e2 : ∀ a, G.U' a ∈ G.K T ξ := fun a => IntermediateField.subset_adjoin _ _ (.inr ⟨a, rfl⟩)
  have tot_deg_exists_of_mvpoly_poly_lem_8 := mvpoly_poly_mem_lem_266 h
  rcases t with ⟨T', c₁⟩ | ⟨Z', a', c₁⟩
  · obtain ⟨γ, pm, k, hk⟩ := ex rfl
    refine ⟨γ, pm, ⟨k, hk⟩, mm γ pm ⟨k, fun y => ?_⟩⟩
    have := val_lt_lem_106 (core_arithmetic_mem_lem_746 hO) mvpolyPolyDef_720 (sub_mem (u1 y) (mul_mem (pow_mem (x _) k) (core_arithmetic_eq_lem_20322 _)))
      (sub_mem (e1 y) (mul_mem (pow_mem (h_step_hyp_17430 _) k) (e2 _))) (sub_mem (witt_subspace_eq_lem_336 y) (mul_mem (pow_mem (tot_deg_exists_of_mvpoly_poly_lem_8 _) k) (core_arithmetic_exists_lem_182 _))) (hk y)
    rwa [CurveReduction.artin_galois_mem_lem_14 _ (witt_subspace_eq_lem_336 y) (mul_mem (pow_mem (tot_deg_exists_of_mvpoly_poly_lem_8 _) k) (core_arithmetic_exists_lem_182 _)), CurveReduction.artin_galois_mem_lem_24 _ (pow_mem (tot_deg_exists_of_mvpoly_poly_lem_8 _) k) (core_arithmetic_exists_lem_182 _),
      CurveReduction.artin_galois_eq_zero_lem_8 _ (tot_deg_exists_of_mvpoly_poly_lem_8 _), h.mvpoly_poly_eq_lem_994, (gt.2 _).1, (gt.2 _).2] at this
  · obtain ⟨N', s, hs, matrixLinearDef_216, hq⟩ := mm
    refine ⟨N', s, hs, matrixLinearDef_216, fun a => ?_⟩
    obtain ⟨-, a0, -, -, -, IsConvexMeasureExistsPred82, hρ, -⟩ := D.ty
    obtain ⟨Q, -, coreArithmeticDef_482⟩ := D.div
    obtain ⟨hτ, -, n0, -, -, rat⟩ := ok.loc
    obtain ⟨S0, MatrixLinearNs996⟩ := artin_galois_prop_lem_422 sys hl.ne_zero hτ n0
    have S1 : WittSubspaceNs1120 (2 * l) G.ζ G.U := matrix_linear_prop_of_inj_lem_34 G.j G.j.injective (by
      simpa only [ok.root, fun a => (ok.sys a).1] using S0)
    have WittSubspaceWeightNs10 : PolynomialRingsNs300 (2 * l) G.U := fun a => (MatrixLinearNs996 a).imp fun m hm c => hm (by rw [← (ok.sys _).1, c, map_zero])
    have submoduleZmodSubmoduleDef : ξ I.z ≠ 0 := fun c => z0 (by rw [← h.mvpoly_poly_eq_lem_994, c, CurveReduction.artin_galois_eq_zero_lem_6])
    have := val_mem_lem_18 (E := G.K T ξ) h hw
    let ι := {φ : G.K T ξ →ₐ[CoreArithmeticNs98 T] L // ∃ σ : L ≃ₐ[CoreArithmeticNs98 T] L, tensor_liouville_le_lem_2 (G.K T ξ) σ = φ ∧ O.valuation (σ (ξ I.z)) < 1 ∧
      IsArtinGaloisPropPred116 T (G.K T ξ) ev w (mvpoly_poly_coeff_ne_zero_lem O σ)}
    choose σ s1 s2 witt_subspace_eq_lem_2272 using fun i : ι => i.2
    have : Nonempty ι := ⟨⟨_, 1, rfl, hz, mvpolyPolyDef_720⟩⟩
    obtain ⟨η, D', k, CoreArithmeticNs646, f, f1, f2, linear_recurrence_eq_lem_96, coreArithmeticDef_570⟩ := matrix_linear_prop_of_matrix_det_lem_96 S1 WittSubspaceWeightNs10 (by exact_mod_cast ho)
      (PolynomialRingsNs1660 (G.K T ξ) ev w ⊓ (G.K T ξ).toSubring) two_ne_zero
      ⟨artin_galois_mem_of_val_lem_38 (k := 2) (by simpa using v2) (by simpa using one_mem (polynomial_rings_mem_of_mvpoly_poly_lem_112 T)), (G.K T ξ).inv_mem (ofNat_mem _ 2)⟩
      submoduleZmodSubmoduleDef a0 (fun a => ⟨u1 a, e1 a⟩) (fun V hV c hc => by
        obtain ⟨c', e, he⟩ := artin_galois_exists_lem_40 sys (dvd_trans (by norm_num) hM.1) M0 hl.ne_zero c
        have eq : G.U ((l : ℤ) • c) = G.ζ e * ξ (I.u c') := G.j.injective (by
          rw [map_mul, ok.root, (ok.sys _).1, he _ hτ _ n0, ← (rat c').1])
        have nz : c' ∉ Z' := fun m => hc (by rw [eq, IsConvexMeasureExistsPred82 c' m, mul_zero])
        refine ⟨a' c', ?_⟩
        rw [eq, map_mul, core_arithmetic_eq_lem_13824 _ S1 (by have := hl.pos; omega), one_mul, ← map_pow, (hρ c' nz).1, map_mul, map_pow,
          val_eq_lem_172 V (hV ⟨x _, h_step_hyp_17430 _⟩) (hV ⟨x _, h_step_hyp_17430 _⟩) (hρ c' nz).2, mul_one, zpow_natCast])
      (fun i : ι => mvpoly_poly_coeff_ne_zero_lem O (σ i)) (fun i => le_trans inf_le_left (val_le_lem_220 (artin_galois_mem_of_mvpoly_poly_lem_62 hO _) (witt_subspace_eq_lem_2272 i)))
      (fun i => (val_iff_lem_312 O _ _).2 (s2 i)) (fun f k hf hi => by
        have artinGaloisDef_1418 : f ∈ G.K T ξ := by
          have := (G.K T ξ).div_mem hf.2 (pow_mem (h_step_hyp_17430 I.z) k)
          rwa [mul_div_cancel_left₀ _ (pow_ne_zero k submoduleZmodSubmoduleDef)] at this
        refine ⟨artin_galois_mem_of_mvpoly_poly_lem_12 H h hw hO (x _) (CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 _ x Q) coreArithmeticDef_482 artinGaloisDef_1418 hf.1 fun ρ c t => ?_, artinGaloisDef_1418⟩
        have e : σ ⟨_, ρ, rfl, c, t⟩ f = ρ f := DFunLike.congr_fun (s1 ⟨_, ρ, rfl, c, t⟩) ⟨f, artinGaloisDef_1418⟩
        rw [← e]; exact hi _) ((4 : ℤ) • a)
    have le := val_le_lem_220 (core_arithmetic_mem_lem_746 hO) mvpolyPolyDef_720
    refine ⟨η, D', k, ⟨CoreArithmeticNs646, ?_⟩, hq a η D' k ⟨CoreArithmeticNs646, ?_⟩⟩
    · rw [← map_pow, ← coreArithmeticDef_570, map_mul, map_pow, val_eq_lem_172 O (le f1.1) (le f2.1) (mul_inv_cancel₀ linear_recurrence_eq_lem_96), one_mul]
    · have mvpoly_poly_eq_lem_1986 := val_le_lem_78 h hw f1.1 (pow_mem (witt_subspace_eq_lem_336 _) D') (pow_mem (tot_deg_exists_of_mvpoly_poly_lem_8 _) k) coreArithmeticDef_570
      have polynomial_rings_eq_lem_4406 := val_le_lem_78 h hw f2.1 (pow_mem (tot_deg_exists_of_mvpoly_poly_lem_8 I.z) k) (pow_mem (witt_subspace_eq_lem_336 ((4 : ℤ) • a + (2 * l : ℤ) • η)) D')
        (by rw [← coreArithmeticDef_570, inv_mul_cancel_left₀ linear_recurrence_eq_lem_96])
      have := le_antisymm mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
      rwa [CurveReduction.artin_galois_eq_zero_lem_8 _ (witt_subspace_eq_lem_336 _), CurveReduction.artin_galois_eq_zero_lem_8 _ (tot_deg_exists_of_mvpoly_poly_lem_8 _), h.mvpoly_poly_eq_lem_994, (gt.2 _).1, map_pow, map_pow] at this

end MatrixLinearNs2372.CoreArithmeticInjNs
