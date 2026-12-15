import Proofs.PolynomialRings.UniformBoundsMatrixLinearNs556
import Proofs.ArtinGalois.ArtinGaloisNs2750ArtinGaloisLe
import Proofs.PolynomialRings.ArtinGaloisNs2274MatrixLinearEq
import Proofs.ArtinGalois.ArtinGaloisNs1020LinIndepEq
import Proofs.PolynomialRings.PolynomialRingsNs2042MatrixLinearNs24
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs454.C
open IntermediateField Set UniformBounds
variable {k F K L σ : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K]

theorem deriv_norm_eventually_lem {O : ValuationSubring K} (d : IsDiscreteValuationRing O) (π : O) : Irreducible π ↔ MatrixLinearNs1134 O π.1 := by
  have e : ∀ a : O, a ∈ Ideal.span {π} ↔ O.valuation a ≤ O.valuation π := fun a =>
    Ideal.mem_span_singleton'.trans ((exists_congr fun c => Subtype.ext_iff).trans (O.valuation_le_iff _ _).symm)
  refine ⟨fun h => ?_, fun h => (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2 (Ideal.ext fun a =>
    (O.valuation_lt_one_iff a).trans (Iff.trans ⟨h.2.2 a, fun l => l.trans_lt h.2.1⟩ (e a).symm))⟩
  have m := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 h
  exact ⟨fun z => h.ne_zero (Subtype.ext z), (O.valuation_lt_one_iff π).1 (m.ge ((e π).2 le_rfl)),
    fun a l => (e ⟨a, (O.valuation_le_one_iff a).1 l.le⟩).1 (m.le ((O.valuation_lt_one_iff _).2 l))⟩

theorem coeffSumDef_2 {n : ℕ} (D : Fin n → Derivation k K K) (μ : ValuationSubring K → ℕ) (m : ℕ) (g : K) : UniformPoints2.PolynomialRingsNs2042.MatrixLinearNs24 D μ m g ↔ MatrixLinearNs556 D μ m (fun _ => 1) g := by
  refine ⟨fun h O o π u => ?_, fun h O d o π i => ?_⟩
  · obtain ⟨v, q⟩ := h O o.1 o.2 ⟨π, (O.valuation_le_one_iff π).1 u.2.1.le⟩ ((deriv_norm_eventually_lem o.1 _).2 u)
    exact ⟨fun i => v i, fun i => (v i).2, q.trans_eq (one_mul _).symm⟩
  · obtain ⟨v, a, q⟩ := h O ⟨d, o⟩ π ((deriv_norm_eventually_lem d π).1 i)
    exact ⟨fun i => ⟨v i, a i⟩, q.trans_eq (one_mul _)⟩

theorem convexMeasureDef_26 (q : Type) {Ω R : Type} [Field q] [Field Ω] [Field R] [Algebra q Ω] [Algebra Ω R] (f : ArtinGaloisNs Ω R) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 Ω R) {A : Set R} (coreArithmeticDef_1330 : A.Finite) :
    ∃ (Ω₀ : IntermediateField q Ω) (R₀ : IntermediateField Ω₀ R), (∀ a ∈ A, a ∈ R₀) ∧ WittSubspaceNs64 Ω R₀.val ∧ ArtinGaloisNs q Ω₀ ∧ ArtinGaloisNs Ω₀ R₀ ∧ CoreArithmeticNs184 Ω₀ R₀ := by
  let _ : Algebra q R := ((algebraMap Ω R).comp (algebraMap q Ω)).toAlgebra
  have : IsScalarTower q Ω R := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s, G, fs, mvpolyPolyAbsDef_50, aG, top, tr⟩ := ArtinGaloisNs2274.finrank_exists_of_card_abs_lem f coreArithmeticDef_1330
  obtain ⟨R₁, f₁, hs, hG⟩ : ∃ R₁ : IntermediateField q R, R₁.FG ∧ (∀ x ∈ s, algebraMap Ω R x ∈ R₁) ∧ ∀ a ∈ G, a ∈ R₁ :=
    ⟨adjoin q (algebraMap Ω R '' s ∪ G), fg_adjoin_of_finite ((fs.image _).union mvpolyPolyAbsDef_50), fun x m => subset_adjoin _ _ (.inl ⟨x, m, rfl⟩), fun a m => subset_adjoin _ _ (.inr m)⟩
  obtain ⟨Ω₀, h₀⟩ : ∃ Ω₀ : IntermediateField q Ω, ∀ x, x ∈ Ω₀ ↔ algebraMap Ω R x ∈ R₁ := ⟨R₁.comap (IsScalarTower.toAlgHom q Ω R), fun _ => Iff.rfl⟩
  refine ⟨Ω₀, adjoin Ω₀ G, fun a m => subset_adjoin _ _ (aG m), ⟨top_unique (top.ge.trans (adjoin.mono _ _ _ fun a m => ⟨⟨a, subset_adjoin _ _ m⟩, rfl⟩)),
    tr Ω₀ fun x m => ⟨⟨x, (h₀ x).2 (hs x m)⟩, rfl⟩⟩, ?_, ArtinGaloisNs2274.polynomial_rings_eq_lem_5500 mvpolyPolyAbsDef_50, fun a al => ?_⟩
  · have l : Ω₀.map (IsScalarTower.toAlgHom q Ω R) ≤ R₁ := by
      rintro _ ⟨x, m, rfl⟩
      exact (h₀ x).1 m
    have := essFiniteType_iff.2 (GT.ArtinGaloisNs1020.artin_galois_eq_lem_6846 l f₁)
    exact fg_top_iff.2 (Algebra.EssFiniteType.of_surjective (Ω₀.equivMap (IsScalarTower.toAlgHom q Ω R)).symm.toAlgHom (AlgEquiv.surjective _))
  · obtain ⟨x, hx⟩ := mem_bot.1 (polynomial_rings_eq_lem_2166 a ((al.algebraMap (A := R)).tower_top Ω))
    have m : (a : R) ∈ R₁ := ArtinGaloisNs2750.artin_galois_le_lem_1782 (RingHom.id R) R₁.toSubfield (fun c => (h₀ c.1).1 c.2) hG a.2
    exact mem_bot.2 ⟨⟨x, (h₀ x).2 (hx.symm ▸ m)⟩, Subtype.ext hx⟩

theorem ArtinGaloisStruct2 [Finite σ] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] {j : K →ₐ[k] L} (fr : WittSubspaceNs64 F j) (z : σ → K) :
    IsTranscendenceBasis k z ↔ IsTranscendenceBasis F (j ∘ z) :=
  ⟨fun t => (CoreArithmeticNs3646.polynomial_rings_prop_lem_1586 j t fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (CoreArithmeticNs3646.mvpoly_poly_exists_of_ideal_prime_lem j t fr.1), fun t =>
    (AlgebraicIndependent.of_comp j (t.1.restrictScalars (algebraMap k F).injective)).isTranscendenceBasis_of_trdeg_le_of_finite (fr.2.symm.trans t.cardinalMk_eq_trdeg.symm).le⟩

theorem triv (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 k K) {U : Submodule k K} (al : Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'}) K)
    (h : U = ⊥ ∨ U.FG ∧ ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U) (E : IntermediateField k K) : E = ⊤ := by
  have i : ∀ g ∈ U, g ∈ (⊥ : IntermediateField k K) := fun g m => by
    by_cases z : U = ⊥
    · rw [show g = 0 from (Submodule.mem_bot k).1 (z.le m)]
      exact zero_mem _
    · exact polynomial_rings_eq_lem_2166 g (isIntegral_of_smul_mem_submodule U z (h.resolve_left z).1 g ((h.resolve_left z).2 g m)).isAlgebraic
  rw [show adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'} = ⊥ from le_bot_iff.1 (adjoin_le_iff.2 (by
    rintro _ ⟨g, m, g', m', rfl⟩
    exact div_mem (i g m) (i g' m')))] at al
  exact top_unique fun a _ => bot_le (a := E) (polynomial_rings_eq_lem_2166 a ((Algebra.IsAlgebraic.trans k (⊥ : IntermediateField k K) K).isAlgebraic a))

theorem abelian_heights_le_lem_14 (n B m l : ℕ) (e : B = 2 ^ 2 ^ (n + 10)) (h : l ≤ B) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : (n + 2) * (l + 1) ^ 2 ≤ m := by
  have a : n + 10 < B := e ▸ Nat.lt_two_pow_self.trans Nat.lt_two_pow_self
  have b : 2 ^ 2 ^ (n + 12) = B ^ 2 ^ 2 := by rw [e, ← pow_mul, ← pow_add]
  rw [b] at hm
  clear e b
  refine le_trans ?_ hm
  calc (n + 2) * (l + 1) ^ 2 ≤ B * (2 * B) ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    _ = 4 * B ^ 3 := by ring
    _ ≤ B * B ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = B ^ 2 ^ 2 := by ring

theorem polynomial_rings_exists_lem [CharZero k] [Fintype σ] [DecidableEq σ] (matrix_linear_eq_lem_10120 : IsSubmoduleIffPred4) (core_arithmetic_eq_of_matrix_lem_476 : CoreArithmeticNs2850) {z y : σ → K} {D : σ → Derivation k K K} (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 z D) {μ : ValuationSubring K → ℕ} {T : Finset K}
    (hT : ∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) {l : ℕ} (convexMeasureDef_642 : 0 < l) (ty : IsTranscendenceBasis k y) {g : K} (matrixLinearDef_936 : g ≠ 0) (h : ∀ a ∈ insert 1 (range y), MatrixLinearNs556 D μ l (fun _ => 1) (g * a)) :
    ∃ w > 0, ∃ G ≠ 0, ∀ a ∈ insert 1 (range y), MatrixLinearNs556 D (fun O => if μ O = 0 then w else μ O) w (fun _ => 1) (G * a) := by
  have g1 : MatrixLinearNs556 D μ l (fun O => (ht y O)⁻¹) g := fun O o π u => by
    obtain ⟨β, m, h_ne_zero_hyp_1158, e⟩ := val_exists_lem_122 (b := y) (O := O)
    have := (h β m O o π u).smul (g' := β⁻¹) (γ' := (ht y O)⁻¹) (by rw [map_inv₀, e, mul_one])
    rwa [mul_comm g β, mul_assoc, inv_mul_cancel_left₀ h_ne_zero_hyp_1158] at this
  have tensorPower : ∀ a ∈ insert 1 (range y), ∀ e : ℕ, MatrixLinearNs556 D μ ((e + 1) * l) (fun O => (ht y O)⁻¹ ^ e) (g * a * g ^ e) := fun a m e => by
    induction e with
    | zero => simpa only [zero_add, one_mul, pow_zero, mul_one] using h a m
    | succ e ih =>
      rw [add_mul (e + 1), one_mul]
      simp only [pow_succ, ← mul_assoc]
      exact ((matrix_linear_eq_lem_10120 k K polynomial_rings_iff_lem_218.fg σ z D polynomial_rings_iff_lem_218 μ _ _).2.2 _ ih).1 l _ g g1
  obtain ⟨d, d0, e, hd⟩ := core_arithmetic_eq_of_matrix_lem_476 k K σ T y Subtype.val fun i => ty.isAlgebraic_field.isAlgebraic _
  obtain ⟨w, primeSpectrumIdealPrimeSpectrumDef_10⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos e.succ_pos convexMeasureDef_642).ne'
  refine ⟨w + 1, w.succ_pos, d * g * g ^ e, mul_ne_zero (mul_ne_zero d0 matrixLinearDef_936) (pow_ne_zero _ matrixLinearDef_936), fun a m O o π u => ?_⟩
  have q := (tensorPower a m e O o π u).smul (g' := d) (γ' := (ht (Subtype.val : T → K) O)⁻¹) (by
    beta_reduce
    rw [inv_pow, mul_inv_le_iff₀ (pow_pos (val_le_lem_114 y O) e), le_inv_mul_iff₀' (val_le_lem_114 _ O)]
    exact hd O o.2)
  rw [show (e + 1) * l = w + 1 from primeSpectrumIdealPrimeSpectrumDef_10, ← mul_assoc, show d * (g * a * g ^ e) = d * g * g ^ e * a by ring] at q
  beta_reduce
  split_ifs with z0
  · obtain ⟨t, coreArithmeticDef_1746, h_mem_hyp_1224⟩ : ∃ t ∈ T, t ∉ O := by
      by_contra! c
      exact zero_ne_one (z0.symm.trans (hT O c))
    have t1 : 1 < O.valuation t := not_le.1 fun c => h_mem_hyp_1224 ((O.valuation_le_one_iff t).1 c)
    have t2 := u.2.2 t⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ t1)
    rw [map_inv₀] at t2
    have r := q.smul (g' := π⁻¹) (γ' := 1) (by
      rw [map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 ((map_ne_zero _).2 u.1)), mul_one]
      exact (inv_anti₀ (one_pos.trans t1) (val_le_lem_190 (Subtype.val : T → K) O ⟨t, coreArithmeticDef_1746⟩)).trans t2)
    rw [z0, ceilDiv_zero, Nat.sub_zero, pow_succ' π, mul_left_comm, inv_mul_cancel_left₀ u.1] at r
    rwa [show (w + 1) ⌈/⌉ (w + 1) = 1 from (congrArg (· ⌈/⌉ (w + 1)) (mul_one (w + 1)).symm).trans (smul_ceilDiv w.succ_pos 1), Nat.add_sub_cancel]
  · exact q.mono ((inv_le_one₀ (val_le_lem_114 _ O)).2 (artin_galois_le_lem_100 _ O))

end UniformPoints2.ArtinGaloisNs454.C
