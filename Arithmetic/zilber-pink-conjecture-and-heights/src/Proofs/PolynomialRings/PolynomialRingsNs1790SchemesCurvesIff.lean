import Proofs.PolynomialRings.PolynomialRingsNs1790ComplexAnalytic130
import Proofs.PolynomialRings.HComplexAnalytic104

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.PolynomialRingsNs1790
open MvPolynomial PureShimura.H.PolynomialRingsNs296 PureShimura.H.ArtinGaloisNs2130 PureShimura.PolynomialRingsNs280 MatrixLinearNs2372.CurveReduction
open PureShimura.N (CoreArithmeticNs1748 ArtinGaloisNs846)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {ζ : ℂ} {m l Y n : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]

def up (T : Fin 1 ⊕ Fin n → L) (E : ℕ) : Fin 1 ⊕ Fin n → L := Sum.elim (fun _ => T (.inl 0) ^ E) fun r => T (.inr r)
section
variable {T : Fin 1 ⊕ Fin n → L} {E : ℕ}
theorem schemes_curves_iff_lem_34 (s) : up T E s ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := by
  rcases s with s | s
  exacts [pow_mem (artin_galois_mem_lem_346 T _) E, artin_galois_mem_lem_346 T _]
theorem matrix_linear_iff_of_matrix_lem_58 (PolynomialRingsNs1206 : 0 < E) (s) : T s ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 (up T E) := by
  rcases s with s | s
  exacts [Subsingleton.elim 0 s ▸ val_mem_lem_74 PolynomialRingsNs1206 (artin_galois_mem_lem_346 (up T E) (.inl 0)), artin_galois_mem_lem_346 (up T E) (.inr s)]
theorem polynomial_rings_lt_lem_96 (PolynomialRingsNs1206 : 0 < E) (g : L ≃ₐ[CoreArithmeticNs98 (up T E)] L) (a : L) (h : a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) : g a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T :=
  polynomial_rings_lt_lem_250 (.id L) schemes_curves_iff_lem_34 (abs_lt_lem_536 (g : L →+* L) (artin_galois_eq_lem_5568 g) (polynomial_rings_lt_lem_250 (.id L) (matrix_linear_iff_of_matrix_lem_58 PolynomialRingsNs1206) h))
theorem polynomial_rings_exists_lem_372 (PolynomialRingsNs1206 : 0 < E) (hT : IsTranscendenceBasis ℚ T) : IsTranscendenceBasis ℚ (up T E) := core_arithmetic_prop_lem_1400 hT fun s => artin_galois_mem_lem_1018 (matrix_linear_iff_of_matrix_lem_58 PolynomialRingsNs1206 s)
theorem val_lt_lem_128 (PolynomialRingsNs1206 : 0 < E) (hT : IsTranscendenceBasis ℚ T) {F : Type} [Field F] (φ : polynomial_rings_mem_of_mvpoly_poly_lem_112 T →+* F) (s : F →+* F)
    (h : ∀ r, s (val φ (up T E r)) = val φ (up T E r)) : ∃ g : L ≃ₐ[CoreArithmeticNs98 (up T E)] L, ∀ b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T, s (val φ b) = val φ (g b) := by
  have := (polynomial_rings_exists_lem_372 PolynomialRingsNs1206 hT).isAlgebraic_field
  obtain ⟨g, hg⟩ := PureShimura.N.artin_galois_exists_lem_626 (polynomial_rings_lt_lem_96 PolynomialRingsNs1206) φ (s.comp φ) fun b ⟨k, e⟩ => by
    obtain ⟨f, hf⟩ := (mvpoly_poly_val_eq_lem (polynomial_rings_exists_lem_372 PolynomialRingsNs1206 hT).1).matrix_linear_mem_lem_874 (b := k) (e ▸ poly_coeff_iff_lem_4.1 (polynomial_rings_lt_lem_250 (.id L) (matrix_linear_iff_of_matrix_lem_58 PolynomialRingsNs1206) b.2))
    rw [← matrix_linear_eq_lem_10 φ, ← matrix_linear_eq_lem_10 (s.comp φ), ← e, ← hf]
    exact (mvpoly_poly_mem_lem_304 φ schemes_curves_iff_lem_34 f).trans (.trans (by simp only [val_lt_lem_80, h]) (mvpoly_poly_mem_lem_304 _ schemes_curves_iff_lem_34 f).symm)
  exact ⟨g, fun b hb => by rw [artin_galois_eq_lem_2930 φ hb, artin_galois_eq_lem_2930 φ (polynomial_rings_lt_lem_96 PolynomialRingsNs1206 g b hb)]; exact hg ⟨b, hb⟩⟩
end

structure AbelianHeightsNs16 (Λ : CoreArithmeticNs428 C ζ m l Y) (c₀ : Fin (C.r 3)) (p : IsPolynomialRingsEqPred490 D.n ℝ) (Ψ : Finset K) (t : Fin n → K) (N e M ν : ℕ) (a : K → ℕ)
    (i : K →+* L) (J : L →+* ℂ) (T : Fin 1 ⊕ Fin n → L) (u : Option (Fin (C.r 3)) → L) (V : Λ.A → L) : Prop where
  hm : IsMvpolyPolyExistsPred98
  hz : IsArtinGaloisMemPred14 C ζ
  hp : p ∈ D.X
  p0 : C.θ 3 p c₀ ≠ 0
  tow : CoreArithmeticNs786 Ψ N e a t
  bas : IsTranscendenceBasis ℚ T
  mon : ∀ r, i (t r) = T (.inl 0) ^ (e * Nat.card Λ.G * a (t r)) * T (.inr r)
  M0 : 0 < M
  e0 : 0 < e * Nat.card Λ.G
  ju : ∀ o, J (u o) = mvpolyPolyDef_1280 C ζ c₀ p o ∧ (u o = 0 ∨ ∃ ψ ∈ Ψ, M * u o = i ψ)
  hasDerivDef_10 : ∀ x, J (V x) = Λ.U c₀ p x ∧ ν * V x ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T
variable {Λ : CoreArithmeticNs428 C ζ m l Y} {c₀ : Fin (C.r 3)} {p : IsPolynomialRingsEqPred490 D.n ℝ} {Ψ : Finset K} {t : Fin n → K} {N e M ν : ℕ} {a : K → ℕ}
  {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  (S : AbelianHeightsNs16 Λ c₀ p Ψ t N e M ν a i J T u V) {W : ValuationSubring L}
include S

theorem AbelianHeightsNs16.arithmeticAction (ι : L →+* L) (h : ∀ ψ ∈ Ψ, ι (i ψ) = i ψ) : ∃ g, ∀ x, ι (V x) = Λ.absDef_436 g V x := by
  have v : ∀ y, val ((J.comp ι).comp (⊤ : Subring L).subtype) y = J (ι y) := fun y => artin_galois_eq_lem_2930 _ (Subring.mem_top y)
  refine (spec S.hm S.hz Λ S.hp S.p0 S.hp S.p0 J (fun o => (S.ju o).1) (fun x => (S.hasDerivDef_10 x).1) _ (fun _ => Subring.mem_top _)
    (fun _ => Subring.mem_top _) fun o => (v _).trans (.trans (congrArg J ?_) (S.ju o).1)).imp fun g e x =>
      J.injective (((v _).symm.trans (e x)).trans (S.hasDerivDef_10 _).1.symm)
  obtain e | ⟨ψ, b, e⟩ := (S.ju o).2
  · rw [e, map_zero]
  · exact mul_left_cancel₀ (Nat.cast_ne_zero.2 S.M0.ne') (by rw [e, ← h ψ b, ← e, map_mul, map_natCast])
theorem AbelianHeightsNs16.polynomial_rings_mem_lem_324 (r) : i (t r) ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := S.mon r ▸ mul_mem (pow_mem (artin_galois_mem_lem_346 T _) _) (artin_galois_mem_lem_346 T _)
theorem AbelianHeightsNs16.card_mem_lem_28 {ψ} (h : ψ ∈ Ψ) : N * i ψ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := by simpa using polynomial_rings_lt_lem_250 i S.polynomial_rings_mem_lem_324 (S.tow.2.2.1 ψ h)
theorem AbelianHeightsNs16.polynomial_rings_mem_of_card_lem (ι : L ≃+* L) (h : ∀ s, ι (up T (e * Nat.card Λ.G) s) = up T (e * Nat.card Λ.G) s) (r) : ι (i (t r)) = i (t r) := by
  rw [S.mon, pow_mul, map_mul, map_pow]
  exact congrArg₂ (· ^ _ * ·) (h (.inl 0)) (h (.inr r))
theorem AbelianHeightsNs16.polynomial_rings_mem_lem_416 (ι : L ≃+* L) (h : ∀ r, ι (i (t r)) = i (t r)) (P : L → Prop) (mul : ∀ x ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T, ∀ y ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T, P x → P (x * y))
    (h1 : ∀ ψ ∈ Ψ, P (ι (N * i ψ) - N * i ψ)) (h2 : ∀ ψ ∈ Ψ, ¬ P (N * (N * i ψ))) : ∀ ψ ∈ Ψ, ι (i ψ) = i ψ := by
  refine ((S.tow.2.2.2 L i).1 ι h).2.resolve_right fun ⟨ψ, b, ψ', b', c, d, e⟩ => h2 ψ' b' ?_
  have := mul _ (sub_mem (by simpa using polynomial_rings_lt_lem_250 (ι.toRingHom.comp i) (fun r => (h r).symm ▸ S.polynomial_rings_mem_lem_324 r) (S.tow.2.2.1 ψ b)) (S.card_mem_lem_28 b)) _
    (polynomial_rings_lt_lem_250 i S.polynomial_rings_mem_lem_324 d) (h1 ψ b)
  rwa [map_mul, map_natCast, ← mul_sub, mul_assoc, e] at this

theorem AbelianHeightsNs16.polynomial_rings_eq_zero_of_inj_lem_4 (polynomial_rings_prop_of_mvpoly_poly_lem_814 : PureShimura.N.IsValProdExistsPred2) (hψ : ∀ O, CoreArithmeticNs1748 (mvpolyPolyDef_146 T) W O → ∀ ψ ∈ Ψ, ∃ k, O.valuation (i ψ) = O.valuation (T (.inl 0)) ^ k) {NF : ℕ}
    (fr : ∀ O : ValuationSubring ℂ, O.valuation (NF : ℂ) = 1 → (∀ c, linear_recurrence_le_lem (C.θ 3) c₀ p c ∈ O) →
      (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ p c) = 1) →
      ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ p (a, ω) - Λ.U c₀ p (a, ω')) < 1) → ω = ω')
    (un : W.valuation ((N * M * ν * NF : ℕ) : L) = 1) (x) : ArtinGaloisNs1938 T W (ν * V x) := fun O mvpolyPolyDef_720 => by
  classical
  obtain ⟨π, hπ, o⟩ := mvpolyPolyDef_720.1
  have h_mem_hyp_4180 : ∀ b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T, b ∈ O := fun b h => (artin_galois_iff_lem_806 _).1 (poly_coeff_iff_lem_4.1 h) O fun f => (o f).1
  have le := fun b h => (O.valuation_le_one_iff b).2 (h_mem_hyp_4180 b h)
  refine ⟨h_mem_hyp_4180 _ (S.hasDerivDef_10 x).2, fun g hg => ?_⟩
  rw [map_mul, map_natCast]
  refine congrArg _ ?_
  obtain h | h := (le _ (artin_galois_mem_lem_346 T (.inl 0))).eq_or_lt
  swap
  · obtain ⟨κ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -, linear_recurrence_eq_lem_844⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_814 _ L T S.bas (.inl 0) _ O {V x} g S.e0 (o.convex_measure_eq_lem_18 hπ X_prime
      (hπ.associated_of_dvd X_prime ((o _).2.1 (by simpa using h))).symm.dvd) (artin_galois_eq_lem_5568 g) fun b h => hg b (poly_coeff_iff_lem_4.1 h)
    obtain ⟨γ, hγ⟩ := S.arithmeticAction (κ ^ e).toRingHom ((S.tow.2.2.2 L i).1 κ (S.polynomial_rings_mem_of_card_lem κ (Sum.forall.2 ⟨fun _ => linear_recurrence_eq_lem_486, fun _ => linear_recurrence_eq_lem_500 _ nofun⟩))).1
    have : ∀ k x, ((κ ^ e) ^ k) (V x) = Λ.absDef_436 (γ ^ k) V x := fun k => by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih => exact fun x => by rw [pow_succ, pow_succ]; exact (congrArg ((κ ^ e) ^ k) (hγ x)).trans (ih _)
    exact (linear_recurrence_eq_lem_844 _ (Finset.mem_singleton_self _)).trans (by rw [pow_mul, this, pow_card_eq_one']; rfl)
  have u1 : O.valuation ((N * M * ν * NF : ℕ) : L) = 1 := (le _ (natCast_mem _ _)).eq_or_lt.resolve_right fun l =>
    (mvpolyPolyDef_720.2 _ (poly_coeff_iff_lem_4.1 (natCast_mem _ _)) l).ne un
  have h_step_hyp_52252 := polynomial_rings_prop_of_supp_lem_6 (a := N) ⟨M * ν * NF, by ring⟩ u1
  have artin_galois_le_of_coprime_norm_lem : ∀ ψ ∈ Ψ, O.valuation (i ψ) = 1 := fun ψ b => (hψ O mvpolyPolyDef_720 ψ b).elim fun k e => by rw [e, h, one_pow]
  obtain ⟨γ, hγ⟩ := S.arithmeticAction g (S.polynomial_rings_mem_lem_416 g (fun r => by rw [S.mon]; simp [artin_galois_eq_lem_5568]) (O.valuation · < 1)
    (fun x _ y b c => by rw [mul_comm, map_mul]; exact PureShimura.N.combinatorics_graph_lt_lem_574 (le y b) c) (fun ψ b => hg _ (poly_coeff_iff_lem_4.1 (S.card_mem_lem_28 b)))
    fun ψ b => by simp [h_step_hyp_52252, artin_galois_le_of_coprime_norm_lem ψ b])
  obtain ⟨O', hO⟩ := matrix_linear_prop_of_mvpoly_poly_lem_2 (J.comp O.subtype) (J.injective.comp Subtype.val_injective) O.subtype O fun x => x.2
  have one : ∀ y, O.valuation y = 1 → O'.valuation (J y) = 1 := fun y e => by
    have := hO ⟨y, (O.valuation_le_one_iff _).1 e.le⟩
    exact ((O'.valuation_le_one_iff _).2 this.1).eq_or_lt.resolve_right fun l => (this.2.1 l).ne e
  have sumDef_606 : ∀ c, linear_recurrence_le_lem (C.θ 3) c₀ p c ≠ 0 → O'.valuation (linear_recurrence_le_lem (C.θ 3) c₀ p c) = 1 := fun c ne => by
    obtain ⟨e, z | ⟨ψ, b, z⟩⟩ := S.ju (some c)
    · exact (ne (e.symm.trans (by rw [z, map_zero]))).elim
    refine (congrArg _ e.symm).trans (one _ ?_)
    rw [← artin_galois_le_of_coprime_norm_lem ψ b, ← z, map_mul, polynomial_rings_prop_of_supp_lem_6 (a := M) ⟨N * ν * NF, by ring⟩ u1, one_mul]
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (IsIdealAbsExistsPred C).model.polynomial_rings_prop_of_mvpoly_poly_lem_412 p S.hp
  refine (hγ x).trans (congrArg (fun ω => V (x.1, ω)) (fr O' (map_natCast J NF ▸ one _ (polynomial_rings_prop_of_supp_lem_6 (dvd_mul_left _ _) u1)) (fun c => ?_)
    ⟨Q, witt_subspace_eq_lem_336, ?_⟩ _ _ fun b => ?_))
  · exact (eq_or_ne (linear_recurrence_le_lem (C.θ 3) c₀ p c) 0).elim (fun e => e ▸ zero_mem _) fun e => (O'.valuation_le_one_iff _).1 (sumDef_606 c e).le
  · rw [map_prod]
    exact Finset.prod_eq_one fun c h => sumDef_606 c (div_ne_zero (Finset.prod_ne_zero_iff.1 core_arithmetic_exists_lem_182 c h) S.p0)
  have := hg _ (poly_coeff_iff_lem_4.1 (S.hasDerivDef_10 (b, x.2)).2)
  rw [map_mul, map_natCast, ← mul_sub, map_mul, polynomial_rings_prop_of_supp_lem_6 (a := ν) ⟨N * M * NF, by ring⟩ u1, one_mul] at this
  have := (hO ⟨_, (O.valuation_le_one_iff _).1 this.le⟩).2.2 this
  rw [← (S.hasDerivDef_10 _).1, ← (S.hasDerivDef_10 _).1, ← map_sub]
  exact (congrArg (fun y => O'.valuation (J (y - V (b, x.2)))) (hγ (b, x.2))).symm.trans_lt this

def AbelianHeightsNs16.H (W : ValuationSubring L) : Subgroup ((L ≃ₐ[CoreArithmeticNs98 (up T (e * Nat.card Λ.G))] L) × Λ.G) where
  carrier := {z | (∀ b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T, W.valuation (z.1 b - b) < 1) ∧ ∀ x, z.1 (V x) = Λ.absDef_436 z.2 V x}
  one_mem' := ⟨by simp, fun _ => rfl⟩
  mul_mem' := fun {y z} ⟨a, b⟩ ⟨c, d⟩ => ⟨fun x h => by
    simpa using W.valuation.map_add_lt (a _ (polynomial_rings_lt_lem_96 S.e0 z.1 x h)) (c x h), fun x => (congrArg y.1 (d x)).trans (b _)⟩
  inv_mem' := fun {z} ⟨a, b⟩ => ⟨fun x h => by
    rw [W.valuation.map_sub_swap]; simpa using a _ (polynomial_rings_lt_lem_96 S.e0 z.1⁻¹ x h), fun x => z.1.symm_apply_eq.2 (by
      simpa [CoreArithmeticNs428.absDef_436] using (b (x.1, z.2.1⁻¹ x.2)).symm)⟩
theorem AbelianHeightsNs16.expDef_4 (g : L ≃ₐ[CoreArithmeticNs98 (up T (e * Nat.card Λ.G))] L) : (g (T (.inl 0)) / T (.inl 0)) ^ (e * Nat.card Λ.G) = 1 := by
  rw [div_pow, ← map_pow]
  exact (div_eq_one_iff_eq (pow_ne_zero _ (S.bas.1.ne_zero _))).2 (artin_galois_eq_lem_5568 g (.inl 0))
theorem AbelianHeightsNs16.combinatorics_graph_eq_lem_26 (pu : IsMvpolyPolyCoeffEqZeroPred8) (hT : ∀ s, T s ∈ W) (un : ∀ x, ArtinGaloisNs1938 T W (ν * V x)) (submoduleDef_44 : W.valuation ((e * Nat.card Λ.G : ℕ) : L) = 1)
    (top : ∀ x x', V x ≠ V x' → ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (mvpolyPolyDef_146 T) (ν * (V x - V x')) = 0 ∧
      μ.degree = (Q.coeff 0).totalDegree ∧ ¬ W.valuation (((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ : ℤ) : L) < 1)
    {y z} (hy : y ∈ S.H W) (hz : z ∈ S.H W) {k s : ℕ}
    (h : W.valuation ((y.1 (T (.inl 0)) / T (.inl 0)) ^ k - (z.1 (T (.inl 0)) / T (.inl 0)) ^ s) < 1) : y.2 ^ k = z.2 ^ s := by
  have IsMvpolyPolyCoeffNeZeroPred : ∀ {x x' : L}, x ^ (e * Nat.card Λ.G) = 1 → x' ^ (e * Nat.card Λ.G) = 1 → W.valuation (x - x') < 1 → x = x' := fun a b c => by
    have r1 := MatrixLinearNs2372.CoreArithmeticInjNs.core_arithmetic_eq_lem_18904 W.valuation S.e0.ne' b
    have abelianHeightsDef_526 := W.valuation.ne_zero_iff.1 (r1.trans_ne one_ne_zero)
    exact (div_eq_one_iff_eq abelianHeightsDef_526).1 (MatrixLinearNs2372.CoreArithmeticInjNs.core_arithmetic_ne_zero_lem_206 W.valuation submoduleDef_44 (by rw [div_pow, a, b, div_one])
      (by rwa [div_sub_one abelianHeightsDef_526, map_div₀, r1, div_one]))
  have tensorPower : ∀ z ∈ S.H W, ∀ k : ℕ, (z.1 ^ k) (T (.inl 0)) = (z.1 (T (.inl 0)) / T (.inl 0)) ^ k * T (.inl 0) := fun z hz k => by
    have f := IsMvpolyPolyCoeffNeZeroPred (by rw [← map_pow, S.expDef_4, map_one]) (S.expDef_4 z.1) (hz.1 _ (val_mem_lem_74 S.e0 (S.expDef_4 z.1 ▸ one_mem _)))
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, f, pow_succ, mul_assoc, div_mul_cancel₀ _ (S.bas.1.ne_zero _)]
  obtain ⟨d1, d2⟩ := mul_mem (inv_mem (pow_mem hz s)) (pow_mem hy k)
  obtain ⟨g, hg⟩ := MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1260.polynomial_rings_eq_lem_1838 S.bas (.id L) (((z ^ s)⁻¹ * y ^ k).1 : L →+* L) (Sum.forall.2 ⟨fun r =>
    Subsingleton.elim 0 r ▸ (z.1 ^ s).symm_apply_eq.2 ((tensorPower y hy k).trans (.trans (congrArg (· * _) (IsMvpolyPolyCoeffNeZeroPred
      (by rw [pow_right_comm, S.expDef_4, one_pow]) (by rw [pow_right_comm, S.expDef_4, one_pow]) h)) (tensorPower z hz s).symm)), fun r =>
      artin_galois_eq_lem_5568 (T := up T _) _ (.inr r)⟩)
  refine (inv_mul_eq_one.1 (Subtype.ext (Equiv.ext fun ω => polyDef_130 Λ S.hp S.p0 fun b => ?_))).symm
  rw [← (S.hasDerivDef_10 _).1, ← (S.hasDerivDef_10 _).1]
  refine congrArg J (by_contra fun ne => ?_)
  obtain ⟨Q, μ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := top _ _ ne
  refine matrix_linear_ne_zero_lem_334 (pu _ L T S.bas W g _ Q μ hT (fun b h => (congrArg (fun y => W.valuation (y - b)) (hg b)).trans_lt (d1 b (poly_coeff_iff_lem_4.2 h)))
    (un (b, ω)) (.trans (congrArg (Q.eval₂ (mvpolyPolyDef_146 T)) ?_) witt_subspace_eq_lem_336) core_arithmetic_exists_lem_182)
  rw [map_mul, map_natCast, ← mul_sub]
  exact congrArg (fun y => (ν : L) * (y - V (b, ω))) ((hg _).trans (d2 (b, ω)))

end PureShimura.H.PolynomialRingsNs1790
