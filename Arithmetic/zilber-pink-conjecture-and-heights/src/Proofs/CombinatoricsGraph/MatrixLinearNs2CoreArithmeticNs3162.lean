import Proofs.CoreArithmetic.MatrixLinearNs2IntegralNeZero
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.MatrixLinearNs2
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R] {Λ : ArtinGaloisFramesNs l} {A : Subring R} {Ψ h_step_hyp_19362 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : CoreArithmeticNs1920 n R}

open IsLocalRing
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {ρ : K → K} {s : List (Fin n)}
variable (O ϖ ρ) in
def CoreArithmeticNs3162 (r : ℕ) : Type := {z : K // ρ z = z ∧ ϖ.1 ^ r * z ∈ O.toSubring}
theorem card_eq_lem_346 (d : IsIdealExistsPred O ϖ) (σ : CoreArithmeticStepNs2 O.toSubring ρ) (r : ℕ) : Nat.card (CoreArithmeticNs3162 O ϖ ρ r) = Nat.card (ResidueField O) ^ r := by
  obtain ⟨norm_sum_eq_lem_28, h, e⟩ := d
  haveI : IsPrincipalIdealRing O := ⟨fun I => IsBezout.isPrincipal_of_FG I (IsNoetherian.noetherian I)⟩
  have p0 := pow_ne_zero r ϖ.ne_zero
  have ne : maximalIdeal O ≠ ⊥ := by
    rw [e, Ne, Ideal.span_singleton_eq_bot]; exact fun z => ϖ.ne_zero (congrArg Subtype.val z)
  refine (Nat.card_eq_of_bijective (fun z : CoreArithmeticNs3162 O ϖ ρ r => Ideal.Quotient.mk (maximalIdeal O ^ r) ⟨_, z.2.2⟩)
    ⟨fun z z' f => ?_, fun ξ => ?_⟩).trans (cardQuot_pow_of_prime ne)
  · have f := Ideal.Quotient.eq.1 f
    rw [e, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at f
    obtain ⟨c, hc⟩ := f
    have hc : ϖ.1 ^ r * z.1 - ϖ.1 ^ r * z'.1 = ϖ.1 ^ r * c.1 := congrArg Subtype.val hc
    rw [← mul_sub, mul_right_inj' p0] at hc
    exact Subtype.ext (z.2.1.symm.trans ((σ.eq _ _ (hc ▸ c.2)).trans z'.2.1))
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective ξ
    have k : ϖ.1 ^ r * ρ (b.1 / ϖ.1 ^ r) - b.1 = ϖ.1 ^ r * (ρ (b.1 / ϖ.1 ^ r) - b.1 / ϖ.1 ^ r) := by rw [mul_sub, mul_div_cancel₀ _ p0]
    refine ⟨⟨ρ (b.1 / ϖ.1 ^ r), σ.eq _ _ (σ.sub _), ?_⟩, Ideal.Quotient.eq.2 ?_⟩
    · rw [eq_add_of_sub_eq k]; exact add_mem (mul_mem (pow_mem h _) (σ.sub _)) b.2
    · rw [e, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨⟨_, σ.sub _⟩, Subtype.ext k⟩
theorem CombinatoricsGraphNs1016.nu_2 (φ : CombinatoricsGraphNs1016 O ϖ) {r : ℤ} (h : 0 < r) {z : O.toSubring} {b} (hb : b ∈ O.toSubring) (e : z.1 = (ϖ ^ r).1 * b) : ¬IsUnit z := fun u => by
  obtain ⟨t, t1, t2⟩ := core_arithmetic_exists_lem_974 u
  have : (ϖ ^ (-r)).1 ∈ O.toSubring := by
    rw [_root_.zpow_neg, Units.inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← e, t2] : (ϖ ^ r).1 * (b * t) = 1)]
    exact mul_mem hb t1
  have := (φ.pow _).1 this
  omega
theorem CombinatoricsGraphNs1016.core_arithmetic_eq_lem_300 (φ : CombinatoricsGraphNs1016 O ϖ) {z : O.toSubring} (h : ¬IsUnit z) : (ϖ ^ (-1 : ℤ)).1 * z.1 ∈ O.toSubring := by
  by_cases z0 : z.1 = 0
  · rw [z0, mul_zero]; exact zero_mem _
  obtain ⟨a, e⟩ := isUnit_iff_ne_zero.2 z0
  obtain ⟨r, ε, p, rfl⟩ := φ.fac a
  rw [← e, Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]
  refine mul_mem ((φ.pow _).2 (by_contra fun f => h (IsUnit.of_mul_eq_one ⟨_, mul_mem ((φ.pow (-r)).2 (by omega)) p.2⟩
    (Subtype.ext ?_)))) p.1
  show z.1 * ((ϖ ^ (-r)).1 * ε⁻¹.1) = 1
  rw [← e, ← Units.val_mul, ← Units.val_mul, _root_.zpow_neg, ← mul_inv, mul_inv_cancel, Units.val_one]
theorem inj_prop_lem_2 {M M' : CoreArithmeticNs1920 n A} (h : A.subtype.mapMatrix M = A.subtype.mapMatrix M') : M = M' :=
  Matrix.ext fun a b => Subtype.ext (artinGaloisDef_934 h a b)
theorem combinatorics_graph_eq_zero_lem_436 (σ : CoreArithmeticStepNs2 O.toSubring ρ) {r} (h : r = 0) (z : CoreArithmeticNs3162 O ϖ ρ r) : z.1 = 0 := by
  subst h
  obtain ⟨z, p, q⟩ := z
  exact p.symm.trans ((σ.eq z 0 (by simpa using q)).trans σ.zero)
theorem CoreArithmeticNs654.combinatoricsGraphDef [IsLocalRing A] (γ' : CoreArithmeticNs654 H A) {ϖ : Rˣ} {ρ : R → R} (hϖ : ϖ.1 ∈ A)
    (nu : ∀ {r : ℤ}, 0 < r → ∀ {z : A} {b}, b ∈ A → z.1 = (ϖ ^ r).1 * b → ¬IsUnit z)
    (val_iff_lem_160 : ∀ {z : A}, ¬IsUnit z → (ϖ ^ (-1 : ℤ)).1 * z.1 ∈ A) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsCoreArithmeticExistsPred130 H A Λ) (σ : CoreArithmeticStepNs2 A ρ)
    (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ convex_measure_le_lem_54 Λ ν 0) {u y : CoreArithmeticNs1920 n A} (hu : u ∈ U H ⊤ {v | v ∈ convex_measure_le_lem_54 Λ μ 0 ∧ 0 < v ⬝ᵥ ν})
    (hy : y ∈ CoreArithmeticInjNs2 H _ Λ ν) : ∃ a : IsPolynomialRingsEqPred490 n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, ρ (a i) = a i) ∧
      (∀ i, (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i ∈ A) ∧ (∀ i, H.wt i ⬝ᵥ μ ≤ 0 → (ϖ ^ (-1 + H.wt i ⬝ᵥ ν)).1 * a i ∈ A) ∧
      CoreArithmeticNs286 H Λ A (A.subtype.mapMatrix (u * y) * H.tensorPower ν ϖ) (H.tensorPower ν ϖ * F H s a) := by
  have γ := (γ'.map A.subtype).toArtinGaloisNs636
  obtain ⟨v, v1, v0, m, m1, v', v2, rfl⟩ := γ'.matrix_exists_lem_64 matrix_linear_mem_of_mvpoly_poly_lem_134 hy
  have u1 := matrix_mem_lem_128 γ'.two (mul_mem (matrix_linear_mem_lem_1288 hu fun i _ q => ⟨q.1.1, q.2⟩) v1)
  have log_sum_prod_exists_lem := matrix_linear_mem_lem_1398 γ'.two m1
  have h1 := (((zmodZmodDef_258 hϖ (matrix_mem_lem_128 γ'.two v2) fun i _ p => ⟨p.1, by have := p.2; rw [dotProduct_neg] at this; omega⟩).mul _).trans
    ⟨_, matrix_linear_le_lem_906 inf_le_left log_sum_prod_exists_lem, matrix_exists_lem_138 log_sum_prod_exists_lem (fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (core_arithmetic_iff_lem_902.1 p).2)) ϖ⟩).mul
      (A.subtype.mapMatrix (u * v))
  have pi := combinatorics_graph_eq_lem_540 (H := H) ν ϖ
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38⟩ := matrix_linear_exists_lem_1222 (core_arithmetic_mem_lem_1110 (-ν) ϖ) (core_arithmetic_mem_lem_164 u1)
  have complexAnalyticDef_128 : H.tensorPower ν ϖ * W = A.subtype.mapMatrix (u * v) * H.tensorPower ν ϖ := by
    rw [← mul_one W, ← mul_eq_one_comm.1 pi, ← mul_assoc W, ← complexAnalyticDef_38, ← mul_assoc, ← mul_assoc, pi, one_mul]
  obtain ⟨a, a1, a2, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := coeff_eq_lem_268 γ nd hs σ abelianHeightsDef_260
  obtain ⟨M, p1, p2⟩ := matrix_linear_prop_lem_938 (P := fun z => ∃ M : CoreArithmeticNs1920 n A, (residue A).mapMatrix M = 1 ∧
    H.tensorPower ν ϖ * z = A.subtype.mapMatrix M * H.tensorPower ν ϖ) ⟨1, map_one _, by rw [map_one, one_mul, mul_one]⟩
    (fun i _ q b r => ⟨x H i ⟨_, mul_mem (core_arithmetic_iff_lem_958 hϖ q.2.le) r⟩, by
      rw [matrix_eq_lem_446 _ γ'.two, (residue_eq_zero_iff _).2 (nu q.2 r rfl), matrix_linear_ne_zero_lem_14], by rw [matrix_eq_lem_446 _ γ'.two, matrix_linear_eq_zero_lem_672]; rfl⟩)
    (fun _ _ ⟨M, p, q⟩ ⟨M', p', q'⟩ => ⟨M * M', by rw [map_mul, p, p', one_mul], by
      rw [← mul_assoc, q, mul_assoc, q', map_mul, mul_assoc]⟩) matrix_linear_mem_lem_1776
  have e1 : F H s (fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) = A.subtype.mapMatrix (u * v * M) := by
    rw [← mul_one (F H s _), ← pi, ← mul_assoc, ← core_arithmetic_eq_lem_20074, matrix_linear_ne_zero_lem_38, ← mul_assoc, complexAnalyticDef_128, mul_assoc _ _ z, p2, map_mul _ _ M, mul_assoc, mul_assoc, pi,
      mul_one]
  have a3 := core_arithmetic_mem_lem_724 γ γ'.toArtinGaloisNs636 nd hs (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) (fun i q => by simp only [a1 i q, mul_zero])
    fun i j => by rw [e1]; exact ((u * v * M) i j).2
  have e2 : F H s (fun i => (⟨_, a3 i⟩ : A)) = u * v * M := inj_prop_lem_2 (by rw [mvpoly_poly_eq_lem_2496 _ γ'.two]; exact e1)
  have matrix_linear_eq_lem_9940 := congrArg (residue A).mapMatrix e2
  rw [mvpoly_poly_eq_lem_2496 _ γ'.two, map_mul, map_mul, v0, p1, mul_one, mul_one] at matrix_linear_eq_lem_9940
  refine ⟨a, a1, a2, a3, fun i q => ?_, (CoreArithmeticNs286.core_arithmetic_eq_lem_216 (by simp only [map_mul, mul_assoc])).trans (h1.trans (CoreArithmeticNs286.symm ⟨z, matrix_linear_le_lem_2096 matrix_linear_mem_lem_1776, ?_⟩ γ))⟩
  · have := val_iff_lem_160 ((residue_eq_zero_iff _).1 (core_arithmetic_eq_zero_lem_626 (γ'.map (residue A)).toArtinGaloisNs636 nd hs (fun j r => by
      rw [show (⟨_, a3 j⟩ : A) = 0 from Subtype.ext (by simp [a1 j r]), map_zero])
      (matrix_linear_eq_lem_9940 ▸ matrix_linear_mem_lem_1288 (matrix_le_lem_206 _ γ'.two hu) fun _ _ c => c.1) q))
    rwa [_root_.zpow_add, Units.val_mul, mul_assoc]
  · rw [matrix_linear_ne_zero_lem_38, ← mul_assoc, complexAnalyticDef_128]
theorem combinatorics_graph_iff_lem_90 (γ : ArtinGaloisNs636 H R) : (g * ·) '' (G H Λ A : Set (CoreArithmeticNs1920 n R)) = (g' * ·) '' G H Λ A ↔ CoreArithmeticNs286 H Λ A g g' :=
  ⟨fun h => let ⟨k, p, q⟩ := h.le ⟨1, one_mem _, mul_one g⟩; ⟨k, p, q.symm⟩, fun h => Set.ext fun _ =>
    ⟨fun ⟨k, p, q⟩ => let ⟨k', p', q'⟩ := CoreArithmeticNs286.trans ⟨k, p, q.symm⟩ h; ⟨k', p', q'.symm⟩,
      fun ⟨k, p, q⟩ => let ⟨k', p', q'⟩ := CoreArithmeticNs286.trans ⟨k, p, q.symm⟩ (h.symm γ); ⟨k', p', q'.symm⟩⟩⟩

def IsCardNcardAbsIffPred : Prop := CoreArithmeticNs186 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ (q : ℕ), IsIdealExistsPred O ϖ → ConvexMeasureSitesNs2 c O.toSubring →
  0 < q → Nat.card (ResidueField O) = q → ∀ ν (s : Finset _), (∀ i, i ∈ s ↔ H.wt i ∈ Λ) → ∃ m : ℕ,
    Set.encard {S : Set (CoreArithmeticNs1920 _ F) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.tensorPower ν ϖ * ·) '' G H Λ O.toSubring} = m ∧
      q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat ≤ m ∧ q * m ≤ (q + c) * q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat
theorem combinatorics_graph_eq_lem_4136 (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134) : IsCardNcardAbsIffPred := fun n l H σ => by
  classical
  obtain ⟨c, hc⟩ := finrank_submodule_le_lem_28 matrix_linear_mem_of_mvpoly_poly_lem_134 σ
  refine ⟨c + n ^ n * n + 1, by omega, fun Λ K _ O ϖ q d ok q0 hq ν t ht => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.tensor_liouville_prop_lem_2
  have γ := (γ'.map O.toSubring.subtype).toArtinGaloisNs636
  obtain ⟨ρ, τ⟩ := coeffSumDef_2 O.toSubring
  obtain ⟨s, nd, -, hs⟩ := matrix_linear_eq_zero_lem_982 (H := H) (convex_measure_le_lem_54 Λ ν 0)
  obtain ⟨r, r1, r2⟩ := γ'.abelian_heights_eq_lem_8 (Λ := Λ) (A := ⊤) (γ'.map (Subring.topEquiv (R := O.toSubring)).symm.toRingHom).two
  obtain ⟨e, e1, e2, polynomial_rings_eq_lem_2330⟩ : ∃ e : Fin n → ℕ, (∀ i ∈ s, (e i : ℤ) = H.wt i ⬝ᵥ ν) ∧ (∀ i, i ∉ s → e i = 0) ∧
      ∑ i ∈ t, (H.wt i ⬝ᵥ ν).toNat = ∑ i, e i := by
    refine ⟨fun i => if i ∈ t then (H.wt i ⬝ᵥ ν).toNat else 0, fun i p => ?_, fun i p => ?_, by rw [Finset.sum_ite_mem, Finset.univ_inter]⟩
    · obtain ⟨p, p'⟩ := (hs i).1 p
      simp only [if_pos ((ht i).2 p)]; omega
    · have : H.wt i ∈ Λ → ¬(0 : ℤ) < H.wt i ⬝ᵥ ν := fun a b => p ((hs i).2 ⟨a, b⟩)
      by_cases f : i ∈ t
      · have := this ((ht i).1 f)
        simp only [if_pos f]; omega
      · simp only [if_neg f]
  rw [polynomial_rings_eq_lem_2330]
  have IsNormLePred22 : ∀ {k : ℕ} {z : ℤ}, (k : ℤ) = z → (ϖ ^ z).1 = ϖ.1 ^ k := fun h => by rw [← h, _root_.zpow_natCast, Units.val_pow_eq_pow_val]
  let MatrixLinearNs2108 : (Fin n → ℕ) → Type := fun e => ∀ i, CoreArithmeticNs3162 O ϖ ρ (e i)
  have artinGaloisDef_92 : ∀ e, Nat.card (MatrixLinearNs2108 e) = q ^ ∑ i, e i := fun e => by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun i _ => by rw [card_eq_lem_346 d τ, hq]
  haveI schemesCurvesDef_832 : ∀ e, Finite (MatrixLinearNs2108 e) := fun e => Nat.finite_of_card_ne_zero (by rw [artinGaloisDef_92]; positivity)
  let cs : CoreArithmeticNs1920 n K → Set (CoreArithmeticNs1920 n K) := fun g => (g * ·) '' G H Λ O.toSubring
  let h_eq_hyp_6376 : MatrixLinearNs2108 e → Set (CoreArithmeticNs1920 n K) := fun ξ => cs (H.tensorPower ν ϖ * F H s fun i => (ξ i).1)
  let ψ : MatrixLinearNs2108 e ⊕ (Σ p : (Fin n → Fin n) × {i // i ∈ s}, MatrixLinearNs2108 (e - Pi.single p.2.1 1)) → Set (CoreArithmeticNs1920 n K) := Sum.elim h_eq_hyp_6376 fun p =>
    cs (O.toSubring.subtype.mapMatrix (r p.1.1) * (H.tensorPower ν ϖ * F H s fun i => (p.2 i).1))
  generalize hS : {S : Set (CoreArithmeticNs1920 n K) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.tensorPower ν ϖ * ·) '' G H Λ O.toSubring} = 𝒮
  have sub : 𝒮 ⊆ ψ '' Set.univ := by
    rw [← hS]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨M, p, rfl⟩ := matrix_exists_lem_8 γ'.two hk
    obtain ⟨μ, u, hu, y, hy, f⟩ := γ'.abelianHeightsDef_4 r1 r2 ν p
    obtain ⟨a, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := γ'.combinatoricsGraphDef (core_arithmetic_eq_lem_4108 d).mem (core_arithmetic_eq_lem_4108 d).nu_2 (core_arithmetic_eq_lem_4108 d).core_arithmetic_eq_lem_300 (b Λ) τ nd hs hu hy
    have polynomial_rings_exists_lem_148 : ∀ i, ϖ.1 ^ e i * a i ∈ O.toSubring := fun i => by
      by_cases z : i ∈ s
      · rw [← IsNormLePred22 (e1 i z)]; exact a3 i
      · rw [a1 i z, mul_zero]; exact zero_mem _
    rcases f with rfl | ⟨f, i, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, rfl⟩
    · exact ⟨.inl fun i => ⟨a i, a2 i, polynomial_rings_exists_lem_148 i⟩, trivial, ((combinatorics_graph_iff_lem_90 γ).2 polynomial_rings_le_lem_1056).symm⟩
    refine ⟨.inr ⟨(f, ⟨i, (hs i).2 core_arithmetic_le_lem_4728⟩), fun j => ⟨a j, a2 j, ?_⟩⟩, trivial, ((combinatorics_graph_iff_lem_90 γ).2 ?_).symm⟩
    · show ϖ.1 ^ (e j - (Pi.single i 1 : Fin n → ℕ) j) * a j ∈ _
      by_cases z : j = i
      · rw [z, Pi.single_eq_same, ← IsNormLePred22 (z := -1 + H.wt i ⬝ᵥ ν) (by have := e1 i ((hs i).2 core_arithmetic_le_lem_4728); have := core_arithmetic_le_lem_4728.2; omega)]
        exact polynomial_rings_le_lem_1128 i core_arithmetic_le_lem_2850
      · rw [Pi.single_eq_of_ne z]; exact polynomial_rings_exists_lem_148 j
    · rw [map_mul, mul_assoc]; exact polynomial_rings_le_lem_1056.mul _
  have fin := (Set.finite_univ.image ψ).subset sub
  have z0 : ∀ (ξ : MatrixLinearNs2108 e) i, i ∉ s → (ξ i).1 = 0 := fun ξ i p => combinatorics_graph_eq_zero_lem_436 τ (e2 i p) _
  refine ⟨𝒮.ncard, fin.cast_ncard_eq.symm, ?_, ?_⟩
  · rw [← artinGaloisDef_92, ← Set.ncard_univ]
    refine Set.ncard_le_ncard_of_injOn h_eq_hyp_6376 (fun ξ _ => hS ▸ ⟨_, submodule_abs_mem_lem_6 (s := s) (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * (ξ i).1) fun i p =>
      matrix_linear_le_lem_2054 (matrix_linear_ne_zero_lem_148 ((hs i).1 p)) ((hs i).1 p).1 (by rw [IsNormLePred22 (e1 i p)]; exact (ξ i).2.2), congrArg cs (core_arithmetic_eq_lem_20074 _ _ _ _)⟩) (fun ξ _ val_fld_48 _ f => ?_) fin
    have := ((combinatorics_graph_iff_lem_90 γ).1 f).mul (H.tensorPower (-ν) ϖ)
    rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (combinatorics_graph_eq_lem_540 ν ϖ), one_mul, one_mul] at this
    exact funext fun i => Subtype.ext (congrFun (core_arithmetic_eq_lem_20304 γ nd hs τ γ'.toArtinGaloisNs636 (z0 val_fld_48) (z0 ξ) (fun i => (val_fld_48 i).2.1) (fun i => (ξ i).2.1) this) i)
  · have h1 := (Set.ncard_le_ncard sub (Set.finite_univ.image ψ)).trans (Set.ncard_image_le Set.finite_univ)
    rw [Set.ncard_univ, Nat.card_sum, Nat.card_sigma, artinGaloisDef_92] at h1
    have h2 : ∀ p : (Fin n → Fin n) × {i // i ∈ s}, q * Nat.card (MatrixLinearNs2108 (e - Pi.single p.2.1 1)) = q ^ ∑ i, e i := fun p => by
      rw [artinGaloisDef_92, ← pow_succ']
      congr 1
      rw [show 1 = ∑ j, (Pi.single p.2.1 1 : Fin n → ℕ) j by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := e1 _ p.2.2
      have := ((hs _).1 p.2.2).2
      by_cases z : j = p.2.1
      · simp [z]; omega
      · simp [z]
    have h3 : Fintype.card ((Fin n → Fin n) × {i // i ∈ s}) ≤ n ^ n * n := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
    refine (Nat.mul_le_mul_left q h1).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
theorem complex_analytic_eq_lem_220 (h : IsCardNcardAbsIffPred) : TensorLiouvilleNs22 := fun n l H σ => by
  obtain ⟨c, -, h⟩ := h n l H σ
  refine ⟨c + 1, by omega, fun Λ K _ O ϖ q d ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ q0 hq ν t ht => ?_⟩
  obtain ⟨m, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h Λ K O ϖ q d ⟨b * (c + 1 : ℕ), mul_mem mvpoly_poly_eq_lem_1986 (natCast_mem _ _), by
    rw [← polynomial_rings_eq_lem_4406, Nat.factorial_succ, Nat.cast_mul, mul_assoc]⟩ q0 hq ν t ht
  refine ⟨m, p1, p2, Nat.le_of_mul_le_mul_left (core_arithmetic_ne_zero_lem_70.trans ?_) q0⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)

end PureShimura.MatrixLinearNs1452.MatrixLinearNs2
