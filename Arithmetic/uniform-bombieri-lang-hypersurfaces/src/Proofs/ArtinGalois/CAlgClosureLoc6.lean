import Proofs.ArtinGalois.CArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs2890ArtinGaloisStruct14
set_option autoImplicit false

namespace ArtinGaloisNs2890.C
open PolynomialRingsNs MvPolynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K]
abbrev AlgClosureLoc6 (K : Type) [Field K] : Type := AlgebraicClosure K
def up {ι : Type} (x : ι → K) : ι → AlgClosureLoc6 K := fun i => algebraMap K _ (x i)
def CombinatoricsGraphNs618 (P : ArtinGaloisNs1088 (AlgClosureLoc6 K) 2) (σ : AlgClosureLoc6 K ≃ₐ[K] AlgClosureLoc6 K) (τ : P.Φ →+* P.Φ) : Prop :=
  (∀ a, τ (algebraMap (AlgClosureLoc6 K) P.Φ a) = algebraMap (AlgClosureLoc6 K) P.Φ (σ a)) ∧ ∀ j, τ (P.y j) = P.y j
def CoreArithmeticNs2824 (P : ArtinGaloisNs1088 (AlgClosureLoc6 K) 2) : Prop := ∀ σ, ∃ τ, CombinatoricsGraphNs618 P σ τ
def ConvexMeasureConeNs2 (P : ArtinGaloisNs1088 (AlgClosureLoc6 K) 2) (v : Place (AlgClosureLoc6 K) P.Φ) : Prop := ∀ σ τ, CombinatoricsGraphNs618 P σ τ → ∀ u, v.nat_deg_exists_lem (τ u) = v.nat_deg_exists_lem u
def MatrixLinearNs44 (P : ArtinGaloisNs1088 (AlgClosureLoc6 K) 2) (O : Place (AlgClosureLoc6 K) P.Φ) (x : P.Φ) : Prop := ArtinGaloisNs144 O x ∧ ∀ σ τ, CombinatoricsGraphNs618 P σ τ → τ x = x
def Val (P : ArtinGaloisNs1088 (AlgClosureLoc6 K) 2) (x : P.Φ) (v : Place (AlgClosureLoc6 K) P.Φ) (c : K) : Prop :=
  v.ArtinGaloisNs3068 (x - algebraMap (AlgClosureLoc6 K) P.Φ (algebraMap K _ c)) 1
variable {P P' : ArtinGaloisNs1088 (AlgClosureLoc6 K) 2} {σ : AlgClosureLoc6 K ≃ₐ[K] AlgClosureLoc6 K} {τ : P.Φ →+* P.Φ} {v O : Place (AlgClosureLoc6 K) P.Φ} {x : P.Φ}

section
omit [CharZero K]
theorem artin_galois_mem_lem_1386 (S : Subfield P.Φ) (h1 : ∀ a, algebraMap (AlgClosureLoc6 K) P.Φ a ∈ S) (h2 : ∀ j, P.y j ∈ S) (u : P.Φ) : u ∈ S :=
  (IntermediateField.adjoin_le_iff (T := S.toIntermediateField h1)).2 (Set.range_subset_iff.2 h2) (P.gen.ge trivial)
theorem CombinatoricsGraphNs618.surj_eq_lem (h : CombinatoricsGraphNs618 P σ τ) : Function.Surjective τ :=
  artin_galois_mem_lem_1386 τ.fieldRange (fun a => ⟨_, (h.1 _).trans (congrArg _ (σ.apply_symm_apply a))⟩) fun j => ⟨_, h.2 j⟩
def CombinatoricsGraphNs618.mvpoly_poly_coeff_ne_zero_lem (h : CombinatoricsGraphNs618 P σ τ) (v : Place (AlgClosureLoc6 K) P.Φ) : Place (AlgClosureLoc6 K) P.Φ :=
  ⟨v.val.comap τ, v.surj.comp h.surj_eq_lem, fun c hc => (congrArg v.val (h.1 c)).trans (v.const _ ((map_ne_zero σ).2 hc))⟩
theorem ConvexMeasureConeNs2.suppSumProdDef (h : ConvexMeasureConeNs2 P v) (t : CombinatoricsGraphNs618 P σ τ) (u : P.Φ) (n : ℤ) : v.ArtinGaloisNs3068 (τ u) n ↔ v.ArtinGaloisNs3068 u n := by
  rw [v.artin_galois_iff_lem_442, v.artin_galois_iff_lem_442, h σ τ t, map_eq_zero]
theorem CombinatoricsGraphNs618.aeval (h : CombinatoricsGraphNs618 P σ τ) (F : MvPolynomial (Fin 3) K) :
    τ (aeval P.y (map (algebraMap K (AlgClosureLoc6 K)) F)) = aeval P.y (map (algebraMap K (AlgClosureLoc6 K)) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, h.1, σ.commutes]
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, map_X, aeval_X, a, h.2]
theorem artin_galois_prop_lem_1174 {p : Fin 3 → K} (h : v.CoreArithmeticNs2600 P.y (up p)) (u : ∀ w : Place (AlgClosureLoc6 K) P.Φ, w.CoreArithmeticNs2600 P.y (up p) → w = v) :
    ConvexMeasureConeNs2 P v := fun σ τ t a => by
  obtain ⟨h0, c, hc⟩ := h
  obtain ⟨c, rfl⟩ := t.surj_eq_lem c
  refine congrArg (Place.nat_deg_exists_lem · a) (u (t.mvpoly_poly_coeff_ne_zero_lem v) ⟨h0, c, fun i => ?_⟩)
  change v.ArtinGaloisNs3068 (τ _) 1
  rw [map_sub, map_mul, t.1, t.2, up, σ.commutes]
  exact hc i
theorem artin_galois_eq_lem_202 {c c' : AlgClosureLoc6 K} (h : v.ArtinGaloisNs3068 (x - algebraMap _ P.Φ c) 1) (h' : v.ArtinGaloisNs3068 (x - algebraMap _ P.Φ c') 1) : c = c' := by
  have h1 := h'.core_arithmetic_prop_lem_12 h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.artin_galois_iff_lem_154, sub_eq_zero] at h1
end

theorem artin_galois_prop_of_card_lem_56 {ι : Type} (t : Finset ι) (p : ι → Fin 3 → K) (ht : P.e * P.e < t.card)
    (hx : ∀ i j, ∀ c : AlgClosureLoc6 K, up (p i) = c • up (p j) → i = j)
    (h : ∀ j ∈ t, ∃ v : Place (AlgClosureLoc6 K) P.Φ, v.CoreArithmeticNs2600 P.y (up (p j))) : CoreArithmeticNs2824 P := fun σ => by
  obtain ⟨τ, a, b⟩ := hom P ((algebraMap _ P.Φ).comp (σ : AlgClosureLoc6 K →+* AlgClosureLoc6 K)) P.y (by
    rw [← eval₂_map]
    refine artin_galois_eq_zero_of_card_lem P (P.prime_eq_lem_116.2.map _) t _ ht hx fun j hj => ⟨?_, h j hj⟩
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h j hj
    have h1 := (core_arithmetic_eq_lem_15176.polynomial_rings_iff_lem_258 P.prime_eq_lem_116.2).1 ((Place.polynomial_rings_iff_lem_258 P.prime_eq_lem_116.2).2 (by
      rw [(P.polynomial_rings_iff_lem_186 P.prime_eq_lem_116.2).2 dvd_rfl]; exact v.matrix_linear_eq_lem_12404 _))
    have h2 := MvPolynomial.map_eval (σ : AlgClosureLoc6 K →+* AlgClosureLoc6 K) (up (p j)) P.H
    rw [h1, map_zero, show (σ : AlgClosureLoc6 K →+* AlgClosureLoc6 K) ∘ up (p j) = up (p j) from funext fun i => σ.commutes _] at h2
    exact h2.symm) fun c x => artin_galois_ne_lem_114 P c fun j => σ (x j)
  exact ⟨τ, a, fun j => by rw [b, P.one, inv_one, one_mul]⟩

theorem artin_galois_exists_of_card_lem (hO : ConvexMeasureConeNs2 P O) (h : ArtinGaloisNs144 O x) {m : ℕ} (hm : -(m : ℤ) ≤ O.nat_deg_exists_lem x) (S : Finset (Place (AlgClosureLoc6 K) P.Φ))
    (hS : O ∉ S) (hn : m * 1 < S.card) (hF : ∀ v ∈ S, ConvexMeasureConeNs2 P v) : ∃ x', MatrixLinearNs44 P O x' ∧ -(m : ℤ) ≤ O.nat_deg_exists_lem x' := by
  obtain ⟨V, h1, h2⟩ := h.ideal_mem_of_mvpoly_poly_lem hm S hS hn
  obtain ⟨c₀, a₀, c₁, a₁, ne⟩ := Finset.one_lt_card.1 h1
  obtain ⟨v₀, b₀, e₀⟩ := h2 c₀ a₀
  obtain ⟨v₁, b₁, e₁⟩ := h2 c₁ a₁
  have d := sub_ne_zero.2 ne.symm
  obtain ⟨h3, h4⟩ := h.mvpolyPolyIdealDef_66 (inv_ne_zero d) (-((c₁ - c₀)⁻¹ * c₀))
  have ev : ∀ {v : Place (AlgClosureLoc6 K) P.Φ} {x : P.Φ} {c : AlgClosureLoc6 K} (α β : AlgClosureLoc6 K), v.ArtinGaloisNs3068 (x - algebraMap _ P.Φ c) 1 →
      v.ArtinGaloisNs3068 (α • x + algebraMap _ P.Φ β - algebraMap _ P.Φ (α * c + β)) 1 := fun α β e => by
    convert e.smul α using 1
    simp only [Algebra.smul_def, map_add, map_mul]
    ring
  have f₀ := ev (c₁ - c₀)⁻¹ (-((c₁ - c₀)⁻¹ * c₀)) e₀
  have f₁ := ev (c₁ - c₀)⁻¹ (-((c₁ - c₀)⁻¹ * c₀)) e₁
  rw [add_neg_cancel] at f₀
  rw [← sub_eq_add_neg (_ * c₁), ← mul_sub, inv_mul_cancel₀ d] at f₁
  refine ⟨_, ⟨h3, fun σ τ t => ?_⟩, h4.symm ▸ hm⟩
  generalize (c₁ - c₀)⁻¹ • x + algebraMap _ P.Φ (-((c₁ - c₀)⁻¹ * c₀)) = y at h3 f₀ f₁
  obtain ⟨α, β, e⟩ := h3.matrix_linear_prop_of_mvpoly_poly_lem_16 (a := τ y) (fun v core_arithmetic_eq_lem_15176 => h3.reg (t.mvpoly_poly_coeff_ne_zero_lem v) fun e => core_arithmetic_eq_lem_15176 (Place.abs_le_lem_12 fun u hu => by
    obtain ⟨u, rfl⟩ := t.surj_eq_lem u
    rw [hO.suppSumProdDef t, ← e]
    exact hu)) (hO σ τ t y).ge
  have g₀ := ((hF _ b₀).suppSumProdDef t _ _).2 f₀
  have g₁ := ((hF _ b₁).suppSumProdDef t _ _).2 f₁
  rw [map_sub, t.1, e] at g₀ g₁
  have k₀ := artin_galois_eq_lem_202 g₀ (ev α β f₀)
  have k₁ := artin_galois_eq_lem_202 g₁ (ev α β f₁)
  rw [map_zero, mul_zero, zero_add] at k₀
  rw [map_one, mul_one, ← k₀, add_zero] at k₁
  rw [e, ← k₀, ← k₁, one_smul, map_zero, add_zero]

theorem MatrixLinearNs44.val (h : MatrixLinearNs44 P O x) (d : CoreArithmeticNs2824 P) (core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs2 P v) {c : AlgClosureLoc6 K} (e : v.ArtinGaloisNs3068 (x - algebraMap _ P.Φ c) 1) :
    ∃ a, algebraMap K _ a = c := (InfiniteGalois.mem_range_algebraMap_iff_fixed c).2 fun σ => by
  obtain ⟨τ, t⟩ := d σ
  have h1 := (core_arithmetic_eq_lem_15176.suppSumProdDef t _ _).2 e
  rw [map_sub, t.1, h.2 σ τ t] at h1
  exact artin_galois_eq_lem_202 h1 e

variable {f : PolynomialRingsNs.ArtinGaloisNs82 (AlgClosureLoc6 K) 2} (hf : ∀ i, ∃ F, f.F i = map (algebraMap K (AlgClosureLoc6 K)) F) (o : Over f P' P)
include hf
omit [CharZero K] in
theorem matrix_linear_mem_lem_14 {τ' : P'.Φ →+* P'.Φ} (t' : CombinatoricsGraphNs618 P' σ τ') (t : CombinatoricsGraphNs618 P σ τ) (u : P.Φ) : τ' (o.φ u) = o.φ (τ u) := by
  have h1 : ∀ i, τ' (f.matrix_linear_exists_lem_20 P'.y i) = f.matrix_linear_exists_lem_20 P'.y i := fun i => by
    obtain ⟨F, e⟩ := hf i
    rw [PolynomialRingsNs.ArtinGaloisNs82.matrix_linear_exists_lem_20, e]
    exact t'.aeval F
  have h2 := eq_inv_of_mul_eq_one_left ((o.eq P.b).symm.trans (by rw [P.one, map_one]))
  refine artin_galois_mem_lem_1386 (RingHom.eqLocusField (τ'.comp o.φ) ((o.φ : P.Φ →+* P'.Φ).comp τ)) (fun a => ?_) (fun j => ?_) u
  · change τ' (o.φ _) = o.φ (τ _)
    rw [t.1, o.φ.commutes, o.φ.commutes, t'.1]
  · change τ' (o.φ _) = o.φ (τ _)
    rw [t.2, o.eq, h2, map_mul, map_inv₀, h1, h1]
theorem ConvexMeasureConeNs2.tensor_liouville_le_lem_2 (d : CoreArithmeticNs2824 P') {w : Place (AlgClosureLoc6 K) P'.Φ} (h : ConvexMeasureConeNs2 P' w) : ConvexMeasureConeNs2 P (tensor_liouville_le_lem_2 o.φ w) := fun σ τ t u => by
  obtain ⟨τ', t'⟩ := d σ
  have h1 := h σ τ' t' (o.φ u)
  rw [matrix_linear_mem_lem_14 hf o t' t, artin_galois_iff_lem_626, artin_galois_iff_lem_626] at h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (artin_galois_lt_lem_686 _ _).ne') h1

theorem IsSuppAbsLePred (d' : CoreArithmeticNs2824 P') (d : CoreArithmeticNs2824 P) {O : Place (AlgClosureLoc6 K) P'.Φ} {x : P'.Φ} {z : P.Φ} (h : MatrixLinearNs44 P' O x)
    (h' : MatrixLinearNs44 P (tensor_liouville_le_lem_2 o.φ O) z) (le : (tensor_liouville_le_lem_2 o.φ O).nat_deg_exists_lem z ≤ O.nat_deg_exists_lem x) : ∃ (m : ℕ) (ψ : ArtinGaloisNs82 K 1 m), 0 < m ∧ m ≤ artinGaloisDef_56 o.φ ∧
      (m = 1 → artinGaloisDef_56 o.φ = 1) ∧ aeval ![x, 1] (map (algebraMap K (AlgClosureLoc6 K)) (ψ.F 0)) =
        aeval ![x, 1] (map (algebraMap K (AlgClosureLoc6 K)) (ψ.F 1)) * o.φ z ∧ ∀ w (c c' : K), Val P' x w c → Val P z (tensor_liouville_le_lem_2 o.φ w) c' →
        ∃ a : K, a ≠ 0 ∧ a • ψ.arithmeticAction ![c, 1] = ![c', 1] := by
  obtain ⟨m, α, β, m0, m1, log_sum_prod_exists_lem, rel, mvpolyPolySumDef_62, core_arithmetic_eq_of_prime_lem_4⟩ := (matrix_linear_eq_lem_192 o.φ h.1 h'.1).2 le
  have fx : ∀ σ : AlgClosureLoc6 K ≃ₐ[K] AlgClosureLoc6 K, ∀ i < m, σ (α i) - α i = 0 ∧ σ (β i) - β i = 0 := fun σ => by
    obtain ⟨τ', t'⟩ := d' σ
    obtain ⟨τ, t⟩ := d σ
    have h1 := congrArg τ' rel
    simp only [Algebra.smul_def, map_add, map_sum, map_mul, map_pow, map_zero, t'.1, h.2 σ τ' t', matrix_linear_mem_lem_14 hf o t' t,
      h'.2 σ τ t] at h1 rel
    refine mvpolyPolySumDef_62 _ _ (Eq.trans ?_ (sub_eq_zero.2 (h1.trans rel.symm)))
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_sub, map_sub]; ring
  choose! a ha using fun i (hi : i ∈ Finset.range m) => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (α i)).2
    fun σ => sub_eq_zero.1 (fx σ i (Finset.mem_range.1 hi)).1
  choose! b hb using fun i (hi : i ∈ Finset.range m) => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (β i)).2
    fun σ => sub_eq_zero.1 (fx σ i (Finset.mem_range.1 hi)).2
  obtain ⟨G, hG⟩ : ∃ G : (ℕ → K) → MatrixLinearNs70 K 1, ∀ a, G a = ∑ i ∈ Finset.range m, C (a i) * (X 0 ^ i * X 1 ^ (m - i)) :=
    ⟨_, fun _ => rfl⟩
  have g1 : ∀ a, (G a).IsHomogeneous m := fun a => by
    rw [hG]
    refine IsHomogeneous.sum _ _ _ fun i hi => IsHomogeneous.C_mul ?_ _
    simpa only [Nat.add_sub_cancel' (Finset.mem_range.1 hi).le] using
      (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow 1 (m - i))
  have g2 : ∀ {a : ℕ → K} {α : ℕ → AlgClosureLoc6 K}, (∀ i ∈ Finset.range m, algebraMap K _ (a i) = α i) → ∀ c : AlgClosureLoc6 K,
      aeval ![c, 1] (G a) = ∑ i ∈ Finset.range m, α i * c ^ i := fun e c => by
    rw [hG, map_sum]
    exact Finset.sum_congr rfl fun i hi => by simp [e i hi]
  have coreArithmeticDef_2204 : (-(X 0 ^ m + G b)).IsHomogeneous m := ((isHomogeneous_X_pow 0 m).add (g1 b)).neg
  have artin_galois_eq_lem_10278 : ∀ c : AlgClosureLoc6 K, aeval ![c, 1] (-(X 0 ^ m + G b)) = -(c ^ m + ∑ i ∈ Finset.range m, β i * c ^ i) := fun c => by
    rw [map_neg, map_add, g2 hb]; simp
  refine ⟨m, ⟨![-(X 0 ^ m + G b), G a], Fin.forall_fin_two.2 ⟨coreArithmeticDef_2204, g1 a⟩, fun y hy => ?_⟩, m0, m1, log_sum_prod_exists_lem, ?_,
    fun w c c' e e' => ?_⟩
  · have sumDef_200 : aeval y (-(X 0 ^ m + G b)) = 0 := hy 0
    have core_arithmetic_le_lem_1694 : aeval y (G a) = 0 := hy 1
    have y2 : y 1 = 0 := by_contra fun n => by
      have e : (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] := funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩)
      refine core_arithmetic_eq_of_prime_lem_4 ((y 1)⁻¹ * y 0) (neg_eq_zero.1 ?_) ?_
      · rw [← artin_galois_eq_lem_10278, ← e, matrix_linear_eq_lem_5798 coreArithmeticDef_2204, sumDef_200, mul_zero]
      · rw [← g2 ha, ← e, matrix_linear_eq_lem_5798 (g1 a), core_arithmetic_le_lem_1694, mul_zero]
    rw [hG, map_neg, map_add, map_sum, Finset.sum_eq_zero fun i hi => by
      simp [y2, Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)]] at sumDef_200
    exact funext (Fin.forall_fin_two.2 ⟨by simpa [m0.ne'] using sumDef_200, y2⟩)
  · have artin_galois_eq_lem_1364 : ∀ {a : ℕ → K} {α : ℕ → AlgClosureLoc6 K}, (∀ i ∈ Finset.range m, algebraMap K _ (a i) = α i) →
        aeval ![x, 1] (map (algebraMap K (AlgClosureLoc6 K)) (G a)) = ∑ i ∈ Finset.range m, algebraMap _ _ (α i) * x ^ i := fun e => by
      rw [hG, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i hi => by simp [e i hi]
    change aeval _ (map _ (-(X 0 ^ m + G b))) = aeval _ (map _ (G a)) * _
    rw [map_neg, map_neg, map_add, map_add, artin_galois_eq_lem_1364 ha, artin_galois_eq_lem_1364 hb, neg_eq_iff_add_eq_zero, Finset.sum_mul, add_assoc,
      ← Finset.sum_add_distrib]
    exact Eq.trans (congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; ring)) rel
  have linear_recurrence_eq_lem_476 : ∀ A : MatrixLinearNs70 K 1, algebraMap K (AlgClosureLoc6 K) (eval ![c, 1] A) = aeval ![algebraMap K (AlgClosureLoc6 K) c, 1] A := fun A =>
    (polynomial_rings_eq_of_mvpoly_poly_lem_640 (Algebra.ofId K (AlgClosureLoc6 K)) _ A).trans
      (congrArg (aeval · A) (funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)))
  have linear_recurrence_eq_lem_486 := (artin_galois_iff_lem_674 o.φ w _).2 e'
  rw [map_sub, o.φ.commutes] at linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_500 := Place.polynomial_rings_prop_of_mvpoly_poly_lem_972 (v := w) (y := ![x, o.φ z]) (x := ![algebraMap K _ c, algebraMap K _ c'])
    (Fin.forall_fin_two.2 ⟨e, linear_recurrence_eq_lem_486⟩) (X 0 ^ m + ∑ i ∈ Finset.range m, (C (α i) * X 1 + C (β i)) * X 0 ^ i)
  rw [show aeval ![x, o.φ z] (X 0 ^ m + ∑ i ∈ Finset.range m, (C (α i) * X 1 + C (β i)) * X 0 ^ i) = 0 by
    simpa [Algebra.smul_def] using rel, zero_sub, ← map_neg, w.artin_galois_iff_lem_154, neg_eq_zero] at linear_recurrence_eq_lem_500
  have linear_recurrence_eq_lem_320 : eval ![c, 1] (-(X 0 ^ m + G b)) = eval ![c, 1] (G a) * c' := (algebraMap K (AlgClosureLoc6 K)).injective (by
    rw [map_mul, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_476, artin_galois_eq_lem_10278, g2 ha, neg_eq_iff_add_eq_zero, ← linear_recurrence_eq_lem_500, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib,
      map_add, map_sum]
    exact congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => by simp; ring))
  have linear_recurrence_eq_lem_844 : eval ![c, 1] (G a) ≠ 0 := fun n => core_arithmetic_eq_of_prime_lem_4 (algebraMap K _ c)
    (neg_eq_zero.1 (by rw [← artin_galois_eq_lem_10278, ← linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_320, n, zero_mul, map_zero])) (by rw [← g2 ha, ← linear_recurrence_eq_lem_476, n, map_zero])
  exact ⟨_, inv_ne_zero linear_recurrence_eq_lem_844, funext (Fin.forall_fin_two.2
    ⟨(congrArg (_ * ·) linear_recurrence_eq_lem_320).trans (inv_mul_cancel_left₀ linear_recurrence_eq_lem_844 c'), inv_mul_cancel₀ linear_recurrence_eq_lem_844⟩)⟩

end
end ArtinGaloisNs2890.C
