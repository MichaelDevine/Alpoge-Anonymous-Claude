import Proofs.WittVector.WittNumberFieldMvpoly46
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Proofs.WittVector.WittMvpolyPoly66
import Proofs.WittVector.WittMvpolyPolyEq35
import Proofs.MvPolynomial.MvpolyPolyRingHomEq47

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 Polynomial
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

private def auxDef_9445 {σ ι ψ : Type} (n : ℕ) (v : aux_sym_384 fun _ : σ => n) : aux_sym_384 fun _ : (σ ⊕ ι) ⊕ ψ => n :=
  ⟨(.inl (.inl v.1.1), v.1.2), v.2⟩

private def auxDef_3839 {ι φ ζ : Type} (n : ℕ) (f : φ) (v : aux_sym_384 fun _ : ζ => n) :
    aux_sym_384 fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  ⟨(.inr (.inl (f, v.1.1)), v.1.2), v.2⟩

private def aux_sym_1537 {ι φ ζ : Type} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (f : φ)
    (R : AuxStruct4 (aux_sym_7932 p) fun _ : ζ => n) : AuxStruct4 (aux_sym_7932 p) fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  MvPolynomial.X ⟨(.inr (.inr f), 0), hn⟩ ^ p ^ (n - 1) * MvPolynomial.rename (auxDef_3839 n f) R

private theorem aux_lem_13604 {ι κ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (aux_sym_7932 p) S]
    {n : ℕ} (z : aux_sym_3628 p κ S) (g : aux_sym_384 (fun _ : ι => n) → aux_sym_384 fun _ : κ => n)
    (Q : AuxStruct4 (aux_sym_7932 p) fun _ : ι => n) :
    ev (aux_sym_7932 p) _ z (MvPolynomial.rename g Q) =
      MvPolynomial.aeval (fun v => (z (g v).1.1).coeff (g v).1.2) Q :=
  MvPolynomial.aeval_rename _ _ _

private theorem of_witt_prime_lem_9 {ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (aux_sym_7932 p) S]
    {n : ℕ} (hn : 0 < n) (x : aux_sym_3628 p ι S) (Z : φ → aux_sym_3628 p ζ S) (β : φ → WittVector p S) (f : φ)
    (R : AuxStruct4 (aux_sym_7932 p) fun _ : ζ => n) :
    ev (aux_sym_7932 p) _ (aux_sym_9190.aux_sym_183.wittDef_30 x Z β) (aux_sym_1537 p hn f R) =
        aux_sym_530 (β f) R (Z f) := by
  rw [aux_sym_1537, map_mul, map_pow, aux_lem_13604]
  exact congrArg₂ (· * ·) (congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)) rfl

private theorem mvpoly_of_witt_prime_lem {σ ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (aux_sym_7932 p) S]
    {n : ℕ} (x : aux_sym_3628 p (σ ⊕ ι) S) (Z : φ → aux_sym_3628 p ζ S) (β : φ → WittVector p S)
    (Q : AuxStruct4 (aux_sym_7932 p) fun _ : σ => n) :
    ev (aux_sym_7932 p) _ (aux_sym_9190.aux_sym_183.wittDef_30 x Z β) (MvPolynomial.rename (auxDef_9445 n) Q) =
      ev (aux_sym_7932 p) _ (fun l => x (.inl l)) Q :=
  aux_lem_13604 _ _ _

private theorem witt_poly_eq_of_mvpoly_lem {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : AuxNs3197 γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : AuxNs3197 γ (σ ⊕ Option ν) (aux_sym_5760.optionDef_95 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (aux_sym_4369 : 𝒜.AuxNs6535 I)
    (hτ : aux_sym_5760.mvpolyCoeffAevalDef_4 E τ) (hℬ : aux_sym_5760.MvpolyPolyOptionStruct 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : AuxStruct4 K fun _ : ζ => n), (∀ i, (aux_sym_5760.evalProdDef ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ submoduleDef_45 p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (aux_sym_5760.evalProdDef ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈
          aux_sym_5760.submoduleDef_114 p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (aux_sym_7932 p)} (hc : mvpolyIdealAevalDef_2 I c) {m : ℕ}
    (A : Fin m → AuxStruct4 (aux_sym_7932 p) fun _ : σ => n) (R : Fin m → φ → AuxStruct4 (aux_sym_7932 p) fun _ : ζ => n)
    (hR : ∀ i f, R i f ∈ submoduleDef_45 p _ _ 1 k) (hh : MvPolynomial σ (aux_sym_7932 p))
    (H : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_7932 p) S] (x : aux_sym_3628 p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → aux_sym_3628 p ζ S),
      let c' := fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)
      (aux_sym_416 c' x 𝒜.D).coeff 0 ≠ 0 → mvpolyPolyEvalDef_8 c' x Θ 𝒜.W = 0 →
      (∀ f i, aux_sym_416 c' x 𝒜.D * Z f i = mvpolyPolyEvalDef_8 c' x Θ (𝒜.z f i)) →
      (∀ f, aux_sym_416 c' x 𝒜.D * β f = mvpolyPolyEvalDef_8 c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = aux_sym_530 (β f) (R i f) (Z f)) ∧
        ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (aux_sym_2528 p (fun _ : σ => n) _ hh) =
          ∑ i, ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (A i) * q i)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (aux_sym_7932 p) Ω] (x : aux_sym_3628 p (σ ⊕ Option ν) Ω)
    (hinj : Function.Injective (ev (aux_sym_7932 p) (fun _ : σ ⊕ Option ν => n) x))
    (hD : (aux_sym_416
        (fun g => WittVector.map (algebraMap (aux_sym_7932 p) Ω) (c g)) x ℬ.D).coeff 0 ≠ 0) :
    ∃ q : Fin m → Ω, (∀ i f (aux_sym_924 : aux_sym_3628 p (aux_sym_5760.optionDef_95 𝒜.W.natDegree M ζ) Ω) (β : WittVector
        p Ω),
      (∀ w, aux_sym_416 (fun g => WittVector.map (algebraMap (aux_sym_7932 p) Ω) (c g)) x ℬ.D * aux_sym_924 w =
        mvpolyPolyEvalDef_8 (fun g => WittVector.map (algebraMap (aux_sym_7932 p) Ω) (c g)) x 0 (ℬ.z f w)) →
      aux_sym_416 (fun g => WittVector.map (algebraMap (aux_sym_7932 p) Ω) (c g)) x ℬ.D * β =
        mvpolyPolyEvalDef_8 (fun g => WittVector.map (algebraMap (aux_sym_7932 p) Ω) (c g)) x 0 (ℬ.β f) →
      ∃ P ∈ submoduleDef_45 p
          (fun _ : aux_sym_5760.optionDef_95 𝒜.W.natDegree M ζ => n) (aux_sym_7932 p) 1 ((k' + 1 : ℕ) : ℝ),
        q i = aux_sym_530 β P aux_sym_924) ∧
      ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (aux_sym_2528 p (fun _ : σ => n) _ hh) =
        ∑ i, ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (A i) * q i := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (aux_sym_7932 p) Ω).injective p
  set c' : γ → WittVector p Ω := fun g => WittVector.map (algebraMap (aux_sym_7932 p) Ω) (c g) with hc'
  have hunit : IsUnit (aux_sym_416 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, h_step_32482, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : aux_sym_3628 p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := aux_sym_416 c' x' with hχ
  set ϑ := x (.inr none) with aux_sym_4395
  have h_step_21305 : cc.comp χ = aux_sym_416 (cc ∘ c') (cc ∘ x') := aux_sym_5760.eq_of_ring_hom_lem_290 cc c' x'
  have hc0 : mvpolyIdealAevalDef_2 I (cc ∘ c') :=
    aux_sym_5760.of_mvpoly_ideal_lem_41 (cc.comp (WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (h_step_32482.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, h_step_21305, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    have h_step_16218 : aux_sym_416 (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← h_step_21305]; exact hD0
    exact aux_sym_4369 Ω (cc ∘ c') (cc ∘ x') a hc0 h_step_16218 h.1 h.2
  obtain ⟨h_step_41925, h_step_55198, h_step_19347⟩ := aux_sym_5760.aux_sym_8529 p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have aux_sym_8921 : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => h_step_41925 (finCongr aux_sym_8921.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    h_step_55198.trans (Fintype.prod_equiv (finCongr aux_sym_8921) _ _ fun i => rfl)
  have h_step_47600 : Function.Injective fun i => cc (Θ i) := h_step_19347.comp (finCongr aux_sym_8921.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have h_step_4185 : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, h_step_21305]
    have e1 : cc ∘ c' = algebraMap (aux_sym_1256.aux_sym_7932 p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact aux_sym_5760.alg_hom_coeff_ne_zero_of_mvpoly_lem_2 p (aux_sym_1256.aux_sym_7932 p) hn x hinj (Sum.map id some)
        (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have h_step_25833 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero h_step_4185 hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, h_step_36023, aux_sym_4200⟩ := MvpolyPolyNs77.aux_lem_3650 Θ ϑ u hu'
    fun h0 => h_step_25833 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with h_step_14735
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => h_step_25833 (by rw [← hε i, map_mul, h0, zero_mul])
  have h_step_35944 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact h_step_47600 (sub_right_inj.1 this)
  have hwt : ∀ i, (aux_sym_5760.evalProdDef ε i).coeff 0 ≠ 0 :=
      aux_sym_5760.coeff_ne_zero_of_witt_prime_lem_2 p ε hε0 h_step_35944
  have h_step_14152 : (aux_sym_416 c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  set aux_sym_4569 := h_step_32482.unit with h_step_38058
  have h_step_16664 : (aux_sym_4569 : WittVector p Ω) = χ 𝒜.D := h_step_32482.unit_spec
  have aux_sym_5102 : ∀ i, mvpolyPolyEvalDef_8 c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [mvpolyPolyEvalDef_8, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_step_12450 : ∀ j f w,
      χ 𝒜.D * (↑aux_sym_4569⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) = mvpolyPolyEvalDef_8 c' x' (Θ j) (𝒜.z f w) :=
    fun j f w => by rw [← h_step_16664, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have h_step_11827 : ∀ j f, χ 𝒜.D * (↑aux_sym_4569⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) = mvpolyPolyEvalDef_8 c' x' (Θ j)
      (𝒜.β f) :=
    fun j f => by rw [← h_step_16664, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have H1 := fun j => H Ω x' (Θ j) (fun f => ↑aux_sym_4569⁻¹ * ((𝒜.β f).map χ).eval (Θ j))
    (fun f w => ↑aux_sym_4569⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) h_step_14152 (aux_sym_5102 j)
  have H2 : ∀ j, _ := fun j => H1 j (fun f w => h_step_12450 j f w) (fun f => h_step_11827 j f)
  choose aux_sym_9685 h_step_12684 h_step_15132 using H2
  have h_step_46939 : ∀ (aux_sym_924 : aux_sym_3628 p (aux_sym_5760.optionDef_95 𝒜.W.natDegree M ζ) Ω) f, (∀ w, aux_sym_416
      c' x ℬ.D * aux_sym_924 w =
      mvpolyPolyEvalDef_8 c' x 0 (ℬ.z f w)) →
      ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = aux_sym_924 (.inl j) := by
    intro aux_sym_924 f h_step_2853 j
    obtain ⟨-, -, h_step_22433⟩ := hf f
    obtain ⟨h_step_56029, -, -, -⟩ := h_step_22433 aux_sym_924 h_step_2853
    rw [hW] at h_step_56029
    exact (h_step_36023 j j.2).trans (h_step_56029 j).symm
  have hTU : ∀ (aux_sym_924 : aux_sym_3628 p (aux_sym_5760.optionDef_95 𝒜.W.natDegree M ζ) Ω) f, (∀ w, aux_sym_416 c' x
      ℬ.D * aux_sym_924 w =
      mvpolyPolyEvalDef_8 c' x 0 (ℬ.z f w)) → cc (∑ i, aux_sym_5760.evalProdDef ε i ^ E) * cc (aux_sym_924
          (.inr (.inr ()))) = 1 := by
    intro aux_sym_924 f h_step_2853
    obtain ⟨-, -, h_step_22433⟩ := hf f
    obtain ⟨-, -, -, h_step_27368⟩ := h_step_22433 aux_sym_924 h_step_2853
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext (h_step_46939 aux_sym_924 f h_step_2853), h_step_27368, map_one]
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  obtain ⟨aux_sym_574, h_step_52837⟩ := hunit
  have h_step_5707 : ∀ w, aux_sym_416 c' x ℬ.D * ((↑aux_sym_574⁻¹ : WittVector p Ω) * mvpolyPolyEvalDef_8 c' x 0
      (ℬ.z f₀ w)) =
      mvpolyPolyEvalDef_8 c' x 0 (ℬ.z f₀ w) := fun w => by rw [← h_step_52837, Units.mul_inv_cancel_left]
  have h_step_12165 : cc (∑ i, aux_sym_5760.evalProdDef ε i ^ E) ≠ 0 := fun h0 => by
    have := hTU _ f₀ h_step_5707
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have h_step_7560 : cc (∑ i, aux_sym_5760.evalProdDef ε i ^ E) ^ p ^ (n - 1) =
      ∑ j, (aux_sym_5760.evalProdDef ε j).coeff 0 ^ (E * p ^ (n - 1)) := by
    rw [map_sum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, pow_mul]
    rfl
  refine ⟨fun i => (cc (∑ i, aux_sym_5760.evalProdDef ε i ^ E) ^ p ^ (n - 1))⁻¹ *
    ∑ j, (aux_sym_5760.evalProdDef ε j).coeff 0 ^ (E * p ^ (n - 1)) * aux_sym_9685 j i, ?_, ?_⟩
  · intro i f aux_sym_924 β h_step_2853 hβ
    obtain ⟨h_step_29485, h_step_2650, h_step_22433⟩ := hf f
    obtain ⟨h_step_56029, h_step_45103, h_step_46338, -⟩ := h_step_22433 aux_sym_924 h_step_2853
    rw [hW] at h_step_56029 h_step_45103 h_step_46338
    set h_step_36797 := h_step_29485.unit with h_step_52520
    have h_step_35630 : (h_step_36797 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := h_step_29485.unit_spec
    set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω := fun j o => o.elim
      (↑h_step_36797⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) fun w => ↑aux_sym_4569⁻¹ * ((𝒜.z f w).map χ).eval (Θ j) with h_step_30936
    have hβ' : β = ↑aux_sym_4569⁻¹ * ↑h_step_36797 := by
      have := h_step_2650 β hβ
      rw [← h_step_16664, ← h_step_35630] at this
      rw [← this, Units.inv_mul_cancel_left]
    have h_step_42999 : ∀ j, (↑aux_sym_4569⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω).coeff 0 =
        (Z' j none).coeff 0 * β.coeff 0 := fun j => by
      have e : (↑aux_sym_4569⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω) = Z' j none * β := by
        simp only [hβ', h_step_30936, Option.elim]
        calc (↑aux_sym_4569⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω)
            = ↑aux_sym_4569⁻¹ * ((𝒜.β f).map χ).eval (Θ j) * (↑h_step_36797⁻¹ * ↑h_step_36797) := by rw [Units.inv_mul, mul_one]
          _ = _ := by ring
      rw [e, WittVector.mul_coeff_zero]
    set R' : AuxStruct4 (aux_sym_7932 p) (fun _ : Option ζ => n) :=
      MvPolynomial.rename (aux_sym_5760.optionDef_106 n) (R i f) * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n
          - 1)
      with hR'
    have h_step_4424 : R' ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact aux_sym_3570 (aux_sym_5760.mvpoly_mem_of_prime_lem_5 p _ (hR i f)) (aux_sym_5760.aux_mem_lem_1147 p _
          hn none)
    have hy : ∀ j, aux_sym_9685 j i = β.coeff 0 ^ p ^ (n - 1) * ev (aux_sym_7932 p) (fun _ : Option ζ => n) (Z' j) R' :=
        fun j => by
      have e1 : ev (aux_sym_7932 p) (fun _ : Option ζ => n) (Z' j) R' =
          ev (aux_sym_7932 p) (fun _ : ζ => n) (fun w => (↑aux_sym_4569⁻¹ : WittVector p Ω) *
          ((𝒜.z f w).map χ).eval (Θ j)) (R i f) * (Z' j none).coeff 0 ^ p ^ (n - 1) := by
        rw [hR', map_mul, map_pow]
        congr 1
        · exact MvPolynomial.aeval_rename _ _ _
        · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
      rw [h_step_12684 j i f, aux_sym_530, h_step_42999 j, e1, mul_pow]
      ring
    have h_step_34485 : ∀ j w, ε j ^ M * Z' j w = ∑ l, aux_sym_924 (.inr (.inl (w, l))) * ε j ^ (M - l) := by
      intro j w
      cases w with
      | none =>
        exact MvpolyPolyNs77.sum_eq_lem_172 h_step_36797 (ε j) _ _ _
          (aux_sym_4200 M ((𝒜.β f).map χ) j (Polynomial.natDegree_map_le.trans (hM f).1)) h_step_46338
      | some w =>
        exact MvpolyPolyNs77.sum_eq_lem_172 aux_sym_4569 (ε j) _ _ _
          (aux_sym_4200 M ((𝒜.z f w).map χ) j (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (h_step_45103 w)
    have key := tr p (aux_sym_7932 p) (aux_sym_5760.optionDef_95 𝒜.W.natDegree M ζ) (Option ζ) Ω aux_sym_924 ε Z'
      (fun w j => .inr (.inl (w, j)))
      R' hwt (fun j hj => ⟨.inl ⟨j, hj⟩, h_step_46939 aux_sym_924 f h_step_2853 ⟨j, hj⟩⟩) h_step_34485 h_step_4424
    obtain ⟨P₁, hP₁, h_step_17301⟩ := Submodule.mem_map.1 key
    refine ⟨MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩ ^ p ^ (n - 1) * P₁, ?_, ?_⟩
    · have := aux_sym_3570 (aux_sym_5760.aux_mem_lem_1147 p (aux_sym_7932 p) hn (.inr (.inr ()) :
        aux_sym_5760.optionDef_95 𝒜.W.natDegree M ζ)) hP₁
      convert this using 2
      push_cast
      ring
    · have hX : ev (aux_sym_7932 p) (fun _ : aux_sym_5760.optionDef_95 𝒜.W.natDegree M ζ => n) aux_sym_924
          (MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩) = (aux_sym_924 (.inr (.inr ()))).coeff 0 :=
        MvPolynomial.aeval_X _ _
      have ht : (aux_sym_924 (.inr (.inr ()))).coeff 0 ^ p ^ (n - 1) =
          (cc (∑ i, aux_sym_5760.evalProdDef ε i ^ E) ^ p ^ (n - 1))⁻¹ := by
        rw [← inv_pow, ← eq_inv_of_mul_eq_one_right (hTU aux_sym_924 f h_step_2853)]
        rfl
      rw [aux_sym_530, map_mul, map_pow, hX, ht]
      erw [h_step_17301]
      simp only [hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  · have e : ∀ j, ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (aux_sym_2528 p (fun _ : σ => n) _ hh) =
        ∑ i, ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (A i) * aux_sym_9685 j i := h_step_15132
    symm
    calc ∑ i, ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (A i) *
          ((cc (∑ i, aux_sym_5760.evalProdDef ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (aux_sym_5760.evalProdDef ε j).coeff 0 ^ (E * p ^ (n - 1)) * aux_sym_9685 j i)
        = (cc (∑ i, aux_sym_5760.evalProdDef ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (aux_sym_5760.evalProdDef ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ∑ i, ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (A i) * aux_sym_9685 j i := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = (cc (∑ i, aux_sym_5760.evalProdDef ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (aux_sym_5760.evalProdDef ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (aux_sym_2528 p (fun _ : σ => n) _ hh) := by
          simp only [← e]
      _ = _ := by
          rw [← Finset.sum_mul, ← h_step_7560, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h_step_12165), one_mul]

private theorem of_witt_mvpoly_lem_21 {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : AuxNs3197 γ (σ ⊕ ν) ζ
    φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' kt e : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : AuxNs3197 γ (σ ⊕ Option ν) (aux_sym_5760.optionDef_95 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
        (hk : k ≤ kt)
    (hk' : k' + 1 ≤ kt)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (aux_sym_4369 : 𝒜.AuxNs6535 I)
    (hτ : aux_sym_5760.mvpolyCoeffAevalDef_4 E τ) (hℬ : aux_sym_5760.MvpolyPolyOptionStruct 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : AuxStruct4 K fun _ : ζ => n), (∀ i, (aux_sym_5760.evalProdDef ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ submoduleDef_45 p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (aux_sym_5760.evalProdDef ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈
          aux_sym_5760.submoduleDef_114 p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (aux_sym_7932 p)} (hc : mvpolyIdealAevalDef_2 I c)
    (imp : wittMvpolyAlgHomDef_3 𝒜 p n k e c) : wittMvpolyAlgHomDef_3 ℬ p n kt e c := by
  obtain ⟨m, A, R, hh, h0, he, h_step_10155, H⟩ := imp
  have hA : ∀ i, A i ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 ((kt : ℕ) : ℝ) := fun i =>
    aux_sym_6919.2 fun a ha => (aux_sym_6919.1 (h_step_10155 i).1 a ha).trans (Nat.cast_le.2 hk)
  rcases aux_sym_9190.aux_sym_183.aux_sym_9994 ℬ hℬ.trivial p n hn c with
    aux_sym_6647 | ⟨Ω, _, _, _, x₀, Z₀, β₀, hinj, h_step_19176, h_step_50784, hβ₀, hG⟩
  · refine ⟨m, A, fun _ _ => 0, hh, h0, he, fun i => ⟨hA i, fun _ => Submodule.zero_mem _⟩, ?_⟩
    intro S _ _ _ x Θ β Z _ hD
    exact absurd (aux_sym_6647 S x) hD
  obtain ⟨q₀, hq₀, h_step_24555⟩ :=
    witt_poly_eq_of_mvpoly_lem hn hM aux_sym_4369 hτ hℬ tr hc A R (fun i f => (h_step_10155 i).2 f) hh H Ω x₀ hinj h_step_19176
  choose P hP h_step_8840 using fun i f => hq₀ i f (Z₀ f) (β₀ f) (h_step_50784 f) (hβ₀ f)
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  refine ⟨m, A, P, hh, h0, he, fun i => ⟨hA i, fun f =>
    aux_sym_6919.2 fun a ha => (aux_sym_6919.1 (hP i f) a ha).trans (Nat.cast_le.2 hk')⟩, ?_⟩
  intro S _ _ _ x Θ β Z _ hD hΘ aux_sym_5944 hβ
  have key := fun G hG₀ => hG G hG₀ S x Θ Z β hD hΘ aux_sym_5944 hβ
  refine ⟨fun i => aux_sym_530 (β f₀) (P i f₀) (Z f₀), fun i f => ?_, ?_⟩
  · have := key (aux_sym_1537 p hn f₀ (P i f₀) - aux_sym_1537 p hn f (P i f))
      (by rw [map_sub, of_witt_prime_lem_9, of_witt_prime_lem_9, ← h_step_8840, ← h_step_8840, sub_self])
    rwa [map_sub, of_witt_prime_lem_9, of_witt_prime_lem_9, sub_eq_zero] at this
  · have := key (MvPolynomial.rename (auxDef_9445 n) (aux_sym_2528 p _ _ hh) -
        ∑ i, MvPolynomial.rename (auxDef_9445 n) (A i) * aux_sym_1537 p hn f₀ (P i f₀))
      (by simp only [map_sub, map_sum, map_mul, mvpoly_of_witt_prime_lem, of_witt_prime_lem_9, ← h_step_8840]; rw [h_step_24555, sub_self])
    simpa only [map_sub, map_sum, map_mul, mvpoly_of_witt_prime_lem, of_witt_prime_lem_9, sub_eq_zero] using this

private theorem coeff_of_witt_lem_6 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (w : WittVector p S)
    (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private theorem AuxNs6762.aux_le_lem_2123 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have h2 := hG.2 b
  unfold aux_sym_6031 at h2
  omega

private theorem AuxNs6762.aux_le_lem_5868 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : 2 * b + 4 ≤ G b := by
  have h0 : 2 * b + 4 ≤ (b + 2) ^ 2 := by nlinarith
  have h1 : (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have he : 2 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
  have h2 : (a + b + 2) ^ 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
  have h3 : (a + b + 2) ^ (a + 10) ^ 2 ≤ G b := hG.2 b
  exact h0.trans (h1.trans (h2.trans h3))

private theorem AuxNs6762.aux_lem_192 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) :
    Monotone fun i => G^[i] b := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_right _ 2).trans (hG.aux_le_lem_2123 _)

private theorem AuxNs57.aux_sym_2842 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (b : ℕ) :
    G (b + 1) + b + 1 ≤ G' b := by
  have hG := h.1
  have aux_sym_7858 : G^[3] b = G (G (G b)) := rfl
  have h3 : G^[3] b ≤ G^[9] b := hG.aux_lem_192 b (by norm_num)
  have hb1 : G (b + 1) ≤ G (G b) := hG.1 ((Nat.le_add_right _ 1).trans (hG.aux_le_lem_2123 b))
  have hy : G b + 2 ≤ G (G b) := hG.aux_le_lem_2123 _
  have hb : b + 2 ≤ G b := hG.aux_le_lem_2123 b
  have hd := hG.aux_le_lem_5868 (G (G b))
  have := h.2 b
  omega

theorem aux_lem_27696 : auxDef_8818 := by
  intro a G G' aux_sym_5024 aux_sym_6778 N M n k hna hn
  obtain ⟨E, k₀, h_step_19626, hE, tr⟩ := aux_sym_6778 N M n (k + 1) hna hn
  refine ⟨E, k + k₀ + 1, ?_, hE, by omega, ?_⟩
  · have := aux_sym_5024.aux_sym_2842 (N + M + k)
    have e : N + M + (k + 1) = N + M + k + 1 := by omega
    rw [e] at h_step_19626
    omega
  intro γ σ ν ζ φ _ _ 𝒜 I τ ℬ hN hM aux_sym_4369 hτ hℬ p _ c e hc imp
  subst hN
  refine of_witt_mvpoly_lem_21 (k' := k₀) (kt := k + k₀ + 1) hn (by omega) (by omega) hM aux_sym_4369 hτ hℬ ?_
    hc imp
  intro p _ K _ _ η ζ' Ω _ _ x ε Z b R hw h_step_36023 aux_sym_4200 hR
  have key := tr p K η ζ' Ω x ε Z b R hw h_step_36023 aux_sym_4200 hR
  convert key using 2 with i
  rw [coeff_of_witt_lem_6, pow_mul]

end aux_sym_4781.aux_sym_9190.AuxNs896
