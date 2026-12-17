module
public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.General.AuxLeLemmas21
public import Proofs.WittVector.WittMvpolyPolyEq4
public import Proofs.WittVector.WittMvpolySubmoduleMono
public import Proofs.Polynomial.PolyFinsetCardEq
public import Proofs.WittVector.WittPolyIdealEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 Polynomial aux_sym_5167.V.aux_sym_280

private theorem of_trace_lem_3 (G : ℕ → ℕ) (trace : wittPrimeCoeffDef_7 G)
    (aux_sym_7162 : AuxNs6245) : wittMvpolyPolyDef_6 fun b => G (b + 1) + b + 1 := by
  have aux_sym_8186 := aux_sym_5167.V.aux_sym_280.aux_sym_10562
  have expansion := aux_sym_5167.V.aux_sym_280.aux_lem_321
  have aux_sym_8529 := aux_sym_5167.V.aux_sym_280.aux_sym_8529
  intro N M n k hn
  obtain ⟨E, k₁, h_step_19626, hE, tr⟩ := trace N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), ?_, hE, le_max_left _ _, ?_⟩
  · have e : N + M + n + (k + 1) = N + M + n + k + 1 := by omega
    rw [e] at h_step_19626
    have hmax : max k (k₁ + 1) ≤ k + k₁ + 1 := max_le (by omega) (by omega)
    show E + max k (k₁ + 1) ≤ G (N + M + n + k + 1) + (N + M + n + k) + 1
    omega
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM aux_sym_4369 hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine aux_sym_7162 γ σ (Option ν) (Base 𝒜.W.natDegree M ζ) φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn
    hℬ.trivial ?_
  intro Ω _ _ _ x β aux_sym_924 c' hinj hD h_step_2853 hβ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) Ω).injective p
  have hunit : IsUnit (aux_sym_636 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, h_step_32482, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  obtain ⟨h_step_29485, h_step_2650, h_step_22433⟩ := hf f
  obtain ⟨h_step_56029, h_step_45103, h_step_46338, h_step_27368⟩ := h_step_22433 aux_sym_924 h_step_2853
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : aux_sym_3628 p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := aux_sym_636 c' x' with hχ
  set ϑ := x (.inr none) with aux_sym_4395
  have h_step_21305 : cc.comp χ = aux_sym_636 (cc ∘ c') (cc ∘ x') := eq_of_ring_hom_lem_290 cc c' x'
  have hc0 : AuxNs1139 I (cc ∘ c') :=
    of_mvpoly_ideal_lem_41 (cc.comp (WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (h_step_32482.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, h_step_21305, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map]
    by_contra! h
    have h_step_16218 : aux_sym_636 (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← h_step_21305]; exact hD0
    exact aux_sym_4369 Ω (cc ∘ c') (cc ∘ x') a hc0 h_step_16218 h.1 h.2
  obtain ⟨h_step_41925, h_step_55198, h_step_19347⟩ := aux_sym_8529 p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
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
    exact alg_hom_coeff_ne_zero_of_mvpoly_lem_2 p (aux_sym_1256.aux_sym_7932 p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have h_step_25833 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero h_step_4185 hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, h_step_36023, aux_sym_4200⟩ := expansion (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => h_step_25833 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with h_step_14735
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => h_step_25833 (by rw [← hε i, map_mul, h0, zero_mul])
  have h_step_35944 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact h_step_47600 (sub_right_inj.1 this)
  have hwt : ∀ i, (aux_sym_257 ε i).coeff 0 ≠ 0 := coeff_ne_zero_of_witt_prime_lem p ε hε0 h_step_35944
  rw [hW] at h_step_56029 h_step_45103 h_step_46338
  have h_step_25376 : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = aux_sym_924 (.inl j) := fun j =>
    (h_step_36023 j j.2).trans (h_step_56029 j).symm
  have h_step_14152 : (aux_sym_636 c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  obtain ⟨R, h_step_52766, hR⟩ := fibre Ω x' h_step_14152
  set aux_sym_4569 := h_step_32482.unit with h_step_38058
  set h_step_36797 := h_step_29485.unit with h_step_52520
  have h_step_16664 : (aux_sym_4569 : WittVector p Ω) = χ 𝒜.D := h_step_32482.unit_spec
  have h_step_35630 : (h_step_36797 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := h_step_29485.unit_spec
  set aux_sym_10136 : Fin 𝒜.W.natDegree → aux_sym_3628 p ζ Ω := fun i w => ↑aux_sym_4569⁻¹ * ((𝒜.z f w).map χ).eval (Θ i) with h_step_1122
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑h_step_36797⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (aux_sym_10136 i) with h_step_30936
  have aux_sym_5102 : ∀ i, mvpolyPolyEvalDef_14 c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [mvpolyPolyEvalDef_14, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_step_12450 : ∀ i w, χ 𝒜.D * aux_sym_10136 i w = mvpolyPolyEvalDef_14 c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← h_step_16664, h_step_1122]
    simp only [Units.mul_inv_cancel_left]
    rw [Polynomial.eval_map]
    rfl
  have h_step_11827 : ∀ i, χ 𝒜.D * (↑aux_sym_4569⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = mvpolyPolyEvalDef_14 c' x' (Θ i) (𝒜.β f) :=
    fun i => by
      rw [← h_step_16664, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑aux_sym_4569⁻¹ * ↑h_step_36797 := by
    have := h_step_2650 β hβ
    rw [← h_step_16664, ← h_step_35630] at this
    rw [← this, Units.inv_mul_cancel_left]
  have h_step_45916 : cc β ≠ 0 := by rw [hβ']; exact ((aux_sym_4569⁻¹ * h_step_36797).isUnit.map cc).ne_zero
  have h_step_42999 : ∀ i, cc (↑aux_sym_4569⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    have e : (↑aux_sym_4569⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) = Z' i none * β := by
      simp only [hβ', h_step_30936, Option.elim]
      calc (↑aux_sym_4569⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω)
          = ↑aux_sym_4569⁻¹ * ((𝒜.β f).map χ).eval (Θ i) * (↑h_step_36797⁻¹ * ↑h_step_36797) := by rw [Units.inv_mul, mul_one]
        _ = _ := by ring
    rw [e, map_mul]
  set R' : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (optionDef_106 n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1) with hR'
  have h_step_4424 : R' ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact aux_sym_3570 (mvpoly_mem_of_prime_lem_5 p _ h_step_52766) (aux_mem_lem_1147 p _ hn none)
  have aux_sym_398 : ∀ i, ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_10136 i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [hR', map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have h_step_21673 : ∀ i, ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀ =
      cc (↑aux_sym_4569⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_10136 i) R := fun i => by
    have h3 := h_step_11827 i
    have h2 := h_step_12450 i
    have h1 := aux_sym_5102 i
    exact hR (Θ i) _ (aux_sym_10136 i) h1 h2 h3
  have hy : ∀ i, ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    rw [aux_sym_398, h_step_21673 i, h_step_42999 i, mul_pow]
    calc cc (Z' i none) ^ p ^ (n - 1) * cc β ^ p ^ (n - 1) * ev (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_10136 i) R *
          (cc β ^ p ^ (n - 1))⁻¹
        = ev (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_10136 i) R * cc (Z' i none) ^ p ^ (n - 1) *
          (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ h_step_45916), mul_one]
  have h_step_34485 : ∀ i w, ε i ^ M * Z' i w = ∑ j, aux_sym_924 (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    intro i w
    cases w with
    | none =>
      exact sum_eq_lem_60 h_step_36797 (ε i) _ _ _
        (aux_sym_4200 M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) h_step_46338
    | some w =>
      exact sum_eq_lem_60 aux_sym_4569 (ε i) _ _ _
        (aux_sym_4200 M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (h_step_45103 w)
  have key := tr p (aux_sym_1256.aux_sym_7932 p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω aux_sym_924 ε Z' (fun w j => .inr (.inl (w, j)))
    R' _ hwt (fun j hj => ⟨.inl ⟨j, hj⟩, h_step_25376 ⟨j, hj⟩⟩) h_step_34485 h_step_4424 hy
  have hTU : cc (∑ i, aux_sym_257 ε i ^ E) * cc (aux_sym_924 (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε]
    have h_step_55675 : (fun j : Fin 𝒜.W.natDegree => (∏ i, (X - C (ε i))).coeff j) = fun j => aux_sym_924 (.inl j) :=
      funext h_step_25376
    rw [h_step_55675, h_step_27368, map_one]
  obtain ⟨mono, -, hmul, hgen, -⟩ := aux_sym_8186 p (aux_sym_1256.aux_sym_7932 p) n (Base 𝒜.W.natDegree M ζ) Ω aux_sym_924
  have hU : cc (aux_sym_924 (.inr (.inr ()))) ^ p ^ (n - 1) ∈ submoduleDef_114 p (aux_sym_1256.aux_sym_7932 p) n aux_sym_924 1 := by
    have h0 := hgen (.inr (.inr ())) 0 hn
    have := mem_of_witt_prime_lem_3 aux_sym_8186 p (aux_sym_1256.aux_sym_7932 p) n aux_sym_924 h0 (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, eq_of_prime_lem_31 p hn] at this
  refine ⟨cc (aux_sym_924 (.inr (.inr ()))) ^ p ^ (n - 1) * ((∑ i, aux_sym_257 ε i ^ E).coeff 0 ^ p ^ (n - 1) *
    (ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)), ?_, ?_⟩
  · refine mono ?_ (hmul _ _ _ _ hU key)
    rw [Nat.cast_max]
    push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (aux_sym_924 (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, aux_sym_257 ε i ^ E) ^ p ^ (n - 1) * _))
    symm
    calc cc β ^ p ^ (n - 1) * (cc (aux_sym_924 (.inr (.inr ()))) ^ p ^ (n - 1) *
          (cc (∑ i, aux_sym_257 ε i ^ E) ^ p ^ (n - 1) *
            (ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)))
        = (cc (∑ i, aux_sym_257 ε i ^ E) * cc (aux_sym_924 (.inr (.inr ())))) ^ p ^ (n - 1) *
          ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by
          ring
      _ = _ := by rw [hTU, one_pow, one_mul, mul_inv_cancel₀ (pow_ne_zero _ h_step_45916), mul_one]

theorem aux_lem_10020 : auxDef_2026 := by
  intro aux_sym_7162 G G' hG trace N M n k hn
  obtain ⟨E, k', hb, aux_sym_5108⟩ := of_trace_lem_3 G trace aux_sym_7162 N M n k hn
  refine ⟨E, k', hb.trans (hG.le (i := 3) ?_ (by norm_num)), aux_sym_5108⟩
  set b := N + M + n + k
  have h1 : b + 1 ≤ G^[2] b := hG.1.up (i := 1) (by simpa using hG.1.aux_sym_117 b) (by norm_num)
  have h2 : G (b + 1) ≤ G^[2] b := by simpa using hG.1.aux_le_lem_6 (i := 1) (by simpa using hG.1.aux_sym_117 b)
  have := hG.1.aux_sym_266 h2 h1
  simpa [Nat.add_assoc] using this

end aux_sym_5167.V.aux_sym_7037.AuxNs207
