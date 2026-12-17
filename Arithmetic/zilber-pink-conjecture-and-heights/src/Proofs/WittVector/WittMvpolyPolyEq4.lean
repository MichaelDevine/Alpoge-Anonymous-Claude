module
public import Proofs.WittVector.WittMvpolyPoly18
public import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem14

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_280
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 Polynomial

variable {γ ι : Type}

theorem eq_of_ring_hom_lem_290 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S) (x : ι → S) :
    f.comp (aux_sym_636 c x) = aux_sym_636 (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext (fun _ => by simp [aux_sym_636]) fun i => by cases i <;> simp [aux_sym_636]

theorem of_mvpoly_ideal_lem_41 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → S} (h : AuxNs1139 I c) : AuxNs1139 I (f ∘ c) := by
  have e : ∀ g : MvPolynomial γ ℤ, MvPolynomial.aeval (f ∘ c) g = f (MvPolynomial.aeval c g) := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  exact fun g hg => by rw [e, h g hg, map_zero]

theorem alg_hom_coeff_ne_zero_of_mvpoly_lem_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω]
    {n : ℕ} (hn : 0 < n) (x : aux_sym_3628 p ι Ω) (hx : Function.Injective (ev K (fun _ : ι => n) x)) {κ : Type}
    (e : κ → ι) (θ : ι) (he : ∀ l, e l ≠ θ) (c : γ → K) (W : Polynomial (MvPolynomial (γ ⊕ κ) ℤ))
    (hW : W.Monic) :
    W.eval₂ (aux_sym_636 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → AuxStruct4 K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* AuxStruct4 K fun _ : ι => n := aux_sym_636 (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : AuxStruct4 K (fun _ : ι => n) →ₐ[K] Polynomial (AuxStruct4 K fun _ : ι => n) :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : AuxStruct4 K (fun _ : ι => n) →+* Polynomial (AuxStruct4 K fun _ : ι => n)).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, aux_sym_636]) fun i => ?_
    rcases i with g | l
    · simp [h, aux_sym_636, φ]
    · have aux_sym_8036 : (⟨(e l, 0), hn⟩ : aux_sym_384 fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : aux_sym_384 fun _ : ι => n => w.1.1) h')
      simp only [h, aux_sym_636, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (if_neg aux_sym_8036)
  have hQ : (φ : AuxStruct4 K (fun _ : ι => n) →+* Polynomial (AuxStruct4 K fun _ : ι => n)) (W.eval₂ h (v θ)) = W.map h := by
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map]
    have hX : (φ : AuxStruct4 K (fun _ : ι => n) →+* Polynomial (AuxStruct4 K fun _ : ι => n)) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (if_pos rfl)
    rw [hX, Polynomial.eval₂_C_X]
  have aux_sym_8036 : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have aux_sym_398 : (ev K (fun _ : ι => n) x : AuxStruct4 K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (aux_sym_636 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, aux_sym_636]) fun i => ?_
      rcases i with g | l
      · simp [h, aux_sym_636, ev]
      · simp only [h, aux_sym_636, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← aux_sym_398]
  exact (map_ne_zero_iff _ hx).2 aux_sym_8036

def optionDef_106 {ζ : Type} (n : ℕ) (v : aux_sym_384 fun _ : ζ => n) : aux_sym_384 fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

theorem aux_injective_lem_306 {ζ : Type} (n : ℕ) : Function.Injective (optionDef_106 (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  simp only [optionDef_106, Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem mvpoly_mem_of_prime_lem_5 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} {k : ℝ}
    {R : AuxStruct4 K fun _ : ζ => n} (hR : R ∈ submoduleDef_45 p _ K 1 k) : MvPolynomial.rename (optionDef_106 n) R ∈ submoduleDef_45 p _ K 1 k := by
  classical
  refine aux_sym_6919.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (aux_injective_lem_306 n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (aux_sym_6919.1 hR a ha)
  rw [aux_sym_377, aux_sym_377, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (aux_injective_lem_306 n)]
  rfl

theorem eq_of_prime_lem_31 (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem aux_mem_lem_1147 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} (hn : 0 < n) (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : AuxStruct4 K fun _ : ζ => n) ^ p ^ (n - 1) ∈ submoduleDef_45 p _ K 1 1 := by
  have h1 : (MvPolynomial.X ⟨(w, 0), hn⟩ : AuxStruct4 K fun _ : ζ => n) ∈ submoduleDef_45 p _ K 1 ((p : ℝ) / (p : ℝ) ^ n) := by
    refine aux_sym_6919.2 fun a ha => le_of_eq ?_
    rw [aux_iff_lem_956.1 (AuxNs2845.aux_mem_lem_440 (p := p) (K := K) 1 ⟨(w, 0), hn⟩) a ha]
    simp [aux_sym_3308]
  have := aux_mem_lem_1507 h1 (p ^ (n - 1))
  rwa [eq_of_prime_lem_31 p hn] at this

theorem mem_of_witt_prime_lem_3 (aux_sym_8186 : wittPrimeDef_11) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {a : ℝ} {s : S}
    (hs : s ∈ submoduleDef_114 p K n x a) (m : ℕ) : s ^ m ∈ submoduleDef_114 p K n x (m * a) := by
  obtain ⟨-, h1, hmul, -⟩ := aux_sym_8186 p K n η S x
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    have := hmul _ _ _ _ ih hs
    rwa [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]

theorem sum_eq_lem_60 {S : Type} [CommRing S] {M : ℕ} (v : Sˣ) (ε A : S) (B Z : Fin (M + 1) → S)
    (hA : ε ^ M * A = ∑ j, B j * ε ^ (M - j)) (aux_sym_5944 : ∀ j, (v : S) * Z j = B j) :
    ε ^ M * (↑v⁻¹ * A) = ∑ j, Z j * ε ^ (M - j) := by
  have e : ∀ j, Z j = ↑v⁻¹ * B j := fun j => by rw [← aux_sym_5944 j, Units.inv_mul_cancel_left]
  simp_rw [e, mul_assoc, ← Finset.mul_sum, ← hA]
  ring

theorem coeff_ne_zero_of_witt_prime_lem (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ} (ε : Fin N → WittVector p Ω)
    (h0 : ∀ i, (ε i).coeff 0 ≠ 0) (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (aux_sym_257 ε i).coeff 0 ≠ 0 := by
  have hm : (∏ j, (X - C (ε j))).map (WittVector.constantCoeff : WittVector p Ω →+* Ω) =
      ∏ j, (X - C ((ε j).coeff 0)) := by
    simp [Polynomial.map_prod]
  have e : (aux_sym_257 ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (aux_sym_257 ε i) = _
    rw [aux_sym_257, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, hm]
    rfl
  rw [e]
  refine mul_ne_zero ?_ (h0 i)
  refine (Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero (RingHom.id Ω) ?_
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem aux_lem_3349 : auxDef_13844 := by
  intro aux_sym_8186 trace expansion aux_sym_8529 aux_sym_7162 N M n k hn
  obtain ⟨E, k₁, hE, tr⟩ := trace N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), hE, le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM aux_sym_4369 hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine aux_sym_7162 γ σ (Option ν) (Base 𝒜.W.natDegree M ζ) φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn
    hℬ.trivial ?_
  intro Ω _ _ _ x β aux_sym_924 c' hinj hD h_step_2853 hβ
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) Ω).injective p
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

end aux_sym_5167.V.aux_sym_280
