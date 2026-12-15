module
public import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleWitt
public import Proofs.MatrixLinear.PolynomialRingsNs940PointMatrixLinearMemPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CombinatoricsGraphNs30
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Polynomial

variable {γ ι : Type}

theorem witt_subspace_eq_lem_2296 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S) (x : ι → S) :
    f.comp (abelianHeightsDef_36 c x) = abelianHeightsDef_36 (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext (fun _ => by simp [abelianHeightsDef_36]) fun i => by cases i <;> simp [abelianHeightsDef_36]

theorem witt_subspace_prop_of_mvpoly_poly_lem_276 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → S} (h : MatrixLinearNs402 I c) : MatrixLinearNs402 I (f ∘ c) := by
  have e : ∀ g : MvPolynomial γ ℤ, MvPolynomial.aeval (f ∘ c) g = f (MvPolynomial.aeval c g) := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  exact fun g hg => by rw [e, h g hg, map_zero]

theorem coeff_ne_zero_of_mvpoly_poly_lem_20 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω]
    {n : ℕ} (hn : 0 < n) (x : ArtinGaloisNs1088 p ι Ω) (hx : Function.Injective (ev K (fun _ : ι => n) x)) {κ : Type}
    (e : κ → ι) (θ : ι) (he : ∀ l, e l ≠ θ) (c : γ → K) (W : Polynomial (MvPolynomial (γ ⊕ κ) ℤ))
    (hW : W.Monic) :
    W.eval₂ (abelianHeightsDef_36 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → CoreArithmeticNs16 K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* CoreArithmeticNs16 K fun _ : ι => n := abelianHeightsDef_36 (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : CoreArithmeticNs16 K (fun _ : ι => n) →ₐ[K] Polynomial (CoreArithmeticNs16 K fun _ : ι => n) :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : CoreArithmeticNs16 K (fun _ : ι => n) →+* Polynomial (CoreArithmeticNs16 K fun _ : ι => n)).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, abelianHeightsDef_36]) fun i => ?_
    rcases i with g | l
    · simp [h, abelianHeightsDef_36, φ]
    · have coeff_ne_zero_of_val_lem : (⟨(e l, 0), hn⟩ : ConvexMeasureNs106 fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : ConvexMeasureNs106 fun _ : ι => n => w.1.1) h')
      simp only [h, abelianHeightsDef_36, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (if_neg coeff_ne_zero_of_val_lem)
  have hQ : (φ : CoreArithmeticNs16 K (fun _ : ι => n) →+* Polynomial (CoreArithmeticNs16 K fun _ : ι => n)) (W.eval₂ h (v θ)) = W.map h := by
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map]
    have hX : (φ : CoreArithmeticNs16 K (fun _ : ι => n) →+* Polynomial (CoreArithmeticNs16 K fun _ : ι => n)) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (if_pos rfl)
    rw [hX, Polynomial.eval₂_C_X]
  have coeff_ne_zero_of_val_lem : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (ev K (fun _ : ι => n) x : CoreArithmeticNs16 K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (abelianHeightsDef_36 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, abelianHeightsDef_36]) fun i => ?_
      rcases i with g | l
      · simp [h, abelianHeightsDef_36, ev]
      · simp only [h, abelianHeightsDef_36, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← matrix_linear_eq_of_mvpoly_poly_lem_12]
  exact (map_ne_zero_iff _ hx).2 coeff_ne_zero_of_val_lem

def injDef_92 {ζ : Type} (n : ℕ) (v : ConvexMeasureNs106 fun _ : ζ => n) : ConvexMeasureNs106 fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

theorem inj_eq_lem_414 {ζ : Type} (n : ℕ) : Function.Injective (injDef_92 (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  simp only [injDef_92, Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem mvpoly_poly_mem_of_prime_lem_10 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} {k : ℝ}
    {R : CoreArithmeticNs16 K fun _ : ζ => n} (hR : R ∈ IsSubmoduleAbsLePred p _ K 1 k) : MvPolynomial.rename (injDef_92 n) R ∈ IsSubmoduleAbsLePred p _ K 1 k := by
  classical
  refine supp_iff_lem_50.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (inj_eq_lem_414 n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (supp_iff_lem_50.1 hR a ha)
  rw [deg_ne_lem, deg_ne_lem, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (inj_eq_lem_414 n)]
  rfl

theorem witt_subspace_eq_of_prime_lem_40 (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem mvpoly_poly_mem_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} (hn : 0 < n) (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : CoreArithmeticNs16 K fun _ : ζ => n) ^ p ^ (n - 1) ∈ IsSubmoduleAbsLePred p _ K 1 1 := by
  have h1 : (MvPolynomial.X ⟨(w, 0), hn⟩ : CoreArithmeticNs16 K fun _ : ζ => n) ∈ IsSubmoduleAbsLePred p _ K 1 ((p : ℝ) / (p : ℝ) ^ n) := by
    refine supp_iff_lem_50.2 fun a ha => le_of_eq ?_
    rw [supp_iff_lem_32.1 (PolynomialRingsNs940.mvpoly_poly_supp_mem_lem_18 (p := p) (K := K) 1 ⟨(w, 0), hn⟩) a ha]
    simp [val_iff_lem_160]
  have := abs_mem_lem_232 h1 (p ^ (n - 1))
  rwa [witt_subspace_eq_of_prime_lem_40 p hn] at this

theorem witt_subspace_mem_of_witt_prime_lem_2 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsWittPrimeMonoMemPred) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {a : ℝ} {s : S}
    (hs : s ∈ wittSubmoduleWittDef_2 p K n x a) (m : ℕ) : s ^ m ∈ wittSubmoduleWittDef_2 p K n x (m * a) := by
  obtain ⟨-, h1, hmul, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350 p K n η S x
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    have := hmul _ _ _ _ ih hs
    rwa [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]

theorem sum_eq_lem_212 {S : Type} [CommRing S] {M : ℕ} (v : Sˣ) (ε A : S) (B Z : Fin (M + 1) → S)
    (hA : ε ^ M * A = ∑ j, B j * ε ^ (M - j)) (IsConvexMeasureExistsPred82 : ∀ j, (v : S) * Z j = B j) :
    ε ^ M * (↑v⁻¹ * A) = ∑ j, Z j * ε ^ (M - j) := by
  have e : ∀ j, Z j = ↑v⁻¹ * B j := fun j => by rw [← IsConvexMeasureExistsPred82 j, Units.inv_mul_cancel_left]
  simp_rw [e, mul_assoc, ← Finset.mul_sum, ← hA]
  ring

theorem coeff_ne_zero_of_witt_prime_lem_2 (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ} (ε : Fin N → WittVector p Ω)
    (h0 : ∀ i, (ε i).coeff 0 ≠ 0) (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (mvpolyPolyIdealDef ε i).coeff 0 ≠ 0 := by
  have hm : (∏ j, (X - C (ε j))).map (WittVector.constantCoeff : WittVector p Ω →+* Ω) =
      ∏ j, (X - C ((ε j).coeff 0)) := by
    simp [Polynomial.map_prod]
  have e : (mvpolyPolyIdealDef ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (mvpolyPolyIdealDef ε i) = _
    rw [mvpolyPolyIdealDef, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, hm]
    rfl
  rw [e]
  refine mul_ne_zero ?_ (h0 i)
  refine (Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero (RingHom.id Ω) ?_
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem witt_subspace_eq_lem_322 : IsWittSubspaceEqPred1562 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 trace expansion witt_subspace_eq_lem_2738 generic N M n k hn
  obtain ⟨E, k₁, hE, tr⟩ := trace N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), hE, le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM measurableDef_2 hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine generic γ σ (Option ν) (Base 𝒜.W.natDegree M ζ) φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn
    hℬ.trivial ?_
  intro Ω _ _ _ x β MvpolyPolyStruct30 c' hinj hD h_le_hyp_776 hβ
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω).injective p
  have hunit : IsUnit (abelianHeightsDef_36 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, h_step_hyp_36800, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  obtain ⟨h_mem_hyp_2256, h_step_hyp_3064, h_step_hyp_25360⟩ := hf f
  obtain ⟨h_step_hyp_63262, h_step_hyp_50942, h_step_hyp_52352, h_mem_hyp_2108⟩ := h_step_hyp_25360 MvpolyPolyStruct30 h_le_hyp_776
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : ArtinGaloisNs1088 p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := abelianHeightsDef_36 c' x' with hχ
  set ϑ := x (.inr none) with val_fld_2606
  have h_step_hyp_24042 : cc.comp χ = abelianHeightsDef_36 (cc ∘ c') (cc ∘ x') := witt_subspace_eq_lem_2296 cc c' x'
  have hc0 : MatrixLinearNs402 I (cc ∘ c') :=
    witt_subspace_prop_of_mvpoly_poly_lem_276 (cc.comp (WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (h_step_hyp_36800.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, h_step_hyp_24042, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map]
    by_contra! h
    have h_eq_hyp_2818 : abelianHeightsDef_36 (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← h_step_hyp_24042]; exact hD0
    exact measurableDef_2 Ω (cc ∘ c') (cc ∘ x') a hc0 h_eq_hyp_2818 h.1 h.2
  obtain ⟨h_step_hyp_47426, h_step_hyp_62342, h_inj_hyp_118⟩ := witt_subspace_eq_lem_2738 p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have IsPolyCoeffNatDegLePred6 : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => h_step_hyp_47426 (finCongr IsPolyCoeffNatDegLePred6.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    h_step_hyp_62342.trans (Fintype.prod_equiv (finCongr IsPolyCoeffNatDegLePred6) _ _ fun i => rfl)
  have h_inj_hyp_296 : Function.Injective fun i => cc (Θ i) := h_inj_hyp_118.comp (finCongr IsPolyCoeffNatDegLePred6.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have h_step_hyp_4764 : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, h_step_hyp_24042]
    have e1 : cc ∘ c' = algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact coeff_ne_zero_of_mvpoly_poly_lem_20 p (MatrixLinearNs370.AlgClosureLoc6 p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have h_lt_hyp_1032 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero h_step_hyp_4764 hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, h_step_hyp_40776, matrix_linear_eq_lem_5150⟩ := expansion (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => h_lt_hyp_1032 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with h_step_hyp_16728
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => h_lt_hyp_1032 (by rw [← hε i, map_mul, h0, zero_mul])
  have h_inj_hyp_212 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact h_inj_hyp_296 (sub_right_inj.1 this)
  have hwt : ∀ i, (mvpolyPolyIdealDef ε i).coeff 0 ≠ 0 := coeff_ne_zero_of_witt_prime_lem_2 p ε hε0 h_inj_hyp_212
  rw [hW] at h_step_hyp_63262 h_step_hyp_50942 h_step_hyp_52352
  have h_step_hyp_28726 : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = MvpolyPolyStruct30 (.inl j) := fun j =>
    (h_step_hyp_40776 j j.2).trans (h_step_hyp_63262 j).symm
  have h_coeff_ne_zero_hyp_14 : (abelianHeightsDef_36 c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  obtain ⟨R, h_mem_hyp_4110, hR⟩ := fibre Ω x' h_coeff_ne_zero_hyp_14
  set CoreArithmeticNs1746 := h_step_hyp_36800.unit with h_step_hyp_43102
  set h_witt_hyp_14 := h_mem_hyp_2256.unit with h_eq_hyp_9166
  have h_witt_eq_hyp : (CoreArithmeticNs1746 : WittVector p Ω) = χ 𝒜.D := h_step_hyp_36800.unit_spec
  have h_witt_eq_hyp_8 : (h_witt_hyp_14 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := h_mem_hyp_2256.unit_spec
  set MatrixLinearNs2716 : Fin 𝒜.W.natDegree → ArtinGaloisNs1088 p ζ Ω := fun i w => ↑CoreArithmeticNs1746⁻¹ * ((𝒜.z f w).map χ).eval (Θ i) with h_step_hyp_1324
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑h_witt_hyp_14⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (MatrixLinearNs2716 i) with h_step_hyp_35088
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, mvpolyPolyDef_1352 c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [mvpolyPolyDef_1352, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_step_hyp_14122 : ∀ i w, χ 𝒜.D * MatrixLinearNs2716 i w = mvpolyPolyDef_1352 c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← h_witt_eq_hyp, h_step_hyp_1324]
    simp only [Units.mul_inv_cancel_left]
    rw [Polynomial.eval_map]
    rfl
  have h_step_hyp_13420 : ∀ i, χ 𝒜.D * (↑CoreArithmeticNs1746⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = mvpolyPolyDef_1352 c' x' (Θ i) (𝒜.β f) :=
    fun i => by
      rw [← h_witt_eq_hyp, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑CoreArithmeticNs1746⁻¹ * ↑h_witt_hyp_14 := by
    have := h_step_hyp_3064 β hβ
    rw [← h_witt_eq_hyp, ← h_witt_eq_hyp_8] at this
    rw [← this, Units.inv_mul_cancel_left]
  have h_ne_zero_hyp_1696 : cc β ≠ 0 := by rw [hβ']; exact ((CoreArithmeticNs1746⁻¹ * h_witt_hyp_14).isUnit.map cc).ne_zero
  have h_step_hyp_48586 : ∀ i, cc (↑CoreArithmeticNs1746⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    have e : (↑CoreArithmeticNs1746⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) = Z' i none * β := by
      simp only [hβ', h_step_hyp_35088, Option.elim]
      calc (↑CoreArithmeticNs1746⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω)
          = ↑CoreArithmeticNs1746⁻¹ * ((𝒜.β f).map χ).eval (Θ i) * (↑h_witt_hyp_14⁻¹ * ↑h_witt_hyp_14) := by rw [Units.inv_mul, mul_one]
        _ = _ := by ring
    rw [e, map_mul]
  set R' : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (injDef_92 n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1) with hR'
  have h_mem_hyp_386 : R' ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact witt_subspace_mem_lem_190 (mvpoly_poly_mem_of_prime_lem_10 p _ h_mem_hyp_4110) (mvpoly_poly_mem_of_prime_lem_2 p _ hn none)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ i, ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (MatrixLinearNs2716 i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [hR', map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have h_integrable_hyp_56 : ∀ i, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q₀ =
      cc (↑CoreArithmeticNs1746⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (MatrixLinearNs2716 i) R := fun i => by
    have h3 := h_step_hyp_13420 i
    have h2 := h_step_hyp_14122 i
    have h1 := witt_subspace_prop_of_mvpoly_poly_lem_138 i
    exact hR (Θ i) _ (MatrixLinearNs2716 i) h1 h2 h3
  have hy : ∀ i, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, h_integrable_hyp_56 i, h_step_hyp_48586 i, mul_pow]
    calc cc (Z' i none) ^ p ^ (n - 1) * cc β ^ p ^ (n - 1) * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (MatrixLinearNs2716 i) R *
          (cc β ^ p ^ (n - 1))⁻¹
        = ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (MatrixLinearNs2716 i) R * cc (Z' i none) ^ p ^ (n - 1) *
          (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ h_ne_zero_hyp_1696), mul_one]
  have h_step_hyp_39018 : ∀ i w, ε i ^ M * Z' i w = ∑ j, MvpolyPolyStruct30 (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    intro i w
    cases w with
    | none =>
      exact sum_eq_lem_212 h_witt_hyp_14 (ε i) _ _ _
        (matrix_linear_eq_lem_5150 M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) h_step_hyp_52352
    | some w =>
      exact sum_eq_lem_212 CoreArithmeticNs1746 (ε i) _ _ _
        (matrix_linear_eq_lem_5150 M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (h_step_hyp_50942 w)
  have key := tr p (MatrixLinearNs370.AlgClosureLoc6 p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω MvpolyPolyStruct30 ε Z' (fun w j => .inr (.inl (w, j)))
    R' _ hwt (fun j hj => ⟨.inl ⟨j, hj⟩, h_step_hyp_28726 ⟨j, hj⟩⟩) h_step_hyp_39018 h_mem_hyp_386 hy
  have hTU : cc (∑ i, mvpolyPolyIdealDef ε i ^ E) * cc (MvpolyPolyStruct30 (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε]
    have h_eq_hyp_9734 : (fun j : Fin 𝒜.W.natDegree => (∏ i, (X - C (ε i))).coeff j) = fun j => MvpolyPolyStruct30 (.inl j) :=
      funext h_step_hyp_28726
    rw [h_eq_hyp_9734, h_mem_hyp_2108, map_one]
  obtain ⟨mono, -, hmul, hgen, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350 p (MatrixLinearNs370.AlgClosureLoc6 p) n (Base 𝒜.W.natDegree M ζ) Ω MvpolyPolyStruct30
  have hU : cc (MvpolyPolyStruct30 (.inr (.inr ()))) ^ p ^ (n - 1) ∈ wittSubmoduleWittDef_2 p (MatrixLinearNs370.AlgClosureLoc6 p) n MvpolyPolyStruct30 1 := by
    have h0 := hgen (.inr (.inr ())) 0 hn
    have := witt_subspace_mem_of_witt_prime_lem_2 witt_subspace_eq_of_mvpoly_poly_lem_350 p (MatrixLinearNs370.AlgClosureLoc6 p) n MvpolyPolyStruct30 h0 (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, witt_subspace_eq_of_prime_lem_40 p hn] at this
  refine ⟨cc (MvpolyPolyStruct30 (.inr (.inr ()))) ^ p ^ (n - 1) * ((∑ i, mvpolyPolyIdealDef ε i ^ E).coeff 0 ^ p ^ (n - 1) *
    (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)), ?_, ?_⟩
  · refine mono ?_ (hmul _ _ _ _ hU key)
    rw [Nat.cast_max]
    push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (MvpolyPolyStruct30 (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, mvpolyPolyIdealDef ε i ^ E) ^ p ^ (n - 1) * _))
    symm
    calc cc β ^ p ^ (n - 1) * (cc (MvpolyPolyStruct30 (.inr (.inr ()))) ^ p ^ (n - 1) *
          (cc (∑ i, mvpolyPolyIdealDef ε i ^ E) ^ p ^ (n - 1) *
            (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)))
        = (cc (∑ i, mvpolyPolyIdealDef ε i ^ E) * cc (MvpolyPolyStruct30 (.inr (.inr ())))) ^ p ^ (n - 1) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by
          ring
      _ = _ := by rw [hTU, one_pow, one_mul, mul_inv_cancel₀ (pow_ne_zero _ h_ne_zero_hyp_1696), mul_one]

end Arithmetic2.V.CombinatoricsGraphNs30
