import Proofs.WittSubspace.WittSubspaceNs626WittSubmoduleWitt
import Proofs.WittSubspace.WittSubspaceNs626CharPSubmoduleLe70
import Proofs.WittSubspace.WittSubspaceNs626RootsCoeffEqWitt
import Proofs.WittSubspace.WittSubspaceNs626WittCoeffIff
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs934ProdMem218
import Proofs.WittSubspace.WittSubspaceNs46WittCoeffEq
import Proofs.MatrixLinear.PolynomialRingsNs940PointMatrixLinearMem
import Proofs.WittSubspace.WittSubspaceNs626PolynomialRingsEq
import Proofs.WittSubspace.WittSubspaceNs626WittSubspaceEqPart2
import Proofs.WittSubspace.WittSubspaceNs626RootsMvpolyPolyMem
import Proofs.WittSubspace.WittSubspaceNs46WittLt2

section

noncomputable section

namespace ExplicitBounds.WittSubspaceNs626

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Polynomial

variable {γ ι : Type}

theorem witt_subspace_eq_lem_2296 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S)
    (x : ι → S) : f.comp (mvpolyPolyDef_56 c x) = mvpolyPolyDef_56 (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext
      (fun _ => by simp [mvpolyPolyDef_56]) fun i => by cases i <;> simp [mvpolyPolyDef_56]

theorem witt_subspace_prop_of_mvpoly_poly_lem_276 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (h : IsMvpolyPolyPropPred66 I c) : IsMvpolyPolyPropPred66 I
        (f ∘ c) :=
  fun g hg => by
    simpa [MvPolynomial.comp_aeval_apply, Function.comp_def] using congrArg f.toIntAlgHom (h g hg)

theorem coeff_ne_zero_of_mvpoly_poly_lem_20 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type}
    [Field Ω] [Algebra K Ω] {n : ℕ} (hn : 0 < n) (x : ArtinGaloisNs1088 p ι Ω)
    (hx : Function.Injective (ev K (fun _ : ι => n) x)) {κ : Type} (e : κ → ι) (θ : ι)
    (he : ∀ l, e l ≠ θ) (c : γ → K) (W : (MvPolynomial (γ ⊕ κ) ℤ)[X]) (hW : W.Monic) :
    W.eval₂ (mvpolyPolyDef_56 (algebraMap K Ω ∘ c)
        fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → CoreArithmeticNs16 K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* CoreArithmeticNs16 K
      fun _ : ι => n := mvpolyPolyDef_56 (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : CoreArithmeticNs16 K (fun _ : ι => n) →ₐ[K] (CoreArithmeticNs16 K fun _ : ι => n)[X] :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : CoreArithmeticNs16 K (fun _ : ι => n) →+* (CoreArithmeticNs16 K fun _ : ι => n)[X]).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, mvpolyPolyDef_56]) fun i => ?_
    rcases i with g | l
    · simp [h, mvpolyPolyDef_56, φ]
    · have coeff_ne_zero_of_val_lem : (⟨(e l, 0), hn⟩ : ConvexMeasureNs106 fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : ConvexMeasureNs106 fun _ : ι => n => w.1.1) h')
      simp only [h, mvpolyPolyDef_56, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (ite_eq_right_iff.2 fun h' => (coeff_ne_zero_of_val_lem h').elim)
  have hQ : (φ : CoreArithmeticNs16 K (fun _ : ι => n) →+* (CoreArithmeticNs16 K fun _ : ι => n)[X]) (W.eval₂ h (v θ)) =
      W.map h := by
    have hX : (φ : CoreArithmeticNs16 K (fun _ : ι => n) →+* (CoreArithmeticNs16 K fun _ : ι => n)[X]) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (ite_eq_left_iff.2 fun h' => (h' rfl).elim)
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map, hX, Polynomial.eval₂_C_X]
  have coeff_ne_zero_of_val_lem : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (ev K (fun _ : ι => n) x : CoreArithmeticNs16 K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (mvpolyPolyDef_56 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, mvpolyPolyDef_56]) fun i => ?_
      rcases i with g | l
      · simp [h, mvpolyPolyDef_56, ev]
      · simp only [h, mvpolyPolyDef_56, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← matrix_linear_eq_of_mvpoly_poly_lem_12]
  exact (map_ne_zero_iff _ hx).2 coeff_ne_zero_of_val_lem

def injDef_92 {ζ : Type} (n : ℕ) (v : ConvexMeasureNs106 fun _ : ζ => n) : ConvexMeasureNs106 fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

private theorem inj_eq_lem_414 {ζ : Type} (n : ℕ) : Function.Injective (injDef_92 (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  cases h
  rfl

theorem mvpoly_poly_mem_of_prime_lem_10 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ}
    {k : ℝ} {R : CoreArithmeticNs16 K fun _ : ζ => n} (hR : R ∈ IsSubmoduleAbsLePred p _ K 1 k) :
    MvPolynomial.rename (injDef_92 n) R ∈ IsSubmoduleAbsLePred p _ K 1 k := by
  classical
  refine supp_iff_lem_50.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (inj_eq_lem_414 n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (supp_iff_lem_50.1 hR a ha)
  rw [deg_ne_lem, deg_ne_lem, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (inj_eq_lem_414 n)]
  rfl

private theorem witt_subspace_eq_of_prime_lem_40 (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem mvpoly_poly_mem_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ}
    (hn : 0 < n) (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : CoreArithmeticNs16 K fun _ : ζ => n) ^ p ^ (n - 1) ∈ IsSubmoduleAbsLePred p _ K 1 1 := by
  have h := abs_mem_lem_232 (supp_coeff_le_lem_12 p K (⟨(w, 0), hn⟩ : ConvexMeasureNs106 fun _ : ζ => n)) (p ^ (n - 1))
  simp only [val_iff_lem_160, zero_add, pow_one] at h
  rwa [witt_subspace_eq_of_prime_lem_40 p hn] at h

theorem coeff_ne_zero_of_witt_prime_lem_4 (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ}
    (ε : Fin N → WittVector p Ω) (h0 : ∀ i, (ε i).coeff 0 ≠ 0)
    (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (derivProdDef ε i).coeff 0 ≠ 0 := by
  have e : (derivProdDef ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (derivProdDef ε i) = _
    rw [derivProdDef, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map,
      ← Polynomial.derivative_map]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  rw [e]
  refine mul_ne_zero ((Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero
    (RingHom.id Ω) ?_) (h0 i)
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem witt_mvpoly_poly_exists_lem (N M n k : ℕ) (hn : 0 < n) :
    ∃ E k' : ℕ, 0 < E ∧ k ≤ k' ∧ ∀ (γ σ ν ζ φ : Type) (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ)
      (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
      (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.ConvexMeasureNs2102 I → WittMvpolyPolyStruct34 E τ →
      MvpolyPolyStruct248 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) f Q₀,
      IsMvpolyPolyPropPred66 I c → SchemesCurvesNs62 𝒜 p n k c f Q₀ →
      ∃ R' ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 k', ℬ.IsMvpolyPolySumExistsPred8 p n c f Q₀ R' := by
  obtain ⟨E, k₁, hE, trace⟩ := euclid_eq_of_matrix_inj_lem N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), hE, le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM measurableDef_2 hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine mvpolyPolyDef_30 γ σ (Option ν) _ φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn hℬ.trivial ?_
  intro Ω _ _ _ x β MvpolyPolyStruct30 c' hinj hD h_le_hyp_776 hβ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω).injective p
  obtain ⟨u, hu, h_step_hyp_36800, hf⟩ :=
    hℬ.values (WittVector p Ω) c' x (WittVector.isUnit_of_coeff_zero_ne_zero _ hD)
  obtain ⟨h_mem_hyp_2256, h_step_hyp_3064, h_step_hyp_25360⟩ := hf f
  obtain ⟨h_step_hyp_63262, h_step_hyp_50942, h_step_hyp_52352, h_mem_hyp_2108⟩ := h_step_hyp_25360 MvpolyPolyStruct30 h_le_hyp_776
  let cc : WittVector p Ω →+* Ω := WittVector.constantCoeff
  let x' : ArtinGaloisNs1088 p (σ ⊕ ν) Ω := x ∘ Sum.map id some
  let χ := mvpolyPolyDef_56 c' x'
  let ϑ := x (.inr none)
  have h_step_hyp_24042 : cc.comp χ = mvpolyPolyDef_56 (cc ∘ c') (cc ∘ x') := witt_subspace_eq_lem_2296 cc c' x'
  have hc0 : IsMvpolyPolyPropPred66 I (cc ∘ c') :=
    witt_subspace_prop_of_mvpoly_poly_lem_276 (cc.comp (WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (h_step_hyp_36800.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, h_step_hyp_24042, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    exact measurableDef_2 Ω (cc ∘ c') (cc ∘ x') a hc0 (by rwa [← h_step_hyp_24042]) h.1 h.2
  obtain ⟨h_step_hyp_47426, h_step_hyp_62342, h_inj_hyp_118⟩ := witt_subspace_eq_lem_2738 p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have IsPolyCoeffNatDegLePred6 : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => h_step_hyp_47426 (finCongr IsPolyCoeffNatDegLePred6.symm i)
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    h_step_hyp_62342.trans (Fintype.prod_equiv (finCongr IsPolyCoeffNatDegLePred6) _ _ fun i => rfl)
  have h_inj_hyp_296 : Function.Injective fun i => cc (Θ i) := h_inj_hyp_118.comp (finCongr IsPolyCoeffNatDegLePred6.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by simpa [h0] using congrArg cc hu
  have h_step_hyp_4764 : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, h_step_hyp_24042,
      show cc ∘ c' = algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω ∘ fun g => (c g).coeff 0 from
        funext fun g => WittVector.map_coeff _ _ _]
    exact coeff_ne_zero_of_mvpoly_poly_lem_20 p (MatrixLinearNs370.AlgClosureLoc6 p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have h_lt_hyp_1032 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero h_step_hyp_4764 hu0
  obtain ⟨hε, h_step_hyp_40776, matrix_linear_eq_lem_5150⟩ := ExplicitBounds.CombinatoricsGraphNs934.combinatorics_graph_prop_lem_148 Θ ϑ u (by rwa [← hW])
    fun h0 => h_lt_hyp_1032 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => h_lt_hyp_1032 (by rw [← hε i, map_mul, h0, zero_mul])
  have h_inj_hyp_212 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    exact h_inj_hyp_296 (sub_right_inj.1 (mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])))
  rw [hW] at h_step_hyp_63262 h_step_hyp_50942 h_step_hyp_52352
  have h_step_hyp_28726 : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = MvpolyPolyStruct30 (.inl j) :=
    fun j => (h_step_hyp_40776 j j.2).trans (h_step_hyp_63262 j).symm
  obtain ⟨R, h_mem_hyp_4110, hR⟩ := fibre Ω x' hD0
  set CoreArithmeticNs1746 := h_step_hyp_36800.unit
  set h_witt_hyp_14 := h_mem_hyp_2256.unit
  have h_step_hyp_43102 : (CoreArithmeticNs1746 : WittVector p Ω) = χ 𝒜.D := h_step_hyp_36800.unit_spec
  have h_eq_hyp_9166 : (h_witt_hyp_14 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := h_mem_hyp_2256.unit_spec
  set MatrixLinearNs2716 : Fin 𝒜.W.natDegree → ArtinGaloisNs1088 p ζ Ω := fun i w => ↑CoreArithmeticNs1746⁻¹ * ((𝒜.z f w).map χ).eval (Θ i)
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑h_witt_hyp_14⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (MatrixLinearNs2716 i)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, mvpolyPolyDef_1012 c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [mvpolyPolyDef_1012, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_step_hyp_14122 : ∀ i w, χ 𝒜.D * MatrixLinearNs2716 i w = mvpolyPolyDef_1012 c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← h_step_hyp_43102, Units.mul_inv_cancel_left, Polynomial.eval_map]
    rfl
  have h_step_hyp_13420 : ∀ i, χ 𝒜.D * (↑CoreArithmeticNs1746⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = mvpolyPolyDef_1012 c' x' (Θ i) (𝒜.β
      f) :=
    fun i => by
      rw [← h_step_hyp_43102, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑CoreArithmeticNs1746⁻¹ * ↑h_witt_hyp_14 := by
    have := h_step_hyp_3064 β hβ
    rw [← h_step_hyp_43102, ← h_eq_hyp_9166] at this
    rw [← this, Units.inv_mul_cancel_left]
  have h_ne_zero_hyp_1696 : cc β ≠ 0 := by rw [hβ']; exact ((CoreArithmeticNs1746⁻¹ * h_witt_hyp_14).isUnit.map cc).ne_zero
  have h_step_hyp_48586 : ∀ i, cc (↑CoreArithmeticNs1746⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    rw [← map_mul, hβ']
    refine congrArg cc ?_
    change _ = (↑h_witt_hyp_14⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) * _
    rw [eq_comm, mul_comm, mul_assoc, Units.mul_inv_cancel_left]
  set R' : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (injDef_92 n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1)
  have h_mem_hyp_386 : R' ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact witt_subspace_mem_lem_190 (mvpoly_poly_mem_of_prime_lem_10 p _ h_mem_hyp_4110) (mvpoly_poly_mem_of_prime_lem_2 p _ hn none)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ i, ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (MatrixLinearNs2716 i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have hy : ∀ i, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    have h_integrable_hyp_56 : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q₀ =
        cc (↑CoreArithmeticNs1746⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (MatrixLinearNs2716 i) R :=
      hR (Θ i) _ (MatrixLinearNs2716 i) (witt_subspace_prop_of_mvpoly_poly_lem_138 i) (h_step_hyp_14122 i) (h_step_hyp_13420 i)
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, h_integrable_hyp_56, h_step_hyp_48586 i, mul_pow, mul_right_comm (_ ^ _) (cc β ^ _),
      mul_inv_cancel_right₀ (pow_ne_zero _ h_ne_zero_hyp_1696), mul_comm]
  have h_step_hyp_39018 : ∀ i w, ε i ^ M * Z' i w = ∑ j, MvpolyPolyStruct30 (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    rintro i (_ | w)
    · exact ExplicitBounds.CombinatoricsGraphNs934.sum_eq_lem_516 h_witt_hyp_14 (ε i) _ _ _
        (matrix_linear_eq_lem_5150 M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) h_step_hyp_52352
    · exact ExplicitBounds.CombinatoricsGraphNs934.sum_eq_lem_516 CoreArithmeticNs1746 (ε i) _ _ _
        (matrix_linear_eq_lem_5150 M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (h_step_hyp_50942 w)
  have key := trace p (MatrixLinearNs370.AlgClosureLoc6 p) _ (Option ζ) Ω MvpolyPolyStruct30 ε Z' (fun w j => .inr (.inl (w, j))) R' _
    (coeff_ne_zero_of_witt_prime_lem_4 p ε hε0 h_inj_hyp_212) (fun j hj => ⟨.inl ⟨j, hj⟩, h_step_hyp_28726 ⟨j, hj⟩⟩)
    h_step_hyp_39018 h_mem_hyp_386 hy
  have hTU : cc (∑ i, derivProdDef ε i ^ E) * cc (MvpolyPolyStruct30 (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext h_step_hyp_28726, h_mem_hyp_2108, map_one]
  have hU : cc (MvpolyPolyStruct30 (.inr (.inr ()))) ^ p ^ (n - 1) ∈ wittSubmoduleWittDef_2 p (MatrixLinearNs370.AlgClosureLoc6 p) n MvpolyPolyStruct30 1 := by
    have := witt_subspace_eq_of_witt_abs_lem
      (witt_eq_lem_114 (p := p) (MatrixLinearNs370.AlgClosureLoc6 p) n MvpolyPolyStruct30 (.inr (.inr ())) 0 hn) (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, witt_subspace_eq_of_prime_lem_40 p hn] at this
  refine ⟨_, submodule_le_lem_70 p (MatrixLinearNs370.AlgClosureLoc6 p) n MvpolyPolyStruct30 ?_ (witt_subspace_mem_lem_228 hU key), ?_⟩
  · push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (MvpolyPolyStruct30 (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, derivProdDef ε i ^ E) ^ p ^ (n - 1) * _))
    rw [← mul_assoc (cc (MvpolyPolyStruct30 _) ^ _), ← mul_pow, mul_comm (cc (MvpolyPolyStruct30 _)), hTU, one_pow, one_mul,
      mul_comm _ (cc β ^ p ^ (n - 1))⁻¹, mul_inv_cancel_left₀ (pow_ne_zero _ h_ne_zero_hyp_1696)]

end ExplicitBounds.WittSubspaceNs626
