import Proofs.WittSubspace.WittSubspaceNs138RationalMvpolyPoly66
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Proofs.WittSubspace.ArtinGaloisNs34Witt102
import Proofs.WittSubspace.WittSubspaceNs626WittSubspaceEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs934ProdMem218

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Polynomial
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

private def wittSubspaceDef_728 {σ ι ψ : Type} (n : ℕ) (v : ConvexMeasureNs106 fun _ : σ => n) : ConvexMeasureNs106 fun _ : (σ ⊕ ι) ⊕ ψ => n :=
  ⟨(.inl (.inl v.1.1), v.1.2), v.2⟩

private def wittSubspaceDef_314 {ι φ ζ : Type} (n : ℕ) (f : φ) (v : ConvexMeasureNs106 fun _ : ζ => n) :
    ConvexMeasureNs106 fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  ⟨(.inr (.inl (f, v.1.1)), v.1.2), v.2⟩

private def primeDef_30 {ι φ ζ : Type} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (f : φ)
    (R : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ => n) : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  MvPolynomial.X ⟨(.inr (.inr f), 0), hn⟩ ^ p ^ (n - 1) * MvPolynomial.rename (wittSubspaceDef_314 n f) R

private theorem mvpoly_poly_eq_of_prime_lem_14 {ι κ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (AlgClosureLoc6 p) S]
    {n : ℕ} (z : ArtinGaloisNs1088 p κ S) (g : ConvexMeasureNs106 (fun _ : ι => n) → ConvexMeasureNs106 fun _ : κ => n)
    (Q : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ι => n) :
    ev (AlgClosureLoc6 p) _ z (MvPolynomial.rename g Q) =
      MvPolynomial.aeval (fun v => (z (g v).1.1).coeff (g v).1.2) Q :=
  MvPolynomial.aeval_rename _ _ _

private theorem witt_subspace_eq_of_witt_prime_lem_10 {ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (AlgClosureLoc6 p) S]
    {n : ℕ} (hn : 0 < n) (x : ArtinGaloisNs1088 p ι S) (Z : φ → ArtinGaloisNs1088 p ζ S) (β : φ → WittVector p S) (f : φ)
    (R : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ => n) :
    ev (AlgClosureLoc6 p) _ (PolynomialRingsNs1930.ArtinGaloisNs34.wittDef_102 x Z β) (primeDef_30 p hn f R) =
        mvpolyPolyDef_66 (β f) R (Z f) := by
  rw [primeDef_30, map_mul, map_pow, mvpoly_poly_eq_of_prime_lem_14]
  exact congrArg₂ (· * ·) (congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)) rfl

private theorem mvpoly_poly_eq_of_witt_prime_lem {σ ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (AlgClosureLoc6 p) S]
    {n : ℕ} (x : ArtinGaloisNs1088 p (σ ⊕ ι) S) (Z : φ → ArtinGaloisNs1088 p ζ S) (β : φ → WittVector p S)
    (Q : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : σ => n) :
    ev (AlgClosureLoc6 p) _ (PolynomialRingsNs1930.ArtinGaloisNs34.wittDef_102 x Z β) (MvPolynomial.rename (wittSubspaceDef_728 n) Q) =
      ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q :=
  mvpoly_poly_eq_of_prime_lem_14 _ _ _

private theorem witt_subspace_prop_of_mvpoly_poly_lem_292 {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : WittSubspaceNs526 γ (σ ⊕ Option ν) (WittSubspaceNs626.matrixDef_596 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (measurableDef_2 : 𝒜.ConvexMeasureNs2102 I)
    (hτ : WittSubspaceNs626.WittMvpolyPolyStruct34 E τ) (hℬ : WittSubspaceNs626.MvpolyPolyStruct248 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : CoreArithmeticNs16 K fun _ : ζ => n), (∀ i, (WittSubspaceNs626.derivProdDef ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ IsSubmoduleAbsLePred p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (WittSubspaceNs626.derivProdDef ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈
          WittSubspaceNs626.wittSubmoduleWittDef_2 p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (AlgClosureLoc6 p)} (hc : IsMvpolyPolyPropPred66 I c) {m : ℕ}
    (A : Fin m → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : σ => n) (R : Fin m → φ → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ => n)
    (hR : ∀ i f, R i f ∈ IsSubmoduleAbsLePred p _ _ 1 k) (hh : MvPolynomial σ (AlgClosureLoc6 p))
    (H : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → ArtinGaloisNs1088 p ζ S),
      let c' := fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)
      (mvpolyPolyDef_56 c' x 𝒜.D).coeff 0 ≠ 0 → mvpolyPolyDef_1012 c' x Θ 𝒜.W = 0 →
      (∀ f i, mvpolyPolyDef_56 c' x 𝒜.D * Z f i = mvpolyPolyDef_1012 c' x Θ (𝒜.z f i)) →
      (∀ f, mvpolyPolyDef_56 c' x 𝒜.D * β f = mvpolyPolyDef_1012 c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = mvpolyPolyDef_66 (β f) (R i f) (Z f)) ∧
        ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (IsPolynomialRingsExistsPred102 p (fun _ : σ => n) _ hh) =
          ∑ i, ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (A i) * q i)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (AlgClosureLoc6 p) Ω] (x : ArtinGaloisNs1088 p (σ ⊕ Option ν) Ω)
    (hinj : Function.Injective (ev (AlgClosureLoc6 p) (fun _ : σ ⊕ Option ν => n) x))
    (hD : (mvpolyPolyDef_56
        (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) Ω) (c g)) x ℬ.D).coeff 0 ≠ 0) :
    ∃ q : Fin m → Ω, (∀ i f (MvpolyPolyStruct30 : ArtinGaloisNs1088 p (WittSubspaceNs626.matrixDef_596 𝒜.W.natDegree M ζ) Ω) (β : WittVector
        p Ω),
      (∀ w, mvpolyPolyDef_56 (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) Ω) (c g)) x ℬ.D * MvpolyPolyStruct30 w =
        mvpolyPolyDef_1012 (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) Ω) (c g)) x 0 (ℬ.z f w)) →
      mvpolyPolyDef_56 (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) Ω) (c g)) x ℬ.D * β =
        mvpolyPolyDef_1012 (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) Ω) (c g)) x 0 (ℬ.β f) →
      ∃ P ∈ IsSubmoduleAbsLePred p
          (fun _ : WittSubspaceNs626.matrixDef_596 𝒜.W.natDegree M ζ => n) (AlgClosureLoc6 p) 1 ((k' + 1 : ℕ) : ℝ),
        q i = mvpolyPolyDef_66 β P MvpolyPolyStruct30) ∧
      ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (IsPolynomialRingsExistsPred102 p (fun _ : σ => n) _ hh) =
        ∑ i, ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (A i) * q i := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (AlgClosureLoc6 p) Ω).injective p
  set c' : γ → WittVector p Ω := fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) Ω) (c g) with hc'
  have hunit : IsUnit (mvpolyPolyDef_56 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, h_step_hyp_36800, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : ArtinGaloisNs1088 p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := mvpolyPolyDef_56 c' x' with hχ
  set ϑ := x (.inr none) with val_fld_2606
  have h_step_hyp_24042 : cc.comp χ = mvpolyPolyDef_56 (cc ∘ c') (cc ∘ x') := WittSubspaceNs626.witt_subspace_eq_lem_2296 cc c' x'
  have hc0 : IsMvpolyPolyPropPred66 I (cc ∘ c') :=
    WittSubspaceNs626.witt_subspace_prop_of_mvpoly_poly_lem_276 (cc.comp (WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (h_step_hyp_36800.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, h_step_hyp_24042, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    have h_eq_hyp_2818 : mvpolyPolyDef_56 (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← h_step_hyp_24042]; exact hD0
    exact measurableDef_2 Ω (cc ∘ c') (cc ∘ x') a hc0 h_eq_hyp_2818 h.1 h.2
  obtain ⟨h_step_hyp_47426, h_step_hyp_62342, h_inj_hyp_118⟩ := WittSubspaceNs626.witt_subspace_eq_lem_2738 p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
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
    exact WittSubspaceNs626.coeff_ne_zero_of_mvpoly_poly_lem_20 p (MatrixLinearNs370.AlgClosureLoc6 p) hn x hinj (Sum.map id some)
        (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have h_lt_hyp_1032 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero h_step_hyp_4764 hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, h_step_hyp_40776, matrix_linear_eq_lem_5150⟩ := CombinatoricsGraphNs934.combinatorics_graph_prop_lem_148 Θ ϑ u hu'
    fun h0 => h_lt_hyp_1032 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with h_step_hyp_16728
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => h_lt_hyp_1032 (by rw [← hε i, map_mul, h0, zero_mul])
  have h_inj_hyp_212 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact h_inj_hyp_296 (sub_right_inj.1 this)
  have hwt : ∀ i, (WittSubspaceNs626.derivProdDef ε i).coeff 0 ≠ 0 :=
      WittSubspaceNs626.coeff_ne_zero_of_witt_prime_lem_4 p ε hε0 h_inj_hyp_212
  have h_coeff_ne_zero_hyp_14 : (mvpolyPolyDef_56 c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  set CoreArithmeticNs1746 := h_step_hyp_36800.unit with h_step_hyp_43102
  have h_witt_eq_hyp : (CoreArithmeticNs1746 : WittVector p Ω) = χ 𝒜.D := h_step_hyp_36800.unit_spec
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, mvpolyPolyDef_1012 c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [mvpolyPolyDef_1012, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_step_hyp_14122 : ∀ j f w,
      χ 𝒜.D * (↑CoreArithmeticNs1746⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) = mvpolyPolyDef_1012 c' x' (Θ j) (𝒜.z f w) :=
    fun j f w => by rw [← h_witt_eq_hyp, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have h_step_hyp_13420 : ∀ j f, χ 𝒜.D * (↑CoreArithmeticNs1746⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) = mvpolyPolyDef_1012 c' x' (Θ j)
      (𝒜.β f) :=
    fun j f => by rw [← h_witt_eq_hyp, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have H1 := fun j => H Ω x' (Θ j) (fun f => ↑CoreArithmeticNs1746⁻¹ * ((𝒜.β f).map χ).eval (Θ j))
    (fun f w => ↑CoreArithmeticNs1746⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) h_coeff_ne_zero_hyp_14 (witt_subspace_prop_of_mvpoly_poly_lem_138 j)
  have H2 : ∀ j, _ := fun j => H1 j (fun f w => h_step_hyp_14122 j f w) (fun f => h_step_hyp_13420 j f)
  choose matrix_linear_exists_lem_1350 h_ne_zero_hyp_424 h_sum_mem_hyp_44 using H2
  have h_step_hyp_53024 : ∀ (MvpolyPolyStruct30 : ArtinGaloisNs1088 p (WittSubspaceNs626.matrixDef_596 𝒜.W.natDegree M ζ) Ω) f, (∀ w, mvpolyPolyDef_56
      c' x ℬ.D * MvpolyPolyStruct30 w =
      mvpolyPolyDef_1012 c' x 0 (ℬ.z f w)) →
      ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = MvpolyPolyStruct30 (.inl j) := by
    intro MvpolyPolyStruct30 f h_le_hyp_776 j
    obtain ⟨-, -, h_step_hyp_25360⟩ := hf f
    obtain ⟨h_step_hyp_63262, -, -, -⟩ := h_step_hyp_25360 MvpolyPolyStruct30 h_le_hyp_776
    rw [hW] at h_step_hyp_63262
    exact (h_step_hyp_40776 j j.2).trans (h_step_hyp_63262 j).symm
  have hTU : ∀ (MvpolyPolyStruct30 : ArtinGaloisNs1088 p (WittSubspaceNs626.matrixDef_596 𝒜.W.natDegree M ζ) Ω) f, (∀ w, mvpolyPolyDef_56 c' x
      ℬ.D * MvpolyPolyStruct30 w =
      mvpolyPolyDef_1012 c' x 0 (ℬ.z f w)) → cc (∑ i, WittSubspaceNs626.derivProdDef ε i ^ E) * cc (MvpolyPolyStruct30
          (.inr (.inr ()))) = 1 := by
    intro MvpolyPolyStruct30 f h_le_hyp_776
    obtain ⟨-, -, h_step_hyp_25360⟩ := hf f
    obtain ⟨-, -, -, h_mem_hyp_2108⟩ := h_step_hyp_25360 MvpolyPolyStruct30 h_le_hyp_776
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext (h_step_hyp_53024 MvpolyPolyStruct30 f h_le_hyp_776), h_mem_hyp_2108, map_one]
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  obtain ⟨LinearRecurrenceNs14, h_step_hyp_59710⟩ := hunit
  have h_step_hyp_6532 : ∀ w, mvpolyPolyDef_56 c' x ℬ.D * ((↑LinearRecurrenceNs14⁻¹ : WittVector p Ω) * mvpolyPolyDef_1012 c' x 0
      (ℬ.z f₀ w)) =
      mvpolyPolyDef_1012 c' x 0 (ℬ.z f₀ w) := fun w => by rw [← h_step_hyp_59710, Units.mul_inv_cancel_left]
  have h_step_hyp_13802 : cc (∑ i, WittSubspaceNs626.derivProdDef ε i ^ E) ≠ 0 := fun h0 => by
    have := hTU _ f₀ h_step_hyp_6532
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have h_step_hyp_8584 : cc (∑ i, WittSubspaceNs626.derivProdDef ε i ^ E) ^ p ^ (n - 1) =
      ∑ j, (WittSubspaceNs626.derivProdDef ε j).coeff 0 ^ (E * p ^ (n - 1)) := by
    rw [map_sum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, pow_mul]
    rfl
  refine ⟨fun i => (cc (∑ i, WittSubspaceNs626.derivProdDef ε i ^ E) ^ p ^ (n - 1))⁻¹ *
    ∑ j, (WittSubspaceNs626.derivProdDef ε j).coeff 0 ^ (E * p ^ (n - 1)) * matrix_linear_exists_lem_1350 j i, ?_, ?_⟩
  · intro i f MvpolyPolyStruct30 β h_le_hyp_776 hβ
    obtain ⟨h_mem_hyp_2256, h_step_hyp_3064, h_step_hyp_25360⟩ := hf f
    obtain ⟨h_step_hyp_63262, h_step_hyp_50942, h_step_hyp_52352, -⟩ := h_step_hyp_25360 MvpolyPolyStruct30 h_le_hyp_776
    rw [hW] at h_step_hyp_63262 h_step_hyp_50942 h_step_hyp_52352
    set h_witt_hyp_14 := h_mem_hyp_2256.unit with h_eq_hyp_9166
    have h_witt_eq_hyp_8 : (h_witt_hyp_14 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := h_mem_hyp_2256.unit_spec
    set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω := fun j o => o.elim
      (↑h_witt_hyp_14⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) fun w => ↑CoreArithmeticNs1746⁻¹ * ((𝒜.z f w).map χ).eval (Θ j) with h_step_hyp_35088
    have hβ' : β = ↑CoreArithmeticNs1746⁻¹ * ↑h_witt_hyp_14 := by
      have := h_step_hyp_3064 β hβ
      rw [← h_witt_eq_hyp, ← h_witt_eq_hyp_8] at this
      rw [← this, Units.inv_mul_cancel_left]
    have h_step_hyp_48586 : ∀ j, (↑CoreArithmeticNs1746⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω).coeff 0 =
        (Z' j none).coeff 0 * β.coeff 0 := fun j => by
      have e : (↑CoreArithmeticNs1746⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω) = Z' j none * β := by
        simp only [hβ', h_step_hyp_35088, Option.elim]
        calc (↑CoreArithmeticNs1746⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω)
            = ↑CoreArithmeticNs1746⁻¹ * ((𝒜.β f).map χ).eval (Θ j) * (↑h_witt_hyp_14⁻¹ * ↑h_witt_hyp_14) := by rw [Units.inv_mul, mul_one]
          _ = _ := by ring
      rw [e, WittVector.mul_coeff_zero]
    set R' : CoreArithmeticNs16 (AlgClosureLoc6 p) (fun _ : Option ζ => n) :=
      MvPolynomial.rename (WittSubspaceNs626.injDef_92 n) (R i f) * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n
          - 1)
      with hR'
    have h_mem_hyp_386 : R' ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact witt_subspace_mem_lem_190 (WittSubspaceNs626.mvpoly_poly_mem_of_prime_lem_10 p _ (hR i f)) (WittSubspaceNs626.mvpoly_poly_mem_of_prime_lem_2 p _
          hn none)
    have hy : ∀ j, matrix_linear_exists_lem_1350 j i = β.coeff 0 ^ p ^ (n - 1) * ev (AlgClosureLoc6 p) (fun _ : Option ζ => n) (Z' j) R' :=
        fun j => by
      have e1 : ev (AlgClosureLoc6 p) (fun _ : Option ζ => n) (Z' j) R' =
          ev (AlgClosureLoc6 p) (fun _ : ζ => n) (fun w => (↑CoreArithmeticNs1746⁻¹ : WittVector p Ω) *
          ((𝒜.z f w).map χ).eval (Θ j)) (R i f) * (Z' j none).coeff 0 ^ p ^ (n - 1) := by
        rw [hR', map_mul, map_pow]
        congr 1
        · exact MvPolynomial.aeval_rename _ _ _
        · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
      rw [h_ne_zero_hyp_424 j i f, mvpolyPolyDef_66, h_step_hyp_48586 j, e1, mul_pow]
      ring
    have h_step_hyp_39018 : ∀ j w, ε j ^ M * Z' j w = ∑ l, MvpolyPolyStruct30 (.inr (.inl (w, l))) * ε j ^ (M - l) := by
      intro j w
      cases w with
      | none =>
        exact CombinatoricsGraphNs934.sum_eq_lem_516 h_witt_hyp_14 (ε j) _ _ _
          (matrix_linear_eq_lem_5150 M ((𝒜.β f).map χ) j (Polynomial.natDegree_map_le.trans (hM f).1)) h_step_hyp_52352
      | some w =>
        exact CombinatoricsGraphNs934.sum_eq_lem_516 CoreArithmeticNs1746 (ε j) _ _ _
          (matrix_linear_eq_lem_5150 M ((𝒜.z f w).map χ) j (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (h_step_hyp_50942 w)
    have key := tr p (AlgClosureLoc6 p) (WittSubspaceNs626.matrixDef_596 𝒜.W.natDegree M ζ) (Option ζ) Ω MvpolyPolyStruct30 ε Z'
      (fun w j => .inr (.inl (w, j)))
      R' hwt (fun j hj => ⟨.inl ⟨j, hj⟩, h_step_hyp_53024 MvpolyPolyStruct30 f h_le_hyp_776 ⟨j, hj⟩⟩) h_step_hyp_39018 h_mem_hyp_386
    obtain ⟨P₁, hP₁, h_step_hyp_19546⟩ := Submodule.mem_map.1 key
    refine ⟨MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩ ^ p ^ (n - 1) * P₁, ?_, ?_⟩
    · have := witt_subspace_mem_lem_190 (WittSubspaceNs626.mvpoly_poly_mem_of_prime_lem_2 p (AlgClosureLoc6 p) hn (.inr (.inr ()) :
        WittSubspaceNs626.matrixDef_596 𝒜.W.natDegree M ζ)) hP₁
      convert this using 2
      push_cast
      ring
    · have hX : ev (AlgClosureLoc6 p) (fun _ : WittSubspaceNs626.matrixDef_596 𝒜.W.natDegree M ζ => n) MvpolyPolyStruct30
          (MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩) = (MvpolyPolyStruct30 (.inr (.inr ()))).coeff 0 :=
        MvPolynomial.aeval_X _ _
      have ht : (MvpolyPolyStruct30 (.inr (.inr ()))).coeff 0 ^ p ^ (n - 1) =
          (cc (∑ i, WittSubspaceNs626.derivProdDef ε i ^ E) ^ p ^ (n - 1))⁻¹ := by
        rw [← inv_pow, ← eq_inv_of_mul_eq_one_right (hTU MvpolyPolyStruct30 f h_le_hyp_776)]
        rfl
      rw [mvpolyPolyDef_66, map_mul, map_pow, hX, ht]
      erw [h_step_hyp_19546]
      simp only [hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  · have e : ∀ j, ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (IsPolynomialRingsExistsPred102 p (fun _ : σ => n) _ hh) =
        ∑ i, ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (A i) * matrix_linear_exists_lem_1350 j i := h_sum_mem_hyp_44
    symm
    calc ∑ i, ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (A i) *
          ((cc (∑ i, WittSubspaceNs626.derivProdDef ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (WittSubspaceNs626.derivProdDef ε j).coeff 0 ^ (E * p ^ (n - 1)) * matrix_linear_exists_lem_1350 j i)
        = (cc (∑ i, WittSubspaceNs626.derivProdDef ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (WittSubspaceNs626.derivProdDef ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ∑ i, ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (A i) * matrix_linear_exists_lem_1350 j i := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = (cc (∑ i, WittSubspaceNs626.derivProdDef ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (WittSubspaceNs626.derivProdDef ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (IsPolynomialRingsExistsPred102 p (fun _ : σ => n) _ hh) := by
          simp only [← e]
      _ = _ := by
          rw [← Finset.sum_mul, ← h_step_hyp_8584, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h_step_hyp_13802), one_mul]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_282 {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ
    φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' kt e : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : WittSubspaceNs526 γ (σ ⊕ Option ν) (WittSubspaceNs626.matrixDef_596 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
        (hk : k ≤ kt)
    (hk' : k' + 1 ≤ kt)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (measurableDef_2 : 𝒜.ConvexMeasureNs2102 I)
    (hτ : WittSubspaceNs626.WittMvpolyPolyStruct34 E τ) (hℬ : WittSubspaceNs626.MvpolyPolyStruct248 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : CoreArithmeticNs16 K fun _ : ζ => n), (∀ i, (WittSubspaceNs626.derivProdDef ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ IsSubmoduleAbsLePred p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (WittSubspaceNs626.derivProdDef ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈
          WittSubspaceNs626.wittSubmoduleWittDef_2 p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (AlgClosureLoc6 p)} (hc : IsMvpolyPolyPropPred66 I c)
    (imp : IsWittPrimePropPred2 𝒜 p n k e c) : IsWittPrimePropPred2 ℬ p n kt e c := by
  obtain ⟨m, A, R, hh, h0, he, h_step_hyp_11562, H⟩ := imp
  have hA : ∀ i, A i ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 ((kt : ℕ) : ℝ) := fun i =>
    supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 (h_step_hyp_11562 i).1 a ha).trans (Nat.cast_le.2 hk)
  rcases PolynomialRingsNs1930.ArtinGaloisNs34.WittCoeffWittStruct ℬ hℬ.trivial p n hn c with
    witt_subspace_eq_zero_lem_174 | ⟨Ω, _, _, _, x₀, Z₀, β₀, hinj, h_eq_hyp_3386, h_le_hyp_14048, hβ₀, hG⟩
  · refine ⟨m, A, fun _ _ => 0, hh, h0, he, fun i => ⟨hA i, fun _ => Submodule.zero_mem _⟩, ?_⟩
    intro S _ _ _ x Θ β Z _ hD
    exact absurd (witt_subspace_eq_zero_lem_174 S x) hD
  obtain ⟨q₀, hq₀, h_sum_hyp_138⟩ :=
    witt_subspace_prop_of_mvpoly_poly_lem_292 hn hM measurableDef_2 hτ hℬ tr hc A R (fun i f => (h_step_hyp_11562 i).2 f) hh H Ω x₀ hinj h_eq_hyp_3386
  choose P hP h_eq_hyp_1520 using fun i f => hq₀ i f (Z₀ f) (β₀ f) (h_le_hyp_14048 f) (hβ₀ f)
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  refine ⟨m, A, P, hh, h0, he, fun i => ⟨hA i, fun f =>
    supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 (hP i f) a ha).trans (Nat.cast_le.2 hk')⟩, ?_⟩
  intro S _ _ _ x Θ β Z _ hD hΘ IsConvexMeasureExistsPred82 hβ
  have key := fun G hG₀ => hG G hG₀ S x Θ Z β hD hΘ IsConvexMeasureExistsPred82 hβ
  refine ⟨fun i => mvpolyPolyDef_66 (β f₀) (P i f₀) (Z f₀), fun i f => ?_, ?_⟩
  · have := key (primeDef_30 p hn f₀ (P i f₀) - primeDef_30 p hn f (P i f))
      (by rw [map_sub, witt_subspace_eq_of_witt_prime_lem_10, witt_subspace_eq_of_witt_prime_lem_10, ← h_eq_hyp_1520, ← h_eq_hyp_1520, sub_self])
    rwa [map_sub, witt_subspace_eq_of_witt_prime_lem_10, witt_subspace_eq_of_witt_prime_lem_10, sub_eq_zero] at this
  · have := key (MvPolynomial.rename (wittSubspaceDef_728 n) (IsPolynomialRingsExistsPred102 p _ _ hh) -
        ∑ i, MvPolynomial.rename (wittSubspaceDef_728 n) (A i) * primeDef_30 p hn f₀ (P i f₀))
      (by simp only [map_sub, map_sum, map_mul, mvpoly_poly_eq_of_witt_prime_lem, witt_subspace_eq_of_witt_prime_lem_10, ← h_eq_hyp_1520]; rw [h_sum_hyp_138, sub_self])
    simpa only [map_sub, map_sum, map_mul, mvpoly_poly_eq_of_witt_prime_lem, witt_subspace_eq_of_witt_prime_lem_10, sub_eq_zero] using this

private theorem coeff_eq_of_witt_prime_lem_8 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (w : WittVector p S)
    (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private theorem WittSubspaceNs1180.witt_subspace_le_lem_236 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have h2 := hG.2 b
  unfold coreArithmeticDef_1626 at h2
  omega

private theorem WittSubspaceNs1180.witt_subspace_le_lem_732 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : 2 * b + 4 ≤ G b := by
  have h0 : 2 * b + 4 ≤ (b + 2) ^ 2 := by nlinarith
  have h1 : (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have he : 2 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
  have h2 : (a + b + 2) ^ 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
  have h3 : (a + b + 2) ^ (a + 10) ^ 2 ≤ G b := hG.2 b
  exact h0.trans (h1.trans (h2.trans h3))

private theorem WittSubspaceNs1180.mono_eq_lem {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) :
    Monotone fun i => G^[i] b := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_right _ 2).trans (hG.witt_subspace_le_lem_236 _)

private theorem CoreArithmeticNs24.witt_subspace_le_lem_306 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (b : ℕ) :
    G (b + 1) + b + 1 ≤ G' b := by
  have hG := h.1
  have matrix_linear_eq_lem_9940 : G^[3] b = G (G (G b)) := rfl
  have h3 : G^[3] b ≤ G^[9] b := hG.mono_eq_lem b (by norm_num)
  have hb1 : G (b + 1) ≤ G (G b) := hG.1 ((Nat.le_add_right _ 1).trans (hG.witt_subspace_le_lem_236 b))
  have hy : G b + 2 ≤ G (G b) := hG.witt_subspace_le_lem_236 _
  have hb : b + 2 ≤ G b := hG.witt_subspace_le_lem_236 b
  have hd := hG.witt_subspace_le_lem_732 (G (G b))
  have := h.2 b
  omega

theorem witt_subspace_eq_lem_2948 : IsWittSubspaceEqPred996 := by
  intro a G G' core_arithmetic_exists_lem_630 matrix_linear_mem_lem_1702 N M n k hna hn
  obtain ⟨E, k₀, h_exp_eq_hyp_8, hE, tr⟩ := matrix_linear_mem_lem_1702 N M n (k + 1) hna hn
  refine ⟨E, k + k₀ + 1, ?_, hE, by omega, ?_⟩
  · have := core_arithmetic_exists_lem_630.witt_subspace_le_lem_306 (N + M + k)
    have e : N + M + (k + 1) = N + M + k + 1 := by omega
    rw [e] at h_exp_eq_hyp_8
    omega
  intro γ σ ν ζ φ _ _ 𝒜 I τ ℬ hN hM measurableDef_2 hτ hℬ p _ c e hc imp
  subst hN
  refine witt_subspace_prop_of_mvpoly_poly_lem_282 (k' := k₀) (kt := k + k₀ + 1) hn (by omega) (by omega) hM measurableDef_2 hτ hℬ ?_
    hc imp
  intro p _ K _ _ η ζ' Ω _ _ x ε Z b R hw h_step_hyp_40776 matrix_linear_eq_lem_5150 hR
  have key := tr p K η ζ' Ω x ε Z b R hw h_step_hyp_40776 matrix_linear_eq_lem_5150 hR
  convert key using 2 with i
  rw [coeff_eq_of_witt_prime_lem_8, pow_mul]

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
