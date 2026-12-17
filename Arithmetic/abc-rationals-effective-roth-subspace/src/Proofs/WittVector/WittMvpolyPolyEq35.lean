import Proofs.WittVector.WittMvpolyPoly64
import Proofs.WittVector.WittMvpolyPolyMono
import Proofs.WittVector.WittMvpolyPolyEq37
import Proofs.WittVector.WittMvpolyPolyIff3
import Proofs.MvPolynomial.MvpolyPolyRingHomEq47
import Proofs.WittVector.WittPolyPrimeEqZero
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem4
import Proofs.WittVector.WittPolySubmodule4
import Proofs.WittVector.WittMvpolySubmoduleEq53
import Proofs.WittVector.WittMvpolyPolyMem6
import Proofs.WittVector.WittPolyPrimeEqZero2

section

noncomputable section

namespace aux_sym_4781.aux_sym_5760

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 Polynomial

variable {γ ι : Type}

theorem eq_of_ring_hom_lem_290 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S)
    (x : ι → S) : f.comp (aux_sym_416 c x) = aux_sym_416 (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext
      (fun _ => by simp [aux_sym_416]) fun i => by cases i <;> simp [aux_sym_416]

theorem of_mvpoly_ideal_lem_41 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (h : mvpolyIdealAevalDef_2 I c) : mvpolyIdealAevalDef_2 I
        (f ∘ c) :=
  fun g hg => by
    simpa [MvPolynomial.comp_aeval_apply, Function.comp_def] using congrArg f.toIntAlgHom (h g hg)

theorem alg_hom_coeff_ne_zero_of_mvpoly_lem_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type}
    [Field Ω] [Algebra K Ω] {n : ℕ} (hn : 0 < n) (x : aux_sym_3628 p ι Ω)
    (hx : Function.Injective (ev K (fun _ : ι => n) x)) {κ : Type} (e : κ → ι) (θ : ι)
    (he : ∀ l, e l ≠ θ) (c : γ → K) (W : (MvPolynomial (γ ⊕ κ) ℤ)[X]) (hW : W.Monic) :
    W.eval₂ (aux_sym_416 (algebraMap K Ω ∘ c)
        fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → AuxStruct4 K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* AuxStruct4 K
      fun _ : ι => n := aux_sym_416 (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : AuxStruct4 K (fun _ : ι => n) →ₐ[K] (AuxStruct4 K fun _ : ι => n)[X] :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : AuxStruct4 K (fun _ : ι => n) →+* (AuxStruct4 K fun _ : ι => n)[X]).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, aux_sym_416]) fun i => ?_
    rcases i with g | l
    · simp [h, aux_sym_416, φ]
    · have aux_sym_8036 : (⟨(e l, 0), hn⟩ : aux_sym_384 fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : aux_sym_384 fun _ : ι => n => w.1.1) h')
      simp only [h, aux_sym_416, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (ite_eq_right_iff.2 fun h' => (aux_sym_8036 h').elim)
  have hQ : (φ : AuxStruct4 K (fun _ : ι => n) →+* (AuxStruct4 K fun _ : ι => n)[X]) (W.eval₂ h (v θ)) =
      W.map h := by
    have hX : (φ : AuxStruct4 K (fun _ : ι => n) →+* (AuxStruct4 K fun _ : ι => n)[X]) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (ite_eq_left_iff.2 fun h' => (h' rfl).elim)
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map, hX, Polynomial.eval₂_C_X]
  have aux_sym_8036 : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have aux_sym_398 : (ev K (fun _ : ι => n) x : AuxStruct4 K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (aux_sym_416 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, aux_sym_416]) fun i => ?_
      rcases i with g | l
      · simp [h, aux_sym_416, ev]
      · simp only [h, aux_sym_416, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← aux_sym_398]
  exact (map_ne_zero_iff _ hx).2 aux_sym_8036

def optionDef_106 {ζ : Type} (n : ℕ) (v : aux_sym_384 fun _ : ζ => n) : aux_sym_384 fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

private theorem aux_injective_lem_306 {ζ : Type} (n : ℕ) : Function.Injective (optionDef_106 (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  cases h
  rfl

theorem mvpoly_mem_of_prime_lem_5 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ}
    {k : ℝ} {R : AuxStruct4 K fun _ : ζ => n} (hR : R ∈ submoduleDef_45 p _ K 1 k) :
    MvPolynomial.rename (optionDef_106 n) R ∈ submoduleDef_45 p _ K 1 k := by
  classical
  refine aux_sym_6919.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (aux_injective_lem_306 n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (aux_sym_6919.1 hR a ha)
  rw [aux_sym_377, aux_sym_377, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (aux_injective_lem_306 n)]
  rfl

private theorem eq_of_prime_lem_31 (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem aux_mem_lem_1147 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ}
    (hn : 0 < n) (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : AuxStruct4 K fun _ : ζ => n) ^ p ^ (n - 1) ∈ submoduleDef_45 p _ K 1 1 := by
  have h := aux_mem_lem_1507 (aux_mem_lem_2330 p K (⟨(w, 0), hn⟩ : aux_sym_384 fun _ : ζ => n)) (p ^ (n - 1))
  simp only [aux_sym_3308, zero_add, pow_one] at h
  rwa [eq_of_prime_lem_31 p hn] at h

theorem coeff_ne_zero_of_witt_prime_lem_2 (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ}
    (ε : Fin N → WittVector p Ω) (h0 : ∀ i, (ε i).coeff 0 ≠ 0)
    (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (evalProdDef ε i).coeff 0 ≠ 0 := by
  have e : (evalProdDef ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (evalProdDef ε i) = _
    rw [evalProdDef, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map,
      ← Polynomial.derivative_map]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  rw [e]
  refine mul_ne_zero ((Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero
    (RingHom.id Ω) ?_) (h0 i)
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem witt_mvpoly_le_lem (N M n k : ℕ) (hn : 0 < n) :
    ∃ E k' : ℕ, 0 < E ∧ k ≤ k' ∧ ∀ (γ σ ν ζ φ : Type) (𝒜 : AuxNs3197 γ (σ ⊕ ν) ζ φ)
      (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
      (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.AuxNs6535 I → mvpolyCoeffAevalDef_4 E τ →
      MvpolyPolyOptionStruct 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)) f Q₀,
      mvpolyIdealAevalDef_2 I c → AuxNs637 𝒜 p n k c f Q₀ →
      ∃ R' ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 k', ℬ.auxDef_3387 p n c f Q₀ R' := by
  obtain ⟨E, k₁, hE, trace⟩ := aux_lem_30805 N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), hE, le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM aux_sym_4369 hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine aux_sym_174 γ σ (Option ν) _ φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn hℬ.trivial ?_
  intro Ω _ _ _ x β aux_sym_924 c' hinj hD h_step_2853 hβ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) Ω).injective p
  obtain ⟨u, hu, h_step_32482, hf⟩ :=
    hℬ.values (WittVector p Ω) c' x (WittVector.isUnit_of_coeff_zero_ne_zero _ hD)
  obtain ⟨h_step_29485, h_step_2650, h_step_22433⟩ := hf f
  obtain ⟨h_step_56029, h_step_45103, h_step_46338, h_step_27368⟩ := h_step_22433 aux_sym_924 h_step_2853
  let cc : WittVector p Ω →+* Ω := WittVector.constantCoeff
  let x' : aux_sym_3628 p (σ ⊕ ν) Ω := x ∘ Sum.map id some
  let χ := aux_sym_416 c' x'
  let ϑ := x (.inr none)
  have h_step_21305 : cc.comp χ = aux_sym_416 (cc ∘ c') (cc ∘ x') := eq_of_ring_hom_lem_290 cc c' x'
  have hc0 : mvpolyIdealAevalDef_2 I (cc ∘ c') :=
    of_mvpoly_ideal_lem_41 (cc.comp (WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (h_step_32482.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, h_step_21305, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    exact aux_sym_4369 Ω (cc ∘ c') (cc ∘ x') a hc0 (by rwa [← h_step_21305]) h.1 h.2
  obtain ⟨h_step_41925, h_step_55198, h_step_19347⟩ := aux_sym_8529 p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have aux_sym_8921 : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => h_step_41925 (finCongr aux_sym_8921.symm i)
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    h_step_55198.trans (Fintype.prod_equiv (finCongr aux_sym_8921) _ _ fun i => rfl)
  have h_step_47600 : Function.Injective fun i => cc (Θ i) := h_step_19347.comp (finCongr aux_sym_8921.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by simpa [h0] using congrArg cc hu
  have h_step_4185 : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, h_step_21305,
      show cc ∘ c' = algebraMap (aux_sym_1256.aux_sym_7932 p) Ω ∘ fun g => (c g).coeff 0 from
        funext fun g => WittVector.map_coeff _ _ _]
    exact alg_hom_coeff_ne_zero_of_mvpoly_lem_2 p (aux_sym_1256.aux_sym_7932 p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have h_step_25833 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero h_step_4185 hu0
  obtain ⟨hε, h_step_36023, aux_sym_4200⟩ := aux_sym_4781.MvpolyPolyNs77.aux_lem_3650 Θ ϑ u (by rwa [← hW])
    fun h0 => h_step_25833 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => h_step_25833 (by rw [← hε i, map_mul, h0, zero_mul])
  have h_step_35944 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    exact h_step_47600 (sub_right_inj.1 (mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])))
  rw [hW] at h_step_56029 h_step_45103 h_step_46338
  have h_step_25376 : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = aux_sym_924 (.inl j) :=
    fun j => (h_step_36023 j j.2).trans (h_step_56029 j).symm
  obtain ⟨R, h_step_52766, hR⟩ := fibre Ω x' hD0
  set aux_sym_4569 := h_step_32482.unit
  set h_step_36797 := h_step_29485.unit
  have h_step_38058 : (aux_sym_4569 : WittVector p Ω) = χ 𝒜.D := h_step_32482.unit_spec
  have h_step_52520 : (h_step_36797 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := h_step_29485.unit_spec
  set aux_sym_10136 : Fin 𝒜.W.natDegree → aux_sym_3628 p ζ Ω := fun i w => ↑aux_sym_4569⁻¹ * ((𝒜.z f w).map χ).eval (Θ i)
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑h_step_36797⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (aux_sym_10136 i)
  have aux_sym_5102 : ∀ i, mvpolyPolyEvalDef_8 c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [mvpolyPolyEvalDef_8, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_step_12450 : ∀ i w, χ 𝒜.D * aux_sym_10136 i w = mvpolyPolyEvalDef_8 c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← h_step_38058, Units.mul_inv_cancel_left, Polynomial.eval_map]
    rfl
  have h_step_11827 : ∀ i, χ 𝒜.D * (↑aux_sym_4569⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = mvpolyPolyEvalDef_8 c' x' (Θ i) (𝒜.β
      f) :=
    fun i => by
      rw [← h_step_38058, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑aux_sym_4569⁻¹ * ↑h_step_36797 := by
    have := h_step_2650 β hβ
    rw [← h_step_38058, ← h_step_52520] at this
    rw [← this, Units.inv_mul_cancel_left]
  have h_step_45916 : cc β ≠ 0 := by rw [hβ']; exact ((aux_sym_4569⁻¹ * h_step_36797).isUnit.map cc).ne_zero
  have h_step_42999 : ∀ i, cc (↑aux_sym_4569⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    rw [← map_mul, hβ']
    refine congrArg cc ?_
    change _ = (↑h_step_36797⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) * _
    rw [eq_comm, mul_comm, mul_assoc, Units.mul_inv_cancel_left]
  set R' : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (optionDef_106 n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1)
  have h_step_4424 : R' ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact aux_sym_3570 (mvpoly_mem_of_prime_lem_5 p _ h_step_52766) (aux_mem_lem_1147 p _ hn none)
  have aux_sym_398 : ∀ i, ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_10136 i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have hy : ∀ i, ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    have h_step_21673 : ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀ =
        cc (↑aux_sym_4569⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_10136 i) R :=
      hR (Θ i) _ (aux_sym_10136 i) (aux_sym_5102 i) (h_step_12450 i) (h_step_11827 i)
    rw [aux_sym_398, h_step_21673, h_step_42999 i, mul_pow, mul_right_comm (_ ^ _) (cc β ^ _),
      mul_inv_cancel_right₀ (pow_ne_zero _ h_step_45916), mul_comm]
  have h_step_34485 : ∀ i w, ε i ^ M * Z' i w = ∑ j, aux_sym_924 (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    rintro i (_ | w)
    · exact aux_sym_4781.MvpolyPolyNs77.sum_eq_lem_172 h_step_36797 (ε i) _ _ _
        (aux_sym_4200 M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) h_step_46338
    · exact aux_sym_4781.MvpolyPolyNs77.sum_eq_lem_172 aux_sym_4569 (ε i) _ _ _
        (aux_sym_4200 M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (h_step_45103 w)
  have key := trace p (aux_sym_1256.aux_sym_7932 p) _ (Option ζ) Ω aux_sym_924 ε Z' (fun w j => .inr (.inl (w, j))) R' _
    (coeff_ne_zero_of_witt_prime_lem_2 p ε hε0 h_step_35944) (fun j hj => ⟨.inl ⟨j, hj⟩, h_step_25376 ⟨j, hj⟩⟩)
    h_step_34485 h_step_4424 hy
  have hTU : cc (∑ i, evalProdDef ε i ^ E) * cc (aux_sym_924 (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext h_step_25376, h_step_27368, map_one]
  have hU : cc (aux_sym_924 (.inr (.inr ()))) ^ p ^ (n - 1) ∈ submoduleDef_114 p (aux_sym_1256.aux_sym_7932 p) n aux_sym_924 1 := by
    have := aux_lem_4412
      (aux_lem_13677 (p := p) (aux_sym_1256.aux_sym_7932 p) n aux_sym_924 (.inr (.inr ())) 0 hn) (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, eq_of_prime_lem_31 p hn] at this
  refine ⟨_, aux_lem_8859 p (aux_sym_1256.aux_sym_7932 p) n aux_sym_924 ?_ (aux_mem_lem_1003 hU key), ?_⟩
  · push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (aux_sym_924 (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, evalProdDef ε i ^ E) ^ p ^ (n - 1) * _))
    rw [← mul_assoc (cc (aux_sym_924 _) ^ _), ← mul_pow, mul_comm (cc (aux_sym_924 _)), hTU, one_pow, one_mul,
      mul_comm _ (cc β ^ p ^ (n - 1))⁻¹, mul_inv_cancel_left₀ (pow_ne_zero _ h_step_45916)]

end aux_sym_4781.aux_sym_5760
