import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrank29

namespace AuxNs4304.AuxNs98.AuxNs648

open AuxNs2092.K aux_sym_1701 Matrix AuxNs3983

variable {g k m q q' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {σ : Γ}
  {ψ ψ' : Fin m → V (Fin g) → ℂ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {D C : Matrix (Fin m) (Fin m) ℂ} {ι : Type} [Fintype ι] {Φ Φ' : ι → V (Fin g) → ℂ}

theorem eq_of_complex_lem_956 (X : AuxNs3983 g k Γ) (z : Fin g → ℂ) : ∃ x, aux_sym_5201 X.Ω x = z := by
  obtain ⟨R, hR⟩ := X.aux_sym_5808.aux_lem_29120
  exact ⟨R.symm z, by rw [← hR]; exact R.apply_symm_apply z⟩

theorem aux_eq_lem_2541 (X : AuxNs3983 g k Γ) (x y : V (Fin g)) : aux_sym_5201 X.Ω (x - y) = aux_sym_5201 X.Ω x - aux_sym_5201 X.Ω y := by
  obtain ⟨R, hR⟩ := X.aux_sym_5808.aux_lem_29120
  rw [← hR, map_sub]

theorem eq_of_complex_lem_192 (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (aux_sym_5201 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x)) (z : Fin g → ℂ) :
    C *ᵥ (D *ᵥ f z) = f z := by
  obtain ⟨x, rfl⟩ := eq_of_complex_lem_956 X z
  obtain ⟨κ, aux_sym_6518, e⟩ := hκ x
  have := hC x
  rw [hD, e, mulVec_smul, mulVec_smul] at this
  exact (smul_right_injective _ aux_sym_6518 this).symm

theorem complex_ne_zero_lem_42 (q : ℕ) {l : aux_sym_9092 (Fin g)} (hl : l ∈ X.lattice) (x : V (Fin g)) :
    ∃ e : ℂ, e ≠ 0 ∧ ∀ F, AuxNs3529 X.Ω X.lattice q F → F (x + aux_sym_152 l) = e * F x := by
  refine ⟨(ex ((q : ℝ) * sym (aux_sym_152 l) x))⁻¹, inv_ne_zero (ne_zero_of_complex_lem_37 _), fun F h => ?_⟩
  have := congrFun (h.2 l hl) x
  rw [aux_sym_79] at this
  rw [← this, ← mul_assoc, inv_mul_cancel₀ (ne_zero_of_complex_lem_37 _), one_mul]

omit [Fintype ι] in
theorem aux_eq_lem_6978 (hψ' : ∀ j, AuxNs3529 X.Ω X.lattice q (ψ' j))
    (h_step_27512 : ∀ j, AuxNs2310 σ.1 (X.action σ) (ψ j) (ψ' j)) (h_step_43071 : ∀ i, AuxNs3529 X.Ω X.lattice q' (Φ' i))
    (h_step_50578 : ∀ i, AuxNs2310 σ.1 (X.action σ) (Φ i) (Φ' i)) (a : aux_sym_9092 (Fin g)) :
    ∃ a', (∀ j, σ.1 (ψ j (aux_sym_152 a)) = ψ' j (aux_sym_152 a')) ∧ ∀ i, σ.1 (Φ i (aux_sym_152 a)) = Φ' i (aux_sym_152 a') := by
  obtain ⟨n, n₀, ha⟩ := X.aux_ne_zero_lem_470 a
  obtain ⟨a', h⟩ := X.aux_lem_10226 σ (n := 2 * n) (by positivity) a
  exact ⟨a', fun j => aux_eq_lem_2603 (hψ' j) (h_step_27512 j) n₀ ha h, fun i => aux_eq_lem_2603 (h_step_43071 i) (h_step_50578 i) n₀ ha h⟩

omit [Fintype ι] in
theorem aux_lem_243 (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (aux_sym_5201 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) {φ : ι → (Fin g → ℂ) → ℂ}
    (h_step_34247 : ∀ i a, Φ' i a = ex (((q' : ℝ) : ℂ) * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 X.Ω a)) * φ i (aux_sym_5201 X.Ω a)) (x : V (Fin g)) :
    ∃ s : ℂ, s ≠ 0 ∧ (fun p : Fin m × ι => ψ' p.1 x * Φ' p.2 x) =
      s • fun p => (D *ᵥ f (aux_sym_5201 X.Ω x)) p.1 * φ p.2 (aux_sym_5201 X.Ω x) := by
  obtain ⟨κ, aux_sym_6518, e⟩ := hκ x
  refine ⟨κ * ex (((q' : ℝ) : ℂ) * (aux_sym_822 x.1 ⬝ᵥ aux_sym_5201 X.Ω x)), mul_ne_zero aux_sym_6518 (ne_zero_of_complex_lem_37 _), funext fun p => ?_⟩
  have h₁ : ψ' p.1 x = κ * (D *ᵥ f (aux_sym_5201 X.Ω x)) p.1 := by
    have := congrFun (hD x) p.1
    rw [e, mulVec_smul] at this
    exact this
  rw [Pi.smul_apply, h₁, h_step_34247, smul_eq_mul]
  ring

theorem aux_decl_194 (E : AuxNs1173 f Λ) (hΛ : ∀ a, aux_sym_5201 X.Ω a ∈ Λ ↔ a ∈ X.auxDef_170)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (aux_sym_5201 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ' : ∀ j, AuxNs3529 X.Ω X.lattice q (ψ' j)) (h_step_43071 : ∀ i, AuxNs3529 X.Ω X.lattice q' (Φ' i))
    (ne' : ∀ x, ∃ i, Φ' i x ≠ 0) {φ : ι → (Fin g → ℂ) → ℂ} (hφ : ∀ i, Differentiable ℂ (φ i))
    (h_step_34247 : ∀ i a, Φ' i a = ex (((q' : ℝ) : ℂ) * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 X.Ω a)) * φ i (aux_sym_5201 X.Ω a)) :
    Cone Set.univ fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z := by
  obtain ⟨R, hR⟩ := X.aux_sym_5808.aux_lem_29120
  have aux_sym_874 (z : Fin g → ℂ) : aux_sym_5201 X.Ω (R.symm z) = z := by rw [← hR]; exact R.apply_symm_apply z
  have aux_sym_4261 := eq_of_complex_lem_192 hκ hD hC
  let aux_sym_4818 : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := LinearMap.toContinuousLinearMap D.mulVecLin
  let aux_sym_995 : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := LinearMap.toContinuousLinearMap C.mulVecLin
  have h_step_16620 (v) : aux_sym_4818 v = D *ᵥ v := by simp [aux_sym_4818]
  have h_step_49292 (v) : aux_sym_995 v = C *ᵥ v := by simp [aux_sym_995]
  have h_step_44690 (u) : HasFDerivAt (fun z => D *ᵥ f z) (aux_sym_4818.comp (fderiv ℂ f u)) u := by
    have := aux_sym_4818.hasFDerivAt.comp u (E.differentiable u).hasFDerivAt
    simpa only [Function.comp_def, h_step_16620] using this
  have aux_sym_4686 : Differentiable ℂ fun z => D *ᵥ f z := fun u => (h_step_44690 u).differentiableAt
  have aux_sym_5884 : Differentiable ℂ fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z :=
    differentiable_pi.2 fun p => (differentiable_pi.1 aux_sym_4686 p.1).mul (hφ p.2)
  have h_step_456 (z) : D *ᵥ f z ≠ 0 := fun o => E.ne_zero z (by rw [← aux_sym_4261 z, o, mulVec_zero])
  have φ₀ (z) : ∃ i, φ i z ≠ 0 := by
    obtain ⟨i, hi⟩ := ne' (R.symm z)
    refine ⟨i, fun o => hi ?_⟩
    rw [h_step_34247, aux_sym_874, o, mul_zero]
  refine ⟨isOpen_univ, isPreconnected_univ, complex_of_deriv_lem_4 isOpen_univ aux_sym_5884.differentiableOn,
    fun z _ o => ?_, ?_, fun u _ t c ht => ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (h_step_456 z)
    obtain ⟨i, hi⟩ := φ₀ z
    exact mul_ne_zero hj hi (congrFun o (j, i))
  · obtain ⟨K, hK, cover⟩ := E.compact
    refine ⟨K, hK, Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨w, hw, hzw⟩ := cover z
    have mem : R.symm z - R.symm w ∈ X.auxDef_170 := (hΛ _).1 (by rwa [aux_eq_lem_2541, aux_sym_874, aux_sym_874])
    obtain ⟨l, hl, el⟩ := AuxNs3983.aux_iff_lem_123.1 mem
    have aux_sym_3994 : R.symm z = R.symm w + aux_sym_152 l := by rw [el]; abel
    obtain ⟨e₁, -, h₁⟩ := complex_ne_zero_lem_42 q hl (R.symm w)
    obtain ⟨e₂, -, h₂⟩ := complex_ne_zero_lem_42 q' hl (R.symm w)
    obtain ⟨s, s₀, hs⟩ := aux_lem_243 hκ hD h_step_34247 (R.symm z)
    obtain ⟨t, -, ht⟩ := aux_lem_243 hκ hD h_step_34247 (R.symm w)
    rw [aux_sym_874] at hs ht
    refine ⟨w, hw, s⁻¹ * (e₁ * e₂) * t, funext fun p => ?_⟩
    have a₁ := congrFun hs p
    have a₂ := congrFun ht p
    simp only [Pi.smul_apply, smul_eq_mul] at a₁ a₂ ⊢
    rw [aux_sym_3994, h₁ _ (hψ' _), h₂ _ (h_step_43071 _)] at a₁
    have a₃ : (D *ᵥ f z) p.1 * φ p.2 z = s⁻¹ * (e₁ * ψ' p.1 (R.symm w) * (e₂ * Φ' p.2 (R.symm w))) := by
      rw [a₁, inv_mul_cancel_left₀ s₀]
    rw [a₃]
    linear_combination (s⁻¹ * e₁ * e₂) * a₂
  · obtain ⟨i₀, hi₀⟩ := φ₀ u
    have d₁ : HasFDerivAt (fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z) (fderiv ℂ _ u) u :=
      (aux_sym_5884 u).hasFDerivAt
    have key (j) : (D *ᵥ fderiv ℂ f u t) j * φ i₀ u + (D *ᵥ f u) j * fderiv ℂ (φ i₀) u t =
        c * ((D *ᵥ f u) j * φ i₀ u) := by
      have a := hasFDerivAt_pi'.1 d₁ (j, i₀)
      have b := ((ContinuousLinearMap.proj j).hasFDerivAt.comp u (h_step_44690 u)).mul ((hφ i₀) u).hasFDerivAt
      have := congrArg (· t) (a.unique b)
      have h := congrFun ht (j, i₀)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul, h_step_16620, Function.comp_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul] at h
      rw [this] at h
      linear_combination h
    have e : D *ᵥ fderiv ℂ f u t = ((c * φ i₀ u - fderiv ℂ (φ i₀) u t) / φ i₀ u) • D *ᵥ f u := by
      funext j
      have := key j
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination this
    have d₂ : HasFDerivAt f (aux_sym_995.comp (aux_sym_4818.comp (fderiv ℂ f u))) u := by
      have := aux_sym_995.hasFDerivAt.comp u (h_step_44690 u)
      simpa only [Function.comp_def, h_step_49292, aux_sym_4261] using this
    refine E.complex_fld_17 u t ((c * φ i₀ u - fderiv ℂ (φ i₀) u t) / φ i₀ u) ?_
    rw [(E.differentiable u).hasFDerivAt.unique d₂]
    simp only [ContinuousLinearMap.comp_apply, h_step_49292, h_step_16620, e, mulVec_smul, aux_sym_4261]

theorem aux_lem_593 (E : AuxNs1173 f Λ) (hΛ : ∀ a, aux_sym_5201 X.Ω a ∈ Λ ↔ a ∈ X.auxDef_170)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (aux_sym_5201 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ : ∀ j, AuxNs3529 X.Ω X.lattice q (ψ j)) (hψ' : ∀ j, AuxNs3529 X.Ω X.lattice q (ψ' j))
    (h_step_27512 : ∀ j, AuxNs2310 σ.1 (X.action σ) (ψ j) (ψ' j))
    (hΦ : ∀ i, AuxNs3529 X.Ω X.lattice q' (Φ i)) (h_step_43071 : ∀ i, AuxNs3529 X.Ω X.lattice q' (Φ' i))
    (h_step_50578 : ∀ i, AuxNs2310 σ.1 (X.action σ) (Φ i) (Φ' i)) (ne' : ∀ x, ∃ i, Φ' i x ≠ 0) (a : V (Fin g)) :
    ∃ u c, ∀ j i, σ.1 (ψ j a * Φ i a) = c * (ψ' j u * Φ' i u) := by
  choose φ hφ h_step_34247 using fun i => (h_step_43071 i).1
  have K := aux_decl_194 E hΛ hκ hD hC hψ' h_step_43071 ne' hφ h_step_34247
  by_cases v₀ : (fun p : Fin m × ι => σ.1 (ψ p.1 a * Φ p.2 a)) = 0
  · exact ⟨0, 0, fun j i => by simpa using congrFun v₀ (j, i)⟩
  obtain ⟨z, -, c, hc⟩ := K.aux_sym_4807 v₀ fun P hP => by
    let H : V (Fin g) → ℂ := fun x =>
      MvPolynomial.eval (fun p : Fin m × ι => ψ p.1 x * Φ p.2 x) (P.map (σ.1.symm : ℂ →+* ℂ))
    have key (x) : σ.1 (H x) = MvPolynomial.eval (fun p : Fin m × ι => σ.1 (ψ p.1 x * Φ p.2 x)) P := by
      have e : (σ.1 : ℂ →+* ℂ).comp (σ.1.symm : ℂ →+* ℂ) = RingHom.id ℂ := by ext; simp
      have := MvPolynomial.hom_eval₂ P (σ.1.symm : ℂ →+* ℂ) (σ.1 : ℂ →+* ℂ)
        (fun p : Fin m × ι => ψ p.1 x * Φ p.2 x)
      rw [e] at this
      simpa [H, MvPolynomial.eval_map] using this
    have Hc : Continuous H := (MvPolynomial.continuous_eval _).comp
      (continuous_pi fun p => (hψ p.1).1.continuous_lem_6.mul (hΦ p.2).1.continuous_lem_6)
    have H₀ : H = 0 := Hc.ext_on aux_lem_20540 continuous_zero fun x hx => (aux_eq_lem_14071 hx).elim fun b e => by
      rw [← e]
      obtain ⟨b', h₁, h₂⟩ := aux_eq_lem_6978 hψ' h_step_27512 h_step_43071 h_step_50578 b
      obtain ⟨s, -, hs⟩ := aux_lem_243 hκ hD h_step_34247 (aux_sym_152 b')
      refine σ.1.injective ?_
      rw [key, Pi.zero_apply, map_zero]
      have : (fun p : Fin m × ι => σ.1 (ψ p.1 (aux_sym_152 b) * Φ p.2 (aux_sym_152 b))) =
          s • fun p => (D *ᵥ f (aux_sym_5201 X.Ω (aux_sym_152 b'))) p.1 * φ p.2 (aux_sym_5201 X.Ω (aux_sym_152 b')) := by
        rw [← hs]
        funext p
        rw [map_mul, h₁, h₂]
      rw [this]
      exact hP _ trivial s
    have := key a
    rw [H₀, Pi.zero_apply, map_zero] at this
    exact this.symm
  obtain ⟨u, rfl⟩ := eq_of_complex_lem_956 X z
  obtain ⟨s, s₀, hs⟩ := aux_lem_243 hκ hD h_step_34247 u
  refine ⟨u, c * s⁻¹, fun j i => ?_⟩
  have e₁ := congrFun hc (j, i)
  have e₂ := congrFun hs (j, i)
  simp only [Pi.smul_apply, smul_eq_mul] at e₁ e₂
  rw [e₁, e₂]
  field_simp

theorem mem_of_complex_lem_63 (E : AuxNs1173 f Λ) (hΛ : ∀ a, aux_sym_5201 X.Ω a ∈ Λ ↔ a ∈ X.auxDef_170)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (aux_sym_5201 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x)) {u u' : V (Fin g)} {c c' : ℂ}
    (c₀ : c ≠ 0) (h : c • (ψ' · u) = c' • (ψ' · u')) : u - u' ∈ X.auxDef_170 := by
  obtain ⟨κ, aux_sym_6518, e⟩ := hκ u
  obtain ⟨κ', -, e'⟩ := hκ u'
  have := congrArg (C *ᵥ ·) h
  simp only [hD, e, e', mulVec_smul, eq_of_complex_lem_192 hκ hD hC] at this
  rw [smul_smul, smul_smul] at this
  refine (hΛ _).1 ?_
  rw [aux_eq_lem_2541]
  refine (E.fibre _ _).1 ⟨(c * κ)⁻¹ * (c' * κ'), ?_⟩
  rw [mul_smul, ← this, ← mul_smul, inv_mul_cancel₀ (mul_ne_zero c₀ aux_sym_6518), one_smul]

end AuxNs4304.AuxNs98.AuxNs648
