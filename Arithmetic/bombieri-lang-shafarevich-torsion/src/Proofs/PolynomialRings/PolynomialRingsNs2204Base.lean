module
public import Proofs.PolynomialRings.PolynomialRingsNs2204MapsWittSubspaceMvpoly
public import Proofs.MatrixLinear.PolynomialRingsNs106Value

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs2204

open MvPolynomial Matrix Arithmetic2.V.EffectiveForm

abbrev Base (𝒞 : Cone) (τ : Type) : Type := (𝒞.θ ⊕ 𝒞.η) ⊕ (τ × (𝒞.θ ⊕ 𝒞.η))

def mvpolyPolyDef_1422 {𝒞 : Cone} {τ S : Type} (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) : Base 𝒞 τ → S :=
  Sum.elim x fun q => v q.1 q.2

variable {𝒞 : Cone} {g : ℕ} (𝓗 : WittSubspaceLawsNs2 𝒞 g) {τ : Type} [DecidableEq τ]

def mvpolyPolyDef_1210 (a : 𝒞.θ) (t : τ) (e e' : 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  ∑ c, rename Sum.inl (𝓗.R a e e' c) * X (.inr (t, .inl c))

theorem polynomial_rings_eq_lem_6016 {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) (a : 𝒞.θ)
    (t : τ) (e e' : 𝓗.E) : aeval (mvpolyPolyDef_1422 x v) (mvpolyPolyDef_1210 𝓗 a t e e') = 𝓗.derivDef_2 x a (v t) e e' := by
  simp [mvpolyPolyDef_1210, WittSubspaceLawsNs2.derivDef_2, mvpolyPolyDef_1422, aeval_rename]

variable (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
  (T : τ → 𝒞.θ) (CoreArithmeticNs3006 : 𝒞.θ → MvPolynomial (Option τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)

def polynomialRingsDef_1046 (j : Fin g) (q : τ × 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ := mvpolyPolyDef_1210 𝓗 a₀ q.1 (E₀ j) q.2

def mvpolyPolyDef_630 (e : 𝓗.E) (j : Fin g) : MvPolynomial (Base 𝒞 τ) ℤ := rename Sum.inl (𝓗.D (Function.update E₀ j e))

def mvpolyPolyDetDef_10 : MvPolynomial (Base 𝒞 τ) ℤ := (matrixDef_244 (polynomialRingsDef_1046 𝓗 a₀ E₀) col σ).det

def mvpolyPolyCardDef_6 (I : Fin k → 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  (Matrix.of fun a b => Sum.elim (polynomialRingsDef_566 (polynomialRingsDef_1046 𝓗 a₀ E₀) col σ) (fun i => mvpolyPolyDef_630 𝓗 E₀ (I i)) a
    (σ b)).det

abbrev Variants (𝓗 : WittSubspaceLawsNs2 𝒞 g) (k : ℕ) : Type :=
  (Fin (g - k) × Fin g) ⊕ (Fin k → 𝓗.E) ⊕ ((Fin g → 𝓗.E) × 𝒞.Φ) ⊕ 𝒞.θ ⊕ Unit

def mvpolyPolyAbsDef_28 : Variants 𝓗 k → MvPolynomial (Base 𝒞 τ) ℤ
  | .inl (i, j) => polynomialRingsDef_566 (polynomialRingsDef_1046 𝓗 a₀ E₀) col σ i j
  | .inr (.inl I) => rename Sum.inl (𝓗.D E₀) * mvpolyPolyCardDef_6 𝓗 a₀ E₀ col σ I
  | .inr (.inr (.inl q)) => rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))
  | .inr (.inr (.inr _)) => 1

def mvpolyPolyDef_1118 : Variants 𝓗 k → MvPolynomial (Base 𝒞 τ) ℤ
  | .inl _ => mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ
  | .inr (.inl _) => mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr (.inl c))) => rename (fun o : Option τ => .inl (.inl (o.elim c T))) (pderiv none (CoreArithmeticNs3006 c))
  | .inr (.inr (.inr (.inr _))) => rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)

def polynomialRingsDef_402 {K : Type} [Field K] (w₀ : Base 𝒞 τ → K) : Base 𝒞 τ ⊕ Variants 𝓗 k → K :=
  Sum.elim w₀ fun j =>
    aeval w₀ (mvpolyPolyAbsDef_28 𝓗 a₀ E₀ col σ j) / aeval w₀ (mvpolyPolyDef_1118 𝓗 a₀ E₀ col σ T CoreArithmeticNs3006 α f j)

theorem polynomial_rings_eq_lem_5764 {K : Type} [CommRing K] (w₀ : Base 𝒞 τ → K) (i : Fin (g - k)) (j : Fin g) :
    aeval w₀ (polynomialRingsDef_566 (polynomialRingsDef_1046 𝓗 a₀ E₀) col σ i j) =
      polynomialRingsDef_566 (fun j q => aeval w₀ (polynomialRingsDef_1046 𝓗 a₀ E₀ j q)) col σ i j := by
  simpa using polynomial_rings_eq_lem_2652 (aeval w₀ : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom (polynomialRingsDef_1046 𝓗 a₀ E₀)
    col σ i j

theorem det_eq_lem_150 {K : Type} [CommRing K] (w₀ : Base 𝒞 τ → K) :
    aeval w₀ (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ) = (matrixDef_244 (fun j q => aeval w₀ (polynomialRingsDef_1046 𝓗 a₀ E₀ j q)) col σ).det := by
  rw [mvpolyPolyDetDef_10]
  simpa using matrix_det_eq_lem_288 (aeval w₀ : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom (polynomialRingsDef_1046 𝓗 a₀ E₀)
    col σ

def IsCardAbsSumLePred2 (E : ArtinGaloisNs758) [DecidableEq E.τ] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (deriv_sum_eq_of_coeff_lem : E.τ → Derivation ℚ E.K E.K)
    (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → E.τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
    (T : E.τ → 𝒞.θ) (CoreArithmeticNs3006 : 𝒞.θ → MvPolynomial (Option E.τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)
    (hopen : 𝓗.IsWittSubspaceExistsPred6 w) (matrix_linear_le_lem_796 : w (.inl a₀) = 1) (h_supp_mem_hyp_54 : ∀ t, w (.inl (T t)) = E.y t)
    (h_sum_hyp_218 : ∀ t t', deriv_sum_eq_of_coeff_lem t (E.y t') = if t = t' then 1 else 0) (hP : aeval w (𝓗.D E₀) ≠ 0)
    (hμ : aeval (mvpolyPolyDef_1422 w fun t l => deriv_sum_eq_of_coeff_lem t (w l)) (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ) ≠ 0)
    (det_exists_lem_30 : ∀ i q, ∑ j, aeval (mvpolyPolyDef_1422 w fun t l => deriv_sum_eq_of_coeff_lem t (w l)) (polynomialRingsDef_566 (polynomialRingsDef_1046 𝓗 a₀ E₀) col σ i j) *
      aeval (mvpolyPolyDef_1422 w fun t l => deriv_sum_eq_of_coeff_lem t (w l)) (polynomialRingsDef_1046 𝓗 a₀ E₀ j q) = 0)
    (hunit : aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀) ≠ 0)
    (hPc : ∀ c, aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (CoreArithmeticNs3006 c) = 0 ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none (CoreArithmeticNs3006 c)) ≠ 0) :
    MatrixLinearStruct160 𝓗 σ (polynomialRingsDef_402 𝓗 a₀ E₀ col σ T CoreArithmeticNs3006 α f (mvpolyPolyDef_1422 w fun t l => deriv_sum_eq_of_coeff_lem t (w l))) E.τ where
  point l := .inl (.inl l)
  free := T
  tangent t l := .inl (.inr (t, l))
  frame := E₀
  ν i j := .inr (.inl (i, j))
  u I := .inr (.inr (.inl I))
  target q := .inr (.inr (.inr (.inl q)))
  relations G hG := hopen.1 G hG
  units := by
    show ∃ α f, IsMatrixLinearNeZeroPred38 _ (aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀))
    refine ⟨α, f, hunit, Subring.subset_closure ⟨.inr (.inr (.inr (.inr (.inr ())))), ?_⟩⟩
    show aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) 1 / aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) (rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)) = _
    rw [map_one, aeval_rename, one_div]
    rfl
  isTangent t := by
    show ∀ G ∈ 𝒞.I, ∑ l, deriv_sum_eq_of_coeff_lem t (w l) * aeval w (pderiv l G) = 0
    intro G hG
    have h := Arithmetic2.V.PolynomialRingsNs106.Frames2.deriv_eq_of_mvpoly_poly_lem_214 (deriv_sum_eq_of_coeff_lem t) w G
    rw [hopen.1 G hG, map_zero] at h
    rw [h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  simple c := by
    refine ⟨CoreArithmeticNs3006 c, ?_⟩
    intro z
    have hz : z = fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
      funext o
      cases o with
      | none => rfl
      | some t => exact h_supp_mem_hyp_54 t
    rw [hz]
    refine ⟨(hPc c).1, ⟨(hPc c).2, Subring.subset_closure ⟨.inr (.inr (.inr (.inr (.inl c)))), ?_⟩⟩, fun t => ?_⟩
    · show aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) 1 / aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) (rename (fun o : Option E.τ => .inl (.inl (o.elim c T))) (pderiv none (CoreArithmeticNs3006 c))) = _
      have hF : ((mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) ∘ fun o : Option E.τ => (.inl (.inl (o.elim c T)) : Base 𝒞 E.τ)) =
          fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
        funext o
        cases o with
        | none => rfl
        | some t => exact h_supp_mem_hyp_54 t
      rw [map_one, aeval_rename, one_div, hF]
    · show aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none (CoreArithmeticNs3006 c)) * deriv_sum_eq_of_coeff_lem t (w (.inl c)) +
        aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv (some t) (CoreArithmeticNs3006 c)) = 0
      have h := Arithmetic2.V.PolynomialRingsNs106.Frames2.deriv_eq_of_mvpoly_poly_lem_214 (deriv_sum_eq_of_coeff_lem t) (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (CoreArithmeticNs3006 c)
      rw [(hPc c).1, map_zero, Fintype.sum_option] at h
      simp only [Option.elim_none, Option.elim_some, h_sum_hyp_218, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true] at h
      exact h.symm
  kernel := by
    refine ⟨a₀, matrix_linear_le_lem_796, fun i t e => ?_⟩
    show ∑ j, aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) (polynomialRingsDef_566 (polynomialRingsDef_1046 𝓗 a₀ E₀) col σ i j) / aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ) *
      𝓗.derivDef_2 w a₀ (fun l => deriv_sum_eq_of_coeff_lem t (w l)) (E₀ j) e = 0
    have h_step_hyp_18170 : ∀ j, 𝓗.derivDef_2 w a₀ (fun l => deriv_sum_eq_of_coeff_lem t (w l)) (E₀ j) e = aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) (polynomialRingsDef_1046 𝓗 a₀ E₀ j (t, e)) :=
      fun j => (polynomial_rings_eq_lem_6016 𝓗 w (fun s l => deriv_sum_eq_of_coeff_lem s (w l)) a₀ t (E₀ j) e).symm
    simp only [h_step_hyp_18170, div_mul_eq_mul_div, ← Finset.sum_div, det_exists_lem_30, zero_div]
  split i i' := by
    show aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) (polynomialRingsDef_566 (polynomialRingsDef_1046 𝓗 a₀ E₀) col σ i (σ (.inl i'))) /
      aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ) = if i = i' then 1 else 0
    simp only [polynomialRingsDef_566, Equiv.symm_apply_apply, Sum.elim_inl]
    split_ifs with h
    · exact div_self (by simpa [mvpolyPolyDetDef_10] using hμ)
    · simp
  u_eq I := by
    show aeval w (𝓗.D E₀) ^ k * (aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) (rename Sum.inl (𝓗.D E₀) * mvpolyPolyCardDef_6 𝓗 a₀ E₀ col σ I) /
      aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k)) =
      aeval w (𝓗.D E₀) * (Matrix.of fun a b => Sum.elim (fun i j => aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l))
        (polynomialRingsDef_566 (polynomialRingsDef_1046 𝓗 a₀ E₀) col σ i j) / aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ))
        (fun i j => 𝓗.wittSubspaceDef_16 w E₀ (I i) j) a (σ b)).det
    have h_eq_hyp_998 : aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) (rename Sum.inl (𝓗.D E₀)) = aeval w (𝓗.D E₀) := by
      rw [aeval_rename]
      rfl
    have hN : aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) (mvpolyPolyCardDef_6 𝓗 a₀ E₀ col σ I) = (Matrix.of fun a b => Sum.elim
        (fun i j => aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) (polynomialRingsDef_566 (polynomialRingsDef_1046 𝓗 a₀ E₀) col σ i j))
        (fun i j => 𝓗.wittSubspaceDef_16 w E₀ (I i) j) a (σ b)).det := by
      have h := RingHom.map_det (aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) : MvPolynomial (Base 𝒞 E.τ) ℤ →ₐ[ℤ] E.K).toRingHom
        (Matrix.of fun a b => Sum.elim (polynomialRingsDef_566 (polynomialRingsDef_1046 𝓗 a₀ E₀) col σ)
          (fun i => mvpolyPolyDef_630 𝓗 E₀ (I i)) a (σ b))
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
      rw [mvpolyPolyCardDef_6, h]
      congr 1
      ext a b
      rcases a with i | i
      · simp [RingHom.mapMatrix_apply]
      · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Sum.elim_inr, mvpolyPolyDef_630,
          WittSubspaceLawsNs2.wittSubspaceDef_16, RingHom.coe_coe, aeval_rename]
        rfl
    rw [map_mul, map_mul, map_pow, map_pow, h_eq_hyp_998, hN, ← matrix_det_eq_lem_110 σ _ _ hμ]
    field_simp
  target_eq q := by
    show aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) (rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))) / aeval (mvpolyPolyDef_1422 w fun s l => deriv_sum_eq_of_coeff_lem s (w l)) 1 = _
    rw [map_one, div_one, aeval_rename]
    rfl

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs2204
