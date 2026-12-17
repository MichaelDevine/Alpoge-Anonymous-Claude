module
public import Proofs.MvPolynomial.MvpolyMatrixDet90
public import Proofs.NumberField.NumberFieldDerivationMvpoly7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6531

open MvPolynomial Matrix aux_sym_5167.V.aux_sym_7037

abbrev Base (𝒞 : Cone) (τ : Type) : Type := (𝒞.θ ⊕ 𝒞.η) ⊕ (τ × (𝒞.θ ⊕ 𝒞.η))

def auxDef_14064 {𝒞 : Cone} {τ S : Type} (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) : Base 𝒞 τ → S :=
  Sum.elim x fun q => v q.1 q.2

variable {𝒞 : Cone} {g : ℕ} (𝓗 : aux_sym_3661 𝒞 g) {τ : Type} [DecidableEq τ]

def mvpolyDef_287 (a : 𝒞.θ) (t : τ) (e e' : 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  ∑ c, rename Sum.inl (𝓗.R a e e' c) * X (.inr (t, .inl c))

theorem aeval_lem_63 {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) (a : 𝒞.θ)
    (t : τ) (e e' : 𝓗.E) : aeval (auxDef_14064 x v) (mvpolyDef_287 𝓗 a t e e') = 𝓗.aux_sym_71 x a (v t) e e' := by
  simp [mvpolyDef_287, aux_sym_3661.aux_sym_71, auxDef_14064, aeval_rename]

variable (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
  (T : τ → 𝒞.θ) (aux_sym_8100 : 𝒞.θ → MvPolynomial (Option τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)

def auxDef_11667 (j : Fin g) (q : τ × 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ := mvpolyDef_287 𝓗 a₀ q.1 (E₀ j) q.2

def aux_sym_4650 (e : 𝓗.E) (j : Fin g) : MvPolynomial (Base 𝒞 τ) ℤ := rename Sum.inl (𝓗.D (Function.update E₀ j e))

def mvpolyDetDef_2 : MvPolynomial (Base 𝒞 τ) ℤ := (matrixDef_87 (auxDef_11667 𝓗 a₀ E₀) col σ).det

def mvpolyMatrixDetDef_3 (I : Fin k → 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  (Matrix.of fun a b => Sum.elim (matrixDetDef_16 (auxDef_11667 𝓗 a₀ E₀) col σ) (fun i => aux_sym_4650 𝓗 E₀ (I i)) a
    (σ b)).det

abbrev AuxNs105 (𝓗 : aux_sym_3661 𝒞 g) (k : ℕ) : Type :=
  (Fin (g - k) × Fin g) ⊕ (Fin k → 𝓗.E) ⊕ ((Fin g → 𝓗.E) × 𝒞.Φ) ⊕ 𝒞.θ ⊕ Unit

def mvpolyDef_139 : AuxNs105 𝓗 k → MvPolynomial (Base 𝒞 τ) ℤ
  | .inl (i, j) => matrixDetDef_16 (auxDef_11667 𝓗 a₀ E₀) col σ i j
  | .inr (.inl I) => rename Sum.inl (𝓗.D E₀) * mvpolyMatrixDetDef_3 𝓗 a₀ E₀ col σ I
  | .inr (.inr (.inl q)) => rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))
  | .inr (.inr (.inr _)) => 1

def mvpolyOptionDef_23 : AuxNs105 𝓗 k → MvPolynomial (Base 𝒞 τ) ℤ
  | .inl _ => mvpolyDetDef_2 𝓗 a₀ E₀ col σ
  | .inr (.inl _) => mvpolyDetDef_2 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr (.inl c))) => rename (fun o : Option τ => .inl (.inl (o.elim c T))) (pderiv none (aux_sym_8100 c))
  | .inr (.inr (.inr (.inr _))) => rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)

def aevalDef_12 {K : Type} [Field K] (w₀ : Base 𝒞 τ → K) : Base 𝒞 τ ⊕ AuxNs105 𝓗 k → K :=
  Sum.elim w₀ fun j =>
    aeval w₀ (mvpolyDef_139 𝓗 a₀ E₀ col σ j) / aeval w₀ (mvpolyOptionDef_23 𝓗 a₀ E₀ col σ T aux_sym_8100 α f j)

theorem aeval_lem_60 {K : Type} [CommRing K] (w₀ : Base 𝒞 τ → K) (i : Fin (g - k)) (j : Fin g) :
    aeval w₀ (matrixDetDef_16 (auxDef_11667 𝓗 a₀ E₀) col σ i j) =
      matrixDetDef_16 (fun j q => aeval w₀ (auxDef_11667 𝓗 a₀ E₀ j q)) col σ i j := by
  simpa using aux_eq_lem_5954 (aeval w₀ : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom (auxDef_11667 𝓗 a₀ E₀)
    col σ i j

theorem det_aeval_eq_lem {K : Type} [CommRing K] (w₀ : Base 𝒞 τ → K) :
    aeval w₀ (mvpolyDetDef_2 𝓗 a₀ E₀ col σ) = (matrixDef_87 (fun j q => aeval w₀ (auxDef_11667 𝓗 a₀ E₀ j q)) col σ).det := by
  rw [mvpolyDetDef_2]
  simpa using det_eq_lem_63 (aeval w₀ : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom (auxDef_11667 𝓗 a₀ E₀)
    col σ

def aux_sym_2772 (E : AuxNs1828) [DecidableEq E.τ] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (aux_sym_1508 : E.τ → Derivation ℚ E.K E.K)
    (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → E.τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
    (T : E.τ → 𝒞.θ) (aux_sym_8100 : 𝒞.θ → MvPolynomial (Option E.τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)
    (hopen : 𝓗.aevalDef w) (aux_sym_3753 : w (.inl a₀) = 1) (h_step_31574 : ∀ t, w (.inl (T t)) = E.y t)
    (h_step_35907 : ∀ t t', aux_sym_1508 t (E.y t') = if t = t' then 1 else 0) (hP : aeval w (𝓗.D E₀) ≠ 0)
    (hμ : aeval (auxDef_14064 w fun t l => aux_sym_1508 t (w l)) (mvpolyDetDef_2 𝓗 a₀ E₀ col σ) ≠ 0)
    (aux_sym_5181 : ∀ i q, ∑ j, aeval (auxDef_14064 w fun t l => aux_sym_1508 t (w l)) (matrixDetDef_16 (auxDef_11667 𝓗 a₀ E₀) col σ i j) *
      aeval (auxDef_14064 w fun t l => aux_sym_1508 t (w l)) (auxDef_11667 𝓗 a₀ E₀ j q) = 0)
    (hunit : aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀) ≠ 0)
    (hPc : ∀ c, aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (aux_sym_8100 c) = 0 ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none (aux_sym_8100 c)) ≠ 0) :
    MvpolyMatrixDetStruct4 𝓗 σ (aevalDef_12 𝓗 a₀ E₀ col σ T aux_sym_8100 α f (auxDef_14064 w fun t l => aux_sym_1508 t (w l))) E.τ where
  point l := .inl (.inl l)
  free := T
  tangent t l := .inl (.inr (t, l))
  frame := E₀
  ν i j := .inr (.inl (i, j))
  u I := .inr (.inr (.inl I))
  target q := .inr (.inr (.inr (.inl q)))
  relations G hG := hopen.1 G hG
  units := by
    show ∃ α f, subringDef_23 _ (aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀))
    refine ⟨α, f, hunit, Subring.subset_closure ⟨.inr (.inr (.inr (.inr (.inr ())))), ?_⟩⟩
    show aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) 1 / aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) (rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)) = _
    rw [map_one, aeval_rename, one_div]
    rfl
  isTangent t := by
    show ∀ G ∈ 𝒞.I, ∑ l, aux_sym_1508 t (w l) * aeval w (pderiv l G) = 0
    intro G hG
    have h := aux_sym_5167.V.AuxNs417.AuxNs100.aeval_eq_of_derivation_lem_3 (aux_sym_1508 t) w G
    rw [hopen.1 G hG, map_zero] at h
    rw [h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  simple c := by
    refine ⟨aux_sym_8100 c, ?_⟩
    intro z
    have hz : z = fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
      funext o
      cases o with
      | none => rfl
      | some t => exact h_step_31574 t
    rw [hz]
    refine ⟨(hPc c).1, ⟨(hPc c).2, Subring.subset_closure ⟨.inr (.inr (.inr (.inr (.inl c)))), ?_⟩⟩, fun t => ?_⟩
    · show aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) 1 / aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) (rename (fun o : Option E.τ => .inl (.inl (o.elim c T))) (pderiv none (aux_sym_8100 c))) = _
      have hF : ((auxDef_14064 w fun s l => aux_sym_1508 s (w l)) ∘ fun o : Option E.τ => (.inl (.inl (o.elim c T)) : Base 𝒞 E.τ)) =
          fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
        funext o
        cases o with
        | none => rfl
        | some t => exact h_step_31574 t
      rw [map_one, aeval_rename, one_div, hF]
    · show aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none (aux_sym_8100 c)) * aux_sym_1508 t (w (.inl c)) +
        aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv (some t) (aux_sym_8100 c)) = 0
      have h := aux_sym_5167.V.AuxNs417.AuxNs100.aeval_eq_of_derivation_lem_3 (aux_sym_1508 t) (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (aux_sym_8100 c)
      rw [(hPc c).1, map_zero, Fintype.sum_option] at h
      simp only [Option.elim_none, Option.elim_some, h_step_35907, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true] at h
      exact h.symm
  kernel := by
    refine ⟨a₀, aux_sym_3753, fun i t e => ?_⟩
    show ∑ j, aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) (matrixDetDef_16 (auxDef_11667 𝓗 a₀ E₀) col σ i j) / aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) (mvpolyDetDef_2 𝓗 a₀ E₀ col σ) *
      𝓗.aux_sym_71 w a₀ (fun l => aux_sym_1508 t (w l)) (E₀ j) e = 0
    have h_step_16059 : ∀ j, 𝓗.aux_sym_71 w a₀ (fun l => aux_sym_1508 t (w l)) (E₀ j) e = aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) (auxDef_11667 𝓗 a₀ E₀ j (t, e)) :=
      fun j => (aeval_lem_63 𝓗 w (fun s l => aux_sym_1508 s (w l)) a₀ t (E₀ j) e).symm
    simp only [h_step_16059, div_mul_eq_mul_div, ← Finset.sum_div, aux_sym_5181, zero_div]
  split i i' := by
    show aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) (matrixDetDef_16 (auxDef_11667 𝓗 a₀ E₀) col σ i (σ (.inl i'))) /
      aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) (mvpolyDetDef_2 𝓗 a₀ E₀ col σ) = if i = i' then 1 else 0
    simp only [matrixDetDef_16, Equiv.symm_apply_apply, Sum.elim_inl]
    split_ifs with h
    · exact div_self (by simpa [mvpolyDetDef_2] using hμ)
    · simp
  u_eq I := by
    show aeval w (𝓗.D E₀) ^ k * (aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) (rename Sum.inl (𝓗.D E₀) * mvpolyMatrixDetDef_3 𝓗 a₀ E₀ col σ I) /
      aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) (mvpolyDetDef_2 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k)) =
      aeval w (𝓗.D E₀) * (Matrix.of fun a b => Sum.elim (fun i j => aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l))
        (matrixDetDef_16 (auxDef_11667 𝓗 a₀ E₀) col σ i j) / aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) (mvpolyDetDef_2 𝓗 a₀ E₀ col σ))
        (fun i j => 𝓗.aux_sym_167 w E₀ (I i) j) a (σ b)).det
    have h_step_5868 : aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) (rename Sum.inl (𝓗.D E₀)) = aeval w (𝓗.D E₀) := by
      rw [aeval_rename]
      rfl
    have hN : aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) (mvpolyMatrixDetDef_3 𝓗 a₀ E₀ col σ I) = (Matrix.of fun a b => Sum.elim
        (fun i j => aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) (matrixDetDef_16 (auxDef_11667 𝓗 a₀ E₀) col σ i j))
        (fun i j => 𝓗.aux_sym_167 w E₀ (I i) j) a (σ b)).det := by
      have h := RingHom.map_det (aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) : MvPolynomial (Base 𝒞 E.τ) ℤ →ₐ[ℤ] E.K).toRingHom
        (Matrix.of fun a b => Sum.elim (matrixDetDef_16 (auxDef_11667 𝓗 a₀ E₀) col σ)
          (fun i => aux_sym_4650 𝓗 E₀ (I i)) a (σ b))
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
      rw [mvpolyMatrixDetDef_3, h]
      congr 1
      ext a b
      rcases a with i | i
      · simp [RingHom.mapMatrix_apply]
      · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Sum.elim_inr, aux_sym_4650,
          aux_sym_3661.aux_sym_167, RingHom.coe_coe, aeval_rename]
        rfl
    rw [map_mul, map_mul, map_pow, map_pow, h_step_5868, hN, ← matrix_det_lem_18 σ _ _ hμ]
    field_simp
  target_eq q := by
    show aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) (rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))) / aeval (auxDef_14064 w fun s l => aux_sym_1508 s (w l)) 1 = _
    rw [map_one, div_one, aeval_rename]
    rfl

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6531
