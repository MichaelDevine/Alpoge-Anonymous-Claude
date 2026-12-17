import Proofs.NumberField.NumberFieldMatrixFinrank24

set_option autoImplicit false
noncomputable section

namespace aux_sym_9716.P.aux_sym_9993
open Matrix SchemeGaloisNs aux_sym_4240.aux_sym_7528 CategoryTheory AuxNs4304

theorem complex_eq_lem_410 {κ ι : Type} [Fintype κ] (M : Matrix ι κ ℝ) (x : κ → ℝ) :
    (M.map Complex.ofReal *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem aux_decl_699 {α β γ : Type} [Fintype β] (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i k
  simp [Matrix.mul_apply, Complex.ofReal_sum]

theorem aux_iff_lem_606 {κ ι : Type} [Fintype κ] [Fintype ι] {n n' : ℕ} {P : Matrix (Fin n) κ ℂ}
    {P' : Matrix (Fin n') ι ℂ} {j : Matrix κ κ ℝ} {j' : Matrix ι ι ℝ} (p : AuxNs5872 P j) (p' : AuxNs5872 P' j')
    {a : Matrix ι κ ℤ} :
    a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ) ↔
      ∃ T : Matrix (Fin n') (Fin n) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  rw [cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have split : ∀ {m : ℕ} (Q : Matrix (Fin m) κ ℂ), Q * j.map Complex.ofReal = Complex.I • Q → ∀ x : κ → ℂ,
        Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) := fun Q q x => by
      have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
          (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
        rw [complex_eq_lem_410]
        funext i
        simp
      rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
      congr 1
      funext i
      simp [mul_comm Complex.I]
    have e1 : c.map Complex.ofReal * j.map Complex.ofReal = j'.map Complex.ofReal * c.map Complex.ofReal :=
      (aux_decl_699 c j).symm.trans ((congrArg (Matrix.map · Complex.ofReal) h).trans (aux_decl_699 j' c))
    have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      rw [split (P' * c.map Complex.ofReal)
          (by rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]) x,
        p.2.1 (a₂ := 0) (((split P p.1 x).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin n => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ),
      Matrix.ext_iff_mulVec.2 fun x => sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · have L2 : P' *ᵥ ((c * j).map Complex.ofReal *ᵥ fun i => (x i : ℂ)) =
        Complex.I • ((T * P) *ᵥ fun i => (x i : ℂ)) := by
      rw [aux_decl_699, mulVec_mulVec, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul, smul_mulVec]
    have aux_sym_7689 : P' *ᵥ ((j' * c).map Complex.ofReal *ᵥ fun i => (x i : ℂ)) =
        Complex.I • ((T * P) *ᵥ fun i => (x i : ℂ)) := by
      rw [aux_decl_699, mulVec_mulVec, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul, ← h, smul_mulVec]
    exact ((congrArg (P' *ᵥ ·) (complex_eq_lem_410 (c * j) x)).symm.trans L2).trans
      ((congrArg (P' *ᵥ ·) (complex_eq_lem_410 (j' * c) x)).symm.trans aux_sym_7689).symm

variable {K : AuxStruct297} {A B : SchemeGaloisNs.AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g g' : ℕ}

theorem aux_lem_11271 (F : AuxNs4304.AuxNs4899 A e g) (F' : AuxNs4304.AuxNs4899 B e g') {φ : SchemeGaloisNs.AuxStruct92 A →+ SchemeGaloisNs.AuxStruct92 B}
    (h : AuxNs4304.auxDef_9168 φ) : ∃ T : Matrix (Fin g') (Fin g) ℂ, ∀ P z, SchemeGaloisNs.aux_sym_3628.map A e rfl P = F.exp z →
      SchemeGaloisNs.aux_sym_3628.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ := AuxNs4304.matrix_complex_eq_lem_2 (A := aux_sym_3836 A) (B := aux_sym_3836 B) (e := e) (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩
    ⟨F'.exp_fld_19.1, F'.exp_fld_19.2, F'.exp_fld_19.3, F'.exp_fld_19.4⟩
  exact ⟨T, fun P z p => (AuxNs372.aux_sym_6736.aux_eq_lem_62 h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

theorem aux_lem_12589 [NumberField K] (F : AuxNs4304.AuxNs4899 A e g) (F' : AuxNs4304.AuxNs4899 B e g')
    {T : Matrix (Fin g') (Fin g) ℂ} (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ φ : SchemeGaloisNs.AuxStruct92 A →+ SchemeGaloisNs.AuxStruct92 B, AuxNs4304.auxDef_9168 φ ∧
      ∀ P z, SchemeGaloisNs.aux_sym_3628.map A e rfl P = F.exp z → SchemeGaloisNs.aux_sym_3628.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact AuxNs4304.eq_of_number_field_matrix_lem_3 (A := aux_sym_3836 A) (B := aux_sym_3836 B) (u := F.exp) (u' := F'.exp)
    ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩ ⟨F'.exp_fld_19.1, F'.exp_fld_19.2, F'.exp_fld_19.3, F'.exp_fld_19.4⟩ k

theorem aux_lem_29175 {F : AuxNs4304.AuxNs4899 A e g} {F' : AuxNs4304.AuxNs4899 B e g'} {φ : SchemeGaloisNs.AuxStruct92 A →+ SchemeGaloisNs.AuxStruct92 B}
    {T : Matrix (Fin g') (Fin g) ℂ} {a : Matrix (AuxNs4304.AuxNs257 g') (AuxNs4304.AuxNs257 g) ℤ}
    (hT : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, SchemeGaloisNs.aux_sym_3628.map A e rfl P = F.exp z → SchemeGaloisNs.aux_sym_3628.map B e rfl (φ P) = F'.exp (T *ᵥ z)) (P : SchemeGaloisNs.AuxStruct92 A)
    (x : AuxNs4304.AuxNs257 g → ℝ) (hx : SchemeGaloisNs.aux_sym_3628.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ))) :
    SchemeGaloisNs.aux_sym_3628.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  rw [k P _ hx, mulVec_mulVec, hT, ← mulVec_mulVec]
  refine congrArg (fun v => F'.exp (F'.period *ᵥ v)) ?_
  funext i
  simp [mulVec, dotProduct, Complex.ofReal_sum]

theorem complex_exp_eq_of_number_field_lem [NumberField K] (F : AuxNs4304.AuxNs4899 A e g) (F' : AuxNs4304.AuxNs4899 B e g')
    {a : Matrix (AuxNs4304.AuxNs257 g') (AuxNs4304.AuxNs257 g) ℤ} (h : a.map ((↑) : ℤ → ℝ) * F.complex = F'.complex * a.map ((↑) : ℤ → ℝ)) :
    ∃ φ : SchemeGaloisNs.AuxStruct92 A →+ SchemeGaloisNs.AuxStruct92 B, AuxNs4304.auxDef_9168 φ ∧
      ∀ P (x : AuxNs4304.AuxNs257 g → ℝ), SchemeGaloisNs.aux_sym_3628.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
        SchemeGaloisNs.aux_sym_3628.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  obtain ⟨T, hT⟩ := (aux_iff_lem_606 F.fld_501 F'.fld_501).1 h
  obtain ⟨φ, p, k⟩ := aux_lem_12589 F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, aux_lem_29175 hT k⟩

theorem matrix_complex_eq_lem_51 (F : AuxNs4304.AuxNs4899 A e g) (F' : AuxNs4304.AuxNs4899 B e g') {φ : SchemeGaloisNs.AuxStruct92 A →+ SchemeGaloisNs.AuxStruct92 B}
    (h : AuxNs4304.auxDef_9168 φ) :
    ∃ a : Matrix (AuxNs4304.AuxNs257 g') (AuxNs4304.AuxNs257 g) ℤ, a.map ((↑) : ℤ → ℝ) * F.complex = F'.complex * a.map ((↑) : ℤ → ℝ) ∧
      ∀ P (x : AuxNs4304.AuxNs257 g → ℝ), SchemeGaloisNs.aux_sym_3628.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
        SchemeGaloisNs.aux_sym_3628.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  obtain ⟨T, k⟩ := aux_lem_11271 F F' h
  choose c hc using fun l : AuxNs4304.AuxNs257 g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (aux_iff_lem_606 F.fld_501 F'.fld_501).2 ⟨T, hT⟩, aux_lem_29175 hT k⟩

end aux_sym_9716.P.aux_sym_9993

theorem aux_sym_9716.P.aux_sym_378 : aux_sym_9716.aux_sym_556 := by
  unfold aux_sym_9716.aux_sym_556 aux_sym_9716.aux_sym_384
  intro K _ A B e g g' F F'
  exact ⟨fun a h => aux_sym_9993.complex_exp_eq_of_number_field_lem F F' h, fun φ h => aux_sym_9993.matrix_complex_eq_lem_51 F F' h⟩
