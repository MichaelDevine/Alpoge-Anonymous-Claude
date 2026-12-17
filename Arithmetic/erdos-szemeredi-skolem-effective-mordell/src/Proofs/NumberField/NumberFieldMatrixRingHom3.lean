import Proofs.NumberField.NumberFieldMatrixRingHomEq5

namespace AuxNs4304

open Matrix SchemeGaloisNs aux_sym_4240.aux_sym_7528 CategoryTheory

variable {K : AuxStruct297} {A B : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g g' : ℕ}

abbrev auxDef_9168 (φ : AuxStruct92 A →+ AuxStruct92 B) : Prop := AuxNs372.AuxNs6412 (A := aux_sym_3836 A) (B := aux_sym_3836 B) φ

private theorem aux_lem_266 : Function.Injective (aux_sym_3628.map A e rfl : AuxStruct92 A →+ _) := AuxNs372.injective_of_ring_hom_lem_3 (aux_sym_3836 A) e rfl

namespace AuxNs4899

private theorem matrix_lem_41 (F : AuxNs4899 A e g) (F' : AuxNs4899 B e g') {φ : AuxStruct92 A →+ AuxStruct92 B}
    (h : auxDef_9168 φ) : ∃ T : Matrix _ _ ℂ, ∀ P z, aux_sym_3628.map A e rfl P = F.exp z →
      aux_sym_3628.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ := matrix_complex_eq_lem_2 (A := aux_sym_3836 A) (B := aux_sym_3836 B) (e := e) (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩
    ⟨F'.exp_fld_19.1, F'.exp_fld_19.2, F'.exp_fld_19.3, F'.exp_fld_19.4⟩
  exact ⟨T, fun P z p => (AuxNs372.aux_sym_6736.aux_eq_lem_62 h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

private theorem aux_lem_12589 [NumberField K] (F : AuxNs4899 A e g) (F' : AuxNs4899 B e g') {T : Matrix _ _ ℂ}
    (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) : ∃ φ : AuxStruct92 A →+ AuxStruct92 B, auxDef_9168 φ ∧
      ∀ P z, aux_sym_3628.map A e rfl P = F.exp z → aux_sym_3628.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact eq_of_number_field_matrix_lem_3 (A := aux_sym_3836 A) (B := aux_sym_3836 B) (u := F.exp) (u' := F'.exp)
    ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩ ⟨F'.exp_fld_19.1, F'.exp_fld_19.2, F'.exp_fld_19.3, F'.exp_fld_19.4⟩ k

variable (F : AuxNs4899 A e g) (F' : AuxNs4899 B e g) {a a' : Matrix (AuxNs257 g) (AuxNs257 g) ℤ} {φ φ' : AuxStruct92 A →+ AuxStruct92 B}

def matrixDef_175 (φ : AuxStruct92 A →+ AuxStruct92 B) (a : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) : Prop :=
  ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q)

private theorem of_matrix_complex_lem_5 {T : Matrix _ _ ℂ} (h : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, aux_sym_3628.map A e rfl P = F.exp z → aux_sym_3628.map B e rfl (φ P) = F'.exp (T *ᵥ z)) : matrixDef_175 F F' φ a :=
  fun q => aux_lem_266 (e := e) (by
    rw [k _ _ (F.map_torsion q), F'.map_torsion, mulVec_mulVec, h, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct])

theorem exists_of_number_field_lem_3 [NumberField K] (h : AuxNs246 F.complex F'.complex a) :
    ∃ φ, auxDef_9168 φ ∧ matrixDef_175 F F' φ a := by
  obtain ⟨T, hT⟩ := (matrix_complex_iff_lem F.fld_501 F'.fld_501).1 h
  obtain ⟨φ, p, k⟩ := aux_lem_12589 F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, of_matrix_complex_lem_5 F F' hT k⟩

theorem aux_exists_lem_142 (h : auxDef_9168 φ) : ∃ a, AuxNs246 F.complex F'.complex a ∧ matrixDef_175 F F' φ a := by
  obtain ⟨T, k⟩ := matrix_lem_41 F F' h
  choose c hc using fun l : AuxNs257 g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (matrix_complex_iff_lem F.fld_501 F'.fld_501).2 ⟨T, hT⟩, of_matrix_complex_lem_5 F F' hT k⟩

theorem aux_eq_lem_6939 {P : AuxStruct92 A} (h : IsOfFinAddOrder P) :
    ∃ (N : ℕ+) (m : AuxNs257 g → ℤ), F.torsion (fun i => m i / N) = P := by
  obtain ⟨n, n₀, hn⟩ := h.exists_nsmul_eq_zero
  obtain ⟨z, hz⟩ := F.exp_fld_19.surj (aux_sym_3628.map A e rfl P)
  obtain ⟨m, hm⟩ := (F.kernel (n • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, hn, map_zero])
  refine ⟨⟨n, n₀⟩, m, aux_lem_266 (e := e) ((F.map_torsion _).trans ((congrArg F.exp ?_).trans hz))⟩
  refine nsmul_right_injective n₀.ne' (Eq.trans ?_ hm.symm)
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext i
  simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n₀.ne' : (n : ℂ) ≠ 0)]

variable {F F'}

theorem aux_iff_lem_2012 (h : matrixDef_175 F F' φ a) (h' : matrixDef_175 F F' φ' a') (s : AuxNs181 K) :
    AuxNs2408 (F.law s) (F'.law s) a a' ↔ ∀ (N : ℕ+) (m : AuxNs257 g → ℤ),
      s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) := by
  have div : ∀ (c : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) (N : ℚ) (m : AuxNs257 g → ℤ),
      (c.map ((↑) : ℤ → ℚ) *ᵥ fun i => (m i : ℚ) / N) = fun i => ((c *ᵥ m) i : ℚ) / N := fun c N m => by
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc]
  have cast : ∀ (c : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) (N : ℕ+) (m : AuxNs257 g → ℤ), (fun i => ((c *ᵥ m) i : ZMod N)) =
      (c.map ((↑) : ℤ → AuxNs1836)).map (· N) *ᵥ fun i => (m i : ZMod N) := fun c N m => by
    funext i
    simp [mulVec, dotProduct]
  have mul : ∀ (N : ℕ+) (x y : Matrix (AuxNs257 g) (AuxNs257 g) AuxNs1836), (x * y).map (· N) = x.map (· N) * y.map (· N) :=
    fun N x y => Matrix.map_mul (f := Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
  have key : ∀ (N : ℕ+) (m : AuxNs257 g → ℤ), s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) ↔
      (F'.law s * a.map ((↑) : ℤ → AuxNs1836)).map (· N) *ᵥ (fun i => (m i : ZMod N)) =
        (a'.map ((↑) : ℤ → AuxNs1836) * F.law s).map (· N) *ᵥ fun i => (m i : ZMod N) := fun N m => by
    choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
    rw [(F.fld_491 s N m n).2 (funext hn).symm, h, h', div, div, F'.fld_491, cast, cast, funext hn, mul,
      mul, mulVec_mulVec, ← mulVec_mulVec _ _ ((F.law s).map _)]
  simp only [key]
  refine ⟨fun k N m => by rw [show _ = _ from k], fun k => Matrix.ext fun i l => funext fun N => ?_⟩
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (k N (Pi.single l 1)) i

private theorem aux_sym_149 {b : Matrix (AuxNs257 g) (AuxNs257 g) ℤ} {ψ : AuxStruct92 B →+ AuxStruct92 A} (p : auxDef_9168 φ)
    (q : auxDef_9168 ψ) (h : matrixDef_175 F F' φ a) (k : matrixDef_175 F' F ψ b) (one : b * a = 1) (P : AuxStruct92 A) :
    ψ (φ P) = P :=
  DFunLike.congr_fun (aux_eq_lem_2649 (q.comp p) (AuxNs372.aux_lem_32448 _) fun P t => by
    obtain ⟨N, m, rfl⟩ := F.aux_eq_lem_6939 t
    change ψ (φ _) = _
    rw [h, k, mulVec_mulVec, show b.map ((↑) : ℤ → ℚ) * a.map (↑) = (b * a).map (↑) from
      (Matrix.map_mul (f := Int.castRingHom ℚ)).symm, one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl) P

end AuxNs4899

open AuxNs4899 in
theorem aux_lem_28313 : AuxNs128 := by
  intro K _ A B e g F F' a linear
  obtain ⟨φ, p, h⟩ := F.exists_of_number_field_lem_3 F' linear
  refine ⟨fun s => ?_, fun unit fixed => ?_⟩
  · obtain ⟨a', l', h'⟩ := F.aux_exists_lem_142 F' (AuxNs372.aux_sym_6446.aux_lem_33048 p s)
    exact ⟨a', l', (aux_iff_lem_2012 h h' s).2 fun N m => congrArg (s • φ ·) (inv_smul_smul s _).symm⟩
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  have mul : ∀ x y : Matrix (AuxNs257 g) (AuxNs257 g) ℤ, x * y = 1 → x.map ((↑) : ℤ → ℝ) * y.map (↑) = 1 := fun x y k =>
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (k ▸ Matrix.map_one _ Int.cast_zero Int.cast_one)
  obtain ⟨ψ, q, k⟩ := F'.exists_of_number_field_lem_3 F (a := b) (by
    rw [AuxNs246, ← Matrix.mul_one (_ * F'.complex), ← mul a b right, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ F'.complex, ← show _ = _ from linear, ← Matrix.mul_assoc, mul b a left, Matrix.one_mul])
  have smul : ∀ (s : AuxNs181 K) P, φ (s • P) = s • φ P := fun s P => by
    have := aux_eq_lem_2649 (AuxNs372.aux_sym_6446.aux_lem_33048 p s⁻¹) p fun P t => by
      obtain ⟨N, m, rfl⟩ := F.aux_eq_lem_6939 t
      change s⁻¹ • φ (s⁻¹⁻¹ • _) = φ _
      rw [inv_inv, ← (aux_iff_lem_2012 h h s).1 (fixed s), inv_smul_smul]
    have : s⁻¹ • φ (s⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
    rw [← this, inv_inv, smul_inv_smul]
  have one := aux_sym_149 p q h k left
  have two := aux_sym_149 q p k h right
  have aux_sym_7795 : ∀ (s : AuxNs181 K) P, ψ (s • P) = s • ψ P := fun s P => by rw [← two P, ← smul, one, one]
  obtain ⟨f, hf⟩ := AuxNs372.aux_sym_7606.aux_eq_lem_6249 (A := aux_sym_3836 A) (B := aux_sym_3836 B) (φ := φ) ⟨p, smul⟩
  obtain ⟨f', hf'⟩ := AuxNs372.aux_sym_7606.aux_eq_lem_6249 (A := aux_sym_3836 B) (B := aux_sym_3836 A) (φ := ψ) ⟨q, aux_sym_7795⟩
  refine ⟨⟨f, f', AuxNs372.aux_sym_7606.aux_eq_lem_244 (A := aux_sym_3836 A) (B := aux_sym_3836 A) fun P => ?_,
    AuxNs372.aux_sym_7606.aux_eq_lem_244 (A := aux_sym_3836 B) (B := aux_sym_3836 B) fun P => ?_⟩, φ, hf, h⟩
  · rw [← Category.assoc, ← hf, ← hf', Category.comp_id]
    exact congrArg _ (one P)
  · rw [← Category.assoc, ← hf', ← hf, Category.comp_id]
    exact congrArg _ (two P)

end AuxNs4304
