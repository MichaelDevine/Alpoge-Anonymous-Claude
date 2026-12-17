import Proofs.NumberField.NumberFieldMatrixDet30

section

open aux_sym_4781.AuxNs326
namespace AuxNs4304

open Matrix NumberField CategoryTheory AlgebraicGeometry

abbrev AuxNs1836 : Type := ∀ N : ℕ+, ZMod N

abbrev AuxNs257 (g : ℕ) : Type := Fin g ⊕ Fin g

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {G : Type} [Group G]

structure AuxNs1974 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (k : ℕ) : Prop where
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  exponent : ∃ E' : Matrix κ κ ℤ, E' * E = k • 1

def AuxNs1000 (j : Matrix κ κ ℝ) (d : ℕ) : Prop :=
  ∀ φ : matrixSubringComapDef j →+ ℤ, ∃ b : matrixSubringComapDef j, ∀ a : matrixSubringComapDef j, (a * b : Matrix κ κ ℤ).trace = d * φ a

def AuxNs246 (j j' : Matrix κ κ ℝ) (a : Matrix κ κ ℤ) : Prop := a.map (↑) * j = j' * a.map (↑)

def AuxNs2408 (r r' : Matrix κ κ AuxNs1836) (a a' : Matrix κ κ ℤ) : Prop :=
  r' * a.map (↑) = a'.map (↑) * r

def AuxNs3118 (r : Matrix κ κ AuxNs1836) (c : AuxNs1836) (E E' : Matrix κ κ ℤ) : Prop :=
  rᵀ * E'.map (↑) * r = c • E.map (↑)

def AuxNs1366 (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ AuxNs1836) (χ : G →* AuxNs1836)
    (E : Matrix κ κ ℤ) : Prop :=
  (∀ s, ∃ E' : Matrix κ κ ℤ, E'ᵀ = -E' ∧ (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef ∧
    AuxNs3118 (ρ s) (χ s) E E') ∧
    ∀ s, (ρ s).map (· 16) = 1 → χ s 16 = 1 → AuxNs3118 (ρ s) (χ s) E E

end

def AuxNs947 {K : intermediateFieldDef_13} (χ : auxDef_1946 K →* AuxNs1836) : Prop :=
  ∀ (s : auxDef_1946 K) (N : ℕ+) (ζ : aux_sym_7787), ζ ^ (N : ℕ) = 1 → s.1 ζ = ζ ^ (χ s N).val

structure AuxNs4899 {K : intermediateFieldDef_13} (A : SchemeStruct7 K) (e : aux_sym_7787 →+* ℂ) (g : ℕ) where
  aux_sym_7565 : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, aux_sym_7565)
  exp : (Fin g → ℂ) →+ AuxNs3789 A (e.comp (algebraMap K aux_sym_7787))
  period : Matrix (Fin g) (AuxNs257 g) ℂ
  complex : Matrix (AuxNs257 g) (AuxNs257 g) ℝ
  torsion : (AuxNs257 g → ℚ) →+ algHomDef_172 A
  law : auxDef_1946 K →* Matrix (AuxNs257 g) (AuxNs257 g) AuxNs1836
  dim_eq : auxDef_10826 A = g
  exp_fld_19 : RingHomComplexDerivStruct2 parameter exp
  fld_501 : AuxNs5872 period complex
  kernel : ∀ z, exp z = 0 ↔ ∃ m : AuxNs257 g → ℤ, z = period *ᵥ fun i => (m i : ℂ)
  map_torsion : ∀ q, AuxNs3789.ringHomDef_94 A e rfl (torsion q) = exp (period *ᵥ fun i => (q i : ℂ))
  fld_491 : ∀ (s : auxDef_1946 K) (N : ℕ+) (m m' : AuxNs257 g → ℤ),
    s • torsion (fun i => m i / N) = torsion (fun i => m' i / N) ↔
      (law s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)

def numberFieldRingHomComplexDef_13 : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K], (∃ χ : auxDef_1946 K →* AuxNs1836, AuxNs947 χ) ∧
  ∀ (A : SchemeStruct7 K) (e : aux_sym_7787 →+* ℂ), Nonempty (AuxNs4899 A e (auxDef_10826 A)) ∧
    ∀ g (F : AuxNs4899 A e g) (N : ℕ+),
    ∃ Z : Finset aux_sym_7787, ∀ s : auxDef_1946 K, (∀ z ∈ Z, s.1 z = z) → (F.law s).map (· N) = 1

def AuxNs128 : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] (A B : SchemeStruct7 K) (e : aux_sym_7787 →+* ℂ) (g : ℕ)
  (F : AuxNs4899 A e g)
  (F' : AuxNs4899 B e g) (a : Matrix (AuxNs257 g) (AuxNs257 g) ℤ), AuxNs246 F.complex F'.complex a →
    (∀ s, ∃ a', AuxNs246 F.complex F'.complex a' ∧ AuxNs2408 (F.law s) (F'.law s) a a') ∧
      (IsUnit a → (∀ s, AuxNs2408 (F.law s) (F'.law s) a a) →
        ∃ (f : A.X ≅ B.X) (φ : algHomDef_172 A →+ algHomDef_172 B),
        (∀ P, (φ P).aux_sym_4280 = P.aux_sym_4280 ≫ f.hom) ∧ ∀ q,
          φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q))

def numberFieldRingHomComplexDef_14 : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] (A : SchemeStruct7 K) (e : aux_sym_7787 →+* ℂ) (g : ℕ)
  (F : AuxNs4899 A e g) χ,
  AuxNs947 χ → ∀ E k, AuxNs1974 F.complex E k → AuxNs1366 F.complex F.law χ E

def matrixTraceComputableDef : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (matrixSubringComapDef j)) (E : G → Matrix κ κ ℤ) (t : ℕ),
    Fintype.card κ ≤ t →
  Fintype.card G ≤ t → AuxNs1000 j t.factorial → (∀ s, AuxNs1974 j (E s) t.factorial) →
  (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
  (∀ γ s u (a b : matrixSubringComapDef j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
    E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
  ∃ (r : ℕ) (y : Fin r → matrixSubringComapDef j),
    AuxNs1974 j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k)) (H t).factorial

def matrixComputableCardDef : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ AuxNs1836) (χ : G →* AuxNs1836) (E : Matrix κ κ ℤ) (t : ℕ),
  Fintype.card κ ≤ t → AuxNs1000 j t.factorial → AuxNs1974 j E t.factorial →
    AuxNs1366 j ρ χ E →
  (∀ s a, AuxNs246 j j a → ∃ a', AuxNs246 j j a' ∧ AuxNs2408 (ρ s) (ρ s) a a') →
  ∃ E', AuxNs1974 j E' (H t).factorial ∧ ∀ s, AuxNs3118 (ρ s) (χ s) E' E'

end AuxNs4304

end

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix NumberField

def numberFieldFinrankRingHomDef_20 (b n : ℕ) (P : ∀ {K : intermediateFieldDef_13} {A : SchemeStruct7 K} {e g},
    AuxNs4899 A e g → Prop) : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] (A : SchemeStruct7 K) (e : aux_sym_7787 →+* ℂ) (g : ℕ)
    (F : AuxNs4899 A e g),
    Module.finrank ℚ K ≤ b → g ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : auxDef_10727 K) (E : aux_decl_879 w), n < E.p → auxDef_2373 A w) → P F

def AuxNs769 {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) : Prop :=
  AuxNs628 Ω ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ auxDef_170 Ω) ∧ ∀ z ∈ auxDef_170 Ω,
    k • N *ᵥ z ∈ Λ

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix CategoryTheory

section
open AlgebraicGeometry

variable {K : intermediateFieldDef_80} {A B : AuxNs4790 K} {e : auxDef_6726 →+* ℂ} {U : A.X.left.Opens}
    {U' : B.X.left.Opens}
  {t : Fin (auxDef_14242 A) → Γ(A.X.left, U)} {t' : Fin (auxDef_14242 B) → Γ(B.X.left, U')}
  {u : (Fin (auxDef_14242 A) → ℂ) →+ AuxNs4048.ringHomAlgHomComplexDef_26 A e} {u' : (Fin (auxDef_14242 B) →
    ℂ) →+ AuxNs4048.ringHomAlgHomComplexDef_26 B e}

theorem matrix_complex_eq_lem_2 {φ : auxDef_4766 A →+ auxDef_4766 B} (h : AuxNs3622 φ)
    (x : complex_deriv_aux (U := U) t u)
    (x' : complex_deriv_aux (U := U') t' u') :
      ∃ T : Matrix _ _ ℂ, ∀ z, aux_decl_859 h e rfl rfl (u z) = u' (T *ᵥ z) :=
  let ⟨_, k⟩ := AuxNs4048.matrix_ring_hom_eq_lem h ⟨U, t, fun σ =>
    aux_lem_7620 _ _ _ _ _ σ _ x⟩
    ⟨U', t', fun σ => aux_lem_7620 _ _ _ _ _ σ _ x'⟩
  ⟨_, k e _ _ rfl rfl u u' x x'⟩

theorem matrix_complex_eq_lem_23 {V} {s : Fin (auxDef_14242 A) →
    _} {v : _ →+ AuxNs4048.ringHomAlgHomComplexDef_26 A e} (x : complex_deriv_aux (U := U) t u)
    (y : complex_deriv_aux (U := V) s v) : ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z) := by
  refine (matrix_complex_eq_lem_2 (aux_lem_3801 A) x y).imp fun T h z =>
    Eq.trans (AuxNs5425.ext ?_) (h z)
  have : auxDef_8077 (aux_lem_3801 A) = Limits.pullback.fst _ _ := eq_of_ring_hom_lem_159
    ((alg_hom_eq_lem_323 _).trans Limits.pullback.condition.symm) fun P =>
      (ring_hom_lem_15 _ P).trans (eq_of_ring_hom_alg_hom_lem_10 _ _ _).symm
  change _ = aux_sym_8918 e rfl (u z) ≫ auxDef_8077 (aux_lem_3801 A)
  rw [this, eq_of_ring_hom_alg_hom_lem_10]

theorem eq_of_number_field_matrix_lem_3 [NumberField K] (x : complex_deriv_aux (U := U) t u)
    (x' : complex_deriv_aux (U := U') t' u')
    {T : Matrix (Fin (auxDef_14242 B)) (Fin (auxDef_14242 A)) ℂ} (k : ∀ z, u z = 0 →
      u' (T *ᵥ z) = 0) : ∃ φ : auxDef_4766 A →+ auxDef_4766 B,
      AuxNs3622 φ ∧ ∀ P z, AuxNs5425.ringHomDef_94 A e rfl P = u z →
        AuxNs5425.ringHomDef_94 B e rfl (φ P) = u' (T *ᵥ z) := by
  obtain ⟨ε, hε⟩ := AuxNs3220.eq_of_ring_hom_complex_lem_62 e
  obtain ⟨_, _, X, _, b⟩ := AuxNs4048.number_field_exists_lem_5 A hε rfl
  obtain ⟨_, _, Y, _, b'⟩ := AuxNs4048.number_field_exists_lem_5 B hε rfl
  obtain ⟨j, r, -⟩ := b.aux_sym_5420
  obtain ⟨j', r', -⟩ := b'.aux_sym_5420
  obtain ⟨_, _, v, N, y, -, hj⟩ := r.exp
  obtain ⟨_, _, v', N', y', N₀, hj'⟩ := r'.exp
  obtain ⟨J, aux_sym_5952⟩ := matrix_complex_eq_lem_23 y x
  obtain ⟨J', hJ'⟩ := matrix_complex_eq_lem_23 x' y'
  obtain ⟨f, hf⟩ : ∃ f : AuxNs4048.ringHomAlgHomComplexDef_26 A e →+ AuxNs4048.ringHomAlgHomComplexDef_26 B e, ∀ z,
    f (u z) = u' (T *ᵥ z) :=
    ⟨_, u.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv x.surj)
      ⟨u'.comp T.mulVecLin.toAddMonoidHom, k⟩⟩
  obtain ⟨φ, a, c⟩ :=
    AuxNs4048.eq_of_complex_lem_209 f fun σ s =>
    r.eq_of_matrix_complex_lem_119 r' Y.aux_sym_5355 (N := N'⁻¹ * (J' * (T * (J * N)))) (fun a a' q => by
    rw [hj, aux_sym_5952, hf, hJ', hj', q, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (Ne.isUnit N₀), Matrix.mul_assoc, Matrix.mul_assoc]) s
  exact ⟨φ, a, fun P z h => by rw [c, h, hf]⟩

theorem aux_eq_lem_2649 {φ ψ : auxDef_4766 A →+ auxDef_4766 B} (h : AuxNs3622 φ)
    (k : AuxNs3622 ψ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = ψ P) : φ = ψ :=
  add_neg_eq_zero.1 (AuxNs4048.aux_eq_zero_lem_82 (h.add k.aux_sym_191) fun P p =>
    add_neg_eq_zero.2 (z P p))

end

variable {g : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P P' : Matrix (Fin g) κ ℂ}
    {j j' : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem complex_eq_of_matrix_lem_28 (M : Matrix κ κ ℝ) (x : κ → ℝ) :
    (M.map ((↑) : ℝ → ℂ) *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem matrix_complex_iff_lem (p : AuxNs5872 P j) (p' : AuxNs5872 P' j') {a : Matrix κ κ ℤ} :
    AuxNs246 j j' a ↔ ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  have mul : ∀ M N : Matrix κ κ ℝ, (M * N).map ((↑) : ℝ →
    ℂ) = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [AuxNs246, cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      have split : ∀ Q : Matrix (Fin g) κ ℂ, Q * j.map Complex.ofReal = Complex.I • Q →
          Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) :=
            fun Q q => by
        have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
            (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
          rw [complex_eq_of_matrix_lem_28]
          funext i
          simp
        rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
        congr 1
        funext i
        simp [mul_comm Complex.I]
      rw [split _ (by
        rw [Matrix.mul_assoc, ← mul, h, mul, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]),
        p.2.1 (a₂ := 0) (((split P p.1).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin g => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ), Matrix.ext_iff_mulVec.2 fun x =>
      sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · simp only [← complex_eq_of_matrix_lem_28, mulVec_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul, mul,
      ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← h, p'.1, Matrix.smul_mul, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul]

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326
namespace AuxNs4304

open Matrix CategoryTheory

variable {K : intermediateFieldDef_13} {A B : SchemeStruct7 K} {e : aux_sym_7787 →+* ℂ} {g g' : ℕ}

abbrev auxDef_9168 (φ : algHomDef_172 A →+ algHomDef_172 B) : Prop :=
  AuxNs3622 (A := AuxNs4048.auxDef_3296 A) (B := AuxNs4048.auxDef_3296 B) φ

private theorem aux_lem_266 :
    Function.Injective (AuxNs3789.ringHomDef_94 A e rfl : algHomDef_172 A →+ _) :=
    injective_of_ring_hom_lem_10 (AuxNs4048.auxDef_3296 A) e rfl

namespace AuxNs4899

private theorem matrix_lem_41 (F : AuxNs4899 A e g) (F' : AuxNs4899 B e g')
    {φ : algHomDef_172 A →+ algHomDef_172 B}
    (h : auxDef_9168 φ) : ∃ T : Matrix _ _ ℂ, ∀ P z, AuxNs3789.ringHomDef_94 A e rfl P = F.exp z →
      AuxNs3789.ringHomDef_94 B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ :=
    matrix_complex_eq_lem_2 (A := AuxNs4048.auxDef_3296 A) (B := AuxNs4048.auxDef_3296 B) (e := e)
    (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩
    ⟨F'.exp_fld_19.1, F'.exp_fld_19.2, F'.exp_fld_19.3, F'.exp_fld_19.4⟩
  exact ⟨T, fun P z p => (eq_of_ring_hom_alg_hom_lem_40 h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

private theorem aux_lem_12589 [NumberField K] (F : AuxNs4899 A e g) (F' : AuxNs4899 B e g')
    {T : Matrix _ _ ℂ}
    (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
      ∃ φ : algHomDef_172 A →+ algHomDef_172 B, auxDef_9168 φ ∧
      ∀ P z, AuxNs3789.ringHomDef_94 A e rfl P = F.exp z →
        AuxNs3789.ringHomDef_94 B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact eq_of_number_field_matrix_lem_3 (A := AuxNs4048.auxDef_3296 A) (B := AuxNs4048.auxDef_3296 B) (u := F.exp) (u' :=
    F'.exp)
    ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩ ⟨F'.exp_fld_19.1, F'.exp_fld_19.2, F'.exp_fld_19.3, F'.exp_fld_19.4⟩ k

variable (F : AuxNs4899 A e g) (F' : AuxNs4899 B e g) {a a' : Matrix (AuxNs257 g) (AuxNs257 g) ℤ}
    {φ φ' : algHomDef_172 A →+ algHomDef_172 B}

def matrixDef_175 (φ : algHomDef_172 A →+ algHomDef_172 B) (a : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) : Prop :=
  ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q)

private theorem of_matrix_complex_lem_5 {T : Matrix _ _ ℂ} (h : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, AuxNs3789.ringHomDef_94 A e rfl P = F.exp z →
      AuxNs3789.ringHomDef_94 B e rfl (φ P) = F'.exp (T *ᵥ z)) : matrixDef_175 F F' φ a :=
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

theorem aux_exists_lem_142 (h : auxDef_9168 φ) :
    ∃ a, AuxNs246 F.complex F'.complex a ∧ matrixDef_175 F F' φ a := by
  obtain ⟨T, k⟩ := matrix_lem_41 F F' h
  choose c hc using fun l : AuxNs257 g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (matrix_complex_iff_lem F.fld_501 F'.fld_501).2 ⟨T, hT⟩, of_matrix_complex_lem_5 F F' hT k⟩

theorem aux_eq_lem_6939 {P : algHomDef_172 A} (h : IsOfFinAddOrder P) :
    ∃ (N : ℕ+) (m : AuxNs257 g → ℤ), F.torsion (fun i => m i / N) = P := by
  obtain ⟨n, n₀, hn⟩ := h.exists_nsmul_eq_zero
  obtain ⟨z, hz⟩ := F.exp_fld_19.surj (AuxNs3789.ringHomDef_94 A e rfl P)
  obtain ⟨m, hm⟩ := (F.kernel (n • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, hn, map_zero])
  refine ⟨⟨n, n₀⟩, m,
    aux_lem_266 (e := e) ((F.map_torsion _).trans ((congrArg F.exp ?_).trans hz))⟩
  refine nsmul_right_injective n₀.ne' (Eq.trans ?_ hm.symm)
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext i
  simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n₀.ne' : (n : ℂ) ≠ 0)]

variable {F F'}

theorem aux_iff_lem_2012 (h : matrixDef_175 F F' φ a) (h' : matrixDef_175 F F' φ' a') (s : auxDef_1946 K) :
    AuxNs2408 (F.law s) (F'.law s) a a' ↔ ∀ (N : ℕ+) (m : AuxNs257 g → ℤ),
      s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) := by
  have div : ∀ (c : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) (N : ℚ) (m : AuxNs257 g → ℤ),
      (c.map ((↑) : ℤ → ℚ) *ᵥ fun i => (m i : ℚ) / N) = fun i => ((c *ᵥ m) i : ℚ) / N :=
        fun c N m => by
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc]
  have cast : ∀ (c : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) (N : ℕ+) (m : AuxNs257 g → ℤ),
    (fun i => ((c *ᵥ m) i : ZMod N)) =
      (c.map ((↑) : ℤ → AuxNs1836)).map (· N) *ᵥ fun i => (m i : ZMod N) := fun c N m => by
    funext i
    simp [mulVec, dotProduct]
  have mul : ∀ (N : ℕ+) (x y : Matrix (AuxNs257 g) (AuxNs257 g) AuxNs1836),
    (x * y).map (· N) = x.map (· N) * y.map (· N) :=
    fun N x y => Matrix.map_mul (f := Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
  have key : ∀ (N : ℕ+) (m : AuxNs257 g → ℤ), s • φ (F.torsion fun i =>
    m i / N) = φ' (s • F.torsion fun i => m i / N) ↔
      (F'.law s * a.map ((↑) : ℤ → AuxNs1836)).map (· N) *ᵥ (fun i => (m i : ZMod N)) =
        (a'.map ((↑) : ℤ → AuxNs1836) * F.law s).map (· N) *ᵥ fun i => (m i : ZMod N) :=
          fun N m => by
    choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i =>
      (m i : ZMod N)) i)
    rw [(F.fld_491 s N m n).2 (funext hn).symm, h, h', div, div, F'.fld_491, cast, cast,
      funext hn, mul,
      mul, mulVec_mulVec, ← mulVec_mulVec _ _ ((F.law s).map _)]
  simp only [key]
  refine ⟨fun k N m => by rw [show _ = _ from k], fun k => Matrix.ext fun i l => funext fun N => ?_⟩
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (k N (Pi.single l 1)) i

private theorem aux_sym_149 {b : Matrix (AuxNs257 g) (AuxNs257 g) ℤ} {ψ : algHomDef_172 B →+ algHomDef_172 A}
    (p : auxDef_9168 φ)
    (q : auxDef_9168 ψ) (h : matrixDef_175 F F' φ a) (k : matrixDef_175 F' F ψ b) (one : b * a = 1)
      (P : algHomDef_172 A) :
    ψ (φ P) = P :=
  DFunLike.congr_fun (aux_eq_lem_2649 (q.comp p) (aux_lem_3801 _) fun P t => by
    obtain ⟨N, m, rfl⟩ := F.aux_eq_lem_6939 t
    change ψ (φ _) = _
    rw [h, k, mulVec_mulVec, show b.map ((↑) : ℤ → ℚ) * a.map (↑) = (b * a).map (↑) from
      (Matrix.map_mul (f := Int.castRingHom ℚ)).symm, one,
        Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl) P

end AuxNs4899

open AuxNs4899 in
theorem aux_lem_28313 : AuxNs128 := by
  intro K _ A B e g F F' a linear
  obtain ⟨φ, p, h⟩ := F.exists_of_number_field_lem_3 F' linear
  refine ⟨fun s => ?_, fun unit fixed => ?_⟩
  · obtain ⟨a', l', h'⟩ := F.aux_exists_lem_142 F' (aux_lem_25838 p s)
    exact ⟨a', l', (aux_iff_lem_2012 h h' s).2 fun N m =>
      congrArg (s • φ ·) (inv_smul_smul s _).symm⟩
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  have mul : ∀ x y : Matrix (AuxNs257 g) (AuxNs257 g) ℤ, x * y = 1 → x.map ((↑) : ℤ → ℝ) * y.map (↑) = 1 :=
    fun x y k =>
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans
      (k ▸ Matrix.map_one _ Int.cast_zero Int.cast_one)
  obtain ⟨ψ, q, k⟩ := F'.exists_of_number_field_lem_3 F (a := b) (by
    rw [AuxNs246, ← Matrix.mul_one (_ * F'.complex), ← mul a b right, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ F'.complex, ← show _ = _ from linear, ← Matrix.mul_assoc, mul b a left,
        Matrix.one_mul])
  have smul : ∀ (s : auxDef_1946 K) P, φ (s • P) = s • φ P := fun s P => by
    have := aux_eq_lem_2649 (aux_lem_25838 p s⁻¹) p fun P t => by
      obtain ⟨N, m, rfl⟩ := F.aux_eq_lem_6939 t
      change s⁻¹ • φ (s⁻¹⁻¹ • _) = φ _
      rw [inv_inv, ← (aux_iff_lem_2012 h h s).1 (fixed s), inv_smul_smul]
    have : s⁻¹ • φ (s⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
    rw [← this, inv_inv, smul_inv_smul]
  have one := aux_sym_149 p q h k left
  have two := aux_sym_149 q p k h right
  have aux_sym_7795 : ∀ (s : auxDef_1946 K) P, ψ (s • P) = s • ψ P :=
    fun s P => by rw [← two P, ← smul, one, one]
  obtain ⟨f, hf⟩ :=
    aux_eq_lem_11139 (A := AuxNs4048.auxDef_3296 A) (B := AuxNs4048.auxDef_3296 B) (φ := φ) ⟨p, smul⟩
  obtain ⟨f', hf'⟩ :=
    aux_eq_lem_11139 (A := AuxNs4048.auxDef_3296 B) (B := AuxNs4048.auxDef_3296 A) (φ := ψ) ⟨q, aux_sym_7795⟩
  refine ⟨⟨f, f', aux_eq_lem_11535 (A := AuxNs4048.auxDef_3296 A) (B := AuxNs4048.auxDef_3296 A) fun P =>
    ?_,
    aux_eq_lem_11535 (A := AuxNs4048.auxDef_3296 B) (B := AuxNs4048.auxDef_3296 B) fun P => ?_⟩, φ, hf,
      h⟩
  · rw [← Category.assoc, ← hf, ← hf', Category.comp_id]
    exact congrArg _ (one P)
  · rw [← Category.assoc, ← hf', ← hf, Category.comp_id]
    exact congrArg _ (two P)

end AuxNs4304

end
