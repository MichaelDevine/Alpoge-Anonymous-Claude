import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq41
import Proofs.NumberField.NumberFieldPolyMatrix14
import Proofs.NumberField.NumberFieldMvpolyMatrix84

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix NumberField MvPolynomial

def AuxNs4983 (ζ : aux_sym_7787) {g N M s : ℕ} (w : auxDef_246 (Fin g) s → auxDef_246 (Fin g) N → aux_sym_7787) :
    Prop := ∃ (e : aux_sym_7787 →+* ℂ) (Ω : _) (κ : ℂ),
  e ζ = complexExpDef_7 (1 / M ^ 2) ∧ AuxNs628 Ω ∧ κ ≠ 0 ∧ ∀ l b,
    aux_sym_296 N Ω (aux_decl_185 M (auxDef_12637 l)) b = κ * e (w l b)

namespace AuxNs5881

variable {g k m m' : ℕ} (c : AuxNs5881 g k m) (c' : AuxNs5881 g k m')

structure AuxNs3805 (ζ : aux_sym_7787) (q R : ℕ) : Prop where
  dvd : q * q * R.factorial ∣ k
  exponent : ∀ a, (∃ t, auxDef_12637 a = q • t) → a ∈ c.classes
  table : AuxNs4983 ζ (M := aux_sym_608 g k) c.table

def AuxNs2020 (q d : ℕ) (S : Set (auxDef_13180 g k × auxDef_13180 g k)) : Prop :=
  (∀ l, (∃ t, auxDef_12637 l = q • t) → ∃ l', (l, l') ∈ S) ∧ ∃ G : Fin m' → (Fin d → Fin m) → aux_sym_7787,
    (∃ i, ∑ μ, G i μ * ∏ t, c.origin (μ t) ≠ 0) ∧ ∀ p ∈ S, ∀ i j,
      (∑ μ, G i μ * ∏ t, c.value (μ t) p.1) * c'.value j p.2 = (∑ μ, G j μ * ∏ t,
        c.value (μ t) p.1) * c'.value i p.2

def aux_sym_9908 (s : RingAut aux_sym_7787) (l l' : auxDef_13180 g k) : Prop :=
  ∀ i j, s (c.value i l) * c.value j l' = s (c.value j l) * c.value i l'

structure AuxNs442 (K : intermediateFieldDef_13) (q d : ℕ) (S : Set (auxDef_13180 g k × auxDef_13180 g k)) :
    Prop where
  zero : ∃ p ∈ S, auxDef_12637 p.1 = 0 ∧ auxDef_12637 p.2 = 0
  double : ∀ p ∈ S, ∃ p' ∈ S,
    (∃ t, auxDef_12637 p'.1 = 2 • (auxDef_12637 p.1 + (8 * k * aux_sym_608 g k) • t)) ∧
    ∃ t, auxDef_12637 p'.2 = 2 • (auxDef_12637 p.2 + (8 * k * aux_sym_608 g k) • t)
  aux_sym_940 : ∀ s : auxDef_1946 K, ∀ p ∈ S, ∃ p' ∈ S, c.aux_sym_9908 s.1 p.1 p'.1 ∧
    c'.aux_sym_9908 s.1 p.2 p'.2
  forward : c.AuxNs2020 c' q d S
  backward : c'.AuxNs2020 c q d (Prod.swap ⁻¹' S)

def aux_decl_673 (K : intermediateFieldDef_13) (q d : ℕ) : Prop := ∃ S, c.AuxNs442 c' K q d S

end AuxNs5881

def numberFieldDef_168 : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] n n' g k m m' q d ζ (c : AuxNs5881 g k m)
  (c' : AuxNs5881 g k m') (A B : SchemeStruct7 K), c.AuxNs91 K n → c'.AuxNs91 K n' →
    c.AuxNs3805 ζ q (auxDef_4401 g q d) →
    c'.AuxNs3805 ζ q (auxDef_4401 g q d) → c.AuxNs566 A → c'.AuxNs566 B → c.aux_decl_673 c' K q d →
      AuxNs6453 A B

variable (β : ℕ → ℕ)

def AuxNs2785 (H : ℕ → ℕ → ℕ) : Prop := ∀ n k, numberFieldFinrankRingHomDef_20 (β n) n fun {K A e g} F =>
  ∀ (B : SchemeStruct7 K) (F' : AuxNs4899 B e g) χ E E', AuxNs947 χ →
    AuxNs1974 F.complex E k.factorial →
    AuxNs1974 F'.complex E' k.factorial → (∀ s, AuxNs3118 (F.law s) (χ s) E E) →
    (∀ s, AuxNs3118 (F'.law s) (χ s) E' E') → AuxNs6453 A B →
      ∃ a : Matrix (AuxNs257 g) (AuxNs257 g) ℤ, IsUnit a ∧
      AuxNs246 F.complex F'.complex a ∧ (∀ s, AuxNs2408 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
          (F.complexᵀ * (H n k • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef

def numberFieldFinrankDef_7 (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] n r r' g k m m' q R ζ (c : AuxNs5881 g k m)
  (c' : AuxNs5881 g k m') (A B : SchemeStruct7 K), Module.finrank ℚ K ≤ min (β n) n →
    (discr K).natAbs ≤ n → g ≤ β n →
    auxDef_3244 (β n) n A → c.AuxNs91 K r → c'.AuxNs91 K r' → c.AuxNs3805 ζ q R → c'.AuxNs3805 ζ q R →
      c.AuxNs566 A → c'.AuxNs566 B →
      AuxNs6453 A B → c.aux_decl_673 c' K q (D n q)

def numberFieldFinrankDef_71 (q : ℕ → ℕ) (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] n (A : SchemeStruct7 K) k R ζ, 2 ≤ n →
  Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → auxDef_3244 (β n) n A → k ≠ 0 →
    q n * q n * R.factorial ∣ k → IsPrimitiveRoot ζ (2 * aux_sym_608 (auxDef_10826 A) k ^ 2) →
      ∃ m, ∃ c : AuxNs5881 (auxDef_10826 A) k m, c.AuxNs91 K n ∧ c.aux_sym_270 (H n k) ∧ c.AuxNs566 A ∧
        c.AuxNs3805 ζ (q n) R

structure AuxNs852 (g q m : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  cover : aux_sym_280 g q C ⊥
  ψ : Fin m → auxDef_5114 (Fin g) → ℂ
  action : Γ →* Module.End ℤ C
  aux_sym_2293 : cover.AuxNs3886 ψ
  conjugate : ∀ σ a a', action σ (cover.map a) = cover.map a' →
    ∃ c : ℂ, ∀ i, σ.1 (ψ i (16 • a)) = c * ψ i (16 • a')

namespace AuxNs852

variable {g q k m m' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  (Y : AuxNs852 g q m C Γ) (Y' : AuxNs852 g q m' C' Γ)

def aux_sym_9165 (a : auxDef_5114 (Fin g)) (i : Fin m) : ℂ := Y.ψ i (16 • a)

def AuxNs1323 (e : aux_sym_7787 →+* ℂ) (c : AuxNs5881 g k m) : Prop :=
  ∀ i l, Y.ψ i (aux_decl_185 (aux_sym_608 g k) (auxDef_12637 l)) = e (c.value i l)

structure AuxNs6401 (U : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g)) : Prop where
  linear : ∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a,
    matrixComplexDef_131 Y'.cover.Ω (U a) = T *ᵥ matrixComplexDef_131 Y.cover.Ω a
  kernel : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0
  action : ∀ σ (n : ℕ) a a', n ≠ 0 → Y.cover.map (n • a) = 0 →
    Y.action σ (Y.cover.map a) = Y.cover.map a' →
    Y'.action σ (Y'.cover.map (U a)) = Y'.cover.map (U a')

def auxDef_8468 (d : ℕ) (S : Set (C × C')) (G : Fin m' → MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ i, (G i).IsHomogeneous d) ∧ (∃ i, eval (Y.aux_sym_9165 0) (G i) ≠ 0) ∧
    ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → ∃ c : ℂ, ∀ i,
      eval (Y.aux_sym_9165 a) (G i) = c * Y'.aux_sym_9165 a' i

def IsDense (R : ℕ) (S : Set C) : Prop := ∀ r ≤ R, ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous r →
  (∀ a, Y.cover.map a ∈ S → eval (Y.aux_sym_9165 a) Q = 0) → ∀ a, eval (Y.aux_sym_9165 a) Q = 0

structure AuxNs1349 (d : ℕ) (S : Set (C × C')) : Prop where
  zero : 0 ∈ S
  double : ∀ p ∈ S, 2 • p ∈ S
  aux_sym_940 : ∀ σ, ∀ p ∈ S, (Y.action σ p.1, Y'.action σ p.2) ∈ S
  dense : Y.IsDense (auxDef_4401 g q d) (Prod.fst '' S)
  aux_sym_9975 : ∃ G, Y.auxDef_8468 Y' d S G

def aux_sym_38 (U : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g)) : Set (C × C') :=
  Set.range fun a => (Y.cover.map a, Y'.cover.map (U a))

end AuxNs852

variable {K : intermediateFieldDef_13} {A : SchemeStruct7 K} {e : aux_sym_7787 →+* ℂ} {g q m : ℕ}
    (F : AuxNs4899 A e g)

def AuxNs4899.AuxNs3886 (Y : AuxNs852 g q m (AuxNs3789 A (e.comp (algebraMap K aux_sym_7787)))
    (ringHomSubgroupDef (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a,
    Y.cover.map a = F.exp (N *ᵥ matrixComplexDef_131 Y.cover.Ω a)) ∧
    ∀ σ P, (Y.action σ P).schemeRingHomDef = CategoryTheory.CategoryStruct.comp
      (schemeRingHomDef_6 (σ.1 : ℂ →+* ℂ)) P.schemeRingHomDef

structure AuxNs4899.AuxNs2025 (Ω N : Matrix (Fin g) (Fin g) ℂ) (T : (AuxNs257 g →
    ℝ) ≃ₗ[ℝ] auxDef_5114 (Fin g))
    (E : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) : Prop where
  linear : ∀ x, N *ᵥ matrixComplexDef_131 Ω (T x) = F.period *ᵥ fun i => (x i : ℂ)
  integral : ∀ x : AuxNs257 g → ℤ, ∃ l, T (fun i => x i) = aux_sym_1429 l
  form : ∀ x y, auxDef_850 (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y

end AuxNs4304

end

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {K : intermediateFieldDef_13} {A : SchemeStruct7 K} {e : aux_sym_7787 →+* ℂ} {g q : ℕ} (F : AuxNs4899 A e g)

private theorem AuxNs5872.eq_of_matrix_complex_lem_53 {P : Matrix (Fin g) (AuxNs257 g) ℂ} {j B C : Matrix (AuxNs257 g)
    (AuxNs257 g) ℝ} (h : AuxNs5872 P j)
    (e : P * B.map ((↑) : ℝ → ℂ) = P * C.map ((↑) : ℝ → ℂ)) : B = C := by
  ext u v
  exact congrFun (h.2.1 (a₁ := fun u => B u v) (a₂ := fun u => C u v) (funext fun i =>
    congrFun₂ e i v)) u

private theorem complex_eq_of_matrix_lem_24 (B C : Matrix (AuxNs257 g) (AuxNs257 g) ℝ) :
    (B * C).map ((↑) : ℝ → ℂ) = B.map ((↑) : ℝ → ℂ) * C.map ((↑) : ℝ → ℂ) :=
      Matrix.map_mul (f := Complex.ofRealHom)

private theorem eq_of_matrix_lem_652 (B C : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) :
    (B * C).map ((↑) : ℤ → ℝ) = B.map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) :=
      Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem complex_eq_of_matrix_lem_26 (C : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) :
    (C.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = C.map ((↑) : ℤ → ℂ) := by
  ext
  simp

private theorem aux_lem_4785 (C : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) :
    (Cᵀ * -J (Fin g) ℤ * C).map ((↑) : ℤ → ℝ) =
    (C.map ((↑) : ℤ → ℝ))ᵀ * (-J (Fin g) ℤ).map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := by
  rw [eq_of_matrix_lem_652, eq_of_matrix_lem_652, transpose_map]

private theorem matrix_injective_of_complex_lem {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (AuxNs257 g)
    (AuxNs257 g) ℤ}
    (hP : N * (matrixComplexDef_84 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y h => F.fld_501.2.1 (by
  have cast (x : AuxNs257 g → ℝ) : (C.map ((↑) : ℤ → ℂ) *ᵥ fun i => (x i : ℂ)) =
      fun i => ((C.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := funext fun i => by simp [mulVec, dotProduct]
  simp only [← hP, ← mulVec_mulVec, cast, h])

private theorem exists_of_matrix_complex_lem_2 {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (AuxNs257 g)
    (AuxNs257 g) ℤ}
    (hP : N * (matrixComplexDef_84 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    ∃ T, F.AuxNs2025 Ω N T (Cᵀ * -J (Fin g) ℤ * C) := by
  let T : (AuxNs257 g → ℝ) ≃ₗ[ℝ] auxDef_5114 (Fin g) :=
    (LinearEquiv.ofInjectiveEndo (C.map ((↑) : ℤ → ℝ)).mulVecLin
    (matrix_injective_of_complex_lem F hP)).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)
  have hT (x) :
    T x = ((C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inl, (C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inr) := rfl
  refine ⟨T, fun x => ?_, fun m => ⟨((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr), ?_⟩, fun x y => ?_⟩
  · rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, matrixComplexDef_131]
    congr 3 <;> exact funext fun i => by simp [hT, complexDef_592, mulVec, dotProduct]
  · ext <;> simp [hT, aux_sym_1429, mulVec, dotProduct]
  · rw [aux_lem_4785, Matrix.map_neg _ Int.cast_neg, show (J (Fin g) ℤ).map ((↑) : ℤ →
      ℝ) = J (Fin g) ℝ from
      map_J _ (Int.castRingHom ℝ), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [hT, auxDef_850, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem complex_eq_of_matrix_lem_17 (Ω : Matrix (Fin g) (Fin g) ℂ) (l : (Fin g → ℤ) × (Fin g →
    ℤ)) :
    matrixComplexDef_131 Ω (aux_sym_1429 l) = matrixComplexDef_84 Ω *ᵥ fun i =>
      ((Sum.elim l.1 l.2 i : ℤ) : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, matrixComplexDef_131]
  congr 2

theorem AuxNs4899.aux_lem_26653 {Γ} (X : aux_sym_280 g q (AuxNs3789 A (e.comp (algebraMap K aux_sym_7787)))
    Γ) {N : Matrix (Fin g) (Fin g) ℂ}
    (hN : N.det ≠ 0) (map : ∀ a, X.map a = F.exp (N *ᵥ matrixComplexDef_131 X.Ω a)) :
    ∃ T E, F.AuxNs2025 X.Ω N T E ∧ AuxNs1974 F.complex E (q * q).factorial := by
  obtain ⟨P, hper⟩ := X.aux_sym_5808.complex_eq_lem_496
  obtain ⟨j, hj, aux_sym_6819⟩ := exists_of_matrix_complex_lem_16 X.aux_sym_5808
  have first (u : AuxNs257 g) :
    ∃ c : AuxNs257 g → ℤ, N *ᵥ (matrixComplexDef_84 X.Ω *ᵥ fun i => (c i : ℂ)) = F.period.col u := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ F.period.col u)
    have e : N *ᵥ matrixComplexDef_131 X.Ω a = F.period.col u := by
      rw [← hper, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]
    obtain ⟨l, rfl⟩ := X.integral a (by
      rw [map, e]
      exact (F.kernel _).2 ⟨Pi.single u 1, by ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩)
    exact ⟨_, complex_eq_of_matrix_lem_17 X.Ω l ▸ e⟩
  have second (u : AuxNs257 g) : ∃ d : AuxNs257 g → ℤ,
      (F.period *ᵥ fun i => (d i : ℂ)) = (q • (N * matrixComplexDef_84 X.Ω)).col u := by
    have := X.exponent ((Pi.single u 1 : AuxNs257 g → ℤ) ∘ Sum.inl, (Pi.single u 1 : AuxNs257 g →
      ℤ) ∘ Sum.inr)
    rw [map_nsmul, map, ← map_nsmul, complex_eq_of_matrix_lem_17, Sum.elim_comp_inl_inr] at this
    refine ((F.kernel _).1 this).imp fun d hd => hd.symm.trans ?_
    rw [mulVec_mulVec]
    generalize N * matrixComplexDef_84 X.Ω = B
    ext i
    simp [mulVec, dotProduct, Pi.single_apply]
  choose c hc using first
  choose d hd using second
  obtain ⟨C, hC⟩ :
    ∃ C : Matrix (AuxNs257 g) (AuxNs257 g) ℤ, N * (matrixComplexDef_84 X.Ω * C.map ((↑) : ℤ → ℂ)) = F.period :=
    ⟨(of c)ᵀ, Matrix.ext fun i u => congrFun (hc u) i⟩
  obtain ⟨D, hD⟩ :
    ∃ D : Matrix (AuxNs257 g) (AuxNs257 g) ℤ, F.period * D.map ((↑) : ℤ → ℂ) = q • (N * matrixComplexDef_84 X.Ω) :=
    ⟨(of d)ᵀ, Matrix.ext fun i u => congrFun (hd u) i⟩
  have cancel {B B' : Matrix (AuxNs257 g) (AuxNs257 g) ℝ} (h : N * (matrixComplexDef_84 X.Ω * B.map ((↑) : ℝ →
    ℂ)) =
      N * (matrixComplexDef_84 X.Ω * B'.map ((↑) : ℝ → ℂ))) : B = B' := hj.eq_of_matrix_complex_lem_53 (by
    simpa only [nonsing_inv_mul_cancel_left _ _ hN.isUnit] using congrArg (N⁻¹ * ·) h)
  have scalar : ((q • 1 : Matrix (AuxNs257 g) (AuxNs257 g) ℤ).map ((↑) : ℤ → ℝ)).map ((↑) : ℝ →
    ℂ) = q • 1 := by
    ext u v
    simp only [map_apply, Matrix.smul_apply, one_apply]
    split_ifs <;> simp
  have aux_sym_4261 : C * D = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (cancel (by
    dsimp only
    rw [scalar, eq_of_matrix_lem_652, complex_eq_of_matrix_lem_24, complex_eq_of_matrix_lem_26, complex_eq_of_matrix_lem_26,
      ← Matrix.mul_assoc (matrixComplexDef_84 _),
      ← Matrix.mul_assoc, hC, hD, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]))
  have aux_sym_7604 : D * C = q • 1 :=
    Matrix.map_injective (Int.cast_injective (α := ℝ)) (F.fld_501.eq_of_matrix_complex_lem_53 (by
    dsimp only
    rw [scalar, eq_of_matrix_lem_652, complex_eq_of_matrix_lem_24, complex_eq_of_matrix_lem_26, complex_eq_of_matrix_lem_26, ← Matrix.mul_assoc, hD,
      Matrix.smul_mul,
      Matrix.mul_assoc, hC, Matrix.mul_smul, Matrix.mul_one]))
  have comm : C.map ((↑) : ℤ → ℝ) * F.complex = j * C.map ((↑) : ℤ → ℝ) := cancel (by
    rw [complex_eq_of_matrix_lem_24, complex_eq_of_matrix_lem_24, complex_eq_of_matrix_lem_26, ← Matrix.mul_assoc (matrixComplexDef_84 _),
      ← Matrix.mul_assoc, hC,
      F.fld_501.1, ← Matrix.mul_assoc (matrixComplexDef_84 _), hj.1, Matrix.smul_mul, Matrix.mul_smul,
        hC])
  obtain ⟨T, hT⟩ := exists_of_matrix_complex_lem_2 F hC
  obtain ⟨m, hm⟩ :=
    Nat.dvd_factorial (Nat.mul_pos (Nat.pos_of_ne_zero X.ne_zero) (Nat.pos_of_ne_zero X.ne_zero))
    le_rfl
  refine ⟨T, _, hT, ?_, ?_, m • (D * J (Fin g) ℤ * Dᵀ), ?_⟩
  · rw [transpose_mul, transpose_mul, aux_sym_6819.alternating, transpose_transpose, Matrix.neg_mul,
      Matrix.mul_neg, mul_assoc]
  · have := aux_sym_6819.positive.conjTranspose_mul_mul_same (matrix_injective_of_complex_lem F hC)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← comm, transpose_mul,
      mul_assoc,
      mul_assoc, ← mul_assoc (C.map _)ᵀ, ← aux_lem_4785] at this
  · rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ Dᵀ, ← transpose_mul, aux_sym_4261,
      transpose_smul, transpose_one,
      mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, mul_assoc D, mul_neg, J_squared,
        neg_neg, mul_one, aux_sym_7604,
      smul_smul, smul_smul, hm, mul_assoc, mul_comm]

theorem AuxNs4899.det_ne_zero_of_matrix_lem_21 {E : Matrix (AuxNs257 g) (AuxNs257 g) ℤ} (alt : Eᵀ = -E)
    (pos : (F.complexᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) :
      ∃ Ω N T, AuxNs628 Ω ∧ N.det ≠ 0 ∧ F.AuxNs2025 Ω N T E := by
  obtain ⟨Ω, N, C, h_step_54887, hN, hP, rfl⟩ := matrix_det_ne_zero_lem_33 F.fld_501 alt pos
  obtain ⟨T, hT⟩ := exists_of_matrix_complex_lem_2 F hP
  exact ⟨Ω, N, T, h_step_54887, hN, hT⟩

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5192
namespace AuxNs4304

open Filter Topology

variable {g : ℕ} {ι : Type} [Fintype ι] {f Φ : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

private theorem eventually_nhds_eq_of_complex_lem_19 {P : (Fin g → ℂ) → Fin g → ℂ} {T : (Fin g → ℂ) →L[ℂ] Fin g →
    ℂ}
    (d : HasFDerivAt P T 0) (P₀ : P 0 = 0) (k : ∀ᶠ z in 𝓝 0, P (2 • z) = 2 • P z) :
      ∀ᶠ z in 𝓝 0, P z = T z := by
  obtain ⟨r, r₀, hr⟩ := Metric.eventually_nhds_iff_ball.1 k
  filter_upwards [Metric.ball_mem_nhds 0 r₀] with z hz
  have e (n : ℕ) : (2 : ℂ) ^ n • (P (0 + ((2 : ℂ) ^ n)⁻¹ • z) - P 0) = P z := by
    rw [P₀, sub_zero, zero_add]
    induction n with
    | zero => simp
    | succ n ih =>
      have m : ((2 : ℂ) ^ (n + 1))⁻¹ • z ∈ Metric.ball (0 : Fin g → ℂ) r := by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt hz
        rw [norm_inv, norm_pow, Complex.norm_two]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      have s : 2 • ((2 : ℂ) ^ (n + 1))⁻¹ • z = ((2 : ℂ) ^ n)⁻¹ • z := by
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        congr 1
        push_cast
        field_simp
        ring
      rw [← ih, ← s, hr _ m, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, pow_succ, Nat.cast_ofNat]
  have t := d.lim z (c := fun n : ℕ => (2 : ℂ) ^ n) (l := atTop) (by
    simpa using tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  simp only [e] at t
  exact tendsto_nhds_unique tendsto_const_nhds t

theorem AuxNs1173.linear_map_complex_eq_of_deriv_lem (h : AuxNs1173 f Λ) (hΦ : Differentiable ℂ Φ)
    (cone : ∀ z, ∃ w, ∃ c : ℂ, Φ z = c • f w) (ne : Φ 0 ≠ 0) (zero : ∃ c : ℂ, Φ 0 = c • f 0)
    (double : ∀ z w (c : ℂ), c ≠ 0 → Φ z = c • f w → ∃ c' : ℂ, Φ (2 • z) = c' • f (2 • w)) :
    ∃ T : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ, ∀ z, ∃ c : ℂ, Φ z = c • f (T z) := by
  obtain ⟨c, e⟩ := zero
  obtain ⟨p, q, ap, -, p₀, hx⟩ := h.aux_lem_7012 0 (c := c) fun o => ne (by rw [e, o, zero_smul])
  rw [← e] at ap p₀ hx
  have aux_sym_1240 : AnalyticOnNhd ℂ Φ Set.univ :=
    complex_of_deriv_lem_2 isOpen_univ hΦ.differentiableOn
  have aux_sym_10778 : AnalyticOnNhd ℂ f Set.univ :=
    complex_of_deriv_lem_2 isOpen_univ h.differentiable.differentiableOn
  have aux_sym_7430 : AnalyticAt ℂ (fun z => p (Φ z)) 0 := ap.comp (aux_sym_1240 0 trivial)
  have aux_sym_3679 : ∀ᶠ z in 𝓝 0, Φ z ≠ 0 ∧ Φ z = q (Φ z) • f (p (Φ z)) :=
    (hΦ.continuous.continuousAt.eventually_ne ne).and
      ((hΦ.continuous.continuousAt.eventually hx).mono fun z hz => hz (cone z))
  have two : Tendsto (fun z : Fin g → ℂ => 2 • z) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (smul_zero _)
  have aux_sym_8983 : Tendsto (fun z => p (Φ z)) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, p₀] using aux_sym_7430.continuousAt
  have small : Tendsto (fun z => p (Φ (2 • z)) - 2 • p (Φ z)) (𝓝 0) (𝓝 0) := by
    simpa using (aux_sym_8983.comp two).sub (two.comp aux_sym_8983)
  have lin := eventually_nhds_eq_of_complex_lem_19 aux_sym_7430.differentiableAt.hasFDerivAt p₀ (by
    filter_upwards [aux_sym_3679, two.eventually aux_sym_3679,
      small.eventually (AuxNs1173.eventually_nhds_eq_zero_lem h)] with z z₁ z₂ z₃
    obtain ⟨c', e'⟩ := double z _ _ (fun o => z₁.1 (by rw [z₁.2, o, zero_smul])) z₁.2
    have q₀ : q (Φ (2 • z)) ≠ 0 := fun o => z₂.1 (by rw [z₂.2, o, zero_smul])
    exact sub_eq_zero.1 (z₃ ((h.fibre _ _).1 ⟨(q (Φ (2 • z)))⁻¹ * c', by
      rw [mul_smul, ← e', eq_inv_smul_iff₀ q₀, ← z₂.2]⟩)))
  generalize fderiv ℂ (fun z => p (Φ z)) 0 = T at lin
  refine ⟨T.toLinearMap, fun z => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne_zero (T z))
  have aux_sym_6784 : AnalyticOnNhd ℂ (fun z => f (T z)) Set.univ :=
    fun z _ => (aux_sym_10778 _ trivial).comp (T.analyticAt z)
  have minor := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (f := fun z => f (T z) j • Φ z)
    (g := fun z => Φ z j • f (T z)) (z₀ := 0)
    (fun z _ => (analyticAt_pi_iff.1 (aux_sym_6784 z trivial) j).smul (aux_sym_1240 z trivial))
    (fun z _ => (analyticAt_pi_iff.1 (aux_sym_1240 z trivial) j).smul (aux_sym_6784 z trivial)) (by
      filter_upwards [aux_sym_3679, lin] with z z₁ z₂
      have := z₁.2
      rw [z₂] at this
      generalize q (Φ z) = a at this
      rw [this, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm])
  exact ⟨(f (T z) j)⁻¹ * Φ z j, by
    rw [mul_smul, eq_inv_smul_iff₀ hj]
    exact congrFun minor z⟩

theorem eq_of_eventually_nhds_lem_7 {E C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup C]
    {u v : E →+ C} (k : ∀ᶠ a in 𝓝 0, u a = v a) : u = v := by
  ext a
  have t : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • a) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const a
  obtain ⟨n, e, n₀⟩ := ((t.eventually k).and (eventually_ne_atTop 0)).exists
  have : a = n • (n : ℝ)⁻¹ • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]
  rw [this, map_nsmul, map_nsmul, e]

end AuxNs4304

end

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

theorem ring_hom_complex_iff_lem_9 :
    ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → aux_sym_7787) (y : ℕ → aux_sym_7787)
    (ζ : aux_sym_7787) (e : aux_sym_7787 →+* ℂ), M ≠ 0 → 8 ∣ N → N ∣ M → e ζ = complexExpDef_7 (1 / M ^ 2) →
    (∀ j < M ^ g * M ^ g, y j = W (listSumDef (N * M) g (auxDef_10726 M g j) (auxDef_9068 M g j)) 0) →
    ((∃ (Ω : _) (κ : ℂ), AuxNs628 Ω ∧ κ ≠ 0 ∧
      ∀ (l : auxDef_246 (Fin g) (N * M)) (b : auxDef_246 (Fin g) N),
        aux_sym_296 N Ω (aux_decl_185 M (auxDef_12637 l)) b = κ * e (W (auxDef_12421 l)
          (auxDef_12421 b))) ↔
      ((AuxNs3220.auxDef_5281 fun b => y (AuxNs3220.auxDef_188 g M b) ≠ 0) ∧
        AuxNs3220.sumProdDef ζ (D (g + M)) (T (g + M)) fun b => y (AuxNs3220.auxDef_188 g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, listSumDef_13 g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := AuxNs3220.ring_hom_complex_ne_zero_lem_6
  obtain ⟨A, hA, -, aux_sym_9358⟩ := AuxNs3220.Cone.complex_computable_ne_zero_lem
  refine ⟨D, fun n => A n * (D n + 1), hD,
    Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y ζ e M₀ h_step_21241 hM z hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : auxDef_246 (Fin g) M) :
    matrixComplexDef_110 Ω (aux_sym_10426 (auxDef_8180 c)) = aux_sym_1156 M Ω c :=
    congrArg _ (by ext <;> simp [auxDef_9866, aux_sym_10426, auxDef_8180])
  have rule {κ} (aux_sym_6518 : κ ≠ 0) (L B) :
      listSumDef_13 g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ listSumDef_13 g N M ζ W L B := by
    simp only [listSumDef_13]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' aux_sym_6518, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      e.injective.eq_iff]
  refine ⟨fun ⟨Ω, κ, h, aux_sym_6518, w⟩ => ?_, fun ⟨⟨aux_sym_8905, aux_sym_2835⟩, w⟩ => ?_⟩
  · have col (r : auxDef_246 (Fin g) M) :
      aux_sym_1156 M Ω r = κ * e (W (listSumDef (N * M) g (auxDef_10726 M g (auxDef_12421 r))
        (auxDef_9068 M g (auxDef_12421 r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [aux_eq_lem_15779 h, aux_decl_655,
        show auxDef_9866 (0 : auxDef_246 (Fin g) N) = 0 by
          ext <;> simp [auxDef_9866], ← aux_eq_lem_1191 (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (aux_eq_lem_12669 r),
        ← aux_eq_lem_1191 (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (matrixComplexDef_110 Ω) (aux_eq_lem_14743 r)).trans
        (.trans (b := matrixComplexDef_110 Ω (aux_decl_185 M (auxDef_12637 (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [auxDef_850, listSumDef, complexExpDef_7] using this
    have v (r : auxDef_246 (Fin g) M) :
      matrixComplexDef_110 Ω (aux_sym_10426 (auxDef_8180 r)) = κ * e (y (AuxNs3220.auxDef_188 g M r)) := by
      rw [val, hy _ (AuxNs3220.auxDef_188 g M r).2]
      exact col r
    refine ⟨⟨fun b => (AuxNs3220.Cone.ne_zero_of_matrix_complex_lem_13 (h_step_21241.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB =>
        ?_⟩
    · have := aux_sym_9358 g M l (.trans (by decide) (h_step_21241.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, AuxNs3220.finsetSumDef_2, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e
          (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [AuxNs3220.Cone.matrixComplexDef_59, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ),
        ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left
        (Finset.prod_ne_zero_iff.2 fun _ _ => aux_sym_6518))
    · obtain ⟨l, hl⟩ := (AuxNs3220.auxDef_188 g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (AuxNs3220.auxDef_188 g N).surjective ⟨B, hB⟩
      obtain rfl : auxDef_12421 l = L := congrArg Fin.val hl
      obtain rfl : auxDef_12421 b = B := congrArg Fin.val hb
      exact (rule aux_sym_6518 _ _).1 (z ▸ (iff_of_matrix_complex_lem hM h col l b).2 (w l b))
  obtain ⟨κ, Ω, aux_sym_6518, h, v⟩ :=
    null g M aux_sym_7787 e ζ z (h_step_21241.trans hM) M₀ _ aux_sym_8905 fun l le x hx => aux_sym_2835 l le x fun P _ => hx P le_top
  exact ⟨Ω, κ, h, aux_sym_6518, fun l b => (iff_of_matrix_complex_lem (W := fun L B => κ * e (W L B)) hM h (fun r =>
    (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (AuxNs3220.auxDef_188 g M r).2)))) l b).1 (z ▸ (rule aux_sym_6518 _ _).2
      (w _ (AuxNs3220.auxDef_188 g _ l).2 _ (AuxNs3220.auxDef_188 g _ b).2))⟩

theorem AuxNs4983.aux_lem_14200 {ζ : aux_sym_7787} {g N M : ℕ} {w : auxDef_246 (Fin g) (N * M) →
    auxDef_246 (Fin g) N → aux_sym_7787}
    (h : AuxNs4983 ζ (M := M) w) (M₀ : M ≠ 0) (h_step_21241 : 8 ∣ N) (hM : N ∣ M) {e : aux_sym_7787 →+* ℂ}
      (he : e ζ = complexExpDef_7 (1 / M ^ 2)) :
    ∃ (Ω : _) (κ : ℂ), AuxNs628 Ω ∧ κ ≠ 0 ∧ ∀ l b,
      aux_sym_296 N Ω (aux_decl_185 M (auxDef_12637 l)) b = κ * e (w l b) := by
  obtain ⟨D, T, -, -, key⟩ := ring_hom_complex_iff_lem_9
  obtain ⟨e', Ω, κ, aux_sym_7719, k⟩ := h
  have inj (s : ℕ) : Function.Injective (auxDef_12421 : auxDef_246 (Fin g) s → ℕ) :=
    Fin.val_injective.comp (AuxNs3220.auxDef_188 g s).injective
  obtain ⟨W, hW⟩ :
    ∃ W : ℕ → ℕ → aux_sym_7787, ∀ l b, w l b = W (auxDef_12421 l) (auxDef_12421 b) :=
    ⟨Function.extend auxDef_12421 (fun l => Function.extend auxDef_12421 (w l) 0) 0,
      fun l b => by
      rw [(inj _).extend_apply, (inj _).extend_apply]⟩
  simp only [hW] at k ⊢
  exact (key g N M W _ ζ e M₀ h_step_21241 hM he fun _ _ =>
    rfl).2 ((key g N M W _ ζ e' M₀ h_step_21241 hM aux_sym_7719 fun _ _ => rfl).1 ⟨Ω, κ, k⟩)

end AuxNs4304

end
