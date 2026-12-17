import Proofs.Derivation.DerivationMvpolyFinsetEq7
import Proofs.MvPolynomial.MvpolyFinsetCoeff14

noncomputable section

namespace aux_sym_5167.AuxNs436.AuxNs2523

open MvPolynomial aux_sym_5167.V.aux_sym_7037

abbrev AuxStruct9 (ι κ μ ν : Type) : Type := (ι × ι) ⊕ ((κ × μ) × ι) ⊕ ν

structure AuxStruct29 (ι κ μ ν F : Type) [Field F] where
  p : κ → μ → MvPolynomial ι ℤ
  e : κ → ℕ
  f : ν → MvPolynomial ι ℤ × MvPolynomial ι ℤ
  n : ν → ℕ
  y : ι → F
  b₀ : ι
  hb₀ : y b₀ ≠ 0

namespace AuxStruct29

variable {ι κ μ ν F : Type} [Field F] (D : AuxStruct29 ι κ μ ν F)

def aux_sym_373 : AuxStruct9 ι κ μ ν → MvPolynomial ι ℤ :=
  Sum.elim (fun c => X c.1) (Sum.elim (fun c => D.p c.1.1 c.1.2) fun i => (D.f i).1)

def den : AuxStruct9 ι κ μ ν → MvPolynomial ι ℤ :=
  Sum.elim (fun c => X c.2) (Sum.elim (fun c => X c.2 ^ D.e c.1.1) fun i => (D.f i).2)

def aux_sym_377 : AuxStruct9 ι κ μ ν → ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun c => D.e c.1.1) D.n)

def T : Type := {c : AuxStruct9 ι κ μ ν // aeval D.y (D.aux_sym_373 c) ≠ 0 ∧ aeval D.y (D.den c) ≠ 0}

open Classical in
instance [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] : Fintype D.T := Subtype.fintype _

def x (l : D.T) : F := aeval D.y (D.aux_sym_373 l.1) / aeval D.y (D.den l.1)

theorem aux_ne_zero_lem_23 (l : D.T) : D.x l ≠ 0 := div_ne_zero l.2.1 l.2.2

theorem aeval_eq_lem_58 (l : D.T) : D.x l * aeval D.y (D.den l.1) = aeval D.y (D.aux_sym_373 l.1) :=
  div_mul_cancel₀ _ l.2.2

def t : ι → F := (D.y D.b₀)⁻¹ • D.y

theorem aux_eq_lem_13929 : D.y D.b₀ • D.t = D.y := smul_inv_smul₀ D.hb₀ D.y

theorem aux_eq_lem_12244 (a : ι) : D.t a = D.y a / D.y D.b₀ := by
  simp [t, div_eq_inv_mul]

def aux_sym_177 (a : ι) (h : D.y a ≠ 0) : D.T := ⟨.inl (a, D.b₀), by simp [aux_sym_373, den, h, D.hb₀]⟩

theorem aux_eq_lem_14691 (a : ι) (h : D.y a ≠ 0) : D.x (D.aux_sym_177 a h) = D.t a := by
  simp [x, aux_sym_177, aux_sym_373, den, aux_eq_lem_12244]

open Classical in
def φ (a : ι) : MvPolynomial D.T ℤ := if h : D.y a ≠ 0 then X (D.aux_sym_177 a h) else 0

theorem aux_eq_zero_lem_1233 (a : ι) : D.φ a = 0 ∨ ∃ l, D.φ a = X l := by
  unfold φ
  split_ifs with h
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

theorem aeval_eq_lem_109 (a : ι) : aeval D.x (D.φ a) = D.t a := by
  unfold φ
  split_ifs with h
  · rw [aeval_X, aux_eq_lem_14691]
  · rw [map_zero, aux_eq_lem_12244, not_not.mp h, zero_div]

def aux_decl_88 [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (V : D.T → F) (a : ι) : F := aux_decl_308 D.x V (D.φ a)

def v [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (V : D.T → F) : ι → F := D.y D.b₀ • D.aux_decl_88 V

def rel (l : D.T) : MvPolynomial D.T ℤ := X l * bind₁ D.φ (D.den l.1) - bind₁ D.φ (D.aux_sym_373 l.1)

section Fin

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem aux_eq_lem_10385 (V : D.T → F) (a : ι) (h : D.y a ≠ 0) : D.aux_decl_88 V a = V (D.aux_sym_177 a h) := by
  unfold aux_decl_88 φ
  rw [dif_pos h, aux_eq_lem_12785]

theorem aux_eq_zero_lem_1248 (V : D.T → F) (a : ι) (h : D.y a = 0) : D.aux_decl_88 V a = 0 := by
  unfold aux_decl_88 φ
  rw [dif_neg (not_not.mpr h), ← C_0, aux_eq_zero_lem_226]

theorem aeval_eq_of_mvpoly_lem_99 (P : MvPolynomial ι ℤ) : aeval D.x (bind₁ D.φ P) = aeval D.t P := by
  rw [aeval_bind₁, show (fun a => aeval D.x (D.φ a)) = D.t from funext D.aeval_eq_lem_109]

theorem eq_of_mvpoly_lem_185 (V : D.T → F) (P : MvPolynomial ι ℤ) : aux_decl_308 D.x V (bind₁ D.φ P) = aux_decl_308 D.t (D.aux_decl_88 V) P := by
  rw [aeval_eq_of_mvpoly_lem_246, show (fun a => aeval D.x (D.φ a)) = D.t from funext D.aeval_eq_lem_109]
  rfl

theorem aeval_eq_of_mvpoly_lem_134 {m : ℕ} {P : MvPolynomial ι ℤ} (hP : P.IsHomogeneous m) :
    aeval D.y P = D.y D.b₀ ^ m * aeval D.t P := by
  have h := aeval_eq_lem_68 hP (D.y D.b₀) D.t
  rw [D.aux_eq_lem_13929] at h
  exact h

theorem eq_of_mvpoly_lem_28 (V : D.T → F) {m : ℕ} {P : MvPolynomial ι ℤ} (hP : P.IsHomogeneous m) :
    aux_decl_308 D.y (D.v V) P = D.y D.b₀ ^ m * aux_decl_308 D.t (D.aux_decl_88 V) P := by
  have h := eq_of_mvpoly_lem_134 hP (D.y D.b₀) D.t (D.aux_decl_88 V)
  rw [D.aux_eq_lem_13929] at h
  exact h

theorem aux_lem_515 (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j))
    (hf : ∀ i, (D.f i).1.IsHomogeneous (D.n i) ∧ (D.f i).2.IsHomogeneous (D.n i)) (c : AuxStruct9 ι κ μ ν) :
    (D.aux_sym_373 c).IsHomogeneous (D.aux_sym_377 c) ∧ (D.den c).IsHomogeneous (D.aux_sym_377 c) := by
  rcases c with ⟨a, b⟩ | ⟨⟨j, k⟩, b⟩ | i
  · exact ⟨isHomogeneous_X ℤ a, isHomogeneous_X ℤ b⟩
  · have h := (isHomogeneous_X ℤ b).pow (D.e j)
    rw [one_mul] at h
    exact ⟨hp j k, h⟩
  · exact hf i

theorem aux_lem_4600 {g : ℕ} (hg : 1 ≤ g) (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ aux_sym_388 g (D.p j k))
    (hf : ∀ i, aux_sym_388 g (D.f i).1 ∧ aux_sym_388 g (D.f i).2) (c : AuxStruct9 ι κ μ ν) (hc : D.aux_sym_373 c ≠ 0) :
    aux_sym_388 g (D.aux_sym_373 c) ∧ aux_sym_388 g (D.den c) := by
  rcases c with ⟨a, b⟩ | ⟨⟨j, k⟩, b⟩ | i
  · exact ⟨mvpoly_lem_226 a hg, mvpoly_lem_226 b hg⟩
  · refine ⟨(hp j k).2, mvpoly_lem_247 b ?_⟩
    have h := (hp j k).1.totalDegree hc
    rw [← h]
    exact (hp j k).2.1
  · exact hf i

theorem aux_ne_zero_lem_25 (l : D.T) : D.aux_sym_373 l.1 ≠ 0 := fun h => l.2.1 (by rw [h, map_zero])

theorem aux_lem_30374 {g : ℕ} (hg : 1 ≤ g) (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ aux_sym_388 g (D.p j k))
    (hf : ∀ i, aux_sym_388 g (D.f i).1 ∧ aux_sym_388 g (D.f i).2) (l : D.T) : aux_sym_388 (g + 1) (D.rel l) :=
  have h := D.aux_lem_4600 hg hp hf l.1 (D.aux_ne_zero_lem_25 l)
  of_mvpoly_lem_424 (of_mvpoly_lem_233 h.1 D.φ D.aux_eq_zero_lem_1233) (of_mvpoly_lem_233 h.2 D.φ D.aux_eq_zero_lem_1233) l

theorem aeval_lem_14 (hom : ∀ c, (D.aux_sym_373 c).IsHomogeneous (D.aux_sym_377 c) ∧ (D.den c).IsHomogeneous (D.aux_sym_377 c)) (l : D.T) :
    aeval D.x (D.rel l) = 0 := by
  obtain ⟨hN, hD⟩ := hom l.1
  unfold rel
  rw [map_sub, map_mul, aeval_X, D.aeval_eq_of_mvpoly_lem_99, D.aeval_eq_of_mvpoly_lem_99]
  have h : D.y D.b₀ ^ D.aux_sym_377 l.1 * (D.x l * aeval D.t (D.den l.1) - aeval D.t (D.aux_sym_373 l.1)) = 0 := by
    have hx := D.aeval_eq_lem_58 l
    rw [D.aeval_eq_of_mvpoly_lem_134 hD, D.aeval_eq_of_mvpoly_lem_134 hN] at hx
    linear_combination hx
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ D.hb₀)

theorem aux_decl_207 (hom : ∀ c, (D.aux_sym_373 c).IsHomogeneous (D.aux_sym_377 c) ∧ (D.den c).IsHomogeneous (D.aux_sym_377 c)) {g : ℕ}
    (V : D.T → F) (hV : auxDef_10386 g D.x V) (hrel : ∀ l, aux_sym_388 g (D.rel l)) (l : D.T) :
    V l = (aux_decl_308 D.y (D.v V) (D.aux_sym_373 l.1) * aeval D.y (D.den l.1) -
      aeval D.y (D.aux_sym_373 l.1) * aux_decl_308 D.y (D.v V) (D.den l.1)) / aeval D.y (D.den l.1) ^ 2 := by
  obtain ⟨hN, hD⟩ := hom l.1
  have h0 := hV _ (hrel l) (D.aeval_lem_14 hom l)
  unfold rel at h0
  rw [eq_of_mvpoly_lem_293, aeval_eq_of_mvpoly_lem_63, aux_eq_lem_12785, aeval_X, D.aeval_eq_of_mvpoly_lem_99, D.eq_of_mvpoly_lem_185, D.eq_of_mvpoly_lem_185] at h0
  have h1 : V l * aeval D.y (D.den l.1) + D.x l * aux_decl_308 D.y (D.v V) (D.den l.1) -
      aux_decl_308 D.y (D.v V) (D.aux_sym_373 l.1) = 0 := by
    rw [D.aeval_eq_of_mvpoly_lem_134 hD, D.eq_of_mvpoly_lem_28 V hD, D.eq_of_mvpoly_lem_28 V hN]
    linear_combination D.y D.b₀ ^ D.aux_sym_377 l.1 * h0
  rw [eq_div_iff (pow_ne_zero 2 l.2.2)]
  linear_combination aeval D.y (D.den l.1) * h1 - aux_decl_308 D.y (D.v V) (D.den l.1) * D.aeval_eq_lem_58 l

theorem eq_zero_of_mvpoly_aeval_lem_2 {g : ℕ} (V : D.T → F) (hV : auxDef_10386 g D.x V) {r : MvPolynomial ι ℤ} {m : ℕ}
    (hr : r.IsHomogeneous m) (hb : aux_sym_388 g r) (h0 : aeval D.y r = 0) : aux_decl_308 D.y (D.v V) r = 0 := by
  have h1 : aeval D.x (bind₁ D.φ r) = 0 := by
    rw [D.aeval_eq_of_mvpoly_lem_99]
    have h := D.aeval_eq_of_mvpoly_lem_134 hr
    rw [h0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ D.hb₀)
  have h2 := hV _ (of_mvpoly_lem_233 hb D.φ D.aux_eq_zero_lem_1233) h1
  rw [D.eq_of_mvpoly_lem_185] at h2
  rw [D.eq_of_mvpoly_lem_28 V hr, h2, mul_zero]

end Fin

end AuxStruct29

end aux_sym_5167.AuxNs436.AuxNs2523
