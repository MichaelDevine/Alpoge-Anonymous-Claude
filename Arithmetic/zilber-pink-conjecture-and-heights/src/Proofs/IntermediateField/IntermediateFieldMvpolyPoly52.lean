import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly24
import Proofs.Polynomial.PolyMatrixRingHom5
import Proofs.Polynomial.PolyMatrixDet13
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly16
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.C

noncomputable section

def aux_sym_2485 (m : ℕ) : Set ℂ :=
  {x | complexDef_637 x ∧ x ∈ algebraicClosure ℚ ℂ ∧ (minpoly ℚ x).natDegree ≤ m}

def complexDef_255 {n : ℕ} (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  if i = k then complexDef_637 (x i) else ¬ complexDef_637 (x i) ∧ ∃ N : ℕ, complexDef_349 N (x i) (x k)

def complex_aux_6 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K) : Fin n → ℂ :=
  fun a => algebraMap K ℂ (y a)

def complexDef_432 : Prop := ∀ N : ℕ, 2 ≤ N → {x : ℂ | complexDef_349 N x x}.Finite

def ringHomComplexDef_35 : Prop :=
  ∀ (N : ℕ) (σ : ℂ →+* ℂ) (x : ℂ), complexDef_349 N x x → complexDef_349 N (σ x) (σ x)

def auxDef_13301 : Prop := ∀ N : ℕ, 2 ≤ N → ∀ x : ℂ, complexDef_349 N x x → x ∈ algebraicClosure ℚ ℂ

def aux_sym_1872 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B → ∀ m : ℕ, (aux_sym_2485 m).Finite

def polyComplexDef_21 : Prop :=
  ∀ B : ℕ, ∃ κ : ℝ, 1 ≤ κ ∧ ∀ A : ℝ, 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (aux_sym_3604 t) x → IsAlgebraic (aux_sym_3604 t) y →
          (minpoly (aux_sym_3604 t) x).natDegree ≤ m → (minpoly (aux_sym_3604 t) y).natDegree ≤ m →
            ¬ complexDef_637 x → complexDef_349 N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ)) ∧
        ∀ x : ℂ, IsAlgebraic (aux_sym_3604 t) x → (minpoly (aux_sym_3604 t) x).natDegree ≤ m → complexDef_637 x →
          ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ complexDef_349 N x x

def intermediateFieldMvpolyIdealDef_2 : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)),
    ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
      ∃ K0 : IntermediateField (aux_sym_3604 t) ℂ, FiniteDimensional (aux_sym_3604 t) K0 ∧
        ∀ σ : ℂ →ₐ[K0] ℂ, ∀ x ∈ mvpolyIdealComplexDef_50 p, (fun a => σ (x a)) ∈ mvpolyIdealComplexDef_50 p

def auxDef_11668 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → mvpolyIdealAlgHomDef_14 {i, k, i', k'} p →
          {x | x ∈ mvpolyIdealComplexDef_50 p ∧ complexDef_255 x i k ∧ complexDef_255 x i' k'}.Finite

def auxDef_11599 : Prop := aux_sym_1422.AuxNs6434

def mvpolyLinIndepAlgHomDef : Prop :=
  ∀ (k : Type) [Field k] [Algebra k ℂ] (ι : Type) (G : MvPolynomial ι ℂ),
    ∃ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → MvPolynomial ι k),
      LinearIndependent k b ∧
        G = ∑ j, MvPolynomial.C (b j) * MvPolynomial.map (algebraMap k ℂ) (Ψ j)

def mvpolyIdealComplexDef_15 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ∀ G : MvPolynomial (Fin n) ℂ, (∀ y ∈ aux_sym_2823 p, MvPolynomial.eval (complex_aux_6 y) G = 0) →
        ∀ x ∈ mvpolyIdealComplexDef_50 p, MvPolynomial.eval x G = 0

def auxDef_7658 : Prop :=
  aux_sym_1422.J.polyComplexDef_5 → aux_sym_1422.J.complexDef_616 → aux_sym_1422.G.auxDef_12186 → AuxNs335 → complexDef_432 ∧ auxDef_13301

def auxDef_12859 : Prop := complexDef_432 → aux_sym_2277 → aux_sym_1872

def auxDef_4467 : Prop :=
  aux_sym_1872 → aux_sym_6164 → aux_sym_8862 → aux_sym_4746 → aux_sym_1422.G.auxDef_12186 → aux_sym_1422.J.complexDef_616 → aux_sym_2277 → auxDef_13301 → polyComplexDef_21

def auxDef_11210 : Prop :=
  AuxNs335 → aux_sym_4746 → aux_sym_1422.G.auxDef_12186 → aux_sym_1422.J.complexDef_616 → auxDef_12337 → polyComplexDef_21 → intermediateFieldMvpolyIdealDef_2 → auxDef_11668

def auxDef_4574 : Prop := auxDef_11668 → aux_sym_1422.J.complexDef_544 → auxDef_11599

def auxDef_7572 : Prop := mvpolyLinIndepAlgHomDef → mvpolyIdealComplexDef_15

def auxDef_12024 : Prop :=
  auxDef_11668 → mvpolyIdealComplexDef_15 → aux_sym_1422.P.aux_sym_2033 → aux_sym_1422.J.polyComplexDef_5 → aux_sym_1422.J.complexDef_284 → aux_sym_1422.mvpolyIdealComplexDef_49

def auxDef_3934 : Prop :=
  complexDef_432 ∧ ringHomComplexDef_35 ∧ auxDef_13301 ∧ aux_sym_1872 ∧ polyComplexDef_21 ∧ intermediateFieldMvpolyIdealDef_2 ∧ auxDef_11668 ∧ mvpolyLinIndepAlgHomDef ∧ mvpolyIdealComplexDef_15

def auxDef_4585 : Prop :=
  auxDef_12337 → aux_sym_2277 → aux_sym_1422.G.auxDef_12186 → aux_sym_1422.J.polyComplexDef_5 → aux_sym_1422.J.complexDef_544 → aux_sym_1422.J.complexDef_616 →
    AuxNs335 → auxDef_5558 → polyLinIndepComplexDef → aux_sym_8862 → aux_sym_4746 → intermediateFieldMvpolyIdealDef_2 → aux_sym_1422.AuxNs6434

def auxDef_9458 : Prop :=
  auxDef_12337 → aux_sym_2277 → aux_sym_1422.G.auxDef_12186 → aux_sym_1422.J.polyComplexDef_5 → aux_sym_1422.J.complexDef_284 → aux_sym_1422.J.complexDef_616 → aux_sym_1422.P.aux_sym_2033 →
    AuxNs335 → auxDef_5558 → polyLinIndepComplexDef → aux_sym_8862 → aux_sym_4746 → intermediateFieldMvpolyIdealDef_2 → mvpolyLinIndepAlgHomDef → aux_sym_1422.mvpolyIdealComplexDef_49

theorem aux_eq_lem_6823 : auxDef_11599 = aux_sym_1422.AuxNs6434 := rfl

theorem aux_lem_16893 (h : aux_sym_1422.G.auxDef_12186) : ringHomComplexDef_35 := fun N σ x hx => h σ N x x hx

theorem of_complex_lem_346 {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : complexDef_255 x i k) : auxDef_12854 x i k := by
  unfold complexDef_255 at h
  unfold auxDef_12854
  split_ifs at h ⊢ with hik
  · exact h
  · exact h.2

theorem ne_of_mvpoly_ideal_lem {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (i k i' k' : Fin n) (aux_sym_8036 : s(i, k) ≠ s(i', k')) :
    {x | x ∈ mvpolyIdealComplexDef_50 p ∧ complexDef_255 x i k ∧ complexDef_255 x i' k'} ⊆
      {x | x ∈ mvpolyIdealComplexDef_50 p ∧ ∃ i k i' k' : Fin n, s(i, k) ≠ s(i', k') ∧ auxDef_12854 x i k ∧ auxDef_12854 x i' k'} :=
  fun _ ⟨hx, h1, h2⟩ => ⟨hx, i, k, i', k', aux_sym_8036, of_complex_lem_346 h1, of_complex_lem_346 h2⟩

theorem mem_of_mvpoly_ideal_lem_10 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (y : Fin n → K) (hy : y ∈ aux_sym_2823 p) : complex_aux_6 y ∈ mvpolyIdealComplexDef_50 p :=
  alg_hom_complex_mem_of_mvpoly_lem_2 p y hy

theorem aux_lem_25943 (h2 : auxDef_7658) (hB : auxDef_12859) (hL : auxDef_4467) (hC : auxDef_11210)
    (aux_sym_5944 : auxDef_4574) : auxDef_4585 := by
  intro h_step_21278 h_step_46242 aux_sym_4939 h_step_34922 h_step_56156 h_step_21902 aux_sym_9197 h_step_32387 h_step_32129 aux_sym_8179 h_step_41509 hT
  have c2 := h2 h_step_34922 h_step_21902 aux_sym_4939 aux_sym_9197
  have aux_sym_2756 := hB c2.1 h_step_46242
  have h_step_48160 := hL aux_sym_2756 (aux_lem_12182 h_step_34922 h_step_32387 h_step_32129) aux_sym_8179 h_step_41509 aux_sym_4939 h_step_21902 h_step_46242 c2.2
  exact aux_sym_5944 (hC aux_sym_9197 h_step_41509 aux_sym_4939 h_step_21902 h_step_21278 h_step_48160 hT) h_step_56156

theorem aux_lem_12301 (h2 : auxDef_7658) (hB : auxDef_12859) (hL : auxDef_4467) (hC : auxDef_11210)
    (h_step_46061 : auxDef_7572) (hA : auxDef_12024) : auxDef_9458 := by
  intro h_step_21278 h_step_46242 aux_sym_4939 h_step_34922 h_step_54476 h_step_21902 hJ2 aux_sym_9197 h_step_32387 h_step_32129 aux_sym_8179 h_step_41509 hT h_step_48837
  have c2 := h2 h_step_34922 h_step_21902 aux_sym_4939 aux_sym_9197
  have aux_sym_2756 := hB c2.1 h_step_46242
  have h_step_48160 := hL aux_sym_2756 (aux_lem_12182 h_step_34922 h_step_32387 h_step_32129) aux_sym_8179 h_step_41509 aux_sym_4939 h_step_21902 h_step_46242 c2.2
  exact hA (hC aux_sym_9197 h_step_41509 aux_sym_4939 h_step_21902 h_step_21278 h_step_48160 hT) (h_step_46061 h_step_48837) hJ2 h_step_34922 h_step_54476

end

end aux_sym_1422.C
