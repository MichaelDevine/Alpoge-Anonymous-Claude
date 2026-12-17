import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq5
import Proofs.MvPolynomial.MvpolyMatrixSubmodule26

namespace aux_sym_2950.T

open CategoryTheory AlgebraicGeometry Matrix AuxNs1944 AuxNs2092.K aux_sym_1701 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AuxStruct297} {e : aux_sym_4014 →+* ℂ} {B : AuxNs4256 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AuxNs372.aux_sym_3628 B (e.comp (algebraMap M aux_sym_4014))} {σ : RingAut ℂ}

theorem eq_of_matrix_lem_362 {k : Type} [CommRing k] (A : Matrix (Fin g) (Fin g) k) (u v : Fin g → k) :
    A *ᵥ u ⬝ᵥ v = u ⬝ᵥ Aᵀ *ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem sum_eq_of_matrix_complex_lem_35 {m : ℕ} {r : ℂ} (F : Matrix (Fin g) (Fin g) ℂ)
    (A A' : Fin m → Matrix (Fin g) (Fin g) ℂ)
    (h : ∀ i u v, A i *ᵥ u ⬝ᵥ F *ᵥ v = u ⬝ᵥ F *ᵥ A' i *ᵥ v)
    (h' : ∀ v, ∑ i, A' i *ᵥ A' i *ᵥ v = (2 * r) • v) {u v : Fin m → Fin g → ℂ} {μ η : Fin g → ℂ}
    (hu : r • μ = ∑ i, A i *ᵥ u i) (aux_sym_6589 : r • η = ∑ i, A' i *ᵥ v i) :
    ∑ i, (u i - A i *ᵥ μ) ⬝ᵥ F *ᵥ (v i - A' i *ᵥ η) = ∑ i, u i ⬝ᵥ F *ᵥ v i := by
  have e₁ : ∑ i, u i ⬝ᵥ F *ᵥ A' i *ᵥ η = r * μ ⬝ᵥ F *ᵥ η := by
    simp only [← h]
    rw [← sum_dotProduct, ← hu, smul_dotProduct, smul_eq_mul]
  have e₂ : ∑ i, A i *ᵥ μ ⬝ᵥ F *ᵥ v i = r * μ ⬝ᵥ F *ᵥ η := by
    simp only [h]
    rw [← dotProduct_sum, ← mulVec_sum, ← aux_sym_6589, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have e₃ : ∑ i, A i *ᵥ μ ⬝ᵥ F *ᵥ A' i *ᵥ η = 2 * r * μ ⬝ᵥ F *ᵥ η := by
    simp only [h]
    rw [← dotProduct_sum, ← mulVec_sum, h', mulVec_smul, dotProduct_smul, smul_eq_mul]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, Finset.sum_sub_distrib, e₁, e₂, e₃]
  ring

noncomputable def complexDef_194 : (Fin g → ℚ) →+ Fin g → ℂ := (Rat.castHom ℂ).toAddMonoidHom.compLeft _

def complexDef_117 : (Fin g → ℤ) →+ Fin g → ℂ := (Int.castRingHom ℂ).toAddMonoidHom.compLeft _

theorem aux_eq_lem_7781 (u : Fin g → ℚ) (i) : complexDef_194 u i = u i := rfl

theorem aux_eq_lem_15622 (u : Fin g → ℤ) (i) : complexDef_117 u i = u i := rfl

theorem eq_of_matrix_lem_822 (A : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℚ) :
    complexDef_194 (A.map (↑) *ᵥ u) = A.map (↑) *ᵥ complexDef_194 u := by
  funext i
  simp [aux_eq_lem_7781, mulVec, dotProduct]

theorem eq_of_matrix_lem_929 (A : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℤ) :
    complexDef_117 (A *ᵥ u) = A.map (↑) *ᵥ complexDef_117 u := by
  funext i
  simp [aux_eq_lem_15622, mulVec, dotProduct]

theorem card_sum_of_matrix_lem_3 (h : aux_sym_4990 Ω) {r m : ℕ} (hr : r ≠ 0) (S : Fin m → Matrix (Fin g) (Fin g) ℤ)
    (hS : ∑ i, S i * S i = (2 * r : ℤ) • 1)
    (aux_sym_1126 : ∀ i, Ω * (S i).map (↑) = (S i)ᵀ.map (↑) * Ω) (a : Fin m → aux_sym_9092 (Fin g)) (τ : aux_sym_9092 (Fin g))
    (hτ : r • τ = ∑ i, aux_sym_4713 (S i) (a i)) :
    r ^ Fintype.card (Fin g) * ∏ i, aux_sym_4578 Ω (aux_sym_152 (a i - aux_sym_4713 (S i) τ)) =
      ∑ b : aux_sym_6119 (Fin g) r, ex (aux_sym_4960 (aux_sym_9366 b) (r • τ) : ℚ) * ∏ i, aux_sym_4578 Ω (aux_sym_152 (a i + aux_sym_4713 (S i) (aux_sym_9366 b))) := by
  have := NeZero.mk hr
  have aux_sym_6612 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  let A : Fin m → Matrix (Fin g) (Fin g) ℂ := fun i => (S i).map (↑)
  have aux_sym_6738 : ∀ i, (S i)ᵀ.map (↑) = (A i)ᵀ := fun _ => rfl
  have aux_sym_10768 : ∑ i, A i * A i = (2 * r : ℂ) • 1 := by
    have := congrArg (Int.castRingHom ℂ).mapMatrix hS
    rw [map_sum, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ] at this
    simp only [map_mul] at this
    exact_mod_cast this
  have s₁ : ∀ v, ∑ i, A i *ᵥ A i *ᵥ v = (2 * r : ℂ) • v := fun v => by
    simp only [mulVec_mulVec]
    rw [← sum_mulVec, aux_sym_10768, smul_mulVec, one_mulVec]
  have s₂ : ∀ v, ∑ i, (A i)ᵀ *ᵥ (A i)ᵀ *ᵥ v = (2 * r : ℂ) • v := fun v => by
    simp only [mulVec_mulVec, ← transpose_mul]
    rw [← sum_mulVec, ← transpose_sum, aux_sym_10768, transpose_smul, transpose_one, smul_mulVec, one_mulVec]
  have s₃ : ∀ v, ∑ i, S i *ᵥ S i *ᵥ v = (2 * r : ℤ) • v := fun v => by
    simp only [mulVec_mulVec]
    rw [← sum_mulVec, hS, smul_mulVec, one_mulVec]
  have aux_sym_8686 : ∀ {u y x : Fin m → Fin g → ℂ} {μ η ξ : Fin g → ℂ}, (r : ℂ) • μ = ∑ i, A i *ᵥ u i →
      (r : ℂ) • η = ∑ i, (A i)ᵀ *ᵥ y i → (r : ℂ) • ξ = ∑ i, A i *ᵥ x i →
      ∑ i, MvpolyMatrixNs55.aux_decl_176 Ω (u i - A i *ᵥ μ) (y i - (A i)ᵀ *ᵥ η) (x i - A i *ᵥ ξ) =
        ∑ i, MvpolyMatrixNs55.aux_decl_176 Ω (u i) (y i) (x i) := fun hu hy hx => by
    have o₁ := sum_eq_of_matrix_complex_lem_35 Ω A A (fun i u v => by
      rw [eq_of_matrix_lem_362, mulVec_mulVec, mulVec_mulVec, aux_sym_1126]; rfl) s₁ hu hu
    have o := fun {u μ} hu => sum_eq_of_matrix_complex_lem_35 1 A (fun i => (A i)ᵀ) (fun i u v => by
      rw [eq_of_matrix_lem_362, one_mulVec, one_mulVec]) s₂ (u := u) (μ := μ) hu hy
    simp only [one_mulVec] at o
    simp only [MvpolyMatrixNs55.aux_decl_176, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, o₁,
      o hu, o hx]
  let x : Fin m → Fin g → ℂ := fun i => complexDef_194 (a i).1
  let y : Fin m → Fin g → ℂ := fun i => complexDef_194 (a i).2
  have hx : (r : ℂ) • complexDef_194 τ.1 = ∑ i, A i *ᵥ x i := by
    have := congrArg (fun z => complexDef_194 z.1) hτ
    simpa only [Prod.smul_fst, Prod.fst_sum, map_nsmul, map_sum, aux_sym_4713, eq_of_matrix_lem_822,
      ← Nat.cast_smul_eq_nsmul ℂ] using this
  have hy : (r : ℂ) • complexDef_194 τ.2 = ∑ i, (A i)ᵀ *ᵥ y i := by
    have := congrArg (fun z => complexDef_194 z.2) hτ
    simp only [Prod.smul_snd, Prod.snd_sum, map_nsmul, map_sum, aux_sym_4713, eq_of_matrix_lem_822,
      ← Nat.cast_smul_eq_nsmul ℂ] at this
    exact this
  let G : (Fin m → Fin g → ℂ) → ℂ := fun d => ex (∑ i, MvpolyMatrixNs55.aux_decl_176 Ω (d i + x i) (y i) (x i))
  let W : (Fin m → Fin g → ℤ) → Fin g → ℤ := fun L => ∑ i, S i *ᵥ L i
  have hW : ∀ L, complexDef_117 (W L) = ∑ i, A i *ᵥ complexDef_117 (L i) := fun L => by
    simp only [W, map_sum, eq_of_matrix_lem_929, A]
  have pt : ∀ a : Fin m → aux_sym_9092 (Fin g), HasSum (fun L : Fin m → Fin g → ℤ =>
      ex (∑ i, MvpolyMatrixNs55.aux_decl_176 Ω (complexDef_117 (L i) + complexDef_194 (a i).1) (complexDef_194 (a i).2) (complexDef_194 (a i).1)))
      (∏ i, aux_sym_4578 Ω (aux_sym_152 (a i))) := MvpolyMatrixNs55.complex_sum_lem_10 h
  have lhs : HasSum (fun L : Fin m → Fin g → ℤ =>
      G fun i => complexDef_117 (L i) - A i *ᵥ (r : ℂ)⁻¹ • complexDef_117 (W L))
      (∏ i, aux_sym_4578 Ω (aux_sym_152 (a i - aux_sym_4713 (S i) τ))) := by
    refine (pt fun i => a i - aux_sym_4713 (S i) τ).congr_fun fun L => congrArg ex ?_
    rw [← aux_sym_8686 (μ := complexDef_194 τ.1 - (r : ℂ)⁻¹ • complexDef_117 (W L)) ?_ hy hx]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Prod.fst_sub, Prod.snd_sub, map_sub, aux_sym_4713, eq_of_matrix_lem_822, mulVec_sub]
      congr 1
      simp only [x, A]
      abel
    · simp only [mulVec_add, mulVec_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, s₁, ← hx,
        ← hW, smul_sub, smul_smul]
      rw [mul_inv_cancel₀ aux_sym_6612, mul_assoc, mul_inv_cancel₀ aux_sym_6612]
      module
  let β : (Fin g → Fin r) → Fin g → ℂ := fun b j => (b j : ℕ) / r
  have rhs : ∀ b : aux_sym_6119 (Fin g) r, HasSum (fun K : Fin m → Fin g → ℤ =>
      ex (∑ j, 2 * ((W K j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ)) *
        G fun i => complexDef_117 (K i) + A i *ᵥ β b.1)
      (ex (aux_sym_4960 (aux_sym_9366 b) (r • τ) : ℚ) * ∏ i, aux_sym_4578 Ω (aux_sym_152 (a i + aux_sym_4713 (S i) (aux_sym_9366 b)))) := fun b => by
    refine ((pt fun i => a i + aux_sym_4713 (S i) (aux_sym_9366 b)).mul_left _).congr_fun fun K => ?_
    rw [← eq_of_complex_lem_376, ← eq_of_complex_lem_376]
    congr 1
    have b₁ : complexDef_194 (aux_sym_9366 b).1 = β b.1 := funext fun j => by simp [aux_eq_lem_7781, aux_sym_9366, β]
    have b₂ : complexDef_194 (aux_sym_9366 b).2 = β b.2 := funext fun j => by simp [aux_eq_lem_7781, aux_sym_9366, β]
    have c₁ : ∑ j, 2 * ((W K j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ) =
        2 * (complexDef_117 (W K) ⬝ᵥ β b.2 + r * β b.1 ⬝ᵥ β b.2) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, β, aux_eq_lem_15622]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      field_simp
    have c₂ : ((aux_sym_4960 (aux_sym_9366 b) (r • τ) : ℚ) : ℂ) =
        r * β b.1 ⬝ᵥ complexDef_194 τ.2 - r * complexDef_194 τ.1 ⬝ᵥ β b.2 := by
      rw [← b₁, ← b₂]
      simp only [aux_sym_4960, dotProduct, Finset.mul_sum, aux_eq_lem_7781, Prod.smul_fst, Prod.smul_snd,
        Pi.smul_apply]
      simp only [nsmul_eq_mul]
      push_cast
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
    have e₁ : ∑ i, x i ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = r * complexDef_194 τ.1 ⬝ᵥ β b.2 := by
      simp only [← eq_of_matrix_lem_362]
      rw [← sum_dotProduct, ← hx, smul_dotProduct, smul_eq_mul]
    have e₂ : ∑ i, A i *ᵥ β b.1 ⬝ᵥ y i = r * β b.1 ⬝ᵥ complexDef_194 τ.2 := by
      simp only [eq_of_matrix_lem_362]
      rw [← dotProduct_sum, ← hy, dotProduct_smul, smul_eq_mul]
    have e₃ : ∑ i, A i *ᵥ β b.1 ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = 2 * r * β b.1 ⬝ᵥ β b.2 := by
      simp only [eq_of_matrix_lem_362]
      rw [← dotProduct_sum, s₂, dotProduct_smul, smul_eq_mul]
    have e₄ : ∑ i, complexDef_117 (K i) ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = complexDef_117 (W K) ⬝ᵥ β b.2 := by
      simp only [← eq_of_matrix_lem_362]
      rw [← sum_dotProduct, ← hW]
    simp only [Prod.fst_add, Prod.snd_add, map_add, aux_sym_4713, eq_of_matrix_lem_822, b₁, b₂, c₁, c₂, aux_sym_6738]
    change _ = _ + ∑ i, MvpolyMatrixNs55.aux_decl_176 Ω (complexDef_117 (K i) + (x i + A i *ᵥ β b.1)) (y i + (A i)ᵀ *ᵥ β b.2)
      (x i + A i *ᵥ β b.1)
    simp only [show ∀ i, complexDef_117 (K i) + (x i + A i *ᵥ β b.1) = complexDef_117 (K i) + A i *ᵥ β b.1 + x i from
      fun i => by abel, MvpolyMatrixNs55.aux_decl_176, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    generalize (∑ i : Fin m, (_ : Fin g → ℂ) ⬝ᵥ Ω *ᵥ _) = q
    simp only [add_dotProduct, dotProduct_add, ← Finset.mul_sum, Finset.sum_add_distrib,
      e₁, e₂, e₃, e₄]
    ring
  let w : (Fin m → Fin g → ℤ) → Fin g → Fin r := fun L j =>
    ⟨((-W L j) % r).toNat, by
      have := Int.emod_lt_of_pos (-W L j) (Int.natCast_pos.2 (Nat.pos_of_ne_zero hr))
      omega⟩
  have hw : ∀ L j, ((w L j : ℕ) : ℤ) = (-W L j) % r := fun L j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hr))
  have h_step_55606 : ∀ L v j, W (fun i => L i + S i *ᵥ v) j = W L j + 2 * r * v j := fun L v j => by
    simp only [W, mulVec_add, Finset.sum_add_distrib, s₃]
    rfl
  let J : (Fin m → Fin g → ℤ) → (Fin g → Fin r) × (Fin m → Fin g → ℤ) := fun L =>
    (w L, fun i => L i + S i *ᵥ fun j => (-W L j) / r)
  have h_step_29777 : ∀ L j, W (J L).2 j + (J L).1 j = r * ((-W L j) / r) := fun L j => by
    simp only [J, hw, h_step_55606]
    linear_combination Int.emod_add_mul_ediv (-W L j) r
  have inj : Function.Injective J := fun L L' e => funext fun i => by
    have a : (fun j => (-W L j) / r) = fun j => (-W L' j) / r := funext fun j => by
      have a := h_step_29777 L j
      rw [e, h_step_29777, mul_right_inj' (Int.natCast_ne_zero.2 hr)] at a
      exact a.symm
    have := congrFun (congrArg Prod.snd e) i
    simp only [J, a] at this
    exact add_right_cancel this
  let F : (Fin g → Fin r) × (Fin m → Fin g → ℤ) → ℂ := fun t => ∑ b : Fin g → Fin r,
    ex (∑ j, 2 * ((W t.2 j + t.1 j : ℤ) : ℂ) / r * (b j : ℕ)) *
      G fun i => complexDef_117 (t.2 i) + A i *ᵥ β t.1
  have tot : HasSum F (r ^ Fintype.card (Fin g) * ∏ i, aux_sym_4578 Ω (aux_sym_152 (a i - aux_sym_4713 (S i) τ))) := by
    refine (inj.hasSum_iff fun t ht => ?_).1 ?_
    · simp only [F, ← Finset.sum_mul, MvpolyMatrixNs55.aux_decl_572 hr]
      rw [if_neg fun H => ht ?_, zero_mul]
      choose u hu using H
      have s : ∀ j, -W (fun i => t.2 i + S i *ᵥ (-u)) j = t.1 j + r * u j := fun j => by
        rw [h_step_55606, Pi.neg_apply]
        linear_combination -hu j
      have lt : ∀ j, ((t.1 j : ℕ) : ℤ) < r := fun j => Int.ofNat_lt.2 (t.1 j).2
      refine ⟨fun i => t.2 i + S i *ᵥ (-u),
        Prod.ext (funext fun j => Fin.ext (Nat.cast_injective (R := ℤ) ?_)) (funext fun i => ?_)⟩
      · refine (hw _ j).trans ?_
        rw [s, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (lt j)]
      · have : (fun j => -W (fun i => t.2 i + S i *ᵥ (-u)) j / r) = u := funext fun j => by
          rw [s, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 hr),
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (lt j), zero_add]
        simp only [J, this]
        rw [mulVec_neg, neg_add_cancel_right]
    · refine (lhs.mul_left _).congr_fun fun L => ?_
      simp only [Function.comp_apply, F, ← Finset.sum_mul, MvpolyMatrixNs55.aux_decl_572 hr]
      rw [if_pos fun j => ⟨_, h_step_29777 L j⟩]
      congr 2
      funext i
      simp only [J, map_add, eq_of_matrix_lem_929]
      rw [add_assoc, ← mulVec_add, sub_eq_add_neg, ← mulVec_neg]
      congr 2
      funext j
      have := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv (-W L j) r)
      rw [← hw] at this
      simp only [β, aux_eq_lem_15622, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast at this ⊢
      field_simp
      linear_combination this
  rw [Fintype.sum_prod_type]
  exact (tot.prod_fiberwise fun b₁ => hasSum_sum fun b₂ _ => rhs (b₁, b₂)).unique
    (hasSum_fintype _)

theorem aux_eq_lem_10326 (a : aux_sym_9092 (Fin g)) : aux_sym_4713 1 a = a := by
  simp [aux_sym_4713]

end aux_sym_2950.T
