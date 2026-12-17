import Proofs.WittVector.WittMvpolyMatrixEqZero2
import Proofs.WittVector.WittMvpolyRingHom35
import Proofs.WittVector.WittMvpolyMatrix55
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

variable {p : ℕ} [Fact p.Prime]
section h_step_9994
variable (N q d t u : ℕ) {R : Type} [CommRing R]

theorem mem_of_witt_lem (hL : wittRingHomPrimeDef_5) (i : Fin d) (a : Fin (N - 1) → WittVector p
    (aux_sym_1256.aux_sym_7932 p))
    {P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => aux_sym_10064 N q t + 1} {γ : ℝ} (hP : P ∈ submoduleDef_45 p _
        (aux_sym_1256.aux_sym_7932 p) 1 γ) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i
        a) P ∈
      submoduleDef_45 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1 γ := by
  have h := mem_of_coeff_lem_4 (fun _ : Fin N => aux_sym_10064 N q t + 1) (fun _ : AuxNs4022 N q d (aux_decl_916 N t) ×
      Fin d => aux_sym_10064 N q t + 1)
    (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i a) zero_le_one (fun l j hj => aux_sym_6919.2 fun a' ha' => by
      obtain ⟨_, hd⟩ := hL p (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_10064 N q t + 1) (Fin (N - 1)) a (fun b => (AuxNs4022.y
          b l, i)) j hj a' ha'
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem aux_eq_lem_13980 {N : ℕ} : (Fin.cases 1 (fun _ => 1) : Fin (N + 1) → ℝ) = 1 := by
  funext l
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩ <;> simp

theorem prod_mem_of_witt_matrix_lem (hL : wittRingHomPrimeDef_5) (hS : primeCoeffDef_4) (hF : wittMatrixDetDef_2)
    (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785
        : Fin d → Fin q)
    (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => aux_sym_10064
        N q t + 1) (γ : ℝ)
    (aux_sym_6395 : (σ i (B (h_step_30785 ρ₀)).det).coeff 0 ≠ 0) (h_step_6470 : P ∈ submoduleDef_85 p _ (aux_sym_1256.aux_sym_7932 p) 1 γ) (h_step_29846 : 0 ≤
        γ)
    (hγ : γ ≤ aux_decl_663 N q d t) (h_step_35442 : (W : ℝ) = γ * (p : ℝ) ^ aux_sym_10064 N q t)
    (hWs : ∀ (S : Type) [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (z : aux_sym_3628 p (Fin N) S) (x : S),
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) (fun j => WittVector.teichmuller p x *
          z j) P =
        x ^ W * ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) z P)
    (aux_sym_7077 : (aux_sym_10064 N q t + 1) * aux_decl_663 N q d t + aux_decl_672 N q d t ≤ cn ρ₀) (hsum : ∑ ρ, cn ρ = aux_sym_9509 N q d t *
        aux_decl_672 N q d t) :
    (∏ ρ, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
        (AuxNs4022.aux_sym_2 ρ, i)) ^ cn ρ) *
        aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                (AuxNs4022.aux_sym_5344, i)) ^ aux_decl_672 N q d t *
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i
            a) P -
      wittMatrixRingHomDef_5 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ₀ cn W a P ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u) (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775
          j₁ j₂ (aux_sym_10064 N q t + 1)) *
        submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (auxDef_13912 N q d t) := by
  classical
  have h_step_13241 : aux_decl_672 N q d t ≤ cn ρ₀ := by omega
  have h_step_32225 : (aux_sym_10064 N q t + 1) * W ≤ p ^ aux_sym_10064 N q t * (cn ρ₀ - aux_decl_672 N q d t) := by
    have h1 : (W : ℝ) ≤ aux_decl_663 N q d t * (p : ℝ) ^ aux_sym_10064 N q t := by
      rw [h_step_35442]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
    have h_step_48525 : W ≤ aux_decl_663 N q d t * p ^ aux_sym_10064 N q t := by exact_mod_cast h1
    have h2 : (aux_sym_10064 N q t + 1) * aux_decl_663 N q d t ≤ cn ρ₀ - aux_decl_672 N q d t := by omega
    calc (aux_sym_10064 N q t + 1) * W ≤ (aux_sym_10064 N q t + 1) * (aux_decl_663 N q d t * p ^ aux_sym_10064 N q
           t) := Nat.mul_le_mul_left _ h_step_48525
      _ = p ^ aux_sym_10064 N q t * ((aux_sym_10064 N q t + 1) * aux_decl_663 N q d t) := by ring
      _ ≤ p ^ aux_sym_10064 N q t * (cn ρ₀ - aux_decl_672 N q d t) := Nat.mul_le_mul_left _ h2
  have h_step_42629 : aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
      (AuxNs4022.aux_sym_2 ρ₀, i)) =
      X (auxDef_8644 N q d t (AuxNs4022.aux_sym_2 ρ₀, i)) ^ p ^ aux_sym_10064 N q t := aux_eq_lem_6840 _ _
  have aux_sym_4200 : p ^ aux_sym_10064 N q t * cn ρ₀ = (p ^ aux_sym_10064 N q t * (cn ρ₀ - aux_decl_672 N q d t) - (aux_sym_10064 N q t + 1) *
      W) +
      (aux_sym_10064 N q t + 1) * W + p ^ aux_sym_10064 N q t * aux_decl_672 N q d t := by
    rw [Nat.sub_add_cancel h_step_32225, ← Nat.mul_add, Nat.sub_add_cancel h_step_13241]
  have hsplit : (∏ ρ, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932
      p)
      (X (AuxNs4022.aux_sym_2 ρ, i)) ^ cn ρ) *
        aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                (AuxNs4022.aux_sym_5344, i)) ^ aux_decl_672 N q d t *
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i
            a) P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
          (aux_sym_1256.aux_sym_7932 p)
        (X (AuxNs4022.aux_sym_2 ρ, i)) ^ cn ρ) *
        X (auxDef_8644 N q d t (AuxNs4022.aux_sym_2 ρ₀, i)) ^ (p ^ aux_sym_10064 N q t * (cn ρ₀ - aux_decl_672 N q d t) - (aux_sym_10064 N q t +
            1) * W)) *
      ((aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
          (AuxNs4022.aux_sym_2 ρ₀, i)) *
        aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                (AuxNs4022.aux_sym_5344, i))) ^ aux_decl_672 N q d t *
      (X (auxDef_8644 N q d t (AuxNs4022.aux_sym_2 ρ₀, i)) ^ ((aux_sym_10064 N q t + 1) * W) *
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i
            a) P)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ₀), mul_pow, h_step_42629, ← pow_mul, ←
        pow_mul, aux_sym_4200,
      pow_add, pow_add]
    ring
  have hchain := of_witt_matrix_lem_6 N q d t hF σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ₀ aux_sym_6395 a P W hWs
  have h_step_52439 := aux_mem_lem_1538 hS (mem_of_witt_matrix_lem_11 hL (auxDef_11288 p N q d σ B i (h_step_30785 ρ₀)) h_step_6470)
  have h_step_20840 : ((aux_sym_10064 N q t : ℝ) + 1) * γ ≤ aux_decl_965 N q d t u := by
    have h1 : (((aux_sym_10064 N q t + 1) * aux_decl_663 N q d t : ℕ) : ℝ) ≤ aux_decl_965 N q d t u := by
        exact_mod_cast aux_le_lem_5751 N q d t u
    push_cast at h1
    nlinarith
  have h_step_54353 : ∀ j, ∀ l < aux_sym_10064 N q t + 1, (wittRingHomSumDef_4 p N q d t i ρ₀ a j).coeff l ∈
      submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (1 * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (aux_sym_10064 N q t + 1))) := by
    intro j l hl
    have h := coeff_lt_of_witt_lem_2 N q d t hL i ρ₀ a 1 1 (fun _ => 1) rfl (fun _ _ => rfl) j l hl
    rwa [aux_eq_lem_13980] at h
  have hE : ∀ j, ∀ l < aux_sym_10064 N q t + 1, (wittRingHomSumDef_3 p N q d t i ρ₀ a j).coeff l ∈
      submoduleDef_85 p _ (aux_sym_1256.aux_sym_7932 p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (aux_sym_10064 N q t + 1)) := by
    intro j l hl
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp only [wittRingHomSumDef_3, Fin.cases_zero, WittVector.zero_coeff]
      exact Submodule.zero_mem _
    · simp only [wittRingHomSumDef_3, Fin.cases_succ]
      exact aux_iff_lem_956.2 fun a' ha' =>
        (hL p (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_10064 N q t + 1) (Fin (N - 1)) (fun b => -a b)
          (fun b => ((.inl (ρ₀, k, b) : auxDef_11688 N q d (aux_decl_916 N t)), i)) l hl a' ha').2
  have h_step_19844 : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin (N + 1) => aux_sym_10064 N q t + 1)
      (wittRingHomSumDef_4 p N q d t i ρ₀ a + wittMatrixRingHomDef_10 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ₀ a)
        (wittMatrixRingHomDef_15 p N q d t σ B i (h_step_30785 ρ₀) P) - auxDef_13657 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ₀ a P ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u) (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775
          j₁ j₂ (aux_sym_10064 N q t + 1)) *
        submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (1 * (((aux_sym_10064 N q t : ℝ) + 1) * γ)) :=
    sum_lt_of_witt_coeff_lem (wittMatrixRingHomDef_15 p N q d t σ B i (h_step_30785 ρ₀) P) h_step_52439 h_step_20840 zero_le_one
      (wittRingHomSumDef_4 p N q d t i ρ₀ a) (wittMatrixRingHomDef_10 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ₀ a)
      (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)) (wittRingHomSumDef_3 p N q d t i ρ₀
          a) h_step_54353 hE (fun _ => rfl)
  have aux_sym_8526 : (∏ ρ, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
      (X (AuxNs4022.aux_sym_2 ρ, i)) ^ cn ρ) *
        aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                (AuxNs4022.aux_sym_5344, i)) ^ aux_decl_672 N q d t *
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i
            a) P -
      wittMatrixRingHomDef_5 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ₀ cn W a P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
          (aux_sym_1256.aux_sym_7932 p)
        (X (AuxNs4022.aux_sym_2 ρ, i)) ^ cn ρ) *
        X (auxDef_8644 N q d t (AuxNs4022.aux_sym_2 ρ₀, i)) ^ (p ^ aux_sym_10064 N q t * (cn ρ₀ - aux_decl_672 N q d t) - (aux_sym_10064 N q t +
            1) * W)) *
      ((((aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
          (AuxNs4022.aux_sym_2 ρ₀, i)) *
        aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                (AuxNs4022.aux_sym_5344, i))) ^ aux_decl_672 N q d t -
        aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                (AuxNs4022.n' ρ₀, i)) ^
          aux_decl_672 N q d t)) *
      (X (auxDef_8644 N q d t (AuxNs4022.aux_sym_2 ρ₀, i)) ^ ((aux_sym_10064 N q t + 1) * W) *
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i
            a) P)) +
      (((∏ ρ ∈ Finset.univ.erase ρ₀, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
          1) (aux_sym_1256.aux_sym_7932 p)
        (X (AuxNs4022.aux_sym_2 ρ, i)) ^ cn ρ) *
        X (auxDef_8644 N q d t (AuxNs4022.aux_sym_2 ρ₀, i)) ^ (p ^ aux_sym_10064 N q t * (cn ρ₀ - aux_decl_672 N q d t) - (aux_sym_10064 N q t +
            1) * W)) *
        aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                (AuxNs4022.n' ρ₀, i)) ^
          aux_decl_672 N q d t) *
      (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin (N + 1) => aux_sym_10064 N q t + 1)
        (wittRingHomSumDef_4 p N q d t i ρ₀ a + wittMatrixRingHomDef_10 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ₀ a)
          (wittMatrixRingHomDef_15 p N q d t σ B i (h_step_30785 ρ₀) P) - auxDef_13657 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ₀ a P)
              := by
    rw [hsplit, wittMatrixRingHomDef_5, ← hchain]
    ring
  rw [aux_sym_8526]
  have aux_sym_6640 := aux_eq_lem_8450 h_step_35442 h_step_13241 h_step_32225
  have aux_sym_7519 : (∏ ρ ∈ Finset.univ.erase ρ₀, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q
      t + 1)
      (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_sym_2 ρ, i)) ^ cn ρ) *
      X (auxDef_8644 N q d t (AuxNs4022.aux_sym_2 ρ₀, i)) ^ (p ^ aux_sym_10064 N q t * (cn ρ₀ - aux_decl_672 N q d t) - (aux_sym_10064 N q t + 1)
          * W) ∈
      submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (((aux_sym_9509 N q d t * aux_decl_672 N q d t : ℕ) : ℝ) - aux_decl_672 N q d t - ((aux_sym_10064 N q
              t : ℝ) + 1) * γ) := by
    have h1 := sum_prod_mem_of_finset_lem_13 (K := aux_sym_1256.aux_sym_7932 p) 1 (Finset.univ.erase ρ₀)
      (fun ρ => aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
          (AuxNs4022.aux_sym_2 ρ, i)))
      cn (fun _ => 1) (fun ρ _ => aux_mem_lem_1273 (aux_sym_10064 N q t) 1 _)
    have h2 := aux_mem_lem_1803 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ι := AuxNs4022 N q d (aux_decl_916 N t) × Fin
        d) (aux_sym_10064 N q t) 1 (AuxNs4022.aux_sym_2 ρ₀, i)
      (p ^ aux_sym_10064 N q t * (cn ρ₀ - aux_decl_672 N q d t) - (aux_sym_10064 N q t + 1) * W)
    refine aux_mem_lem_1927 (le_of_eq ?_) (aux_sym_3570 h1 h2)
    have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) = ((aux_sym_9509 N q d t * aux_decl_672 N q d t : ℕ) :
        ℝ) - cn ρ₀ := by
      have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
      rw [hsum] at this
      have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ = ((aux_sym_9509 N q d t * aux_decl_672 N q d t
          : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have e1 : ((p ^ aux_sym_10064 N q t * (cn ρ₀ - aux_decl_672 N q d t) - (aux_sym_10064 N q t + 1) * W : ℕ) : ℝ) *
        ((1 : AuxNs4022 N q d (aux_decl_916 N t) × Fin d → ℝ) (AuxNs4022.aux_sym_2 ρ₀, i) / (p : ℝ) ^ aux_sym_10064 N q t) =
        (cn ρ₀ : ℝ) - aux_decl_672 N q d t - ((aux_sym_10064 N q t : ℝ) + 1) * γ := by
      rw [Pi.one_apply, mul_one_div, aux_sym_6640]
    rw [e1]
    simp only [mul_one, hs]
    try push_cast
    try ring
  have h_step_26664 := aux_le_lem_1193 N q d t
  have h_step_48347 : (aux_decl_672 N q d t : ℝ) * (aux_sym_9509 N q d t + 1) + aux_decl_663 N q d t + 1 ≤ auxDef_13912 N q d t := by
      exact_mod_cast h_step_26664
  have aux_sym_9572 : (1 : ℝ) ≤ aux_decl_672 N q d t := by
    have := aux_le_lem_2141 N q d t
    have h4 : 1 ≤ aux_decl_672 N q d t := by omega
    exact_mod_cast h4
  have h_step_25955 : ((aux_sym_9509 N q d t * aux_decl_672 N q d t : ℕ) : ℝ) = (aux_sym_9509 N q d t : ℝ) * aux_decl_672 N q d t := by
      push_cast; ring
  refine add_mem ?_ ?_
  · have hx : aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
      (AuxNs4022.aux_sym_2 ρ₀, i)) *
        aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                (AuxNs4022.aux_sym_5344, i)) ∈
        submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 2 := by
      have h := aux_sym_3570 (aux_mem_lem_1273 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ι := AuxNs4022 N q d
          (aux_decl_916 N t) × Fin d) (aux_sym_10064 N q t) 1 (AuxNs4022.aux_sym_2 ρ₀, i))
        (aux_mem_lem_1273 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ι := AuxNs4022 N q d (aux_decl_916 N t) × Fin d)
            (aux_sym_10064 N q t) 1 (AuxNs4022.aux_sym_5344, i))
      refine aux_mem_lem_1927 (le_of_eq ?_) h
      simp only [Pi.one_apply]; norm_num
    have hy : aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
        (AuxNs4022.n' ρ₀, i)) ∈
        submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 2 :=
      aux_mem_lem_1927 (by simp only [Pi.one_apply]; norm_num) (aux_mem_lem_1273 (p := p) (K :=
          aux_sym_1256.aux_sym_7932 p) (ι := AuxNs4022 N q d (aux_decl_916 N t) × Fin d) (aux_sym_10064 N q t) 1 _)
    have h_step_42058 : X (auxDef_8644 N q d t (AuxNs4022.aux_sym_2 ρ₀, i)) ^ ((aux_sym_10064 N q t + 1) * W) *
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i
            a) P ∈
        submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (((aux_sym_10064 N q t : ℝ) + 1) * γ + γ) := by
      refine aux_mem_lem_1927 (le_of_eq ?_) (aux_sym_3570 (aux_mem_lem_1803 (p := p) (K := aux_sym_1256.aux_sym_7932
          p) (ι := AuxNs4022 N q d (aux_decl_916 N t) × Fin d) (aux_sym_10064 N q t) 1
        (AuxNs4022.aux_sym_2 ρ₀, i) ((aux_sym_10064 N q t + 1) * W)) (mem_of_witt_lem N q d t hL i a
            (aux_mem_lem_2085 h_step_6470)))
      have hp : (p : ℝ) ^ aux_sym_10064 N q t ≠ 0 := pow_ne_zero _ (by
          exact_mod_cast (Fact.out : p.Prime).ne_zero)
      rw [Pi.one_apply, Nat.cast_mul, h_step_35442]
      push_cast
      field_simp
    have hrel : aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
        (AuxNs4022.aux_sym_2 ρ₀, i)) *
        aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                (AuxNs4022.aux_sym_5344, i)) -
        aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                (AuxNs4022.n' ρ₀, i)) ∈
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
          (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)) := by
      rw [← neg_sub]
      exact neg_mem (mem_of_witt_matrix_lem N q d t u σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ₀)
    have h := mem_of_submodule_lem_28 (mem_of_submodule_lem_124 (by norm_num) hx hy h_step_42058 hrel (aux_decl_672 N q d
        t)) aux_sym_7519
    refine mem_of_submodule_lem_27 ?_ h
    nlinarith [h_step_25955, h_step_48347, hγ, aux_sym_9572]
  · have h_step_53247 := aux_mem_lem_1507 (aux_mem_lem_1273 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ι := AuxNs4022 N q d
      (aux_decl_916 N t) × Fin d) (aux_sym_10064 N q t) 1 (AuxNs4022.n' ρ₀, i)) (aux_decl_672 N q d t)
    have h := mem_of_submodule_lem_28 h_step_19844 (aux_sym_3570 aux_sym_7519 h_step_53247)
    refine mem_of_submodule_lem_27 ?_ h
    simp only [Pi.one_apply, mul_one, one_mul]
    nlinarith [h_step_25955, h_step_48347, hγ, aux_sym_9572]
end h_step_9994

section main

theorem sum_mem_lem_2 {m N : ℕ} {P' : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => m + 1} {D L S0 w : ℝ}
    (c : Fin N → ℝ) (hP' : P' ∈ submoduleDef_85 p _ (aux_sym_1256.aux_sym_7932 p) 1 D)
    (hfr : ∀ k, P' ∈ submoduleDef_52 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_5845 {k}) L) (hD : D ≤ N * L + S0) (hc1 : ∀ k, c k
        ≤ 1) :
    P' ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (fun k => w + c k) (w * D + (L * ∑ k, c k + S0)) := by
  refine aux_sym_6919.2 fun b hb => ?_
  have hd : ∀ k, L ≤ aux_sym_377 p (aux_sym_5845 {k}) b := fun k => aux_iff_lem_1923.1 (hfr k) b hb
  have h_step_31696 : ∑ k, aux_sym_377 p (aux_sym_5845 {k}) b = D := by
    rw [← aux_iff_lem_956.1 hP' b hb, sum_eq_lem_75 1 b]
    simp
  rw [sum_eq_lem_75]
  have hk : ∀ k, (w + c k) * aux_sym_377 p (aux_sym_5845 {k}) b ≤ w * aux_sym_377 p (aux_sym_5845 {k}) b + (c k * L + (aux_sym_377 p (aux_sym_5845
      {k}) b - L)) :=
    fun k => by nlinarith [hd k, hc1 k]
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h_step_31696, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib,
    h_step_31696, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

theorem aux_lem_24973 (hL : wittRingHomPrimeDef_5) (hS : primeCoeffDef_4) (hR : wittRingHomPrimeDef_6) (hT :
    wittPrimeDef)
    (hF : wittMatrixDetDef_2) : wittMatrixDetDef_11 := by
  intro N q d t u hN hd p _ hpk R _ σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ aux_sym_6395 c h' hc hh' i a P γ hP hγ hfr
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
    rw [hP0, wittDef_20, map_zero, mul_zero, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨W, h_step_35442, hWs⟩ := hT p (aux_sym_1256.aux_sym_7932 p) N (aux_sym_10064 N q t) P γ hP
  have h_step_35442 := h_step_35442 hP0
  have h_step_29846 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.1 hP0)
    rw [← aux_iff_lem_956.1 hP b hb]
    exact aux_le_lem_931 (fun _ => zero_le_one) b
  have h_step_45713 : ∀ f : Fin (aux_sym_9509 N q d t * aux_decl_672 N q d t) → Fin d,
      ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card = aux_sym_9509 N q d t * aux_decl_672 N q d t := fun f => by
    rw [← Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_univ (f k))]
    simp
  have h_step_26346 : ∀ f : Fin (aux_sym_9509 N q d t * aux_decl_672 N q d t) → Fin d, ∃ ρ,
      (aux_sym_10064 N q t + 1) * aux_decl_663 N q d t + aux_decl_672 N q d t ≤ (Finset.univ.filter fun k => f k =
          ρ).card := by
    intro f
    by_contra hcon
    push_neg at hcon
    have h1 : ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card <
        ∑ h_step_34143 : Fin d, ((aux_sym_10064 N q t + 1) * aux_decl_663 N q d t + aux_decl_672 N q d t) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun ρ _ => hcon ρ
    rw [h_step_45713 f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        aux_eq_lem_524] at h1
    exact lt_irrefl _ h1
  choose ρ₀ h_step_8417 using h_step_26346
  have he1 := aux_le_lem_8915 N q t hd
  have heR : (0 : ℝ) < aux_sym_9509 N q d t := by exact_mod_cast he1
  have aux_sym_2708 : (4 : ℝ) + 4 * d * N ≤ aux_decl_672 N q d t := by exact_mod_cast aux_le_lem_2141 N q d t
  have h_step_26664 := aux_le_lem_1193 N q d t
  have h_step_48347 : (aux_decl_672 N q d t : ℝ) * (aux_sym_9509 N q d t + 1) + aux_decl_663 N q d t + 1 ≤ auxDef_13912 N q d t := by
      exact_mod_cast h_step_26664
  have h_step_44239 : γ ≤ aux_decl_663 N q d t := hγ
  have h_step_41737 : (aux_decl_663 N q d t : ℝ) = N * (aux_sym_9521 N q t + aux_decl_901 N q) * aux_decl_672 N q d t := by
    unfold aux_decl_663; push_cast; ring
  refine ⟨∑ f, wittMatrixRingHomDef_5 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i (ρ₀ f)
    (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun f _ => ?_
    have aux_sym_8976 := mem_of_witt_matrix_lem_9 N q d t hL hR σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i (ρ₀ f) a P 1 1 (fun _ => 1) 2 1 1
      (((aux_sym_10064 N q t : ℝ) + 1) * γ) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => by norm_num) (by
          norm_num)
      (by norm_num) (fun l => by rw [aux_eq_lem_13980]; simp) (by norm_num)
      (by
          rw [aux_eq_lem_13980]; exact aux_mem_lem_2085 (aux_mem_lem_1538 hS (mem_of_witt_matrix_lem_11 hL _
              hP)))
    have h := mem_of_witt_matrix_lem_7 N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i (ρ₀ f) _ W a P 1 1 1 _ (fun _ =>
        rfl) rfl aux_sym_8976 (h_step_45713 f)
    refine aux_mem_lem_1927 ?_ h
    have h_step_13241 : aux_decl_672 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by
        have := h_step_8417 f; omega
    have h_step_32225 : (aux_sym_10064 N q t + 1) * W ≤ p ^ aux_sym_10064 N q t * ((Finset.univ.filter fun k => f k = ρ₀
        f).card - aux_decl_672 N q d t) := by
      have h1 : (W : ℝ) ≤ aux_decl_663 N q d t * (p : ℝ) ^ aux_sym_10064 N q t := by
        rw [h_step_35442]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h_step_48525 : W ≤ aux_decl_663 N q d t * p ^ aux_sym_10064 N q t := by exact_mod_cast h1
      have h2 : (aux_sym_10064 N q t + 1) * aux_decl_663 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀
          f).card - aux_decl_672 N q d t := by
        have := h_step_8417 f; omega
      calc (aux_sym_10064 N q t + 1) * W ≤ (aux_sym_10064 N q t + 1) * (aux_decl_663 N q d t * p ^ aux_sym_10064 N q
             t) := Nat.mul_le_mul_left _ h_step_48525
        _ = p ^ aux_sym_10064 N q t * ((aux_sym_10064 N q t + 1) * aux_decl_663 N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have aux_sym_6640 := aux_eq_lem_8450 h_step_35442 h_step_13241 h_step_32225
    have e1 : ((p ^ aux_sym_10064 N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - aux_decl_672 N q d t) -
        (aux_sym_10064 N q t + 1) * W : ℕ) : ℝ) *
        (1 / (p : ℝ) ^ aux_sym_10064 N q t) = ((Finset.univ.filter fun k => f k = ρ₀ f).card :
            ℝ) - aux_decl_672 N q d t -
          ((aux_sym_10064 N q t : ℝ) + 1) * γ := by rw [mul_one_div, aux_sym_6640]
    rw [e1]
    push_cast
    nlinarith [h_step_48347, h_step_44239, h_step_29846]
  · refine Submodule.sum_mem _ fun f _ => ?_
    set A : ℝ := ((aux_sym_5748 N q d t : ℕ) : ℝ) with hA
    set t0 : ℝ := 1 / (2 * (aux_sym_9509 N q d t : ℝ)) with aux_sym_9449
    have hA1 : (1 : ℝ) ≤ A := by
      have h : 1 ≤ aux_sym_5748 N q d t := by unfold aux_sym_5748; omega
      rw [hA]; exact_mod_cast h
    have h_step_11135 : t0 * aux_sym_9509 N q d t = 1 / 2 := by rw [aux_sym_9449]; field_simp
    have h_step_30837 : 0 < t0 := by rw [aux_sym_9449]; positivity
    set h_step_36986 : ℝ := ((aux_sym_10064 N q t : ℝ) + 1) * (2 * A + t0) * γ +
      ((aux_sym_9521 N q t : ℝ) * aux_decl_672 N q d t * ∑ k, c (ρ₀ f) k + N * aux_decl_901 N q * aux_decl_672 N q d t) with h_step_50631
    have hP' := mem_of_witt_matrix_lem_11 hL (auxDef_11288 p N q d σ B i (h_step_30785 (ρ₀ f))) hP
    have h_step_37359 : wittMatrixRingHomDef_15 p N q d t σ B i (h_step_30785 (ρ₀ f)) P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p)
        (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) h_step_36986 := by
      refine aux_mem_lem_2252 hS _ ?_
      have hw : (fun k : Fin N => (aux_sym_10064 N q t : ℝ) * (Fin.cases (2 * A + t0) (fun k => 2 * A + c
          (ρ₀ f) k + t0) :
          Fin (N + 1) → ℝ) 0 + (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N
              + 1) → ℝ) k.succ) =
          fun k => ((aux_sym_10064 N q t : ℝ) + 1) * (2 * A + t0) + c (ρ₀ f) k := by
        funext k; simp only [Fin.cases_zero, Fin.cases_succ]; ring
      rw [hw]
      have h := sum_mem_lem_2 (w := ((aux_sym_10064 N q t : ℝ) + 1) * (2 * A + t0)) (c (ρ₀ f)) hP'
        (L := (aux_sym_9521 N q t : ℝ) * aux_decl_672 N q d t) (S0 := N * aux_decl_901 N q * aux_decl_672 N q d t)
        (fun k => by have := hfr (h_step_30785 (ρ₀ f)) k; push_cast at this; exact this)
        (by rw [h_step_41737] at h_step_44239; nlinarith) (fun k => (hc (ρ₀ f) k).2)
      refine aux_mem_lem_1927 (le_of_eq ?_) h
      rw [h_step_50631]
      try ring
    have aux_sym_8976 := mem_of_witt_matrix_lem_9 N q d t hL hR σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i (ρ₀ f) a P
      (fun x => sumDef_52 N q d t c h' x.1) (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) (2 * A + t0
          + 2) 2
      (2 * A + t0 - 2 * d * N) h_step_36986 rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k => by linarith [(hc (ρ₀ f) k).2]) (le_refl _) (by linarith)
      (fun l => by
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
        · simp only [Fin.cases_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α :=
            ℝ) N]
        · simp only [Fin.cases_succ]; linarith [(hc (ρ₀ f) k).1])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]) h_step_37359
    have h := mem_of_witt_matrix_lem_7 N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i (ρ₀ f) _ W a P (fun x => sumDef_52 N q d
        t c h' x.1)
      (2 * A + t0) (3 * A - ((aux_sym_9521 N q t : ℝ) * ∑ k, c (ρ₀ f) k + N * aux_decl_901 N q) + t0) _ (fun _ =>
          rfl) rfl aux_sym_8976 (h_step_45713 f)
    refine aux_mem_lem_1927 ?_ h
    rw [aux_eq_lem_5210 N q t u hd h']
    have h_step_13241 : aux_decl_672 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by
        have := h_step_8417 f; omega
    have h_step_32225 : (aux_sym_10064 N q t + 1) * W ≤ p ^ aux_sym_10064 N q t * ((Finset.univ.filter fun k => f k = ρ₀
        f).card - aux_decl_672 N q d t) := by
      have h1 : (W : ℝ) ≤ aux_decl_663 N q d t * (p : ℝ) ^ aux_sym_10064 N q t := by
        rw [h_step_35442]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h_step_48525 : W ≤ aux_decl_663 N q d t * p ^ aux_sym_10064 N q t := by exact_mod_cast h1
      have h2 : (aux_sym_10064 N q t + 1) * aux_decl_663 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀
          f).card - aux_decl_672 N q d t := by
        have := h_step_8417 f; omega
      calc (aux_sym_10064 N q t + 1) * W ≤ (aux_sym_10064 N q t + 1) * (aux_decl_663 N q d t * p ^ aux_sym_10064 N q
             t) := Nat.mul_le_mul_left _ h_step_48525
        _ = p ^ aux_sym_10064 N q t * ((aux_sym_10064 N q t + 1) * aux_decl_663 N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have aux_sym_6640 := aux_eq_lem_8450 h_step_35442 h_step_13241 h_step_32225
    have e1 : ((p ^ aux_sym_10064 N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - aux_decl_672 N q d t) -
        (aux_sym_10064 N q t + 1) * W : ℕ) : ℝ) *
        ((2 * A + t0) / (p : ℝ) ^ aux_sym_10064 N q t) = (((Finset.univ.filter fun k => f k = ρ₀ f).card :
            ℝ) - aux_decl_672 N q d t -
          ((aux_sym_10064 N q t : ℝ) + 1) * γ) * (2 * A + t0) := by rw [← aux_sym_6640]; ring
    rw [e1, h_step_50631, ← hA]
    push_cast
    have h_step_25955 : (aux_sym_9509 N q d t : ℝ) * aux_decl_672 N q d t * t0 = aux_decl_672 N q d t / 2 := by
      rw [mul_comm (aux_sym_9509 N q d t : ℝ), mul_assoc, mul_comm (aux_sym_9509 N q d t : ℝ) t0, h_step_11135]; ring
    linarith [h_step_25955, aux_sym_2708]
  · have aux_sym_5944 : (∑ ρ, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
        (X (AuxNs4022.aux_sym_2 ρ, i))) ^ (aux_sym_9509 N q d t * aux_decl_672 N q d t) =
        ∑ f : Fin (aux_sym_9509 N q d t * aux_decl_672 N q d t) → Fin d, ∏ ρ, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) ×
            Fin d => aux_sym_10064 N q t + 1)
          (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_sym_2 ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card := by
      rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_fiberwise Finset.univ f]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]
    have aux_sym_8526 : wittDef_20 p N q d t (aux_sym_10064 N q t + 1) i a P - ∑ f, wittMatrixRingHomDef_5 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂
        i (ρ₀ f)
        (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P =
        (aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
            (AuxNs4022.aux_sym_18, i)) ^ aux_decl_672 N q d t -
          ((∑ ρ, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
              (X (AuxNs4022.aux_sym_2 ρ, i))) ^
            aux_sym_9509 N q d t * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
                    1) (aux_sym_1256.aux_sym_7932 p)
              (X (AuxNs4022.aux_sym_5344, i))) ^ aux_decl_672 N q d t) *
          ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1)
              i a) P +
        ∑ f : Fin (aux_sym_9509 N q d t * aux_decl_672 N q d t) → Fin d,
          ((∏ ρ, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
            (X (AuxNs4022.aux_sym_2 ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card) *
            aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                    (AuxNs4022.aux_sym_5344, i)) ^
              aux_decl_672 N q d t *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t +
                1) i a) P -
          wittMatrixRingHomDef_5 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i (ρ₀ f) (fun ρ => (Finset.univ.filter fun k =>
              f k = ρ).card) W a P) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← aux_sym_5944, wittDef_20, mul_pow, ← pow_mul]
      ring
    rw [aux_sym_8526]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => prod_mem_of_witt_matrix_lem N q d t u hL hS hF σ B h_step_30785 M
        M₀ aux_sym_4775 j₁ j₂ i
      (ρ₀ f) _ W a P γ (aux_sym_6395 i (h_step_30785 (ρ₀ f))) hP h_step_29846 hγ h_step_35442 hWs (h_step_8417 f) (h_step_45713 f))
    have hx : aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
        (AuxNs4022.aux_sym_18, i)) ∈
        submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 ((aux_sym_9509 N q d t : ℝ) + 1) :=
      aux_mem_lem_1927 (by simp only [Pi.one_apply]; linarith) (aux_mem_lem_1273 (p := p) (K :=
          aux_sym_1256.aux_sym_7932 p) (ι := AuxNs4022 N q d (aux_decl_916 N t) × Fin d) (aux_sym_10064 N q t) 1 _)
    have hs : ∑ ρ, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932
        p) (X (AuxNs4022.aux_sym_2 ρ, i)) ∈
        submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 1 := Submodule.sum_mem _ fun ρ _ =>
      aux_mem_lem_1927 (by simp only [Pi.one_apply]; rfl) (aux_mem_lem_1273 (p := p) (K :=
          aux_sym_1256.aux_sym_7932 p) (ι := AuxNs4022 N q d (aux_decl_916 N t) × Fin d) (aux_sym_10064 N q t) 1 _)
    have hy : (∑ ρ, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
        (X (AuxNs4022.aux_sym_2 ρ, i))) ^ aux_sym_9509 N q d t *
          aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                  (AuxNs4022.aux_sym_5344, i)) ∈
        submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 ((aux_sym_9509 N q d t : ℝ) + 1) :=
      aux_mem_lem_1927 (by simp only [Pi.one_apply, mul_one]; rfl)
        (aux_sym_3570 (aux_mem_lem_1507 hs (aux_sym_9509 N q d t)) (aux_mem_lem_1273 (p := p) (K := aux_sym_1256.aux_sym_7932 p)
            (ι := AuxNs4022 N q d (aux_decl_916 N t) × Fin d) (aux_sym_10064 N q t) 1 (AuxNs4022.aux_sym_5344, i)))
    have h := mem_of_submodule_lem_124 (by positivity) hx hy (mem_of_witt_lem N q d t hL i a
        (aux_mem_lem_2085 hP))
      (sum_mem_of_witt_matrix_lem N q d t u σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i) (aux_decl_672 N q d t)
    refine mem_of_submodule_lem_27 ?_ h
    nlinarith [h_step_48347, h_step_44239, h_step_29846]
end main

theorem aux_lem_26957 : wittMatrixDetDef_11 :=
  aux_lem_24973 aux_lem_29250 aux_lem_19931 aux_lem_13230 aux_lem_27926
      aux_lem_6002


end aux_sym_4781.AuxNs4098
