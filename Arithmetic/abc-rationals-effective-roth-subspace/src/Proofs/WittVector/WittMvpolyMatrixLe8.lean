import Proofs.WittVector.WittMvpolyMatrixMem19
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167 AuxNs5226

theorem aux_le_lem_9536 {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * auxDef_13912 N q d t ≤ aux_decl_965 N q d t u ∧
    d * (aux_decl_672 N q d t + auxDef_13912 N q d t) ≤ aux_decl_965 N q d t u ∧
    d * (aux_decl_672 N q d t + aux_decl_663 N q d t + auxDef_13912 N q d t) + d * auxDef_3018 N (aux_sym_10064 N q t) (aux_decl_663 N q d
        t) +
      d * aux_decl_701 N q d t ≤ auxDef_2492 N q d t u ∧
    d * ((N + 1) * aux_decl_701 N q d t) + d * (aux_decl_672 N q d t + aux_decl_701 N q d t) ≤ auxDef_2492 N q d t u ∧
    aux_decl_701 N q d t ≤ aux_decl_965 N q d t u ∧ aux_decl_916 N t ≤ aux_decl_965 N q d t u ∧ 1 ≤ aux_decl_965 N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + aux_sym_10064 N q t + aux_decl_916 N t + aux_sym_5748 N q d t + aux_decl_672 N q d t +
      aux_sym_9509 N q d t + aux_decl_847 N q t +
    aux_decl_663 N q d t + aux_decl_701 N q d t + aux_decl_753 N q d t u + aux_decl_731 N q d t u (d + 1) + aux_decl_1010 N q d t u (d +
        1) +
    aux_sym_10538 N q d t + aux_decl_917 N q t + 10 := ⟨_, rfl⟩
  have hk : aux_decl_965 N q d t u = S ^ 8 := by rw [hS]; rfl
  have h_step_3248 : auxDef_2492 N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have h_step_36010 : 10 ≤ S := by omega
  have h_step_44574 : N ≤ S := by omega
  have h_step_17771 : d ≤ S := by omega
  have hTS : aux_decl_672 N q d t ≤ S := by omega
  have h_step_48966 : aux_decl_663 N q d t ≤ S := by omega
  have h_step_41720 : aux_decl_701 N q d t ≤ S := by omega
  have h_step_19773 : aux_sym_10064 N q t ≤ S := by omega
  have hrS : aux_decl_916 N t ≤ S := by omega
  have hA1 : 1 ≤ aux_sym_5748 N q d t := by unfold aux_sym_5748; omega
  have aux_sym_514 : aux_decl_672 N q d t * (aux_sym_9509 N q d t + 1) ≤ aux_decl_753 N q d t u := by
    unfold aux_decl_753
    have h1 : aux_decl_672 N q d t * (aux_sym_9509 N q d t + 1) ≤
        2 * aux_decl_672 N q d t * (2 * aux_sym_5748 N q d t * aux_sym_9509 N q d t + 2 * aux_sym_5748 N q d t) + aux_decl_672 N q d t +
          2 * aux_decl_701 N q d t * N := by
      have h_step_55372 : aux_sym_9509 N q d t ≤ 2 * aux_sym_5748 N q d t * aux_sym_9509 N q d t + 2 * aux_sym_5748 N q d t := by
        have : aux_sym_9509 N q d t ≤ aux_sym_5748 N q d t * aux_sym_9509 N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : aux_decl_672 N q d t * (aux_sym_9509 N q d t + 1) ≤
          aux_decl_672 N q d t * (2 * aux_sym_5748 N q d t * aux_sym_9509 N q d t + 2 * aux_sym_5748 N q d t) + aux_decl_672 N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h_step_55372) _
      have h_step_52498 : aux_decl_672 N q d t * (2 * aux_sym_5748 N q d t * aux_sym_9509 N q d t + 2 * aux_sym_5748 N q d t) ≤
          2 * aux_decl_672 N q d t * (2 * aux_sym_5748 N q d t * aux_sym_9509 N q d t + 2 * aux_sym_5748 N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : aux_decl_672 N q d t * (aux_sym_9509 N q d t + 1) + aux_decl_663 N q d t + aux_decl_847 N q t + aux_decl_917 N q t + 4 ≤ S
      := by omega
  have h_step_26664 : auxDef_13912 N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have aux_sym_7917 : auxDef_3018 N (aux_sym_10064 N q t) (aux_decl_663 N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : auxDef_3779 (aux_sym_10064 N q t) (aux_decl_663 N q d t) = aux_decl_701 N q d t := rfl
    unfold auxDef_3018
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h_step_44574) (by omega)) (by omega)
  have h_step_43867 : 10 * S ^ 4 ≤ S ^ 5 := by rw [pow_succ' S 4]; exact Nat.mul_le_mul_right _ h_step_36010
  have h_step_47228 : 10 * S ^ 3 ≤ S ^ 4 := by rw [pow_succ' S 3]; exact Nat.mul_le_mul_right _ h_step_36010
  have h_step_55312 : 10 * S ^ 2 ≤ S ^ 3 := by rw [pow_succ' S 2]; exact Nat.mul_le_mul_right _ h_step_36010
  have h_step_7132 : 1000 * S ^ 5 ≤ S ^ 8 := by
    have h3 : 1000 ≤ S ^ 3 := by simpa using Nat.pow_le_pow_left h_step_36010 3
    calc 1000 * S ^ 5 ≤ S ^ 3 * S ^ 5 := Nat.mul_le_mul_right _ h3
      _ = S ^ 8 := by ring
  have aux_sym_5782 : S ≤ S ^ 8 := Nat.le_self_pow (by norm_num) S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]
    calc d * auxDef_13912 N q d t ≤ S * S ^ 4 := Nat.mul_le_mul h_step_17771 h_step_26664
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h_step_43867, h_step_47228, h_step_55312, h_step_7132, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (aux_decl_672 N q d t + auxDef_13912 N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul h_step_17771 (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h_step_43867, h_step_47228, h_step_55312, h_step_7132, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [h_step_3248, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (aux_decl_672 N q d t + aux_decl_663 N q d t + auxDef_13912 N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul h_step_17771 (by omega)
    have h2 : d * auxDef_3018 N (aux_sym_10064 N q t) (aux_decl_663 N q d t) ≤ S * (4 * S * (S + 1) * (S + S +
        1)) :=
      Nat.mul_le_mul h_step_17771 aux_sym_7917
    have h3 : d * aux_decl_701 N q d t ≤ S * S := Nat.mul_le_mul h_step_17771 h_step_41720
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [h_step_43867, h_step_47228, h_step_55312, h_step_7132, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [h_step_3248, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * aux_decl_701 N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul h_step_17771 (Nat.mul_le_mul (by omega) h_step_41720)
    have h2 : d * (aux_decl_672 N q d t + aux_decl_701 N q d t) ≤ S * (S + S) := Nat.mul_le_mul h_step_17771 (by omega)
    have e : (S * ((S + 1) * S) + S * (S + S)) * 2 = 2 * S ^ 3 + 6 * S ^ 2 := by ring
    calc _ ≤ (S * ((S + 1) * S) + S * (S + S)) * 2 := Nat.mul_le_mul_right 2 (add_le_add h1 h2)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [h_step_43867, h_step_47228, h_step_55312, h_step_7132, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]; exact h_step_41720.trans aux_sym_5782
  · rw [hk]; exact hrS.trans aux_sym_5782
  · rw [hk]; exact (by omega : 1 ≤ S).trans aux_sym_5782

section h_step_5755
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

omit [Fact p.Prime] in
private theorem aux_lem_7092 {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : aux_sym_2528 p dep K (C
    c) = C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

private theorem of_ring_hom_lem_101 {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : AuxNs4022 N q d (aux_decl_916 N t) => (l, i)) (mvpolyMatrixDetDef_10 (N := N) (q := q) (d := d) (r₁
        := aux_decl_916 N t) R j)) =
      aux_sym_7919 K (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N t)), i)) j := by
  rw [mvpolyMatrixDetDef_10, aux_sym_7919, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
      AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem mem_of_witt_matrix_lem_5 (h_step_42392 : wittMatrixRingHomDef_16) (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (hk : 1 ≤ aux_decl_965 N q d t u) :
    aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (C (M₀ :
            aux_sym_1256.aux_sym_7932 p) * aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N
                t)), i)) j₁ -
            X (AuxNs4022.g, i) * X (AuxNs4022.a, i)) ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
              (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)) ∧
    aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (C (M₀ :
            aux_sym_1256.aux_sym_7932 p) * (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N
                t)), i)) j₂ +
            C (aux_sym_4775 : aux_sym_1256.aux_sym_7932 p) * aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d
                (aux_decl_916 N t)), i)) j₁) - X (AuxNs4022.g, i) * X (AuxNs4022.aux_sym_135, i)) ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064
                    N q t + 1) (aux_decl_965 N q d t u)
              (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)) := by
  have key := fun x => h_step_42392 N q d t u p R σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [mvpolyMatrixDef_10, mvpolyMatrixSumDef_11, of_ring_hom_lem_101]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [mvpolyMatrixDef_10, mvpolyMatrixSumDef_11, of_ring_hom_lem_101]

end h_step_5755

section h_step_15670
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem aeval_mem_of_witt_mvpoly_lem (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (hr1 : aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (C (M₀
        : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N
            t)), i)) j₁ - X (AuxNs4022.g, i) * X (AuxNs4022.a, i)) ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t +
                1) (aux_decl_965 N q d t u)
          (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)))
    (aux_sym_4352 : aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (C (M₀
        : (aux_sym_1256.aux_sym_7932 p)) * (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916
            N t)), i)) j₂ + C (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y
                b j' : AuxNs4022 N q d (aux_decl_916 N t)), i)) j₁) -
        X (AuxNs4022.g, i) * X (AuxNs4022.aux_sym_135, i)) ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
          (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)))
    (h : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.g,
            i)) ^ δ *
            aeval ![aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                (AuxNs4022.a, i)), aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
                    1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_sym_135, i))] (mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) h) -
      C (M₀ : (aux_sym_1256.aux_sym_7932 p)) ^ δ * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
          1) (aux_sym_1256.aux_sym_7932 p) (aeval ![aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q
              d (aux_decl_916 N t)), i)) j₁, aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d
                  (aux_decl_916 N t)), i)) j₂] h) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
          (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)) * submoduleDef_45 p (fun _ : AuxNs4022 N q d
              (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, aux_lem_7092] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, aux_lem_7092, aux_lem_7092] at aux_sym_4352
  have aux_sym_8738 : aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (aeval
      ![aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N t)), i)) j₁, aux_sym_7919
          (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N t)), i)) j₂] h) =
      aeval ![aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919
          (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N t)),
              i)) j₁), aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
                  1) (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q
                      d (aux_decl_916 N t)), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
        (aux_sym_1256.aux_sym_7932 p) ((![aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N
            t)), i)) j₁, aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N t)),
                i)) j₂] : Fin 2 → MvPolynomial _ (aux_sym_1256.aux_sym_7932 p)) j)) =
        ![aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919
            (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N t)),
                i)) j₁), aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
                    1) (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N
                        q d (aux_decl_916 N t)), i)) j₂)] := by
      funext j
      fin_cases j <;> rfl
    rw [e]
  rw [alg_hom_aeval_eq_of_mvpoly_lem_5, aux_sym_8738, ← aeval_lem_22 hh, ← aeval_lem_22 hh]
  have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
    linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hX1 : ∀ l, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932
      p) (X l) ∈ submoduleDef_45 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932
          p) 1 1 :=
              fun l => AuxNs5226.aux_mem_lem_2213 (p := p) (K := (aux_sym_1256.aux_sym_7932 p)) (aux_sym_10064 N q t) l
  refine mem_of_submodule_lem_71 _ (aeval_mem_lem_20 (b := 0) (c := (N : ℝ) + 1) _ _ _ (by
      positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine mem_of_submodule_lem_53 _ le_rfl ?_
      show aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
          (AuxNs4022.g, i)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
              1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.a, i)) -
        C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
            1) (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d
                (aux_decl_916 N t)), i)) j₁) ∈ _
      have e : aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
          (AuxNs4022.g, i)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
              1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.a, i)) -
          C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
              1) (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d
                  (aux_decl_916 N t)), i)) j₁) =
          -(C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t
              + 1) (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d
                  (aux_decl_916 N t)), i)) j₁) - aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t
                      + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.g, i)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t)
                          × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine mem_of_submodule_lem_53 _ le_rfl ?_
      show aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
          (AuxNs4022.g, i)) * (aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
              (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_sym_135, i)) -
          algebraMap (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916
              N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.a, i))) -
        C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
            1) (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d
                (aux_decl_916 N t)), i)) j₂) ∈ _
      have e : aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
          (AuxNs4022.g, i)) * (aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
              (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_sym_135, i)) -
          algebraMap (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916
              N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.a, i))) -
          C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
              1) (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d
                  (aux_decl_916 N t)), i)) j₂) =
          -(C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * (aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t
              + 1) (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d
                  (aux_decl_916 N t)), i)) j₂) + C (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d
                      (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p)
                          (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N t)), i)) j₁)) -
            aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                    (AuxNs4022.g, i)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
                        1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_sym_135, i))) +
          (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) • (C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N
                   t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' =>
                       ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N t)), i)) j₁) -
            aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                    (AuxNs4022.g, i)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
                        1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem aux_sym_4352) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
        (AuxNs4022.g, i)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
            1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.a, i)) ∈ _
      exact aux_mem_lem_966 (aux_sym_3570 (hX1 _) (hX1 _)) (by linarith)
    · show aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
        (AuxNs4022.g, i)) * (aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
            (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_sym_135, i)) -
          algebraMap (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916
              N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact aux_mem_lem_966 (aux_sym_3570 (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _)))) (by
          linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
        1) (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N
            t)), i)) j₁) ∈ _
      exact aux_mem_lem_966 (aux_sym_3570 (aux_mem_lem_2473 le_rfl _) (aux_mem_lem_1489 (aux_sym_10064 N q t) N _ j₁)) (by
          linarith)
    · show C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
        1) (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs4022.y b j' : AuxNs4022 N q d (aux_decl_916 N
            t)), i)) j₂) ∈ _
      exact aux_mem_lem_966 (aux_sym_3570 (aux_mem_lem_2473 le_rfl _) (aux_mem_lem_1489 (aux_sym_10064 N q t) N _ j₂)) (by
          linarith)

end h_step_15670

end aux_sym_4781.AuxNs4098
