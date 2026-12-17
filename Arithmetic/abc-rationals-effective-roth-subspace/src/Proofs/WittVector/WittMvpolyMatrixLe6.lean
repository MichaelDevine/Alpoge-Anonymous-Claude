import Proofs.WittVector.WittMvpolyMatrixMem10

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167 AuxNs5226

theorem aux_le_lem_9536 {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * auxDef_12297 N q d t ≤ aux_sym_825 N q d t u ∧
    d * (aux_sym_8498 N q d t + auxDef_12297 N q d t) ≤ aux_sym_825 N q d t u ∧
    d * (aux_sym_8498 N q d t + auxDef_9536 N q d t + auxDef_12297 N q d t) + d * auxDef_3018 N (aux_sym_4757 N q t) (auxDef_9536 N q d t) +
      d * auxDef_12147 N q d t ≤ auxDef_7079 N q d t u ∧
    d * ((N + 1) * auxDef_12147 N q d t) + d * (aux_sym_8498 N q d t + auxDef_12147 N q d t) ≤ auxDef_7079 N q d t u ∧
    auxDef_12147 N q d t ≤ aux_sym_825 N q d t u ∧ aux_sym_4307 N q t ≤ aux_sym_825 N q d t u ∧ 1 ≤ aux_sym_825 N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + aux_sym_4757 N q t + aux_sym_4307 N q t + aux_sym_5748 N q d t + aux_sym_8498 N q d t + aux_sym_1682
      N q d t + auxDef_7243 N q t +
    auxDef_9536 N q d t + auxDef_12147 N q d t + auxDef_8862 N q d t u + auxDef_985 N q d t u (d + 1) + auxDef_873 N q d t u (d + 1) +
    aux_sym_10959 N q d t + auxDef_528 N q t + 10 := ⟨_, rfl⟩
  have hk : aux_sym_825 N q d t u = S ^ 8 := by rw [hS]; rfl
  have h_step_3248 : auxDef_7079 N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have h_step_36010 : 10 ≤ S := by omega
  have h_step_44574 : N ≤ S := by omega
  have h_step_17771 : d ≤ S := by omega
  have hTS : aux_sym_8498 N q d t ≤ S := by omega
  have h_step_48966 : auxDef_9536 N q d t ≤ S := by omega
  have h_step_41720 : auxDef_12147 N q d t ≤ S := by omega
  have h_step_19773 : aux_sym_4757 N q t ≤ S := by omega
  have hrS : aux_sym_4307 N q t ≤ S := by omega
  have hA1 : 1 ≤ aux_sym_5748 N q d t := by unfold aux_sym_5748; omega
  have aux_sym_514 : aux_sym_8498 N q d t * (aux_sym_1682 N q d t + 1) ≤ auxDef_8862 N q d t u := by
    unfold auxDef_8862
    have h1 : aux_sym_8498 N q d t * (aux_sym_1682 N q d t + 1) ≤
        2 * aux_sym_8498 N q d t * (2 * aux_sym_5748 N q d t * aux_sym_1682 N q d t + 2 * aux_sym_5748 N q d t) + aux_sym_8498 N q d t +
          2 * auxDef_12147 N q d t * N := by
      have h_step_55372 : aux_sym_1682 N q d t ≤ 2 * aux_sym_5748 N q d t * aux_sym_1682 N q d t + 2 * aux_sym_5748 N q d t := by
        have : aux_sym_1682 N q d t ≤ aux_sym_5748 N q d t * aux_sym_1682 N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : aux_sym_8498 N q d t * (aux_sym_1682 N q d t + 1) ≤
          aux_sym_8498 N q d t * (2 * aux_sym_5748 N q d t * aux_sym_1682 N q d t + 2 * aux_sym_5748 N q d t) + aux_sym_8498 N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h_step_55372) _
      have h_step_52498 : aux_sym_8498 N q d t * (2 * aux_sym_5748 N q d t * aux_sym_1682 N q d t + 2 * aux_sym_5748 N q d t) ≤
          2 * aux_sym_8498 N q d t * (2 * aux_sym_5748 N q d t * aux_sym_1682 N q d t + 2 * aux_sym_5748 N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : aux_sym_8498 N q d t * (aux_sym_1682 N q d t + 1) + auxDef_9536 N q d t + auxDef_7243 N q t + auxDef_528 N q t + 4 ≤
      S := by omega
  have h_step_26664 : auxDef_12297 N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have aux_sym_7917 : auxDef_3018 N (aux_sym_4757 N q t) (auxDef_9536 N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : auxDef_3779 (aux_sym_4757 N q t) (auxDef_9536 N q d t) = auxDef_12147 N q d t := rfl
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
    calc d * auxDef_12297 N q d t ≤ S * S ^ 4 := Nat.mul_le_mul h_step_17771 h_step_26664
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h_step_43867, h_step_47228, h_step_55312, h_step_7132, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (aux_sym_8498 N q d t + auxDef_12297 N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul h_step_17771 (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h_step_43867, h_step_47228, h_step_55312, h_step_7132, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [h_step_3248, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (aux_sym_8498 N q d t + auxDef_9536 N q d t + auxDef_12297 N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul h_step_17771 (by omega)
    have h2 : d * auxDef_3018 N (aux_sym_4757 N q t) (auxDef_9536 N q d t) ≤ S * (4 * S * (S + 1) * (S + S + 1)) :=
      Nat.mul_le_mul h_step_17771 aux_sym_7917
    have h3 : d * auxDef_12147 N q d t ≤ S * S := Nat.mul_le_mul h_step_17771 h_step_41720
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [h_step_43867, h_step_47228, h_step_55312, h_step_7132, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [h_step_3248, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * auxDef_12147 N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul h_step_17771 (Nat.mul_le_mul (by omega) h_step_41720)
    have h2 : d * (aux_sym_8498 N q d t + auxDef_12147 N q d t) ≤ S * (S + S) := Nat.mul_le_mul h_step_17771 (by omega)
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

theorem aux_lem_7092 {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : aux_sym_2528 p dep K (C c) =
    C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

theorem of_ring_hom_lem_203 {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : AuxNs2444 N q d => (l, i)) (aux_sym_10500 (N := N) (q := q) (d := d) R j)) =
      aux_sym_7919 K (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j := by
  rw [aux_sym_10500, aux_sym_7919, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
      AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem mem_of_witt_matrix_lem_5 (h_step_42392 : wittMatrixRingHomDef_6) (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (hk : 1 ≤ aux_sym_825 N q d t u) :
    aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
            (C (M₀ : aux_sym_1256.aux_sym_7932 p) * aux_sym_7919 (aux_sym_1256.aux_sym_7932 p)
                (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁ -
            X (AuxNs2444.g, i) * X (AuxNs2444.a, i)) ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
              (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1)) ∧
    aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
            (C (M₀ : aux_sym_1256.aux_sym_7932 p) * (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p)
                (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂ +
            C (aux_sym_4775 : aux_sym_1256.aux_sym_7932 p) * aux_sym_7919 (aux_sym_1256.aux_sym_7932 p)
                (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁) - X (AuxNs2444.g, i) * X
                    (AuxNs2444.aux_sym_135, i)) ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
              (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1)) := by
  have key := fun x => h_step_42392 N q d t u p R σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [mvpolyMatrixDef_12, mvpolyMatrixSumDef_15, of_ring_hom_lem_203]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [mvpolyMatrixDef_12, mvpolyMatrixSumDef_15, of_ring_hom_lem_203]

end h_step_5755

section h_step_15670
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem aeval_mem_of_witt_mvpoly_lem (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (hr1 : aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
        (C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_7919 (aux_sym_1256.aux_sym_7932 p)
            (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁ - X (AuxNs2444.g, i) * X (AuxNs2444.a, i)) ∈ aux_sym_8787 p
                (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
          (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1)))
    (aux_sym_4352 : aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
        (C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p)
            (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂ + C (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_7919
                (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁) -
        X (AuxNs2444.g, i) * X (AuxNs2444.aux_sym_135, i)) ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
          (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1)))
    (h : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.g, i)) ^ δ *
            aeval ![aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.a, i)),
                aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.aux_sym_135, i))]
                        (mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) h) -
      C (M₀ : (aux_sym_1256.aux_sym_7932 p)) ^ δ * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
          (aux_sym_1256.aux_sym_7932 p) (aeval ![aux_sym_7919 (aux_sym_1256.aux_sym_7932 p)
              (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁,
                  aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂] h) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
          (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1)) * submoduleDef_45 p
          (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, aux_lem_7092] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, aux_lem_7092, aux_lem_7092] at aux_sym_4352
  have aux_sym_8738 : aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
      (aeval ![aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁,
          aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂] h) =
      aeval ![aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
          (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁),
              aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
                      (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
        ((![aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁,
            aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂] : Fin 2 →
                    MvPolynomial _ (aux_sym_1256.aux_sym_7932 p)) j)) =
        ![aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
            (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁),
                aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
                        (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂)] := by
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
  have hX1 : ∀ l, aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X l) ∈ submoduleDef_45 p
      (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1 1 :=
          fun l => aux_mem_lem_2213 (p := p) (K := (aux_sym_1256.aux_sym_7932 p)) (aux_sym_4757 N q t) l
  refine mem_of_submodule_lem_71 _ (aeval_mem_lem_20 (b := 0) (c := (N : ℝ) + 1) _ _ _
      (by positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine mem_of_submodule_lem_53 _ le_rfl ?_
      show aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.g, i)) * aux_sym_2528 p
          (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.a, i)) -
        C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
            (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p)
                (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁) ∈ _
      have e : aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
          (X (AuxNs2444.g, i)) * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
              (X (AuxNs2444.a, i)) -
          C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
              (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p)
                  (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁) =
          -(C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
              (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p)
                  (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁) - aux_sym_2528 p
                  (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
                      (X (AuxNs2444.g, i)) * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
                          (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine mem_of_submodule_lem_53 _ le_rfl ?_
      show aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
          (X (AuxNs2444.g, i)) * (aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
              (X (AuxNs2444.aux_sym_135, i)) -
          algebraMap (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p
              (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.a, i))) -
        C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
            (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p)
                (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂) ∈ _
      have e : aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
          (X (AuxNs2444.g, i)) * (aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
              (X (AuxNs2444.aux_sym_135, i)) -
          algebraMap (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p
              (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.a, i))) -
          C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
              (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p)
                  (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂) =
          -(C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * (aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
              (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p)
                  (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂) + C
                  (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
                           (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p)
                               (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁)) -
            aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
                    (X (AuxNs2444.g, i)) * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
                        (X (AuxNs2444.aux_sym_135, i))) +
          (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) • (C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p
                   (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
                       (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁) -
            aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
                    (X (AuxNs2444.g, i)) * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
                        (X (AuxNs2444.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem aux_sym_4352) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.g, i)) * aux_sym_2528 p
          (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.a, i)) ∈ _
      exact aux_mem_lem_966 (aux_sym_3570 (hX1 _) (hX1 _)) (by linarith)
    · show aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
          (X (AuxNs2444.g, i)) * (aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
              (X (AuxNs2444.aux_sym_135, i)) -
          algebraMap (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p
              (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact aux_mem_lem_966 (aux_sym_3570 (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _))))
          (by linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
          (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁) ∈ _
      exact aux_mem_lem_966 (aux_sym_3570 (aux_mem_lem_2473 le_rfl _) (aux_mem_lem_1489 (aux_sym_4757 N q t) N _ j₁))
          (by linarith)
    · show C (M₀ : (aux_sym_1256.aux_sym_7932 p)) * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
          (aux_sym_1256.aux_sym_7932 p) (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂) ∈ _
      exact aux_mem_lem_966 (aux_sym_3570 (aux_mem_lem_2473 le_rfl _) (aux_mem_lem_1489 (aux_sym_4757 N q t) N _ j₂))
          (by linarith)

end h_step_15670

theorem aux_mem_lem_886 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
    {ω : ι → ℝ}
    {x y : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_52 p dep K ω x) (h : y ≤ x) : Q ∈ submoduleDef_52 p dep K ω y :=
  aux_iff_lem_1923.2 fun a ha => h.trans (aux_iff_lem_1923.1 hQ a ha)

theorem det_coeff_ne_zero_of_witt_lem_2 {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (i : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (wittMatrixRingHomDef_9 p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [wittMatrixRingHomDef_9, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (aux_sym_1256.aux_sym_7932 p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

theorem aeval_eq_of_mvpoly_prime_lem {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    aux_sym_2528 p dep K (aeval f h) = aeval (fun j => aux_sym_2528 p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem mem_of_witt_mvpoly_lem_10 {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]
    (hN : 2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_step_30785 : Fin d → Fin q)
    (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (h_step_49886 : wittMatrixRingHomDef_6)
    (aux_sym_6640 : 1 ≤ aux_sym_825 N q d t u) (h : Fin d → MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ auxDef_12147 N q d t) {δ₁ : ℝ}
    (h_step_2030 : ∏ i, aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
        (X (AuxNs2444.aux_sym_18, i)) ^ aux_sym_8498 N q d t * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
            (aux_sym_1256.aux_sym_7932 p) (aeval ![aux_sym_7919 (aux_sym_1256.aux_sym_7932 p)
                (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁,
                    aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂] (h i)) ∈
      (wittMvpolySubmoduleDef_18 p N q d σ (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u) (mvpolyMatrixDef_12 N q d t R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂)
          (sumDef_113 N q d t c h') (aux_sym_4089 N q d t u h') (auxDef_1114 N q d t u) 1 ⊔ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p)
              (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
          (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1))) * submoduleDef_45 p
          (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1 δ₁) :
    aux_sym_3206 p N q d t * mvpolyPrimeAevalDef_16 p N q d t (fun i => mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) (h i)) ∈
      (wittMvpolySubmoduleDef_18 p N q d σ (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u) (mvpolyMatrixDef_12 N q d t R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂)
          (sumDef_113 N q d t c h') (aux_sym_4089 N q d t u h') (auxDef_1114 N q d t u) 1 ⊔ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p)
              (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
          (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1))) * submoduleDef_45 p
          (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1
        (max (δ₁ + d * auxDef_12147 N q d t) (0 + d * ((N + 1) * auxDef_12147 N q d t) +
            d * (aux_sym_8498 N q d t + auxDef_12147 N q d t))) := by
  classical
  have h_step_16059 := fun i => mem_of_witt_matrix_lem_5 h_step_49886 σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i aux_sym_6640
  have hX1 : ∀ l, aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X l) ∈ submoduleDef_45 p
      (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1 1 :=
          fun l => aux_mem_lem_2213 (p := p) (K := (aux_sym_1256.aux_sym_7932 p)) (aux_sym_4757 N q t) l
  have h_step_18868 : (0 : ℝ) ≤ auxDef_12147 N q d t := Nat.cast_nonneg _
  have aux_sym_4786 : (0 : ℝ) ≤ aux_sym_8498 N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h_step_22942 : ∀ i, (δ i : ℝ) ≤ auxDef_12147 N q d t := fun i => by exact_mod_cast hle i
  have aux_sym_7699 : aux_sym_3206 p N q d t = ∏ i, aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
      (X (AuxNs2444.aux_sym_18, i)) ^ aux_sym_8498 N q d t * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
          (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.g, i)) ^ auxDef_12147 N q d t := by
    simp only [aux_sym_3206, map_prod, map_mul, map_pow]
  have aux_sym_2418 : mvpolyPrimeAevalDef_16 p N q d t (fun i => mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) (h i)) =
      ∏ i, aeval (fun j => aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
          ((![X (AuxNs2444.a, i), X (AuxNs2444.aux_sym_135, i)] : Fin 2 → MvPolynomial _ (aux_sym_1256.aux_sym_7932 p)) j))
        (mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) (h i)) := by
    simp only [mvpolyPrimeAevalDef_16, map_prod, aeval_eq_of_mvpoly_prime_lem]
  have eA : ∀ i, (fun j => aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
      ((![X (AuxNs2444.a, i), X (AuxNs2444.aux_sym_135, i)] : Fin 2 → MvPolynomial _ (aux_sym_1256.aux_sym_7932 p)) j)) =
      ![aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.a, i)),
          aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.aux_sym_135, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at aux_sym_2418
  rw [aux_sym_7699, aux_sym_2418, ← Finset.prod_mul_distrib]
  have eT : ∀ i, aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
      (X (AuxNs2444.aux_sym_18, i)) ^ aux_sym_8498 N q d t * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
          (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.g, i)) ^ auxDef_12147 N q d t *
      aeval ![aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.a, i)),
          aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.aux_sym_135, i))]
                  (mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) (h i)) =
      (aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
          (X (AuxNs2444.aux_sym_18, i)) ^ aux_sym_8498 N q d t * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
              (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.g, i)) ^ (auxDef_12147 N q d t - δ i)) *
      (aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.g, i)) ^ δ i *
        aeval ![aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.a, i)),
            aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.aux_sym_135, i))]
                    (mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) (h i))) := by
    intro i
    have e : aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
        (X (AuxNs2444.g, i)) ^ auxDef_12147 N q d t =
        aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
                (X (AuxNs2444.g, i)) ^ (auxDef_12147 N q d t - δ i) * aux_sym_2528 p
                (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.g, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1 :=
      fun i => aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
          (X (AuxNs2444.g, i)) ^ δ i *
    aeval ![aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.a, i)),
        aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.aux_sym_135, i))]
                (mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) (h i)) with hα
  set β : Fin d → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1 :=
      fun i => C (M₀ : (aux_sym_1256.aux_sym_7932 p)) ^ δ i *
    aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
            (aeval ![aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁,
                aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂] (h i)) with hβ
  set aux_sym_918 : Fin d → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1 :=
      fun i => aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
          (X (AuxNs2444.aux_sym_18, i)) ^ aux_sym_8498 N q d t *
    aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
            (X (AuxNs2444.g, i)) ^ (auxDef_12147 N q d t - δ i) with hP1
  have h_step_54590 : ∀ i, α i ∈ submoduleDef_45 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1
      (((N : ℝ) + 1) * auxDef_12147 N q d t) := by
    intro i
    have h1 := aeval_mem_lem_6 (p := p) (ω := 1)
        ![aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.a, i)),
            aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.aux_sym_135, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _)
          (mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) (h i))
      (of_mvpoly_lem_167 _ (hhom i)).totalDegree_le
    refine aux_mem_lem_966 (aux_sym_3570 (aux_mem_lem_552 (aux_sym_4757 N q t) _ (δ i)) h1) ?_
    nlinarith [h_step_22942 i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have h_step_38061 : ∀ i, β i ∈ submoduleDef_45 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1
      (((N : ℝ) + 1) * auxDef_12147 N q d t) := by
    intro i
    have h1 := aeval_mem_lem_6 (p := p) (ω := 1)
        (fun j => aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
            ((![aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁,
                aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂] :
      Fin 2 → MvPolynomial _ (aux_sym_1256.aux_sym_7932 p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
              (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁) ∈ _
          exact aux_mem_lem_1489 (p := p) (K := (aux_sym_1256.aux_sym_7932 p)) (aux_sym_4757 N q t) N _ j₁
        · show aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
              (aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂) ∈ _
          exact aux_mem_lem_1489 (p := p) (K := (aux_sym_1256.aux_sym_7932 p)) (aux_sym_4757 N q t) N _ j₂) (h i)
              (hhom i).totalDegree_le
    rw [← aeval_eq_of_mvpoly_prime_lem] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine aux_mem_lem_966 (aux_sym_3570 (aux_mem_lem_1507 (aux_mem_lem_2473 le_rfl (M₀ : (aux_sym_1256.aux_sym_7932 p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ auxDef_12147 N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (h_step_22942 i) hN1 (Nat.cast_nonneg _) h_step_18868
    nlinarith
  have hdiff := prod_mem_lem_6 (aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
      (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1))) α β 0
      (fun _ : Fin d => ((N : ℝ) + 1) * (auxDef_12147 N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) h_step_18868)
    (fun i _ => mem_of_submodule_lem_71 _ (aeval_mem_of_witt_mvpoly_lem hN σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i (h_step_16059 i).1 (h_step_16059 i).2
        (h i) (hhom i))
      (by nlinarith [h_step_22942 i]))
    (fun i _ => h_step_54590 i) (fun i _ => h_step_38061 i)
  have h_step_14649 : ∏ i, aux_sym_918 i ∈ submoduleDef_45 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1
      (∑ _i : Fin d, ((aux_sym_8498 N q d t : ℝ) + auxDef_12147 N q d t)) :=
    prod_mem_lem_31 _ _ _ fun i _ => aux_mem_lem_966 (aux_sym_3570 (aux_mem_lem_552 (aux_sym_4757 N q t) _ _)
      (aux_mem_lem_552 (aux_sym_4757 N q t) _ _)) (by
        have : ((auxDef_12147 N q d t - δ i : ℕ) : ℝ) ≤ auxDef_12147 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have aux_sym_5370 : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [aux_sym_5370] at h_step_14649
  rw [aux_sym_5370] at hdiff
  have e2 : (∏ i, aux_sym_918 i) * ∏ i, α i = (∏ i, aux_sym_918 i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (aux_sym_1256.aux_sym_7932 p)) ^ δ i * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
          (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.g, i)) ^ (auxDef_12147 N q d t - δ i))) *
        ∏ i, aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
            (X (AuxNs2444.aux_sym_18, i)) ^ aux_sym_8498 N q d t *
          aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
                  (aeval ![aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁,
                      aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂] (h i)) := by
    have : (∏ i, aux_sym_918 i) * ∏ i, β i = (∏ i, (C (M₀ : (aux_sym_1256.aux_sym_7932 p)) ^ δ i * aux_sym_2528 p
        (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
            (X (AuxNs2444.g, i)) ^ (auxDef_12147 N q d t - δ i))) *
        ∏ i, aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
            (X (AuxNs2444.aux_sym_18, i)) ^ aux_sym_8498 N q d t * aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
                (aux_sym_1256.aux_sym_7932 p) (aeval ![aux_sym_7919 (aux_sym_1256.aux_sym_7932 p)
                    (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁,
                        aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂]
                                (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact mem_of_submodule_lem_58 le_sup_right (aux_sym_6652 (le_max_of_le_right (le_of_eq (by ring))))
      (mem_of_submodule_lem_15 _ h_step_14649 hdiff)
  · have hQ : ∏ i, (C (M₀ : (aux_sym_1256.aux_sym_7932 p)) ^ δ i * aux_sym_2528 p
        (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
            (X (AuxNs2444.g, i)) ^ (auxDef_12147 N q d t - δ i)) ∈
        submoduleDef_45 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1
                (∑ _i : Fin d, (auxDef_12147 N q d t : ℝ)) :=
      prod_mem_lem_31 _ _ _ fun i _ => aux_mem_lem_966
          (aux_sym_3570 (aux_mem_lem_1507 (aux_mem_lem_2473 le_rfl (M₀ : (aux_sym_1256.aux_sym_7932 p))) (δ i))
        (aux_mem_lem_552 (aux_sym_4757 N q t) _ _)) (by
          have : ((auxDef_12147 N q d t - δ i : ℕ) : ℝ) ≤ auxDef_12147 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [aux_sym_5370] at hQ
    exact mem_of_submodule_lem_71 _ (mem_of_submodule_lem_15 _ hQ h_step_2030) (le_max_left _ _)

end aux_sym_4781.AuxNs4098.AuxNs2724
