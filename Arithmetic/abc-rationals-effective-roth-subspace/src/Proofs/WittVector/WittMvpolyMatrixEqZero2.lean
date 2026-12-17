import Proofs.WittVector.WittMvpolyMatrixEq18
import Proofs.WittVector.WittMvpolySubmoduleEq48
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

variable {p : ℕ} [Fact p.Prime]
section aux_sym_1155
variable {K : Type} [Field K]

omit [Fact p.Prime] in
theorem aux_eq_zero_lem_159 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : aux_sym_87 dep} {l : ι}
    (h : ∀ v ∈ a.support, v.1.1 ≠ l) : aux_sym_8248 p a l = 0 := by
  rw [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v aux_sym_6589 => by rw [if_neg (h v aux_sym_6589), smul_zero]

theorem le_of_sum_lem_36 {ι : Type} [Fintype ι] [DecidableEq ι] {n N : ℕ} {a : aux_sym_87 fun _ : ι => n}
    (u e : ι) (y : Fin N → ι) (h_step_12282 : u ≠ e) (hy : ∀ k, y k ≠ u ∧ y k ≠ e) (hinj :
        Function.Injective y) {j : ℕ}
    (hs : ∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y) (h1 : aux_sym_8248 p a u + aux_sym_8248 p a e
        = p ^ j)
    (h2 : aux_sym_8248 p a u + ∑ k, aux_sym_8248 p a (y k) = p ^ j) (ω : ι → ℝ) (aux_sym_9497 h_step_23101 : ℝ) (h_step_19098 : ∀ k, ω (y k) = h_step_23101)
    (hu : ω u ≤ aux_sym_9497) (he : ω e + h_step_23101 ≤ aux_sym_9497) : aux_sym_377 p ω a ≤ aux_sym_9497 * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  rw [sum_eq_lem_677]
  set S : Finset ι := insert u (insert e (Finset.univ.image y)) with hS
  have hsub : ∀ l ∉ S, aux_sym_8248 p a l = 0 := fun l hl => aux_eq_zero_lem_159 fun v aux_sym_6589 h_step_756 => hl (by
    rcases hs v aux_sym_6589 with h | h | ⟨k, hk⟩
    · rw [← h_step_756, h]; exact Finset.mem_insert_self _ _
    · rw [← h_step_756, h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rw [← h_step_756, ← hk]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem y (Finset.mem_univ k))))
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun l _ hl => by rw [hsub l hl]; simp)]
  have hu' : u ∉ insert e (Finset.univ.image y) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨h_step_12282, fun ⟨k, hk⟩ => (hy k).1 hk⟩
  have aux_sym_7719 : e ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨k, hk⟩ => (hy k).2 hk
  rw [Finset.sum_insert hu', Finset.sum_insert aux_sym_7719, Finset.sum_image (fun k _ k' _ h => hinj h)]
  simp only [h_step_19098]
  have hsum : (∑ k, (aux_sym_8248 p a (y k) : ℝ)) = aux_sym_8248 p a e := by
    have : ∑ k, aux_sym_8248 p a (y k) = aux_sym_8248 p a e := by omega
    exact_mod_cast this
  have hsum' : ∑ k, h_step_23101 * ((aux_sym_8248 p a (y k) : ℝ) * p / (p : ℝ) ^ n) = h_step_23101 * ((aux_sym_8248 p a e : ℝ) * p / (p :
      ℝ) ^ n) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, hsum]
  rw [hsum']
  have hpj : (aux_sym_8248 p a u : ℝ) + aux_sym_8248 p a e = (p : ℝ) ^ j := by exact_mod_cast h1
  have hp : (0 : ℝ) < p / (p : ℝ) ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have h_step_38512 : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = ((aux_sym_8248 p a u : ℝ) + aux_sym_8248 p a e) * (p / (p : ℝ) ^ n) := by
    rw [hpj, pow_succ]; ring
  rw [h_step_38512]
  have hU : (0 : ℝ) ≤ aux_sym_8248 p a u := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ aux_sym_8248 p a e := Nat.cast_nonneg _
  have aux_sym_5336 := mul_nonneg (mul_nonneg (sub_nonneg.2 hu) hU) hp.le
  have aux_sym_5555 := mul_nonneg (mul_nonneg (sub_nonneg.2 he) hE) hp.le
  have e1 : ω u * ((aux_sym_8248 p a u : ℝ) * p / (p : ℝ) ^ n) = ω u * (aux_sym_8248 p a u : ℝ) * (p / (p : ℝ) ^
      n) := by ring
  have e2 : ω e * ((aux_sym_8248 p a e : ℝ) * p / (p : ℝ) ^ n) = ω e * (aux_sym_8248 p a e : ℝ) * (p / (p : ℝ) ^
      n) := by ring
  have aux_sym_7858 : h_step_23101 * ((aux_sym_8248 p a e : ℝ) * p / (p : ℝ) ^ n) = h_step_23101 * (aux_sym_8248 p a e : ℝ) * (p / (p : ℝ) ^
      n) := by ring
  rw [e1, e2, aux_sym_7858]
  nlinarith

theorem aux_eq_lem_10020 {m N : ℕ} (ω : Fin (N + 1) → ℝ) (k : Fin N) {j : ℕ} {a : aux_sym_87 fun _ : Fin (N
    + 1) => m + 1}
    (h0 : aux_sym_8248 p a 0 = m * p ^ j) (hk : aux_sym_8248 p a k.succ = p ^ j) (ho : ∀ k', k' ≠ k → aux_sym_8248 p a k'.succ =
        0) :
    aux_sym_377 p ω a = (m * ω 0 + ω k.succ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
  rw [sum_eq_lem_677, Fin.sum_univ_succ, Finset.sum_eq_single k (fun k' _ hk' => by
      rw [ho k' hk']; simp) (by simp),
    h0, hk]
  push_cast
  rw [pow_succ]
  ring

theorem sum_eq_lem_75 {n N : ℕ} (ω : Fin N → ℝ) (b : aux_sym_87 fun _ : Fin N => n) :
    aux_sym_377 p ω b = ∑ k, ω k * aux_sym_377 p (aux_sym_5845 {k}) b := by
  rw [sum_eq_lem_677]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_eq_lem_677, Finset.sum_eq_single k (fun l _ hl => by simp [aux_sym_5845, hl]) (by simp)]
  simp [aux_sym_5845]

theorem aux_mem_lem_2330 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : aux_sym_384 dep) :
    (X v : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω (ω v.1.1 * aux_sym_3308 p v) := by
  rw [X, aux_sym_6919]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), aux_sym_377, Finsupp.weight_single, one_smul]

theorem aux_mem_lem_1803 {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) (k : ℕ) :
    (X (⟨(l, 0), Nat.succ_pos m⟩ : aux_sym_384 fun _ : ι => m + 1) : AuxStruct4 K fun _ : ι => m + 1) ^ k ∈
      submoduleDef_45 p (fun _ : ι => m + 1) K ω (k * (ω l / (p : ℝ) ^ m)) := by
  refine aux_mem_lem_1927 (le_of_eq ?_) (aux_mem_lem_1507 (aux_mem_lem_2330 ω _) k)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_3308]
  field_simp
  ring

theorem aux_mem_lem_1273 {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X l) ∈ submoduleDef_45 p (fun _ : ι => m + 1) K ω (ω l) := by
  rw [aux_sym_2528, aeval_X, coeff_lem_80]
  refine aux_mem_lem_1927 (le_of_eq ?_) (aux_mem_lem_1803 m ω l (p ^ m))
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp
end aux_sym_1155

section aux_sym_5639
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem coeff_lt_of_witt_lem_2 (hL : wittRingHomPrimeDef_5) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p
    (aux_sym_1256.aux_sym_7932 p))
    (ω : AuxNs4022 N q d (aux_decl_916 N t) × Fin d → ℝ) (aux_sym_6643 : ℝ) (wn : Fin N → ℝ) (h0 : ω (AuxNs4022.aux_sym_2 ρ, i) = aux_sym_6643)
    (hn : ∀ k b, ω (AuxNs4022.n ρ k b, i) = wn k) :
    ∀ l : Fin (N + 1), ∀ j < aux_sym_10064 N q t + 1, (wittRingHomSumDef_4 p N q d t i ρ a l).coeff j ∈
      submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) ω ((Fin.cases aux_sym_6643 wn : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (aux_sym_10064 N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · have hc : (aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
      (AuxNs4022.aux_sym_2 ρ, i)).coeff j =
        X ⟨((AuxNs4022.aux_sym_2 ρ, i), j), hj⟩ := by
      simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos hj]
      try rfl
    simp only [wittRingHomSumDef_4, Fin.cases_zero]
    rw [hc]
    refine aux_mem_lem_1927 (le_of_eq ?_) (aux_mem_lem_2330 ω _)
    simp only [aux_sym_3308, h0]
  · simp only [wittRingHomSumDef_4, Fin.cases_succ]
    refine aux_sym_6919.2 fun a' ha' => ?_
    obtain ⟨hs, hd⟩ := hL p (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_10064 N q t + 1) (Fin (N - 1)) a (fun b => (AuxNs4022.n ρ
        k b, i)) j hj a' ha'
    rw [aux_eq_lem_15272 ω (wn k) a' (fun v aux_sym_6589 => by
        obtain ⟨b, hb⟩ := hs v aux_sym_6589; rw [← hb, hn]), hd]

theorem coeff_lt_of_witt_matrix_lem (hL : wittRingHomPrimeDef_5) (hR : wittRingHomPrimeDef_6)
    (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785
        : Fin d → Fin q)
    (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p
        (aux_sym_1256.aux_sym_7932 p))
    (ω : AuxNs4022 N q d (aux_decl_916 N t) × Fin d → ℝ) (aux_sym_9497 h_step_23101 : ℝ) (hy : ∀ b j, ω (AuxNs4022.y b j, i) = h_step_23101)
    (hu : ∀ k b, ω (AuxNs4022.n ρ k b, i) ≤ aux_sym_9497) (he : ω (AuxNs4022.aux_sym_2 ρ, i) + h_step_23101 ≤ aux_sym_9497) :
    ∀ l : Fin (N + 1), ∀ j < aux_sym_10064 N q t + 1, (wittMatrixRingHomDef_10 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ a
        l).coeff j ∈
      submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) ω ((Fin.cases 0 (fun _ => aux_sym_9497) : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (aux_sym_10064 N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · simp only [wittMatrixRingHomDef_10, wittRingHomSumDef_3, aux_sym_3628.map, Fin.cases_zero, map_zero, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  simp only [wittMatrixRingHomDef_10, aux_sym_3628.map, Fin.cases_succ, WittVector.map_coeff]
  refine mem_of_coeff_lem_12 ω (fun _ => aux_sym_9497)
    {x | ∃ b, x = ((.inl (ρ, k, b) : auxDef_11688 N q d (aux_decl_916 N t)), i)} _ ?_ ?_ ?_
  · rintro _ ⟨b, rfl⟩ j' hj'
    rw [witt_ring_hom_of_matrix_lem]
    refine aux_sym_6919.2 fun a' ha' => ?_
    have h_step_12282 : ((AuxNs4022.n ρ k b : AuxNs4022 N q d (aux_decl_916 N t)), i) ≠ (AuxNs4022.aux_sym_2 ρ, i) := by simp
    have hy' : ∀ j : Fin N, ((AuxNs4022.y b j : AuxNs4022 N q d (aux_decl_916 N t)), i) ≠ (AuxNs4022.n ρ k b, i) ∧
        ((AuxNs4022.y b j : AuxNs4022 N q d (aux_decl_916 N t)), i) ≠ (AuxNs4022.aux_sym_2 ρ, i) := fun j => by simp
    have hinj : Function.Injective fun j : Fin N => ((AuxNs4022.y b j : AuxNs4022 N q d (aux_decl_916 N t)), i) :=
      fun j j' h => by simpa using h
    obtain ⟨hs, h1, h2⟩ := hR p (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_10064 N q t + 1) N (fun j => σ i (B (h_step_30785 ρ) k j))
      (AuxNs4022.n ρ k b, i) (AuxNs4022.aux_sym_2 ρ, i) (fun j => (AuxNs4022.y b j, i)) h_step_12282 hy' hinj j' hj' a' ha'
    exact le_of_sum_lem_36 _ _ _ h_step_12282 hy' hinj hs h1 h2 ω aux_sym_9497 h_step_23101 (fun j => hy b j) (hu k b) he
  · refine aux_sym_6919.2 fun a' ha' => ?_
    obtain ⟨_, hd⟩ := hL p (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_10064 N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : auxDef_11688 N q d (aux_decl_916 N t)), i)) j hj a' ha'
    rw [aux_eq_lem_15272 (fun _ => aux_sym_9497) aux_sym_9497 a' (fun _ _ => rfl), hd]
  · intro a' ha' v aux_sym_6589
    obtain ⟨hs, _⟩ := hL p (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_10064 N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : auxDef_11688 N q d (aux_decl_916 N t)), i)) j hj a' ha'
    obtain ⟨b, hb⟩ := hs v aux_sym_6589
    exact ⟨b, hb.symm⟩

theorem mem_of_witt_matrix_lem_11 (hL : wittRingHomPrimeDef_5) {m N : ℕ} (aux_sym_2554 : Matrix (Fin N) (Fin N) (WittVector
    p (aux_sym_1256.aux_sym_7932 p)))
    {P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => m + 1} {D : ℝ} (hP : P ∈ submoduleDef_85 p _ (aux_sym_1256.aux_sym_7932 p) 1
        D) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => m + 1) (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) m N aux_sym_2554) P ∈
      submoduleDef_85 p _ (aux_sym_1256.aux_sym_7932 p) 1 D := by
  have h := mem_of_coeff_lem_5 (fun _ : Fin N => m + 1) (fun _ : Fin N => m + 1)
    (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) m N aux_sym_2554) (c := 1) (fun l j hj => aux_iff_lem_956.2 fun a ha => by
      obtain ⟨_, hd⟩ := hL p (aux_sym_1256.aux_sym_7932 p) (Fin N) (m + 1) (Fin N) (fun j => aux_sym_2554 l j) id j hj a ha
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem aux_mem_lem_1538 (hS : primeCoeffDef_4) {m N : ℕ} {P' : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => m +
    1} {D : ℝ}
    (hP : P' ∈ submoduleDef_85 p _ (aux_sym_1256.aux_sym_7932 p) 1 D) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => m + 1) (primeDef_68 p (aux_sym_1256.aux_sym_7932 p) m N) P' ∈
      submoduleDef_85 p _ (aux_sym_1256.aux_sym_7932 p) 1 ((m + 1) * D) :=
  mem_of_coeff_lem_5 (fun _ : Fin N => m + 1) (fun _ : Fin (N + 1) => m + 1) (primeDef_68 p
      (aux_sym_1256.aux_sym_7932 p) m N)
    (c := (m + 1 : ℝ)) (fun k j hj => aux_iff_lem_956.2 fun a ha => by
      obtain ⟨h0, hk, ho⟩ := hS p (aux_sym_1256.aux_sym_7932 p) m N k j hj a ha
      rw [aux_eq_lem_10020 1 k h0 hk ho]
      simp) hP

theorem aux_mem_lem_2252 (hS : primeCoeffDef_4) {m N : ℕ} (ω' : Fin (N + 1) → ℝ)
    {P' : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => m + 1} {aux_sym_9577 : ℝ}
    (hP : P' ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (fun k => (m : ℝ) * ω' 0 + ω' k.succ) aux_sym_9577) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => m + 1) (primeDef_68 p (aux_sym_1256.aux_sym_7932 p) m N) P' ∈
      submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) ω' aux_sym_9577 :=
  mem_of_coeff_lem_3 ω' _ (primeDef_68 p (aux_sym_1256.aux_sym_7932 p) m N) (fun k j hj => aux_sym_6919.2 fun a ha => by
    obtain ⟨h0, hk, ho⟩ := hS p (aux_sym_1256.aux_sym_7932 p) m N k j hj a ha
    exact le_of_eq (aux_eq_lem_10020 ω' k h0 hk ho)) hP
end aux_sym_5639

section low
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem mem_of_witt_matrix_lem_9 (hL : wittRingHomPrimeDef_5) (hR : wittRingHomPrimeDef_6)
    (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785
        : Fin d → Fin q)
    (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p
        (aux_sym_1256.aux_sym_7932 p))
    (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => aux_sym_10064 N q t + 1)
    (ω : AuxNs4022 N q d (aux_decl_916 N t) × Fin d → ℝ) (aux_sym_6643 : ℝ) (wn : Fin N → ℝ) (aux_sym_9497 h_step_23101 h_step_969 aux_sym_9577 : ℝ)
    (h0 : ω (AuxNs4022.aux_sym_2 ρ, i) = aux_sym_6643) (hn : ∀ k b, ω (AuxNs4022.n ρ k b, i) = wn k) (hy : ∀ b j, ω (AuxNs4022.y b
        j, i) = h_step_23101)
    (hu : ∀ k, wn k ≤ aux_sym_9497) (he : aux_sym_6643 + h_step_23101 ≤ aux_sym_9497) (hWr : 0 ≤ aux_sym_9497)
    (aux_sym_2099 : ∀ l, h_step_969 ≤ (Fin.cases aux_sym_6643 wn : Fin (N + 1) → ℝ) l) (aux_sym_3898 : h_step_969 ≤ aux_sym_9497)
    (hQ : wittMatrixRingHomDef_15 p N q d t σ B i (h_step_30785 ρ) P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (Fin.cases aux_sym_6643 wn : Fin (N +
        1) → ℝ) aux_sym_9577) :
    auxDef_13657 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ a P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) ω (aux_sym_9577 + (aux_sym_9497 -
        h_step_969)) := by
  classical
  refine Submodule.sum_mem _ fun I hI => ?_
  have hlt := (Finset.mem_filter.1 hI).2
  have h1 := mem_of_coeff_lem_3 ω _ (wittRingHomSumDef_4 p N q d t i ρ a)
    (coeff_lt_of_witt_lem_2 N q d t hL i ρ a ω aux_sym_6643 wn h0 hn) (aux_mem_lem_2196 I hQ)
  have hm : (monomial I 1 : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin (N + 1) => aux_sym_10064 N q t + 1) ∈
      submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (Fin.cases 0 (fun _ => aux_sym_9497) : Fin (N + 1) → ℝ)
        (aux_sym_377 p (Fin.cases 0 (fun _ => aux_sym_9497) : Fin (N + 1) → ℝ) I) :=
    aux_sym_6919.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have h2 := mem_of_coeff_lem_3 ω _ (wittMatrixRingHomDef_10 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ a)
    (coeff_lt_of_witt_matrix_lem N q d t hL hR σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ a ω aux_sym_9497 h_step_23101 hy
      (fun k b => (hn k b).trans_le (hu k)) (h0 ▸ he)) hm
  refine aux_mem_lem_1927 ?_ (aux_sym_3570 h1 h2)
  have hI0 : 0 ≤ aux_sym_377 p 1 I := aux_le_lem_931 (fun _ => zero_le_one) I
  have hlo : h_step_969 * aux_sym_377 p 1 I ≤ aux_sym_377 p (Fin.cases aux_sym_6643 wn : Fin (N + 1) → ℝ) I := by
    rw [← aux_eq_lem_15272 (fun _ => h_step_969) h_step_969 I (fun _ _ => rfl)]
    exact aux_lem_31732 aux_sym_2099 I
  have hhi : aux_sym_377 p (Fin.cases 0 (fun _ => aux_sym_9497) : Fin (N + 1) → ℝ) I ≤ aux_sym_9497 * aux_sym_377 p 1 I := by
    rw [← aux_eq_lem_15272 (fun _ => aux_sym_9497) aux_sym_9497 I (fun _ _ => rfl)]
    refine aux_lem_31732 (fun l => ?_) I
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
    · simpa using hWr
    · simp
  nlinarith
end low

section term
variable (N q d t u : ℕ) {R : Type} [CommRing R]

variable (p) in
def wittMatrixRingHomDef_5 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => aux_sym_10064
        N q t + 1) :
    auxDef_3329 p N q d t :=
  (∏ ρ ∈ Finset.univ.erase ρ₀, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
      (aux_sym_1256.aux_sym_7932 p)
      (X (AuxNs4022.aux_sym_2 ρ, i)) ^ cn ρ) *
    X (auxDef_8644 N q d t (AuxNs4022.aux_sym_2 ρ₀, i)) ^ (p ^ aux_sym_10064 N q t * (cn ρ₀ - aux_decl_672 N q d t) - (aux_sym_10064 N q t + 1) *
        W) *
    aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.n'
            ρ₀, i)) ^ aux_decl_672 N q d t *
    auxDef_13657 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ₀ a P

theorem aux_eq_lem_8450 {m T W cn : ℕ} {γ : ℝ} (hW : (W : ℝ) = γ * (p : ℝ) ^ m) (hT : T ≤ cn)
    (hle : (m + 1) * W ≤ p ^ m * (cn - T)) :
    ((p ^ m * (cn - T) - (m + 1) * W : ℕ) : ℝ) / (p : ℝ) ^ m = cn - T - (m + 1) * γ := by
  have hp : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hT, Nat.cast_mul, hW]
  push_cast
  field_simp

theorem mem_of_witt_matrix_lem_7 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin
        N) (i ρ₀ : Fin d)
    (cn : Fin d → ℕ) (W : ℕ) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p))
    (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => aux_sym_10064 N q t + 1) (ω : AuxNs4022 N q d (aux_decl_916 N t) × Fin d → ℝ)
    (aux_sym_6643 wn aux_sym_9652 : ℝ) (h0 : ∀ ρ, ω (AuxNs4022.aux_sym_2 ρ, i) = aux_sym_6643) (hn : ω (AuxNs4022.n' ρ₀, i) = wn)
    (aux_sym_8976 : auxDef_13657 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ₀ a P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) ω aux_sym_9652)
    (hsum : ∑ ρ, cn ρ = aux_sym_9509 N q d t * aux_decl_672 N q d t) :
    wittMatrixRingHomDef_5 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ₀ cn W a P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) ω
      (((aux_sym_9509 N q d t * aux_decl_672 N q d t : ℕ) - cn ρ₀ : ℝ) * aux_sym_6643 +
        ((p ^ aux_sym_10064 N q t * (cn ρ₀ - aux_decl_672 N q d t) - (aux_sym_10064 N q t + 1) * W : ℕ) : ℝ) * (aux_sym_6643 / (p : ℝ) ^
            aux_sym_10064 N q t) +
        aux_decl_672 N q d t * wn + aux_sym_9652) := by
  have h1 := sum_prod_mem_of_finset_lem_13 ω (Finset.univ.erase ρ₀)
    (fun ρ => aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
        (AuxNs4022.aux_sym_2 ρ, i)))
    cn (fun ρ => ω (AuxNs4022.aux_sym_2 ρ, i)) (fun ρ _ => aux_mem_lem_1273 (aux_sym_10064 N q t) ω _)
  have h2 := aux_mem_lem_1803 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ι := AuxNs4022 N q d (aux_decl_916 N t) × Fin
      d) (aux_sym_10064 N q t) ω (AuxNs4022.aux_sym_2 ρ₀, i)
    (p ^ aux_sym_10064 N q t * (cn ρ₀ - aux_decl_672 N q d t) - (aux_sym_10064 N q t + 1) * W)
  have h3 := aux_mem_lem_1507 (aux_mem_lem_1273 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ι := AuxNs4022 N q d (aux_decl_916 N
      t) × Fin d) (aux_sym_10064 N q t) ω (AuxNs4022.n' ρ₀, i)) (aux_decl_672 N q d t)
  refine aux_mem_lem_1927 (le_of_eq ?_) (aux_sym_3570 (aux_sym_3570 (aux_sym_3570 h1 h2) h3) aux_sym_8976)
  have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) = ((aux_sym_9509 N q d t * aux_decl_672 N q d t : ℕ) :
      ℝ) - cn ρ₀ := by
    have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
    rw [hsum] at this
    have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ = ((aux_sym_9509 N q d t * aux_decl_672 N q d t :
        ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h' ⊢
    linarith
  simp only [h0, hn, ← Finset.sum_mul, hs]
  try push_cast
  try ring
end term

section h_step_8323
variable (N q d t u : ℕ) {R : Type} [CommRing R]

omit [Fact p.Prime] in
theorem aux_eq_lem_6840 {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X l) = X (⟨(l, 0), Nat.succ_pos m⟩ : aux_sym_384 fun _ : ι => m +
            1) ^ p ^ m := by
  rw [aux_sym_2528, aeval_X, coeff_lem_80, Nat.add_sub_cancel]
  try rfl

theorem sum_mem_of_witt_matrix_lem (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix
    (Fin N) (Fin N) R)
    (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_sym_18,
            i)) -
            (∑ ρ, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                (AuxNs4022.aux_sym_2 ρ, i))) ^
              aux_sym_9509 N q d t * aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
                      1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_sym_5344, i)) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
        (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)) := by
  have h := aux_lem_1903 N q d t u p R σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (.inr (.inr (.inl
      0))) i (aux_le_lem_1130 N q d t u)
  simpa [mvpolyMatrixDef_10, mvpolyMatrixSumDef_11, map_sub, map_mul, map_pow, map_sum, rename_X, map_X] using h

theorem mem_of_witt_matrix_lem (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q →
    Matrix (Fin N) (Fin N) R)
    (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) :
    aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.n' ρ,
            i)) -
            aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                    (AuxNs4022.aux_sym_2 ρ, i)) *
              aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
                      (AuxNs4022.aux_sym_5344, i)) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
        (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)) := by
  have h := aux_lem_1903 N q d t u p R σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (.inr (.inl
      ρ)) i (aux_le_lem_1130 N q d t u)
  simpa [mvpolyMatrixDef_10, mvpolyMatrixSumDef_11, map_sub, map_mul, rename_X, map_X] using h
end h_step_8323

end aux_sym_4781.AuxNs4098
