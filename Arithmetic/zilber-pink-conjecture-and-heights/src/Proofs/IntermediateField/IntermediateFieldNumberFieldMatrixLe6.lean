import Proofs.Galois.GaloisNumberFieldMatrix31

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.IntermediateFieldNumberFieldNs45
open Matrix Complex NumberField aux_sym_2832.aux_sym_7288 aux_sym_2832.aux_sym_2594
open aux_sym_2859 (aux_sym_165 aux_sym_1914 aux_sym_529 aux_sym_53 aux_sym_1065 aux_sym_4578 aux_sym_7951 Std auxDef_13887 aux_sym_8482 IsRat aux_sym_3395 aux_sym_4062 aux_decl_845 aux_sym_270)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma aux_le_lem_8442 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h : 1 ≤ a) (k : ℕ) : 1 ≤ a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; simpa using mul_le_mul' ih h

lemma le_of_complex_lem_34 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) {ζ : ℂ} {n : ℕ} (hn : 0 < n)
    (h : ζ ^ n = 1) : ν ζ ≤ 1 := by
  by_contra hc
  push_neg at hc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h2 : ν ζ ≤ ν ζ ^ (k + 1) := by
    rw [pow_succ]; simpa using mul_le_mul' (aux_le_lem_8442 hc.le k) (le_refl (ν ζ))
  have h3 : ν ζ ^ (k + 1) = 1 := by rw [← map_pow, h, map_one]
  exact absurd (hc.trans_le (h2.trans h3.le)) (lt_irrefl _)

lemma card_sum_le_of_complex_lem {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (t : Γ) (ht : AuxNs5604 ν t) {β : Type}
    [DecidableEq β] (s : Finset β) (f : β → ℂ) (B : Γ) (hB : ∀ b ∈ s, ν (f b) ≤ B) :
    ν (∑ b ∈ s, f b) ≤ t ^ s.card * B := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hc : (insert a s).card = s.card + 1 := by simp [ha]
    rw [hc]
    have h3 := ih (fun b hb => hB b (Finset.mem_insert_of_mem hb))
    have h2 : ν (f a) ≤ t ^ s.card * B :=
      (hB a (Finset.mem_insert_self a s)).trans (by simpa using mul_le_mul' (aux_le_lem_8442 ht.1 s.card) (le_refl B))
    calc ν (f a + ∑ b ∈ s, f b) ≤ t * max (ν (f a)) (ν (∑ b ∈ s, f b)) := ht.2 _ _
      _ ≤ t * (t ^ s.card * B) := mul_le_mul' (le_refl t) (max_le h2 h3)
      _ = t ^ (s.card + 1) * B := by rw [pow_succ, mul_assoc]; exact mul_left_comm _ _ _

lemma complex_eq_of_intermediate_field_lem_2 (k : IntermediateField ℚ ℂ) {κ : Type} (v : κ → ℂ) (h : aux_sym_9152 k v) :
    ∃ R : ℂ, ∀ i, ∃ c ∈ k, v i = c * R := by
  by_cases h0 : ∃ i0, v i0 ≠ 0
  · obtain ⟨i0, aux_sym_8999⟩ := h0
    exact ⟨v i0, fun i => ⟨v i / v i0, h i i0, (div_mul_cancel₀ _ aux_sym_8999).symm⟩⟩
  · push_neg at h0
    exact ⟨0, fun i => ⟨0, zero_mem k, by simp [h0 i]⟩⟩

lemma of_intermediate_field_complex_lem_17 (k : IntermediateField ℚ ℂ) {κ : Type} (v : κ → ℂ) (R : ℂ) (h : ∀ i, ∃ c ∈ k, v i = c * R) :
    aux_sym_9152 k v := by
  intro i j
  obtain ⟨ci, hci, hi⟩ := h i
  obtain ⟨aux_sym_4629, hcj, hj⟩ := h j
  rw [hi, hj]
  by_cases hR : R = 0
  · simp [hR, zero_mem]
  · rw [mul_div_mul_right _ _ hR]; exact div_mem hci hcj

lemma aux_eq_lem_9324 (a b : ℝ) : aux_sym_2859.aux_sym_2758 (a + b) = aux_sym_2859.aux_sym_2758 a * aux_sym_2859.aux_sym_2758 b := by
  unfold aux_sym_2859.aux_sym_2758; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma aux_eq_lem_13277 (a : ℝ) (n : ℕ) : aux_sym_2859.aux_sym_2758 a ^ n = aux_sym_2859.aux_sym_2758 (n * a) := by
  unfold aux_sym_2859.aux_sym_2758; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma aux_eq_lem_5074 (z : ℤ) : aux_sym_2859.aux_sym_2758 z = 1 := by
  unfold aux_sym_2859.aux_sym_2758
  rw [← Complex.exp_int_mul_two_pi_mul_I z]; congr 1; push_cast; ring

lemma aux_ne_zero_lem_796 (a : ℝ) : aux_sym_2859.aux_sym_2758 a ≠ 0 := Complex.exp_ne_zero _

lemma eq_of_matrix_lem_438 (E : Matrix ι ι ℤ) (x x' y : ι → ℝ) : aux_sym_165 E (x + x') y = aux_sym_165 E x y + aux_sym_165 E x' y := by
  unfold aux_sym_2859.aux_sym_165; rw [add_dotProduct]

lemma eq_of_matrix_lem_902 (E : Matrix ι ι ℤ) (x y y' : ι → ℝ) : aux_sym_165 E x (y + y') = aux_sym_165 E x y + aux_sym_165 E x y' := by
  unfold aux_sym_2859.aux_sym_165; rw [mulVec_add, dotProduct_add]

lemma complex_eq_of_matrix_lem_10 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) (h_step_6216 : aux_sym_4578 E J θ) (N : ℕ) (hN : 0 < N)
    (x : ι → ℤ) : ∃ (r : ι → Fin N) (u : ℂ), u ^ (2 * N) = 1 ∧ ∀ P, aux_sym_1065 E (aux_sym_53 N x) θ P = u * aux_decl_224 E θ N P r := by
  have h_step_55697 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have h_step_7190 : (0 : ℤ) < N := by exact_mod_cast hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let r : ι → Fin N := fun i => ⟨(x i % N).toNat, by
      have h1 := Int.emod_nonneg (x i) h_step_55697
      have h2 := Int.emod_lt_of_pos (x i) h_step_7190
      omega⟩
  let t : ι → ℤ := fun i => x i / N
  have hR : ∀ i, (((r i : ℕ)) : ℤ) = x i % N := fun i => Int.toNat_of_nonneg (Int.emod_nonneg _ h_step_55697)
  have hx : aux_sym_53 N x = aux_sym_53 N (fun i => ((r i : ℕ) : ℤ)) + aux_sym_529 t := by
    funext i
    show (x i : ℝ) / N = ((((r i : ℕ)) : ℤ) : ℝ) / N + ((x i / N : ℤ) : ℝ)
    rw [hR]
    have hxi : (x i : ℝ) = ((x i % N : ℤ) : ℝ) + N * ((x i / N : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv (x i) N).symm
    rw [hxi]
    field_simp
  obtain ⟨ε, hε2, hper⟩ : ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ Q, aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_529 t) Q / 2) * θ (Q + aux_sym_529 t) = ε * θ Q := by
    rcases h_step_6216.aux_sym_5201 t with hp | hp
    · exact ⟨1, by norm_num, fun Q => by simpa [aux_sym_2859.aux_sym_1065] using congrFun hp Q⟩
    · exact ⟨-1, by norm_num, fun Q => by simpa [aux_sym_2859.aux_sym_1065] using congrFun hp Q⟩
  set R : ι → ℤ := fun i => ((r i : ℕ) : ℤ) with h_step_40938
  refine ⟨r, ε * aux_sym_2859.aux_sym_2758 (-(aux_sym_165 E (aux_sym_529 t) (aux_sym_53 N R)) / 2), ?_, ?_⟩
  · obtain ⟨z0, h_step_18726⟩ : ∃ z0 : ℤ, aux_sym_165 E (aux_sym_529 t) (aux_sym_53 N R) * N = z0 := by
      refine ⟨t ⬝ᵥ E *ᵥ R, ?_⟩
      simp only [aux_sym_2859.aux_sym_165, aux_sym_2859.aux_sym_53, aux_sym_2859.aux_sym_529, dotProduct, mulVec, Matrix.map_apply]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [mul_pow, pow_mul, hε2, one_pow, one_mul, aux_eq_lem_13277]
    have : ((2 * N : ℕ) : ℝ) * (-(aux_sym_165 E (aux_sym_529 t) (aux_sym_53 N R)) / 2) = ((-z0 : ℤ) : ℝ) := by
      push_cast; rw [← h_step_18726]; ring
    rw [this, aux_eq_lem_5074]
  · intro P
    have h_step_12871 := hper (P + aux_sym_53 N R)
    show aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_53 N x) P / 2) * θ (P + aux_sym_53 N x) = _ * (aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_53 N R) P / 2) * θ (P + aux_sym_53 N R))
    rw [hx, ← add_assoc]
    have key : aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_53 N R + aux_sym_529 t) P / 2) =
        aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_529 t) (P + aux_sym_53 N R) / 2) * aux_sym_2859.aux_sym_2758 ((aux_sym_165 E (aux_sym_53 N R) P - aux_sym_165 E (aux_sym_529 t) (aux_sym_53 N R)) / 2) := by
      rw [← aux_eq_lem_9324, eq_of_matrix_lem_438, eq_of_matrix_lem_902]; congr 1; ring
    have aux_sym_4295 : aux_sym_2859.aux_sym_2758 (-(aux_sym_165 E (aux_sym_529 t) (aux_sym_53 N R)) / 2) * aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_53 N R) P / 2) =
        aux_sym_2859.aux_sym_2758 ((aux_sym_165 E (aux_sym_53 N R) P - aux_sym_165 E (aux_sym_529 t) (aux_sym_53 N R)) / 2) := by
      rw [← aux_eq_lem_9324]; congr 1; ring
    rw [key, mul_comm (aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_529 t) (P + aux_sym_53 N R) / 2)), mul_assoc, h_step_12871, ← aux_sym_4295]
    ring

lemma aux_eq_lem_16016 (h_step_33180 : ℕ) (h_step_29749 : 0 < h_step_33180) (c : ι → Fin 2) :
    aux_sym_53 (2 * h_step_33180) (fun i => (h_step_33180 : ℤ) * ((c i : ℕ) : ℤ)) = aux_sym_8482 c := by
  funext i
  have : (h_step_33180 : ℝ) ≠ 0 := by exact_mod_cast h_step_29749.ne'
  simp only [aux_sym_2859.aux_sym_53, aux_sym_2859.aux_sym_8482]
  push_cast
  field_simp

theorem aux_lem_8223 (h_step_6656 : AuxNs474) : AuxNs189 := by
  intro ι _ _ E J θ A D M p k h_step_6216 h_step_25364 h_step_22316 h_step_37681 aux_sym_7333 hM2
  obtain ⟨h_step_33180, rfl⟩ := hM2
  intro N p'
  have h_step_29749 : 0 < h_step_33180 := by omega
  have hD : 0 < D := h_step_37681.1
  have hN : 0 < N := by positivity
  obtain ⟨s, hs0, hsK⟩ := h_step_22316 (Fin 2) A D h_step_37681
  obtain ⟨y, hy⟩ : ∃ y : ι × Fin 2 → ℝ, ∀ i, y (i, 0) = 0 ∧ y (i, 1) = p i :=
    ⟨fun q => if q.2 = 1 then p q.1 else 0, fun i => by simp⟩
  have hp' : (fun i => ((D : ℝ)⁻¹ • aux_sym_4062 (aux_sym_3395 A) *ᵥ y) (i, 0)) = p' := by
    funext i
    simp only [p', Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hy, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, aux_sym_2859.aux_sym_4062, aux_sym_2859.aux_sym_3395, aux_sym_2832.aux_sym_4062, aux_sym_4933, Matrix.map_apply, Matrix.of_apply, mul_zero,
      zero_add, Finset.mul_sum]
  obtain ⟨cc, hcc⟩ := h_step_25364 (fun i => ((D : ℝ)⁻¹ • aux_sym_4062 (aux_sym_3395 A) *ᵥ y) (i, 1))
  let c1 : ι → ℤ := fun i => (h_step_33180 : ℤ) * ((cc i : ℕ) : ℤ)
  set F := aux_sym_1065 E (aux_sym_53 (2 * h_step_33180) c1) θ (fun i => ((D : ℝ)⁻¹ • aux_sym_4062 (aux_sym_3395 A) *ᵥ y) (i, 1)) with h_step_29193
  have hF : F ≠ 0 := by
    rw [h_step_29193, aux_eq_lem_16016 h_step_33180 h_step_29749 cc]
    exact mul_ne_zero (aux_ne_zero_lem_796 _) hcc
  have hsF : s * F ≠ 0 := mul_ne_zero hs0 hF
  obtain ⟨cc', h_step_35289⟩ := h_step_25364 p'
  let h_step_4007 : ι → Fin (2 * h_step_33180) := fun i => ⟨h_step_33180 * (cc' i : ℕ), by
    have h1 : (cc' i : ℕ) < 2 := (cc' i).2
    have h2 : h_step_33180 * (cc' i : ℕ) ≤ h_step_33180 * 1 := Nat.mul_le_mul_left _ (by omega)
    omega⟩
  have h_step_21166 : aux_decl_224 E θ (2 * h_step_33180) p' h_step_4007 ≠ 0 := by
    have : aux_sym_53 (2 * h_step_33180) (fun i => ((h_step_4007 i : ℕ) : ℤ)) = aux_sym_8482 cc' := by
      rw [← aux_eq_lem_16016 h_step_33180 h_step_29749 cc']
      funext i
      simp [h_step_4007]
    show aux_sym_1065 E (aux_sym_53 (2 * h_step_33180) (fun i => ((h_step_4007 i : ℕ) : ℤ))) θ p' ≠ 0
    rw [this]
    exact mul_ne_zero (aux_ne_zero_lem_796 _) h_step_35289
  obtain ⟨aux_sym_741, hca⟩ : ∃ f : (ι → Fin (2 * h_step_33180)) → ι × Fin 2 → ℤ, ∀ a i, f a (i, 0) = ((a i : ℕ) : ℤ) ∧ f a (i, 1) = c1 i :=
    ⟨fun a q => if q.2 = 1 then c1 q.1 else ((a q.1 : ℕ) : ℤ), fun a i => by simp⟩
  choose ζ X hζ hX using fun a => hsK (2 * h_step_33180) aux_sym_7333 (aux_sym_741 a)
  have h_step_12015 : ∀ a, s * (aux_decl_224 E θ (2 * h_step_33180) p' a * F) = ∑ m, ζ a m *
      (aux_sym_1065 E (aux_sym_53 N (fun i => X a m (i, 0))) θ 0 * aux_sym_1065 E (aux_sym_53 N (fun i => X a m (i, 1))) θ p) := by
    intro a
    have h := hX a y
    simp only [Fin.prod_univ_two] at h
    have e0 : (fun i => aux_sym_741 a (i, 0)) = fun i => ((a i : ℕ) : ℤ) := funext fun i => (hca a i).1
    have e1 : (fun i => aux_sym_741 a (i, 1)) = c1 := funext fun i => (hca a i).2
    have aux_sym_3129 : (fun i => y (i, 0)) = 0 := funext fun i => (hy i).1
    have aux_sym_2778 : (fun i => y (i, 1)) = p := funext fun i => (hy i).2
    rw [e0, e1, hp'] at h
    simp only [aux_sym_3129, aux_sym_2778] at h
    exact h
  let w : (ι → Fin N) × (ι → Fin N) → ℂ := fun q => aux_decl_224 E θ N p q.1 * aux_decl_224 E θ N 0 q.2
  have h_step_12338 : ∀ a m, ∃ (ρ : ℂ) (q : (ι → Fin N) × (ι → Fin N)), ρ ^ (2 * N ^ 2) = 1 ∧
      ζ a m * (aux_sym_1065 E (aux_sym_53 N (fun i => X a m (i, 0))) θ 0 * aux_sym_1065 E (aux_sym_53 N (fun i => X a m (i, 1))) θ p) = ρ * w q := by
    intro a m
    obtain ⟨aux_sym_6612, u0, hu0, h0⟩ := complex_eq_of_matrix_lem_10 E J θ h_step_6216 N hN (fun i => X a m (i, 0))
    obtain ⟨r1, u1, hu1, h1⟩ := complex_eq_of_matrix_lem_10 E J θ h_step_6216 N hN (fun i => X a m (i, 1))
    have hz : ζ a m ^ (2 * N ^ 2) = 1 := hζ a m
    have sq : ∀ u : ℂ, u ^ (2 * N) = 1 → u ^ (2 * N ^ 2) = 1 := by
      intro u hu; rw [show 2 * N ^ 2 = 2 * N * N by ring, pow_mul, hu, one_pow]
    refine ⟨ζ a m * u0 * u1, (r1, aux_sym_6612), ?_, ?_⟩
    · rw [mul_pow, mul_pow, hz, sq u0 hu0, sq u1 hu1]; simp
    · rw [h0, h1]; simp only [w]; ring
  choose ρ q hρ hq using h_step_12338
  have h_step_38987 : ∀ a, ((s * F) • aux_decl_224 E θ (2 * h_step_33180) p') a = ∑ m, ρ a m * w (q a m) := by
    intro a
    rw [Pi.smul_apply, smul_eq_mul, show s * F * aux_decl_224 E θ (2 * h_step_33180) p' a = s * (aux_decl_224 E θ (2 * h_step_33180) p' a * F) by ring,
      h_step_12015 a]
    exact Finset.sum_congr rfl fun m _ => hq a m
  have hcard : Fintype.card (ι × Fin 2 → Fin (2 * D)) = (2 * D) ^ (2 * Fintype.card ι) := by
    simp [Fintype.card_fun, Fintype.card_prod, mul_comm]
  have h_step_36575 : Le ((2 * D) ^ (2 * Fintype.card ι)) ((s * F) • aux_decl_224 E θ (2 * h_step_33180) p') w := by
    intro Γ _ ν t ht
    apply Finset.sup_le
    intro a _
    rw [h_step_38987 a, ← hcard, ← Finset.card_univ]
    refine card_sum_le_of_complex_lem ν t ht _ _ _ fun m _ => ?_
    rw [map_mul]
    calc ν (ρ a m) * ν (w (q a m)) ≤ 1 * aux_sym_225 ν w :=
          mul_le_mul' (le_of_complex_lem_34 ν (by positivity) (hρ a m))
            (Finset.le_sup (f := fun i => ν (w i)) (Finset.mem_univ (q a m)))
      _ = aux_sym_225 ν w := one_mul _
  constructor
  · intro h_step_35244 h_step_37854
    obtain ⟨h_step_4910, h_step_38512⟩ := h_step_6656.2.2 _ _ (aux_decl_224 E θ N p) (aux_decl_224 E θ N 0) h_step_35244 h_step_37854
    have hx0 : (s * F) • aux_decl_224 E θ (2 * h_step_33180) p' ≠ 0 := by
      intro h
      have := congrFun h h_step_4007
      rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact mul_ne_zero hsF h_step_21166 this
    obtain ⟨hAx, hpx⟩ := (h_step_6656.1 _ _ ((s * F) • aux_decl_224 E θ (2 * h_step_33180) p') w _ h_step_36575).2 h_step_4910 hx0
    obtain ⟨h_step_2736, h_step_1773⟩ := (h_step_6656.2.1 _ _ hAx).1 (s * F)⁻¹ (inv_ne_zero hsF)
    rw [inv_smul_smul₀ hsF] at h_step_2736 h_step_1773
    refine ⟨h_step_2736, ?_⟩
    rw [h_step_1773]
    have h_step_253 : complexDef_631 w = complexDef_631 (aux_decl_224 E θ N p) + complexDef_631 (aux_decl_224 E θ N 0) := h_step_38512
    rw [h_step_253] at hpx
    push_cast at hpx ⊢
    linarith
  · intro hex h_step_26370 h_step_12408
    have hprim : IsPrimitiveRoot (aux_sym_9078.ex (1 / ((2 * N ^ 2 : ℕ) : ℂ))) (2 * N ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)
      convert this using 1
      unfold aux_sym_9078.ex
      congr 1
      ring
    haveI : NeZero (2 * N ^ 2) := ⟨by positivity⟩
    have h_step_28315 : ∀ a m, ρ a m ∈ k := by
      intro a m
      obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one (hρ a m)
      rw [← hi]
      exact pow_mem hex i
    obtain ⟨aux_sym_6736, hR1⟩ := complex_eq_of_intermediate_field_lem_2 k _ h_step_26370
    obtain ⟨aux_sym_7579, h_step_50001⟩ := complex_eq_of_intermediate_field_lem_2 k _ h_step_12408
    choose h_step_29649 h_step_9480 h_step_16817 using hR1
    choose h_step_15108 h_step_18868 h_step_11333 using h_step_50001
    have h_step_33415 : aux_sym_9152 k ((s * F) • aux_decl_224 E θ (2 * h_step_33180) p') := by
      apply of_intermediate_field_complex_lem_17 k _ (aux_sym_6736 * aux_sym_7579)
      intro a
      refine ⟨∑ m, ρ a m * (h_step_29649 (q a m).1 * h_step_15108 (q a m).2), ?_, ?_⟩
      · exact sum_mem fun m _ => mul_mem (h_step_28315 a m) (mul_mem (h_step_9480 _) (h_step_18868 _))
      · rw [h_step_38987 a, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [w]
        rw [h_step_16817, h_step_11333]
        ring
    intro a a'
    have := h_step_33415 a a'
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hsF] at this
    exact this

end aux_sym_2832.IntermediateFieldNumberFieldNs45
