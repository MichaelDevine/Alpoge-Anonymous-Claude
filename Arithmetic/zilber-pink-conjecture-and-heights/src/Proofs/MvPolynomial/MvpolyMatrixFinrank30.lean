import Mathlib
import Proofs.Convex.ConvexDerivationMvpoly
import Proofs.Matrix.MatrixDetFinrank20

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188
open Matrix MvPolynomial
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672 auxDef_11963 AuxNs789 derivationSubfieldComplexDef complexDef_494 complexExpDef_21

section
variable (D : AuxStruct54)

theorem of_complex_lem_811 (c : ℂ) : D.aux_sym_8435 (fun _ => c) :=
  ⟨fun _ => c, differentiableOn_const c, fun _ _ => rfl⟩

theorem of_complex_lem_102 {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) (hg : D.aux_sym_8435 g) : D.aux_sym_8435 (fun y => f y + g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z + ψ Z, hφ.add hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

theorem of_complex_lem_156 {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) (hg : D.aux_sym_8435 g) : D.aux_sym_8435 (fun y => f y - g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z - ψ Z, hφ.sub hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

theorem of_complex_lem_756 {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) (hg : D.aux_sym_8435 g) : D.aux_sym_8435 (fun y => f y * g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z * ψ Z, hφ.mul hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

variable {D}

theorem aux_lem_25389 (M k : ℕ) : D.AuxStruct153 M k (fun _ => 0) :=
  ⟨⟨of_complex_lem_811 D 0, 0, 0, fun y _ => by simp⟩, fun γ _ y _ => by simp⟩

theorem of_complex_lem_111 {M k : ℕ} {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.AuxStruct153 M k f) (hg : D.AuxStruct153 M k g) :
    D.AuxStruct153 M k (fun y => f y + g y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  obtain ⟨⟨hg1, C', a', hC'⟩, hg2⟩ := hg
  refine ⟨⟨of_complex_lem_102 D hf1 hg1, |C| + |C'|, a + a', fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have p1 : (1 + ‖y‖) ^ a ≤ (1 + ‖y‖) ^ (a + a') := pow_le_pow_right₀ h1 (by omega)
    have p2 : (1 + ‖y‖) ^ a' ≤ (1 + ‖y‖) ^ (a + a') := pow_le_pow_right₀ h1 (by omega)
    have q0 : (0 : ℝ) ≤ (1 + ‖y‖) ^ a := by positivity
    have h_step_29482 : (0 : ℝ) ≤ (1 + ‖y‖) ^ a' := by positivity
    calc ‖f y + g y‖ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
      _ ≤ C * (1 + ‖y‖) ^ a + C' * (1 + ‖y‖) ^ a' := add_le_add (hC y hy) (hC' y hy)
      _ ≤ |C| * (1 + ‖y‖) ^ (a + a') + |C'| * (1 + ‖y‖) ^ (a + a') := add_le_add
          ((mul_le_mul_of_nonneg_right (le_abs_self C) q0).trans (mul_le_mul_of_nonneg_left p1 (abs_nonneg C)))
          ((mul_le_mul_of_nonneg_right (le_abs_self C') h_step_29482).trans (mul_le_mul_of_nonneg_left p2 (abs_nonneg C')))
      _ = (|C| + |C'|) * (1 + ‖y‖) ^ (a + a') := by ring
  · dsimp only
    rw [hf2 γ hγ y hy, hg2 γ hγ y hy]; ring

theorem of_complex_lem_384 {M k : ℕ} {f : aux_sym_3583 D.n ℝ → ℂ} (c : ℂ) (hf : D.AuxStruct153 M k f) :
    D.AuxStruct153 M k (fun y => c * f y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  refine ⟨⟨of_complex_lem_756 D (of_complex_lem_811 D c) hf1, ‖c‖ * C, a, fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg c)
  · dsimp only
    rw [hf2 γ hγ y hy]; ring

theorem of_complex_lem_656 {M k k' : ℕ} {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.AuxStruct153 M k f) (hg : D.AuxStruct153 M k' g) :
    D.AuxStruct153 M (k + k') (fun y => f y * g y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  obtain ⟨⟨hg1, C', a', hC'⟩, hg2⟩ := hg
  refine ⟨⟨of_complex_lem_756 D hf1 hg1, C * C', a + a', fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · rw [norm_mul, pow_add]
    calc ‖f y‖ * ‖g y‖ ≤ (C * (1 + ‖y‖) ^ a) * (C' * (1 + ‖y‖) ^ a') :=
          mul_le_mul (hC y hy) (hC' y hy) (norm_nonneg _) ((norm_nonneg _).trans (hC y hy))
      _ = C * C' * ((1 + ‖y‖) ^ a * (1 + ‖y‖) ^ a') := by ring
  · dsimp only
    rw [hf2 γ hγ y hy, hg2 γ hγ y hy, pow_add]; ring

theorem of_complex_lem_954 {M k : ℕ} {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.AuxStruct153 M k f) (hg : D.AuxStruct153 M k g) :
    D.AuxStruct153 M k (fun y => f y - g y) := by
  have e : (fun y => f y - g y) = fun y => f y + (-1) * g y := funext fun y => by ring
  rw [e]; exact of_complex_lem_111 hf (of_complex_lem_384 (-1) hg)

theorem sum_mem_of_complex_finset_lem_27 {M k : ℕ} {ι : Type} (s : Finset ι) (f : ι → aux_sym_3583 D.n ℝ → ℂ) (hf : ∀ i, D.AuxStruct153 M k (f i)) :
    D.AuxStruct153 M k (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_25389 (D := D) M k
  | insert i s hi ih =>
    have e : (fun y => ∑ j ∈ insert i s, f j y) = fun y => f i y + ∑ j ∈ s, f j y :=
      funext fun y => Finset.sum_insert hi
    rw [e]; exact of_complex_lem_111 (hf i) ih

theorem of_complex_lem_827 {M k r : ℕ} {u : aux_sym_3583 D.n ℝ → Fin r → ℂ} (hu : ∀ l, D.AuxStruct153 M k (u · l)) (x : Fin r → ℂ) :
    D.AuxStruct153 M k (fun y => x ⬝ᵥ u y) := by
  show D.AuxStruct153 M k (fun y => ∑ l, x l * u y l)
  exact sum_mem_of_complex_finset_lem_27 Finset.univ (fun l y => x l * u y l) (fun l => of_complex_lem_384 (x l) (hu l))
end

theorem complex_sum_eq_lem_80 {n : ℕ} (A V : Fin n → ℂ) (hp : ∀ i j, A i * V j = A j * V i) (j₀ : Fin n)
    (hj : A j₀ ≠ 0) :
    (∑ j, V j * starRingEnd ℂ (A j)) / (∑ j, A j * starRingEnd ℂ (A j)) = V j₀ / A j₀ := by
  have hV : ∀ j, V j = V j₀ / A j₀ * A j := fun j => by
    rw [div_mul_eq_mul_div, eq_div_iff hj]; linear_combination hp j₀ j
  have hs : (∑ j, A j * starRingEnd ℂ (A j)) ≠ 0 := by
    simp_rw [Complex.mul_conj]
    rw [← Complex.ofReal_sum]
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (Complex.normSq_pos.2 hj)
      (Finset.single_le_sum (f := fun j => Complex.normSq (A j)) (fun j _ => Complex.normSq_nonneg _)
        (Finset.mem_univ j₀))))
  rw [div_eq_iff hs]
  calc ∑ j, V j * starRingEnd ℂ (A j) = ∑ j, V j₀ / A j₀ * (A j * starRingEnd ℂ (A j)) :=
        Finset.sum_congr rfl fun j _ => by rw [hV j]; ring
    _ = V j₀ / A j₀ * ∑ j, A j * starRingEnd ℂ (A j) := by rw [Finset.mul_sum]

theorem complex_eq_lem_747 (D : AuxStruct54) {n : ℕ} (H V : aux_sym_3583 D.n ℝ → Fin n → ℂ) (hH : ∀ j, D.aux_sym_8435 (H · j))
    (hV : ∀ j, D.aux_sym_8435 (V · j)) (aux_sym_8036 : ∀ y ∈ D.X, H y ≠ 0)
    (hp : ∀ y ∈ D.X, ∀ i j, H y i * V y j = H y j * V y i) :
    ∃ ψ : aux_sym_3583 D.n ℝ → ℂ, D.aux_sym_8435 ψ ∧ ∀ y ∈ D.X, ∀ j, V y j = ψ y * H y j := by
  choose φ hφ h_step_34247 using hH
  choose χ hχ h_step_39350 using hV
  replace h_step_34247 : ∀ j, ∀ y ∈ D.X, H y j = φ j (D.co D.y₀ y) := h_step_34247
  replace h_step_39350 : ∀ j, ∀ y ∈ D.X, V y j = χ j (D.co D.y₀ y) := h_step_39350
  let Φ : aux_sym_3583 D.n ℂ → ℂ := fun Z =>
    (∑ j, χ j Z * starRingEnd ℂ (φ j Z)) / (∑ j, φ j Z * starRingEnd ℂ (φ j Z))
  have key : ∀ y ∈ D.X, ∀ j₀, H y j₀ ≠ 0 → Φ (D.co D.y₀ y) = V y j₀ / H y j₀ := by
    intro y hy j₀ hj
    show (∑ j, χ j (D.co D.y₀ y) * starRingEnd ℂ (φ j (D.co D.y₀ y))) /
      (∑ j, φ j (D.co D.y₀ y) * starRingEnd ℂ (φ j (D.co D.y₀ y))) = V y j₀ / H y j₀
    simp only [← h_step_34247 _ y hy, ← h_step_39350 _ y hy]
    exact complex_sum_eq_lem_80 (H y) (V y) (hp y hy) j₀ hj
  have hex : ∀ y ∈ D.X, ∃ j, H y j ≠ 0 := fun y hy => by
    by_contra hc
    push Not at hc
    exact aux_sym_8036 y hy (funext hc)
  refine ⟨fun y => Φ (D.co D.y₀ y), ⟨Φ, ?_, fun y _ => rfl⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j₀, hj⟩ := hex y hy
    have hj' : φ j₀ (D.co D.y₀ y) ≠ 0 := by rw [← h_step_34247 j₀ y hy]; exact hj
    have hcont : ContinuousWithinAt (φ j₀) (D.co D.y₀ '' D.X) (D.co D.y₀ y) :=
      ((hφ j₀) _ ⟨y, hy, rfl⟩).continuousWithinAt
    have hd : DifferentiableWithinAt ℂ (fun Z => χ j₀ Z * (φ j₀ Z)⁻¹) (D.co D.y₀ '' D.X) (D.co D.y₀ y) :=
      ((hχ j₀) _ ⟨y, hy, rfl⟩).mul (((hφ j₀) _ ⟨y, hy, rfl⟩).inv hj')
    refine hd.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hcont.eventually_ne hj', self_mem_nhdsWithin] with Z aux_sym_5944 h_step_44884
      obtain ⟨y', hy', rfl⟩ := h_step_44884
      have h_step_6263 : H y' j₀ ≠ 0 := by rw [h_step_34247 j₀ y' hy']; exact aux_sym_5944
      rw [key y' hy' j₀ h_step_6263, div_eq_mul_inv, h_step_34247 j₀ y' hy', h_step_39350 j₀ y' hy']
    · rw [key y hy j₀ hj, div_eq_mul_inv, h_step_34247 j₀ y hy, h_step_39350 j₀ y hy]
  · intro y hy j
    obtain ⟨j₀, hj⟩ := hex y hy
    show V y j = Φ (D.co D.y₀ y) * H y j
    rw [key y hy j₀ hj, div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination hp y hy j₀ j

theorem aux_le_lem_4947 (n₀ N h_step_4579 Δ M k n r' : ℕ) (B : ℝ) (hB : 0 ≤ B) (hN : N ≤ n₀) (hde : h_step_4579 ≤ n₀)
    (h_step_53663 : M ≤ Δ) (hr' : r' ≤ Δ * M ^ N ^ 2 * (k + 1) ^ h_step_4579) :
    ((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ)) ≤
      ((Δ : ℝ) + k + n + B + 2) ^ (2 * (2 + n₀ ^ 2 + n₀) + 2) := by
  set T : ℝ := (Δ : ℝ) + k + n + B + 2 with hT
  have c1 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have c2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have aux_sym_10146 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have aux_sym_10464 : (2 : ℝ) ≤ T := by rw [hT]; linarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) ≤ T := by linarith
  have hΔ : (Δ : ℝ) ≤ T := by rw [hT]; linarith
  have hM : (M : ℝ) ≤ T := le_trans (by exact_mod_cast h_step_53663) hΔ
  have hk : (k : ℝ) + 1 ≤ T := by rw [hT]; linarith
  have hn : (n : ℝ) ≤ T := by rw [hT]; linarith
  have h_step_34827 : B ≤ T := by rw [hT]; linarith
  have h1 : (r' : ℝ) ≤ (Δ : ℝ) * (M : ℝ) ^ N ^ 2 * ((k : ℝ) + 1) ^ h_step_4579 := by exact_mod_cast hr'
  have h_step_52261 : (r' : ℝ) ≤ T ^ (1 + n₀ ^ 2 + n₀) := by
    calc (r' : ℝ) ≤ (Δ : ℝ) * (M : ℝ) ^ N ^ 2 * ((k : ℝ) + 1) ^ h_step_4579 := h1
      _ ≤ T * T ^ N ^ 2 * T ^ h_step_4579 := by gcongr
      _ ≤ T * T ^ (n₀ ^ 2) * T ^ n₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (Nat.pow_le_pow_left hN 2)) aux_sym_4786)
            (pow_le_pow_right₀ aux_sym_9572 hde) (by positivity) (by positivity)
      _ = T ^ (1 + n₀ ^ 2 + n₀) := by ring
  set e := 2 + n₀ ^ 2 + n₀ with he
  have hρ : ((n * r' : ℕ) : ℝ) ≤ T ^ e := by
    push_cast
    calc (n : ℝ) * r' ≤ T * T ^ (1 + n₀ ^ 2 + n₀) := mul_le_mul hn h_step_52261 (by positivity) aux_sym_4786
      _ = T ^ e := by rw [he]; ring
  have h_step_39840 : T ≤ T ^ e := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ e := pow_le_pow_right₀ aux_sym_9572 (by rw [he]; omega)
  have h_step_22640 : (0 : ℝ) ≤ ((n * r' : ℕ) : ℝ) := by positivity
  have aux_sym_2708 : (4 : ℝ) ≤ T ^ 2 := by nlinarith
  have h_step_21052 : (0 : ℝ) ≤ T ^ e := by positivity
  calc ((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ)) ≤ T ^ e * (T ^ 2 * T ^ e) := by
        apply mul_le_mul hρ _ (by linarith) h_step_21052
        nlinarith
    _ = T ^ (2 * e + 2) := by ring

theorem aux_lem_33344 : auxDef_9912 := by
  intro h_step_1052 n₀
  refine ⟨2 * (2 + n₀ ^ 2 + n₀) + 2, ?_⟩
  intro D r M w z Δ h_step_30864 h_step_53663 hE k r' n u h g k' S B hB0 hS hu hli hg h_step_51965 hgne hH
  have hM : 0 < M := hE.pos.2.1
  have hde : aux_decl_190 D ≤ D.n := by
    obtain ⟨β, hβ⟩ := (h_step_1052 D).1
    simpa using hβ.1.fintype_card_le_finrank
  have hr' : r' ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ aux_decl_190 D := hE.dim M k r' (fun i y => u y i) hM hu hli
  have aux_sym_3576 : ∀ j, D.AuxStruct153 M k' (g · j) := fun j => (hg j).1
  choose aux_sym_1895 aux_sym_9233 using fun j => (hg j).2
  let H : aux_sym_3583 D.n ℝ → Fin n → ℂ := fun y j => aux_sym_1895 j ⬝ᵥ u y
  have h_step_20790 : ∀ j, D.AuxStruct153 M k (H · j) := fun j => of_complex_lem_827 hu (aux_sym_1895 j)
  have aux_sym_4586 : ∀ y ∈ D.X, h y = H y := fun y hy => funext fun j => aux_sym_9233 j y hy
  have h_step_34586 : ∀ y ∈ D.X, H y ≠ 0 := fun y hy => aux_sym_4586 y hy ▸ (h_step_51965 y hy).1
  have hgs : ∀ y ∈ D.X, ∃ t : ℂ, ∀ i, g y i = t * H y i := fun y hy => by
    obtain ⟨t, ht⟩ := (h_step_51965 y hy).2
    exact ⟨t, fun i => by rw [ht, aux_sym_4586 y hy]; rfl⟩
  have aux_sym_10045 : ∀ y : S, ∃ t : ℂ, t ≠ 0 ∧ ∀ l, aux_sym_1830 B (t * u y l) := fun y => (hH y y.2).1.2
  have aux_sym_1552 : ∀ y : S, ∃ t : ℂ, (g y ≠ 0 → t ≠ 0) ∧ ∀ j, aux_sym_1830 B (t * g y j) := by
    intro y
    by_cases hy : g y = 0
    · exact ⟨0, fun h' => absurd hy h', fun j => by simpa using (aux_sym_3091.aux_sym_256 : aux_sym_1830 B 0)⟩
    · obtain ⟨_, t, ht, ht'⟩ := (hH y y.2).2 hy
      exact ⟨t, fun _ => ht, ht'⟩
  choose aux_sym_6786 h_step_20926 aux_sym_10045 using aux_sym_10045
  choose tg h_step_27522 aux_sym_1552 using aux_sym_1552
  let R : (S × Fin n × Fin n) → (Fin n × Fin r') → ℂ := fun p q =>
    (if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (aux_sym_6786 p.1 * u p.1 q.2) -
    (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (aux_sym_6786 p.1 * u p.1 q.2)
  have h_step_10338 : ∀ p q, aux_sym_1830 (B + B) (R p q) := by
    intro p q
    show aux_sym_1830 (B + B) ((if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (aux_sym_6786 p.1 * u p.1 q.2) -
      (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (aux_sym_6786 p.1 * u p.1 q.2))
    by_cases h1 : q.1 = p.2.2 <;> by_cases h2 : q.1 = p.2.1
    · have e : p.2.1 = p.2.2 := h2.symm.trans h1
      rw [if_pos h1, if_pos h2, e, sub_self]; exact aux_sym_3091.aux_sym_256
    · rw [if_pos h1, if_neg h2, zero_mul, sub_zero]; exact aux_sym_3091.mul (aux_sym_1552 _ _) (aux_sym_10045 _ _)
    · rw [if_neg h1, if_pos h2, zero_mul, zero_sub]
      simpa using aux_sym_3091.aux_sym_6061 (aux_sym_3091.mul (aux_sym_1552 p.1 p.2.2) (aux_sym_10045 p.1 q.2)) 1
    · rw [if_neg h1, if_neg h2, zero_mul, sub_zero]; exact aux_sym_3091.aux_sym_256
  let V : ((Fin n × Fin r') → ℂ) → aux_sym_3583 D.n ℝ → Fin n → ℂ := fun x y j => ∑ l, x (j, l) * u y l
  have h_step_13066 : ∀ p x, R p ⬝ᵥ x =
      tg p.1 * aux_sym_6786 p.1 * (g p.1 p.2.1 * V x p.1 p.2.2 - g p.1 p.2.2 * V x p.1 p.2.1) := by
    intro p x
    simp only [R, V, dotProduct, Fintype.sum_prod_type_right, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  let x₀ : (Fin n × Fin r') → ℂ := fun q => aux_sym_1895 q.1 q.2
  have hx₀ : ∀ p, R p ⬝ᵥ x₀ = 0 := by
    intro p
    rw [h_step_13066]
    obtain ⟨t, ht⟩ := hgs p.1 (hS.1 p.1.2)
    show tg p.1 * aux_sym_6786 p.1 * (g p.1 p.2.1 * H p.1 p.2.2 - g p.1 p.2.2 * H p.1 p.2.1) = 0
    rw [ht, ht]; ring
  have hrank : (Set.range R).finrank ℂ ≤ n * r' := by
    have := Submodule.finrank_le (Submodule.span ℂ (Set.range R))
    simpa [Set.finrank] using this
  have h_step_26873 := aux_sym_3091.aux_sym_6646 (S × Fin n × Fin n) (Fin n × Fin r') R (B + B) (n * r') (by linarith) h_step_10338 hrank x₀ hx₀
  obtain ⟨v, ⟨h_step_51284, h_step_27208⟩, y₂, hy₂, j₂, h_step_49562⟩ : ∃ v : (Fin n × Fin r') → ℂ, ((∀ p, R p ⬝ᵥ v = 0) ∧
      ∀ q, aux_sym_1830 (((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ))) (v q)) ∧ ∃ y ∈ D.X, ∃ j, V v y j ≠ 0 := by
    by_contra hc
    push Not at hc
    let Z : Submodule ℂ ((Fin n × Fin r') → ℂ) :=
      { carrier := {x | ∀ y ∈ D.X, ∀ j, V x y j = 0}
        add_mem' := by
          intro a b ha hb y hy j
          have h1 : V a y j = 0 := ha y hy j
          have h2 : V b y j = 0 := hb y hy j
          show ∑ l, (a + b) (j, l) * u y l = 0
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
        zero_mem' := by
          intro y hy j
          show ∑ l, (0 : (Fin n × Fin r') → ℂ) (j, l) * u y l = 0
          simp
        smul_mem' := by
          intro c x hx y hy j
          have h1 : V x y j = 0 := hx y hy j
          show ∑ l, (c • x) (j, l) * u y l = 0
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [show ∑ l, x (j, l) * u y l = 0 from h1, mul_zero] }
    have h0 : x₀ ∈ Z := (Submodule.span_le (p := Z)).2 (fun v aux_sym_6589 => show v ∈ Z from hc v aux_sym_6589) h_step_26873
    obtain ⟨y₁, hy₁, _⟩ := hgne
    exact h_step_34586 y₁ hy₁ (funext fun j => h0 y₁ hy₁ j)
  have h_step_26927 : ∀ y ∈ S, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    by_cases hg0 : g y = 0
    · rw [hg0]; simp
    · have h3 := h_step_51284 (⟨y, hy⟩, i, j)
      rw [h_step_13066] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero (h_step_27522 ⟨y, hy⟩ hg0) (h_step_20926 ⟨y, hy⟩))
      · exact h4
  have h_step_9898 : ∀ j, D.AuxStruct153 M k (V v · j) := fun j => of_complex_lem_827 hu (fun l => v (j, l))
  have h_step_29448 : ∀ y ∈ D.X, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    have hF : D.AuxStruct153 M (k' + k) (fun y => g y i * V v y j - g y j * V v y i) :=
      of_complex_lem_954 (of_complex_lem_656 (aux_sym_3576 i) (h_step_9898 j)) (of_complex_lem_656 (aux_sym_3576 j) (h_step_9898 i))
    exact hS.2 (k' + k) (by omega) _ hF (fun y hy => h_step_26927 y hy i j) y hy
  obtain ⟨y₁, hy₁, hg₁⟩ := hgne
  obtain ⟨l₁, hl₁⟩ : ∃ l, g y₁ l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg₁ (funext hc)
  have hm : ∀ i j, ∀ y ∈ D.X, H y i * V v y j - H y j * V v y i = 0 := by
    intro i j
    let m : aux_sym_3583 D.n ℝ → ℂ := fun y => H y i * V v y j - H y j * V v y i
    have h_step_51707 : ∀ y ∈ D.X, g y ≠ 0 → m y = 0 := by
      intro y hy hgy
      obtain ⟨t, ht⟩ := hgs y hy
      have aux_sym_9449 : t ≠ 0 := by
        rintro rfl
        exact hgy (funext fun i => by simp [ht])
      have h5 := h_step_29448 y hy i j
      rw [ht i, ht j] at h5
      have aux_sym_10106 : t * m y = 0 := by
        show t * (H y i * V v y j - H y j * V v y i) = 0
        linear_combination h5
      exact (mul_eq_zero.1 aux_sym_10106).resolve_left aux_sym_9449
    have aux_sym_6613 : ∀ y ∈ D.X, g y l₁ = (1 + m y) * g y l₁ := by
      intro y hy
      by_cases hgy : g y = 0
      · rw [hgy]; simp
      · rw [h_step_51707 y hy hgy]; ring
    have h_step_39551 : D.aux_sym_8435 (fun y => 1 + m y) := of_complex_lem_102 D (of_complex_lem_811 D 1)
      (of_complex_lem_156 D (of_complex_lem_756 D (h_step_20790 i).1.1 (h_step_9898 j).1.1) (of_complex_lem_756 D (h_step_20790 j).1.1 (h_step_9898 i).1.1))
    rcases hE.aux_sym_10814 k' (g · l₁) (g · l₁) (fun y => 1 + m y) (aux_sym_3576 l₁) (aux_sym_3576 l₁) h_step_39551 aux_sym_6613 with h0 | hc
    · exact absurd (h0 y₁ hy₁) hl₁
    · intro y hy
      have e1 : 1 + m y = 1 + m D.y₀ := hc y hy
      have e2 : 1 + m y₁ = 1 + m D.y₀ := hc y₁ hy₁
      have aux_sym_7858 : m y₁ = 0 := h_step_51707 y₁ hy₁ hg₁
      show m y = 0
      linear_combination e1 - e2 + aux_sym_7858
  obtain ⟨ψ, hψ, h_step_17533⟩ := complex_eq_lem_747 D H (V v) (fun j => (h_step_20790 j).1.1) (fun j => (h_step_9898 j).1.1) h_step_34586
    (fun y hy i j => by linear_combination hm i j y hy)
  have hH₂ : H y₂ j₂ ≠ 0 := fun h0 => h_step_49562 (by rw [h_step_17533 y₂ hy₂ j₂, h0, mul_zero])
  rcases hE.aux_sym_10814 k (V v · j₂) (H · j₂) ψ (h_step_9898 j₂) (h_step_20790 j₂) hψ (fun y hy => h_step_17533 y hy j₂) with h0 | hc
  · exact absurd (h0 y₂ hy₂) hH₂
  · refine ⟨ψ D.y₀, fun j l => v (j, l), ?_, ?_, ?_⟩
    · intro h0
      apply h_step_49562
      rw [h_step_17533 y₂ hy₂ j₂, hc y₂ hy₂, h0, zero_mul]
    · intro j l
      exact aux_sym_3091.mono (h_step_27208 (j, l)) (aux_le_lem_4947 n₀ D.n (aux_decl_190 D) Δ M k n r' B hB0 h_step_30864 (hde.trans h_step_30864) h_step_53663 hr')
    · intro y hy j
      rw [aux_sym_9233 j y hy, ← hc y hy]
      exact (h_step_17533 y hy j).symm

end aux_sym_6671.aux_sym_7188
