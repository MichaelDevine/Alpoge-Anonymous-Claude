import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204

open HahnSeries (single)

variable {R : Type} [CommRing R]

private def AuxNs673 (N : ℕ) (y : R⸨X⸩) : Prop := ∀ k : ℕ, N ≤ k → y.coeff (-(k : ℤ)) = 0

private theorem AuxNs673.mono {N N' : ℕ} {y : R⸨X⸩} (h : AuxNs673 N y) (hN : N ≤ N') :
    AuxNs673 N' y := fun k hk => h k (hN.trans hk)

private theorem AuxNs673.aux_eq_zero_lem_20 {N : ℕ} {y : R⸨X⸩} (h : AuxNs673 N y) (m : ℤ)
    (hm : m + N < 1) : y.coeff m = 0 := by
  have := h (-m).toNat (by omega)
  rwa [show (-(((-m).toNat : ℕ) : ℤ)) = m by omega] at this

private theorem exists_of_laurent_lem_3 (y : R⸨X⸩) : ∃ N, AuxNs673 N y := by
  refine ⟨(-y.order).toNat + 1, fun k hk => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  omega

private theorem of_laurent_alg_hom_lem_6 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : auxDef_8378 μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : AuxNs673 N y) : AuxNs673 N (Φ y) := fun k hk =>
  (hΦ (1 - N) y fun m hm => hy.aux_eq_zero_lem_20 m (by omega)).1 _ (by omega)

private theorem of_laurent_alg_hom_lem_20 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : auxDef_8378 μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : AuxNs673 N (Φ y)) : AuxNs673 N y := by
  intro k hk
  by_contra aux_sym_8036
  have hy0 : y ≠ 0 := fun h => aux_sym_8036 (by simp [h])
  have hle := HahnSeries.order_le_of_coeff_ne_zero aux_sym_8036
  have h1 := (hΦ y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm).2
  have h2 := hy.aux_eq_zero_lem_20 y.order (by omega)
  rw [h2, eq_comm, Units.mul_right_eq_zero, HahnSeries.coeff_order_eq_zero] at h1
  exact hy0 h1

private theorem eq_of_finset_lem_48 {g : ℕ} {G : Finset ℕ} (hG : auxDef_2399 g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

private theorem aux_lem_11069 (G : Finset ℕ) : (Set.ofPred (· ∉ G)).Infinite :=
  G.finite_toSet.infinite_compl

private theorem of_finset_lem_347 (G : Finset ℕ) (n : ℕ) : Nat.nth (· ∉ G) n ∉ G :=
  Nat.nth_mem_of_infinite (aux_lem_11069 G) n

private theorem lt_of_finset_lem_27 {g : ℕ} {G : Finset ℕ} (hG : auxDef_2399 g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [eq_of_finset_lem_48 hG]; exact a.2)

private theorem iff_of_finset_lem_41 {g : ℕ} (G : Finset ℕ) {a b : Fin g} :
    Nat.nth (· ∉ G) a = Nat.nth (· ∉ G) b ↔ a = b :=
  (Nat.nth_injective (aux_lem_11069 G)).eq_iff.trans Fin.val_inj

private theorem eq_of_finset_lem_198 {g : ℕ} {G : Finset ℕ} (hG : auxDef_2399 g G) {k : ℕ} (hk : k ∉ G)
    (aux_sym_969 : k < 2 * g) : ∃ a : Fin g, Nat.nth (· ∉ G) a = k :=
  ⟨⟨Nat.count (· ∉ G) k, eq_of_finset_lem_48 hG ▸ Nat.count_strict_mono hk aux_sym_969⟩, Nat.nth_count hk⟩

variable {g : ℕ}

private theorem aux_lem_33096 {C : AuxStruct209 R g} (hC : C.AuxNs91) : auxDef_2399 g C.aux_sym_7455 :=
  ⟨hC.card, hC.range⟩

private theorem aux_mem_lem_286 (C : AuxStruct209 R g) (l : ℕ) : C.f l ∈ C.ring :=
  Algebra.subset_adjoin (Set.mem_range_self l)

private theorem coeff_eq_lem_70 {C : AuxStruct209 R g} (hC : C.AuxNs91) {j : ℕ} (hj : j ∉ C.aux_sym_7455) :
    (C.f j).coeff (-(j : ℤ)) = 1 := by
  simp [hC.aux_sym_8234 j hj j hj]

private theorem aux_lem_20142 {C : AuxStruct209 R g} (hC : C.AuxNs91) {j N : ℕ} (hj : j ∉ C.aux_sym_7455)
    (h_step_29609 : j < N) (hN : 2 * g ≤ N) : AuxNs673 N (C.f j) := by
  intro k hk
  have hk' : k ∉ C.aux_sym_7455 := fun h => by have := (hC.range k h).2; omega
  have hjk : k ≠ j := by omega
  simp [hC.aux_sym_8234 j hj k hk', hjk]

private theorem eq_zero_of_coeff_lem {C : AuxStruct209 R g} (hB : AuxNs4260) (hC : C.AuxNs91) {y : R⸨X⸩}
    (hy : y ∈ C.ring) (h : ∀ k ∉ C.aux_sym_7455, y.coeff (-(k : ℤ)) = 0) : y = 0 := by
  rw [((hB R g C hC).1 y).1 hy]
  have : (fun l : ℕ => y.coeff (-(l : ℤ)) • C.f l) = fun _ => 0 := by
    funext l
    by_cases hl : l ∈ C.aux_sym_7455
    · rw [hC.zero l hl, smul_zero]
    · rw [h l hl, zero_smul]
  rw [this, finsum_zero]

private theorem coeff_sum_eq_of_laurent_lem_3 {C : AuxStruct209 R g} (hB : AuxNs4260) (hC : C.AuxNs91) {x : R⸨X⸩}
    (hx : x ∈ C.ring) (hxl : AuxNs673 (2 * g) x) :
    x = ∑ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.aux_sym_7455) a : ℤ)) • C.f (Nat.nth (· ∉ C.aux_sym_7455) a) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_coeff_lem hB hC (sub_mem hx (sum_mem fun a _ =>
    AuxNs3968.mem_of_laurent_subalgebra_lem_7 _ _ (aux_mem_lem_286 C _))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases aux_sym_969 : k < 2 * g
  · obtain ⟨b, rfl⟩ := eq_of_finset_lem_198 (aux_lem_33096 hC) hk aux_sym_969
    rw [Finset.sum_eq_single b, coeff_eq_lem_70 hC (of_finset_lem_347 _ _), mul_one, sub_self]
    · intro a _ hab
      rw [hC.aux_sym_8234 _ (of_finset_lem_347 _ _) _ (of_finset_lem_347 _ _), ite_eq_right, mul_zero]
      exact fun h => hab ((iff_of_finset_lem_41 _).1 h).symm
    · exact fun h => absurd (Finset.mem_univ b) h
  · rw [not_lt] at aux_sym_969
    rw [hxl k aux_sym_969, Finset.sum_eq_zero, sub_zero]
    intro a _
    rw [aux_lem_20142 hC (of_finset_lem_347 _ _) (lt_of_finset_lem_27 (aux_lem_33096 hC) a) le_rfl k aux_sym_969, mul_zero]

section AuxNs4456

variable {C : AuxStruct209 R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} {S : Finset ℕ}

private def laurentMatrixAlgHomDef (C : AuxStruct209 R g) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.aux_sym_7455) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))

private theorem det_eq_lem_79 : C.laurentMatrixDetDef Φ S = (laurentMatrixAlgHomDef C Φ S).det := rfl

private theorem coeff_sum_of_laurent_lem (hB : AuxNs4260) (hC : C.AuxNs91) {x : R⸨X⸩} (hx : x ∈ C.ring)
    (hxl : AuxNs673 (2 * g) x) (b : Fin g) :
    (Φ x).coeff (-(Nat.nth (· ∉ S) b : ℤ)) =
      ∑ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.aux_sym_7455) a : ℤ)) * laurentMatrixAlgHomDef C Φ S a b := by
  conv_lhs => rw [coeff_sum_eq_of_laurent_lem_3 hB hC hx hxl]
  rw [map_sum, HahnSeries.coeff_sum]
  simp only [AuxNs3968.eq_of_laurent_alg_hom_lem_27, HahnSeries.coeff_smul, smul_eq_mul, laurentMatrixAlgHomDef, Matrix.of_apply]

private theorem aux_iff_lem {y : R⸨X⸩} :
    y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) ↔ ∃ x ∈ C.ring, Φ x = y := by
  simp [Subalgebra.mem_map]

private theorem eq_zero_of_laurent_det_lem (hB : AuxNs4260) (hC : C.AuxNs91) (hΦ : auxDef_8378 μ Φ)
    (hS : auxDef_2399 g S) (aux_sym_6395 : IsUnit (laurentMatrixAlgHomDef C Φ S).det) {y : R⸨X⸩}
    (hy : y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩)) (h : ∀ k ∉ S, y.coeff (-(k : ℤ)) = 0) : y = 0 := by
  obtain ⟨x, hx, rfl⟩ := aux_iff_lem.1 hy
  have aux_sym_4173 : AuxNs673 (2 * g) (Φ x) := fun k hk =>
    h k fun h_step_16911 => by have := (hS.2 k h_step_16911).2; omega
  have hxl := of_laurent_alg_hom_lem_20 hΦ aux_sym_4173
  set c : Fin g → R := fun a => x.coeff (-(Nat.nth (· ∉ C.aux_sym_7455) a : ℤ)) with hc
  have hcM : Matrix.vecMul c (laurentMatrixAlgHomDef C Φ S) = 0 := by
    funext b
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, hc]
    rw [← coeff_sum_of_laurent_lem hB hC hx hxl b]
    exact h _ (of_finset_lem_347 _ _)
  have hc0 : c = 0 := by
    have := congrArg (fun v => Matrix.vecMul v (laurentMatrixAlgHomDef C Φ S)⁻¹) hcM
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ aux_sym_6395] using this
  have hca : ∀ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.aux_sym_7455) a : ℤ)) = 0 := fun a => congrFun hc0 a
  rw [coeff_sum_eq_of_laurent_lem_3 hB hC hx hxl]
  simp [hca]

private theorem laurent_alg_hom_eq_of_det_lem (hC : C.AuxNs91) (hΦ : auxDef_8378 μ Φ)
    (hS : auxDef_2399 g S) (aux_sym_6395 : IsUnit (laurentMatrixAlgHomDef C Φ S).det) (z : R⸨X⸩) :
    ∃ y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩), ∀ k ∉ S, y.coeff (-(k : ℤ)) = z.coeff (-(k : ℤ)) := by
  suffices key : ∀ d : ℕ, ∀ z : R⸨X⸩, AuxNs673 (2 * g + d) z →
      ∃ y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩), ∀ k ∉ S, y.coeff (-(k : ℤ)) = z.coeff (-(k : ℤ)) by
    obtain ⟨N, hN⟩ := exists_of_laurent_lem_3 z
    exact key N z (hN.mono (by omega))
  intro d
  induction d with
  | zero =>
    intro z hz
    set M := laurentMatrixAlgHomDef C Φ S
    set c : Fin g → R := Matrix.vecMul (fun b : Fin g => z.coeff (-(Nat.nth (· ∉ S) b : ℤ))) M⁻¹ with hc
    refine ⟨∑ a, c a • Φ (C.f (Nat.nth (· ∉ C.aux_sym_7455) a)), sum_mem fun a _ =>
      AuxNs3968.mem_of_laurent_subalgebra_lem_7 _ _ (aux_iff_lem.2 ⟨_, aux_mem_lem_286 C _, rfl⟩), fun k hk => ?_⟩
    rw [HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    by_cases aux_sym_969 : k < 2 * g
    · obtain ⟨b, rfl⟩ := eq_of_finset_lem_198 hS hk aux_sym_969
      have := congrFun (Matrix.vecMul_vecMul (fun b : Fin g => z.coeff (-(Nat.nth (· ∉ S) b : ℤ))) M⁻¹ M) b
      rw [Matrix.nonsing_inv_mul _ aux_sym_6395, Matrix.vecMul_one] at this
      rw [← this, ← hc]
      rfl
    · rw [not_lt] at aux_sym_969
      rw [hz k (by omega), Finset.sum_eq_zero]
      intro a _
      rw [of_laurent_alg_hom_lem_6 hΦ (aux_lem_20142 hC (of_finset_lem_347 _ _) (lt_of_finset_lem_27 (aux_lem_33096 hC) a) le_rfl) k aux_sym_969,
        mul_zero]
  | succ d ih =>
    intro z hz
    set j := 2 * g + d with h_step_49728
    have hj : j ∉ C.aux_sym_7455 := fun h => by have := (hC.range j h).2; omega
    have h_step_17731 := aux_lem_20142 hC hj (Nat.lt_succ_self j) (by omega)
    have hlead : (Φ (C.f j)).coeff (-(j : ℤ)) = ((μ ^ (-(j : ℤ)) : Rˣ) : R) := by
      rw [(hΦ (-(j : ℤ)) (C.f j) fun m hm => h_step_17731.aux_eq_zero_lem_20 m (by push_cast; omega)).2,
        coeff_eq_lem_70 hC hj, mul_one]
    set u := (z.coeff (-(j : ℤ)) * ((μ ^ (j : ℤ) : Rˣ) : R)) • Φ (C.f j) with hu
    have hw : AuxNs673 (2 * g + d) (z - u) := by
      intro k hk
      rw [HahnSeries.coeff_sub, hu, HahnSeries.coeff_smul, smul_eq_mul]
      rcases hk.eq_or_lt with h | h
      · rw [← h, hlead, mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          Units.val_one, mul_one, sub_self]
      · rw [hz k (by omega), of_laurent_alg_hom_lem_6 hΦ h_step_17731 k (by omega), mul_zero, sub_zero]
    obtain ⟨y, hy, hyz⟩ := ih (z - u) hw
    refine ⟨y + u, add_mem hy (AuxNs3968.mem_of_laurent_subalgebra_lem_7 _ _
      (aux_iff_lem.2 ⟨_, aux_mem_lem_286 C _, rfl⟩)), fun k hk => ?_⟩
    rw [HahnSeries.coeff_add, hyz k hk, HahnSeries.coeff_sub, sub_add_cancel]

private theorem eq_of_det_lem_21 (hB : AuxNs4260) (hC : C.AuxNs91) (hΦ : auxDef_8378 μ Φ)
    (hS : auxDef_2399 g S) (aux_sym_6395 : IsUnit (laurentMatrixAlgHomDef C Φ S).det) :
    ∃ C' : AuxStruct209 R g, C'.AuxNs91 ∧ C'.aux_sym_7455 = S ∧ C.AuxNs199 C' μ Φ := by
  set B := C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) with h_step_18648
  have hex := laurent_alg_hom_eq_of_det_lem hC hΦ hS aux_sym_6395
  have aux_sym_6647 : ∀ y ∈ B, (∀ k ∉ S, y.coeff (-(k : ℤ)) = 0) → y = 0 :=
    fun y hy h => eq_zero_of_laurent_det_lem hB hC hΦ hS aux_sym_6395 hy h
  set f' : ℕ → R⸨X⸩ := fun l => if l ∈ S then 0 else Classical.choose (hex (single (-(l : ℤ)) 1))
    with hf'
  have hmem : ∀ l, f' l ∈ B := by
    intro l
    simp only [hf']
    split_ifs
    · exact zero_mem _
    · exact (Classical.choose_spec (hex (single (-(l : ℤ)) 1))).1
  have hS0 : ∀ l ∈ S, f' l = 0 := fun l hl => by simp [hf', hl]
  have hcoeff : ∀ l ∉ S, ∀ k ∉ S, (f' l).coeff (-(k : ℤ)) = if k = l then 1 else 0 := by
    intro l hl k hk
    simp only [hf', ite_eq_right hl]
    rw [(Classical.choose_spec (hex (single (-(l : ℤ)) 1))).2 k hk, HahnSeries.coeff_single]
    by_cases aux_sym_8910 : k = l
    · subst aux_sym_8910; simp
    · rw [ite_eq_right aux_sym_8910, ite_eq_right (by omega)]
  have h_step_44473 : ∀ y ∈ B, ∀ N, AuxNs673 N y →
      y = ∑ k ∈ Finset.range N, y.coeff (-(k : ℤ)) • f' k := by
    intro y hy N hN
    rw [← sub_eq_zero]
    refine aux_sym_6647 _ (sub_mem hy (sum_mem fun k _ => AuxNs3968.mem_of_laurent_subalgebra_lem_7 _ _ (hmem k)))
      fun k hk => ?_
    have h_step_12338 : ∀ l : ℕ, y.coeff (-(l : ℤ)) * (f' l).coeff (-(k : ℤ)) =
        if k = l then y.coeff (-(k : ℤ)) else 0 := by
      intro l
      by_cases hl : l ∈ S
      · rw [hS0 l hl, HahnSeries.coeff_zero, mul_zero, ite_eq_right]
        rintro rfl
        exact hk hl
      · rw [hcoeff l hl k hk]
        split_ifs with h
        · rw [h, mul_one]
        · rw [mul_zero]
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul, h_step_12338, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · exact sub_self _
    · rw [hN k (by omega), sub_zero]
  have h_step_35653 : B = Algebra.adjoin R (Set.range f') := by
    refine le_antisymm (fun y hy => ?_) (Algebra.adjoin_le (Set.range_subset_iff.2 hmem))
    obtain ⟨N, hN⟩ := exists_of_laurent_lem_3 y
    rw [h_step_44473 y hy N hN]
    exact sum_mem fun k _ => AuxNs3968.mem_of_laurent_subalgebra_lem_7 _ _ (Algebra.subset_adjoin (Set.mem_range_self k))
  have h0 : (0 : ℕ) ∉ S := fun h => by have := (hS.2 0 h).1; omega
  refine ⟨⟨S, f'⟩, ⟨hS.1, hS.2, ?_, hS0, hcoeff, fun i j => ?_⟩, rfl, hΦ, h_step_35653⟩
  · rw [← sub_eq_zero]
    refine aux_sym_6647 _ (sub_mem (hmem 0) (one_mem _)) fun k hk => ?_
    rw [HahnSeries.coeff_sub, hcoeff 0 h0 k hk, HahnSeries.coeff_one]
    by_cases aux_sym_6142 : k = 0
    · subst aux_sym_6142; simp
    · rw [ite_eq_right aux_sym_6142, ite_eq_right (by omega), sub_zero]
  · obtain ⟨N, hN⟩ := exists_of_laurent_lem_3 (f' i * f' j)
    rw [h_step_44473 _ (mul_mem (hmem i) (hmem j)) N hN]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self k))

private theorem det_lem_13 (hB : AuxNs4260) (hC : C.AuxNs91) (hΦ : auxDef_8378 μ Φ)
    (hS : auxDef_2399 g S) {C' : AuxStruct209 R g} (hC' : C'.AuxNs91) (h_step_26686 : C'.aux_sym_7455 = S)
    (hiso : C.AuxNs199 C' μ Φ) : IsUnit (laurentMatrixAlgHomDef C Φ S).det := by
  have hex : ∀ b : Fin g, ∃ x ∈ C.ring, Φ x = C'.f (Nat.nth (· ∉ S) b) := fun b =>
    aux_iff_lem.1 (hiso.2 ▸ aux_mem_lem_286 C' _)
  choose x hx h_step_36718 using hex
  have hnot : ∀ b : Fin g, Nat.nth (· ∉ S) b ∉ C'.aux_sym_7455 := fun b => h_step_26686 ▸ of_finset_lem_347 S b
  have hxl : ∀ b, AuxNs673 (2 * g) (x b) := fun b => of_laurent_alg_hom_lem_20 hΦ
    (h_step_36718 b ▸ aux_lem_20142 hC' (hnot b) (lt_of_finset_lem_27 hS b) le_rfl)
  refine Matrix.isUnit_det_of_left_inverse
    (B := Matrix.of fun b a => (x b).coeff (-(Nat.nth (· ∉ C.aux_sym_7455) a : ℤ))) ?_
  ext b b'
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [← coeff_sum_of_laurent_lem hB hC (hx b) (hxl b) b', h_step_36718 b, hC'.aux_sym_8234 _ (hnot b) _ (hnot b'),
    Matrix.one_apply]
  by_cases h_step_51704 : b = b'
  · subst h_step_51704
    simp
  · have aux_sym_8036 : Nat.nth (· ∉ S) b' ≠ Nat.nth (· ∉ S) b := fun h => h_step_51704 ((iff_of_finset_lem_41 S).1 h).symm
    simp [h_step_51704, aux_sym_8036]

end AuxNs4456

theorem aux_lem_5258 : auxDef_3031 := by
  intro _ hB R _ g C μ Φ S hC hΦ hS
  rw [det_eq_lem_79]
  exact ⟨eq_of_det_lem_21 hB hC hΦ hS, fun ⟨C', hC', h_step_26686, hiso⟩ =>
    det_lem_13 hB hC hΦ hS hC' h_step_26686 hiso⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
