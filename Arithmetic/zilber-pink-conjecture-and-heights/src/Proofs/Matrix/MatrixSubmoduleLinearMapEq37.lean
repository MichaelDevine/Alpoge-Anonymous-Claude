import Proofs.Padic.PadicMatrixTrace

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958.AuxNs6908
open Matrix Complex aux_sym_3199 aux_sym_6671.L
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_822 aux_sym_9137 aux_sym_5808)
open Lie (aux_sym_1028)

section
variable {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] {J X Y E : A}
theorem aux_sym_9247 (j : J * J = -1) (h : J * X - X * J = (2 : K) • Y) : J * (X + (J * Y - Y * J)) = X * J := by
  refine smul_right_injective A (two_ne_zero (α := K)) ?_
  simp only [two_smul] at h ⊢
  linear_combination (norm := noncomm_ring) -(J * J * h) + J * h * J + j * (J * X) - 2 * (j * (X * J)) + (J * X) * j
theorem aux_lem_16571 (j : J * J = -1) {s : K} (s0 : s ≠ 0) (h : J * E - E * J = s • E) : E ^ 2 = 0 := by
  have a : J * E + E * J = 0 := by
    refine (smul_eq_zero_iff_right s0).1 ?_
    rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, ← h]
    linear_combination (norm := noncomm_ring) j * E - E * j
  refine (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero s0)).1 ?_
  have b : s • E ^ 2 = E * (J * E - E * J) := by rw [h, pow_two, mul_smul_comm]
  have c : s • E ^ 2 = (J * E - E * J) * E := by rw [h, pow_two, smul_mul_assoc]
  rw [mul_smul, two_smul]
  linear_combination (norm := noncomm_ring) b + c + a * E - E * a
end

variable {D : AuxStruct54} {g g' : ℕ} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_3628 g} {i : AuxNs196 g ℚ}
section
variable {K : Type} [Field K] [CharZero K]
theorem aux_mem_lem_1228 {x : aux_sym_3583 D.n ℚ} (h : x ∈ U) : (fun j => (x j : K)) ∈ AuxNs4682 U K := Submodule.subset_span ⟨x, h, rfl⟩
theorem mem_of_submodule_lem_69 {W : Submodule K (AuxNs196 g K)} (h : ∀ x ∈ U, aux_sym_4055 K (ρ x) ∈ W) : ∀ x ∈ AuxNs4682 U K, aux_sym_6249 ρ K x ∈ W :=
  (Submodule.span_le (p := W.comap (aux_sym_6249 ρ K))).2 (by
    rintro _ ⟨x, a, rfl⟩
    show aux_sym_6249 ρ K _ ∈ W
    rw [aux_eq_lem_6151]; exact h x a)
theorem aux_mem_lem_2574 : ∀ x ∈ AuxNs4682 U K, aux_sym_6249 ρ K x ∈ Algebra.adjoin K (aux_sym_4055 K '' insert i (ρ '' U)) :=
  mem_of_submodule_lem_69 (W := (Algebra.adjoin K (aux_sym_4055 K '' insert i (ρ '' U))).toSubmodule) fun x m =>
    Algebra.subset_adjoin ⟨_, .inr ⟨x, m, rfl⟩, rfl⟩
theorem aux_lem_7105 : Algebra.adjoin K (aux_sym_4055 K '' insert i (ρ '' U)) ≤ aux_sym_5053 K (aux_sym_1863 U ρ i) :=
  Algebra.adjoin_mono (Set.image_mono Algebra.subset_adjoin)
theorem complex_eq_lem_634 : aux_sym_13 U = AuxNs4682 U ℂ := by simp only [aux_sym_13, complex_eq_lem_441]
theorem aux_eq_lem_9837 (x x' : aux_sym_3583 D.n ℚ) :
    ad D.L K (fun j => (x j : K)) *ᵥ (fun j => (x' j : K)) = fun j => ((ad D.L ℚ x *ᵥ x') j : K) := by
  ext; simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem aux_lem_4699 (h : Real D U ρ y τ) : ∀ x ∈ AuxNs4682 U K, aux_sym_92 (aux_sym_6249 ρ K x) = -aux_sym_6249 ρ K x := fun x a => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    rw [aux_eq_lem_6151]
    exact (aux_eq_lem_12815 K _).symm.trans ((congrArg _ (aux_iff_lem_278.1 (h.2.2.2.1 x a).1)).trans (map_neg _ _))
  | zero => simp [aux_sym_92]
  | add _ _ _ _ p q => rw [map_add, neg_add, ← p, ← q]; simp only [aux_sym_92, transpose_add, mul_add, add_mul]
  | smul c _ _ p => rw [map_smul, ← smul_neg, ← p]; simp only [aux_sym_92, transpose_smul, mul_smul_comm, smul_mul_assoc]
theorem aux_eq_lem_11265 (h : Real D U ρ y τ) : ∀ x ∈ AuxNs4682 U K, ∀ z ∈ AuxNs4682 U K,
    aux_sym_6249 ρ K (ad D.L K x *ᵥ z) = aux_sym_6249 ρ K x * aux_sym_6249 ρ K z - aux_sym_6249 ρ K z * aux_sym_6249 ρ K x := fun x a z b => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    induction b using Submodule.span_induction with
    | mem z b =>
      obtain ⟨z, b, rfl⟩ := b
      rw [aux_eq_lem_9837, aux_eq_lem_6151, aux_eq_lem_6151, aux_eq_lem_6151, (h.2.2.2.1 x a).2 z b]
      exact (map_sub (aux_sym_4055 K) _ _).trans (by rw [map_mul, map_mul]; rfl)
    | zero => simp
    | add _ _ _ _ p q => rw [mulVec_add, map_add, map_add, p, q]; noncomm_ring
    | smul c _ _ p => rw [mulVec_smul, map_smul, map_smul, p, smul_sub, mul_smul_comm, smul_mul_assoc]
  | zero => simp [aux_eq_zero_lem_1359]
  | add _ _ _ _ p q => rw [aux_sym_5935, add_mulVec, map_add, map_add, p, q]; noncomm_ring
  | smul c _ _ p => rw [aux_sym_8511, smul_mulVec, map_smul, map_smul, p, smul_sub, mul_smul_comm, smul_mul_assoc]
end

theorem aux_decl_411 (h : Real D U ρ y τ) :
    ∀ x ∈ aux_sym_4713 U, aux_sym_822 τ * aux_sym_6249 ρ ℝ x - aux_sym_6249 ρ ℝ x * aux_sym_822 τ = (2 : ℝ) • aux_sym_6249 ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  obtain ⟨r, a, b⟩ := h.2.2.2.2
  have : r = aux_sym_6249 ρ ℝ := LinearMap.ext fun x =>
    (aux_lem_31391 (U := ⊤) (W := LinearMap.eqLocus r (aux_sym_6249 ρ ℝ))).2 (fun x _ => (a x).trans (aux_eq_lem_11698 ρ x).symm) aux_lem_29828
  exact this ▸ b

theorem aux_lem_13155 (l1 : aux_sym_9078.AuxNs382) : auxDef_6514 := fun D g U ρ y τ h x a => ⟨by
  rw [aux_eq_lem_1590, map_add, map_smul, ← aux_decl_411 h _ (aux_sym_10238 h.1.1.2.2 x a), aux_sym_9137, neg_mul, neg_neg, mul_assoc,
    aux_sym_9247 ((l1 g).1 _ h.2.1).1 (aux_decl_411 h x a), mul_neg, ← mul_assoc, aux_lem_23440, aux_lem_4699 h x a]
  noncomm_ring, aux_decl_411 h x a⟩

theorem complex_eq_lem_49 (h : Real D U ρ y τ) :
    ∀ x ∈ aux_sym_13 U, aux_sym_5816 (aux_sym_822 τ) * aux_sym_6249 ρ ℂ x - aux_sym_6249 ρ ℂ x * aux_sym_5816 (aux_sym_822 τ) = (2 : ℂ) • aux_sym_6249 ρ ℂ (D.aux_sym_905 y *ᵥ x) := fun x a => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    have e := congrArg aux_sym_5816 (aux_decl_411 h _ (aux_sym_7515 a))
    rw [map_sub, map_mul, map_mul, two_smul, map_add] at e
    rw [show D.aux_sym_905 y *ᵥ aux_sym_135 (aux_sym_8218 x) = _ from (complex_eq_lem_619 _ _).symm, complex_eq_lem_393, complex_eq_lem_393, two_smul]
    exact e
  | zero => simp
  | add _ _ _ _ p q => rw [mulVec_add, map_add, map_add, smul_add, ← p, ← q]; noncomm_ring
  | smul c _ _ p => rw [mulVec_smul, map_smul, map_smul, smul_comm, ← p, smul_sub, mul_smul_comm, smul_mul_assoc]
theorem aux_sym_7358 (h : y ∈ D.X) {x : aux_sym_3583 D.n ℂ} (e : D.aux_sym_68 y *ᵥ x = x ∨ D.pm y *ᵥ x = x) : ∃ s : ℂ, s ≠ 0 ∧ D.aux_sym_905 y *ᵥ x = s • x := by
  have h3 : D.aux_sym_905 y * D.aux_sym_905 y ^ 2 = -D.aux_sym_905 y := by
    have := congrArg aux_sym_5816 (aux_mem_lem_2605 h).1
    rw [map_pow, map_neg] at this
    rw [← pow_succ', AuxStruct54.aux_sym_905, complex_eq_lem_106]; exact this
  rcases e with e | e
  · refine ⟨I, I_ne_zero, ?_⟩
    have : D.aux_sym_905 y * D.aux_sym_68 y = I • D.aux_sym_68 y := by
      simp only [AuxStruct54.aux_sym_68, mul_neg, mul_smul_comm, mul_add, h3, ← pow_two]
      match_scalars
      · ring
      · linear_combination (2 : ℂ)⁻¹ * I_mul_I
    rw [← e, mulVec_mulVec, this, smul_mulVec]
  · refine ⟨-I, neg_ne_zero.2 I_ne_zero, ?_⟩
    have : D.aux_sym_905 y * D.pm y = -I • D.pm y := by
      simp only [AuxStruct54.pm, mul_smul_comm, mul_sub, h3, ← pow_two]
      match_scalars
      · ring
      · linear_combination (2 : ℂ)⁻¹ * I_mul_I
    rw [← e, mulVec_mulVec, this, smul_mulVec]
theorem complex_eq_of_ring_hom_lem_19 (t : ℂ ≃+* ℂ) (x : aux_sym_3583 D.n ℂ) : aux_sym_6249 ρ ℂ (t ∘ x) = t.mapMatrix (aux_sym_6249 ρ ℂ x) := by
  ext a b; simp [aux_sym_6249, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem aux_sym_6591 (l1 : aux_sym_9078.AuxNs382) (h : Real D U ρ y τ) {m : ℕ} (Φ : AuxNs196 g ℂ →ₐ[ℂ] aux_sym_5046 m ℂ) : aux_sym_1043 y U (Φ.toLinearMap ∘ₗ aux_sym_6249 ρ ℂ) :=
  fun x a => ⟨fun z b => by
    have := congrArg Φ (aux_eq_lem_11265 h x (complex_eq_lem_634.le a) z (complex_eq_lem_634.le b))
    rwa [map_sub, map_mul, map_mul] at this, fun e t => by
    obtain ⟨s, s0, e⟩ := aux_sym_7358 h.1.1.1 e
    have c := complex_eq_lem_49 h x a
    rw [e, map_smul, smul_smul] at c
    have j : aux_sym_5816 (aux_sym_822 τ) * aux_sym_5816 (aux_sym_822 τ) = -1 := by rw [← map_mul, ((l1 g).1 _ h.2.1).1, map_neg, map_one]
    show Φ (aux_sym_6249 ρ ℂ _) ^ 2 = 0
    rw [complex_eq_of_ring_hom_lem_19, ← map_pow, ← map_pow, aux_lem_16571 j (mul_ne_zero two_ne_zero s0) c, map_zero, map_zero]⟩

theorem aux_eq_lem_14582 (h : aux_sym_3254 y U ρ τ i) : ∀ m ∈ insert i (ρ '' U), aux_sym_92 m = -m := by
  rintro _ (rfl | ⟨x, a, rfl⟩)
  exacts [aux_iff_lem_278.1 h.im.2.1, aux_iff_lem_278.1 (h.re.2.2.2.1 x a).1]
theorem aux_mem_lem_1306 (h : aux_sym_3254 y U ρ τ i) : i ∈ aux_sym_4879 U ρ i := by
  rintro _ (rfl | ⟨x, a, rfl⟩)
  exacts [rfl, (h.im.2.2 x a).symm]
end aux_sym_6671.aux_sym_4958.AuxNs6908
