import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs6431
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def aux_sym_9348 (C : AuxStruct209 R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : AuxStruct209 R g :=
  ⟨C.aux_sym_7455, fun j => ((μ ^ (j : ℤ) : Rˣ) : R) • Φ (C.f j)⟩

variable {C : AuxStruct209 R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}

private theorem aux_eq_lem_6355 (μ : Rˣ) (a b : ℤ) :
    ((μ ^ a : Rˣ) : R) * ((μ ^ b : Rˣ) : R) = ((μ ^ (a + b) : Rˣ) : R) := by
  rw [← Units.val_mul, ← zpow_add]

theorem coeff_eq_lem_26 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (j : ℕ) (n : ℤ) :
    ((aux_sym_9348 C μ Φ).f j).coeff n = ((μ ^ ((j : ℤ) + n) : Rˣ) : R) * (C.f j).coeff n := by
  simp only [aux_sym_9348, HahnSeries.coeff_smul, smul_eq_mul, hcoeff, ← mul_assoc, aux_eq_lem_6355]

theorem of_coeff_lem (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    C.AuxNs4645 μ (aux_sym_9348 C μ Φ) := by
  refine ⟨rfl, fun j w => ?_⟩
  simp only [AuxStruct209.c, coeff_eq_lem_26 hcoeff, add_sub_cancel]

private theorem coeff_of_laurent_lem_6 (y : R⸨X⸩) (F : ℕ → R) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * F l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  simp only [Function.mem_support] at hl
  have h0 : y.coeff (-(l : ℤ)) ≠ 0 := left_ne_zero_of_mul hl
  have : ¬ (-(l : ℤ) < y.order) := fun h => h0 (HahnSeries.coeff_eq_zero_of_lt_order h)
  simp only [Set.mem_Iic]
  omega


theorem of_coeff_lem_6 (hC : C.AuxNs91) (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    (aux_sym_9348 C μ Φ).AuxNs91 := by
  have hgen : ∀ y ∈ Submodule.span R (Set.range C.f), Φ y ∈ Submodule.span R (Set.range (aux_sym_9348 C μ Φ).f) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      have : Φ (C.f l) = ((μ ^ (-(l : ℤ)) : Rˣ) : R) • (aux_sym_9348 C μ Φ).f l := by
        simp only [aux_sym_9348, smul_smul, aux_eq_lem_6355, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [eq_of_laurent_alg_hom_lem_27]; exact Submodule.smul_mem _ _ hx
  refine ⟨hC.card, hC.range, ?_, fun j hj => ?_, fun j hj i hi => ?_, fun i j => ?_⟩
  · simp [aux_sym_9348, hC.one]
  · simp [aux_sym_9348, hC.zero j hj]
  · rw [coeff_eq_lem_26 hcoeff, hC.aux_sym_8234 j hj i hi]
    split_ifs with h
    · subst h; simp
    · simp
  · have : (aux_sym_9348 C μ Φ).f i * (aux_sym_9348 C μ Φ).f j =
        (((μ ^ (i : ℤ) : Rˣ) : R) * ((μ ^ (j : ℤ) : Rˣ) : R)) • Φ (C.f i * C.f j) := by
      simp only [aux_sym_9348, map_mul, laurent_alg_hom_eq_lem_5]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (hgen _ (hC.mul i j))

theorem laurent_alg_hom_eq_lem_37 : C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = (aux_sym_9348 C μ Φ).ring := by
  rw [AuxStruct209.ring, AlgHom.map_adjoin, AuxStruct209.ring]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    have : (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (C.f l) = ((μ ^ (-(l : ℤ)) : Rˣ) : R) • (aux_sym_9348 C μ Φ).f l := by
      simp only [aux_sym_9348, smul_smul, aux_eq_lem_6355, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
      rfl
    rw [this]
    exact mem_of_laurent_subalgebra_lem_7 _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    exact mem_of_laurent_subalgebra_lem_7 _ _ (Algebra.subset_adjoin ⟨C.f l, ⟨l, rfl⟩, rfl⟩)

theorem of_coeff_lem_18 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h : C.AuxNs124) :
    (aux_sym_9348 C μ Φ).AuxNs124 := by
  intro j w hw
  rw [(of_coeff_lem hcoeff).2, h j w hw, mul_zero]

theorem aux_eq_lem_15396 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (n : ℤ) :
    Φ (single n 1) = ((μ ^ n : Rˣ) : R) • single n 1 := by
  ext m
  rw [hcoeff, HahnSeries.coeff_smul, HahnSeries.coeff_single]
  split_ifs with h
  · subst h; simp
  · simp

theorem of_coeff_lem_2 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h : C.AuxNs285) :
    (aux_sym_9348 C μ Φ).AuxNs285 := by
  refine ⟨?_, fun k hk h_step_5822 => ?_⟩
  · change ((μ ^ ((2 * g : ℕ) : ℤ) : Rˣ) : R) • Φ (C.f (2 * g)) = _
    rw [h.1, aux_eq_lem_15396 hcoeff, smul_smul, aux_eq_lem_6355]
    simp
  · change ((aux_sym_9348 C μ Φ).f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) = 0
    rw [coeff_eq_lem_26 hcoeff, h.2 k hk h_step_5822, mul_zero]

theorem laurent_eq_of_coeff_lem (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (y : R⸨X⸩) :
    LaurentSeries.derivative R (Φ y) = (μ : R) • Φ (LaurentSeries.derivative R y) := by
  ext m
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hcoeff, HahnSeries.coeff_smul,
    smul_eq_mul, Nat.cast_one]
  rw [zpow_add_one, Units.val_mul, zsmul_eq_mul, zsmul_eq_mul]
  ring

theorem of_laurent_coeff_lem_3 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (i : ℕ) (e : ℤ)
    (Y : R⸨X⸩) : (aux_sym_9348 C μ Φ).aux_sym_71 i (((μ ^ e : Rˣ) : R) • Φ Y) =
      ((μ ^ (e - i) : Rˣ) : R) * C.aux_sym_71 i Y := by
  have key : ∀ l : ℕ, (((μ ^ e : Rˣ) : R) • Φ Y).coeff (-(l : ℤ)) * ((aux_sym_9348 C μ Φ).f l).coeff (-(i : ℤ)) =
      ((μ ^ (e - i) : Rˣ) : R) * (Y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))) := by
    intro l
    rw [HahnSeries.coeff_smul, smul_eq_mul, hcoeff, coeff_eq_lem_26 hcoeff]
    have : ((μ ^ e : Rˣ) : R) * ((μ ^ (-(l : ℤ)) : Rˣ) : R) * ((μ ^ ((l : ℤ) + -(i : ℤ)) : Rˣ) : R) =
        ((μ ^ (e - i) : Rˣ) : R) := by
      rw [aux_eq_lem_6355, aux_eq_lem_6355]
      congr 2
      ring
    linear_combination (Y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))) * this
  unfold AuxStruct209.aux_sym_71
  rw [finsum_congr key, ← mul_finsum' _ _ (coeff_of_laurent_lem_6 Y _), HahnSeries.coeff_smul, smul_eq_mul,
    hcoeff, ← mul_assoc, aux_eq_lem_6355, ← sub_eq_add_neg]
  ring

theorem laurent_of_coeff_lem (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h' k : ℕ) :
    single (2 * g + 1 : ℤ) 1 * (aux_sym_9348 C μ Φ).f h' * LaurentSeries.derivative R ((aux_sym_9348 C μ Φ).f k) =
      ((μ ^ ((h' : ℤ) + k - 2 * g) : Rˣ) : R) •
        Φ (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f k)) := by
  have hs : (single (2 * g + 1 : ℤ) 1 : R⸨X⸩) =
      ((μ ^ (-(2 * g + 1 : ℤ)) : Rˣ) : R) • Φ (single (2 * g + 1 : ℤ) 1) := by
    rw [aux_eq_lem_15396 hcoeff, smul_smul, aux_eq_lem_6355, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  have hu : ((μ ^ ((h' : ℤ) + k - 2 * g) : Rˣ) : R) = ((μ ^ (-(2 * g + 1 : ℤ)) : Rˣ) : R) *
      (((μ ^ (h' : ℤ) : Rˣ) : R) * (((μ ^ (k : ℤ) : Rˣ) : R) * (μ : R))) := by
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add_one, ← zpow_add, ← zpow_add]
    congr 2
    ring
  conv_lhs => rw [hs]
  rw [hu]
  simp only [aux_sym_9348, map_smul, laurent_eq_of_coeff_lem hcoeff, map_mul]
  simp only [laurent_alg_hom_eq_lem_5, map_mul]
  ring

theorem eq_of_coeff_lem_8 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    (aux_sym_9348 C μ Φ).aux_sym_211 = C.aux_sym_211 := by
  unfold AuxStruct209.aux_sym_211
  set M := Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.aux_sym_7455} => C.aux_sym_71 C.top
    (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h.1))) with hM
  have hentry : (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.aux_sym_7455} => (aux_sym_9348 C μ Φ).aux_sym_71
      (aux_sym_9348 C μ Φ).top (single (2 * g + 1 : ℤ) 1 * (aux_sym_9348 C μ Φ).f h'.1 *
        LaurentSeries.derivative R ((aux_sym_9348 C μ Φ).f ((aux_sym_9348 C μ Φ).top + 2 * g - h.1)))) =
      Matrix.of fun h h' => ((μ ^ (h'.1.1 : ℤ) : Rˣ) : R) *
        (Matrix.of fun h h' => ((μ ^ (-(h.1.1 : ℤ)) : Rˣ) : R) * M h h') h h' := by
    ext h h'
    have hh : h.1.1 ≤ C.top + 2 * g := by have := h.1.isLt; omega
    simp only [Matrix.of_apply, hM, show (aux_sym_9348 C μ Φ).top = C.top from rfl]
    rw [laurent_of_coeff_lem hcoeff, of_laurent_coeff_lem_3 hcoeff, ← mul_assoc, aux_eq_lem_6355, Nat.cast_sub hh]
    congr 3
    push_cast
    ring
  change Matrix.det (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.aux_sym_7455} => _) = M.det
  rw [hentry, Matrix.det_mul_row, Matrix.det_mul_column, ← mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun x _ => by rw [aux_eq_lem_6355, add_neg_cancel, zpow_zero, Units.val_one], one_mul]

theorem aux_lem_25940 (hC : C.AuxNs91) (hΦ : auxDef_8378 μ Φ)
    (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    ∃ C' : AuxStruct209 R g, C'.AuxNs91 ∧ C.AuxNs4645 μ C' ∧ C.AuxNs199 C' μ Φ ∧ C'.aux_sym_211 = C.aux_sym_211 ∧ (C.AuxNs285 → C'.AuxNs285) ∧
      (C.AuxNs124 → C'.AuxNs124) :=
  ⟨aux_sym_9348 C μ Φ, of_coeff_lem_6 hC hcoeff, of_coeff_lem hcoeff, ⟨hΦ, laurent_alg_hom_eq_lem_37⟩, eq_of_coeff_lem_8 hcoeff,
    of_coeff_lem_2 hcoeff, of_coeff_lem_18 hcoeff⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs6431
