import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936CriterionSubmoduleNeCard
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50
import Reductions.SchemesCurves.SchemesCurvesNs936ProdMemIdeal

open scoped TensorProduct

namespace SchemesCurvesNs936
namespace SchemesCurvesNs228

section h_step_hyp_51254

private theorem submodule_mem_of_ideal_lem_10 {A : Type*} [CommRing A] (I J : Ideal A) (u : A)
    (hu : u ∈ I * J) (h_mem_hyp_2420 : u ∈ J) :
    (⟨u, h_mem_hyp_2420⟩ : (J : Submodule A A)) ∈ I • (⊤ : Submodule A (J : Submodule A A)) := by
  classical
  have key : ∀ a ∈ I * J, a ∈ J ∧ ∀ h : a ∈ J,
      (⟨a, h⟩ : (J : Submodule A A)) ∈ I • (⊤ : Submodule A (J : Submodule A A)) := by
    intro a ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro c hc y hy
      refine ⟨Ideal.mul_mem_left _ _ hy, fun h => ?_⟩
      have heq : (⟨c * y, h⟩ : (J : Submodule A A)) = c • (⟨y, hy⟩ : (J : Submodule A A)) := by
        apply Subtype.ext
        simp only [Submodule.coe_smul, smul_eq_mul]
      rw [heq]
      exact Submodule.smul_mem_smul hc Submodule.mem_top
    · rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
      refine ⟨Ideal.add_mem _ hx1 hy1, fun h => ?_⟩
      have heq : (⟨x + y, h⟩ : (J : Submodule A A))
          = (⟨x, hx1⟩ : (J : Submodule A A)) + ⟨y, hy1⟩ := by
        apply Subtype.ext
        simp only [Submodule.coe_add]
      rw [heq]
      exact Submodule.add_mem _ (hx2 hx1) (hy2 hy1)
  exact (key u hu).2 h_mem_hyp_2420

private theorem matrix_linear_eq_zero_of_ideal_submodule_lem_2 {A : Type*} [CommRing A] [IsLocalRing A]
    (J : Ideal A) (u : (J : Submodule A A))
    (hu : (u : A) ∈ IsLocalRing.maximalIdeal A * J) :
    (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] u = 0 := by
  classical
  have h_supp_sum_mem_hyp_8 : u ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A (J : Submodule A A)) := by
    have := submodule_mem_of_ideal_lem_10 (IsLocalRing.maximalIdeal A) J (u : A) hu u.2
    simpa using this
  refine Submodule.smul_induction_on h_supp_sum_mem_hyp_8 ?_ ?_
  · intro c hc t _
    have hc0 : c • (1 : IsLocalRing.ResidueField A) = 0 := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq,
        IsLocalRing.residue_eq_zero_iff]
      exact hc
    rw [← TensorProduct.smul_tmul, hc0, TensorProduct.zero_tmul]
  · intro x y hx hy
    rw [TensorProduct.tmul_add, hx, hy, add_zero]

private theorem ideal_mem_of_submodule_lem_6 {A : Type*} [CommRing A] [IsLocalRing A]
    (J : Ideal A) (j : (J : Submodule A A))
    (h : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] j = 0) :
    (j : A) ∈ IsLocalRing.maximalIdeal A * J := by
  classical
  let P : Submodule A (J : Submodule A A) :=
    IsLocalRing.maximalIdeal A • (⊤ : Submodule A (J : Submodule A A))
  let g : A →ₗ[A] ((J : Submodule A A) →ₗ[A] ((J : Submodule A A) ⧸ P)) :=
    { toFun := fun a => a • P.mkQ
      map_add' := fun a b => by rw [add_smul]
      map_smul' := fun c a => by
        show (c * a) • P.mkQ = c • (a • P.mkQ)
        rw [mul_smul] }
  have hg0 : ∀ a ∈ IsLocalRing.maximalIdeal A, g a = 0 := by
    intro a ha
    ext u
    show (a • P.mkQ) u = 0
    rw [LinearMap.smul_apply, ← map_smul, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.smul_mem_smul ha Submodule.mem_top)
  have h_step_hyp_13042 : ∀ a b : A,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) a
        = Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) b → g a = g b := by
    intro a b hab
    have hmem : a - b ∈ IsLocalRing.maximalIdeal A := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hab, sub_self]
    have h0 := hg0 _ hmem
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  let inv : IsLocalRing.ResidueField A → A :=
    Function.surjInv (Ideal.Quotient.mk_surjective (I := IsLocalRing.maximalIdeal A))
  have hinv : ∀ c : IsLocalRing.ResidueField A,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (inv c) = c :=
    fun c => Function.surjInv_eq
      (Ideal.Quotient.mk_surjective (I := IsLocalRing.maximalIdeal A)) c
  let matrixLinearDef_486 : IsLocalRing.ResidueField A →ₗ[A]
      ((J : Submodule A A) →ₗ[A] ((J : Submodule A A) ⧸ P)) :=
    { toFun := fun c => g (inv c)
      map_add' := by
        intro c d
        have hh : Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (inv (c + d))
            = Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (inv c + inv d) := by
          rw [hinv, map_add, hinv, hinv]
          rfl
        rw [h_step_hyp_13042 _ _ hh, map_add]
      map_smul' := by
        intro a c
        have hh : Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (inv (a • c))
            = Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (a * inv c) := by
          rw [hinv, map_mul, hinv, Algebra.smul_def,
            IsLocalRing.ResidueField.algebraMap_eq]
          rfl
        show g (inv (a • c)) = a • g (inv c)
        rw [h_step_hyp_13042 _ _ hh, ← smul_eq_mul, map_smul] }
  have hT : (TensorProduct.lift matrixLinearDef_486) ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] j) = P.mkQ j := by
    show g (inv 1) j = P.mkQ j
    have hh : Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (inv 1)
        = Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (1 : A) := by
      rw [hinv, map_one]
      rfl
    rw [h_step_hyp_13042 _ _ hh]
    show ((1 : A) • P.mkQ) j = P.mkQ j
    rw [one_smul]
  have witt_subspace_eq_zero_lem_174 : P.mkQ j = 0 := by
    rw [← hT, h, map_zero]
  have h_step_hyp_2880 : j ∈ P := by
    have := witt_subspace_eq_zero_lem_174
    rw [Submodule.mkQ_apply] at this
    exact (Submodule.Quotient.mk_eq_zero _).mp this
  refine Submodule.smul_induction_on h_step_hyp_2880 ?_ ?_
  · intro c hc t _
    show ((c • t : (J : Submodule A A)) : A) ∈ _
    rw [Submodule.coe_smul, smul_eq_mul]
    exact Ideal.mul_mem_mul hc t.2
  · intro x y hx hy
    show ((x + y : (J : Submodule A A)) : A) ∈ _
    rw [Submodule.coe_add]
    exact Ideal.add_mem _ hx hy

private theorem ideal_mem_lem_38 (k : Type*) [CommRing k] (A : Type*)
    [CommRing A] [Algebra k A] [IsLocalRing A] (J : Ideal A)
    (h_step_hyp_51740 : J ≤ IsLocalRing.maximalIdeal A) [Algebra.FormallySmooth k (A ⧸ J)] :
    ∃ w : A → A,
      (∀ a : A, a - w a ∈ J) ∧
      (∀ a b : A, w a + w b - w (a + b) ∈ IsLocalRing.maximalIdeal A * J) ∧
      (∀ (c : k) (a : A), c • w a - w (c • a) ∈ IsLocalRing.maximalIdeal A * J) ∧
      (∀ a b : A, w a * w b - w (a * b) ∈ IsLocalRing.maximalIdeal A * J) ∧
      (∀ a : A, a ∈ J → w a ∈ IsLocalRing.maximalIdeal A * J) := by
  classical
  have h_card_le_hyp_190 : IsLocalRing.maximalIdeal A * J ≤ J := Ideal.mul_le_right
  have hsq : ∀ a ∈ IsLocalRing.maximalIdeal A * J, (Ideal.Quotient.mkₐ k J) a = 0 := by
    intro a ha
    rw [Ideal.Quotient.mkₐ_eq_mk]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (h_card_le_hyp_190 ha)
  obtain ⟨ρ, h_step_hyp_28696⟩ : ∃ ρ : (A ⧸ IsLocalRing.maximalIdeal A * J) →ₐ[k] (A ⧸ J),
      ∀ a : A, ρ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A * J) a)
        = Ideal.Quotient.mk J a := by
    refine ⟨Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal A * J)
      (Ideal.Quotient.mkₐ k J) hsq, fun a => ?_⟩
    show (Ideal.Quotient.mkₐ k J) a = Ideal.Quotient.mk J a
    rw [Ideal.Quotient.mkₐ_eq_mk]
  have h_surj_hyp_46 : Function.Surjective ρ := by
    intro c
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := J) c
    exact ⟨Ideal.Quotient.mk _ a, by rw [h_step_hyp_28696 a]; exact ha⟩
  have h_step_hyp_51736 : RingHom.ker (ρ : (A ⧸ IsLocalRing.maximalIdeal A * J) →+* (A ⧸ J)) ^ 2 = ⊥ := by
    have matrix_linear_eq_lem_5150 : RingHom.ker (ρ : (A ⧸ IsLocalRing.maximalIdeal A * J) →+* (A ⧸ J)) ^ 2
        = RingHom.ker (ρ : (A ⧸ IsLocalRing.maximalIdeal A * J) →+* (A ⧸ J))
          * RingHom.ker (ρ : (A ⧸ IsLocalRing.maximalIdeal A * J) →+* (A ⧸ J)) := pow_two _
    rw [matrix_linear_eq_lem_5150]
    refine le_antisymm ?_ bot_le
    rw [Ideal.mul_le]
    intro u hu v core_arithmetic_eq_lem_15176
    have hu' : ρ u = 0 := RingHom.mem_ker.mp hu
    have hv' : ρ v = 0 := RingHom.mem_ker.mp core_arithmetic_eq_lem_15176
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    have ha : a ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← h_step_hyp_28696 a]
      exact hu'
    have hb : b ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← h_step_hyp_28696 b]
      exact hv'
    refine (Submodule.mem_bot _).mpr ?_
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mul_mono h_step_hyp_51740 (le_refl J)) (Ideal.mul_mem_mul ha hb)
  obtain ⟨σ, hσ⟩ : ∃ σ : (A ⧸ J) →ₐ[k] (A ⧸ IsLocalRing.maximalIdeal A * J),
      ∀ c, ρ (σ c) = c := by
    refine ⟨Algebra.FormallySmooth.liftOfSurjective
      (AlgHom.id k (A ⧸ J)) ρ h_surj_hyp_46 ⟨2, h_step_hyp_51736⟩, fun c => ?_⟩
    have h := Algebra.FormallySmooth.comp_liftOfSurjective
      (AlgHom.id k (A ⧸ J)) ρ h_surj_hyp_46 ⟨2, h_step_hyp_51736⟩
    have h2 := DFunLike.congr_fun h c
    simpa using h2
  obtain ⟨w, hw⟩ : ∃ w : A → A, ∀ a : A,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal A * J) (w a)
        = σ (Ideal.Quotient.mk J a) := by
    refine ⟨fun a => Function.surjInv Ideal.Quotient.mk_surjective
      (σ (Ideal.Quotient.mk J a)), fun a => ?_⟩
    exact Function.surjInv_eq Ideal.Quotient.mk_surjective _
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, ← h_step_hyp_28696 (w a), hw a,
      hσ (Ideal.Quotient.mk J a)]
  · intro a b
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, hw a, hw b, hw (a + b), map_add,
      map_add, sub_self]
  · intro c a
    have hres : Ideal.Quotient.mk J (c • a) = c • Ideal.Quotient.mk J a := by
      rw [← Ideal.Quotient.mkₐ_eq_mk k J, map_smul]
    have artin_galois_eq_lem_782 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal A * J) (c • w a)
        = c • Ideal.Quotient.mk (IsLocalRing.maximalIdeal A * J) (w a) := by
      rw [← Ideal.Quotient.mkₐ_eq_mk k (IsLocalRing.maximalIdeal A * J), map_smul]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hw (c • a), artin_galois_eq_lem_782, hres, map_smul, hw a,
      sub_self]
  · intro a b
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hw a, hw b, hw (a * b), map_mul,
      map_mul, sub_self]
  · intro a ha
    have hres : Ideal.Quotient.mk J a = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr ha
    rw [← Ideal.Quotient.eq_zero_iff_mem, hw a, hres, map_zero]

private theorem ideal_mem_lem_248 (k : Type*) [CommRing k] (A : Type*)
    [CommRing A] [Algebra k A] [IsLocalRing A] [Algebra k (IsLocalRing.ResidueField A)]
    [IsScalarTower k A (IsLocalRing.ResidueField A)]
    (J : Ideal A) (h_step_hyp_51740 : J ≤ IsLocalRing.maximalIdeal A)
    [Algebra.FormallySmooth k (A ⧸ J)]
    (x : A) (hx : x ∈ J)
    (h0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A x = 0) :
    x ∈ IsLocalRing.maximalIdeal A * J := by
  classical
  obtain ⟨w, h1, h2, h3, h4, h5⟩ := ideal_mem_lem_38 k A J h_step_hyp_51740
  have h_card_le_hyp_190 : IsLocalRing.maximalIdeal A * J ≤ J := Ideal.mul_le_right
  have h_le_hyp_4674 : J * J ≤ IsLocalRing.maximalIdeal A * J := Ideal.mul_mono h_step_hyp_51740 (le_refl J)
  have h_step_hyp_35740 : ∀ a b : A,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          (⟨a + b - w (a + b), h1 (a + b)⟩ : (J : Submodule A A))
        = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (⟨a - w a, h1 a⟩ : (J : Submodule A A))
          + (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            (⟨b - w b, h1 b⟩ : (J : Submodule A A)) := by
    intro a b
    have hsplit : (⟨a + b - w (a + b), h1 (a + b)⟩ : (J : Submodule A A))
        = ((⟨a - w a, h1 a⟩ : (J : Submodule A A)) + ⟨b - w b, h1 b⟩)
          + ⟨w a + w b - w (a + b), h_card_le_hyp_190 (h2 a b)⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_add]
      ring
    rw [hsplit, TensorProduct.tmul_add, TensorProduct.tmul_add,
      matrix_linear_eq_zero_of_ideal_submodule_lem_2 J
        (⟨w a + w b - w (a + b), h_card_le_hyp_190 (h2 a b)⟩ : (J : Submodule A A)) (h2 a b), add_zero]
  have h_eq_hyp_9468 : ∀ (c : k) (u : (J : Submodule A A)),
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] ((algebraMap k A c) • u)
        = c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] u) := by
    intro c u
    rw [TensorProduct.tmul_smul]
    exact (algebra_compatible_smul A c
      ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] u)).symm
  have h_step_hyp_25326 : ∀ (c : k) (a : A),
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          (⟨c • a - w (c • a), h1 (c • a)⟩ : (J : Submodule A A))
        = (RingHom.id k) c •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            (⟨a - w a, h1 a⟩ : (J : Submodule A A))) := by
    intro c a
    show (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        (⟨c • a - w (c • a), h1 (c • a)⟩ : (J : Submodule A A))
      = c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          (⟨a - w a, h1 a⟩ : (J : Submodule A A)))
    have hsplit : (⟨c • a - w (c • a), h1 (c • a)⟩ : (J : Submodule A A))
        = (algebraMap k A c) • (⟨a - w a, h1 a⟩ : (J : Submodule A A))
          + ⟨c • w a - w (c • a), h_card_le_hyp_190 (h3 c a)⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
      rw [Algebra.smul_def c a, Algebra.smul_def c (w a)]
      ring
    rw [← h_eq_hyp_9468 c (⟨a - w a, h1 a⟩ : (J : Submodule A A)), hsplit, TensorProduct.tmul_add,
      matrix_linear_eq_zero_of_ideal_submodule_lem_2 J
        (⟨c • w a - w (c • a), h_card_le_hyp_190 (h3 c a)⟩ : (J : Submodule A A)) (h3 c a), add_zero]
  let h_step_hyp_16696 : A →ₗ[k] (IsLocalRing.ResidueField A ⊗[A] (J : Submodule A A)) :=
    { toFun := fun a => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        (⟨a - w a, h1 a⟩ : (J : Submodule A A))
      map_add' := h_step_hyp_35740
      map_smul' := h_step_hyp_25326 }
  have h_eq_hyp_9710 : ∀ a b : A, h_step_hyp_16696 (a * b) = a • h_step_hyp_16696 b + b • h_step_hyp_16696 a := by
    intro a b
    show (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        (⟨a * b - w (a * b), h1 (a * b)⟩ : (J : Submodule A A))
      = a • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          (⟨b - w b, h1 b⟩ : (J : Submodule A A)))
        + b • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          (⟨a - w a, h1 a⟩ : (J : Submodule A A)))
    rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_add]
    have h_eq_hyp_9752 : (a * b - w (a * b)) - (a * (b - w b) + b * (a - w a))
        ∈ IsLocalRing.maximalIdeal A * J := by
      have heq : (a * b - w (a * b)) - (a * (b - w b) + b * (a - w a))
          = -((a - w a) * (b - w b)) + (w a * w b - w (a * b)) := by ring
      rw [heq]
      exact Submodule.add_mem _ (neg_mem (h_le_hyp_4674 (Ideal.mul_mem_mul (h1 a) (h1 b)))) (h4 a b)
    have hsplit : (⟨a * b - w (a * b), h1 (a * b)⟩ : (J : Submodule A A))
        = (a • (⟨b - w b, h1 b⟩ : (J : Submodule A A))
            + b • (⟨a - w a, h1 a⟩ : (J : Submodule A A)))
          + ⟨(a * b - w (a * b)) - (a * (b - w b) + b * (a - w a)), h_card_le_hyp_190 h_eq_hyp_9752⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
      ring
    rw [hsplit, TensorProduct.tmul_add,
      matrix_linear_eq_zero_of_ideal_submodule_lem_2 J
        (⟨(a * b - w (a * b)) - (a * (b - w b) + b * (a - w a)), h_card_le_hyp_190 h_eq_hyp_9752⟩ :
          (J : Submodule A A)) h_eq_hyp_9752, add_zero]
  obtain ⟨h_step_hyp_26766, h_step_hyp_57712⟩ : ∃ D : Derivation k A
      (IsLocalRing.ResidueField A ⊗[A] (J : Submodule A A)),
      ∀ a : A, D a = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        (⟨a - w a, h1 a⟩ : (J : Submodule A A)) :=
    ⟨Derivation.mk' h_step_hyp_16696 h_eq_hyp_9710, fun a => rfl⟩
  have h_coeff_ne_zero_hyp_14 : h_step_hyp_26766 x = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      (⟨x, hx⟩ : (J : Submodule A A)) := by
    rw [h_step_hyp_57712 x]
    have hsplit : (⟨x, hx⟩ : (J : Submodule A A))
        = (⟨x - w x, h1 x⟩ : (J : Submodule A A)) + ⟨w x, h_card_le_hyp_190 (h5 x hx)⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_add]
      ring
    rw [hsplit, TensorProduct.tmul_add,
      matrix_linear_eq_zero_of_ideal_submodule_lem_2 J (⟨w x, h_card_le_hyp_190 (h5 x hx)⟩ : (J : Submodule A A))
        (h5 x hx), add_zero]
  have matrixLinearDef_1242 := congrArg (fun z => (h_step_hyp_26766.liftKaehlerDifferential.liftBaseChange
    (IsLocalRing.ResidueField A)) z) h0
  have h_step_hyp_52916 : h_step_hyp_26766 x = 0 := by
    simpa [LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D] using matrixLinearDef_1242
  have hfin : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (⟨x, hx⟩ : (J : Submodule A A)) = 0 := by
    rw [← h_coeff_ne_zero_hyp_14]
    exact h_step_hyp_52916
  exact ideal_mem_of_submodule_lem_6 J ⟨x, hx⟩ hfin

private theorem sum_eq_of_submodule_lem_32 {K V : Type*} [Semiring K] [AddCommMonoid V]
    [Module K V] {n : ℕ} (v : Fin n → V) (x : V)
    (hx : x ∈ Submodule.span K (Set.range v)) :
    ∃ c : Fin n → K, ∑ i, c i • v i = x := by
  classical
  let P : Submodule K V :=
    { carrier := {z : V | ∃ c : Fin n → K, ∑ i, c i • v i = z}
      add_mem' := by
        rintro a b ⟨c, rfl⟩ ⟨e, rfl⟩
        refine ⟨c + e, ?_⟩
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, add_smul]
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro t a ⟨c, rfl⟩
        refine ⟨fun i => t * c i, ?_⟩
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [smul_smul] }
  have hle : Submodule.span K (Set.range v) ≤ P := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨fun j => if j = i then (1 : K) else 0, ?_⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hni
      exact absurd (Finset.mem_univ i) hni
  exact hle hx

private theorem ideal_lin_indep_exists_lem (k : Type*) [CommRing k] (A : Type*)
    [CommRing A] [Algebra k A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra k (IsLocalRing.ResidueField A)]
    [IsScalarTower k A (IsLocalRing.ResidueField A)]
    (J : Ideal A) (h_step_hyp_51740 : J ≤ IsLocalRing.maximalIdeal A)
    [Algebra.FormallySmooth k (A ⧸ J)] :
    ∃ (c : ℕ) (y : Fin c → A), (∀ i, y i ∈ J) ∧ Ideal.span (Set.range y) = J ∧
      LinearIndependent (IsLocalRing.ResidueField A)
        (fun i : Fin c => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (y i)) := by
  classical
  obtain ⟨sF, h_ne_zero_hyp_998⟩ : J.FG := IsNoetherian.noetherian _
  have hsF : Ideal.span (↑sF : Set A) = J := h_ne_zero_hyp_998
  obtain ⟨b, h_step_hyp_51856, h_eq_hyp_8328, h_step_hyp_21046⟩ :=
    exists_linearIndependent (K := IsLocalRing.ResidueField A)
      (t := ((fun a : A => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A a) '' (↑sF : Set A)))
  have h_supp_eq_hyp_14 : b.Finite := Set.Finite.subset (Set.Finite.image _ sF.finite_toSet) h_step_hyp_51856
  have : Fintype b := h_supp_eq_hyp_14.fintype
  choose pre h_eq_hyp_2452 h_eq_hyp_7118 using fun x : b => h_step_hyp_51856 x.2
  obtain ⟨y, hy⟩ : ∃ y : Fin (Fintype.card b) → A,
      ∀ i, y i = pre ((Fintype.equivFin b).symm i) := ⟨_, fun _ => rfl⟩
  have h_eq_hyp_9734 : (fun i : Fin (Fintype.card b) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (y i))
      = fun i : Fin (Fintype.card b) =>
        ((((Fintype.equivFin b).symm i : b) : IsLocalRing.ResidueField A ⊗[A]
          KaehlerDifferential k A)) := by
    funext i
    rw [hy i]
    exact h_eq_hyp_7118 _
  have hind : LinearIndependent (IsLocalRing.ResidueField A)
      (fun i : Fin (Fintype.card b) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (y i)) := by
    rw [h_eq_hyp_9734]
    exact h_step_hyp_21046.comp _ (Fintype.equivFin b).symm.injective
  have hrange : Set.range (fun i : Fin (Fintype.card b) =>
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (y i)) = b := by
    rw [h_eq_hyp_9734]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ((Fintype.equivFin b).symm i).2
    · intro core_arithmetic_eq_lem_15176
      exact ⟨(Fintype.equivFin b) ⟨v, core_arithmetic_eq_lem_15176⟩, by simp⟩
  have h_mem_hyp_1954 : ∀ i, y i ∈ J := by
    intro i
    rw [← hsF, hy i]
    exact Submodule.subset_span (h_eq_hyp_2452 _)
  refine ⟨Fintype.card b, y, h_mem_hyp_1954, ?_, hind⟩
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact h_mem_hyp_1954 i
  · have h_eq_hyp_322 : ∀ a ∈ (↑sF : Set A),
        a ∈ Ideal.span (Set.range y) ⊔ IsLocalRing.maximalIdeal A * J := by
      intro a ha
      have haJ : a ∈ J := by
        rw [← hsF]
        exact Ideal.subset_span ha
      have hav : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A a
          ∈ Submodule.span (IsLocalRing.ResidueField A)
            (Set.range (fun i : Fin (Fintype.card b) =>
              (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
                KaehlerDifferential.D k A (y i))) := by
        rw [hrange, h_eq_hyp_8328]
        exact Submodule.subset_span ⟨a, ha, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c : Fin (Fintype.card b) → IsLocalRing.ResidueField A,
          ∑ i, c i • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
              KaehlerDifferential.D k A (y i))
            = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A a :=
        sum_eq_of_submodule_lem_32 _ _ hav
      obtain ⟨c', hc'⟩ : ∃ c' : Fin (Fintype.card b) → A,
          ∀ i, IsLocalRing.residue A (c' i) = c i := by
        have hsurj : Function.Surjective (IsLocalRing.residue A) :=
          Ideal.Quotient.mk_surjective
        choose c' hc' using fun i => hsurj (c i)
        exact ⟨c', hc'⟩
      have hsum : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (∑ i, c' i * y i)
          = ∑ i, c i • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A (y i)) := by
        rw [map_sum, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm (c' i) (y i),
          KaehlerDifferential.schemes_curves_eq_of_ideal_lem_48 k A (y i) (c' i)
            (h_step_hyp_51740 (h_mem_hyp_1954 i)), hc' i]
      have hx0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (a - ∑ i, c' i * y i) = 0 := by
        rw [map_sub, TensorProduct.tmul_sub, hsum, hc, sub_self]
      have hxm : a - ∑ i, c' i * y i ∈ J := by
        refine Submodule.sub_mem _ haJ
          (Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (h_mem_hyp_1954 i))
      have h_eq_hyp_5754 := ideal_mem_lem_248 k A J h_step_hyp_51740 _ hxm hx0
      have h_step_hyp_25334 : a = (a - ∑ i, c' i * y i) + ∑ i, c' i * y i := by ring
      rw [h_step_hyp_25334]
      refine Submodule.add_mem _ (Submodule.mem_sup_right h_eq_hyp_5754) (Submodule.mem_sup_left ?_)
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have core_arithmetic_exists_lem_630 : Ideal.span (↑sF : Set A) ≤ Ideal.span (Set.range y)
        ⊔ IsLocalRing.maximalIdeal A • J := by
      rw [Ideal.span_le]
      intro a ha
      rw [SetLike.mem_coe, Ideal.smul_eq_mul]
      exact h_eq_hyp_322 a ha
    rw [hsF] at core_arithmetic_exists_lem_630
    have h_ideal_ne_hyp_2 : (⊥ : Ideal A) ≠ ⊤ := by
      intro hcon
      have h_mem_hyp_2744 : (1 : A) ∈ (⊥ : Ideal A) := by
        rw [hcon]
        exact Submodule.mem_top
      simp at h_mem_hyp_2744
    exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) h_ideal_ne_hyp_2).ge core_arithmetic_exists_lem_630

theorem matrix_linear_prop_of_ideal_prime_lem_6 (k : Type*) [CommRing k] (S : Type*) [CommRing S]
    [Algebra k S] (q : Ideal S) [q.IsPrime] (A : Type*) [CommRing A] [Algebra S A] [Algebra k A]
    [IsScalarTower k S A] [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra k (IsLocalRing.ResidueField A)] [IsScalarTower k A (IsLocalRing.ResidueField A)]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)]
    (I : Ideal S) (hIq : I ≤ q)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : Algebra.FormallySmooth k (A ⧸ Ideal.map (algebraMap S A) I)) :
    ∃ (c : ℕ) (s : Fin c → S),
      (∀ i : Fin c, s i ∈ I) ∧
      Ideal.span (Set.range fun i : Fin c => algebraMap S A (s i)) =
        Ideal.map (algebraMap S A) I ∧
      LinearIndependent (IsLocalRing.ResidueField A)
        fun i : Fin c =>
          (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A (algebraMap S A (s i)) := by
  classical
  have := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_step_hyp_51740 : Ideal.map (algebraMap S A) I ≤ IsLocalRing.maximalIdeal A := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q A]
    exact Ideal.map_mono hIq
  obtain ⟨c, y, h_step_hyp_6362, h_eq_hyp_114, h_eq_hyp_3784⟩ :=
    ideal_lin_indep_exists_lem k A (Ideal.map (algebraMap S A) I) h_step_hyp_51740
  have hpre : ∀ i : Fin c, ∃ (t : S) (d : q.primeCompl), t ∈ I ∧
      algebraMap S A t = y i * algebraMap S A (d : S) := by
    intro i
    obtain ⟨z, hz⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl A).mp (h_step_hyp_6362 i)
    exact ⟨(z.1 : S), z.2, z.1.2, hz.symm⟩
  choose s d h_step_hyp_59778 artin_galois_eq_lem_3870 using hpre
  refine ⟨c, s, h_step_hyp_59778, ?_, ?_⟩
  · rw [← h_eq_hyp_114]
    exact ideal_eq_lem_338 y (fun i : Fin c => algebraMap S A (s i))
      (fun i : Fin c => algebraMap S A ((d i : S)))
      (fun i => IsLocalization.map_units (M := q.primeCompl) (S := A) (d i)) artin_galois_eq_lem_3870
  · have coeff_ne_zero_of_val_lem : ∀ i : Fin c,
        IsLocalRing.residue A (algebraMap S A ((d i : S))) ≠ 0 := fun i =>
      ((IsLocalization.map_units (M := q.primeCompl) (S := A) (d i)).map
        (IsLocalRing.residue A)).ne_zero
    have h_eq_hyp_9734 : (fun i : Fin c => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (s i)))
        = fun i : Fin c => IsLocalRing.residue A (algebraMap S A ((d i : S))) •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (y i)) := by
      funext i
      rw [artin_galois_eq_lem_3870 i]
      exact KaehlerDifferential.schemes_curves_eq_of_ideal_lem_48 k A (y i)
        (algebraMap S A ((d i : S))) (h_step_hyp_51740 (h_step_hyp_6362 i))
    have supp_deg_mem_lem : ((fun i : Fin c =>
          Units.mk0 (IsLocalRing.residue A (algebraMap S A ((d i : S)))) (coeff_ne_zero_of_val_lem i)) •
        fun i : Fin c => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (y i))
        = fun i : Fin c => IsLocalRing.residue A (algebraMap S A ((d i : S))) •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (y i)) := by
      funext i
      simp [Units.smul_def]
    have key := h_eq_hyp_3784.units_smul
      (fun i : Fin c => Units.mk0 (IsLocalRing.residue A (algebraMap S A ((d i : S)))) (coeff_ne_zero_of_val_lem i))
    rw [h_eq_hyp_9734, ← supp_deg_mem_lem]
    exact key

private theorem ideal_mem_lem_146 {S : Type*} [CommRing S] (G : S) (T : Type*)
    [CommRing T] [Algebra S T] [IsLocalization (Submonoid.powers G) T] (J : Ideal S) (g r x : S)
    (hG : G = g * r) (hgx : g * x ∈ J) :
    algebraMap S T x ∈ Ideal.map (algebraMap S T) J := by
  have h_det_hyp_70 : IsUnit (algebraMap S T G) :=
    IsLocalization.map_units T (⟨G, Submonoid.mem_powers G⟩ : Submonoid.powers G)
  rw [hG, map_mul] at h_det_hyp_70
  obtain ⟨u, hu⟩ := isUnit_of_mul_isUnit_left h_det_hyp_70
  have hx : algebraMap S T x = (↑u⁻¹ : T) * algebraMap S T (g * x) := by
    rw [map_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
  rw [hx]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hgx)

theorem ideal_mem_of_prime_lem_18 {S : Type*} [CommRing S] (q : Ideal S) [q.IsPrime]
    (A : Type*) [CommRing A] [Algebra S A] [IsLocalization q.primeCompl A]
    (I : Ideal S) (hI : I.FG) (x : S)
    (hx : algebraMap S A x ∈ Ideal.map (algebraMap S A) I) :
    ∃ g : S, g ∉ q ∧
      algebraMap S (Localization.Away g) x ∈
        Ideal.map (algebraMap S (Localization.Away g)) I := by
  have _hfg := hI
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl A] at hx
  obtain ⟨g, h_le_hyp_15442, hgx⟩ := hx
  exact ⟨g, h_le_hyp_15442,
    ideal_mem_lem_146 g (Localization.Away g) I g 1 x (mul_one g).symm hgx⟩

theorem ideal_eq_of_prime_lem_14 {S : Type*} [CommRing S] (q : Ideal S) [q.IsPrime]
    (A : Type*) [CommRing A] [Algebra S A] [IsLocalization q.primeCompl A]
    (I J : Ideal S) (hI : I.FG) (matrix_eq_zero_lem_168 : J.FG)
    (h : Ideal.map (algebraMap S A) I = Ideal.map (algebraMap S A) J) :
    ∃ g : S, g ∉ q ∧
      Ideal.map (algebraMap S (Localization.Away g)) I =
        Ideal.map (algebraMap S (Localization.Away g)) J := by
  classical
  obtain ⟨core_arithmetic_eq_lem_5630, h_mem_hyp_1378⟩ := hI
  obtain ⟨matrix_linear_eq_of_matrix_lem_1076, htJ⟩ := matrix_eq_zero_lem_168
  have h_step_hyp_10976 : ∀ u : S, ∃ g : S, g ∈ q.primeCompl ∧ (u ∈ I → g * u ∈ J) := by
    intro u
    by_cases hu : u ∈ I
    · have hmem : algebraMap S A u ∈ Ideal.map (algebraMap S A) J := by
        rw [← h]
        exact Ideal.mem_map_of_mem _ hu
      rw [IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl A] at hmem
      obtain ⟨g, hg, hgu⟩ := hmem
      exact ⟨g, hg, fun _ => hgu⟩
    · exact ⟨1, Submonoid.one_mem _, fun hh => absurd hh hu⟩
  have h_eq_hyp_5692 : ∀ v : S, ∃ g : S, g ∈ q.primeCompl ∧ (v ∈ J → g * v ∈ I) := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v ∈ J
    · have hmem : algebraMap S A v ∈ Ideal.map (algebraMap S A) I := by
        rw [h]
        exact Ideal.mem_map_of_mem _ core_arithmetic_eq_lem_15176
      rw [IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl A] at hmem
      obtain ⟨g, hg, h_step_hyp_15664⟩ := hmem
      exact ⟨g, hg, fun _ => h_step_hyp_15664⟩
    · exact ⟨1, Submonoid.one_mem _, fun hh => absurd hh core_arithmetic_eq_lem_15176⟩
  choose h_step_hyp_1028 h_exists_hyp_126 h_step_hyp_49682 using h_step_hyp_10976
  choose convexMeasureDef_456 h_step_hyp_36114 h_step_hyp_59842 using h_eq_hyp_5692
  let G : S := (∏ u ∈ core_arithmetic_eq_lem_5630, h_step_hyp_1028 u) * ∏ v ∈ matrix_linear_eq_of_matrix_lem_1076, convexMeasureDef_456 v
  have h_step_hyp_61138 : G ∈ q.primeCompl :=
    Submonoid.mul_mem _ (Submonoid.prod_mem _ fun u _ => h_exists_hyp_126 u)
      (Submonoid.prod_mem _ fun v _ => h_step_hyp_36114 v)
  refine ⟨G, h_step_hyp_61138, le_antisymm ?_ ?_⟩
  · rw [← h_mem_hyp_1378, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∈ core_arithmetic_eq_lem_5630 := Finset.mem_coe.mp hu
    have h_mem_hyp_2442 : u ∈ I := by
      rw [← h_mem_hyp_1378]
      exact Ideal.subset_span hu
    have h_deriv_eq_hyp_16 : G = h_step_hyp_1028 u * ((∏ z ∈ core_arithmetic_eq_lem_5630.erase u, h_step_hyp_1028 z) * ∏ v ∈ matrix_linear_eq_of_matrix_lem_1076, convexMeasureDef_456 v) := by
      show (∏ z ∈ core_arithmetic_eq_lem_5630, h_step_hyp_1028 z) * (∏ v ∈ matrix_linear_eq_of_matrix_lem_1076, convexMeasureDef_456 v) = _
      rw [← Finset.mul_prod_erase core_arithmetic_eq_lem_5630 h_step_hyp_1028 hu']
      ring
    exact ideal_mem_lem_146 G (Localization.Away G) J (h_step_hyp_1028 u)
      ((∏ z ∈ core_arithmetic_eq_lem_5630.erase u, h_step_hyp_1028 z) * ∏ v ∈ matrix_linear_eq_of_matrix_lem_1076, convexMeasureDef_456 v) u h_deriv_eq_hyp_16 (h_step_hyp_49682 u h_mem_hyp_2442)
  · rw [← htJ, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    have hv' : v ∈ matrix_linear_eq_of_matrix_lem_1076 := Finset.mem_coe.mp core_arithmetic_eq_lem_15176
    have h_step_hyp_5540 : v ∈ J := by
      rw [← htJ]
      exact Ideal.subset_span core_arithmetic_eq_lem_15176
    have h_deriv_eq_hyp_16 : G = convexMeasureDef_456 v * ((∏ u ∈ core_arithmetic_eq_lem_5630, h_step_hyp_1028 u) * ∏ z ∈ matrix_linear_eq_of_matrix_lem_1076.erase v, convexMeasureDef_456 z) := by
      show (∏ u ∈ core_arithmetic_eq_lem_5630, h_step_hyp_1028 u) * (∏ z ∈ matrix_linear_eq_of_matrix_lem_1076, convexMeasureDef_456 z) = _
      rw [← Finset.mul_prod_erase matrix_linear_eq_of_matrix_lem_1076 convexMeasureDef_456 hv']
      ring
    exact ideal_mem_lem_146 G (Localization.Away G) I (convexMeasureDef_456 v)
      ((∏ u ∈ core_arithmetic_eq_lem_5630, h_step_hyp_1028 u) * ∏ z ∈ matrix_linear_eq_of_matrix_lem_1076.erase v, convexMeasureDef_456 z) v h_deriv_eq_hyp_16 (h_step_hyp_59842 v h_step_hyp_5540)

end h_step_hyp_51254

end SchemesCurvesNs228
end SchemesCurvesNs936
