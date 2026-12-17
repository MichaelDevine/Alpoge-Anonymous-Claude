import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixDetRingHom14
import Proofs.Matrix.MatrixTraceFinrank7
import Proofs.Matrix.MatrixTraceSubmoduleEq4
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def aux_sym_9908 (a b : AuxNs196 g ℚ) (𝔩 h_step_24355 : Lie g) : Prop := ∀ A, A ∈ 𝔩 ↔ a * A * b ∈ h_step_24355

private def auxDef_2016 (c d : AuxNs196 g ℚ) (hdc : d * c = 1) (𝔩 : Lie g) : Lie g where
  carrier := {A | c * A * d ∈ 𝔩}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, mul_add, add_mul] at *
    exact add_mem hx hy
  zero_mem' := by simp
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_ofPred_eq, mul_smul_comm, smul_mul_assoc] at *
    exact 𝔩.smul_mem r hx
  lie_mem' := by
    intro x y hx hy
    have hl := 𝔩.lie_mem hx hy
    simp only [Set.mem_ofPred_eq, Ring.lie_def] at *
    convert hl using 1
    simp only [mul_sub, sub_mul, mul_assoc]
    congr 2 <;> simp only [← mul_assoc d c, hdc, one_mul, ← mul_assoc]

private lemma aux_lem_3060 (a b : AuxNs196 g ℚ) (hba : b * a = 1) (h_step_24355 : Lie g) :
    aux_sym_9908 a b (auxDef_2016 a b hba h_step_24355) h_step_24355 := fun _ => Iff.rfl

private lemma aux_lem_25416 {a b : AuxNs196 g ℚ} (hab : a * b = 1) {𝔩 h_step_24355 : Lie g}
    (h : aux_sym_9908 a b 𝔩 h_step_24355) : aux_sym_9908 b a h_step_24355 𝔩 := by
  intro B
  rw [h]
  have : a * (b * B * a) * b = B := by
    simp only [← mul_assoc, hab, one_mul]
    rw [mul_assoc, hab, mul_one]
  rw [this]

private lemma aux_lem_24495 {a b : AuxNs196 g ℚ} (hab : a * b = 1) (hba : b * a = 1) (𝔩 : Lie g) :
    ∃ h_step_24355, aux_sym_9908 a b 𝔩 h_step_24355 :=
  ⟨auxDef_2016 b a hab 𝔩, aux_lem_25416 hba (aux_lem_3060 b a hab 𝔩)⟩

private lemma aux_eq_lem_4133 (A B : AuxNs196 g ℚ) : toR (A * B) = toR A * toR B :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private lemma aux_eq_lem_11367 : toR (1 : AuxNs196 g ℚ) = 1 :=
  Matrix.map_one _ Rat.cast_zero Rat.cast_one

private lemma aux_eq_lem_12353 {a b : AuxNs196 g ℚ} (hab : a * b = 1) : toR a * toR b = 1 := by
  rw [← aux_eq_lem_4133, hab, aux_eq_lem_11367]

private lemma aux_mem_lem_2637 {a b : AuxNs196 g ℚ} {𝔩 h_step_24355 : Lie g} (h : aux_sym_9908 a b 𝔩 h_step_24355) {Y : AuxNs196 g ℝ}
    (hY : Y ∈ aux_sym_4713 𝔩) : toR a * Y * toR b ∈ aux_sym_4713 h_step_24355 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' : a * A * b ∈ h_step_24355 := (h A).1 hA
    have : toR a * A.map (Rat.cast : ℚ → ℝ) * toR b = toR (a * A * b) := by
      rw [aux_eq_lem_4133, aux_eq_lem_4133]; rfl
    rw [this]
    exact Submodule.subset_span ⟨_, hA', rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

private lemma aux_iff_lem_1374 {a b : AuxNs196 g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 h_step_24355 : Lie g}
    (h : aux_sym_9908 a b 𝔩 h_step_24355) (Y : AuxNs196 g ℝ) : Y ∈ aux_sym_4713 𝔩 ↔ toR a * Y * toR b ∈ aux_sym_4713 h_step_24355 := by
  refine ⟨aux_mem_lem_2637 h, fun hY => ?_⟩
  have := aux_mem_lem_2637 (aux_lem_25416 hab h) hY
  have h_step_26421 := aux_eq_lem_12353 hba
  rwa [← mul_assoc, ← mul_assoc, h_step_26421, one_mul, mul_assoc, h_step_26421, mul_one] at this

private lemma aux_lem_4709 {a b : AuxNs196 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {A : AuxNs196 g ℚ} (hA : aux_sym_2941 A) : aux_sym_2941 (a * A * b) := by
  have aux_sym_5952 : aᵀ * J (Fin g) ℚ * a = J (Fin g) ℚ := SymplecticGroup.mem_iff'.1 ha
  have hbt : bᵀ * aᵀ = 1 := by rw [← transpose_mul, hab, transpose_one]
  unfold aux_sym_2941 at hA ⊢
  have key : aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a = 0 := by
    have e1 : aᵀ * (a * A * b)ᵀ = Aᵀ * aᵀ := by
      rw [← transpose_mul, ← transpose_mul, mul_assoc, mul_assoc, hba, mul_one]
    have e2 : (a * A * b) * a = a * A := by rw [mul_assoc, hba, mul_one]
    calc aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a
        = (aᵀ * (a * A * b)ᵀ) * J (Fin g) ℚ * a + aᵀ * J (Fin g) ℚ * ((a * A * b) * a) := by
          simp only [mul_add, add_mul, mul_assoc]
      _ = Aᵀ * (aᵀ * J (Fin g) ℚ * a) + (aᵀ * J (Fin g) ℚ * a) * A := by
          rw [e1, e2]; simp only [mul_assoc]
      _ = 0 := by rw [aux_sym_5952, hA]
  calc (a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)
      = bᵀ * (aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a) * b := by
        rw [← mul_assoc bᵀ, ← mul_assoc bᵀ, hbt, one_mul, mul_assoc _ a b, hab, mul_one]
    _ = 0 := by rw [key, mul_zero, zero_mul]

private def auxDef_330 {K : Type} [Field K] (a b : AuxNs196 g K) (hab : a * b = 1) (hba : b * a = 1) :
    AuxNs196 g K ≃ₗ[K] AuxNs196 g K where
  toFun Y := a * Y * b
  invFun Y := b * Y * a
  map_add' x y := by simp only [mul_add, add_mul]
  map_smul' r x := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
  left_inv x := by
    simp only [← mul_assoc, hba, one_mul]
    rw [mul_assoc, hba, mul_one]
  right_inv x := by
    simp only [← mul_assoc, hab, one_mul]
    rw [mul_assoc, hab, mul_one]

private lemma finrank_eq_of_submodule_linear_map_lem {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] V) (p q : Submodule K V) (h : ∀ x, x ∈ p ↔ e x ∈ q) :
    Module.finrank K q = Module.finrank K p := by
  have : p.map (e : V →ₗ[K] V) = q := by
    ext x
    rw [Submodule.mem_map_equiv, h, LinearEquiv.apply_symm_apply]
  rw [← this]
  exact LinearEquiv.finrank_map_eq e p

private lemma aux_iff_lem_2064 {A B : AuxNs196 g ℝ} (hBA : B * A = 1) {τ τ' : aux_sym_3628 g}
    (hcx : aux_sym_822 τ' = A * aux_sym_822 τ * B) (Y : AuxNs196 g ℝ) : Y ∈ aux_sym_19 τ ↔ A * Y * B ∈ aux_sym_19 τ' := by
  simp only [aux_sym_19, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, hcx]
  have e : A * aux_sym_822 τ * B * (A * Y * B) + A * Y * B * (A * aux_sym_822 τ * B) =
      A * (aux_sym_822 τ * Y + Y * aux_sym_822 τ) * B := by
    simp only [mul_add, add_mul, mul_assoc]
    congr 2 <;> simp only [← mul_assoc B A, hBA, one_mul, ← mul_assoc]
  rw [e]
  constructor
  · intro h0; rw [h0, mul_zero, zero_mul]
  · intro h0
    have := congrArg (fun Z => B * Z * A) h0
    simpa only [← mul_assoc, hBA, one_mul, mul_assoc _ B A, mul_zero, zero_mul, mul_one] using this

private lemma aux_eq_lem_15717 {K : Type} [Field K] {A B : AuxNs196 g K} (hBA : B * A = 1) (X Y : AuxNs196 g K) :
    A * X * B * (A * Y * B) = A * (X * Y) * B := by
  simp only [mul_assoc]
  rw [← mul_assoc B A, hBA, one_mul]

private lemma aux_eq_lem_772 {K : Type} [Field K] {A B : AuxNs196 g K} (hAB : A * B = 1) (X : AuxNs196 g K) :
    A * (B * X * A) * B = X := by
  simp only [← mul_assoc, hAB, one_mul]
  rw [mul_assoc, hAB, mul_one]

private lemma trace_lem {K : Type} [Field K] {A B : AuxNs196 g K} (hBA : B * A = 1) (X : AuxNs196 g K) :
    (A * X * B).trace = X.trace := by
  rw [trace_mul_comm, ← mul_assoc, hBA, one_mul]

private lemma aux_eq_lem_5527 (a b X : AuxNs196 g ℚ) : toR (a * X * b) = toR a * toR X * toR b := by
  rw [aux_eq_lem_4133, aux_eq_lem_4133]

private lemma aux_eq_lem_13471 {a b : AuxNs196 g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 h_step_24355 : Lie g}
    (h : aux_sym_9908 a b 𝔩 h_step_24355) {τ τ' : aux_sym_3628 g} (hcx : aux_sym_822 τ' = toR a * aux_sym_822 τ * toR b) :
    aux_sym_5355 h_step_24355 τ' = aux_sym_5355 𝔩 τ := by
  unfold aux_sym_5355
  rw [finrank_eq_of_submodule_linear_map_lem (auxDef_330 (toR a) (toR b) (aux_eq_lem_12353 hab) (aux_eq_lem_12353 hba))
    (aux_sym_4713 𝔩 ⊓ aux_sym_19 τ) (aux_sym_4713 h_step_24355 ⊓ aux_sym_19 τ')]
  intro Y
  rw [Submodule.mem_inf, Submodule.mem_inf, aux_iff_lem_1374 hab hba h Y, aux_iff_lem_2064 (aux_eq_lem_12353 hba) hcx Y]
  rfl

private lemma finrank_eq_lem_85 {a b : AuxNs196 g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 h_step_24355 : Lie g}
    (h : aux_sym_9908 a b 𝔩 h_step_24355) : Module.finrank ℚ h_step_24355 = Module.finrank ℚ 𝔩 :=
  finrank_eq_of_submodule_linear_map_lem (auxDef_330 a b hab hba) 𝔩.toSubmodule h_step_24355.toSubmodule h

private lemma aux_iff_lem_1310 (τ : aux_sym_3628 g) (A : AuxNs196 g ℚ) : A ∈ aux_decl_364 τ ↔ ∀ 𝔥 : Lie g, aux_sym_822 τ ∈ aux_sym_4713 𝔥 → A ∈ 𝔥 := by
  rw [aux_decl_364, ← SetLike.mem_coe, LieSubalgebra.coe_sInf]
  simp

private lemma aux_lem_15776 {a b : AuxNs196 g ℚ} (hab : a * b = 1) (hba : b * a = 1) {τ τ' : aux_sym_3628 g}
    (hcx : aux_sym_822 τ' = toR a * aux_sym_822 τ * toR b) : aux_sym_9908 a b (aux_decl_364 τ) (aux_decl_364 τ') := by
  intro A
  rw [aux_iff_lem_1310, aux_iff_lem_1310]
  constructor
  · intro hA h_step_36266 h_step_50131
    have hc := aux_lem_3060 a b hba h_step_36266
    exact (hc A).1 (hA _ ((aux_iff_lem_1374 hab hba hc _).2 (hcx ▸ h_step_50131)))
  · intro hA 𝔥 h_step_39911
    obtain ⟨h_step_36266, hc⟩ := aux_lem_24495 hab hba 𝔥
    exact (hc A).2 (hA h_step_36266 (hcx ▸ aux_mem_lem_2637 hc h_step_39911))

private lemma aux_lem_26015 {a b : AuxNs196 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ)
    (hb : b ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1) (hba : b * a = 1) {τ τ' : aux_sym_3628 g}
    (hτ' : τ' ∈ aux_sym_5808 g) (hcx : aux_sym_822 τ' = toR a * aux_sym_822 τ * toR b) (hτ : aux_sym_3590 τ) : aux_sym_3590 τ' := by
  obtain ⟨-, t, ht, aux_sym_7610⟩ := hτ
  refine ⟨hτ', a * t * b, aux_lem_4709 ha hab hba ht, fun A hA h_step_31185 => ?_⟩
  have h_step_37854 : aux_sym_2941 (b * A * a) := aux_lem_4709 hb hba hab hA
  have hcomm : b * A * a * t = t * (b * A * a) := by
    calc b * A * a * t = b * (A * (a * t * b)) * a := by simp only [mul_assoc, hba, mul_one]
      _ = b * ((a * t * b) * A) * a := by rw [h_step_31185]
      _ = t * (b * A * a) := by
        simp only [mul_assoc]
        rw [← mul_assoc b a, hba, one_mul]
  have h0 := aux_sym_7610 _ h_step_37854 hcomm
  have hA : toR A = toR a * toR (b * A * a) * toR b := by
    rw [← aux_eq_lem_5527, aux_eq_lem_772 hab]
  rw [hcx, hA, aux_eq_lem_15717 (aux_eq_lem_12353 hba), aux_eq_lem_15717 (aux_eq_lem_12353 hba), h0]

private lemma aux_sym_2869 (A B : AuxNs196 g ℤ) : aux_sym_345 (A * B) = aux_sym_345 A * aux_sym_345 B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma aux_eq_lem_9282 : aux_sym_345 (1 : AuxNs196 g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma aux_lem_29035 {a b : AuxNs196 g ℤ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 h_step_24355 : Lie g}
    (h : aux_sym_9908 (aux_sym_345 a) (aux_sym_345 b) 𝔩 h_step_24355) (N : ℕ) (hN : AuxNs313 (𝔩 : Set (AuxNs196 g ℚ)) N) :
    AuxNs313 (h_step_24355 : Set (AuxNs196 g ℚ)) N := by
  have h_step_50039 : aux_sym_345 a * aux_sym_345 b = 1 := by rw [← aux_sym_2869, hab, aux_eq_lem_9282]
  have h_step_20879 : aux_sym_345 b * aux_sym_345 a = 1 := by rw [← aux_sym_2869, hba, aux_eq_lem_9282]
  obtain ⟨hN, hD⟩ := hN
  refine ⟨hN, fun A => ?_⟩
  obtain ⟨B₀, hB₀, hY⟩ := hD (b * A * a)
  refine ⟨a * B₀ * b, ?_, fun Y hY' => ?_⟩
  · rw [aux_sym_2869, aux_sym_2869]
    exact (h _).1 hB₀
  · have h_step_50514 : aux_sym_345 b * Y * aux_sym_345 a ∈ 𝔩 := (aux_lem_25416 h_step_50039 h Y).1 hY'
    have e₁ : aux_sym_345 a * ((N : ℚ) • aux_sym_345 (b * A * a) - aux_sym_345 B₀) * aux_sym_345 b =
        (N : ℚ) • aux_sym_345 A - aux_sym_345 (a * B₀ * b) := by
      simp only [aux_sym_2869]
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, aux_eq_lem_772 h_step_50039]
    have e : ((N : ℚ) • aux_sym_345 A - aux_sym_345 (a * B₀ * b)) * Y = aux_sym_345 a *
        ((((N : ℚ) • aux_sym_345 (b * A * a) - aux_sym_345 B₀) * (aux_sym_345 b * Y * aux_sym_345 a))) * aux_sym_345 b := by
      rw [← aux_eq_lem_15717 h_step_20879, e₁, aux_eq_lem_772 h_step_50039]
    rw [e, trace_lem h_step_20879]
    exact hY _ h_step_50514

private lemma aux_lem_20202 {a b : AuxNs196 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 h_step_24355 : Lie g} (h : aux_sym_9908 a b 𝔩 h_step_24355) (aux_sym_2720 : auxDef_7669 𝔩) : auxDef_7669 h_step_24355 := by
  intro B hB
  have := aux_lem_4709 ha hab hba (aux_sym_2720 _ ((aux_lem_25416 hab h B).1 hB))
  rwa [aux_eq_lem_772 hab] at this

private lemma aux_lem_13393 {a b : AuxNs196 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 h_step_24355 : Lie g} (h : aux_sym_9908 a b 𝔩 h_step_24355) {τ τ' : aux_sym_3628 g} (hτ' : τ' ∈ aux_sym_5808 g)
    (hcx : aux_sym_822 τ' = toR a * aux_sym_822 τ * toR b) (hN : aux_sym_5787 𝔩 τ) : aux_sym_5787 h_step_24355 τ' := by
  obtain ⟨-, aux_sym_2720, hn⟩ := hN
  refine ⟨hτ', aux_lem_20202 ha hab hba h aux_sym_2720, fun B hB => ?_⟩
  have hB₀ := (aux_lem_25416 hab h B).1 hB
  have hB : toR B = toR a * toR (b * B * a) * toR b := by
    rw [← aux_eq_lem_5527, aux_eq_lem_772 hab]
  have e : aux_sym_822 τ' * toR B - toR B * aux_sym_822 τ' =
      toR a * (aux_sym_822 τ * toR (b * B * a) - toR (b * B * a) * aux_sym_822 τ) * toR b := by
    rw [hcx, hB, aux_eq_lem_15717 (aux_eq_lem_12353 hba), aux_eq_lem_15717 (aux_eq_lem_12353 hba), mul_sub, sub_mul]
  rw [e]
  exact aux_mem_lem_2637 h (hn _ hB₀)

private lemma aux_lem_29651 {a b : AuxNs196 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 h_step_24355 : Lie g} (h : aux_sym_9908 a b 𝔩 h_step_24355) {τ τ' : aux_sym_3628 g} (hτ' : τ' ∈ aux_sym_5808 g)
    (hcx : aux_sym_822 τ' = toR a * aux_sym_822 τ * toR b) (hT : AuxNs458 𝔩 τ) : AuxNs458 h_step_24355 τ' := by
  refine ⟨aux_lem_13393 ha hab hba h hτ' hcx hT.1, fun 𝔪 h_step_53203 => ?_⟩
  have hc := aux_lem_3060 a b hba 𝔪
  have hle : aux_sym_4713 𝔩 ⊓ aux_sym_19 τ ≤ aux_sym_4713 (auxDef_2016 a b hba 𝔪) := by
    intro Y hY
    rw [Submodule.mem_inf] at hY
    exact (aux_iff_lem_1374 hab hba hc Y).2
      (h_step_53203 (Submodule.mem_inf.2 ⟨aux_mem_lem_2637 h hY.1, (aux_iff_lem_2064 (aux_eq_lem_12353 hba) hcx Y).1 hY.2⟩))
  intro B hB
  have := (hc _).1 (hT.2 _ hle ((aux_lem_25416 hab h B).1 hB))
  rwa [aux_eq_lem_772 hab] at this

private lemma aux_lem_28339 {a b : AuxNs196 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 h_step_24355 : Lie g} (h : aux_sym_9908 a b 𝔩 h_step_24355) {τ τ' : aux_sym_3628 g} (hτ' : τ' ∈ aux_sym_5808 g)
    (hcx : aux_sym_822 τ' = toR a * aux_sym_822 τ * toR b) (hA : aux_sym_7570 𝔩 τ) : aux_sym_7570 h_step_24355 τ' :=
  ⟨hτ', aux_lem_20202 ha hab hba h hA.2.1, hcx ▸ aux_mem_lem_2637 h hA.2.2⟩

theorem aux_lem_27086 : aux_sym_11004 := by
  intro g α hα
  have hu : IsUnit α.det := SymplecticGroup.symplectic_det hα
  have hab : α * α⁻¹ = 1 := mul_nonsing_inv α hu
  have hba : α⁻¹ * α = 1 := nonsing_inv_mul α hu
  have hβ : α⁻¹ ∈ symplecticGroup (Fin g) ℚ := by
    have := (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ)⁻¹.2
    rwa [SymplecticGroup.coe_inv'] at this
  obtain ⟨-, -, aux_sym_3753, hact⟩ := aux_lem_15994 g
  have hR : (toR α)⁻¹ = toR α⁻¹ := inv_eq_right_inv (aux_eq_lem_12353 hab)
  have hcx : ∀ τ ∈ aux_sym_5808 g, complexDef_601 α τ ∈ aux_sym_5808 g ∧ aux_sym_822 (complexDef_601 α τ) = toR α * aux_sym_822 τ * toR α⁻¹ := by
    intro τ hτ
    obtain ⟨h1, h2, -⟩ := (hact α hα).2 τ hτ
    exact ⟨h1, by rw [h2, hR]⟩
  refine ⟨aux_lem_24495 hab hba, fun τ hτ => ?_, fun 𝔩 h_step_24355 h => ?_⟩
  · obtain ⟨hs, hc⟩ := hcx τ hτ
    have hm := aux_lem_15776 hab hba hc
    exact ⟨hm, aux_eq_lem_13471 hab hba hm hc, aux_lem_26015 hα hβ hab hba hs hc⟩
  refine ⟨finrank_eq_lem_85 hab hba h, fun γ hγ N hN => ?_, fun τ hτ => ?_⟩
  · have h1 : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have h2 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have hq : aux_sym_345 (γ⁻¹).1 = α⁻¹ := by
      rw [hγ]
      exact (inv_eq_right_inv (by rw [← aux_sym_2869, h1, aux_eq_lem_9282])).symm
    refine aux_lem_29035 h1 h2 ?_ N hN
    rw [← hγ, hq]
    exact h
  obtain ⟨hs, hc⟩ := hcx τ hτ
  refine ⟨aux_lem_13393 hα hab hba h hs hc, aux_lem_29651 hα hab hba h hs hc,
    aux_lem_28339 hα hab hba h hs hc, ?_, aux_eq_lem_13471 hab hba h hc⟩
  ext τ₂
  constructor
  · rintro ⟨τ₁, ⟨hτ₁, hd⟩, rfl⟩
    obtain ⟨hs₁, hc₁⟩ := hcx τ₁ hτ₁
    refine ⟨hs₁, ?_⟩
    rw [hc₁, hc, ← sub_mul, ← mul_sub]
    exact aux_mem_lem_2637 h hd
  · rintro ⟨hτ₂, hd⟩
    obtain ⟨hs₁, -, hcomp⟩ := (hact α⁻¹ hβ).2 τ₂ hτ₂
    have heq : complexDef_601 α (complexDef_601 α⁻¹ τ₂) = τ₂ := by
      rw [← hcomp α hα, hab, (aux_sym_3753 τ₂).1]
    refine ⟨complexDef_601 α⁻¹ τ₂, ⟨hs₁, ?_⟩, heq⟩
    rw [aux_iff_lem_1374 hab hba h, mul_sub, sub_mul, ← (hcx _ hs₁).2, heq, ← hc]
    exact hd

end aux_sym_9078
