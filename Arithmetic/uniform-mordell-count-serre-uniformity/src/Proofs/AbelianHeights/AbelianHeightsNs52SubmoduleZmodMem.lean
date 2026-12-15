module
public import Proofs.AbelianHeights.AbelianHeightsNs52DerivSurjIff
public import Proofs.CoreArithmetic.CoreArithmeticNs3564CoreArithmeticEqPart3

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52

open AbcStatement Matrix WeierstrassCurve

namespace AbelianHeightsNs452

variable {n : ℕ} [NeZero n]

theorem submodule_zmod_mem_lem_2 (Λ : PeriodPair) (m k : ℤ) : m • Λ.ω₁ + k • Λ.ω₂ ∈ Λ.lattice :=
  Submodule.mem_span_pair.2 ⟨m, k, rfl⟩

theorem zmod_mem_lem_12 (Λ : PeriodPair) (c : Fin 2 → ℤ) :
    (c 0 * Λ.ω₁ + c 1 * Λ.ω₂) / n - polynomialRingsDef_88 Λ (fun i => (c i : ZMod n)) ∈ Λ.lattice := by
  have core_arithmetic_eq_lem_15176 : ∀ i, (((c i : ZMod n).val : ℕ) : ℂ) = c i - n * ((c i / n : ℤ) : ℂ) := by
    intro i
    have hz : (((c i : ZMod n).val : ℕ) : ℤ) = c i - n * (c i / n) := by
      rw [ZMod.val_intCast, Int.emod_def]
    have := congrArg (Int.cast : ℤ → ℂ) hz
    push_cast at this
    exact this
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have key : (c 0 * Λ.ω₁ + c 1 * Λ.ω₂) / n - polynomialRingsDef_88 Λ (fun i => (c i : ZMod n)) =
      (c 0 / n : ℤ) • Λ.ω₁ + (c 1 / n : ℤ) • Λ.ω₂ := by
    simp only [polynomialRingsDef_88, core_arithmetic_eq_lem_15176, zsmul_eq_mul]
    field_simp
    ring
  rw [key]
  exact submodule_zmod_mem_lem_2 Λ _ _

theorem complex_analytic_mem_of_zmod_lem (Λ : PeriodPair) (a b : Fin 2 → ZMod n) :
    polynomialRingsDef_88 Λ a + polynomialRingsDef_88 Λ b - polynomialRingsDef_88 Λ (a + b) ∈ Λ.lattice := by
  have h := zmod_mem_lem_12 (n := n) Λ (fun i => ((a i).val : ℤ) + (b i).val)
  have hc : (fun i => ((((a i).val : ℤ) + (b i).val : ℤ) : ZMod n)) = a + b := by
    funext i
    simp
  simp only [hc] at h
  convert h using 2
  simp only [polynomialRingsDef_88]
  push_cast
  ring

theorem abelian_heights_mem_of_zmod_lem_8 (Λ : PeriodPair) (a : Fin 2 → ZMod n) :
    n • polynomialRingsDef_88 Λ a ∈ Λ.lattice := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have key : n • polynomialRingsDef_88 Λ a = ((a 0).val : ℤ) • Λ.ω₁ + ((a 1).val : ℤ) • Λ.ω₂ := by
    simp only [polynomialRingsDef_88, nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    field_simp
  rw [key]
  exact submodule_zmod_mem_lem_2 Λ _ _

theorem zmod_eq_lem_288 {G : Type*} [AddCommGroup G] (Λ : PeriodPair) (φ : ℂ →+ G)
    (det_exists_lem_30 : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice) (n : ℕ) [NeZero n] :
    ∃ ψ : (Fin 2 → ZMod n) →+ G, ∀ a, ψ a = φ (polynomialRingsDef_88 Λ a) :=
  ⟨AddMonoidHom.mk' (fun a => φ (polynomialRingsDef_88 Λ a)) fun a b => by
    have h := (det_exists_lem_30 _).2 (complex_analytic_mem_of_zmod_lem Λ a b)
    rw [map_sub, map_add, sub_eq_zero] at h
    exact h.symm, fun _ => rfl⟩

noncomputable def polynomialRingsDef_14 (W : WeierstrassCurve Algebraic2) :
    W.toAffine.Point →+ (W.map (algebraMap Algebraic2 ℂ)).toAffine.Point :=
  WeierstrassCurve.Affine.Point.map (W' := W) (S := Algebraic2) (Algebra.ofId Algebraic2 ℂ)

theorem prime_inj_ne_zero_lem_2 (W : WeierstrassCurve Algebraic2) : Function.Injective (polynomialRingsDef_14 W) :=
  WeierstrassCurve.Affine.Point.map_injective _

theorem abelian_heights_mem_of_prime_lem_8 (h_le_hyp_1160 : IsPrimeExistsPred60) {W : WeierstrassCurve Algebraic2} (hΔ : W.Δ ≠ 0)
    {q : ℕ} (hq : q.Prime) (P : (W.map (algebraMap Algebraic2 ℂ)).toAffine.Point) (hP : q • P = 0) :
    P ∈ (polynomialRingsDef_14 W).range := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · obtain ⟨⟨x', rfl⟩, y', rfl⟩ := h_le_hyp_1160 W q x y h hΔ hq hP
    exact ⟨.some x' y' ((WeierstrassCurve.Affine.baseChange_nonsingular (W := W) (Algebra.ofId Algebraic2 ℂ).injective x' y').mp h), rfl⟩

theorem convex_measure_prop_lem_20 {G : Type*} [AddCommGroup G] {W : WeierstrassCurve Algebraic2}
    (ψ : G →+ (W.map (algebraMap Algebraic2 ℂ)).toAffine.Point) (hψ : ∀ g, ψ g ∈ (polynomialRingsDef_14 W).range) :
    ∃ e : G →+ W.toAffine.Point, ∀ g, polynomialRingsDef_14 W (e g) = ψ g := by
  let E := AddMonoidHom.ofInjective (prime_inj_ne_zero_lem_2 W)
  refine ⟨E.symm.toAddMonoidHom.comp (ψ.codRestrict _ hψ), fun g => ?_⟩
  have := congrArg Subtype.val (E.apply_symm_apply ⟨ψ g, hψ g⟩)
  simp only [E, AddMonoidHom.ofInjective_apply] at this
  exact this

noncomputable def IsAbsAbsIffPred {W : WeierstrassCurve Algebraic2} : W.toAffine.Point → Algebraic2
  | .zero => 0
  | .some x _ _ => x + W.b₂ / 12

noncomputable def IsDerivAbsIffPred {W : WeierstrassCurve Algebraic2} : W.toAffine.Point → Algebraic2
  | .zero => 0
  | .some x y _ => 2 * y + W.a₁ * x + W.a₃


theorem abelian_heights_prop_of_deriv_lem_6 {W : WeierstrassCurve Algebraic2} {Λ : PeriodPair}
    {φ : ℂ →+ (W.map (algebraMap Algebraic2 ℂ)).toAffine.Point} (det_exists_lem_30 : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice)
    (zmodDef_48 : ∀ z ∉ Λ.lattice, ∃ h, φ z = .some (Λ.weierstrassP z - (W.map (algebraMap Algebraic2 ℂ)).b₂ / 12)
      ((Λ.derivWeierstrassP z - (W.map (algebraMap Algebraic2 ℂ)).a₁ *
        (Λ.weierstrassP z - (W.map (algebraMap Algebraic2 ℂ)).b₂ / 12) -
          (W.map (algebraMap Algebraic2 ℂ)).a₃) / 2) h)
    {P : W.toAffine.Point} {z : ℂ} (hPz : polynomialRingsDef_14 W P = φ z) :
    (IsAbsAbsIffPred P : ℂ) = Λ.weierstrassP z ∧ (IsDerivAbsIffPred P : ℂ) = Λ.derivWeierstrassP z := by
  by_cases hz : z ∈ Λ.lattice
  · have hP : P = 0 := prime_inj_ne_zero_lem_2 W (by rw [hPz, map_zero, (det_exists_lem_30 z).2 hz])
    subst hP
    exact ⟨(Λ.weierstrassP_coe ⟨z, hz⟩).symm, (Λ.derivWeierstrassP_coe ⟨z, hz⟩).symm⟩
  · obtain ⟨h, hφ⟩ := zmodDef_48 z hz
    rcases P with _ | ⟨x, y, hxy⟩
    · exact absurd ((det_exists_lem_30 z).1 (hPz.symm.trans (map_zero _))) hz
    · rw [hφ] at hPz
      change WeierstrassCurve.Affine.Point.some (algebraMap Algebraic2 ℂ x) (algebraMap Algebraic2 ℂ y) _ = _
        at hPz
      obtain ⟨hx, hy⟩ := WeierstrassCurve.Affine.Point.some.inj hPz
      rw [map_b₂] at hx hy
      rw [map_a₁, map_a₃] at hy
      change algebraMap Algebraic2 ℂ (x + W.b₂ / 12) = _ ∧
        algebraMap Algebraic2 ℂ (2 * y + W.a₁ * x + W.a₃) = _
      simp only [map_add, map_mul, map_div₀, map_ofNat]
      constructor
      · linear_combination hx
      · linear_combination 2 * hy + algebraMap Algebraic2 ℂ W.a₁ * hx

theorem abelian_heights_eq_lem_3098 {W : WeierstrassCurve Algebraic2} {σ : Algebraic2 ≃ₐ[ℚ] Algebraic2}
    (hW : W.map (σ : Algebraic2 →+* Algebraic2) = W) {P Q : W.toAffine.Point} (hPQ : IsAbelianHeightsPropPred10 σ P Q) :
    σ (IsAbsAbsIffPred P) = IsAbsAbsIffPred Q ∧ σ (IsDerivAbsIffPred P) = IsDerivAbsIffPred Q := by
  have hb : σ W.b₂ = W.b₂ := by simpa using congrArg WeierstrassCurve.b₂ hW
  have h1 : σ W.a₁ = W.a₁ := by simpa using congrArg WeierstrassCurve.a₁ hW
  have h3 : σ W.a₃ = W.a₃ := by simpa using congrArg WeierstrassCurve.a₃ hW
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨x, y, h, h', rfl, rfl⟩
  · exact ⟨map_zero σ, map_zero σ⟩
  · simp only [IsAbsAbsIffPred, IsDerivAbsIffPred, map_add, map_mul, map_div₀, map_ofNat, hb, h1, h3]
    exact ⟨trivial, trivial⟩

end AbelianHeightsNs452

open AbelianHeightsNs452 in
theorem abelian_heights_eq_lem_552 : AbelianHeightsNs452 := by
  intro h_step_hyp_60956 h_le_hyp_1160 hAdd W Λ p _ hΔ hp hL
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨φ, hsurj, det_exists_lem_30, zmodDef_48⟩ := h_step_hyp_60956 _ Λ hL
  have hrange : ∀ (q : ℕ) [NeZero q], q.Prime → ∀ a : Fin 2 → ZMod q,
      φ (polynomialRingsDef_88 Λ a) ∈ (polynomialRingsDef_14 W).range := fun q _ hq a =>
    abelian_heights_mem_of_prime_lem_8 h_le_hyp_1160 hΔ hq _ (by rw [← map_nsmul, (det_exists_lem_30 _).2 (abelian_heights_mem_of_zmod_lem_8 Λ a)])
  obtain ⟨ψ, hψ⟩ := zmod_eq_lem_288 Λ φ det_exists_lem_30 p
  obtain ⟨χ, hχ⟩ := zmod_eq_lem_288 Λ φ det_exists_lem_30 2
  obtain ⟨e, he⟩ := convex_measure_prop_lem_20 ψ fun a => hψ a ▸ hrange p Fact.out a
  obtain ⟨T, hT⟩ := convex_measure_prop_lem_20 χ fun h => hχ h ▸ hrange 2 Nat.prime_two h
  have hsum : ∀ h a, polynomialRingsDef_14 W (T h + e a) = φ (matrixZmodZmodDef_12 Λ h a) := by
    intro h a
    rw [map_add, hT, he, hχ, hψ, matrixZmodZmodDef_12, map_add]
  refine ⟨e, fun h a => IsAbsAbsIffPred (T h + e a), fun h a => IsDerivAbsIffPred (T h + e a), ?_, ?_,
    fun h a => abelian_heights_prop_of_deriv_lem_6 det_exists_lem_30 zmodDef_48 (hsum h a), ?_⟩
  · intro a b hab
    have hab' := congrArg (polynomialRingsDef_14 W) hab
    rw [he, he, hψ, hψ] at hab'
    exact core_arithmetic_eq_lem_20152 p Λ a b ((det_exists_lem_30 _).1 (by rw [map_sub, hab', sub_self]))
  · intro P hP
    obtain ⟨z, hz⟩ := hsurj (polynomialRingsDef_14 W P)
    have hpz : p • z ∈ Λ.lattice := by
      rw [← det_exists_lem_30, map_nsmul, hz, ← map_nsmul, hP, map_zero]
    obtain ⟨m, k, artin_galois_eq_lem_782⟩ := Submodule.mem_span_pair.1 hpz
    have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
    have hzeq : z = (m * Λ.ω₁ + k * Λ.ω₂) / p := by
      rw [zsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul] at artin_galois_eq_lem_782
      rw [eq_div_iff hn]
      linear_combination -artin_galois_eq_lem_782
    have hsub := zmod_mem_lem_12 (n := p) Λ ![m, k]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsub
    rw [← hzeq] at hsub
    refine ⟨fun i => ((![m, k] i : ℤ) : ZMod p), prime_inj_ne_zero_lem_2 W ?_⟩
    rw [he, hψ, ← hz]
    have h0 := (det_exists_lem_30 _).2 hsub
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  · intro σ g hW hfix hsend h a
    have h2 : 2 • T h = 0 := prime_inj_ne_zero_lem_2 W (by
      rw [map_nsmul, hT, hχ, ← map_nsmul, (det_exists_lem_30 _).2 (abelian_heights_mem_of_zmod_lem_8 Λ h), map_zero])
    have h_step_hyp_2832 : IsAbelianHeightsPropPred10 σ (T h) (T h) := by
      rcases h_eq_hyp_1070 : T h with _ | ⟨u, v, huv⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [h_eq_hyp_1070] at h2
        obtain ⟨hu, core_arithmetic_eq_lem_15176⟩ := hfix u v huv h2
        exact Or.inr ⟨u, v, huv, by rw [hu, core_arithmetic_eq_lem_15176]; exact huv, rfl, by simp only [hu, core_arithmetic_eq_lem_15176]⟩
    exact abelian_heights_eq_lem_3098 hW (hAdd W σ hW _ _ _ _ h_step_hyp_2832 (hsend a))

end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52
