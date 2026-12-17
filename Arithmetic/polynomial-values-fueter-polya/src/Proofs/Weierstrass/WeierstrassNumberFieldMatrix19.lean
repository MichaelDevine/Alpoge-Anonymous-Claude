module
public import Proofs.General.AuxLemmas1044
public import Proofs.General.AuxLemmas1026
public import Proofs.Matrix.MatrixSubgroupComplex7
public import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationEq3
public import Proofs.Calculus.LinIndepZmodPrime
public import Proofs.Weierstrass.WeierstrassMatrixZmod2

@[expose] public section

namespace AuxNs3019

open Matrix
open scoped MatrixGroups

namespace WeierstrassNumberFieldNs9

open aux_sym_4157 UpperHalfPlane CongruenceSubgroup
open AuxNs3019.AuxNs3823 AuxNs3019.AuxNs3823.AuxNs219
open scoped ModularForm

section Twist

variable {p : ℕ} [Fact p.Prime]

open Classical in
private def aux_decl_96 (t : ZMod p) (a : Fin 2 → ZMod p) : Fin 2 → ZMod p := ![a 0, t * a 1]

open Classical in
private lemma aux_eq_lem_7094 (t : ZMod p) (a b : Fin 2 → ZMod p) :
    aux_decl_96 t (a + b) = aux_decl_96 t a + aux_decl_96 t b := by
  funext i
  fin_cases i <;> simp [aux_decl_96, mul_add]

open Classical in
private lemma aux_eq_lem_10555 (t : ZMod p) (a : Fin 2 → ZMod p) : aux_decl_96 t (-a) = -aux_decl_96 t a := by
  funext i
  fin_cases i <;> simp [aux_decl_96]

open Classical in
private def auxDef_10893 (t : ZMod p) (ht : t ≠ 0) : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) where
  toFun := aux_decl_96 t
  invFun := aux_decl_96 t⁻¹
  left_inv a := by
    funext i
    fin_cases i <;> simp [aux_decl_96, inv_mul_cancel_left₀ ht]
  right_inv a := by
    funext i
    fin_cases i <;> simp [aux_decl_96, mul_inv_cancel_left₀ ht]

open Classical in
private lemma zmod_complex_lem_16 :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp,
    Nat.cast_one, mul_one]
  exact Complex.isPrimitiveRoot_exp p (by omega)

open Classical in
private lemma aux_lem_25526 (σ : ℂ ≃+* ℂ) :
    ∃ t : ZMod p, t ≠ 0 ∧ σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t := by
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p :=
    zmod_complex_lem_16
  have aux_sym_5406 : σ (ZMod.stdAddChar (1 : ZMod p)) ^ p = 1 := by
    rw [← map_pow, hprim.pow_eq_one, map_one]
  obtain ⟨i, hi, hi'⟩ := hprim.eq_pow_of_pow_eq_one aux_sym_5406
  refine ⟨(i : ZMod p), ?_, ?_⟩
  · intro h0
    have aux_sym_8999 : i = 0 := by
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact Nat.eq_zero_of_dvd_of_lt h0 hi
    subst aux_sym_8999
    have : σ (ZMod.stdAddChar (1 : ZMod p)) = σ 1 := by rw [← hi', pow_zero, map_one]
    have h1 := σ.injective this
    have := hprim.pow_eq_one_iff_dvd 1
    rw [pow_one] at this
    have hp1 : p ∣ 1 := this.1 h1
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 hp1)
  · rw [← hi', ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

open Classical in
private lemma zmod_eq_lem_71 (t : ZMod p) :
    ZMod.stdAddChar t = ZMod.stdAddChar (1 : ZMod p) ^ t.val := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

open Classical in
private lemma aux_lem_2523 (h_step_15261 : submoduleRingHomComplexDef) (aux_sym_8244 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3)
    (hg3 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 3 * aux_sym_8244 a τ = aux_decl_660 3 a τ)
    (hc3 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t →
      ∀ a m, σ ((qExpansion p (aux_sym_8244 a)).coeff m) = (qExpansion p (aux_sym_8244 ![a 0, t * a 1])).coeff m)
    (aux_sym_1654 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5)
    (h_step_11169 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 5 * aux_sym_1654 a τ = aux_decl_660 5 a τ)
    (h_step_21260 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t →
      ∀ a m, σ ((qExpansion p (aux_sym_1654 a)).coeff m) = (qExpansion p (aux_sym_1654 ![a 0, t * a 1])).coeff m)
    (σ : ℂ ≃+* ℂ) (t : ZMod p) (ht : t ≠ 0)
    (hζ : σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t)
    (c₄ c₆ : ℂ) (τ : ℍ) (μ : ℂ) (hM : auxDef_8123 c₄ c₆ τ μ) (h4 : σ c₄ = c₄) (aux_sym_10106 : σ c₆ = c₆) :
    ∃ γ : SL(2, ℤ),
      (∀ b, σ (μ ^ 3 * aux_sym_8244 b τ) =
        μ ^ 3 * aux_sym_8244 (aux_decl_96 t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) ∧
      ∀ b, σ (μ ^ 5 * aux_sym_1654 b τ) =
        μ ^ 5 * aux_sym_1654 (aux_decl_96 t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ := by
  let wt : (Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p) → ℕ := Sum.elim (fun _ => 3) fun _ => 5
  let G : ∀ i, ModularForm (Gamma p) (wt i) := fun i => match i with
    | .inl a => aux_sym_8244 a
    | .inr a => aux_sym_1654 a
  let u : Equiv.Perm ((Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p)) :=
    Equiv.sumCongr (auxDef_10893 t ht) (auxDef_10893 t ht)
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨γ, hγ⟩ := h_step_15261 p _ wt G σ u hp1 (by rintro (a | a) <;> rfl) (by
    rintro (a | a) γ
    · refine Submodule.subset_span
        ⟨.inl (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1), rfl, ?_⟩
      exact zmod_complex_eq_lem_9 3 aux_sym_8244 hg3 a γ
    · refine Submodule.subset_span
        ⟨.inr (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1), rfl, ?_⟩
      exact zmod_complex_eq_lem_9 5 aux_sym_1654 h_step_11169 a γ) (by
    rintro (a | a) m
    · exact hc3 σ t hζ a m
    · exact h_step_21260 σ t hζ a m) c₄ c₆ τ τ μ μ hM (by rw [h4, aux_sym_10106]; exact hM)
  refine ⟨γ, fun b => ?_, fun b => ?_⟩
  · exact (hγ (.inl b)).trans
      (congrArg (fun f => μ ^ 3 * f τ) (zmod_complex_eq_lem_9 3 aux_sym_8244 hg3 (aux_decl_96 t b) γ))
  · exact (hγ (.inr b)).trans
      (congrArg (fun f => μ ^ 5 * f τ) (zmod_complex_eq_lem_9 5 aux_sym_1654 h_step_11169 (aux_decl_96 t b) γ))

open Classical in
private lemma weierstrass_complex_ne_zero_of_zmod_lem (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0)
    (aux_sym_8244 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3)
    (hg3 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 3 * aux_sym_8244 a τ = aux_decl_660 3 a τ)
    (aux_sym_1654 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5)
    (h_step_11169 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 5 * aux_sym_1654 a τ = aux_decl_660 5 a τ) (a : Fin 2 → ZMod p)
    (hz : aux_sym_728 τ μ a ∉ (AuxNs460.complexDef_210 τ μ hμ).lattice)
    (hd : (AuxNs460.complexDef_210 τ μ hμ).derivWeierstrassP (aux_sym_728 τ μ a) ≠ 0) :
    (AuxNs460.complexDef_210 τ μ hμ).weierstrassP (aux_sym_728 τ μ a) * (μ ^ 3 * aux_sym_8244 (-a) τ) =
      -(p : ℂ) ^ 2 * (μ ^ 5 * aux_sym_1654 (-a) τ) ∧ μ ^ 3 * aux_sym_8244 (-a) τ ≠ 0 := by
  set L := AuxNs460.complexDef_210 τ μ hμ
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hS : ∀ (k : ℕ) (g : (Fin 2 → ZMod p) → ModularForm (Gamma p) k),
      (∀ a τ, (2 * Real.pi * Complex.I) ^ k * g a τ = aux_decl_660 k a τ) →
      L.sumInvPow (aux_sym_728 τ μ a) k = (μ * p * Complex.I) ^ k * g (-a) τ := by
    intro k g hg
    rw [aux_sym_728, AuxNs460.zmod_complex_eq_of_prime_lem_6]
    change (μ * p / (2 * Real.pi)) ^ k * aux_decl_660 k (-a) τ = _
    rw [← hg, ← mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have hrel := AuxNs460.eq_of_complex_lem_128 L _ hz hd
  have aux_sym_6639 : L.sumInvPow (aux_sym_728 τ μ a) 3 ≠ 0 := by
    intro h0
    apply hd
    rw [AuxNs460.eq_of_complex_lem_455, h0, mul_zero]
  have aux_sym_6526 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  have h_step_9167 : Complex.I ^ 5 = Complex.I := by
    rw [show (5 : ℕ) = 2 + 2 + 1 from rfl, pow_succ, pow_add, Complex.I_sq]
    ring
  rw [hS 3 aux_sym_8244 hg3, hS 5 aux_sym_1654 h_step_11169] at hrel
  rw [hS 3 aux_sym_8244 hg3] at aux_sym_6639
  simp only [mul_pow, aux_sym_6526, h_step_9167] at hrel aux_sym_6639
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (pow_ne_zero 3 hp))
    linear_combination hrel
  · intro h0
    apply aux_sym_6639
    linear_combination (-(p : ℂ) ^ 3 * Complex.I) * h0

end Twist

open Classical in
private lemma aux_lem_9771 {F K K' : Type*} [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    {W : WeierstrassCurve F} (f : K →ₐ[F] K') (P : (W.baseChange K).toAffine.Point) (hP : P ≠ 0) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.map_some]
    rfl

open Classical in
private lemma aux_sym_4820 {K : Type*} [Field K] {W : WeierstrassCurve K}
    (P Q : W.toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P = Q ∨ P = -Q := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y hxy =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x' y' hxy' =>
      have hx : x = x' := h
      subst hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hxy.1 hxy'.1 rfl with hy | hy
      · left
        subst hy
        rfl
      · right
        rw [WeierstrassCurve.Affine.Point.neg_some]
        subst hy
        rfl

open Classical in
private theorem zmod_eq_of_weierstrass_number_field_lem_2 (h_step_15261 : submoduleRingHomComplexDef) (h_step_48679 : ringHomZmodPrimeDef_2)
    (h_step_26427 : weierstrassComplexDef_6) (h_step_6052 : weierstrassNumberFieldZmodDef) (F : Type) [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ)
    (hΔ : W.Δ ≠ 0) (hp3 : 3 ≤ p)
    (hM : auxDef_8123 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ) :
    ∃ (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (ζ : AlgebraicClosure F),
      weierstrassZmodDef_3 W p e ∧ ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ σ, ∃ (t : ZMod p)
        (g : SL(2, ZMod p)), σ ζ = ζ ^ t.val ∧
          ∀ a, aux_sym_5431 W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1) := by
  have hμ : μ ≠ 0 := hM.1
  have h2 : ∀ a : Fin 2 → ZMod p, a + a = 0 → a = 0 := by
    have h_step_41701 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by norm_num) h'
      omega
    intro a ha
    funext i
    have : (2 : ZMod p) * a i = 0 := by rw [two_mul]; exact congrFun ha i
    exact (mul_eq_zero.1 this).resolve_left h_step_41701
  obtain ⟨aux_sym_8244, hg3, hc3⟩ := h_step_48679 p 3 le_rfl
  obtain ⟨aux_sym_1654, h_step_11169, h_step_21260⟩ := h_step_48679 p 5 (by norm_num)
  set aux_sym_10046 := ι (algebraMap F (AlgebraicClosure F) W.c₄)
  set aux_sym_6327 := ι (algebraMap F (AlgebraicClosure F) W.c₆)
  have hz : ZMod.stdAddChar (1 : ZMod p) ∈ Set.range ι := by
    refine AuxNs289.aux_mem_lem_906 ι _ (Set.range fun t : ZMod p => ZMod.stdAddChar t)
      (Set.finite_range _) fun σ _ => ?_
    obtain ⟨t, -, hζ⟩ := aux_lem_25526 (p := p) σ
    exact ⟨t, hζ.symm⟩
  obtain ⟨ζ, h_step_15654⟩ := hz
  let _ : Algebra F ℂ := (ι.comp (algebraMap F (AlgebraicClosure F))).toAlgebra
  let aux_sym_6811 : AlgebraicClosure F →ₐ[F] ℂ := { ι with commutes' := fun _ => rfl }
  set L := AuxNs460.complexDef_210 τ μ hμ
  have hL : weierstrassComplexDef_10 (W.baseChange ℂ) L := by
    constructor
    · rw [AuxNs460.eq_of_complex_lem_687]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      change _ = aux_sym_10046 / 12
      rw [hM.2.1]
    · rw [AuxNs460.eq_of_complex_lem_448]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      change _ = aux_sym_6327 / 216
      rw [hM.2.2]
  obtain ⟨φ, h_step_22458, aux_sym_5181, hx⟩ := h_step_26427 (W.baseChange ℂ) L hL
  set ψ := auxDef_4896 (p := p) τ μ hμ φ aux_sym_5181
  have h_step_20690 := injective_of_complex_lem_6 (p := p) τ μ hμ φ aux_sym_5181
  obtain ⟨e', aux_sym_7719, -⟩ := h_step_6052 F W p hΔ hp3
  set h_step_27878 := WeierstrassCurve.Affine.Point.map (W' := W) aux_sym_6811
  have h_step_4931 : Function.Injective h_step_27878 := WeierstrassCurve.Affine.Point.map_injective aux_sym_6811
  have hrange : ∀ b, ∃ a, ψ a = h_step_27878 (e' b) := fun b => AddMonoidHom.mem_range.1
    (mem_of_complex_lem_56 τ μ hμ φ h_step_22458 aux_sym_5181 _ (by
      rw [← map_nsmul, ← map_nsmul]
      have : p • b = 0 := by
        funext i
        simp [nsmul_eq_mul]
      rw [this, map_zero, map_zero]))
  choose M h_step_34826 using hrange
  have h_step_7529 : ∀ b c, M (b + c) = M b + M c := fun b c =>
    h_step_20690 (by rw [map_add, h_step_34826, h_step_34826, h_step_34826, map_add, map_add])
  have h_step_27188 : Function.Injective M := fun b c h => aux_sym_7719.1 (h_step_4931 (by rw [← h_step_34826, ← h_step_34826, h]))
  let h_step_33180 : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' M h_step_7529
  have hMb : Function.Bijective h_step_33180 := ⟨h_step_27188, Finite.injective_iff_surjective.1 h_step_27188⟩
  let h_step_39820 := AddEquiv.ofBijective h_step_33180 hMb
  let e : (Fin 2 → ZMod p) →+ auxDef_4766 W := e'.comp h_step_39820.symm.toAddMonoidHom
  have h_step_35282 : ∀ a, h_step_27878 (e a) = ψ a := by
    intro a
    change h_step_27878 (e' (h_step_39820.symm a)) = ψ a
    rw [← h_step_34826]
    congr 1
    exact h_step_39820.apply_symm_apply a
  have he : weierstrassZmodDef_3 W p e := by
    refine ⟨aux_sym_7719.1.comp h_step_39820.symm.injective, fun T hT => ?_⟩
    obtain ⟨b, rfl⟩ := aux_sym_7719.2 T hT
    exact ⟨h_step_39820 b, by change e' (h_step_39820.symm (h_step_39820 b)) = e' b; rw [h_step_39820.symm_apply_apply]⟩
  have h_step_43690 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ψ a ≠ 0 := fun a ha h =>
    ha (h_step_20690 (h.trans (map_zero ψ).symm))
  have h_step_45742 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → aux_sym_728 τ μ a ∉ L.lattice := fun a ha h =>
    ha ((iff_of_zmod_lem_6 τ μ hμ a).1 h)
  have hd : ∀ a : Fin 2 → ZMod p, a ≠ 0 → L.derivWeierstrassP (aux_sym_728 τ μ a) ≠ 0 := by
    intro a ha h0
    have h_step_17944 := mem_of_complex_lem_12 _ L hL φ aux_sym_5181 hx _ (h_step_45742 a ha) h0
    apply ha (h2 a (h_step_20690 _))
    rw [map_add, map_zero]
    change φ (aux_sym_728 τ μ a) + φ (aux_sym_728 τ μ a) = 0
    rw [← map_add, ← two_mul, aux_sym_5181]
    exact h_step_17944
  have h_step_32227 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → (ψ a).xRep 0 =
      L.weierstrassP (aux_sym_728 τ μ a) - (W.baseChange ℂ).b₂ / 12 := fun a ha => hx _ (h_step_45742 a ha)
  refine ⟨e, ζ, he, h_step_15654, fun σ => ?_⟩
  obtain ⟨σ', hσ'⟩ := AuxNs289.ring_hom_complex_eq_of_alg_hom_lem_2 ι σ
  have hfix : ∀ r : F, σ' (ι (algebraMap F _ r)) = ι (algebraMap F _ r) := fun r => by
    rw [hσ', σ.commutes]
  obtain ⟨t, ht, h_step_43630⟩ := aux_lem_25526 (p := p) σ'
  obtain ⟨γ, h3, h5⟩ := aux_lem_2523 h_step_15261 aux_sym_8244 hg3 hc3 aux_sym_1654 h_step_11169 h_step_21260 σ' t ht h_step_43630 aux_sym_10046 aux_sym_6327 τ μ hM
    (hfix _) (hfix _)
  set G := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  let A : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    AddMonoidHom.mk' (fun a => aux_decl_96 t a ᵥ* G.1) fun a b => by rw [aux_eq_lem_7094, Matrix.add_vecMul]
  have h_step_51209 : Function.Injective A := fun a b h =>
    (auxDef_10893 t ht).injective (aux_injective_lem_3 G h)
  let σA : ℂ →ₐ[F] ℂ := { σ'.toRingHom with commutes' := fun r => hfix r }
  have hcomm : ∀ P, h_step_27878 (aux_sym_5431 W σ P) =
      WeierstrassCurve.Affine.Point.map (W' := W) σA (h_step_27878 P) := by
    intro P
    have hc : aux_sym_6811.comp (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) = σA.comp aux_sym_6811 := by
      ext y
      exact (hσ' y).symm
    simp only [aux_sym_5431, h_step_27878, WeierstrassCurve.Affine.Point.map_map, hc]
  have h_step_56076 : ∀ a, (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = ψ.comp A a ∨
      (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = -ψ.comp A a := by
    intro a
    by_cases ha : a = 0
    · left
      subst ha
      simp
    have hAa : A a ≠ 0 := fun h => ha (h_step_51209 (h.trans (map_zero A).symm))
    apply aux_sym_4820
    · exact fun h =>
        h_step_43690 a ha (WeierstrassCurve.Affine.Point.map_injective σA (h.trans (map_zero _).symm))
    · exact h_step_43690 _ hAa
    change (WeierstrassCurve.Affine.Point.map (W' := W) σA (ψ a)).xRep 0 = (ψ (A a)).xRep 0
    rw [aux_lem_9771 σA _ (h_step_43690 a ha), h_step_32227 a ha, h_step_32227 _ hAa]
    obtain ⟨r1, -⟩ := weierstrass_complex_ne_zero_of_zmod_lem τ μ hμ aux_sym_8244 hg3 aux_sym_1654 h_step_11169 a (h_step_45742 a ha) (hd a ha)
    obtain ⟨r2, aux_sym_6544⟩ := weierstrass_complex_ne_zero_of_zmod_lem τ μ hμ aux_sym_8244 hg3 aux_sym_1654 h_step_11169 (A a) (h_step_45742 _ hAa) (hd _ hAa)
    have hnA : aux_decl_96 t (-a) ᵥ* G.1 = -A a := by
      rw [aux_eq_lem_10555, Matrix.neg_vecMul]
      rfl
    have aux_sym_7858 : σ' (μ ^ 3 * aux_sym_8244 (-a) τ) = μ ^ 3 * aux_sym_8244 (-A a) τ := by rw [h3, hnA]
    have aux_sym_6595 : σ' (μ ^ 5 * aux_sym_1654 (-a) τ) = μ ^ 5 * aux_sym_1654 (-A a) τ := by rw [h5, hnA]
    have key : σ' (L.weierstrassP (aux_sym_728 τ μ a)) =
        L.weierstrassP (aux_sym_728 τ μ (A a)) := by
      have := congrArg σ' r1
      rw [map_mul, aux_sym_7858, map_mul, map_neg, map_pow, map_natCast, aux_sym_6595] at this
      exact mul_right_cancel₀ aux_sym_6544 (this.trans r2.symm)
    change σ' (L.weierstrassP (aux_sym_728 τ μ a) - (W.baseChange ℂ).b₂ / 12) =
      L.weierstrassP (aux_sym_728 τ μ (A a)) - (W.baseChange ℂ).b₂ / 12
    rw [map_sub, map_div₀, key, map_ofNat]
    congr 2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
    exact hfix _
  have h_step_4326 : σ ζ = ζ ^ t.val := ι.injective (by
    rw [← hσ', h_step_15654, h_step_43630, map_pow, h_step_15654, zmod_eq_lem_71])
  rcases aux_sym_4732 ((WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ) (ψ.comp A)
      (h_step_20690.comp h_step_51209) h2 h_step_56076 with hpos | hneg
  · refine ⟨t, G, h_step_4326, fun a => h_step_4931 ?_⟩
    rw [hcomm, h_step_35282, h_step_35282]
    exact hpos a
  · refine ⟨t, -G, h_step_4326, fun a => h_step_4931 ?_⟩
    rw [hcomm, h_step_35282, h_step_35282]
    refine (hneg a).trans ?_
    change -ψ (A a) = ψ (aux_decl_96 t a ᵥ* (-G).1)
    rw [← map_neg]
    congr 1
    change -(aux_decl_96 t a ᵥ* G.1) = aux_decl_96 t a ᵥ* (-G).1
    rw [SpecialLinearGroup.coe_neg, Matrix.vecMul_neg]

end WeierstrassNumberFieldNs9

open Classical in
theorem zmod_eq_of_weierstrass_number_field_lem (h_step_26427 : weierstrassComplexDef_6) (h_step_6052 : weierstrassNumberFieldZmodDef)
    (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p) :
    ∃ (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (ζ : AlgebraicClosure F),
      weierstrassZmodDef_3 W p e ∧ IsPrimitiveRoot ζ p ∧ ∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
        σ ζ = ζ ^ t.val ∧ ∀ a, aux_sym_5431 W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1) := by
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  let := φ.toAlgebra
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have h0 : ι (algebraMap F _ (1728 * W.Δ)) = 0 := by
      rw [W.c_relation, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
    have h1 : (1728 : F) * W.Δ = 0 := (map_eq_zero _).1 ((map_eq_zero ι).1 h0)
    exact hΔ ((mul_eq_zero.1 h1).resolve_left (by norm_num))
  obtain ⟨τ, μ, -, h_step_23836, -⟩ := aux_lem_18219 _ _ hc
  obtain ⟨e, ζ, he, hζ, hσ⟩ := WeierstrassNumberFieldNs9.zmod_eq_of_weierstrass_number_field_lem_2 aux_lem_11112 aux_lem_12098
    h_step_26427 h_step_6052 F W p ι τ μ hΔ hp h_step_23836
  refine ⟨e, ζ, he, IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective, hσ⟩
  rw [hζ]
  exact WeierstrassNumberFieldNs9.zmod_complex_lem_16

end AuxNs3019
