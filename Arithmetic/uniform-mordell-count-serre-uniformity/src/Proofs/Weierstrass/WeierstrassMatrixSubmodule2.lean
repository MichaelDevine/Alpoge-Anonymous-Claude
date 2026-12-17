module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix40
public import Proofs.Weierstrass.WeierstrassMatrixSubmodule

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane Matrix CongruenceSubgroup
open AuxNs3823 AuxNs3823.AuxNs219
open scoped MatrixGroups ModularForm Classical

theorem aux_lem_14599 : auxDef_12599 := by
  intro h_step_15261 h_step_48679 h_step_13551 h_step_26427 h_step_6052 F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hκ hρ hM
  have hμ : μ ≠ 0 := hM.1
  have hp3 : 3 ≤ p := by omega
  have h_step_56033 : Even k := by
    rcases hT.2.2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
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
  choose h_step_22563 h_step_46592 h_step_26919 using fun x => AuxNs5633.coeff_eq_of_matrix_zmod_lem h_step_13551 p n s k κ ρ hp hT hκ hρ x
  have h_step_54566 : ∀ x (γ : SL(2, ℤ)), (h_step_22563 x : ℍ → ℂ) ∣[(k : ℤ)] γ ∈
      Submodule.span ℂ (Set.range fun y => (h_step_22563 y : ℍ → ℂ)) := by
    intro x γ
    rw [zmod_complex_eq_of_matrix_lem_2 h_step_13551 n s k κ ρ hp hT hκ hρ h_step_22563 h_step_46592 x γ]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  set aux_sym_10046 := ι (algebraMap F (AlgebraicClosure F) W.c₄)
  set aux_sym_6327 := ι (algebraMap F (AlgebraicClosure F) W.c₆)
  have hf : ∀ x, μ ^ k * h_step_22563 x τ ∈ Set.range ι := by
    intro x
    refine AuxNs289.aux_mem_lem_906 ι _ (Set.range fun g : SL(2, ZMod p) =>
      aux_sym_9481 ρ g (fun y => μ ^ k * h_step_22563 y τ) x) (Set.finite_range _) fun σ hσ => ?_
    obtain ⟨t, ht, hζ⟩ := aux_lem_25526 (p := p) σ
    obtain ⟨γ, -, -, hγ⟩ := zmod_complex_eq_of_submodule_lem h_step_15261 k aux_sym_8244 hg3 hc3 aux_sym_1654 h_step_11169 h_step_21260 h_step_22563 h_step_54566 h_step_26919 σ t ht hζ aux_sym_10046 aux_sym_6327 τ μ hM
      (hσ _) (hσ _)
    exact ⟨_, (zmod_complex_eq_of_matrix_lem_3 h_step_13551 n s k κ ρ hp hT hκ hρ h_step_22563 h_step_46592 x γ τ μ).symm.trans (hγ x).symm⟩
  choose f h_step_49351 using hf
  have hz : ZMod.stdAddChar (1 : ZMod p) ∈ Set.range ι := by
    refine AuxNs289.aux_mem_lem_906 ι _ (Set.range fun t : ZMod p => ZMod.stdAddChar t)
      (Set.finite_range _) fun σ _ => ?_
    obtain ⟨t, -, hζ⟩ := aux_lem_25526 (p := p) σ
    exact ⟨t, hζ.symm⟩
  obtain ⟨ζ, h_step_15654⟩ := hz
  let _ : Algebra F ℂ := (ι.comp (algebraMap F (AlgebraicClosure F))).toAlgebra
  let aux_sym_6811 : AlgebraicClosure F →ₐ[F] ℂ := { ι with commutes' := fun _ => rfl }
  set L := AuxNs460.complexDef_210 τ μ hμ with h_step_47527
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
  have h_step_43690 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ψ a ≠ 0 := fun a ha h => ha (h_step_20690 (h.trans (map_zero ψ).symm))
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
  have h_step_17389 : ∀ L' : PeriodPair, L'.ω₁ = 2 * π / μ * τ → L'.ω₂ = 2 * π / μ → ∀ a, a ≠ 0 →
      ι ((e a).xRep 0) =
        L'.weierstrassP (aux_sym_8280 L' p a) - ι (algebraMap F (AlgebraicClosure F) W.b₂) / 12 := by
    intro L' h1 h2 a ha
    have h_step_14446 : L' = L := by
      obtain ⟨aux_sym_3055, aux_sym_2416, hi⟩ := L'
      simp only at h1 h2
      subst h1 h2
      rw [h_step_47527, AuxNs460.complexDef_210, PeriodPair.mk.injEq]
      constructor <;> ring
    have h_step_15935 : e a ≠ 0 := fun h => ha (he.1 (h.trans (map_zero e).symm))
    have h3 := aux_lem_9771 aux_sym_6811 (e a) h_step_15935
    have h4 : aux_sym_8280 L p a = aux_sym_728 τ μ a := by
      rw [aux_sym_8280, aux_sym_728, h_step_47527, AuxNs460.complexDef_210]
      ring
    rw [h_step_14446, h4]
    change aux_sym_6811 ((e a).xRep 0) = _
    rw [← h3, h_step_35282, h_step_32227 a ha]
    congr 2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
    rfl
  refine ⟨e, f, ζ, he, fun x => by rw [h_step_49351, h_step_46592], h_step_15654, fun σ => ?_, h_step_17389⟩
  obtain ⟨σ', hσ'⟩ := AuxNs289.ring_hom_complex_eq_of_alg_hom_lem_2 ι σ
  have hfix : ∀ r : F, σ' (ι (algebraMap F _ r)) = ι (algebraMap F _ r) := fun r => by
    rw [hσ', σ.commutes]
  obtain ⟨t, ht, h_step_43630⟩ := aux_lem_25526 (p := p) σ'
  obtain ⟨γ, h3, h5, hθ⟩ := zmod_complex_eq_of_submodule_lem h_step_15261 k aux_sym_8244 hg3 hc3 aux_sym_1654 h_step_11169 h_step_21260 h_step_22563 h_step_54566 h_step_26919 σ' t ht h_step_43630 aux_sym_10046 aux_sym_6327 τ μ
    hM (hfix _) (hfix _)
  set G := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ with hG
  let A : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    AddMonoidHom.mk' (fun a => aux_decl_96 t a ᵥ* G.1) fun a b => by rw [aux_eq_lem_7094, Matrix.add_vecMul]
  have h_step_51209 : Function.Injective A := fun a b h =>
    (auxDef_10893 t ht).injective (aux_injective_lem_3 G h)
  let σA : ℂ →ₐ[F] ℂ := { σ'.toRingHom with commutes' := fun r => hfix r }
  have hcomm : ∀ P, h_step_27878 (aux_sym_5431 W σ P) = WeierstrassCurve.Affine.Point.map (W' := W) σA (h_step_27878 P) := by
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
    · exact fun h => h_step_43690 a ha (WeierstrassCurve.Affine.Point.map_injective σA (h.trans (map_zero _).symm))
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
    have key : σ' (L.weierstrassP (aux_sym_728 τ μ a)) = L.weierstrassP (aux_sym_728 τ μ (A a)) := by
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
  have h_step_55675 : (fun y => ι (f y)) = fun y => μ ^ k * h_step_22563 y τ := funext h_step_49351
  rcases aux_sym_4732 ((WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ) (ψ.comp A) (h_step_20690.comp h_step_51209) h2
      h_step_56076 with hpos | hneg
  · refine ⟨t, G, h_step_4326, fun a => h_step_4931 ?_, fun x => ?_⟩
    · rw [hcomm, h_step_35282, h_step_35282]
      exact hpos a
    · rw [← hσ', h_step_49351, hθ x, h_step_55675, zmod_complex_eq_of_matrix_lem_3 h_step_13551 n s k κ ρ hp hT hκ hρ h_step_22563 h_step_46592 x γ τ μ]
  · have h_step_38083 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-γ) = -G := by
      ext i j
      simp [hG]
    refine ⟨t, -G, h_step_4326, fun a => h_step_4931 ?_, fun x => ?_⟩
    · rw [hcomm, h_step_35282, h_step_35282]
      refine (hneg a).trans ?_
      change -ψ (A a) = ψ (aux_decl_96 t a ᵥ* (-G).1)
      rw [← map_neg]
      congr 1
      change -(aux_decl_96 t a ᵥ* G.1) = aux_decl_96 t a ᵥ* (-G).1
      rw [SpecialLinearGroup.coe_neg, Matrix.vecMul_neg]
    · rw [← hσ', h_step_49351, hθ x, ← eq_of_complex_lem_1014 _ k h_step_56033 γ, h_step_55675,
        zmod_complex_eq_of_matrix_lem_3 h_step_13551 n s k κ ρ hp hT hκ hρ h_step_22563 h_step_46592 x (-γ) τ μ, h_step_38083]

end AuxNs3019
