import Mathlib
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField
import Proofs.Weierstrass.WeierstrassPolyMatrix2
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField2
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField5
import Proofs.Weierstrass.WeierstrassPolyAlgHomNeZero
import Proofs.Weierstrass.WeierstrassMod2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs4934

open Polynomial WeierstrassCurve.Affine aux_sym_8266.F aux_sym_8266.F.WeierstrassIntermediateFieldNs3

noncomputable section

section h_step_51181

variable {K : Type} [Field K] [CharZero K]

local notation "w702044" => AlgebraicClosure K

theorem eq_of_weierstrass_lem_73 (W : WeierstrassCurve K) [W.IsElliptic] (l : aux_sym_7932) (hl : weierstrassDef_63 W l) :
    ∃ fr : Frame W, fr.lam = l := by
  obtain ⟨aux_sym_8690, h_step_31245⟩ := hl
  have aux_sym_4104 := congrArg WeierstrassCurve.b₂ h_step_31245
  have aux_sym_5852 := congrArg WeierstrassCurve.b₄ h_step_31245
  have h_step_29065 := congrArg WeierstrassCurve.b₆ h_step_31245
  have hD := congrArg WeierstrassCurve.Δ h_step_31245
  rw [WeierstrassCurve.variableChange_b₂,
    show (W.baseChange aux_sym_7932).b₂ = algebraMap K aux_sym_7932 W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (aux_sym_7379 l).b₂ = -4 * (1 + l) by simp [WeierstrassCurve.b₂, aux_sym_7379, aux_decl_67]; ring] at aux_sym_4104
  rw [WeierstrassCurve.variableChange_b₄,
    show (W.baseChange aux_sym_7932).b₂ = algebraMap K aux_sym_7932 W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (W.baseChange aux_sym_7932).b₄ = algebraMap K aux_sym_7932 W.b₄ from WeierstrassCurve.map_b₄ ..,
    show (aux_sym_7379 l).b₄ = 2 * l by simp [WeierstrassCurve.b₄, aux_sym_7379, aux_decl_67]] at aux_sym_5852
  rw [WeierstrassCurve.variableChange_b₆,
    show (W.baseChange aux_sym_7932).b₂ = algebraMap K aux_sym_7932 W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (W.baseChange aux_sym_7932).b₄ = algebraMap K aux_sym_7932 W.b₄ from WeierstrassCurve.map_b₄ ..,
    show (W.baseChange aux_sym_7932).b₆ = algebraMap K aux_sym_7932 W.b₆ from WeierstrassCurve.map_b₆ ..,
    show (aux_sym_7379 l).b₆ = 0 by simp [WeierstrassCurve.b₆, aux_sym_7379, aux_decl_67]] at h_step_29065
  rw [WeierstrassCurve.variableChange_Δ,
    show (W.baseChange aux_sym_7932).Δ = algebraMap K aux_sym_7932 W.Δ from WeierstrassCurve.map_Δ ..,
    show (aux_sym_7379 l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈, aux_sym_7379, aux_decl_67]; ring] at hD
  rw [Units.val_inv_eq_inv_val] at aux_sym_4104 aux_sym_5852 h_step_29065 hD
  have hu : (aux_sym_8690.u : aux_sym_7932) ≠ 0 := Units.ne_zero _
  have hb2 : algebraMap K aux_sym_7932 W.b₂ = -4 * (1 + l) * (aux_sym_8690.u : aux_sym_7932) ^ 2 - 12 * aux_sym_8690.r := by
    field_simp at aux_sym_4104; linear_combination aux_sym_4104
  have h_step_34045 : algebraMap K aux_sym_7932 W.b₄ =
      2 * l * (aux_sym_8690.u : aux_sym_7932) ^ 4 - aux_sym_8690.r * algebraMap K aux_sym_7932 W.b₂ - 6 * aux_sym_8690.r ^ 2 := by
    field_simp at aux_sym_5852; linear_combination aux_sym_5852
  have h_step_30172 : algebraMap K aux_sym_7932 W.b₆ = -(2 * aux_sym_8690.r * algebraMap K aux_sym_7932 W.b₄) -
      aux_sym_8690.r ^ 2 * algebraMap K aux_sym_7932 W.b₂ - 4 * aux_sym_8690.r ^ 3 := by
    field_simp at h_step_29065; linear_combination h_step_29065
  have h_step_12383 : algebraMap K aux_sym_7932 W.Δ ≠ 0 :=
    (map_ne_zero (algebraMap K aux_sym_7932)).mpr W.isUnit_Δ.ne_zero
  have h_step_31870 : 16 * l ^ 2 * (l - 1) ^ 2 ≠ 0 := by
    rw [← hD]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu)) h_step_12383
  have h_step_17229 : l ≠ 0 := fun h => h_step_31870 (by rw [h]; ring)
  have aux_sym_2961 : l - 1 ≠ 0 := fun h => h_step_31870 (by rw [h]; ring)
  have hu2 : (aux_sym_8690.u : aux_sym_7932) ^ 2 ≠ 0 := pow_ne_zero _ hu
  have aux_sym_3145 : aux_sym_8690.r ≠ aux_sym_8690.r + (aux_sym_8690.u : aux_sym_7932) ^ 2 := fun h => hu2 (by linear_combination -h)
  have h_step_32407 : aux_sym_8690.r ≠ aux_sym_8690.r + (aux_sym_8690.u : aux_sym_7932) ^ 2 * l :=
    fun h => mul_ne_zero hu2 h_step_17229 (by linear_combination -h)
  have h12 : aux_sym_8690.r + (aux_sym_8690.u : aux_sym_7932) ^ 2 ≠ aux_sym_8690.r + (aux_sym_8690.u : aux_sym_7932) ^ 2 * l :=
    fun h => mul_ne_zero hu2 aux_sym_2961 (by linear_combination -h)
  refine ⟨⟨![aux_sym_8690.r, aux_sym_8690.r + (aux_sym_8690.u : aux_sym_7932) ^ 2, aux_sym_8690.r + (aux_sym_8690.u : aux_sym_7932) ^ 2 * l], (aux_sym_8690.u : aux_sym_7932), ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, map_ofNat]
    · linear_combination h_step_30172 + 2 * (aux_sym_8690.r - aux_sym_8690.r) * h_step_34045 + (aux_sym_8690.r - aux_sym_8690.r) ^ 2 * hb2
    · linear_combination h_step_30172 + 2 * (aux_sym_8690.u : aux_sym_7932) ^ 2 * h_step_34045 + ((aux_sym_8690.u : aux_sym_7932) ^ 2) ^ 2 * hb2
    · linear_combination h_step_30172 + 2 * ((aux_sym_8690.u : aux_sym_7932) ^ 2 * l) * h_step_34045 + ((aux_sym_8690.u : aux_sym_7932) ^ 2 * l) ^ 2 * hb2
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
      first | exact h_step_17229 h | exact h_step_17229 h.symm | exact aux_sym_2961 (sub_eq_zero.mpr h)
  · simp
  · simp [Frame.lam]

end h_step_51181

theorem intermediate_field_finrank_le_of_poly_lem_3 {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    [IsAlgClosed E] (p : F[X]) (hp : p.natDegree ≤ 3) :
    Module.finrank F (IntermediateField.adjoin F (p.rootSet E)) ≤ 6 := by
  have hsplit : (p.map (algebraMap F E)).Splits := IsAlgClosed.splits _
  have : Fact (p.map (algebraMap F E)).Splits := ⟨hsplit⟩
  have : p.IsSplittingField F (IntermediateField.adjoin F (p.rootSet E)) :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal F p.SplittingField := Normal.of_isSplittingField p
  have : IsGalois F p.SplittingField := {}
  have h1 : Nat.card p.Gal = Module.finrank F p.SplittingField := IsGalois.card_aut_eq_finrank F _
  have h2 : Module.finrank F (IntermediateField.adjoin F (p.rootSet E)) =
      Module.finrank F p.SplittingField :=
    (IsSplittingField.algEquiv (IntermediateField.adjoin F (p.rootSet E)) p).toLinearEquiv.finrank_eq
  have h3 : Nat.card p.Gal ≤ Nat.card (Equiv.Perm (p.rootSet E)) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p E)
  have h4 : Nat.card (p.rootSet E) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    exact (Polynomial.ncard_rootSet_le _ _).trans hp
  have h5 : Nat.card (Equiv.Perm (p.rootSet E)) ≤ 6 := by
    rw [Nat.card_perm]
    exact (Nat.factorial_le h4).trans (by decide)
  omega

section Main

variable {K : Type} [Field K] [NumberField K]

local notation "w702044" => AlgebraicClosure K

theorem aux_lem_27880 : weierstrassNumberFieldDef_5 := fun K _ _ W _ fr => (aux_sym_8266.C.aux_lem_33484 K W fr).2.1

theorem mem_of_weierstrass_alg_hom_lem {W : WeierstrassCurve K} (fr : Frame W) (x : aux_sym_7932)
    (h : ∀ σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932, (∀ i, σ (fr.e i) = fr.e i) → σ x = x) : x ∈ aux_sym_7328 W := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (aux_sym_7328 W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact h σ (fun j => hσ _ (fr.aux_sym_10782 j))

theorem eval_sum_mem_of_weierstrass_lem {W : WeierstrassCurve K} [W.IsElliptic] {N : ℕ} {T : aux_sym_3628 W} (hS : AuxNs1802 W N T)
    (fr : Frame W) (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (he : ∀ i, σ (fr.e i) = fr.e i) (p : aux_sym_7932[X])
    (hp : p.map (σ : aux_sym_7932 →+* aux_sym_7932) = p) :
    σ (∑ᶠ Q ∈ auxDef_8330 fr.lam (fr.aux_sym_10149 N T N), p.eval (aux_sym_10735 Q)) =
      ∑ᶠ Q ∈ auxDef_8330 fr.lam (fr.aux_sym_10149 N T N), p.eval (aux_sym_10735 Q) := by
  have hfin := aux_lem_8049 aux_lem_27880 hS fr (dvd_refl N)
  have e1 := AddEquiv.map_finsum_mem (σ : aux_sym_7932 ≃+* aux_sym_7932).toAddEquiv (fun Q => p.eval (aux_sym_10735 Q)) hfin
  refine Eq.trans e1 ?_
  apply finsum_mem_eq_of_bijOn (conj σ (eq_of_alg_hom_lem_158 fr σ he)) (of_alg_hom_lem_136 aux_lem_27880 hS fr N σ he)
  intro Q _
  rw [eq_of_alg_hom_lem_161]
  have e2 : (σ : aux_sym_7932 →+* aux_sym_7932) (p.eval (aux_sym_10735 Q)) = (p.map (σ : aux_sym_7932 →+* aux_sym_7932)).eval ((σ : aux_sym_7932 →+* aux_sym_7932) (aux_sym_10735 Q)) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  rw [hp] at e2
  exact e2

theorem aux_lem_14858 : aux_sym_8266.aux_sym_6392.WeierstrassIntermediateFieldNs7.weierstrassNumberFieldPolyDef_3 := by
  intro K _ _ W _ N l h_step_3829 hst hN
  obtain ⟨T, hT, h_step_52940⟩ := hst
  have hS : AuxNs1802 W N T := ⟨hN, hT, h_step_52940⟩
  obtain ⟨fr, rfl⟩ := eq_of_weierstrass_lem_73 W l h_step_3829
  have h_step_41550 : Function.Injective (AddMonoidHom.mk' fr.aux_sym_283 (aux_lem_27880 K W fr)) :=
    (aux_sym_8266.C.aux_lem_33484 K W fr).2.2.1
  have h_step_296 : addOrderOf (fr.aux_sym_283 T) = N := by
    rw [← hT]; exact addOrderOf_injective (AddMonoidHom.mk' fr.aux_sym_283 (aux_lem_27880 K W fr)) h_step_41550 T
  have h_step_9951 : fr.aux_sym_10149 N T N = AddSubgroup.zmultiples (fr.aux_sym_283 T) := by
    simp [Frame.aux_sym_10149, Nat.div_self (by omega : 0 < N)]
  have h_step_21156 : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ fr.lam = fr.lam →
      (f fr.lam).map (σ : AlgebraicClosure K →+* AlgebraicClosure K) = f fr.lam := by
    intro σ hl; simp [f, hl]
  have aux_sym_799 : aux_decl_162 fr.lam (fr.aux_sym_10149 N T N) ∈ aux_sym_7328 W := by
    apply mem_of_weierstrass_alg_hom_lem fr
    intro σ he
    exact eval_sum_mem_of_weierstrass_lem hS fr σ he _ (by rw [← Polynomial.derivative_map, h_step_21156 σ (eq_of_alg_hom_lem_158 fr σ he)])
  have aux_sym_4050 : aux_decl_177 fr.lam (fr.aux_sym_10149 N T N) ∈ aux_sym_7328 W := by
    have e : aux_decl_177 fr.lam (fr.aux_sym_10149 N T N) = ∑ᶠ Q ∈ auxDef_8330 fr.lam (fr.aux_sym_10149 N T N),
        (C 2 * f fr.lam + X * derivative (f fr.lam)).eval (aux_sym_10735 Q) := by
      unfold aux_decl_177; apply finsum_mem_congr rfl; intro Q _; simp
    rw [e]
    apply mem_of_weierstrass_alg_hom_lem fr
    intro σ he
    exact eval_sum_mem_of_weierstrass_lem hS fr σ he _ (by
      simp [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
        h_step_21156 σ (eq_of_alg_hom_lem_158 fr σ he), map_ofNat])

  set C0 := fr.aux_sym_10149 N T N with aux_sym_9176
  have hl : fr.lam ∈ aux_sym_7328 W := fr.aux_sym_5451.2
  have aux_sym_1276 : ∀ n : ℕ, ((n : AlgebraicClosure K)) ∈ aux_sym_7328 W := fun n => natCast_mem (aux_sym_7328 W) n
  have h4 : (4 : AlgebraicClosure K) ∈ aux_sym_7328 W := by exact_mod_cast aux_sym_1276 4
  have h5 : (5 : AlgebraicClosure K) ∈ aux_sym_7328 W := by exact_mod_cast aux_sym_1276 5
  have h7 : (7 : AlgebraicClosure K) ∈ aux_sym_7328 W := by exact_mod_cast aux_sym_1276 7
  have aux_sym_514 : aux_decl_67 fr.lam ∈ aux_sym_7328 W := by unfold aux_decl_67; exact neg_mem (add_mem (one_mem _) hl)
  have hc1 : fr.lam - 5 * aux_decl_162 fr.lam C0 ∈ aux_sym_7328 W := sub_mem hl (mul_mem h5 aux_sym_799)
  have hc0 : -4 * aux_decl_67 fr.lam * aux_decl_162 fr.lam C0 - 7 * aux_decl_177 fr.lam C0 ∈ aux_sym_7328 W :=
    sub_mem (mul_mem (mul_mem (neg_mem h4) aux_sym_514) aux_sym_799) (mul_mem h7 aux_sym_4050)
  let aux_sym_8570 : (aux_sym_7328 W)[X] := X ^ 3 + C (⟨aux_decl_67 fr.lam, aux_sym_514⟩ : aux_sym_7328 W) * X ^ 2 +
    C (⟨fr.lam - 5 * aux_decl_162 fr.lam C0, hc1⟩ : aux_sym_7328 W) * X + C (⟨_, hc0⟩ : aux_sym_7328 W)
  have h_step_18697 : aux_sym_8570.map (algebraMap (aux_sym_7328 W) (AlgebraicClosure K)) = g fr.lam C0 := by
    simp [aux_sym_8570, g]
  have h_step_24802 : aux_sym_8570.natDegree = 3 := by simp only [aux_sym_8570]; compute_degree!
  have h_step_10479 : aux_sym_8570.Monic := by simp only [aux_sym_8570]; monicity!
  have h_step_6356 : aux_sym_8570 ≠ 0 := h_step_10479.ne_zero
  set P := g fr.lam C0 with h_step_45036
  have h_step_45998 : P.Monic := by rw [← h_step_18697]; exact h_step_10479.map _
  have hPdeg : P.natDegree = 3 := by rw [← h_step_18697, Polynomial.natDegree_map, h_step_24802]
  have h_step_574 : P.Splits := IsAlgClosed.splits _
  have hcard : P.roots.card = 3 := by rw [splits_iff_card_roots.mp h_step_574, hPdeg]
  obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp hcard
  have hP : P = (X - C a) * ((X - C b) * (X - C c)) := by
    rw [Splits.eq_prod_roots_of_monic h_step_574 h_step_45998, habc]
    simp

  let K1 : IntermediateField (aux_sym_7328 W) (AlgebraicClosure K) := IntermediateField.adjoin (aux_sym_7328 W) (aux_sym_8570.rootSet (AlgebraicClosure K))
  have aux_sym_5102 : ∀ x : AlgebraicClosure K, P.eval x = 0 → x ∈ K1 := by
    intro x hx
    apply IntermediateField.subset_adjoin
    rw [Polynomial.mem_rootSet]
    refine ⟨h_step_6356, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, h_step_18697]
    exact hx
  have ha : a ∈ K1 := aux_sym_5102 a (by rw [hP]; simp)
  have hb : b ∈ K1 := aux_sym_5102 b (by rw [hP]; simp)
  have hc : c ∈ K1 := aux_sym_5102 c (by rw [hP]; simp)
  have h_step_33919 : fr.lam ∈ K1 := IntermediateField.algebraMap_mem K1 (⟨fr.lam, hl⟩ : aux_sym_7328 W)
  have hfd : FiniteDimensional (aux_sym_7328 W) K1 := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    obtain ⟨h0, h1⟩ := Polynomial.mem_rootSet.mp hx
    exact (IsAlgebraic.isIntegral ⟨aux_sym_8570, h0, h1⟩)
  have h_step_20092 : FiniteDimensional ℚ K1 := Module.Finite.trans (aux_sym_7328 W) K1
  have hNF : NumberField K1 :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap (aux_sym_7328 W) K1).injective
      to_finiteDimensional := h_step_20092 }
  have aux_sym_8921 : Module.finrank ℚ K1 ≤ 36 * Module.finrank ℚ K := by
    have h1 := Module.finrank_mul_finrank ℚ (aux_sym_7328 W) K1
    have h2 := aux_sym_8266.F.aux_lem_11698 K W
    have h3 := intermediate_field_finrank_le_of_poly_lem_3 (E := AlgebraicClosure K) aux_sym_8570 (le_of_eq h_step_24802)
    rw [← h1]
    calc Module.finrank ℚ (aux_sym_7328 W) * Module.finrank (aux_sym_7328 W) K1 ≤ (6 * Module.finrank ℚ K) * 6 :=
          Nat.mul_le_mul h2 h3
      _ = 36 * Module.finrank ℚ K := by ring
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  let ι : AlgebraicClosure K →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure K)).toRingHom
  obtain ⟨m, h_step_53098, hm⟩ := aux_sym_8266.C.aux_lem_3361 (AlgebraicClosure K) ℂ ι fr.lam
  have h_step_34767 : Finite C0 := by
    rw [h_step_9951]
    have hfo : IsOfFinAddOrder (fr.aux_sym_283 T) := addOrderOf_pos_iff.mp (by omega)
    exact hfo.finite_zmultiples
  obtain ⟨_, _, _, _, h_step_24584⟩ := aux_sym_8266.F.aux_lem_32996 (AlgebraicClosure K) ℂ ι fr.lam m hm C0
  have aux_sym_5060 : C0.map m = AddSubgroup.zmultiples (m (fr.aux_sym_283 T)) := by
    rw [h_step_9951, AddMonoidHom.map_zmultiples]
  have h_step_42219 : addOrderOf (m (fr.aux_sym_283 T)) = N := by
    rw [addOrderOf_injective m h_step_53098, h_step_296]
  have aux_sym_6910 := aux_sym_8266.C.aux_lem_4835 K W fr
  have h_step_17229 : ι fr.lam ≠ 0 := (map_ne_zero ι).mpr aux_sym_6910.1
  have aux_sym_2961 : ι fr.lam ≠ 1 := fun h => aux_sym_6910.2 (ι.injective (h.trans (map_one ι).symm))
  obtain ⟨Λ, h_step_30753, h_step_45954⟩ := eq_of_complex_lem_570 (ι fr.lam) h_step_17229 aux_sym_2961 (m (fr.aux_sym_283 T)) N hN h_step_42219
  refine ⟨ι, Λ, h_step_30753, K1, inferInstance, hNF, ι.comp (algebraMap K1 (AlgebraicClosure K)),
    ⟨fr.lam, h_step_33919⟩, ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩], rfl, ?_, aux_sym_8921⟩
  rw [h_step_45954, ← aux_sym_5060, h_step_24584, ← h_step_45036, hP]
  simp [Fin.prod_univ_three, Polynomial.map_mul, mul_assoc]

end Main

end

end aux_sym_8266.aux_sym_6392.AuxNs4934

namespace aux_sym_8266.aux_sym_6392

theorem aux_lem_31350 : aux_sym_8266.aux_sym_6392.WeierstrassIntermediateFieldNs7.weierstrassNumberFieldPolyDef_3 := AuxNs4934.aux_lem_14858

end aux_sym_8266.aux_sym_6392
