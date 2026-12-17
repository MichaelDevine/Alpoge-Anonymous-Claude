module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerMem5
import Proofs.IntermediateField.IntermediateFieldPolyFinrank17
import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe5
import Proofs.NumberField.NumberFieldValuationPolyEq2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

open aux_sym_5167.aux_sym_9420 aux_sym_5167.aux_sym_9420.AuxNs2355 in
private theorem le_of_poly_lem_54 {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {G : F[X][X]} {t y : K} {n : ℕ} (hC : AuxNs699 F K) (hM : AuxNs3019.AuxNs6255.AuxNs6188 G t y)
    (aux_sym_8921 : auxDef_682 G n) : aux_sym_2928 F K ≤ n * (2 * n ^ 2 + 1) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have ht : Transcendental F t := hM.transcendental
  have : FiniteDimensional F⟮t⟯ K := aux_lem_18064 hM
  have : Algebra.IsSeparable F⟮t⟯ K := Algebra.IsSeparable.of_integral _ _
  have hK : IntermediateFieldAlgHomStruct F K := of_poly_lem_130 hC hM
  have aux_sym_9449 : t ≠ 0 := fun h ↦ ht (h ▸ isAlgebraic_zero)
  have h_step_8229 := transcendental_iff_injective.1 ht
  have h_step_41509 : G ≠ 0 := ne_zero_of_natDegree_gt hM.natDegree_pos
  have h_step_14708 : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h_step_41509
  have hmem : ∀ p : F[X], aeval t p ∈ F⟮t⟯ := fun p ↦
    IntermediateField.algebra_adjoin_le_adjoin F _
      (Polynomial.aeval_mem_adjoin_singleton F (x := t) (p := p))
  have h_step_34139 : aeval t G.leadingCoeff ≠ 0 := fun h ↦ h_step_14708 (h_step_8229 (h.trans (map_zero _).symm))
  set z := aeval t G.leadingCoeff * y with hz
  have hzint : IsIntegral (Algebra.adjoin F ({t} : Set K)) z := aeval_of_poly_alg_hom_lem_3 ht G hM.root
  have hgen : IntermediateField.adjoin F⟮t⟯ ({z} : Set K) = ⊤ :=
    intermediate_field_eq_lem_20 (hmem _) h_step_34139 (intermediate_field_eq_of_poly_lem hM)
  set δ := aeval z (derivative (minpoly F⟮t⟯ z)) with hδ
  have aux_sym_6035 : δ ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F⟮t⟯ z).aeval_derivative_ne_zero (minpoly.aeval F⟮t⟯ z)
  have h_step_36857 : (minpoly F⟮t⟯ z).natDegree = G.natDegree := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral z), hgen,
      IntermediateField.finrank_top', hM.natDegree_eq]
  obtain ⟨lt, h_step_13577, hlt⟩ := aux_sym_7249 hK ht
  have h_step_50517 : ∀ w ∈ AuxNs3019.AuxNs6255.aux_decl_512 F K, δ ^ 2 * lt w ∈ auxDef_12189 F K t :=
    fun w hw O hO h_step_38711 ↦ aux_sym_1159 ht hzint hgen lt h_step_13577 hw hO h_step_38711
  have hu : Transcendental F t⁻¹ := fun h ↦ ht (by simpa using h.inv)
  have heq : F⟮t⁻¹⟯ = F⟮t⟯ := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.2
      (inv_mem (IntermediateField.mem_adjoin_simple_self F t)))
    (IntermediateField.adjoin_simple_le_iff.2
      (by simpa using inv_mem (IntermediateField.mem_adjoin_simple_self F t⁻¹)))
  have : FiniteDimensional F⟮t⁻¹⟯ K := by rw [heq]; infer_instance
  obtain ⟨aux_sym_6587, h_step_28785, -⟩ := aux_sym_7249 hK hu
  have h_step_21322 : aux_sym_6587 (KaehlerDifferential.D F K t) = -t ^ 2 := by
    have h0 : (0 : Ω[K⁄F]) =
        t • KaehlerDifferential.D F K t⁻¹ + t⁻¹ • KaehlerDifferential.D F K t := by
      rw [← Derivation.leibniz, mul_inv_cancel₀ aux_sym_9449, Derivation.map_one_eq_zero]
    have h1 := congrArg aux_sym_6587 h0
    rw [map_zero, map_add, map_smul, map_smul, h_step_28785, smul_eq_mul, smul_eq_mul] at h1
    have h2 : t⁻¹ * aux_sym_6587 (KaehlerDifferential.D F K t) = -t := by linear_combination -h1
    calc aux_sym_6587 (KaehlerDifferential.D F K t)
        = t * (t⁻¹ * aux_sym_6587 (KaehlerDifferential.D F K t)) := by field_simp
      _ = -t ^ 2 := by rw [h2]; ring
  have hlu : ∀ w, aux_sym_6587 w = -t ^ 2 * lt w := by
    intro w
    conv_lhs => rw [hlt w]
    rw [map_smul, h_step_21322, smul_eq_mul, mul_comm]
  have h_step_27306 : IntermediateField.AdjoinSimple.gen F t ≠ 0 := fun h ↦
    aux_sym_9449 (by simpa using congrArg ((↑) : F⟮t⟯ → K) h)
  set c : F⟮t⟯ := (IntermediateField.AdjoinSimple.gen F t ^ n)⁻¹ with hc
  have h_step_55273 : (c : K) = (t ^ n)⁻¹ := by simp [c]
  have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero _ h_step_27306)
  set θ := c • z with hθ
  have h_step_8129 : θ = (t ^ n)⁻¹ * z := by rw [hθ, Algebra.smul_def, ← h_step_55273]; rfl
  have h_step_10554 : IsIntegral (Algebra.adjoin F ({t⁻¹} : Set K)) θ := by
    have h := aeval_of_poly_alg_hom_lem_3 hu (polyFinsetCoeffDef_7 n G)
      (by rw [poly_alg_hom_of_coeff_lem aux_sym_9449 aux_sym_8921.2, hM.root, zero_div])
    rw [eq_of_poly_lem_54 h_step_41509,
      aeval_eq_of_poly_lem_19 (p := G.leadingCoeff) aux_sym_9449 (aux_sym_8921.2 G.natDegree)] at h
    rw [h_step_8129, hz]
    convert h using 1
    field_simp
  have h_step_35665 : IntermediateField.adjoin F⟮t⟯ ({θ} : Set K) = ⊤ := by
    rw [h_step_8129]
    exact intermediate_field_eq_lem_20 (inv_mem (pow_mem (IntermediateField.mem_adjoin_simple_self F t) n))
      (inv_ne_zero (pow_ne_zero _ aux_sym_9449)) hgen
  set δ' := aeval θ (derivative (minpoly F⟮t⟯ θ)) with aux_sym_5513
  have hrel : δ = (t ^ n) ^ (G.natDegree - 1) * δ' := by
    have h1 : minpoly F⟮t⟯ θ = (minpoly F⟮t⟯ z).scaleRoots c :=
      IsIntegrallyClosed.minpoly_smul hc0 (Algebra.IsIntegral.isIntegral z)
    have h2 := poly_aeval_eq_lem_2 (minpoly F⟮t⟯ z) c z
    rw [← h1, h_step_36857] at h2
    simp only [Algebra.smul_def, map_pow] at h2
    change (c : K) * δ' = (c : K) ^ G.natDegree * δ at h2
    rw [h_step_55273] at h2
    obtain ⟨e, he⟩ : ∃ e, G.natDegree = e + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hM.natDegree_pos).symm⟩
    rw [he, pow_succ] at h2
    rw [he, Nat.add_sub_cancel]
    have hT : t ^ n ≠ 0 := pow_ne_zero _ aux_sym_9449
    have h3 : δ' = ((t ^ n)⁻¹) ^ e * δ := mul_left_cancel₀ (inv_ne_zero hT) (by rw [h2]; ring)
    rw [h3, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hT, one_pow, one_mul]
  set M := 2 * n ^ 2 with hM2
  have hinf : ∀ w ∈ AuxNs3019.AuxNs6255.aux_decl_512 F K, δ ^ 2 * lt w * (t ^ M)⁻¹ ∈ auxDef_11221 F K t := by
    intro w hw O hO h_step_38711
    have h_step_30905 : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left h_step_38711
    have h := aeval_mem_of_intermediate_field_kaehler_lem hu heq h_step_10554 h_step_35665 aux_sym_6587 h_step_28785 hw hO h_step_30905
    have hle : 2 * n * (G.natDegree - 1) ≤ M := by
      calc 2 * n * (G.natDegree - 1) ≤ 2 * n * n := Nat.mul_le_mul_left _ (by have := aux_sym_8921.1; omega)
        _ = M := by rw [hM2]; ring
    obtain ⟨j, hj⟩ : ∃ j, 2 * n * (G.natDegree - 1) + j = M + 2 :=
      ⟨M + 2 - 2 * n * (G.natDegree - 1), by omega⟩
    have aux_sym_5406 : t ^ M * t ^ 2 = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j := by
      rw [← pow_add, ← hj, pow_add, ← pow_mul, ← pow_mul]
      congr 2
      ring
    have hinv : ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹ = t ^ 2 * (t ^ j)⁻¹ := by
      calc ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹
          = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by field_simp
        _ = t ^ M * t ^ 2 * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by rw [aux_sym_5406]
        _ = t ^ 2 * (t ^ j)⁻¹ := by field_simp
    have key : δ ^ 2 * lt w * (t ^ M)⁻¹ = δ' ^ 2 * aux_sym_6587 w * -(t⁻¹ ^ j) := by
      rw [hlu, hrel, inv_pow]
      calc ((t ^ n) ^ (G.natDegree - 1) * δ') ^ 2 * lt w * (t ^ M)⁻¹
          = δ' ^ 2 * lt w * (((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹) := by ring
        _ = δ' ^ 2 * (-t ^ 2 * lt w) * -(t ^ j)⁻¹ := by rw [hinv]; ring
    rw [key]
    exact mul_mem h (neg_mem (pow_mem h_step_30905 j))
  obtain ⟨m₁, e, he1, aux_sym_5187, h_step_9279⟩ := aux_lem_22334 F K hK t ht
  obtain ⟨m₂, f, hf1, hf2, h_step_39363⟩ := aux_lem_9921 F K hK t ht
  have hm₁ : Module.finrank F⟮t⟯ K = m₁ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk he1 aux_sym_5187.ge), Fintype.card_fin]
  have hm₂ : Module.finrank F⟮t⟯ K = m₂ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hf1 hf2.ge), Fintype.card_fin]
  obtain rfl : m₂ = m₁ := hm₂.symm.trans hm₁
  obtain ⟨ω, d, h_step_23599⟩ := aux_lem_10896 aux_lem_29353 F K hK t ht m₂ e f he1 aux_sym_5187 h_step_9279 hf1 hf2 h_step_39363
  obtain ⟨ω', d', l₀, hnb⟩ := aux_lem_16336 aux_lem_3414 F K hK t ht m₂ ω d h_step_23599
  let b : Module.Basis (Fin m₂) F⟮t⟯ K := Module.Basis.mk hnb.indep hnb.span.ge
  have hb : ∀ l, b l = ω' l := fun l ↦ Module.Basis.mk_apply _ _ _
  have hd' : ∀ l, 0 ≤ d' l := fun l ↦ by
    by_cases h : l = l₀
    · rw [h, hnb.zero]
    · exact (hnb.pos l h).le
  set g := IntermediateField.AdjoinSimple.gen F t with hg
  have h_step_18697 : (g : K) = t := IntermediateField.AdjoinSimple.coe_gen F t
  have hcoe : ∀ q : F[X], ((aeval g q : F⟮t⟯) : K) = aeval t q := fun q ↦ by
    rw [← IntermediateField.algebraMap_apply, ← aeval_algebraMap_apply,
      IntermediateField.algebraMap_apply, h_step_18697]
  have h_step_40667 : ∀ x ∈ auxDef_12189 F K t, x * (t ^ M)⁻¹ ∈ auxDef_11221 F K t →
      ∀ l, ∃ q ∈ Polynomial.degreeLT F (M + 1), aeval g q = b.repr x l := by
    intro x hx hx' l
    obtain ⟨p, hp⟩ := (hnb.fin x).1 hx
    obtain ⟨a, b', aux_sym_989, hab, h_step_50490⟩ := (hnb.inf _).1 hx'
    have h_step_2415 : ∀ l, t ^ (-d' l) = (t ^ (d' l).toNat)⁻¹ := fun l ↦ by
      rw [zpow_neg, ← zpow_natCast, Int.toNat_of_nonneg (hd' l)]
    simp only [h_step_2415] at h_step_50490
    have h_step_24246 : b.repr x l = aeval g (p l) := by
      have : x = ∑ l, aeval g (p l) • b l := by
        rw [hp]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hb, Algebra.smul_def, IntermediateField.algebraMap_apply, hcoe]
      rw [this, b.repr_sum_self]
    have hsum : ∑ l, (aeval g (p l) * (g ^ M)⁻¹ - aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) •
        ω' l = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have e1 : ∑ l, (aeval g (p l) * (g ^ M)⁻¹) • ω' l = x * (t ^ M)⁻¹ := by
        rw [hp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, h_step_18697]
        ring
      have e2 : ∑ l, (aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) • ω' l =
          x * (t ^ M)⁻¹ := by
        rw [h_step_50490]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, hcoe, h_step_18697]
        ring
      rw [e1, e2]
    have aux_sym_8282 := congrArg ((↑) : F⟮t⟯ → K) (Fintype.linearIndependent_iff.1 hnb.indep _ hsum l)
    push_cast at aux_sym_8282
    rw [hcoe, hcoe, hcoe, h_step_18697] at aux_sym_8282
    have hbt : aeval t (b' l) ≠ 0 := fun h ↦ aux_sym_989 l (h_step_8229 (h.trans (map_zero _).symm))
    have aux_sym_8159 : p l * b' l * X ^ (d' l).toNat = a l * X ^ M := by
      apply h_step_8229
      simp only [map_mul, map_pow, aeval_X]
      field_simp at aux_sym_8282
      linear_combination aux_sym_8282
    suffices hle : (p l).natDegree ≤ M from ⟨p l, Polynomial.mem_degreeLT.2 ((degree_le_natDegree).trans_lt
      (by exact_mod_cast Nat.lt_succ_of_le hle)), h_step_24246.symm⟩
    by_cases hp0 : p l = 0
    · rw [hp0, natDegree_zero]; exact Nat.zero_le _
    have ha0 : a l ≠ 0 := by
      rintro h
      rw [h, zero_mul] at aux_sym_8159
      exact mul_ne_zero (mul_ne_zero hp0 (aux_sym_989 l)) (pow_ne_zero _ X_ne_zero) aux_sym_8159
    have h1 := congrArg natDegree aux_sym_8159
    rw [natDegree_mul (mul_ne_zero hp0 (aux_sym_989 l)) (pow_ne_zero _ X_ne_zero), natDegree_mul hp0 (aux_sym_989 l),
      natDegree_mul ha0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow, natDegree_X_pow] at h1
    have := hab l
    omega
  have : Module.Finite F (Polynomial.degreeLT F (M + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F (M + 1)).symm
  let V : Submodule F (Fin m₂ → F⟮t⟯) := LinearMap.range (LinearMap.pi fun l : Fin m₂ ↦
    ((aeval g).toLinearMap.comp (Polynomial.degreeLT F (M + 1)).subtype).comp (LinearMap.proj l))
  have h_step_13981 : Module.finrank F V ≤ m₂ * (M + 1) := by
    refine (LinearMap.finrank_range_le _).trans_eq ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      (Polynomial.degreeLTEquiv F (M + 1)).finrank_eq, Module.finrank_fin_fun]
  let Ψ : Ω[K⁄F] →ₗ[F] (Fin m₂ → F⟮t⟯) :=
    { toFun := fun w l ↦ b.repr (δ ^ 2 * lt w) l
      map_add' := fun w w' ↦ by funext l; simp [mul_add]
      map_smul' := fun r w ↦ by
        funext l
        simp only [LinearMap.map_smul_of_tower, RingHom.id_apply, Pi.smul_apply, mul_smul_comm]
        rw [← algebraMap_smul (A := F⟮t⟯) r (δ ^ 2 * lt w), map_smul, Finsupp.smul_apply,
          algebraMap_smul] }
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : b.repr (δ ^ 2 * lt w) = 0 := Finsupp.ext fun l ↦ congrFun hw l
    rw [LinearEquiv.map_eq_zero_iff, mul_eq_zero] at h1
    rw [hlt w, h1.resolve_left (pow_ne_zero _ aux_sym_6035), zero_smul]
  have hrange : ∀ w ∈ AuxNs3019.AuxNs6255.aux_decl_512 F K, Ψ w ∈ V := by
    intro w hw
    choose q hq hq' using h_step_40667 _ (h_step_50517 w hw) (hinf w hw)
    exact ⟨fun l ↦ ⟨q l, hq l⟩, funext fun l ↦ hq' l⟩
  let Φ : AuxNs3019.AuxNs6255.aux_decl_512 F K →ₗ[F] V :=
    (Ψ.domRestrict _).codRestrict V fun w ↦ hrange w w.2
  have hΦ : Function.Injective Φ := fun w w' h ↦ Subtype.ext (hΨ (congrArg Subtype.val h))
  calc AuxNs3019.AuxNs6255.aux_sym_2928 F K = Module.finrank F (AuxNs3019.AuxNs6255.aux_decl_512 F K) := rfl
    _ ≤ Module.finrank F V := LinearMap.finrank_le_finrank_of_injective hΦ
    _ ≤ m₂ * (M + 1) := h_step_13981
    _ ≤ n * (2 * n ^ 2 + 1) := by
      refine Nat.mul_le_mul_right _ ?_
      rw [← hm₁, ← hM.natDegree_eq]
      exact aux_sym_8921.1

private theorem aux_le_lem_10040 (n : ℕ) : n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> norm_num
  · calc n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ 4 := by
          nlinarith [Nat.zero_le (n ^ 4), Nat.zero_le (n ^ 3)]
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_le_lem_7862 {G G' : ℕ → ℕ} (hL : aux_sym_5167.V.aux_sym_7037.Lift G G') (n : ℕ) :
    n ^ 2 * (2 * n - 1) ≤ G' n ∧ n * (2 * n ^ 2 + 1) ≤ G' n := by
  have aux_sym_8526 : id ≤ G := fun x =>
    calc x ≤ x + 2 := Nat.le_add_right x 2
      _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G x := hL.1.2 x
  have hG : n * (2 * n ^ 2 + 1) ≤ G' n :=
    calc n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ (n + 2) := aux_le_lem_10040 n
      _ ≤ G n := hL.1.2 n
      _ ≤ G^[98] (G n) := Function.id_le_iterate_of_id_le aux_sym_8526 98 (G n)
      _ = G^[99] n := (Function.iterate_succ_apply G 98 n).symm
      _ ≤ G' n := hL.2 n
  refine ⟨le_trans ?_ hG, hG⟩
  calc n ^ 2 * (2 * n - 1) ≤ n ^ 2 * (2 * n) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = n * (2 * n ^ 2) := by ring
    _ ≤ n * (2 * n ^ 2 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem aux_lem_15060 : auxDef_2846 := by
  intro _ G G' hL k K _ _ _ _ P t y n hC hM hD
  obtain ⟨h_step_29503, hgen⟩ := aux_le_lem_7862 hL n
  refine ⟨fun hP => ?_, (le_of_poly_lem_54 hC hM hD).trans hgen⟩
  calc {p : k × k | P.evalEval p.1 p.2 = 0}.encard
      ≤ ({p : k × k | P.evalEval p.1 p.2 = 0 ∧ (derivative P).evalEval p.1 p.2 ≠ 0} ∪
          {p : k × k | P.evalEval p.1 p.2 = 0 ∧ (derivative P).evalEval p.1 p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : (derivative P).evalEval p.1 p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (aux_decl_252 k K).encard + ((n ^ 2 * (2 * n - 1) : ℕ) : ℕ∞) :=
        add_le_add
          (aux_sym_5167.aux_sym_9420.AuxNs527.ne_zero_of_poly_lem_8
            aux_sym_5167.aux_sym_9420.aux_lem_23841 hC hM hP)
          (by push_cast; exact aux_sym_5167.aux_sym_9420.aux_lem_6622 k K P t y n hM hD hP)
    _ ≤ _ := add_le_add le_rfl (Nat.cast_le.2 h_step_29503)

end AuxNs3019.AuxNs6255
