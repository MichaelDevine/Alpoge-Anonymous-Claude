module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation35
public import Proofs.Derivation.DerivationMvpolyFinset8
public import Proofs.Derivation.DerivationKaehlerMvpoly9

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial DerivationMvpolyNs26 aux_sym_5167.V.AuxNs1561

namespace IntermediateFieldDerivationNs55
variable {t : ℕ}

private theorem aeval_eq_of_mvpoly_lem_114 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

variable (t) in
def auxDef_2379 (a : Fin t) : (mvpolyLocalizationDef_6 t)ˣ :=
  Units.mk0 (algebraMap (MvPolynomial (Fin t) ℚ) (mvpolyLocalizationDef_6 t) (X a))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero a))

theorem mvpoly_alg_hom_eq_lem_8 (a : Fin t) :
    (auxDef_2379 t a : mvpolyLocalizationDef_6 t) = algebraMap (MvPolynomial (Fin t) ℚ) (mvpolyLocalizationDef_6 t) (X a) := rfl

variable (t) in
def auxDef_13871 : Fin (t + t + 1) → mvpolyLocalizationDef_6 t := aux_sym_313 (auxDef_2379 t)

variable (t) in
def mvpolyFinsetProdDef_9 : Fin (t + t + 1) → MvPolynomial (Fin t) ℚ :=
  Fin.cons (∏ i, X i) (Fin.append (fun i => X i * ∏ j, X j) fun i => ∏ j ∈ Finset.univ.erase i, X j)

theorem aeval_prod_eq_lem_3 {L : Type} [Field L] [Algebra ℚ L] (w : Fin t → Lˣ) :
    (fun l => aeval (fun i => (w i : L)) (mvpolyFinsetProdDef_9 t l)) = (∏ i, (w i : L)) • aux_sym_313 w := by
  refine aux_eq_lem_15120 ?_ (fun i => ?_) fun i => ?_
  · simp [mvpolyFinsetProdDef_9, map_prod]
  · rw [Pi.smul_apply, aux_eq_lem_3031, smul_eq_mul]
    simp [mvpolyFinsetProdDef_9, auxDef_7169, map_prod, mul_comm]
  · rw [Pi.smul_apply, aux_eq_lem_13162, smul_eq_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [mvpolyFinsetProdDef_9, auxDef_7666, Fin.cons_succ, Fin.append_right, map_prod, aeval_X]
    field_simp

theorem aeval_eq_zero_of_mvpoly_lem_37 {q : MvPolynomial (Fin (t + t + 1)) ℚ} {m : ℕ} (hq : q.IsHomogeneous m)
    (h : aeval (auxDef_13871 t) q = 0) {L : Type} [Field L] [Algebra ℚ L] (w : Fin t → Lˣ) :
    aeval (aux_sym_313 w) q = 0 := by
  have hM : aeval (mvpolyFinsetProdDef_9 t) q = 0 := by
    refine (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin t) ℚ) (mvpolyLocalizationDef_6 t))).1 ?_
    have h1 := comp_aeval_apply (mvpolyFinsetProdDef_9 t) (IsScalarTower.toAlgHom ℚ _ (mvpolyLocalizationDef_6 t)) q
    have h2 : ∀ p, IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin t) ℚ) (mvpolyLocalizationDef_6 t) p =
        aeval (fun i => (auxDef_2379 t i : mvpolyLocalizationDef_6 t)) p := fun p => by
      conv_lhs => rw [← aeval_X_left_apply p]
      exact comp_aeval_apply X _ p
    simp only [IsScalarTower.coe_toAlgHom'] at h1 h2
    rw [h1]
    simp only [h2]
    rw [aeval_prod_eq_lem_3, aeval_eq_of_mvpoly_lem_114 hq, ← auxDef_13871, h, mul_zero]
  have h3 := comp_aeval_apply (mvpolyFinsetProdDef_9 t) (aeval fun i => (w i : L)) q
  rw [hM, map_zero, aeval_prod_eq_lem_3, aeval_eq_of_mvpoly_lem_114 hq] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (w i).ne_zero))

private theorem alg_hom_mem_lem_45 (p : MvPolynomial (Fin t) ℚ) :
    algebraMap (MvPolynomial (Fin t) ℚ) (mvpolyLocalizationDef_6 t) p ∈
      IntermediateField.adjoin ℚ (Set.range (auxDef_13871 t)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨auxDef_7169 i, by simp [auxDef_13871, mvpoly_alg_hom_eq_lem_8]⟩)

variable (t) in
theorem aux_lem_33333 : (aux_sym_4531 ℚ t).intermediateFieldMvpolyAevalDef 0 (auxDef_13871 t) := by
  refine ⟨(aeval_iff_lem_11 (k := ℚ)).2 ⟨rfl, aux_eq_lem_9670 _, aeval_eq_zero_lem_9 _⟩, ?_, ?_⟩
  · rw [eq_top_iff]
    intro z _
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin t) ℚ) z
    exact div_mem (alg_hom_mem_lem_45 p) (alg_hom_mem_lem_45 q)
  · intro L _ _ P q m hq h
    obtain ⟨u, _, hu⟩ := (aux_lem_30888 P).aux_lem_11091 (AuxNs3590.AuxStruct13.aux_lem_21389 P)
    rw [hu, aeval_eq_of_mvpoly_lem_114 hq, aeval_eq_zero_of_mvpoly_lem_37 hq h, mul_zero]

variable (t) in
def mvpolyDef_100 (a : Fin t) : MvPolynomial (Fin (t + t + 1)) ℚ := X (auxDef_7169 a) + X (auxDef_7666 a) - X 0 - X 0

theorem aux_lem_4345 (a : Fin t) : (mvpolyDef_100 t a).IsHomogeneous 1 :=
  (((isHomogeneous_X ℚ _).add (isHomogeneous_X ℚ _)).sub (isHomogeneous_X ℚ _)).sub (isHomogeneous_X ℚ _)

theorem eq_of_aeval_lem_9 {L : Type} [Field L] [Algebra ℚ L] {w : Fin t → Lˣ}
    (h : ∀ a, aeval (aux_sym_313 w) (mvpolyDef_100 t a) = 0) (a : Fin t) : (w a : L) = 1 := by
  have key : ((w a : L) - 1) ^ 2 = (w a : L) * aeval (aux_sym_313 w) (mvpolyDef_100 t a) := by
    simp only [mvpolyDef_100, map_add, map_sub, aeval_X, aux_eq_lem_3031, aux_eq_lem_13162, aux_eq_lem_9670]
    rw [mul_sub, mul_sub, mul_add, mul_inv_cancel₀ (w a).ne_zero]
    ring
  rw [h a, mul_zero] at key
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 key)

theorem aux_lem_3849 : (aux_sym_4531 ℚ 2).intermediateFieldMvpolyAevalDef_6 (mvpolyLocalizationDef_6 2) (mvpolyDef_100 2) := by
  intro L _ _ b x hx hσ
  obtain ⟨rfl, h0, he⟩ := (aeval_iff_lem_11 (k := ℚ)).1 hx
  obtain ⟨w, rfl⟩ := eq_of_aeval_lem he h0
  have hw := eq_of_aeval_lem_9 hσ
  have hbot : IntermediateField.adjoin ℚ (Set.range (aux_sym_313 w)) = ⊥ := by
    refine le_bot_iff.1 (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨l, rfl⟩
    have hl : aux_sym_313 w l = 1 := by
      rcases aux_sym_3886 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [hw]
    rw [hl]
    exact one_mem _
  letI : Algebra ℚ (IntermediateField.adjoin ℚ (Set.range (aux_sym_313 w))) :=
    (IntermediateField.adjoin ℚ (Set.range (aux_sym_313 w))).algebra'
  have halg : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ (Set.range (aux_sym_313 w))) := by
    refine ⟨fun y => ?_⟩
    have hy : (y : L) ∈ (⊥ : IntermediateField ℚ L) := hbot ▸ y.2
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hy
    have aux_sym_4921 : y = algebraMap ℚ _ q := Subtype.ext (by rw [← hq]; rfl)
    rw [aux_sym_4921]
    exact isAlgebraic_algebraMap q
  rw [trdeg_eq_zero_iff.2 halg, zero_add]
  have hind : AlgebraicIndependent ℚ (fun i : Fin 2 => (auxDef_2379 2 i : mvpolyLocalizationDef_6 2)) :=
    (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
      (f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) (mvpolyLocalizationDef_6 2)) (IsFractionRing.injective _ _)
  simpa using hind.cardinalMk_le_trdeg

variable (t) in
def derivationDef_11 (a : Fin t) : Derivation ℚ (mvpolyLocalizationDef_6 t) (mvpolyLocalizationDef_6 t) :=
  (auxDef_2379 t a : mvpolyLocalizationDef_6 t) • aux_decl_570 t a

theorem aux_eq_lem_9300 (a : Fin t) : derivationDef_11 t a (auxDef_2379 t a) = auxDef_2379 t a := by
  rw [derivationDef_11, Derivation.smul_apply, mvpoly_alg_hom_eq_lem_8, mvpoly_alg_hom_eq_lem_61, if_pos rfl, smul_eq_mul, mul_one]

theorem aux_eq_lem_1771 (a : Fin t) :
    derivationDef_11 t a (auxDef_2379 t a : mvpolyLocalizationDef_6 t)⁻¹ = -(auxDef_2379 t a : mvpolyLocalizationDef_6 t)⁻¹ := by
  have h0 := (auxDef_2379 t a).ne_zero
  rw [Derivation.leibniz_inv, aux_eq_lem_9300, smul_eq_mul]
  field_simp

theorem alg_hom_mem_lem_57 (a a' : Fin t) :
    (aux_sym_4531 ℚ t).aux_sym_42 a' 0 (auxDef_13871 t) (derivationDef_11 t a) ∈ (algebraMap ℚ (mvpolyLocalizationDef_6 t)).range := by
  rw [auxDef_13871, eq_of_derivation_lem_607, derivationDef_11, Derivation.smul_apply]
  simp only [mvpoly_alg_hom_eq_lem_8, mvpoly_alg_hom_eq_lem_61, smul_eq_mul]
  split_ifs with h
  · subst h
    exact ⟨1, by rw [map_one, mul_one, ← mvpoly_alg_hom_eq_lem_8, inv_mul_cancel₀ (auxDef_2379 t a').ne_zero]⟩
  · exact ⟨0, by simp⟩

private theorem list_le_of_derivation_alg_hom_lem {K : Type} [Field K] [Algebra ℚ K] (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) (D : Derivation ℚ K K) (f : K) (c₀ c₁ c₂ : ℚ)
    (h : algebraMap ℚ K c₀ * f + algebraMap ℚ K c₁ * D f + algebraMap ℚ K c₂ * D (D f) = 1) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n D).foldr (fun D g => D g) f) := by
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  have h_step_12338 : ∀ (c : ℚ) (g : K), O.valuation g < 1 → O.valuation (algebraMap ℚ K c * g) < 1 := fun c g hg => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO c))) hg
  have h0 := h_step_12338 c₀ f (aux_sym_8036 0)
  have h1 := h_step_12338 c₁ (D f) (aux_sym_8036 1)
  have h2 := h_step_12338 c₂ (D (D f)) (aux_sym_8036 2)
  have hlt := O.valuation.map_add_lt (O.valuation.map_add_lt h0 h1) h2
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem aux_lem_5379 (O : ValuationSubring (mvpolyLocalizationDef_6 t)) (hO : ∀ c : ℚ, algebraMap ℚ (mvpolyLocalizationDef_6 t) c ∈ O)
    (a : Fin t) {b : Fin (t + t + 1)} (hb : b = 0 ∨ b = auxDef_7169 a ∨ b = auxDef_7666 a) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n (derivationDef_11 t a)).foldr (fun D g => D g)
      (aeval (fun l => auxDef_13871 t l / auxDef_13871 t b) (mvpolyDef_100 t a))) := by
  set P := (auxDef_2379 t a : mvpolyLocalizationDef_6 t)
  have hP0 : P ≠ 0 := (auxDef_2379 t a).ne_zero
  have hP : derivationDef_11 t a P = P := aux_eq_lem_9300 a
  have hQ : derivationDef_11 t a P⁻¹ = -P⁻¹ := aux_eq_lem_1771 a
  have hf : aeval (fun l => auxDef_13871 t l / auxDef_13871 t b) (mvpolyDef_100 t a) =
      P / auxDef_13871 t b + P⁻¹ / auxDef_13871 t b - 1 / auxDef_13871 t b - 1 / auxDef_13871 t b := by
    simp only [mvpolyDef_100, map_add, map_sub, aeval_X, auxDef_13871, aux_eq_lem_3031, aux_eq_lem_13162, aux_eq_lem_9670]
    rfl
  rcases hb with rfl | rfl | rfl
  · have hf' : aeval (fun l => auxDef_13871 t l / auxDef_13871 t 0) (mvpolyDef_100 t a) = P + P⁻¹ - 1 - 1 := by
      rw [hf, auxDef_13871, aux_eq_lem_9670, div_one, div_one, div_one]
    rw [hf']
    refine list_le_of_derivation_alg_hom_lem O hO _ _ (-1 / 2) 0 (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, hP, hQ, Derivation.map_one_eq_zero, map_div₀, map_one, map_zero,
      map_ofNat]
    ring
  · have hf' : aeval (fun l => auxDef_13871 t l / auxDef_13871 t (auxDef_7169 a)) (mvpolyDef_100 t a) =
        1 + P⁻¹ * P⁻¹ - P⁻¹ - P⁻¹ := by
      rw [hf, auxDef_13871, aux_eq_lem_3031, div_self hP0]
      simp only [div_eq_mul_inv, one_mul]
      rfl
    rw [hf']
    refine list_le_of_derivation_alg_hom_lem O hO _ _ 1 (3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hQ, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring
  · have hf' : aeval (fun l => auxDef_13871 t l / auxDef_13871 t (auxDef_7666 a)) (mvpolyDef_100 t a) =
        P * P + 1 - P - P := by
      rw [hf, auxDef_13871, aux_eq_lem_13162, div_self (inv_ne_zero hP0)]
      simp only [div_inv_eq_mul, one_mul]
      rfl
    rw [hf']
    refine list_le_of_derivation_alg_hom_lem O hO _ _ 1 (-3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hP, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring

theorem aux_sym_6606 [NeZero t] : (aux_sym_4531 ℚ t).derivationMvpolyAlgHomDef_4 0 (auxDef_13871 t) (mvpolyDef_100 t) := by
  intro O b hO _ _
  obtain ⟨a, hb⟩ : ∃ a, b = 0 ∨ b = auxDef_7169 a ∨ b = auxDef_7666 a := by
    rcases aux_sym_3886 b with h | ⟨a, h⟩ | ⟨a, h⟩
    exacts [⟨0, Or.inl h⟩, ⟨a, Or.inr (Or.inl h)⟩, ⟨a, Or.inr (Or.inr h)⟩]
  obtain ⟨n, hn⟩ := aux_lem_5379 O hO a hb
  exact ⟨a, List.replicate n (derivationDef_11 t a), fun D hD a' => (List.eq_of_mem_replicate hD) ▸ alg_hom_mem_lem_57 a a', hn⟩

end IntermediateFieldDerivationNs55

open IntermediateFieldDerivationNs55 in
theorem aux_exists_lem_173 : ∃ ξ : Fin (2 + 2 + 1) → mvpolyLocalizationDef_6 2, (aux_sym_4531 ℚ 2).intermediateFieldMvpolyAevalDef 0 ξ ∧
    (∀ a, (mvpolyDef_100 2 a).IsHomogeneous 1) ∧ (aux_sym_4531 ℚ 2).intermediateFieldMvpolyAevalDef_6 (mvpolyLocalizationDef_6 2) (mvpolyDef_100 2) ∧
    (aux_sym_4531 ℚ 2).derivationMvpolyAlgHomDef_4 0 ξ (mvpolyDef_100 2) :=
  ⟨auxDef_13871 2, aux_lem_33333 2, aux_lem_4345, aux_lem_3849, aux_sym_6606⟩

end AuxNs3019.AuxNs3294
