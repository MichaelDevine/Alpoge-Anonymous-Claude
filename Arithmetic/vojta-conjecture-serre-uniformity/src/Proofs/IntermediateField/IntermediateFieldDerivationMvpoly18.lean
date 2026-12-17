module
public import Proofs.MvPolynomial.MvpolyPolyMatrixLe4
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyIff4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs2066
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open Fintype (card)
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs2066.AuxNs3913 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs2066.AuxNs291 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs2066.AuxNs4317

section AuxNs5739
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ}
  (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (aux_sym_3549 : γ → k)

def mvpolyOptionDef_22 (aux_sym_6987 : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Option (Fin s → σ ⊕ Fin r) → MvPolynomial (Option (Fin s)) k :=
  fun o => Option.elim o (mvpolyOptionSumDef_4 𝒮 aux_sym_3549 aux_sym_6987 I l) fun I' => mvpolyPolyOptionDef_5 𝒮 aux_sym_3549 * mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I'

def aux_sym_4738 (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k := mvpolyPolyOptionDef_5 𝒮 aux_sym_3549 * mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem aeval_eval_of_mvpoly_lem_8 {S : Type} [CommRing S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (p : MvPolynomial (Option (Fin s)) k) :
    (optionEquivLeft k (Fin s) p).eval₂ (aeval t).toRingHom ϑ = aeval (aux_sym_296 t ϑ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p n hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases n with
    | none => simp [optionEquivLeft_X_none, aux_sym_296]
    | some i => simp [optionEquivLeft_X_some, aux_sym_296]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem aeval_eq_of_mvpoly_option_lem_3 (ϑ : auxDef_4370 k s) (p : MvPolynomial (Option (Fin s)) k) :
    Polynomial.aeval ϑ (optionEquivLeft k (Fin s) p) = aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) p := by
  have aux_sym_5060 : algebraMap (MvPolynomial (Fin s) k) (auxDef_4370 k s) = (aeval mvpolyAlgHomDef_30).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => by simp [mvpolyAlgHomDef_30])
    simp [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin s) k) (auxDef_4370 k s)]
  rw [Polynomial.aeval_def, aux_sym_5060, aeval_eval_of_mvpoly_lem_8]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem of_mvpoly_lem_188 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    optionEquivLeft k (Fin s) (subst aux_sym_3549 h) =
      h.map (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (aux_sym_3549 g)) X)) := by
  have hc : (optionEquivLeft k (Fin s)).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (aux_sym_3549 g)) (fun i => X (some i)))) =
      Polynomial.C.comp (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (aux_sym_3549 g)) X)) := by
    refine MvPolynomial.ringHom_ext (fun n => by simp) (fun i => ?_)
    cases i <;> simp [optionEquivLeft_C, optionEquivLeft_X_some]
  have := Polynomial.hom_eval₂ h
    (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (aux_sym_3549 g)) (fun i => X (some i))))
    (optionEquivLeft k (Fin s)).toRingHom (X none)
  simp only [subst]
  rw [show (optionEquivLeft k (Fin s)) _ = (optionEquivLeft k (Fin s)).toRingHom _ from rfl, this, hc]
  simp [optionEquivLeft_X_none, Polynomial.map]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem poly_lem_117 : (optionEquivLeft k (Fin s) (subst aux_sym_3549 𝒮.W)).Monic := by
  rw [of_mvpoly_lem_188]
  exact 𝒮.monic.map _

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem poly_le_lem_146 : (optionEquivLeft k (Fin s) (subst aux_sym_3549 𝒮.W)).natDegree ≤ 𝒮.W.natDegree := by
  rw [of_mvpoly_lem_188]
  exact Polynomial.natDegree_map_le

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem aux_lem_4198 : AlgebraicIndependent k (mvpolyAlgHomDef_30 : Fin s → auxDef_4370 k s) := by
  have hinj : Function.Injective (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (auxDef_4370 k s)) := by
    rw [IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) k)
      (FractionRing (MvPolynomial (Fin s) k)) (auxDef_4370 k s), RingHom.coe_comp]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) k)) (auxDef_4370 k s)).injective.comp
      (IsFractionRing.injective _ _)
  have h := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
  have he : (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (auxDef_4370 k s)) ∘ X = mvpolyAlgHomDef_30 := by
    funext i
    simp [mvpolyAlgHomDef_30]
  rwa [he] at h

theorem aux_le_lem_253 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : b ≤ G b ∧ b * b ≤ G b := by
  have h1 : 1 ≤ a + b + 2 := by omega
  have h2 : 2 ≤ (a + 10) ^ 2 := by nlinarith
  have hsq : b * b ≤ (a + b + 2) ^ 2 := by nlinarith
  have hp : (a + b + 2) ^ 2 ≤ aux_sym_6031 a b := Nat.pow_le_pow_right h1 h2
  refine ⟨?_, hsq.trans (hp.trans (hG.2 b))⟩
  have : b ≤ (a + b + 2) ^ 2 := by nlinarith
  exact this.trans (hp.trans (hG.2 b))

theorem aux_le_lem_9784 {a : ℕ} {G G' : ℕ → ℕ} (hS : AuxNs57 a G G') (g : ℕ) : g * G (aux_sym_6031 a g) ≤ G' g := by
  have hF := hS.1
  have hmono : Monotone fun n => G^[n] g := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Function.iterate_succ_apply']
    exact (aux_le_lem_253 hF _).1
  have h1 : aux_sym_6031 a g ≤ G g := hF.2 g
  have h2 : G (aux_sym_6031 a g) ≤ G (G g) := hF.1 h1
  have h3 : g ≤ G (G g) := (aux_le_lem_253 hF g).1.trans (aux_le_lem_253 hF (G g)).1
  have h4 : G (G g) * G (G g) ≤ G (G (G g)) := (aux_le_lem_253 hF _).2
  have h5 : G (G (G g)) ≤ G' g := by
    have : G^[3] g ≤ G^[9] g := hmono (by norm_num)
    exact this.trans (hS.2 g)
  calc g * G (aux_sym_6031 a g) ≤ G (G g) * G (G g) := Nat.mul_le_mul h3 h2
    _ ≤ G' g := h4.trans h5

theorem mvpoly_le_of_ring_hom_lem_4 {ι R T : Type} [CommSemiring R] [CommSemiring T] (f : R →+* T) (p : MvPolynomial ι R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (support_map_subset f p)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem intermediate_field_lem_38 {Ω : Type} [Field Ω] [CharZero Ω] {κ : IntermediateField ℚ Ω} (h : κ.FG) :
    (⊤ : IntermediateField ℚ κ).FG :=
  IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr h)

end AuxNs5739

section Relation
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] [CharZero k] {s r : ℕ}
  (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (aux_sym_3549 : γ → k)

theorem mvpoly_aeval_lem_50 {a : ℕ} {G : ℕ → ℕ} (h_step_28045 : AuxNs1556 a G) (hLog : AuxNs5957.intermediateFieldSubalgebraDef_3)
    (h_step_13557 : AuxNs5957.intermediateFieldDerivationDef_9) (h_step_14043 : AuxNs5957.intermediateFieldDerivationDef_13) (h_step_18801 : AuxNs4123)
    (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k) {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ}
    {g : ℕ} (hg : 𝒮.AuxNs32 ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a) (ϑ : auxDef_4370 k s)
    (hW : aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (subst aux_sym_3549 𝒮.W) = 0) (I : Fin s → σ ⊕ Fin r)
    (hd : aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (aux_sym_4738 𝒮 aux_sym_3549 I) ≠ 0) (l : σ ⊕ Fin r) :
    ∃ q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), q.Monic ∧ q.natDegree ≤ G (aux_sym_6031 a g) ∧
      (∀ n, (q.coeff n).totalDegree ≤ G (aux_sym_6031 a g)) ∧
      q.eval₂ (aeval fun i => aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (mvpolyOptionDef_22 𝒮 aux_sym_3549 (fun x => D (aux_sym_3549 x)) I l (some i)) /
          aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (aux_sym_4738 𝒮 aux_sym_3549 I)).toRingHom
        (aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (mvpolyOptionDef_22 𝒮 aux_sym_3549 (fun x => D (aux_sym_3549 x)) I l none) /
          aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (aux_sym_4738 𝒮 aux_sym_3549 I)) = 0 := by
  set pt := aux_sym_296 mvpolyAlgHomDef_30 ϑ
  set f : Option (Fin s → σ ⊕ Fin r) → auxDef_4370 k s :=
    fun o => aeval pt (mvpolyOptionDef_22 𝒮 aux_sym_3549 (fun x => D (aux_sym_3549 x)) I l o) / aeval pt (aux_sym_4738 𝒮 aux_sym_3549 I) with hf
  have hsa : s ≤ a := by omega
  have h_step_30850 : subst aux_sym_3549 𝒮.W ≠ 0 := by
    intro h0
    have := (poly_lem_117 𝒮 aux_sym_3549).ne_zero
    rw [h0, map_zero] at this
    exact this rfl
  have aux_sym_8921 := fun I' => aux_le_lem_7956 𝒮 aux_sym_3549 hg hs ha (fun x => D (aux_sym_3549 x)) I' l
  have hP : aeval pt (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549) ≠ 0 := by
    intro h0; apply hd; simp [aux_sym_4738, h0]
  have hnum : ∀ o, (mvpolyOptionDef_22 𝒮 aux_sym_3549 (fun x => D (aux_sym_3549 x)) I l o).totalDegree ≤ aux_sym_6031 a g ∧
      aeval pt (aux_sym_4738 𝒮 aux_sym_3549 I) * f o = aeval pt (mvpolyOptionDef_22 𝒮 aux_sym_3549 (fun x => D (aux_sym_3549 x)) I l o) := by
    intro o
    refine ⟨?_, mul_div_cancel₀ _ hd⟩
    cases o with
    | none => exact (aux_sym_8921 I).2.2
    | some I' => exact (aux_sym_8921 I').2.1
  have h_step_28292 : (f ∘ some) = fun I' => aeval pt (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I') / aeval pt (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I) := by
    funext I'
    simp only [Function.comp, hf, mvpolyOptionDef_22, aux_sym_4738, Option.elim, map_mul]
    exact mul_div_mul_left _ _ hP
  have hint := aeval_of_intermediate_field_derivation_lem_2 𝒮 aux_sym_3549 hLog h_step_13557 h_step_14043 h_step_18801 hfg D ϑ hW I hd l
  obtain ⟨q, hq, h_step_8192, hqc, h_step_12378⟩ := h_step_28045 (aux_sym_6031 a g) s k (auxDef_4370 k s) (Fin s → σ ⊕ Fin r) pt (subst aux_sym_3549 𝒮.W)
    (aux_sym_4738 𝒮 aux_sym_3549 I) (mvpolyOptionDef_22 𝒮 aux_sym_3549 (fun x => D (aux_sym_3549 x)) I l) f hsa h_step_30850 (aux_sym_8921 I).1 hW (aux_sym_8921 I).2.1 hd hnum
    (aux_lem_4198 (k := k)) (by rw [h_step_28292]; exact hint)
  exact ⟨q, hq, h_step_8192, hqc, h_step_12378⟩

theorem mvpoly_poly_ne_zero_of_intermediate_field_lem_2 {a : ℕ} {G G' : ℕ → ℕ} (h_step_49494 : AuxNs57 a G G') (h_step_28045 : AuxNs1556 a G)
    (hLog : AuxNs5957.intermediateFieldSubalgebraDef_3) (h_step_13557 : AuxNs5957.intermediateFieldDerivationDef_9) (h_step_14043 : AuxNs5957.intermediateFieldDerivationDef_13)
    (h_step_18801 : AuxNs4123) (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k)
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g : ℕ} (hg : 𝒮.AuxNs32 ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a)
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    ∃ Q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), Q.Monic ∧ Q.natDegree = G' g ∧
      (∀ n, (Q.coeff n).totalDegree ≤ G' g) ∧ ∀ ϑ : auxDef_4370 k s,
        aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (subst aux_sym_3549 𝒮.W) = 0 → aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (aux_sym_4738 𝒮 aux_sym_3549 I) ≠ 0 →
        Q.eval₂ (aeval fun i => aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (mvpolyOptionDef_22 𝒮 aux_sym_3549 (fun x => D (aux_sym_3549 x)) I l (some i)) /
            aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (aux_sym_4738 𝒮 aux_sym_3549 I)).toRingHom
          (aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (mvpolyOptionDef_22 𝒮 aux_sym_3549 (fun x => D (aux_sym_3549 x)) I l none) /
            aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (aux_sym_4738 𝒮 aux_sym_3549 I)) = 0 := by
  classical
  set aux_sym_5957 := optionEquivLeft k (Fin s) (subst aux_sym_3549 𝒮.W)
  set roots := (aux_sym_5957.map (algebraMap (MvPolynomial (Fin s) k) (auxDef_4370 k s))).roots.toFinset
  have aux_sym_8036 : aux_sym_5957.map (algebraMap (MvPolynomial (Fin s) k) (auxDef_4370 k s)) ≠ 0 :=
    ((poly_lem_117 𝒮 aux_sym_3549).map _).ne_zero
  have hmem : ∀ ϑ, ϑ ∈ roots ↔ aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (subst aux_sym_3549 𝒮.W) = 0 := by
    intro ϑ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots aux_sym_8036, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def, aeval_eq_of_mvpoly_option_lem_3]
  have hcard : roots.card ≤ g :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans
      ((poly_le_lem_146 𝒮 aux_sym_3549).trans hg.2.1.1)))
  let good : auxDef_4370 k s → Prop := fun ϑ =>
    aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (subst aux_sym_3549 𝒮.W) = 0 ∧ aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (aux_sym_4738 𝒮 aux_sym_3549 I) ≠ 0
  let aux_sym_10444 : auxDef_4370 k s → Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k) := fun ϑ =>
    if h : good ϑ then Classical.choose
      (mvpoly_aeval_lem_50 𝒮 aux_sym_3549 h_step_28045 hLog h_step_13557 h_step_14043 h_step_18801 hfg D hg hs ha ϑ h.1 I h.2 l) else 1
  have hq : ∀ ϑ, (aux_sym_10444 ϑ).Monic ∧ (aux_sym_10444 ϑ).natDegree ≤ G (aux_sym_6031 a g) ∧
      ∀ n, ((aux_sym_10444 ϑ).coeff n).totalDegree ≤ G (aux_sym_6031 a g) := by
    intro ϑ
    by_cases h : good ϑ
    · have := Classical.choose_spec
        (mvpoly_aeval_lem_50 𝒮 aux_sym_3549 h_step_28045 hLog h_step_13557 h_step_14043 h_step_18801 hfg D hg hs ha ϑ h.1 I h.2 l)
      simp only [aux_sym_10444, dite_eq_left h]
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    · simp only [aux_sym_10444, dite_eq_right h]
      refine ⟨Polynomial.monic_one, by simp, fun n => ?_⟩
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
  set Q₀ := ∏ ϑ ∈ roots, aux_sym_10444 ϑ
  have h_step_38679 : Q₀.Monic := Polynomial.monic_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1
  have hbound : roots.card * G (aux_sym_6031 a g) ≤ G' g :=
    (Nat.mul_le_mul_right _ hcard).trans (aux_le_lem_9784 h_step_49494 g)
  have h_step_3021 : Q₀.natDegree ≤ G' g := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1]
    refine (Finset.sum_le_sum fun ϑ _ => (hq ϑ).2.1).trans ?_
    simpa using hbound
  have h_step_12417 : ∀ n, (Q₀.coeff n).totalDegree ≤ G' g := by
    intro n
    refine (mvpoly_coeff_le_of_poly_lem_9 roots aux_sym_10444 (fun _ => G (aux_sym_6031 a g)) (fun ϑ _ => (hq ϑ).2.2) n).trans ?_
    simpa using hbound
  obtain ⟨h_step_30683, h_step_22423⟩ := poly_eq_of_mvpoly_lem_7 h_step_38679 h_step_3021
  refine ⟨Q₀ * Polynomial.X ^ (G' g - Q₀.natDegree), h_step_30683, h_step_22423,
    mvpoly_poly_le_lem_41 h_step_12417 _, fun ϑ hW hd => ?_⟩
  have h_step_52168 : good ϑ := ⟨hW, hd⟩
  have aux_sym_5102 : ϑ ∈ roots := (hmem ϑ).2 hW
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_finsetProd]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero aux_sym_5102 ?_) _
  have := Classical.choose_spec
    (mvpoly_aeval_lem_50 𝒮 aux_sym_3549 h_step_28045 hLog h_step_13557 h_step_14043 h_step_18801 hfg D hg hs ha ϑ h_step_52168.1 I h_step_52168.2 l)
  simp only [aux_sym_10444, dite_eq_left h_step_52168]
  exact this.2.2.2

end Relation

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs2066

namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 AuxNs2066
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs2066.AuxNs3913 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs2066.AuxNs291 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs2066.AuxNs4317

theorem aux_lem_10960 : auxDef_10344 := by
  intro hLog h_step_13557 h_step_14043 h_step_18801 h_step_8714 a G G' h_step_49494 h_step_28045 γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ c κ hc D hκ hs ha hg
  classical
  set aux_sym_3549 : γ → κ := fun x => ⟨c x, hc x⟩ with h_step_54076
  set aux_sym_6987 : γ → κ := fun x => D (aux_sym_3549 x) with hdk
  have hfg : (⊤ : IntermediateField ℚ κ).FG := intermediate_field_lem_38 hκ
  choose Q h_step_30683 h_step_22423 aux_sym_9943 hQe using
    fun I l => mvpoly_poly_ne_zero_of_intermediate_field_lem_2 𝒮 aux_sym_3549 h_step_49494 h_step_28045 hLog h_step_13557 h_step_14043 h_step_18801 hfg D hg hs ha I l
  refine ⟨fun I l k => MvPolynomial.map (algebraMap κ Ω) ((Q I l).coeff k),
    fun I l k => (mvpoly_le_of_ring_hom_lem_4 _ _).trans (aux_sym_9943 I l k), ?_⟩
  intro S' _ _ t ϑ
  intro c' hreg I y aux_sym_2099 v aux_sym_6589 l
  have he : ∀ h, mvpolyPolyEvalDef_14 c' t ϑ h = aeval (aux_sym_296 t ϑ) (subst aux_sym_3549 h) := fun h => aux_sym_9346 aux_sym_3549 t ϑ h
  have hB : mvpolyPolyEvalDef_14 c' t ϑ 𝒮.B ≠ 0 := fun h0 => hreg.2.2 l (by simp [AuxNs1544.aux_sym_271, h0])
  have hA : ∀ l', mvpolyPolyEvalDef_14 c' t ϑ (𝒮.A l') ≠ 0 := fun l' h0 => hreg.2.2 l' (by simp [AuxNs1544.aux_sym_271, h0])
  have hP : aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549) ≠ 0 := by
    simp only [mvpolyPolyOptionDef_5, map_mul, map_prod, ← he]
    exact mul_ne_zero (mul_ne_zero hreg.2.1 hB) (Finset.prod_ne_zero_iff.mpr fun l' _ => hA l')
  have h_step_19501 : ∀ I', 𝒮.aux_sym_14 c' t ϑ I' * aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549) ^ s = aeval (aux_sym_296 t ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I') :=
    fun I' => alg_hom_aeval_lem_5 𝒮 aux_sym_3549 t ϑ hP I'
  have hμ : aeval (aux_sym_296 t ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I) ≠ 0 := by
    rw [← h_step_19501 I]
    exact mul_ne_zero aux_sym_2099 (pow_ne_zero _ hP)
  have hd : aeval (aux_sym_296 t ϑ) (aux_sym_4738 𝒮 aux_sym_3549 I) ≠ 0 := by
    simp only [aux_sym_4738, map_mul]
    exact mul_ne_zero hP hμ
  have h_step_756 : v l = aeval (aux_sym_296 t ϑ) (mvpolyOptionDef_22 𝒮 aux_sym_3549 aux_sym_6987 I l none) / aeval (aux_sym_296 t ϑ) (aux_sym_4738 𝒮 aux_sym_3549 I) :=
    eq_div_of_mul_eq hd (alg_hom_aeval_lem_4 𝒮 aux_sym_3549 t ϑ aux_sym_6987 hP I y aux_sym_6589 l)
  have h_step_28292 : (fun I' => 𝒮.aux_sym_14 c' t ϑ I' / 𝒮.aux_sym_14 c' t ϑ I) =
      fun I' => aeval (aux_sym_296 t ϑ) (mvpolyOptionDef_22 𝒮 aux_sym_3549 aux_sym_6987 I l (some I')) / aeval (aux_sym_296 t ϑ) (aux_sym_4738 𝒮 aux_sym_3549 I) := by
    funext I'
    simp only [mvpolyOptionDef_22, aux_sym_4738, Option.elim, map_mul]
    rw [mul_div_mul_left _ _ hP, ← h_step_19501 I', ← h_step_19501 I, mul_div_mul_right _ _ (pow_ne_zero _ hP)]
  set F := aux_sym_4738 𝒮 aux_sym_3549 I * aux_decl_544 (Q I l) (G' g) (G' g) (mvpolyOptionDef_22 𝒮 aux_sym_3549 aux_sym_6987 I l) (aux_sym_4738 𝒮 aux_sym_3549 I) with hF
  have hgen : ∀ θ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)),
      Polynomial.aeval θ (optionEquivLeft κ (Fin s) (subst aux_sym_3549 𝒮.W)) = 0 →
        Polynomial.aeval θ (optionEquivLeft κ (Fin s) F) = 0 := by
    intro θ hθ
    rw [aeval_eq_of_mvpoly_option_lem_3] at hθ ⊢
    by_cases h0 : aeval (aux_sym_296 mvpolyAlgHomDef_30 θ) (aux_sym_4738 𝒮 aux_sym_3549 I) = 0
    · simp [F, h0]
    · rw [hF, map_mul, aeval_eval_eq_of_mvpoly_lem_68 _ (Q I l) _ _ (h_step_22423 I l).le (aux_sym_9943 I l) _ _ h0, hQe I l θ hθ h0]
      simp
  have hspec := h_step_8714 κ s _ _ (poly_lem_117 𝒮 aux_sym_3549) hgen S' t ϑ
    (by rw [aeval_eval_of_mvpoly_lem_8, ← he]; exact hreg.1)
  rw [aeval_eval_of_mvpoly_lem_8, hF, map_mul, aeval_eval_eq_of_mvpoly_lem_68 _ (Q I l) _ _ (h_step_22423 I l).le (aux_sym_9943 I l) _ _ hd] at hspec
  have aux_sym_6647 := (mul_eq_zero.mp ((mul_eq_zero.mp hspec).resolve_left hd)).resolve_left (pow_ne_zero _ hd)
  rw [coeff_eval_eq_of_mvpoly_lem_11 _ (h_step_30683 I l) (h_step_22423 I l), ← h_step_28292, ← h_step_756] at aux_sym_6647
  simpa [MvPolynomial.aeval_map_algebraMap] using aux_sym_6647

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
