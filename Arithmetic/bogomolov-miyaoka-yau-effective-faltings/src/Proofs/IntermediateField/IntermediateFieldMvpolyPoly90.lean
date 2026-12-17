import Proofs.MvPolynomial.MvpolyPolyLocalizationEq2
import Proofs.MvPolynomial.MvpolyComplexFinset5
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs3750
open MvPolynomial AuxNs6291 IntermediateField

abbrev aux_sym_2220 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem aeval_eq_of_mvpoly_complex_lem_7 {K : Type} [CommRing K] [Algebra ℂ K] (a b : K) (f : MvPolynomial (Fin 2) ℂ) :
    aeval ![a, b] (rename aux_sym_2220 f) = aeval ![b, a] f := by
  rw [aeval_rename, show (![a, b] ∘ aux_sym_2220 : Fin 2 → K) = ![b, a] from by funext j; fin_cases j <;> rfl]

theorem of_mvpoly_complex_lem_38 {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G) : Irreducible (rename aux_sym_2220 G) :=
  (MulEquiv.irreducible_iff (renameEquiv ℂ aux_sym_2220).toMulEquiv).2 hG

theorem aux_eq_lem_762 (f : MvPolynomial (Fin 2) ℂ) : rename aux_sym_2220 (rename aux_sym_2220 f) = f := by
  rw [rename_rename]
  have : (aux_sym_2220 ∘ aux_sym_2220 : Fin 2 → Fin 2) = id := by funext j; fin_cases j <;> rfl
  rw [this, rename_id_apply]

theorem of_mvpoly_complex_lem_79 {G H : MvPolynomial (Fin 2) ℂ} (h : rename aux_sym_2220 G ∣ rename aux_sym_2220 H) : G ∣ H := by
  have := map_dvd (rename aux_sym_2220 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) h
  rwa [aux_eq_lem_762, aux_eq_lem_762] at this

theorem aux_lem_28390 {K : Type} (z : Fin 2 → K) : ![z 0, z 1] = z := by
  funext j; fin_cases j <;> rfl

theorem alg_hom_lem_202 (C : AuxNs3853) : ∃ j, ∀ c : ℂ, C.z j ≠ algebraMap ℂ C.K c := by
  by_contra h
  push Not at h
  obtain ⟨x, hx, -⟩ := C.aux_sym_5632.aux_sym_1031
  have hle : adjoin ℂ (Set.range C.z) ≤ ⊥ := by
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := h j
    rw [hc]; exact IntermediateField.algebraMap_mem _ c
  rw [C.top] at hle
  have hxb : x ∈ (⊥ : IntermediateField ℂ C.K) := hle (mem_top (x := x))
  obtain ⟨c, rfl⟩ := mem_bot.1 hxb
  exact hx (isAlgebraic_algebraMap c)

theorem of_mvpoly_complex_lem_2 (C : AuxNs3853) {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G)
    (h0 : aeval C.z G = 0) {H : MvPolynomial (Fin 2) ℂ} (hH : aeval C.z H = 0) : G ∣ H := by
  rw [← aux_lem_28390 C.z] at h0 hH
  by_cases h1 : ∀ c : ℂ, C.z 1 ≠ algebraMap ℂ C.K c
  · exact of_aeval_lem_2 _ _ (of_alg_hom_lem_166 h1) hG h0 hH
  · obtain ⟨j, hj⟩ := alg_hom_lem_202 C
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd hj h1
    subst hj0
    apply of_mvpoly_complex_lem_79
    refine of_aeval_lem_2 (C.z 1) (C.z 0) (of_alg_hom_lem_166 hj) (of_mvpoly_complex_lem_38 hG) ?_ ?_
    · rw [aeval_eq_of_mvpoly_complex_lem_7]; exact h0
    · rw [aeval_eq_of_mvpoly_complex_lem_7]; exact hH

theorem mvpoly_ne_zero_lem_2 (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h
  have := congrArg (eval ![0, c + 1]) h
  simp at this

theorem mvpoly_complex_eq_zero_lem_19 (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp [degreeOf_X, degreeOf_C]

theorem le_of_mvpoly_lem_178 {G H : MvPolynomial (Fin 2) ℂ} (h : G ∣ H) (hH : H ≠ 0) (j : Fin 2) :
    G.degreeOf j ≤ H.degreeOf j := by
  obtain ⟨r, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hH) (right_ne_zero_of_mul hH)]
  omega

section
variable {K : Type} [Field K] [Algebra ℂ K] (z : Fin 2 → K) (G : MvPolynomial (Fin 2) ℂ)

theorem aux_lem_2525 (hG : Irreducible G) (aux_sym_5181 : ∀ f, aeval z f = 0 ↔ G ∣ f)
    (htop : adjoin ℂ (Set.range z) = ⊤) (aux_sym_8921 : 0 < G.degreeOf 0) :
    Transcendental ℂ (z 1) ∧ FiniteDimensional ℂ⟮z 1⟯ K := by
  have aux_sym_6778 : Transcendental ℂ (z 1) := by
    intro ha
    obtain ⟨c, hc⟩ := alg_hom_complex_eq_lem_31 ha
    have hd : G ∣ X 1 - MvPolynomial.C c := (aux_sym_5181 _).1 (by simp [hc])
    have := le_of_mvpoly_lem_178 hd (mvpoly_ne_zero_lem_2 c) 0
    rw [mvpoly_complex_eq_zero_lem_19] at this
    omega
  refine ⟨aux_sym_6778, ?_⟩
  let F := ℂ⟮z 1⟯
  let w : F := ⟨z 1, mem_adjoin_simple_self ℂ (z 1)⟩
  let φ : MvPolynomial (Fin 1) ℂ →+* F := (aeval fun _ : Fin 1 => w).toRingHom
  have hcomp : (algebraMap F K).comp φ = (aeval fun _ : Fin 1 => z 1).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ]
    · intro i; simp [φ, w]
  have hinj : Function.Injective ((algebraMap F K).comp φ) := by
    rw [hcomp]
    have h := (algebraicIndependent_unique_type_iff (ι := Fin 1) (x := fun _ : Fin 1 => z 1)).2 aux_sym_6778
    exact algebraicIndependent_iff_injective_aeval.1 h
  have hφ : Function.Injective φ := fun a b h => hinj (by simp only [RingHom.comp_apply, h])
  let P := (finSuccEquiv ℂ 1 G).map φ
  have hP0 : P ≠ 0 := by
    intro h
    have : finSuccEquiv ℂ 1 G = 0 :=
      Polynomial.map_injective φ hφ (by rw [Polynomial.map_zero]; exact h)
    exact hG.ne_zero ((finSuccEquiv ℂ 1).injective (by rw [this, map_zero]))
  have hPe : Polynomial.aeval (z 0) P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← aeval_lem_56, aux_lem_28390]
    exact (aux_sym_5181 G).2 dvd_rfl
  have ha : IsAlgebraic F (z 0) := ⟨P, hP0, hPe⟩
  have hint : IsIntegral F (z 0) := ha.isIntegral
  have hfd : FiniteDimensional F F⟮z 0⟯ := adjoin.finiteDimensional hint
  have h_step_32622 : F⟮z 0⟯ = ⊤ := by
    apply restrictScalars_injective ℂ
    rw [adjoin_simple_adjoin_simple, restrictScalars_top, ← htop]
    congr 1
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
    tauto
  rw [h_step_32622] at hfd
  exact LinearEquiv.finiteDimensional (topEquiv (F := F) (E := K)).toLinearEquiv

theorem complex_of_aeval_lem (hG : Irreducible G) (aux_sym_5181 : ∀ f, aeval z f = 0 ↔ G ∣ f)
    (htop : adjoin ℂ (Set.range z) = ⊤) : AuxNs699 ℂ K := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  by_cases h0 : 0 < G.degreeOf 0
  · exact ⟨z 1, aux_lem_2525 z G hG aux_sym_5181 htop h0⟩
  · have h1 : 0 < G.degreeOf 1 := by
      by_contra h1
      have hj : ∀ j, G.degreeOf j ≤ 0 := by
        intro j; fin_cases j
        · exact Nat.le_of_not_lt h0
        · exact Nat.le_of_not_lt h1
      have hc := aux_sym_1402 G 0 hj
      simp [aux_sym_5331] at hc
      rw [← hc] at hG
      exact hG.not_isUnit ((aux_iff_lem_14 _).2 ⟨_, fun h => hG.ne_zero (by rw [h, map_zero]), rfl⟩)
    have hd : 0 < (rename aux_sym_2220 G).degreeOf 0 := by
      have := degreeOf_rename_of_injective (Equiv.injective aux_sym_2220) (p := G) 1
      rw [show aux_sym_2220 1 = 0 from rfl] at this
      rw [this]; exact h1
    have h_step_42838 : ∀ f, aeval (z ∘ aux_sym_2220) f = 0 ↔ rename aux_sym_2220 G ∣ f := by
      intro f
      rw [← aeval_rename, aux_sym_5181]
      constructor
      · intro h; have := map_dvd (rename aux_sym_2220 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] _) h; rwa [aux_eq_lem_762] at this
      · intro h; have := map_dvd (rename aux_sym_2220 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] _) h; rwa [aux_eq_lem_762] at this
    have h_step_32622 : adjoin ℂ (Set.range (z ∘ aux_sym_2220)) = ⊤ := by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, htop]
    exact ⟨z 0, aux_lem_2525 (z ∘ aux_sym_2220) (rename aux_sym_2220 G) (of_mvpoly_complex_lem_38 hG) h_step_42838 h_step_32622 hd⟩
end

section
variable (G : MvPolynomial (Fin 2) ℂ) [hp : (Ideal.span {G}).IsPrime]

abbrev Q := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {G}

def gen (j : Fin 2) : FractionRing (Q G) := algebraMap (Q G) _ (Ideal.Quotient.mk _ (X j))

theorem ideal_localization_of_mvpoly_lem (f : MvPolynomial (Fin 2) ℂ) :
    aeval (gen G) f = algebraMap (Q G) (FractionRing (Q G)) (Ideal.Quotient.mk _ f) := by
  have : (aeval (gen G) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] FractionRing (Q G)) =
      (IsScalarTower.toAlgHom ℂ (Q G) (FractionRing (Q G))).comp (Ideal.Quotient.mkₐ ℂ _) :=
    MvPolynomial.algHom_ext fun i => by simp [gen]
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] FractionRing (Q G) => φ f) this

theorem aeval_iff_of_mvpoly_complex_lem_3 (f : MvPolynomial (Fin 2) ℂ) : aeval (gen G) f = 0 ↔ G ∣ f := by
  rw [ideal_localization_of_mvpoly_lem, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h; exact IsFractionRing.injective (Q G) (FractionRing (Q G)) (by rw [h, map_zero])
  · intro h; rw [h, map_zero]

theorem complex_eq_lem_497 : adjoin ℂ (Set.range (gen G)) = ⊤ := by
  rw [eq_top_iff]
  intro k _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Q G) k
  have hm : ∀ a : Q G, algebraMap (Q G) (FractionRing (Q G)) a ∈ adjoin ℂ (Set.range (gen G)) := by
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← ideal_localization_of_mvpoly_lem]
    apply algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  exact div_mem (hm a) (hm b)
end

def auxDef_11575 (G : MvPolynomial (Fin 2) ℂ) (hG : Irreducible G) : AuxNs3853 :=
  haveI : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
  { K := FractionRing (Q G)
    aux_sym_5632 := complex_of_aeval_lem (gen G) G hG (aeval_iff_of_mvpoly_complex_lem_3 G) (complex_eq_lem_497 G)
    z := gen G
    top := complex_eq_lem_497 G }

theorem aeval_eq_zero_of_mvpoly_complex_lem_7 (G : MvPolynomial (Fin 2) ℂ) (hG : Irreducible G) :
    aeval (auxDef_11575 G hG).z G = 0 := by
  have : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
  exact (aeval_iff_of_mvpoly_complex_lem_3 G G).2 dvd_rfl

end aux_sym_5167.aux_sym_7037.AuxNs3750
