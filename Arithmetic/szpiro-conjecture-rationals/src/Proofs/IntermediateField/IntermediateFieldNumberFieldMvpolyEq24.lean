module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs296
open NumberField Height Module aux_sym_4157 MvPolynomial

section Point
variable {K F : Type} [Field K] [Field F]

private lemma aux_sym_6400 (z : AuxStruct13 K F) {y : K} (hy : y ∈ z.A) : z.val y = z.φ ⟨y, hy⟩ := by
  unfold AuxStruct13.val
  simp [hy]

private lemma aux_sym_290 (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [aux_sym_6400 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma aux_lem_319 (z : AuxStruct13 K F) : z.val 1 = 1 := by
  rw [aux_sym_6400 z (one_mem z.A)]
  exact map_one z.φ

private lemma aux_eq_lem_60 (z : AuxStruct13 K F) (a : ℤ) : z.val (a : K) = a := by
  rw [aux_sym_6400 z (intCast_mem z.A a)]
  have : (⟨(a : K), intCast_mem z.A a⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
  rw [this, map_intCast]

private lemma aux_lem_530 (z : AuxStruct13 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [aux_sym_6400 z (add_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy, ← map_add]
  rfl

private lemma aux_lem_585 (z : AuxStruct13 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [aux_sym_6400 z (mul_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy, ← map_mul]
  rfl

private lemma aux_sym_10227 (z : AuxStruct13 K F) {σ : Type} (e : σ → K) (he : ∀ i, e i ∈ z.A) (f : MvPolynomial σ ℤ) :
    aeval e f ∈ z.A ∧ z.val (aeval e f) = aeval (fun i => z.val (e i)) f := by
  induction f using MvPolynomial.induction_on
  · rename_i a
    rw [aeval_C, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    exact ⟨intCast_mem z.A a, aux_eq_lem_60 z a⟩
  · rename_i p q hp hq
    simp only [map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [aux_lem_530 z hp.1 hq.1, hp.2, hq.2]⟩
  · rename_i p i hp
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hp.1 (he i), by rw [aux_lem_585 z hp.1 (he i), hp.2]⟩

private lemma aux_lem_253 (z : AuxStruct13 K F) {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y ≠ 0 := by
  intro hz
  have h1 : z.val (y * y⁻¹) = z.val y * z.val y⁻¹ := aux_lem_585 z hy hy'
  rw [mul_inv_cancel₀ h0, hz, zero_mul, aux_lem_319] at h1
  exact one_ne_zero h1

end Point

private lemma aux_le_lem_5617 (P : Pair) {F : Type} [Field F] [NumberField F] (z : AuxStruct13 P.K F) : 0 ≤ aux_sym_226 P z :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

section Family
variable {γ σ L : Type} [CommRing L]

private lemma of_mvpoly_ideal_lem_47 {I J : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h : MvPolynomial (γ ⊕ σ) ℤ} {c : γ → L}
    {v : σ → L} (hle : I ≤ J) (aux_sym_5952 : mvpolyIdealAevalDef_14 J h c v) : mvpolyIdealAevalDef_14 I h c v :=
  ⟨fun f hf => aux_sym_5952.1 f (hle hf), aux_sym_5952.2⟩

private lemma ideal_of_mvpoly_aeval_lem {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h a : MvPolynomial (γ ⊕ σ) ℤ} {c : γ → L}
    {v : σ → L} (hI : mvpolyIdealAevalDef_14 I h c v) (ha : aeval (Sum.elim c v) a = 0) :
    mvpolyIdealAevalDef_14 (I ⊔ Ideal.span {a}) h c v := by
  refine ⟨fun f hf => ?_, hI.2⟩
  have hle : I ⊔ Ideal.span {a} ≤ RingHom.ker (aeval (Sum.elim c v) : MvPolynomial (γ ⊕ σ) ℤ →ₐ[ℤ] L) :=
    sup_le (fun g hg => RingHom.mem_ker.mpr (hI.1 g hg))
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ha))
  exact RingHom.mem_ker.mp (hle hf)

private lemma of_mvpoly_ideal_lem_13 {I J : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h : MvPolynomial (γ ⊕ σ) ℤ} {s : ℕ}
    (hle : I ≤ J) (hI : intermediateFieldMvpolyIdealDef_5 I h s) : intermediateFieldMvpolyIdealDef_5 J h s := by
  intro L _ _ c v hon
  exact hI L c v (of_mvpoly_ideal_lem_47 hle hon)

private lemma ideal_lt_of_mvpoly_lem {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {a : MvPolynomial (γ ⊕ σ) ℤ} (ha : a ∉ I) :
    I < I ⊔ Ideal.span {a} :=
  SetLike.lt_iff_le_and_exists.mpr ⟨le_sup_left, a, Ideal.mem_sup_right (Ideal.mem_span_singleton_self a), ha⟩

end Family

section numberFieldMvpolyIdealDef_10
variable {P : Pair} (𝒰 : AuxNs100 P) {𝒟 : Set ℕ} {ε : ℝ}

private lemma of_number_field_mvpoly_lem_21 {γ : Type} {I I₁ I₂ : Ideal (MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ)}
    {h h₁ h₂ : MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ} (G₀ : Finset P.K)
    (hcov : ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F) (c : γ → F), (∀ g ∈ G₀, g ∈ z.A) →
      mvpolyIdealAevalDef_14 I h c (fun i => z.val (𝒰.gen i)) →
        mvpolyIdealAevalDef_14 I₁ h₁ c (fun i => z.val (𝒰.gen i)) ∨ mvpolyIdealAevalDef_14 I₂ h₂ c (fun i => z.val (𝒰.gen i)))
    (e₁ : 𝒰.numberFieldMvpolyIdealDef_10 𝒟 ε I₁ h₁) (e₂ : 𝒰.numberFieldMvpolyIdealDef_10 𝒟 ε I₂ h₂) : 𝒰.numberFieldMvpolyIdealDef_10 𝒟 ε I h := by
  classical
  obtain ⟨G₁, hG₁⟩ := e₁
  obtain ⟨G₂, hG₂⟩ := e₂
  refine ⟨G₀ ∪ G₁ ∪ G₂, fun d hd => ?_⟩
  obtain ⟨ρ₁, h_step_44265, H₁⟩ := hG₁ d hd
  obtain ⟨ρ₂, h_step_49900, H₂⟩ := hG₂ d hd
  refine ⟨min ρ₁ ρ₂, lt_min h_step_44265 h_step_49900, ?_⟩
  intro F _ _ hF z c hG hc hon aux_sym_6589
  have hs := aux_le_lem_5617 P z
  have hmono : ∀ ρ', min ρ₁ ρ₂ ≤ ρ' → (∀ j, ht (c j) ≤ ρ' * aux_sym_226 P z) ∧ 𝒰.numberFieldDef_210 ε ρ' z := fun ρ' hle =>
    ⟨fun j => (hc j).trans (mul_le_mul_of_nonneg_right hle hs),
      ⟨aux_sym_6589.1.trans (mul_le_mul_of_nonneg_right hle hs), aux_sym_6589.2⟩⟩
  rcases hcov F z c (fun g hg => hG g (by simp [hg])) hon with h1 | h2
  · have hm := hmono ρ₁ (min_le_left _ _)
    exact H₁ F hF z c (fun g hg => hG g (by simp [hg])) hm.1 h1 hm.2
  · have hm := hmono ρ₂ (min_le_right _ _)
    exact H₂ F hF z c (fun g hg => hG g (by simp [hg])) hm.1 h2 hm.2

private lemma of_number_field_mvpoly_lem_11 {γ : Type} {I : Ideal (MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ)}
    {h : MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ} (G₀ : Finset P.K)
    (hno : ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F) (c : γ → F), (∀ g ∈ G₀, g ∈ z.A) →
      ¬ mvpolyIdealAevalDef_14 I h c (fun i => z.val (𝒰.gen i))) : 𝒰.numberFieldMvpolyIdealDef_10 𝒟 ε I h := by
  refine ⟨G₀, fun d _ => ⟨1, one_pos, ?_⟩⟩
  intro F _ _ _ z c hG _ hon _
  exact hno F z c hG hon

private lemma aux_lem_13105 : 𝒰.mvpolyIdealDef_28 𝒟 ε 0 := by
  intro γ _ I h hdim
  refine of_number_field_mvpoly_lem_11 𝒰 ∅ ?_
  intro F _ _ z c _ hon
  exact hdim F c _ hon Fin.elim0 (algebraicIndependent_empty_type_iff.mpr 
    (algebraMap (IntermediateField.adjoin ℚ (Set.range c)) F).injective)

private lemma of_mvpoly_ideal_lem_4 (hopen : mvpolyIdealDef_18 𝒟) (hε : 0 < ε) {s : ℕ} (ih : 𝒰.mvpolyIdealDef_28 𝒟 ε s)
    {γ : Type} [Fintype γ] (h : MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ) (I : Ideal (MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ)) :
    intermediateFieldMvpolyIdealDef_5 I h (s + 1) → 𝒰.numberFieldMvpolyIdealDef_10 𝒟 ε I h := by
  classical
  induction I using WellFoundedGT.induction with
  | ind I IH => ?_
  intro hdim
  have h_step_3881 : ∀ a, a ∉ I → 𝒰.numberFieldMvpolyIdealDef_10 𝒟 ε (I ⊔ Ideal.span {a}) h := fun a ha =>
    IH _ (ideal_lt_of_mvpoly_lem ha) (of_mvpoly_ideal_lem_13 le_sup_left hdim)
  by_cases hh : h ∈ I
  · refine of_number_field_mvpoly_lem_11 𝒰 ∅ ?_
    intro F _ _ z c _ hon
    exact hon.2 (hon.1 h hh)
  by_cases hprime : I.IsPrime
  swap
  · have aux_sym_8036 : I ≠ ⊤ := fun htop => hh (by rw [htop]; exact Submodule.mem_top)
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a * b ∈ I ∧ a ∉ I ∧ b ∉ I := by
      by_contra hcon
      push Not at hcon
      refine hprime ⟨aux_sym_8036, fun {a b} hab' => ?_⟩
      by_contra hn
      push Not at hn
      exact hn.2 (hcon a b hab' hn.1)
    refine of_number_field_mvpoly_lem_21 𝒰 ∅ ?_ (h_step_3881 a ha) (h_step_3881 b hb)
    intro F _ _ z c _ hon
    have h0 := hon.1 _ hab
    rw [map_mul] at h0
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact Or.inl (ideal_of_mvpoly_aeval_lem hon h0)
    · exact Or.inr (ideal_of_mvpoly_aeval_lem hon h0)
  by_cases hdom : AuxNs4911 I 𝒰.gen
  swap
  · obtain ⟨f, hf⟩ := not_forall.mp hdom
    by_cases hr : rename Sum.inr f ∈ I
    · have aux_sym_706 : aeval 𝒰.gen f ≠ 0 := fun h0 => hf (iff_of_true hr h0)
      refine of_number_field_mvpoly_lem_11 𝒰 (Finset.univ.image 𝒰.gen ∪ {(aeval 𝒰.gen f)⁻¹}) ?_
      intro F _ _ z c hG hon
      have aux_sym_6589 := aux_sym_10227 z 𝒰.gen (fun i => hG _ (by simp)) f
      refine aux_lem_253 z aux_sym_6589.1 (hG _ (by simp)) aux_sym_706 ?_
      rw [aux_sym_6589.2]
      have h0 := hon.1 _ hr
      rwa [aeval_rename, Sum.elim_comp_inr] at h0
    · have aux_sym_706 : aeval 𝒰.gen f = 0 := not_not.mp fun h0 => hf (iff_of_false hr h0)
      refine of_number_field_mvpoly_lem_21 𝒰 (Finset.univ.image 𝒰.gen) ?_ (h_step_3881 _ hr) (h_step_3881 _ hr)
      intro F _ _ z c hG hon
      refine Or.inl (ideal_of_mvpoly_aeval_lem hon ?_)
      have aux_sym_6589 := (aux_sym_10227 z 𝒰.gen (fun i => hG _ (by simp)) f).2
      rw [aux_sym_706, aux_sym_290] at aux_sym_6589
      rw [aeval_rename, Sum.elim_comp_inr]
      exact aux_sym_6589.symm
  obtain ⟨h', hh', h_step_36500⟩ := hopen P 𝒰 ε hε s ih γ I h hprime hdom hh hdim
  refine of_number_field_mvpoly_lem_21 𝒰 ∅ ?_ h_step_36500 (h_step_3881 h' hh')
  intro F _ _ z c _ hon
  by_cases h0 : aeval (Sum.elim c fun i => z.val (𝒰.gen i)) h' = 0
  · exact Or.inr (ideal_of_mvpoly_aeval_lem hon h0)
  · exact Or.inl ⟨hon.1, h0⟩

end numberFieldMvpolyIdealDef_10

theorem aux_lem_8957 : auxDef_3222 := by
  intro 𝒟 hopen P 𝒰 ε hε s
  induction s with
  | zero => exact aux_lem_13105 𝒰
  | succ s ih => exact fun γ _ I h => of_mvpoly_ideal_lem_4 𝒰 hopen hε ih h I

end aux_sym_5167.V.AuxNs296
