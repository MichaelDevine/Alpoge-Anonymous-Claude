module
public import Proofs.WittSubspace.CurveReductionArtinGaloisNs1010

@[expose] public section

noncomputable section

open NumberField Module AbcStatement
open Arithmetic2.WittSubspaceNs70 (discrLogAbsDef_6)

namespace Arithmetic2.CurveReduction

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section core_arithmetic_le_lem_5394

variable {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime] {ζ : Type} {e : ζ → A}

private def WittSubspaceNs752 (p : ℕ) [Fact p.Prime] (e : ζ → A) (γ : ℝ) (r : PrimePrimeStruct2 p A) : Prop :=
  ∃ R ∈ IsSubmoduleAbsLePred p (fun _ : ζ => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ,
    ∀ y : ArtinGaloisNs1010 p A, r y = ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ζ => 2) (fun i => y (e i)) R

private theorem WittSubspaceNs752.mono {γ γ' : ℝ} {r : PrimePrimeStruct2 p A} (h : WittSubspaceNs752 p e γ r) (hγ : γ ≤ γ') :
    WittSubspaceNs752 p e γ' r := by
  obtain ⟨R, hR, hr⟩ := h
  exact ⟨R, supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hR a ha).trans hγ, hr⟩

private theorem WittSubspaceNs752.mul {γ γ' : ℝ} {r s : PrimePrimeStruct2 p A} (hr : WittSubspaceNs752 p e γ r) (hs : WittSubspaceNs752 p e γ' s) :
    WittSubspaceNs752 p e (γ + γ') (r * s) := by
  obtain ⟨R, hR, hr⟩ := hr
  obtain ⟨S, hS, hs⟩ := hs
  exact ⟨R * S, witt_subspace_mem_lem_190 hR hS, fun y => by rw [Pi.mul_apply, hr, hs, map_mul]⟩

private theorem submodule_lt_lem_2 : WittSubspaceNs752 p e 0 1 :=
  ⟨1, by simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p (fun _ : ζ => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 0)) 0,
    fun y => by simp⟩

private def zmodDef_172 (i : ζ) (j : ℕ) (hj : j < 2) : ConvexMeasureNs106 fun _ : ζ => 2 := ⟨(i, j), hj⟩

private theorem coeff_eq_lem_1012 (i : ζ) {j : ℕ} (hj : j < 2) :
    WittSubspaceNs752 p e ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ 2) fun y : ArtinGaloisNs1010 p A => (y (e i)).coeff j := by
  refine ⟨MvPolynomial.X (zmodDef_172 i j hj), supp_iff_lem_50.2 fun a ha => ?_, fun y => by simp only [ev, aeval_X]; rfl⟩
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [deg_ne_lem, Finsupp.weight_single, one_smul, Pi.one_apply, one_mul]
    exact le_refl _
  · exact absurd rfl ha

private theorem card_coeff_eq_lem_2 {Z : Set A} (IsConvexMeasureExistsPred82 : Z ⊆ Set.range e) {j : ℕ} (hj : j < 2) (s : Multiset A)
    (hs : ∀ z ∈ s, z ∈ Z) :
    WittSubspaceNs752 p e (s.card * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ 2))
      (s.map fun z => fun y : ArtinGaloisNs1010 p A => (y z).coeff j).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using (submodule_lt_lem_2 : WittSubspaceNs752 p e 0 1)
  | cons a s ih =>
    obtain ⟨i, rfl⟩ := IsConvexMeasureExistsPred82 (hs _ (Multiset.mem_cons_self _ s))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine ((coeff_eq_lem_1012 i hj).mul (ih fun z hz => hs z (Multiset.mem_cons_of_mem hz))).mono (le_of_eq ?_)
    push_cast
    ring

private theorem witt_subspace_prop_lem_32 {Z : Set A} (IsConvexMeasureExistsPred82 : Z ⊆ Set.range e) {n : ℕ} {r : PrimePrimeStruct2 p A}
    (hr : r ∈ wittSubmoduleWittDef_2 p Z n) : WittSubspaceNs752 p e (n / p) r := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨s, t, hs, ht, hn, rfl⟩ := hr
    have h0 : (⇑(IsWittSubspaceLtPred p) : A → PrimePrimeStruct2 p A) = fun z y => (y z).coeff 0 := by
      funext z y
      simp
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hn' : (s.card : ℝ) + p * t.card ≤ n := by exact_mod_cast hn
    rw [h0]
    refine ((card_coeff_eq_lem_2 IsConvexMeasureExistsPred82 (j := 0) (by norm_num) s hs).mul
      (card_coeff_eq_lem_2 IsConvexMeasureExistsPred82 (j := 1) (by norm_num) t ht)).mono ?_
    rw [le_div_iff₀ hp]
    calc _ = (s.card : ℝ) + p * t.card := by field_simp; ring
      _ ≤ n := hn'
  | zero => exact ⟨0, Submodule.zero_mem _, fun y => by simp⟩
  | add r s _ _ hr hs =>
    obtain ⟨R, hR, hr⟩ := hr
    obtain ⟨S, hS, hs⟩ := hs
    exact ⟨R + S, Submodule.add_mem _ hR hS, fun y => by rw [Pi.add_apply, hr, hs, map_add]⟩
  | smul c r _ hr =>
    obtain ⟨R, hR, hr⟩ := hr
    exact ⟨c • R, Submodule.smul_mem _ c hR, fun y => by rw [Pi.smul_apply, hr, map_smul]⟩

end core_arithmetic_le_lem_5394

private def core_arithmetic_eq_lem_20738 {ι A S : Type} [CommRing A] [CommRing S] {g : ι → A}
    (hg : Function.Surjective (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) (x : ι → S)
    (hx : IsInfPlaceFinPlaceMvpolyEqZeroPred (RingHom.ker (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) x) : A →+* S :=
  (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom.liftOfSurjective hg
    ⟨(aeval x).toRingHom, fun q hq => RingHom.mem_ker.2 (hx q hq)⟩

private theorem witt_subspace_eq_of_mvpoly_poly_lem_134 {ι A S : Type} [CommRing A] [CommRing S] {g : ι → A}
    (hg : Function.Surjective (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) (x : ι → S)
    (hx : IsInfPlaceFinPlaceMvpolyEqZeroPred (RingHom.ker (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) x) (l : ι) : core_arithmetic_eq_lem_20738 hg x hx (g l) = x l := by
  have h := RingHom.liftOfSurjective_comp_apply (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom hg
    ⟨(aeval x).toRingHom, fun q hq => RingHom.mem_ker.2 (hx q hq)⟩ (X l)
  simpa [core_arithmetic_eq_lem_20738] using h

theorem witt_subspace_exists_of_finrank_lem_4 (h_step_hyp_56518 : IsMvpolyPolyInfPlaceExistsPred2) {A φ : Type} [CommRing A] [Algebra.FiniteType ℤ A]
    [Finite φ] {Z : φ → Set A} (IsConvexMeasureExistsPred82 : ∀ f, (Z f).Finite) {β : φ → A} (hβ : ∀ f, IsUnit (β f))
    (h_step_hyp_44314 : IsPrimeExistsPred70 Z β) {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {d : ℕ}
    (hd : ∀ o, finrank ℚ (F o) = d) {J : Ω → ℝ} (t : ∀ o, A →+* F o)
    (ht' : ∀ a : A, ∃ C : ℝ, ∀ o, ht (t o a) ≤ C * max 1 (J o)) (matrix_eq_zero_lem_168 : ∀ o, 1 ≤ J o) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → φ) (b : FinitePlace (F o) → φ), discrLogAbsDef_6 (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ Z (b w), w (t o z) ≤ 1) → (∀ v, ∀ z ∈ Z (a v), v (t o z) ≤ Real.exp (ρ * J o)) →
      infPlaceFinPlaceDef_2 (fun f => t o (β f)) a b < δ * J o := by
  classical
  have : Fintype φ := Fintype.ofFinite φ
  obtain ⟨k, hk⟩ := h_step_hyp_44314
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ A).FG)
  let T : Finset A := s ∪ (Set.finite_iUnion IsConvexMeasureExistsPred82).toFinset ∪ Finset.univ.image β ∪ {0}
  have h_sum_hyp_338 : ∀ a ∈ s, a ∈ T := fun a ha => by simp [T, ha]
  have hZT : ∀ f, ∀ a ∈ Z f, a ∈ T := fun f a ha => by
    simp only [T, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_iUnion]
    exact Or.inl (Or.inl (Or.inr ⟨f, ha⟩))
  have h_mem_hyp_3552 : ∀ f, β f ∈ T := fun f => by simp [T]
  have h_mem_hyp_3102 : (0 : A) ∈ T := by simp [T]
  have hg : Function.Surjective (aeval Subtype.val : MvPolynomial T ℤ →ₐ[ℤ] A) := by
    rw [← AlgHom.range_eq_top, aeval_range, eq_top_iff, ← hs]
    exact Algebra.adjoin_mono fun a ha => ⟨⟨a, h_sum_hyp_338 a ha⟩, rfl⟩
  let I : Ideal (MvPolynomial T ℤ) := RingHom.ker (aeval Subtype.val : MvPolynomial T ℤ →ₐ[ℤ] A)
  have hlift : ∀ {S : Type} [CommRing S] (x : T → S) (hx : IsInfPlaceFinPlaceMvpolyEqZeroPred I x) (l : T), core_arithmetic_eq_lem_20738 hg x hx l.1 = x l :=
    fun x hx l => witt_subspace_eq_of_mvpoly_poly_lem_134 hg x hx l
  let z : φ → T → T := fun f i => if (i : A) ∈ Z f then i else ⟨0, h_mem_hyp_3102⟩
  let β' : φ → T := fun f => ⟨β f, h_mem_hyp_3552 f⟩
  have h_step_hyp_39834 : IsPrimeCoeffMvpolyExistsPred I z β' k := by
    intro p _ hp x₀ hx₀ _
    obtain ⟨Φ, h_step_hyp_7622, hΦ⟩ := hk p hp (core_arithmetic_eq_lem_20738 hg x₀ hx₀)
    choose r hr h_eq_hyp_8904 using hΦ
    have hrep : ∀ f, WittSubspaceNs752 p (fun i => (z f i : A)) (k : ℝ) (r f) := fun f => by
      have h := witt_subspace_prop_lem_32 (e := fun i => (z f i : A))
        (fun a ha => ⟨⟨a, hZT f a ha⟩, by simp [z, ha]⟩) (hr f)
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      rwa [Nat.cast_mul, mul_div_assoc, div_self hp0, mul_one] at h
    choose R hR h_step_hyp_38272 using hrep
    have key : ∀ x (hx : IsInfPlaceFinPlaceMvpolyEqZeroPred I x) f, mvpolyPolyDef_66 p z β' R x f = Φ (core_arithmetic_eq_lem_20738 hg x hx) := by
      intro x hx f
      have e1 : x (β' f) = core_arithmetic_eq_lem_20738 hg x hx (β f) := (hlift x hx (β' f)).symm
      have e2 : (fun i => x (z f i)) = fun i => core_arithmetic_eq_lem_20738 hg x hx (z f i : A) :=
        funext fun i => (hlift x hx _).symm
      show (x (β' f)).coeff 0 ^ p * ev _ _ (fun i => x (z f i)) (R f) = _
      rw [e1, e2, h_eq_hyp_8904 f]
      simp only [Pi.mul_apply, Pi.pow_apply, submodule_coeff_eq_lem, h_step_hyp_38272 f]
    refine ⟨R, hR, fun f => ?_, fun x hx _ f f' => by rw [key x hx f, key x hx f']⟩
    rw [key x₀ hx₀ f]
    exact h_step_hyp_7622
  choose MatrixLinearNs730 hCf using ht'
  obtain ⟨ρ, hρ, h_le_hyp_10960⟩ := h_step_hyp_56518 T T φ I z β' k h_step_hyp_39834 d δ hδ (∑ l : T, max 0 (MatrixLinearNs730 l))
  refine ⟨ρ, hρ, fun o a b h_le_hyp_15032 hb ha => ?_⟩
  have h_lt_hyp_1466 : 0 ≤ J o := zero_le_one.trans (matrix_eq_zero_lem_168 o)
  refine h_le_hyp_10960 (F o) (hd o) (J o) (fun l => t o l) a b h_le_hyp_15032 ?_ ?_ ?_ ?_ ?_
  · intro q hq
    have h := MvPolynomial.comp_aeval_apply (f := (Subtype.val : T → A)) (t o).toIntAlgHom q
    rw [RingHom.mem_ker.1 hq, map_zero] at h
    exact h.symm
  · intro l
    calc ht (t o l) ≤ MatrixLinearNs730 l * max 1 (J o) := hCf l o
      _ = MatrixLinearNs730 l * J o := by rw [max_eq_right (matrix_eq_zero_lem_168 o)]
      _ ≤ max 0 (MatrixLinearNs730 l) * J o := mul_le_mul_of_nonneg_right (le_max_right _ _) h_lt_hyp_1466
      _ ≤ (∑ l : T, max 0 (MatrixLinearNs730 l)) * J o := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun l : T => max 0 (MatrixLinearNs730 l)) (fun _ _ => le_max_left _ _) (Finset.mem_univ l)) h_lt_hyp_1466
  · exact fun f => ((hβ f).map (t o)).ne_zero
  · intro w i
    by_cases h : (i : A) ∈ Z (b w)
    · simpa [z, h] using hb w _ h
    · simp [z, h]
  · intro v i
    by_cases h : (i : A) ∈ Z (a v)
    · simpa [z, h] using ha v _ h
    · simpa [z, h] using (Real.exp_pos _).le

end Arithmetic2.CurveReduction
