import Proofs.WittSubspace.FixedDegreeDefsMvpolyPolySubmodulePart2
import Proofs.WittSubspace.WittSubspaceNs66WittSubspaceEqPart4

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs66.WittSubspaceWeightsNs6
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.WittSubspaceWeightNs10.Core (PolynomialRingsNs1582)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

namespace WittSubspaceNs536

def wittSubspaceDef_746 (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : CombinatoricsGraphNs4 dep) : ℕ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) a

def wittSubspaceDef_834 (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) :
    Set (CoreArithmeticNs16 K dep) :=
  {x | ∀ a ∈ x.support, (wittSubspaceDef_746 p a : ℤ) ≤ γ}

lemma witt_subspace_mem_lem_308 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x y : CoreArithmeticNs16 K dep} (hx : x ∈ wittSubspaceDef_834 p dep K γ) (hy : y ∈ wittSubspaceDef_834 p dep K δ) :
    x * y ∈ wittSubspaceDef_834 p dep K (γ + δ) := by
  classical
  intro a ha
  obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
  have e₁ := hx a₁ h₁
  have e₂ := hy a₂ h₂
  unfold wittSubspaceDef_746 at e₁ e₂ ⊢
  rw [map_add, Nat.cast_add]
  omega

lemma witt_subspace_mem_lem_538 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : CoreArithmeticNs16 K dep} (hx : x ∈ wittSubspaceDef_834 p dep K γ) (h : γ ≤ δ) : x ∈ wittSubspaceDef_834 p dep K δ :=
  fun a ha => (hx a ha).trans h

lemma witt_subspace_mem_lem_304 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : ConvexMeasureNs106 dep) :
    X v ∈ wittSubspaceDef_834 p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [wittSubspaceDef_746, Finsupp.weight_apply, Finsupp.sum_single_index]

def wittSubspaceDef_172 (p m : ℕ) (ζ μ K : Type) [Field K] :
    WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : ζ => m + 1) fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ b, P.coeff b ∈ wittSubspaceDef_834 p (fun _ : ζ => m + 1) K (γ + wittSubspaceDef_746 p b)}
      add_mem' := fun {P Q} hP hQ b a ha => by
        classical
        rw [show (P + Q).coeff b = P.coeff b + Q.coeff b by simp] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP b a h
        · exact hQ b a h
      zero_mem' := fun b a ha => by simp at ha
      neg_mem' := fun {P} hP b a ha => by
        rw [coeff_neg, support_neg] at ha
        exact hP b a ha }
  one := fun b a ha => by
    classical
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [support_one, Finset.mem_singleton] at ha
      subst ha
      simp [wittSubspaceDef_746]
    · simp at ha
  mul := fun {x y P Q} hP hQ b a ha => by
    classical
    rw [coeff_mul] at ha
    obtain ⟨⟨b₁, b₂⟩, hb, ha'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    have h := witt_subspace_mem_lem_308 (hP b₁) (hQ b₂) a ha'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have : wittSubspaceDef_746 p b = wittSubspaceDef_746 p b₁ + wittSubspaceDef_746 p b₂ := by rw [← hb]; unfold wittSubspaceDef_746; rw [map_add]
    rw [this, Nat.cast_add]
    linarith

lemma mono_mem_lem_16 (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (wittSubspaceDef_172 p m ζ μ K).F :=
  fun _ _ h _ hP b => witt_subspace_mem_lem_538 (hP b) (by linarith)

lemma witt_subspace_mem_lem_402 {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ}
    {c : CoreArithmeticNs16 K fun _ : ζ => m + 1} (hc : c ∈ wittSubspaceDef_834 p _ K γ) :
    (C c : CoreArithmeticNs16 _ fun _ : μ => m + 1) ∈ (wittSubspaceDef_172 p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [wittSubspaceDef_746] using hc a ha
  · simp at ha

lemma witt_subspace_mem_lem_52 {p m : ℕ} {ζ μ K : Type} [Field K] (v : ConvexMeasureNs106 fun _ : μ => m + 1) :
    (X v : CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈
      (wittSubspaceDef_172 p m ζ μ K).F (-(p ^ v.1.2 : ℕ) : ℤ) := by
  classical
  intro b a ha
  rw [coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simp [wittSubspaceDef_746, Finsupp.weight_apply, Finsupp.sum_single_index]
  · simp at ha

lemma witt_subspace_eq_lem_2724 {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p m ζ μ K) (-1) m (threeSiteGhzOrWittVar p (fun _ : μ => m + 1) (CoreArithmeticNs16 K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := witt_subspace_mem_lem_52 (p := p) (ζ := ζ) (K := K)
    (⟨(k, j), Nat.lt_succ_of_le hj⟩ : ConvexMeasureNs106 fun _ : μ => m + 1)
  simpa using this

lemma witt_subspace_mem_lem_608 {S : Type} [CommRing S] (Φ : WittJetPolynomials.FilteredRingGrading S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx

lemma prod_mem_lem_252 {S α : Type} [CommRing S] (Φ : WittJetPolynomials.FilteredRingGrading S) (s : Finset α) (f : α → S)
    (h : ∀ i ∈ s, f i ∈ Φ.F 0) : ∏ i ∈ s, f i ∈ Φ.F 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simpa using Φ.mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma coeff_mem_lem_132 {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (threeSiteGhzOrWittVar p (fun _ : ζ => m + 1) K v).coeff j ∈ wittSubspaceDef_834 p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := witt_subspace_mem_lem_304 (p := p) (K := K) (dep := fun _ : ζ => m + 1)
    ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h

lemma witt_subspace_eq_of_prime_lem_90 {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : CombinatoricsGraphNs4 fun _ : ζ => m + 1) :
    deg_ne_lem p 1 a * (p : ℝ) ^ m = wittSubspaceDef_746 p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, wittSubspaceDef_746, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [val_iff_lem_160, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

lemma witt_subspace_eq_lem_1788 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : CombinatoricsGraphNs4 dep) :
    Finsupp.weight (fun v : ConvexMeasureNs106 dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (wittSubspaceDef_746 p a : ℤ) := by
  simp only [wittSubspaceDef_746, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]

def wittSubspaceDef_122 (m : ℕ) {μ : Type} (o : μ) : ConvexMeasureNs106 fun _ : μ => m + 1 := ⟨(o, 0), Nat.succ_pos m⟩

def coeffDef_26 (m : ℕ) {μ S : Type} [CommRing S] (o : μ) : CoreArithmeticNs16 S fun _ : μ => m + 1 :=
  X (wittSubspaceDef_122 m o)

lemma coeff_eq_lem_426 {p m : ℕ} {μ S : Type} [CommRing S] (o : μ) :
    (threeSiteGhzOrWittVar p (fun _ : μ => m + 1) S o).coeff 0 = coeffDef_26 m o := by
  simp [threeSiteGhzOrWittVar, WittVector.coeff_mk, coeffDef_26, wittSubspaceDef_122]

def wittSubspaceDef_204 (m b : ℕ) {μ S : Type} [CommRing S] (t : S) (o : μ) :
    CoreArithmeticNs16 S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (b + 1), (-coeffDef_26 m o) ^ i

def wittPrimeDef_18 (p : ℕ) [Fact p.Prime] (m b δ : ℕ) {ι S : Type} [CommRing S]
    (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S) :
    ArtinGaloisNs1088 p (Option ι ⊕ ι) (CoreArithmeticNs16 S fun _ : Option ι => m + 1) :=
  Sum.elim (fun o => o.elim
      (WittVector.map C u + (δ : WittVector p _) * threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S none)
      fun l => WittVector.map C (u' l) * (1 + threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S (some l)))
    fun l => WittVector.teichmuller p (wittSubspaceDef_204 m b (t l) (some l))

lemma witt_teichmuller_eq_of_prime_lem {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {δ : ℕ}
    (hδ : δ = 0 ∨ δ = 1) : ((δ : ℕ) : WittVector p A) = WittVector.teichmuller p (δ : A) := by
  rcases hδ with rfl | rfl
  · simp
  · simp

lemma witt_mvpoly_eq_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (m b δ : ℕ) {ι S S' : Type} [CommRing S]
    [CommRing S'] (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S) :
    ArtinGaloisNs1088.map (MvPolynomial.map f) (wittPrimeDef_18 p m b δ u u' t) =
      wittPrimeDef_18 p m b δ (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t) := by
  have hC : ∀ a : WittVector p S, WittVector.map (MvPolynomial.map f)
      (WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : Option ι => m + 1) a) =
        WittVector.map C (WittVector.map f a) := fun a => by
    ext j; simp [WittVector.map_coeff]
  funext z
  rcases z with (_ | l) | l
  · simp only [ArtinGaloisNs1088.map, wittPrimeDef_18, Sum.elim_inl, Option.elim, map_add, map_mul, map_natCast, hC,
      witt_mvpoly_poly_prop_lem_12]
  · simp only [ArtinGaloisNs1088.map, wittPrimeDef_18, Sum.elim_inl, Option.elim, map_add, map_mul, map_one, hC,
      witt_mvpoly_poly_prop_lem_12]
  · simp only [ArtinGaloisNs1088.map, wittPrimeDef_18, Sum.elim_inr, WittVector.map_teichmuller, wittSubspaceDef_204,
      coeffDef_26, map_mul, map_C, map_sum, map_pow, map_neg, Function.comp_apply]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [MvPolynomial.map_X]

lemma witt_subspace_eq_of_witt_prime_lem_6 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (m b δ : ℕ)
    {ι S : Type} [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : PolynomialRingsNs1582 (m + 1) u v) (hu' : ∀ l, PolynomialRingsNs1582 (m + 1) (u' l) (v' l)) (t : ι → S)
    (R : CoreArithmeticNs16 K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (wittPrimeDef_18 p m b δ u u' t) R = ev K _ (wittPrimeDef_18 p m b δ v v' t) R := by
  have hC : ∀ {a a' : WittVector p S}, PolynomialRingsNs1582 (m + 1) a a' →
      WittVector.truncate (m + 1) (WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : Option ι => m + 1) a) =
        WittVector.truncate (m + 1) (WittVector.map C a') := fun {a a'} h => by
    rw [← witt_iff_lem_2]
    intro j hj
    simp [WittVector.map_coeff, h j hj]
  apply WittSubspaceWeightsNs6.combinatorics_graph_eq_of_supp_zmod_lem_2
  rintro ((_ | l) | l)
  · rw [witt_iff_lem_2]
    simp only [wittPrimeDef_18, Sum.elim_inl, Option.elim, map_add, map_mul, hC hu]
  · rw [witt_iff_lem_2]
    simp only [wittPrimeDef_18, Sum.elim_inl, Option.elim, map_add, map_mul, hC (hu' l)]
  · exact fun _ _ => rfl

lemma witt_subspace_mem_lem_536 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (c : K) {γ : ℤ}
    (hγ : 0 ≤ γ) : (C c : CoreArithmeticNs16 K dep) ∈ wittSubspaceDef_834 p dep K γ := by
  classical
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · subst h; simpa [wittSubspaceDef_746] using hγ
  · exact absurd rfl ha

lemma witt_prop_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K]
    (a : WittVector p (CoreArithmeticNs16 K fun _ : ζ => m + 1)) (γ : ℕ)
    (ha : ∀ j ≤ m, a.coeff j ∈ wittSubspaceDef_834 p (fun _ : ζ => m + 1) K (γ * p ^ j : ℕ)) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p m ζ μ K) γ m (WittVector.map C a) := by
  intro j hj
  rw [WittVector.map_coeff]
  have := witt_subspace_mem_lem_402 (μ := μ) (ha j hj)
  simpa using this

lemma witt_subspace_mem_lem_630 {p m : ℕ} {ζ μ K : Type} [Field K] (o : μ) :
    (coeffDef_26 m o : CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈ (wittSubspaceDef_172 p m ζ μ K).F 0 :=
  mono_mem_lem_16 p m ζ μ K (by norm_num) (witt_subspace_mem_lem_52 (p := p) (ζ := ζ) (K := K)
    (⟨(o, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 fun _ : μ => m + 1))

def wittPrimeDef_24 (p : ℕ) [Fact p.Prime] (m b δ D : ℕ) {K ι S : Type} [Field K] [CommRing S]
    [Algebra K S] [Fintype ι] (R : CoreArithmeticNs16 K fun _ : Option ι ⊕ ι => m + 1) (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) : CoreArithmeticNs16 S fun _ : Option ι => m + 1 :=
  (∏ l, (1 + coeffDef_26 m (some l)) ^ (D * p ^ m)) * ev K _ (wittPrimeDef_18 p m b δ u u' t) R

def wittSubspaceDef_910 (p : ℕ) (m : ℕ) (K ι κ : Type) [CommRing K] :
    ArtinGaloisNs1088 p ((Option ι ⊕ ι) ⊕ Option ι × κ) (CoreArithmeticNs16 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) :=
  threeSiteGhzOrWittVar p _ K

lemma witt_subspace_eq_of_prime_lem_102 {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι κ : Type} [Field K]
    [Fintype ι] (b δ D k θ : ℕ) (hδ : δ = 0 ∨ δ = 1)
    (R : CoreArithmeticNs16 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ IsSubmoduleAbsLePred p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (J : CombinatoricsGraphNs4 fun _ : Option ι => m + 1)
    (matrix_eq_zero_lem_168 : wittSubspaceDef_746 p J < (θ + 1) * p ^ m) :
    (wittPrimeDef_24 p m b δ D R (wittSubspaceDef_910 p m K ι κ (.inl (.inl none)))
      (fun l => wittSubspaceDef_910 p m K ι κ (.inl (.inl (some l))))
      (fun l => (wittSubspaceDef_910 p m K ι κ (.inl (.inr l))).coeff 0)).coeff J ∈
      IsSubmoduleAbsLePred p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) K 1 (k + θ + 1 : ℕ) := by
  set ζ := (Option ι ⊕ ι) ⊕ Option ι × κ
  set univ := wittSubspaceDef_910 p m K ι κ with huniv
  have hΦ := mono_mem_lem_16 p m ζ (Option ι) K
  set Φ := wittSubspaceDef_172 p m ζ (Option ι) K with h_step_hyp_9482
  have hu1 : ∀ v : ζ, WittJetPolynomials.LinearRecurrenceNs54 Φ 1 m (WittVector.map C (univ v)) := fun v =>
    witt_prop_of_prime_lem_6 _ 1 fun j hj => by
      have := coeff_mem_lem_132 (p := p) (K := K) v j hj
      simp only [one_mul]
      exact this
  have hu2 : ∀ v : ζ, WittJetPolynomials.LinearRecurrenceNs54 Φ 2 m (WittVector.map C (univ v)) := fun v =>
    witt_prop_of_prime_lem_6 _ 2 fun j hj => witt_subspace_mem_lem_538 (p := p) (x := (univ v).coeff j)
      (coeff_mem_lem_132 (p := p) (K := K) v j hj) (by
      push_cast
      have : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      linarith)
  have hargs : ∀ z, WittJetPolynomials.LinearRecurrenceNs54 Φ 1 m (wittPrimeDef_18 p m b δ (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · simp only [wittPrimeDef_18, Sum.elim_inl, Option.elim]
      refine (hu1 _).add ?_
      rw [witt_teichmuller_eq_of_prime_lem hδ, ← map_natCast (C : CoreArithmeticNs16 K (fun _ : ζ => m + 1) →+* _)]
      have hc : ((δ : CoreArithmeticNs16 K fun _ : ζ => m + 1)) ∈ wittSubspaceDef_834 p (fun _ : ζ => m + 1) K 2 := by
        rw [← map_natCast (C : K →+* CoreArithmeticNs16 K fun _ : ζ => m + 1)]
        exact witt_subspace_mem_lem_536 _ (by norm_num)
      have h := (WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (m := m) (p := p) (witt_subspace_mem_lem_402 (μ := Option ι) hc)).mul
        (witt_subspace_eq_lem_2724 (p := p) (ζ := ζ) (K := K) (none : Option ι))
      norm_num at h
      exact h
    · simp only [wittPrimeDef_18, Sum.elim_inl, Option.elim, mul_add, mul_one]
      have h := (hu2 (.inl (.inl (some l)))).mul
        (witt_subspace_eq_lem_2724 (p := p) (ζ := ζ) (K := K) (some l : Option ι))
      norm_num at h
      exact (hu1 _).add h
    · simp only [wittPrimeDef_18, Sum.elim_inr]
      refine WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 ?_
      have matrix_linear_exists_lem_1318 : (univ (.inl (.inr l))).coeff 0 ∈ wittSubspaceDef_834 p (fun _ : ζ => m + 1) K 1 := by
        have := coeff_mem_lem_132 (p := p) (K := K) (m := m) (Sum.inl (Sum.inr l) : ζ) 0
          (Nat.zero_le m)
        simp only [pow_zero, Nat.cast_one] at this
        exact this
      have ht : C ((univ (.inl (.inr l))).coeff 0) ∈ Φ.F 1 := witt_subspace_mem_lem_402 matrix_linear_exists_lem_1318
      have hs : ∑ i ∈ Finset.range (b + 1), (-coeffDef_26 m (some l)) ^ i ∈ Φ.F 0 :=
        AddSubgroup.sum_mem _ fun i _ => witt_subspace_mem_lem_608 _ (AddSubgroup.neg_mem _ (witt_subspace_mem_lem_630 _)) i
      simpa [wittSubspaceDef_204] using Φ.mul ht hs
  have hG : ev K _ (wittPrimeDef_18 p m b δ (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)) R ∈
        Φ.F ((k * p ^ m : ℕ) : ℤ) := by
    refine WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_le_lem_80 Φ hΦ ?_ (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) _ _ R ?_ ?_
    · intro c
      classical
      rw [MvPolynomial.algebraMap_apply]
      refine witt_subspace_mem_lem_402 (γ := 0) ?_
      intro a ha
      rw [MvPolynomial.algebraMap_apply, mem_support_iff, coeff_C] at ha
      split_ifs at ha with h
      · subst h; simp [wittSubspaceDef_746]
      · exact absurd rfl ha
    · intro v _
      have := hargs v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      simpa using this
    · intro a ha
      rw [witt_subspace_eq_lem_1788]
      have h1 := hR ha
      simp only [Set.mem_ofPred_eq] at h1
      have h2 := witt_subspace_eq_of_prime_lem_90 (p := p) a
      have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := by
        have := (Fact.out : p.Prime).pos; positivity
      have : (wittSubspaceDef_746 p a : ℝ) ≤ k * (p : ℝ) ^ m := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 matrix_linear_eq_lem_7668.le
      exact_mod_cast this
  have hP0 : ∏ l, (1 + coeffDef_26 m (some l)) ^ (D * p ^ m) ∈ Φ.F 0 :=
    prod_mem_lem_252 _ _ _ fun l _ => witt_subspace_mem_lem_608 _ ((Φ.F 0).add_mem (by simpa using Φ.one)
      (witt_subspace_mem_lem_630 _)) _
  have hP := Φ.mul hP0 hG
  rw [zero_add] at hP
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff]
  intro a ha
  have h1 := hP J a ha
  have h2 := witt_subspace_eq_of_prime_lem_90 (p := p) a
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change deg_ne_lem p 1 a ≤ ((k + θ + 1 : ℕ) : ℝ)
  have h_eq_hyp_8490 : (wittSubspaceDef_746 p a : ℝ) ≤ k * (p : ℝ) ^ m + wittSubspaceDef_746 p J := by exact_mod_cast h1
  have hJ' : (wittSubspaceDef_746 p J : ℝ) ≤ (θ + 1) * (p : ℝ) ^ m := by exact_mod_cast matrix_eq_zero_lem_168.le
  have : deg_ne_lem p 1 a * (p : ℝ) ^ m ≤ ((k + θ + 1 : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this matrix_linear_eq_lem_7668

lemma witt_subspace_le_lem_492 {p : ℕ} {m Γ : ℕ} {μ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (J : CombinatoricsGraphNs4 fun _ : μ => m + 1) : wittSubspaceDef_746 p J ≤ index p m Γ J := by
  unfold wittSubspaceDef_746 index
  simp only [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul]
  have core_arithmetic_eq_lem_15176 := v.2
  refine Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ?_)
  simp at core_arithmetic_eq_lem_15176; omega

lemma witt_subspace_eq_lem_2542 {p : ℕ} {m Γ : ℕ} {ι : Type} (J : CombinatoricsGraphNs4 fun _ : Option ι => m + 1)
    (n : ℕ) : index p m Γ (J + Finsupp.single (wittSubspaceDef_122 m none) n) = index p m Γ J + n * Γ := by
  unfold index
  rw [map_add]
  erw [Finsupp.weight_single]
  simp [wittSubspaceDef_122, mul_comm]

lemma witt_subspace_mem_of_witt_prime_lem (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K]
    [CharP K p] [CommRing S] [Algebra K S] (n : ℕ) (w : η → WittVector p S) {a : S} {d : ℝ}
    (ha : a ∈ wittSubmoduleWittDef_2 p K n w d) (e : ℕ) : a ^ e ∈ wittSubmoduleWittDef_2 p K n w (e * d) := by
  obtain ⟨_, h1, hmul, -⟩ := val_fld_5846 p K n η S w
  induction e with
  | zero => simpa using h1
  | succ e ih =>
    rw [pow_succ]
    have := hmul _ _ _ _ ih ha
    convert this using 2
    push_cast; ring

lemma witt_subspace_mem_of_witt_prime_lem_6 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (m : ℕ) (w : η → WittVector p S) (z : ℤ) :
    (z : S) ∈ wittSubmoduleWittDef_2 p K (m + 1) w 0 := by
  obtain ⟨-, -, -, -, hint, -⟩ := val_fld_5846 p K (m + 1) η S w
  have := hint z 0 (Nat.succ_pos m)
  rw [← WittVector.constantCoeff_apply, map_intCast] at this
  simpa using this

lemma coeff_mem_of_witt_prime_lem_6 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (m c : ℕ) (w : η → WittVector p S)
    {a : WittVector p S} (ha : ArtinGaloisNs544 p K (m + 1) w c a) :
    a.coeff 0 ^ p ^ m ∈ wittSubmoduleWittDef_2 p K (m + 1) w c := by
  have h := witt_subspace_mem_of_witt_prime_lem val_fld_5846 (m + 1) w (ha 0 (Nat.succ_pos m)) (p ^ m)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h using 2
  push_cast
  field_simp
  ring

end WittSubspaceNs536

end Arithmetic2.FixedDegree
