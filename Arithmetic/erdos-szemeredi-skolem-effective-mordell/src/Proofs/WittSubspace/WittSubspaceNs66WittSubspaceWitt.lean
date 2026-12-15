module
public import Proofs.WittSubspace.WittSubspaceNs66DefsPrime202
public import Proofs.WittSubspace.WittSubspaceNs66WittSubspaceEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open Arithmetic2.WittSubspaceWeightNs10.Core (PolynomialRingsNs1582)
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.V.WittSubspaceNs66.WittSubspaceWeightsNs6

private lemma witt_subspace_prop_of_witt_prime_lem_2 (hL : IsWittTeichmullerMvpolyEqPred) (hI : IsPrimeEqPred86) {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K ι μ : Type} [Field K] [CharP K p] [Fintype ι] [Fintype μ] (Q : MatrixLinearNs166 K (m + 1) ι) (D : ℕ)
    (e : ι → ℤ) (ε N : ℕ) (R : CoreArithmeticNs16 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : ArtinGaloisNs1088 p ι A) (u : WittVector p A) (t : ι →
        A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) → (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^
          ε) →
      (∀ l, PolynomialRingsNs1582 (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
            R)
    (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : ArtinGaloisNs1088 p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (I : CombinatoricsGraphNs4 fun _ : μ => m + 1)
    (hx : ∀ l, (x l).coeff 0 ≠ 0) (hu : u.coeff 0 ≠ 0) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hy : ε ≠ 0 → ∀ a, y none a = 0)
    (hA : WittSubspaceWeightNs2 p m (idealDef_8 p m I) (shift p m x Q)) :
    u.coeff 0 ^ (N * p ^ m) * (matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun l a => (x l).coeff 0 *
        (y (some l) a + e l * y none a / u.coeff 0)) (poly_tot_deg_mem_of_mvpoly_lem p m (idealDef_8 p m I) (shift p m x
            Q))).coeff I =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        (ev K _ (wittDef_38 p m (idealDef_8 p m I) u u' (fun l => (t l).coeff 0) y) R).coeff I := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set w := idealDef_8 p m I with hw
  obtain ⟨x', matrixLinearDef_1242, hx0, hrel⟩ := coeff_eq_of_witt_prime_lem_20 (m := m) hL e x u' u y w hu hxu
  obtain ⟨h_log_hyp_526, core_arithmetic_le_lem_6836⟩ := hI p m K Ω ι μ Q x _ x' w hA matrixLinearDef_1242
  set mk := Ideal.Quotient.mk (idealDef_182 p m μ Ω w) with artin_galois_eq_lem_782
  set U := wittWittDef_4 m u (y none) with hU
  set U' : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 Ω fun _ : μ => m + 1) := fun l => wittWittDef_4 m (u' l) fun a => (u' l).coeff 0 * y
      (some l) a
    with hU'
  set T : ι → CoreArithmeticNs16 Ω fun _ : μ => m + 1 := fun l => wittSubspaceDef_926 m w ((t l).coeff 0) (y (some l)) with hT
  have h_le_hyp_6554 : U.coeff 0 = C (u.coeff 0) + wittSubspaceDef_578 m (y none) := coeff_eq_of_witt_lem_44 m u _
  have hcU : constantCoeff (U.coeff 0) = u.coeff 0 := by
    rw [h_le_hyp_6554, map_add, witt_subspace_eq_zero_lem_198, constantCoeff_C, add_zero]
  have h_ideal_eq_hyp_30 : (Ideal.Quotient.mkₐ K (idealDef_182 p m μ Ω w)).toRingHom = mk := RingHom.ext fun _ =>
      rfl
  have key := hR ((CoreArithmeticNs16 Ω fun _ : μ => m + 1) ⧸ idealDef_182 p m μ Ω w) (ArtinGaloisNs1088.map mk x') (ArtinGaloisNs1088.map mk U')
    (WittVector.map mk U) (fun l => mk (T l))
    (fun l => by
      rw [ArtinGaloisNs1088.map, WittVector.map_coeff]
      exact ideal_prop_lem_4 (by rw [hx0]; exact hx l))
    (by
      rw [WittVector.map_coeff]
      exact ideal_prop_lem_4 (by rw [hcU]; exact hu))
    (fun l => by
      have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
        have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
        simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
        exact this
      have h_coeff_eq_hyp : (U' l).coeff 0 = C ((u' l).coeff 0) * (1 + wittSubspaceDef_578 m (y (some l))) := by
        rw [hU', coeff_eq_of_witt_lem_44, witt_subspace_eq_lem_288]; ring
      rw [ArtinGaloisNs1088.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow, h_coeff_eq_hyp, hT]
      simp only [wittSubspaceDef_926]
      have hg : C ((t l).coeff 0) * (∑ i ∈ Finset.range (w + 1), (-wittSubspaceDef_578 m (y (some l))) ^ i) *
          (C ((u' l).coeff 0) * (1 + wittSubspaceDef_578 m (y (some l)))) =
          C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) * (-wittSubspaceDef_578 m (y (some l))) ^ (w + 1) := by
        rw [← h0, map_mul]
        have := mul_neg_geom_sum (-wittSubspaceDef_578 m (y (some l))) (w + 1)
        rw [sub_neg_eq_add] at this
        linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
      rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr
        (witt_subspace_mem_lem_68 (by rw [map_neg, witt_subspace_eq_zero_lem_198, neg_zero]) w), mul_zero,
            sub_zero]
      rcases eq_or_ne ε 0 with h | h
      · simp [h]
      · rw [h_le_hyp_6554, show y none = fun _ => 0 from funext (hy h)]
        simp [wittSubspaceDef_578, map_pow])
    (fun l => by
      have := hrel l
      simpa only [map_mul, map_pow, ArtinGaloisNs1088.map] using this)
  have hL' : mk (U.coeff 0 ^ (N * p ^ m) * ev K _ x' Q) =
      mk ((∏ l, (x' l).coeff 0) ^ (D * p ^ m) * ev K _ (wittDef_38 p m w u u' (fun l => (t l).coeff
          0) y) R) := by
    have e1 : ev K _ (ArtinGaloisNs1088.map mk x') Q = mk (ev K _ x' Q) := by
      rw [← h_ideal_eq_hyp_30, ← witt_subspace_eq_lem_746]; rfl
    have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk U) (ArtinGaloisNs1088.map mk U'))
        fun l => WittVector.teichmuller p (mk (T l))) R =
        mk (ev K _ (wittDef_38 p m w u u' (fun l => (t l).coeff 0) y) R) := by
      refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R) (funext fun z
          => ?_))
        (witt_subspace_eq_lem_746 (Ideal.Quotient.mkₐ K (idealDef_182 p m μ Ω w)) _ R).symm
      rw [h_ideal_eq_hyp_30]
      rcases z with (_ | l) | l
      · rfl
      · rfl
      · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
        rw [WittVector.map_teichmuller]
    rw [e1, e2] at key
    simpa only [map_mul, map_pow, map_prod, ArtinGaloisNs1088.map, WittVector.map_coeff] using key
  have hb : constantCoeff ((∏ l, (x' l).coeff 0) ^ (D * p ^ m)) ≠ 0 := by
    rw [map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun l _ => by rw [hx0]; exact hx l)
  have hc := coeff_eq_of_ideal_lem h_log_hyp_526 hL' hb rfl
  rw [map_pow, hcU, map_pow, map_prod] at hc
  simp only [hx0] at hc
  rw [← hc, ← core_arithmetic_le_lem_6836]
  simp only [poly_tot_deg_mem_of_mvpoly_lem, coeff_weightedHomogeneousComponent]
  split_ifs with h
  · rfl
  · exact (h rfl).elim

private def wittSubspaceDef_746 (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : CombinatoricsGraphNs4 dep) : ℕ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) a

private def wittSubspaceDef_834 (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) : Set (CoreArithmeticNs16 K dep)
    :=
  {x | ∀ a ∈ x.support, (wittSubspaceDef_746 p a : ℤ) ≤ γ}

private lemma witt_subspace_mem_lem_308 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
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

private lemma witt_subspace_mem_lem_538 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : CoreArithmeticNs16 K dep} (hx : x ∈ wittSubspaceDef_834 p dep K γ) (h : γ ≤ δ) : x ∈ wittSubspaceDef_834 p dep K δ :=
  fun a ha => (hx a ha).trans h

private lemma witt_subspace_mem_lem_304 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : ConvexMeasureNs106 dep) :
    X v ∈ wittSubspaceDef_834 p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [wittSubspaceDef_746, Finsupp.weight_apply, Finsupp.sum_single_index]

private def wittSubspaceDef_172 (p m : ℕ) (ζ μ K : Type) [Field K] :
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

private lemma mono_mem_lem_16 (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (wittSubspaceDef_172 p m ζ μ K).F :=
  fun _ _ h _ hP b => witt_subspace_mem_lem_538 (hP b) (by linarith)

private lemma witt_subspace_mem_lem_402 {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ} {c : CoreArithmeticNs16 K fun _ : ζ => m + 1}
    (hc : c ∈ wittSubspaceDef_834 p _ K γ) : (C c : CoreArithmeticNs16 _ fun _ : μ => m + 1) ∈ (wittSubspaceDef_172 p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [wittSubspaceDef_746] using hc a ha
  · simp at ha

private lemma witt_subspace_mem_lem_52 {p m : ℕ} {ζ μ K : Type} [Field K] (v : ConvexMeasureNs106 fun _ : μ => m + 1) :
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

private lemma sum_mem_of_witt_prime_lem {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittJetPolynomials.FilteredRingGrading S} {γ : ℤ} {m : ℕ}
    {α : Type} (s : Finset α) (f : α → WittVector p S) (h : ∀ i ∈ s, WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (f i)) :
    WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _; simp [(Φ.F _).zero_mem]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun i hi' => h i (Finset.mem_insert_of_mem
        hi'))

private lemma witt_subspace_eq_lem_2724 {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p m ζ μ K) (-1) m (threeSiteGhzOrWittVar p (fun _ : μ => m + 1) (CoreArithmeticNs16 K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := witt_subspace_mem_lem_52 (p := p) (ζ := ζ) (K := K) (⟨(k, j), Nat.lt_succ_of_le hj⟩ : ConvexMeasureNs106 fun _ : μ
      => m + 1)
  simpa using this

private lemma witt_subspace_prop_of_witt_prime_lem_30 {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    (a : WittVector p (CoreArithmeticNs16 K fun _ : ζ => m + 1)) (c : μ → CoreArithmeticNs16 K fun _ : ζ => m + 1)
    (ha : ∀ j ≤ m, a.coeff j ∈ wittSubspaceDef_834 p _ K (p ^ j : ℕ)) (hc : ∀ k, c k ∈ wittSubspaceDef_834 p _ K 2) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p m ζ μ K) 1 m (wittWittDef_4 m a c) := by
  unfold wittWittDef_4
  refine WittJetPolynomials.LinearRecurrenceNs54.add ?_ (sum_mem_of_witt_prime_lem _ _ fun k _ => ?_)
  · intro j hj
    rw [WittVector.map_coeff]
    have := witt_subspace_mem_lem_402 (μ := μ) (ha j hj)
    simpa using this
  · have h := (WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (m := m) (p := p) (witt_subspace_mem_lem_402 (μ := μ) (hc k))).mul (witt_subspace_eq_lem_2724 (p :=
      p) (ζ := ζ) (K := K) k)
    norm_num at h
    exact h

private lemma witt_subspace_mem_lem_608 {S : Type} [CommRing S] (Φ : WittJetPolynomials.FilteredRingGrading S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx

private lemma witt_subspace_mem_lem_506 {p m w : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    {t : CoreArithmeticNs16 K fun _ : ζ => m + 1} {c : μ → CoreArithmeticNs16 K fun _ : ζ => m + 1} (ht : t ∈ wittSubspaceDef_834 p _ K 1)
    (hc : ∀ k, c k ∈ wittSubspaceDef_834 p _ K 1) : wittSubspaceDef_926 m w t c ∈ (wittSubspaceDef_172 p m ζ μ K).F 1 := by
  unfold wittSubspaceDef_926
  have hL : wittSubspaceDef_578 m c ∈ (wittSubspaceDef_172 p m ζ μ K).F 0 := by
    unfold wittSubspaceDef_578
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    have := (wittSubspaceDef_172 p m ζ μ K).mul (witt_subspace_mem_lem_402 (μ := μ) (hc k))
      (witt_subspace_mem_lem_52 (p := p) (ζ := ζ) (K := K) (⟨(k, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 fun _ : μ => m + 1))
    simpa using this
  have hs : ∑ i ∈ Finset.range (w + 1), (-wittSubspaceDef_578 m c) ^ i ∈ (wittSubspaceDef_172 p m ζ μ K).F 0 :=
    AddSubgroup.sum_mem _ fun i _ => witt_subspace_mem_lem_608 _ (AddSubgroup.neg_mem _ hL) i
  simpa using (wittSubspaceDef_172 p m ζ μ K).mul (witt_subspace_mem_lem_402 (μ := μ) ht) hs

private lemma coeff_mem_lem_132 {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (threeSiteGhzOrWittVar p (fun _ : ζ => m + 1) K v).coeff j ∈ wittSubspaceDef_834 p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := witt_subspace_mem_lem_304 (p := p) (K := K) (dep := fun _ : ζ => m + 1) ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h

private lemma coeff_mem_lem_202 {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) :
    (threeSiteGhzOrWittVar p (fun _ : ζ => m + 1) K v).coeff 0 ∈ wittSubspaceDef_834 p (fun _ : ζ => m + 1) K 1 := by
  simpa using coeff_mem_lem_132 (p := p) (K := K) v 0 (Nat.zero_le m)

private lemma witt_subspace_eq_of_prime_lem_90 {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : CombinatoricsGraphNs4 fun _ : ζ => m + 1) :
    deg_ne_lem p 1 a * (p : ℝ) ^ m = wittSubspaceDef_746 p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, wittSubspaceDef_746, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [val_iff_lem_160, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma witt_subspace_eq_lem_1788 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : CombinatoricsGraphNs4 dep) :
    Finsupp.weight (fun v : ConvexMeasureNs106 dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (wittSubspaceDef_746 p a : ℤ) := by
  simp only [wittSubspaceDef_746, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]

private lemma witt_subspace_prop_of_prime_lem_10 {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι μ : Type} [Field K]
    [Fintype μ] (k θ : ℕ) (R : CoreArithmeticNs16 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ IsSubmoduleAbsLePred p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (I : CombinatoricsGraphNs4 fun _ : μ => m + 1)
    (hI : deg_ne_lem p 1 I ≤ θ) :
    let univ := threeSiteGhzOrWittVar p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K
    (ev K _ (wittDef_38 p m (idealDef_8 p m I) (univ (.inl (.inl none))) (fun l => univ (.inl (.inl
        (some l))))
      (fun l => (univ (.inl (.inr l))).coeff 0) (fun o a => (univ (.inr (o, a))).coeff 0)) R).coeff
          I ∈
      IsSubmoduleAbsLePred p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ) := by
  intro univ
  have hΦ := mono_mem_lem_16 p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K
  set Φ := wittSubspaceDef_172 p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K with h_step_hyp_9482
  have hargs : ∀ z, WittJetPolynomials.LinearRecurrenceNs54 Φ 1 m (wittDef_38 p m (idealDef_8 p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · exact witt_subspace_prop_of_witt_prime_lem_30 _ _ (fun j hj => coeff_mem_lem_132 _ j hj)
        (fun k => witt_subspace_mem_lem_538 (coeff_mem_lem_202 _) (by norm_num))
    · have hc : ∀ b, (univ (.inl (.inl (some l)))).coeff 0 * (univ (.inr (some l, b))).coeff 0 ∈
          wittSubspaceDef_834 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 2 := fun b => by
        have h := witt_subspace_mem_lem_308
          (coeff_mem_lem_202 (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inl (.inl (some l))))
          (coeff_mem_lem_202 (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inr (some l, b)))
        norm_num at h
        exact h
      exact witt_subspace_prop_of_witt_prime_lem_30 _ _ (fun j hj => coeff_mem_lem_132 _ j hj) hc
    · exact WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (witt_subspace_mem_lem_506 (coeff_mem_lem_202 _) fun k => coeff_mem_lem_202 _)
  have hG : ev K _ (wittDef_38 p m (idealDef_8 p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0)) R ∈ Φ.F ((k * p ^ m : ℕ) : ℤ) := by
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
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff]
  intro a ha
  have h1 := hG I a ha
  have h2 := witt_subspace_eq_of_prime_lem_90 (p := p) a
  have h3 := witt_subspace_eq_of_prime_lem_90 (p := p) I
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change deg_ne_lem p 1 a ≤ ((k + θ : ℕ) : ℝ)
  have h_eq_hyp_8490 : (wittSubspaceDef_746 p a : ℝ) ≤ k * (p : ℝ) ^ m + wittSubspaceDef_746 p I := by exact_mod_cast h1
  have h4 : deg_ne_lem p 1 I * (p : ℝ) ^ m ≤ θ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right hI matrix_linear_eq_lem_7668.le
  have : deg_ne_lem p 1 a * (p : ℝ) ^ m ≤ ((k + θ : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this matrix_linear_eq_lem_7668

theorem witt_subspace_eq_lem_3448 : IsWittSubspaceEqPred1086 := by
  intro hL hI p _ m K ι μ _ _ _ _ Q D k θ e ε N I hT hθ
  obtain ⟨R, h_mem_hyp_4110, hR⟩ := hT
  refine ⟨_, witt_subspace_prop_of_prime_lem_10 k θ R h_mem_hyp_4110 I hθ, ?_⟩
  intro Ω _ _ x u' t u y w hx hu ht hxu hy hA hw
  have hww : w = idealDef_8 p m I := hw.symm
  subst hww
  rw [witt_subspace_prop_of_witt_prime_lem_2 hL hI Q D e ε N R hR Ω x u' t u (fun o a => (y (o, a)).coeff 0) I hx hu ht hxu
    (fun h a => by simp [hy h a]) hA]
  congr 1
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1)
    (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) with hφ
  have hφc : ∀ P : CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) fun _ : μ => m + 1,
      φ (P.coeff I) = (MvPolynomial.mapAlgHom φ P).coeff I := fun P => by
    rw [MvPolynomial.mapAlgHom_apply, coeff_map]; rfl
  have mvpoly_poly_coeff_eq_lem_106 : (MvPolynomial.mapAlgHom (σ := ConvexMeasureNs106 fun _ : μ => m + 1) φ).toRingHom =
      MvPolynomial.map (φ : _ →+* Ω) := RingHom.ext fun P => by simp
  rw [hφc, witt_subspace_eq_lem_746 (MvPolynomial.mapAlgHom φ), mvpoly_poly_coeff_eq_lem_106, witt_mvpoly_poly_eq_lem_12]
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × μ, ∀ j (hj : j < m + 1),
      φ (X (σ := ConvexMeasureNs106 fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) ⟨(v, j), hj⟩) =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, PolynomialRingsNs1582 (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v)
      (WittVector.map (φ : _ →+* Ω) (threeSiteGhzOrWittVar p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v))
          := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dite_eq_left hj]
    exact (hX v j hj).symm
  have h0 : ∀ v, (WittVector.map (φ : _ →+* Ω)
      (threeSiteGhzOrWittVar p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v)).coeff 0 =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff 0 :=
    fun v => ((hE v) 0 (Nat.succ_pos m)).symm
  have hc := witt_subspace_eq_of_witt_coeff_lem_8 (K := K) m (idealDef_8 p m I) (hE (.inl (.inl none)))
    (fun l => hE (.inl (.inl (some l)))) (fun l => (h0 (.inl (.inl (some l)))).symm)
    (fun l => (t l).coeff 0) (fun o a => (y (o, a)).coeff 0) R
  refine Eq.trans (congrArg (fun P => P.coeff I) hc) ?_
  have matrix_linear_exists_lem_1318 : (fun l => (t l).coeff 0) = (φ : _ →+* Ω) ∘ fun l =>
      (threeSiteGhzOrWittVar p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inl (.inr l))).coeff 0 :=
    funext fun l => (h0 (.inl (.inr l))).symm.trans (by rw [WittVector.map_coeff]; rfl)
  have hy0 : (fun o a => (y (o, a)).coeff 0) = fun o a => (φ : _ →+* Ω)
      ((threeSiteGhzOrWittVar p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inr (o, a))).coeff 0) :=
    funext fun o => funext fun a => (h0 (.inr (o, a))).symm.trans (by rw [WittVector.map_coeff])
  rw [matrix_linear_exists_lem_1318, hy0]

end Arithmetic2.V.WittSubspaceNs66
