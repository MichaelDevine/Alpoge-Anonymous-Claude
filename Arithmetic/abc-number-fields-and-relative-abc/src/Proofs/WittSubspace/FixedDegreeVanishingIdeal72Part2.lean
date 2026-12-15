import Proofs.WittSubspace.FixedDegreeDefsMvpolyPolySubmodulePart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.WittSubspaceWeightNs10.Core (PolynomialRingsNs1582)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

namespace WittSubspaceNs536

section IsIdealNormIdealSubmoduleIffPred2
variable {p m Γ : ℕ} {κ S : Type} [CommRing S]

def idealDef_72 (p m Γ : ℕ) (κ S : Type) [CommRing S] (B : ℕ) :
    Ideal (CoreArithmeticNs16 S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | B ≤ index p m Γ a})

lemma supp_iff_lem_48 {B : ℕ} {P : CoreArithmeticNs16 S fun _ : κ => m + 1} :
    P ∈ idealDef_72 p m Γ κ S B ↔ ∀ a ∈ P.support, B ≤ index p m Γ a := by
  unfold idealDef_72
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine le_trans hb ?_
  unfold index
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _

lemma coeff_eq_zero_lem_174 {B : ℕ} {P : CoreArithmeticNs16 S fun _ : κ => m + 1}
    (hP : P ∈ idealDef_72 p m Γ κ S B) {I : CombinatoricsGraphNs4 fun _ : κ => m + 1} (hI : index p m Γ I < B) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (supp_iff_lem_48.mp hP I (mem_support_iff.mpr h)) (not_le.mpr hI)

lemma witt_subspace_eq_lem_2188 (a b : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    index p m Γ (a + b) = index p m Γ a + index p m Γ b := by
  unfold index; rw [map_add]

lemma witt_subspace_lt_of_prime_lem [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {a : CombinatoricsGraphNs4 fun _ : κ => m + 1}
    (ha : a ≠ 0) : 0 < index p m Γ a := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Finsupp.ne_iff.mp ha
  unfold index
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun v => a v • (p ^ v.1.2 * (Γ - 2 * v.1.2))) (fun _ _ => Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr core_arithmetic_eq_lem_15176))
  have h2 : v.1.2 < m + 1 := v.2
  have : 0 < Γ - 2 * v.1.2 := by omega
  have hv' : a v ≠ 0 := by simpa using core_arithmetic_eq_lem_15176
  exact Nat.mul_pos (Nat.pos_of_ne_zero hv')
    (Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) this)

def WittSubspaceVanishingNs (p m Γ : ℕ) {κ S : Type} [CommRing S] (w : ℕ) (P : CoreArithmeticNs16 S fun _ : κ => m + 1) :
    Prop :=
  ∀ a ∈ P.support, w ≤ index p m Γ a

lemma WittSubspaceVanishingNs.mul {a b : ℕ} {P P' : CoreArithmeticNs16 S fun _ : κ => m + 1}
    (hP : WittSubspaceVanishingNs p m Γ a P) (hP' : WittSubspaceVanishingNs p m Γ b P') :
        WittSubspaceVanishingNs p m Γ (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [witt_subspace_eq_lem_2188]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)

lemma WittSubspaceVanishingNs.pow {a : ℕ} {P : CoreArithmeticNs16 S fun _ : κ => m + 1} (hP : WittSubspaceVanishingNs p m Γ a P)
    (n : ℕ) : WittSubspaceVanishingNs p m Γ (n * a) (P ^ n) := by
  induction n with
  | zero =>
    intro c hc
    simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP

lemma witt_subspace_prop_of_prime_lem_16 [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {P : CoreArithmeticNs16 S fun _ : κ => m + 1}
    (hP : constantCoeff P = 0) : WittSubspaceVanishingNs p m Γ 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact witt_subspace_lt_of_prime_lem hΓ this

lemma witt_subspace_mem_of_prime_lem_14 [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {P : CoreArithmeticNs16 S fun _ : κ => m + 1}
    (hP : constantCoeff P = 0) (B : ℕ) : P ^ B ∈ idealDef_72 p m Γ κ S B := by
  rw [supp_iff_lem_48]
  intro a ha
  have := ((witt_subspace_prop_of_prime_lem_16 (p := p) hΓ hP).pow B) a ha
  simpa using this

private lemma ideal_prop_lem_4 [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {B : ℕ}
    {b : CoreArithmeticNs16 S fun _ : κ => m + 1} (hb : IsUnit (constantCoeff b)) :
    IsUnit (Ideal.Quotient.mk (idealDef_72 p m Γ κ S B) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (idealDef_72 p m Γ κ S B) (C (constantCoeff b))) :=
    hb.map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (idealDef_72 p m Γ κ S B) (b - C (constantCoeff b))) :=
    ⟨B, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact witt_subspace_mem_of_prime_lem_14 hΓ (by simp) B⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

end IsIdealNormIdealSubmoduleIffPred2

section Vanishing
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

def IsSubmoduleMonoLePred (K S : Type) [Field K] [CommRing S] [Algebra K S] (z : ℤ) : Submodule K S :=
  if 0 ≤ z then ⊤ else ⊥

lemma mono_mem_lem_6 : Monotone (IsSubmoduleMonoLePred K S) := by
  intro a b hab
  unfold IsSubmoduleMonoLePred
  split_ifs with ha hb hb
  · exact le_rfl
  · omega
  · exact bot_le
  · exact le_rfl

lemma witt_subspace_le_lem_1244 : (1 : S) ∈ IsSubmoduleMonoLePred K S 0 := by
  simp [IsSubmoduleMonoLePred]

lemma witt_subspace_le_lem_1218 (a b : ℤ) : IsSubmoduleMonoLePred K S a * IsSubmoduleMonoLePred K S b ≤ IsSubmoduleMonoLePred K S (a + b) := by
  unfold IsSubmoduleMonoLePred
  split_ifs with ha hb hab hab <;> simp_all
  omega

def primeDef_48 (p m Γ : ℕ) {κ : Type} (v : ConvexMeasureNs106 fun _ : κ => m + 1) : ℤ :=
  ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)

lemma witt_subspace_eq_lem_1736 (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    Finsupp.weight (primeDef_48 p m Γ) I = (index p m Γ I : ℤ) := by
  simp only [index, primeDef_48, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_mul]

lemma witt_subspace_eq_zero_lem_60 {z : ℤ} {s : S} (h : s ∈ IsSubmoduleMonoLePred K S z) (hz : z < 0) :
    s = 0 := by
  unfold IsSubmoduleMonoLePred at h
  rw [if_neg (by omega)] at h
  exact (Submodule.mem_bot K).mp h
end Vanishing

section Error
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

def WittSubspaceVanishingNs2 (p m Γ : ℕ) (K : Type) {S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (γ : ℤ) (a : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    IsSubmoduleMonoLePred K S (Finsupp.weight (primeDef_48 p m Γ) I - p ^ j * (γ - 2 * j))

lemma witt_subspace_prop_of_witt_lem_26 (a : WittVector p S) :
    WittSubspaceVanishingNs2 p m Γ K (κ := κ) 0 (WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1) a) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with h
  · subst h
    unfold IsSubmoduleMonoLePred
    rw [if_pos]
    · exact Submodule.mem_top
    · simp only [map_zero, zero_sub]
      have : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      nlinarith
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
lemma witt_coeff_le_lem_6 (v : ConvexMeasureNs106 fun _ : κ => m + 1) :
    (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S v.1.1).coeff v.1.2 = X v := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos v.2]
  rfl

lemma witt_subspace_prop_lem_890 (hΓ : 2 * m + 2 ≤ Γ) (o : κ) :
    WittSubspaceVanishingNs2 p m Γ K (κ := κ) Γ (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : ConvexMeasureNs106 fun _ : κ => m + 1, v.1 = (o, j) :=
    ⟨⟨(o, j), Nat.lt_succ_of_le hj⟩, rfl⟩
  have ho : o = v.1.1 := by rw [core_arithmetic_eq_lem_15176]
  have h_ne_hyp_74 : j = v.1.2 := by rw [core_arithmetic_eq_lem_15176]
  rw [ho, h_ne_hyp_74, witt_coeff_le_lem_6 v, coeff_X']
  split_ifs with h
  · subst h
    unfold IsSubmoduleMonoLePred
    rw [if_pos]
    · exact Submodule.mem_top
    · simp only [Finsupp.weight_apply, Finsupp.sum_single_index, zero_smul, one_smul, primeDef_48]
      have h2 : 2 * v.1.2 ≤ Γ := by have := v.2; simp at this; omega
      push_cast [Nat.cast_sub h2]
      simp
  · exact Submodule.zero_mem _

lemma WittSubspaceVanishingNs2.witt_subspace_eq_zero_lem_10 {γ : ℤ} {a : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)}
    (h : WittSubspaceVanishingNs2 p m Γ K γ a) {j : ℕ} (hj : j ≤ m) {I : CombinatoricsGraphNs4 fun _ : κ => m + 1}
    (hI : (index p m Γ I : ℤ) < p ^ j * (γ - 2 * j)) : (a.coeff j).coeff I = 0 := by
  refine witt_subspace_eq_zero_lem_60 (h j hj I) ?_
  rw [witt_subspace_eq_lem_1736]
  omega

include K in
lemma witt_coeff_mem_lem_4 (hSub : CoreArithmeticNs160) (hΓ : 2 * m + 2 ≤ Γ) (o : κ)
    (b : WittVector p S) (n B : ℕ) (hn : B < n) {j : ℕ} (hj : j ≤ m) :
    ((-(WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1) b * threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S o)) ^
      n).coeff j ∈ idealDef_72 p m Γ κ S B := by
  obtain ⟨matrix_linear_le_lem_250, hmul, -⟩ := hSub p m K S κ (IsSubmoduleMonoLePred K S) (primeDef_48 p m Γ) mono_mem_lem_6
    witt_subspace_le_lem_1244 witt_subspace_le_lem_1218
  have hh : WittSubspaceVanishingNs2 p m Γ K (κ := κ) Γ
      (-(WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1) b * threeSiteGhzOrWittVar p
          (fun _ : κ => m + 1) S o)) := by
    have := hmul 0 Γ _ _ (witt_subspace_prop_of_witt_lem_26 (K := K) (Γ := Γ) b) (witt_subspace_prop_lem_890 (K := K) (S := S) hΓ o)
    rw [zero_add] at this
    exact (matrix_linear_le_lem_250 _ _ _ this this).2
  have deriv_coeff_nat_deg_le_lem_6 : ∀ r : ℕ, WittSubspaceVanishingNs2 p m Γ K (κ := κ) ((r : ℤ) * Γ)
      ((-(WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1) b * threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S o)) ^
        r) := by
    intro r
    induction r with
    | zero =>
      have := witt_subspace_prop_of_witt_lem_26 (K := K) (Γ := Γ) (m := m) (κ := κ) (1 : WittVector p S)
      simpa using this
    | succ r ih =>
      have := hmul _ _ _ _ ih hh
      rw [pow_succ, show (((r + 1 : ℕ) : ℤ) * Γ) = (r : ℤ) * Γ + Γ by push_cast; ring]
      exact this
  rw [supp_iff_lem_48]
  intro I hI
  by_contra hlt
  push Not at hlt
  refine (mem_support_iff.mp hI) ((deriv_coeff_nat_deg_le_lem_6 n).witt_subspace_eq_zero_lem_10 hj ?_)
  have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have h2 : (n : ℤ) ≤ (n : ℤ) * Γ - 2 * j := by
    have : (2 * j + 2 : ℤ) ≤ Γ := by exact_mod_cast (by omega : 2 * j + 2 ≤ Γ)
    have core_arithmetic_le_lem_1142 : (1 : ℤ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have h3 : (index p m Γ I : ℤ) < n := by exact_mod_cast (by omega : index p m Γ I < n)
  have h4 : (0 : ℤ) ≤ (n : ℤ) * Γ - 2 * j := by
    have : (0 : ℤ) ≤ n := by positivity
    linarith
  nlinarith
end Error

section ComplexAnalyticNs64
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι : Type} [CommRing S]

private lemma witt_iff_lem_2 {A : Type} [CommRing A] {n : ℕ} {a b : WittVector p A} :
    PolynomialRingsNs1582 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this

lemma witt_eq_zero_of_coeff_lem {A : Type} [CommRing A] {n : ℕ} {a : WittVector p A}
    (h : ∀ j < n, a.coeff j = 0) : WittVector.truncate n a = 0 := by
  ext j
  rw [WittVector.coeff_truncate, h j j.2]
  simp

lemma witt_subspace_eq_lem_1528 {R : Type} [CommRing R] (X U U' E T P G : R) (a b : ℕ)
    (hx : X * U ^ b = U ^ a * U') (hg : T * P = G) :
    X * (P ^ a * T ^ b) * E * (U * P) ^ b = (U * P) ^ a * (U' * E) * G ^ b := by
  rw [← hg, mul_pow, mul_pow, mul_pow]
  calc X * (P ^ a * T ^ b) * E * (U ^ b * P ^ b) = (X * U ^ b) * P ^ a * E * (T ^ b * P ^ b) := by
        ring
    _ = _ := by rw [hx]; ring

lemma witt_subspace_prop_of_witt_lem_66 (x u' : ArtinGaloisNs1088 p ι S) (u u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ)
    (hu : u * u₁ = 1) (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (l : ι) :
    let C' := WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : Option ι => m + 1)
    let h := (δ : WittVector p (CoreArithmeticNs16 S fun _ : Option ι => m + 1)) * C' u₁ *
      threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S none
    wittDef_90 p m x u₁ e δ n l *
        (C' u + (δ : WittVector p (CoreArithmeticNs16 S fun _ : Option ι => m + 1)) * threeSiteGhzOrWittVar p
            (fun _ : Option ι => m + 1) S none) ^ (-e l).toNat =
      (C' u + (δ : WittVector p (CoreArithmeticNs16 S fun _ : Option ι => m + 1)) * threeSiteGhzOrWittVar p
          (fun _ : Option ι => m + 1) S none) ^ (e l).toNat *
        (C' (u' l) * (1 + threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S (some l))) *
        (1 - (-h) ^ n) ^ (-e l).toNat := by
  intro C' h
  have hU : C' u + (δ : WittVector p (CoreArithmeticNs16 S fun _ : Option ι => m + 1)) * threeSiteGhzOrWittVar p
      (fun _ : Option ι => m + 1) S none = C' u * (1 + h) := by
    have : C' u * C' u₁ = 1 := by rw [← map_mul, hu, map_one]
    simp only [h]
    linear_combination (-(δ : WittVector p (CoreArithmeticNs16 S fun _ : Option ι => m + 1)) * threeSiteGhzOrWittVar p
        (fun _ : Option ι => m + 1) S none) * this
  have hx : C' (x l) * C' u ^ (-e l).toNat = C' u ^ (e l).toNat * C' (u' l) := by
    rw [← map_pow, ← map_mul, hxu l, map_mul, map_pow]
  have hg : (∑ i ∈ Finset.range n, (-h) ^ i) * (1 + h) = 1 - (-h) ^ n := by
    have := mul_neg_geom_sum (-h) n
    rw [sub_neg_eq_add] at this
    rw [mul_comm, this]
  rw [hU]
  exact witt_subspace_eq_lem_1528 _ _ _ _ _ _ _ _ _ hx hg
end ComplexAnalyticNs64

section AbelianHeightsNs338
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]

def wittPrimeDef_12 (p m : ℕ) [Fact p.Prime] (S κ : Type) [CommRing S] :
    WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1) →+* S :=
  MvPolynomial.constantCoeff.comp WittVector.constantCoeff

lemma witt_coeff_eq_lem_56 {κ : Type} (a : WittVector p S) :
    wittPrimeDef_12 p m S κ (WittVector.map C a) = a.coeff 0 := by
  simp [wittPrimeDef_12, WittVector.constantCoeff_apply, WittVector.map_coeff]

lemma witt_subspace_eq_zero_lem_192 {κ : Type} (o : κ) :
    wittPrimeDef_12 p m S κ (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S o) = 0 := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : ConvexMeasureNs106 fun _ : κ => m + 1, v.1 = (o, 0) := ⟨⟨(o, 0), Nat.succ_pos m⟩, rfl⟩
  have ho : o = v.1.1 := by rw [core_arithmetic_eq_lem_15176]
  have h0 : (0 : ℕ) = v.1.2 := by rw [core_arithmetic_eq_lem_15176]
  simp only [wittPrimeDef_12, RingHom.comp_apply, WittVector.constantCoeff_apply]
  rw [ho, h0, witt_coeff_le_lem_6 v, constantCoeff_X]

lemma sum_mem_lem_1334 {A : Type} [CommRing A] {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, (0 : A) ^ i = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr hn) h

lemma coeff_eq_of_witt_lem_74 (x : ArtinGaloisNs1088 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ)
    (hn : 0 < n) (l : ι) :
    wittPrimeDef_12 p m S (Option ι) (wittDef_90 p m x u₁ e δ n l) = (x l).coeff 0 := by
  simp only [wittDef_90, wittSumWittDef, map_mul, map_add, map_pow, map_sum, map_neg,
    map_one, witt_coeff_eq_lem_56, witt_subspace_eq_zero_lem_192, mul_zero, add_zero, neg_zero, one_pow, one_mul,
    mul_one, sum_mem_lem_1334 hn]
end AbelianHeightsNs338

section Identity
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S ι : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι]

def wittWittPrimeDef_2 (p m : ℕ) [Fact p.Prime] {S : Type} (ι : Type) [CommRing S] (u : WittVector p S)
    (δ : ℕ) : WittVector p (CoreArithmeticNs16 S fun _ : Option ι => m + 1) :=
  WittVector.map C u + (δ : WittVector p (CoreArithmeticNs16 S fun _ : Option ι => m + 1)) *
    threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S none

def primeDef_16 (p m : ℕ) [Fact p.Prime] {S ι : Type} [CommRing S] (u' : ArtinGaloisNs1088 p ι S) :
    ArtinGaloisNs1088 p ι (CoreArithmeticNs16 S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (u' l) * (1 + threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S (some l))

def primeDef_212 (p m : ℕ) [Fact p.Prime] {S ι : Type} [CommRing S] (n : ℕ) (t : ArtinGaloisNs1088 p ι S) :
    ι → CoreArithmeticNs16 S fun _ : Option ι => m + 1 := fun l =>
  C ((t l).coeff 0) * ∑ i ∈ Finset.range n,
      (-(threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ i

omit [CharP K p] [Fintype ι] in
lemma polynomial_rings_eq_of_mvpoly_poly_lem_240 {T T' : Type} [CommRing T] [Algebra K T] [CommRing T'] [Algebra K T']
    {dep : ι → ℕ} (f : T →ₐ[K] T') (x : ArtinGaloisNs1088 p ι T) (Q : CoreArithmeticNs16 K dep) :
    f (ev K dep x Q) = ev K dep (ArtinGaloisNs1088.map f.toRingHom x) Q := by
  unfold ev ArtinGaloisNs1088.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1

lemma witt_subspace_prop_of_witt_coeff_lem_16 (hSub : CoreArithmeticNs160) (hΓ : 2 * m + 2 ≤ Γ) {B n : ℕ} (hn : B < n)
    (Q : MatrixLinearNs166 K (m + 1) ι) (D N ε : ℕ) (e : ι → ℤ) (R : CoreArithmeticNs16 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : ArtinGaloisNs1088 p ι A) (u : WittVector p A)
        (t : ι → A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
          (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
      (∀ l, PolynomialRingsNs1582 (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l =>
            WittVector.teichmuller p (t l)) R)
    (x u' t : ArtinGaloisNs1088 p ι S) (u u₁ : WittVector p S) (δ : ℕ) (hu : u * u₁ = 1)
    (hx : ∀ l, IsUnit ((x l).coeff 0)) (hu0 : IsUnit (u.coeff 0)) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hεδ : ε = 0 ∨ δ = 0) :
    Ideal.Quotient.mk (idealDef_72 p m Γ (Option ι) S B)
        ((wittWittPrimeDef_2 p m ι u δ).coeff 0 ^ (N * p ^ m) * wittDef_54 p m Q x u₁ e δ n) =
      Ideal.Quotient.mk (idealDef_72 p m Γ (Option ι) S B)
        ((∏ l, (wittDef_90 p m x u₁ e δ n l).coeff 0) ^ (D * p ^ m) *
          ev K _ (Sum.elim (fun o : Option ι => o.elim (wittWittPrimeDef_2 p m ι u δ) (primeDef_16 p m u'))
            fun l => WittVector.teichmuller p (primeDef_212 p m n t l)) R) := by
  set J := idealDef_72 p m Γ (Option ι) S B with matrix_eq_zero_lem_168
  set mk := Ideal.Quotient.mk J with artin_galois_eq_lem_782
  have core_arithmetic_le_lem_1142 : 0 < n := by omega
  have witt_subspace_eq_zero_lem_174 : ∀ w : WittVector p (CoreArithmeticNs16 S fun _ : Option ι => m + 1),
      constantCoeff (w.coeff 0) = wittPrimeDef_12 p m S (Option ι) w := fun w => rfl
  have hxU : ∀ l, IsUnit ((ArtinGaloisNs1088.map mk (wittDef_90 p m x u₁ e δ n) l).coeff 0) := fun l => by
    rw [ArtinGaloisNs1088.map, WittVector.map_coeff]
    exact ideal_prop_lem_4 hΓ (by
        rw [witt_subspace_eq_zero_lem_174, coeff_eq_of_witt_lem_74 _ _ _ _ _ core_arithmetic_le_lem_1142]; exact hx l)
  have h_step_hyp_31472 : IsUnit ((WittVector.map mk (wittWittPrimeDef_2 p m ι u δ)).coeff 0) := by
    rw [WittVector.map_coeff]
    refine ideal_prop_lem_4 hΓ ?_
    rw [witt_subspace_eq_zero_lem_174]
    simp only [wittWittPrimeDef_2, map_add, map_mul, map_natCast, witt_coeff_eq_lem_56, witt_subspace_eq_zero_lem_192, mul_zero,
        add_zero]
    exact hu0
  have h_step_hyp_60934 : ∀ l, ((-(threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ n) ∈ J :=
      fun l => by
    have hc : constantCoeff (-(threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S (some l)).coeff 0) = 0 := by
      rw [map_neg, witt_subspace_eq_zero_lem_174, witt_subspace_eq_zero_lem_192, neg_zero]
    rw [show n = B + (n - B) by omega, pow_add]
    exact Ideal.mul_mem_right _ _ (witt_subspace_mem_of_prime_lem_14 hΓ hc B)
  have htU : ∀ l, mk (primeDef_212 p m n t l) * (ArtinGaloisNs1088.map mk (primeDef_16 p m u') l).coeff 0 =
      (WittVector.map mk (wittWittPrimeDef_2 p m ι u δ)).coeff 0 ^ ε := fun l => by
    have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
      have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
      simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
      exact this
    rw [ArtinGaloisNs1088.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow]
    have hg : primeDef_212 p m n t l * (primeDef_16 p m u' l).coeff 0 =
        C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) *
          (-(threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ n := by
      simp only [primeDef_212, primeDef_16, WittVector.mul_coeff_zero, WittVector.add_coeff_zero,
        WittVector.one_coeff_zero, WittVector.map_coeff]
      rw [← h0, map_mul]
      have := mul_neg_geom_sum (-(threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S (some l)).coeff 0) n
      rw [sub_neg_eq_add] at this
      linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
    rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr (h_step_hyp_60934 l), mul_zero, sub_zero]
    rcases hεδ with h | h
    · simp [h]
    · simp [wittWittPrimeDef_2, h, WittVector.map_coeff]
  have h_step_hyp_18392 : ∀ l, PolynomialRingsNs1582 (m + 1) (ArtinGaloisNs1088.map mk (wittDef_90 p m x u₁ e δ n) l *
      WittVector.map mk (wittWittPrimeDef_2 p m ι u δ) ^ (-e l).toNat)
      (WittVector.map mk (wittWittPrimeDef_2 p m ι u δ) ^ (e l).toNat * ArtinGaloisNs1088.map mk (primeDef_16 p m u') l) :=
      fun l => by
    have hrel := witt_subspace_prop_of_witt_lem_66 (m := m) x u' u u₁ e δ n hu hxu l
    have hh : (δ : WittVector p (CoreArithmeticNs16 S fun _ : Option ι => m + 1)) * WittVector.map C u₁ *
        threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S none =
        WittVector.map C ((δ : WittVector p S) * u₁) * threeSiteGhzOrWittVar p
            (fun _ : Option ι => m + 1) S none := by
      rw [map_mul, map_natCast]
    have h_sum_hyp_324 : wittDef_90 p m x u₁ e δ n l * wittWittPrimeDef_2 p m ι u δ ^ (-e l).toNat =
        wittWittPrimeDef_2 p m ι u δ ^ (e l).toNat * primeDef_16 p m u' l *
          (1 - (-(WittVector.map C ((δ : WittVector p S) * u₁) *
            threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S none)) ^ n) ^ (-e l).toNat := by
      rw [← hh]; exact hrel
    have hg0 : WittVector.truncate (m + 1) (WittVector.map mk
        ((-(WittVector.map C ((δ : WittVector p S) * u₁) *
          threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S none)) ^ n)) = 0 := by
      apply witt_eq_zero_of_coeff_lem
      intro j hj
      rw [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem]
      exact witt_coeff_mem_lem_4 (K := K) hSub hΓ none _ n B hn (Nat.le_of_lt_succ hj)
    rw [witt_iff_lem_2]
    simp only [ArtinGaloisNs1088.map]
    rw [← map_pow, ← map_mul, h_sum_hyp_324, ← map_pow, ← map_mul, map_mul (WittVector.map mk),
      map_mul (WittVector.truncate (m + 1)), map_pow (WittVector.map mk),
      map_pow (WittVector.truncate (m + 1)), map_sub (WittVector.map mk),
      map_sub (WittVector.truncate (m + 1)), map_one, map_one, hg0, sub_zero, one_pow, mul_one]
  have key := hR ((CoreArithmeticNs16 S fun _ : Option ι => m + 1) ⧸ J) (ArtinGaloisNs1088.map mk (wittDef_90 p m x u₁ e δ n))
    (ArtinGaloisNs1088.map mk (primeDef_16 p m u')) (WittVector.map mk (wittWittPrimeDef_2 p m ι u δ))
    (fun l => mk (primeDef_212 p m n t l)) hxU h_step_hyp_31472 htU h_step_hyp_18392
  have h_ideal_eq_hyp_30 : (Ideal.Quotient.mkₐ K J).toRingHom = mk := RingHom.ext fun _ => rfl
  have e1 : ev K _ (ArtinGaloisNs1088.map mk (wittDef_90 p m x u₁ e δ n)) Q =
      mk (wittDef_54 p m Q x u₁ e δ n) := by
    rw [wittDef_54, ← h_ideal_eq_hyp_30, ← polynomial_rings_eq_of_mvpoly_poly_lem_240]; rfl
  have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk (wittWittPrimeDef_2 p m ι u δ))
      (ArtinGaloisNs1088.map mk (primeDef_16 p m u'))) fun l => WittVector.teichmuller p (mk (primeDef_212 p m n t l))) R =
      mk (ev K _ (Sum.elim (fun o : Option ι => o.elim (wittWittPrimeDef_2 p m ι u δ) (primeDef_16 p m u'))
        fun l => WittVector.teichmuller p (primeDef_212 p m n t l)) R) := by
    refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R)
        (funext fun z => ?_))
      (polynomial_rings_eq_of_mvpoly_poly_lem_240 (Ideal.Quotient.mkₐ K J) _ R).symm
    rw [h_ideal_eq_hyp_30]
    rcases z with (_ | l) | l
    · rfl
    · rfl
    · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
      rw [WittVector.map_teichmuller]
  rw [e1, e2] at key
  simpa only [map_mul, map_pow, map_prod, ArtinGaloisNs1088.map, WittVector.map_coeff] using key
end Identity

end WittSubspaceNs536

end Arithmetic2.FixedDegree
