import Proofs.WittVector.WittMvpolyMatrix91

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.aux_sym_10678.Core (AuxNs4661)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

namespace AuxNs3263

section numberFieldSubmoduleDef_3
variable {p m Γ : ℕ} {κ S : Type} [CommRing S]

def idealDef_29 (p m Γ : ℕ) (κ S : Type) [CommRing S] (B : ℕ) :
    Ideal (AuxStruct4 S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | B ≤ index p m Γ a})

lemma aux_iff_lem_1329 {B : ℕ} {P : AuxStruct4 S fun _ : κ => m + 1} :
    P ∈ idealDef_29 p m Γ κ S B ↔ ∀ a ∈ P.support, B ≤ index p m Γ a := by
  unfold idealDef_29
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine le_trans hb ?_
  unfold index
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _

lemma coeff_eq_zero_lem_33 {B : ℕ} {P : AuxStruct4 S fun _ : κ => m + 1}
    (hP : P ∈ idealDef_29 p m Γ κ S B) {I : aux_sym_87 fun _ : κ => m + 1} (hI : index p m Γ I < B) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (aux_iff_lem_1329.mp hP I (mem_support_iff.mpr h)) (not_le.mpr hI)

lemma aux_eq_lem_10195 (a b : aux_sym_87 fun _ : κ => m + 1) :
    index p m Γ (a + b) = index p m Γ a + index p m Γ b := by
  unfold index; rw [map_add]

lemma lt_of_prime_lem [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {a : aux_sym_87 fun _ : κ => m + 1}
    (ha : a ≠ 0) : 0 < index p m Γ a := by
  obtain ⟨v, aux_sym_6589⟩ := Finsupp.ne_iff.mp ha
  unfold index
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun v => a v • (p ^ v.1.2 * (Γ - 2 * v.1.2))) (fun _ _ => Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr aux_sym_6589))
  have h2 : v.1.2 < m + 1 := v.2
  have : 0 < Γ - 2 * v.1.2 := by omega
  have hv' : a v ≠ 0 := by simpa using aux_sym_6589
  exact Nat.mul_pos (Nat.pos_of_ne_zero hv')
    (Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) this)

def AuxNs4369 (p m Γ : ℕ) {κ S : Type} [CommRing S] (w : ℕ) (P : AuxStruct4 S fun _ : κ => m + 1) :
    Prop :=
  ∀ a ∈ P.support, w ≤ index p m Γ a

lemma AuxNs4369.mul {a b : ℕ} {P P' : AuxStruct4 S fun _ : κ => m + 1}
    (hP : AuxNs4369 p m Γ a P) (hP' : AuxNs4369 p m Γ b P') :
        AuxNs4369 p m Γ (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [aux_eq_lem_10195]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)

lemma AuxNs4369.pow {a : ℕ} {P : AuxStruct4 S fun _ : κ => m + 1} (hP : AuxNs4369 p m Γ a P)
    (n : ℕ) : AuxNs4369 p m Γ (n * a) (P ^ n) := by
  induction n with
  | zero =>
    intro c hc
    simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP

lemma of_prime_lem_31 [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {P : AuxStruct4 S fun _ : κ => m + 1}
    (hP : constantCoeff P = 0) : AuxNs4369 p m Γ 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact lt_of_prime_lem hΓ this

lemma mem_of_prime_lem_40 [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {P : AuxStruct4 S fun _ : κ => m + 1}
    (hP : constantCoeff P = 0) (B : ℕ) : P ^ B ∈ idealDef_29 p m Γ κ S B := by
  rw [aux_iff_lem_1329]
  intro a ha
  have := ((of_prime_lem_31 (p := p) hΓ hP).pow B) a ha
  simpa using this

private lemma ideal_lem [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {B : ℕ}
    {b : AuxStruct4 S fun _ : κ => m + 1} (hb : IsUnit (constantCoeff b)) :
    IsUnit (Ideal.Quotient.mk (idealDef_29 p m Γ κ S B) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (idealDef_29 p m Γ κ S B) (C (constantCoeff b))) :=
    hb.map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (idealDef_29 p m Γ κ S B) (b - C (constantCoeff b))) :=
    ⟨B, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact mem_of_prime_lem_40 hΓ (by simp) B⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

end numberFieldSubmoduleDef_3

section Vanishing
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

def submoduleDef_55 (K S : Type) [Field K] [CommRing S] [Algebra K S] (z : ℤ) : Submodule K S :=
  if 0 ≤ z then ⊤ else ⊥

lemma aux_mono_lem_75 : Monotone (submoduleDef_55 K S) := by
  intro a b hab
  unfold submoduleDef_55
  split_ifs with ha hb hb
  · exact le_rfl
  · omega
  · exact bot_le
  · exact le_rfl

lemma aux_mem_lem_2572 : (1 : S) ∈ submoduleDef_55 K S 0 := by
  simp [submoduleDef_55]

lemma aux_le_lem_9652 (a b : ℤ) : submoduleDef_55 K S a * submoduleDef_55 K S b ≤ submoduleDef_55 K S (a + b) := by
  unfold submoduleDef_55
  split_ifs with ha hb hab hab <;> simp_all
  omega

def auxDef_2409 (p m Γ : ℕ) {κ : Type} (v : aux_sym_384 fun _ : κ => m + 1) : ℤ :=
  ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)

lemma finsupp_eq_lem_80 (I : aux_sym_87 fun _ : κ => m + 1) :
    Finsupp.weight (auxDef_2409 p m Γ) I = (index p m Γ I : ℤ) := by
  simp only [index, auxDef_2409, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_mul]

lemma aux_eq_zero_lem_370 {z : ℤ} {s : S} (h : s ∈ submoduleDef_55 K S z) (hz : z < 0) :
    s = 0 := by
  unfold submoduleDef_55 at h
  rw [if_neg (by omega)] at h
  exact (Submodule.mem_bot K).mp h
end Vanishing

section Error
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

def AuxNs5088 (p m Γ : ℕ) (K : Type) {S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (γ : ℤ) (a : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    submoduleDef_55 K S (Finsupp.weight (auxDef_2409 p m Γ) I - p ^ j * (γ - 2 * j))

lemma witt_ring_hom_lem_9 (a : WittVector p S) :
    AuxNs5088 p m Γ K (κ := κ) 0 (WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1) a) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with h
  · subst h
    unfold submoduleDef_55
    rw [if_pos]
    · exact Submodule.mem_top
    · simp only [map_zero, zero_sub]
      have : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      nlinarith
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
lemma coeff_lem_88 (v : aux_sym_384 fun _ : κ => m + 1) :
    (aux_sym_3790 p (fun _ : κ => m + 1) S v.1.1).coeff v.1.2 = X v := by
  simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos v.2]
  rfl

lemma aux_lem_29206 (hΓ : 2 * m + 2 ≤ Γ) (o : κ) :
    AuxNs5088 p m Γ K (κ := κ) Γ (aux_sym_3790 p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : aux_sym_384 fun _ : κ => m + 1, v.1 = (o, j) :=
    ⟨⟨(o, j), Nat.lt_succ_of_le hj⟩, rfl⟩
  have ho : o = v.1.1 := by rw [aux_sym_6589]
  have h_step_9721 : j = v.1.2 := by rw [aux_sym_6589]
  rw [ho, h_step_9721, coeff_lem_88 v, coeff_X']
  split_ifs with h
  · subst h
    unfold submoduleDef_55
    rw [if_pos]
    · exact Submodule.mem_top
    · simp only [Finsupp.weight_apply, Finsupp.sum_single_index, zero_smul, one_smul, auxDef_2409]
      have h2 : 2 * v.1.2 ≤ Γ := by have := v.2; simp at this; omega
      push_cast [Nat.cast_sub h2]
      simp
  · exact Submodule.zero_mem _

lemma AuxNs5088.aux_eq_zero_lem_20 {γ : ℤ} {a : WittVector p (AuxStruct4 S fun _ : κ => m + 1)}
    (h : AuxNs5088 p m Γ K γ a) {j : ℕ} (hj : j ≤ m) {I : aux_sym_87 fun _ : κ => m + 1}
    (hI : (index p m Γ I : ℤ) < p ^ j * (γ - 2 * j)) : (a.coeff j).coeff I = 0 := by
  refine aux_eq_zero_lem_370 (h j hj I) ?_
  rw [finsupp_eq_lem_80]
  omega

include K in
lemma witt_ring_hom_mem_lem_2 (hSub : AuxNs312) (hΓ : 2 * m + 2 ≤ Γ) (o : κ)
    (b : WittVector p S) (n B : ℕ) (hn : B < n) {j : ℕ} (hj : j ≤ m) :
    ((-(WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1) b * aux_sym_3790 p (fun _ : κ => m + 1) S o)) ^
      n).coeff j ∈ idealDef_29 p m Γ κ S B := by
  obtain ⟨aux_sym_1264, hmul, -⟩ := hSub p m K S κ (submoduleDef_55 K S) (auxDef_2409 p m Γ) aux_mono_lem_75
    aux_mem_lem_2572 aux_le_lem_9652
  have hh : AuxNs5088 p m Γ K (κ := κ) Γ
      (-(WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1) b * aux_sym_3790 p
          (fun _ : κ => m + 1) S o)) := by
    have := hmul 0 Γ _ _ (witt_ring_hom_lem_9 (K := K) (Γ := Γ) b) (aux_lem_29206 (K := K) (S := S) hΓ o)
    rw [zero_add] at this
    exact (aux_sym_1264 _ _ _ this this).2
  have aux_sym_5406 : ∀ r : ℕ, AuxNs5088 p m Γ K (κ := κ) ((r : ℤ) * Γ)
      ((-(WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1) b * aux_sym_3790 p (fun _ : κ => m + 1) S o)) ^
        r) := by
    intro r
    induction r with
    | zero =>
      have := witt_ring_hom_lem_9 (K := K) (Γ := Γ) (m := m) (κ := κ) (1 : WittVector p S)
      simpa using this
    | succ r ih =>
      have := hmul _ _ _ _ ih hh
      rw [pow_succ, show (((r + 1 : ℕ) : ℤ) * Γ) = (r : ℤ) * Γ + Γ by push_cast; ring]
      exact this
  rw [aux_iff_lem_1329]
  intro I hI
  by_contra hlt
  push Not at hlt
  refine (mem_support_iff.mp hI) ((aux_sym_5406 n).aux_eq_zero_lem_20 hj ?_)
  have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have h2 : (n : ℤ) ≤ (n : ℤ) * Γ - 2 * j := by
    have : (2 * j + 2 : ℤ) ≤ Γ := by exact_mod_cast (by omega : 2 * j + 2 ≤ Γ)
    have aux_sym_1930 : (1 : ℤ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have h3 : (index p m Γ I : ℤ) < n := by exact_mod_cast (by omega : index p m Γ I < n)
  have h4 : (0 : ℤ) ≤ (n : ℤ) * Γ - 2 * j := by
    have : (0 : ℤ) ≤ n := by positivity
    linarith
  nlinarith
end Error

section AuxStruct121
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι : Type} [CommRing S]

private lemma aux_iff_lem_1945 {A : Type} [CommRing A] {n : ℕ} {a b : WittVector p A} :
    AuxNs4661 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this

lemma witt_eq_zero_of_coeff_lem_2 {A : Type} [CommRing A] {n : ℕ} {a : WittVector p A}
    (h : ∀ j < n, a.coeff j = 0) : WittVector.truncate n a = 0 := by
  ext j
  rw [WittVector.coeff_truncate, h j j.2]
  simp

lemma aux_eq_lem_7168 {R : Type} [CommRing R] (X U U' E T P G : R) (a b : ℕ)
    (hx : X * U ^ b = U ^ a * U') (hg : T * P = G) :
    X * (P ^ a * T ^ b) * E * (U * P) ^ b = (U * P) ^ a * (U' * E) * G ^ b := by
  rw [← hg, mul_pow, mul_pow, mul_pow]
  calc X * (P ^ a * T ^ b) * E * (U ^ b * P ^ b) = (X * U ^ b) * P ^ a * E * (T ^ b * P ^ b) := by
        ring
    _ = _ := by rw [hx]; ring

lemma of_witt_lem_36 (x u' : aux_sym_3628 p ι S) (u u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ)
    (hu : u * u₁ = 1) (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (l : ι) :
    let C' := WittVector.map (C : S →+* AuxStruct4 S fun _ : Option ι => m + 1)
    let h := (δ : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1)) * C' u₁ *
      aux_sym_3790 p (fun _ : Option ι => m + 1) S none
    wittOptionDef_3 p m x u₁ e δ n l *
        (C' u + (δ : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1)) * aux_sym_3790 p
            (fun _ : Option ι => m + 1) S none) ^ (-e l).toNat =
      (C' u + (δ : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1)) * aux_sym_3790 p
          (fun _ : Option ι => m + 1) S none) ^ (e l).toNat *
        (C' (u' l) * (1 + aux_sym_3790 p (fun _ : Option ι => m + 1) S (some l))) *
        (1 - (-h) ^ n) ^ (-e l).toNat := by
  intro C' h
  have hU : C' u + (δ : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1)) * aux_sym_3790 p
      (fun _ : Option ι => m + 1) S none = C' u * (1 + h) := by
    have : C' u * C' u₁ = 1 := by rw [← map_mul, hu, map_one]
    simp only [h]
    linear_combination (-(δ : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1)) * aux_sym_3790 p
        (fun _ : Option ι => m + 1) S none) * this
  have hx : C' (x l) * C' u ^ (-e l).toNat = C' u ^ (e l).toNat * C' (u' l) := by
    rw [← map_pow, ← map_mul, hxu l, map_mul, map_pow]
  have hg : (∑ i ∈ Finset.range n, (-h) ^ i) * (1 + h) = 1 - (-h) ^ n := by
    have := mul_neg_geom_sum (-h) n
    rw [sub_neg_eq_add] at this
    rw [mul_comm, this]
  rw [hU]
  exact aux_eq_lem_7168 _ _ _ _ _ _ _ _ _ hx hg
end AuxStruct121

section AuxNs4048
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]

def wittMvpolyRingHomDef_4 (p m : ℕ) [Fact p.Prime] (S κ : Type) [CommRing S] :
    WittVector p (AuxStruct4 S fun _ : κ => m + 1) →+* S :=
  MvPolynomial.constantCoeff.comp WittVector.constantCoeff

lemma witt_coeff_eq_lem_12 {κ : Type} (a : WittVector p S) :
    wittMvpolyRingHomDef_4 p m S κ (WittVector.map C a) = a.coeff 0 := by
  simp [wittMvpolyRingHomDef_4, WittVector.constantCoeff_apply, WittVector.map_coeff]

lemma aux_eq_zero_lem_1384 {κ : Type} (o : κ) :
    wittMvpolyRingHomDef_4 p m S κ (aux_sym_3790 p (fun _ : κ => m + 1) S o) = 0 := by
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : aux_sym_384 fun _ : κ => m + 1, v.1 = (o, 0) := ⟨⟨(o, 0), Nat.succ_pos m⟩, rfl⟩
  have ho : o = v.1.1 := by rw [aux_sym_6589]
  have h0 : (0 : ℕ) = v.1.2 := by rw [aux_sym_6589]
  simp only [wittMvpolyRingHomDef_4, RingHom.comp_apply, WittVector.constantCoeff_apply]
  rw [ho, h0, coeff_lem_88 v, constantCoeff_X]

lemma finset_sum_eq_lem_107 {A : Type} [CommRing A] {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, (0 : A) ^ i = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr hn) h

lemma coeff_option_eq_of_witt_lem (x : aux_sym_3628 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ)
    (hn : 0 < n) (l : ι) :
    wittMvpolyRingHomDef_4 p m S (Option ι) (wittOptionDef_3 p m x u₁ e δ n l) = (x l).coeff 0 := by
  simp only [wittOptionDef_3, wittFinsetSumDef_2, map_mul, map_add, map_pow, map_sum, map_neg,
    map_one, witt_coeff_eq_lem_12, aux_eq_zero_lem_1384, mul_zero, add_zero, neg_zero, one_pow, one_mul,
    mul_one, finset_sum_eq_lem_107 hn]
end AuxNs4048

section Identity
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S ι : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι]

def wittPrimeOptionDef_4 (p m : ℕ) [Fact p.Prime] {S : Type} (ι : Type) [CommRing S] (u : WittVector p S)
    (δ : ℕ) : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1) :=
  WittVector.map C u + (δ : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1)) *
    aux_sym_3790 p (fun _ : Option ι => m + 1) S none

def wittPrimeOptionDef (p m : ℕ) [Fact p.Prime] {S ι : Type} [CommRing S] (u' : aux_sym_3628 p ι S) :
    aux_sym_3628 p ι (AuxStruct4 S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (u' l) * (1 + aux_sym_3790 p (fun _ : Option ι => m + 1) S (some l))

def primeFinsetCoeffDef (p m : ℕ) [Fact p.Prime] {S ι : Type} [CommRing S] (n : ℕ) (t : aux_sym_3628 p ι S) :
    ι → AuxStruct4 S fun _ : Option ι => m + 1 := fun l =>
  C ((t l).coeff 0) * ∑ i ∈ Finset.range n,
      (-(aux_sym_3790 p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ i

omit [CharP K p] [Fintype ι] in
lemma aux_eq_lem_3156 {T T' : Type} [CommRing T] [Algebra K T] [CommRing T'] [Algebra K T']
    {dep : ι → ℕ} (f : T →ₐ[K] T') (x : aux_sym_3628 p ι T) (Q : AuxStruct4 K dep) :
    f (ev K dep x Q) = ev K dep (aux_sym_3628.map f.toRingHom x) Q := by
  unfold ev aux_sym_3628.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1

lemma witt_ideal_lem_2 (hSub : AuxNs312) (hΓ : 2 * m + 2 ≤ Γ) {B n : ℕ} (hn : B < n)
    (Q : AuxNs536 K (m + 1) ι) (D N ε : ℕ) (e : ι → ℤ) (R : AuxStruct4 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : aux_sym_3628 p ι A) (u : WittVector p A)
        (t : ι → A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
          (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
      (∀ l, AuxNs4661 (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l =>
            WittVector.teichmuller p (t l)) R)
    (x u' t : aux_sym_3628 p ι S) (u u₁ : WittVector p S) (δ : ℕ) (hu : u * u₁ = 1)
    (hx : ∀ l, IsUnit ((x l).coeff 0)) (hu0 : IsUnit (u.coeff 0)) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hεδ : ε = 0 ∨ δ = 0) :
    Ideal.Quotient.mk (idealDef_29 p m Γ (Option ι) S B)
        ((wittPrimeOptionDef_4 p m ι u δ).coeff 0 ^ (N * p ^ m) * wittOptionDef_2 p m Q x u₁ e δ n) =
      Ideal.Quotient.mk (idealDef_29 p m Γ (Option ι) S B)
        ((∏ l, (wittOptionDef_3 p m x u₁ e δ n l).coeff 0) ^ (D * p ^ m) *
          ev K _ (Sum.elim (fun o : Option ι => o.elim (wittPrimeOptionDef_4 p m ι u δ) (wittPrimeOptionDef p m u'))
            fun l => WittVector.teichmuller p (primeFinsetCoeffDef p m n t l)) R) := by
  set J := idealDef_29 p m Γ (Option ι) S B with aux_sym_5952
  set mk := Ideal.Quotient.mk J with aux_sym_1068
  have aux_sym_1930 : 0 < n := by omega
  have aux_sym_6647 : ∀ w : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1),
      constantCoeff (w.coeff 0) = wittMvpolyRingHomDef_4 p m S (Option ι) w := fun w => rfl
  have hxU : ∀ l, IsUnit ((aux_sym_3628.map mk (wittOptionDef_3 p m x u₁ e δ n) l).coeff 0) := fun l => by
    rw [aux_sym_3628.map, WittVector.map_coeff]
    exact ideal_lem hΓ (by
        rw [aux_sym_6647, coeff_option_eq_of_witt_lem _ _ _ _ _ aux_sym_1930]; exact hx l)
  have h_step_27764 : IsUnit ((WittVector.map mk (wittPrimeOptionDef_4 p m ι u δ)).coeff 0) := by
    rw [WittVector.map_coeff]
    refine ideal_lem hΓ ?_
    rw [aux_sym_6647]
    simp only [wittPrimeOptionDef_4, map_add, map_mul, map_natCast, witt_coeff_eq_lem_12, aux_eq_zero_lem_1384, mul_zero,
        add_zero]
    exact hu0
  have h_step_53916 : ∀ l, ((-(aux_sym_3790 p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ n) ∈ J :=
      fun l => by
    have hc : constantCoeff (-(aux_sym_3790 p (fun _ : Option ι => m + 1) S (some l)).coeff 0) = 0 := by
      rw [map_neg, aux_sym_6647, aux_eq_zero_lem_1384, neg_zero]
    rw [show n = B + (n - B) by omega, pow_add]
    exact Ideal.mul_mem_right _ _ (mem_of_prime_lem_40 hΓ hc B)
  have htU : ∀ l, mk (primeFinsetCoeffDef p m n t l) * (aux_sym_3628.map mk (wittPrimeOptionDef p m u') l).coeff 0 =
      (WittVector.map mk (wittPrimeOptionDef_4 p m ι u δ)).coeff 0 ^ ε := fun l => by
    have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
      have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
      simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
      exact this
    rw [aux_sym_3628.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow]
    have hg : primeFinsetCoeffDef p m n t l * (wittPrimeOptionDef p m u' l).coeff 0 =
        C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) *
          (-(aux_sym_3790 p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ n := by
      simp only [primeFinsetCoeffDef, wittPrimeOptionDef, WittVector.mul_coeff_zero, WittVector.add_coeff_zero,
        WittVector.one_coeff_zero, WittVector.map_coeff]
      rw [← h0, map_mul]
      have := mul_neg_geom_sum (-(aux_sym_3790 p (fun _ : Option ι => m + 1) S (some l)).coeff 0) n
      rw [sub_neg_eq_add] at this
      linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
    rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr (h_step_53916 l), mul_zero, sub_zero]
    rcases hεδ with h | h
    · simp [h]
    · simp [wittPrimeOptionDef_4, h, WittVector.map_coeff]
  have h_step_16252 : ∀ l, AuxNs4661 (m + 1) (aux_sym_3628.map mk (wittOptionDef_3 p m x u₁ e δ n) l *
      WittVector.map mk (wittPrimeOptionDef_4 p m ι u δ) ^ (-e l).toNat)
      (WittVector.map mk (wittPrimeOptionDef_4 p m ι u δ) ^ (e l).toNat * aux_sym_3628.map mk (wittPrimeOptionDef p m u') l) :=
      fun l => by
    have hrel := of_witt_lem_36 (m := m) x u' u u₁ e δ n hu hxu l
    have hh : (δ : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1)) * WittVector.map C u₁ *
        aux_sym_3790 p (fun _ : Option ι => m + 1) S none =
        WittVector.map C ((δ : WittVector p S) * u₁) * aux_sym_3790 p
            (fun _ : Option ι => m + 1) S none := by
      rw [map_mul, map_natCast]
    have h_step_49645 : wittOptionDef_3 p m x u₁ e δ n l * wittPrimeOptionDef_4 p m ι u δ ^ (-e l).toNat =
        wittPrimeOptionDef_4 p m ι u δ ^ (e l).toNat * wittPrimeOptionDef p m u' l *
          (1 - (-(WittVector.map C ((δ : WittVector p S) * u₁) *
            aux_sym_3790 p (fun _ : Option ι => m + 1) S none)) ^ n) ^ (-e l).toNat := by
      rw [← hh]; exact hrel
    have hg0 : WittVector.truncate (m + 1) (WittVector.map mk
        ((-(WittVector.map C ((δ : WittVector p S) * u₁) *
          aux_sym_3790 p (fun _ : Option ι => m + 1) S none)) ^ n)) = 0 := by
      apply witt_eq_zero_of_coeff_lem_2
      intro j hj
      rw [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem]
      exact witt_ring_hom_mem_lem_2 (K := K) hSub hΓ none _ n B hn (Nat.le_of_lt_succ hj)
    rw [aux_iff_lem_1945]
    simp only [aux_sym_3628.map]
    rw [← map_pow, ← map_mul, h_step_49645, ← map_pow, ← map_mul, map_mul (WittVector.map mk),
      map_mul (WittVector.truncate (m + 1)), map_pow (WittVector.map mk),
      map_pow (WittVector.truncate (m + 1)), map_sub (WittVector.map mk),
      map_sub (WittVector.truncate (m + 1)), map_one, map_one, hg0, sub_zero, one_pow, mul_one]
  have key := hR ((AuxStruct4 S fun _ : Option ι => m + 1) ⧸ J) (aux_sym_3628.map mk (wittOptionDef_3 p m x u₁ e δ n))
    (aux_sym_3628.map mk (wittPrimeOptionDef p m u')) (WittVector.map mk (wittPrimeOptionDef_4 p m ι u δ))
    (fun l => mk (primeFinsetCoeffDef p m n t l)) hxU h_step_27764 htU h_step_16252
  have h_step_32766 : (Ideal.Quotient.mkₐ K J).toRingHom = mk := RingHom.ext fun _ => rfl
  have e1 : ev K _ (aux_sym_3628.map mk (wittOptionDef_3 p m x u₁ e δ n)) Q =
      mk (wittOptionDef_2 p m Q x u₁ e δ n) := by
    rw [wittOptionDef_2, ← h_step_32766, ← aux_eq_lem_3156]; rfl
  have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk (wittPrimeOptionDef_4 p m ι u δ))
      (aux_sym_3628.map mk (wittPrimeOptionDef p m u'))) fun l => WittVector.teichmuller p (mk (primeFinsetCoeffDef p m n t l))) R =
      mk (ev K _ (Sum.elim (fun o : Option ι => o.elim (wittPrimeOptionDef_4 p m ι u δ) (wittPrimeOptionDef p m u'))
        fun l => WittVector.teichmuller p (primeFinsetCoeffDef p m n t l)) R) := by
    refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R)
        (funext fun z => ?_))
      (aux_eq_lem_3156 (Ideal.Quotient.mkₐ K J) _ R).symm
    rw [h_step_32766]
    rcases z with (_ | l) | l
    · rfl
    · rfl
    · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
      rw [WittVector.map_teichmuller]
  rw [e1, e2] at key
  simpa only [map_mul, map_pow, map_prod, aux_sym_3628.map, WittVector.map_coeff] using key
end Identity

end AuxNs3263

end aux_sym_5167.AuxNs1036
