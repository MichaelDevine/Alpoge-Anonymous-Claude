module
public import Proofs.WittSubspace.WittSubspaceNs66DefsPrime202

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open Arithmetic2.WittSubspaceWeightNs10.Core (PolynomialRingsNs1582)
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)

section WittSubspaceWeightNs2
variable {p : ℕ} {m : ℕ} {κ S : Type} [CommRing S]

private lemma WittSubspaceWeightNs2.mul {a b : ℕ} {P P' : CoreArithmeticNs16 S fun _ : κ => m + 1} (hP : WittSubspaceWeightNs2 p m a P)
    (hP' : WittSubspaceWeightNs2 p m b P') : WittSubspaceWeightNs2 p m (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [map_add]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)

private lemma WittSubspaceWeightNs2.pow {a : ℕ} {P : CoreArithmeticNs16 S fun _ : κ => m + 1} (hP : WittSubspaceWeightNs2 p m a P) (n : ℕ) :
    WittSubspaceWeightNs2 p m (n * a) (P ^ n) := by
  induction n with
  | zero => intro c hc; simp
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hP

end WittSubspaceWeightNs2

namespace WittSubspaceWeightsNs6

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ S : Type} [CommRing S]

def idealDef_8 (p : ℕ) (m : ℕ) {κ : Type} (a : CombinatoricsGraphNs4 fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : κ => m + 1 => primeDef_202 p m v.1.2) a

def idealDef_182 (p : ℕ) (m : ℕ) (κ S : Type) [CommRing S] (w : ℕ) :
    Ideal (CoreArithmeticNs16 S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | w < idealDef_8 p m a})

lemma prime_lt_lem_24 (v : ConvexMeasureNs106 fun _ : κ => m + 1) : 0 < primeDef_202 p m v.1.2 := by
  have core_arithmetic_eq_lem_15176 := v.2
  unfold primeDef_202
  exact Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) (by simp at core_arithmetic_eq_lem_15176; omega)

lemma witt_subspace_lt_lem_38 {a : CombinatoricsGraphNs4 fun _ : κ => m + 1} (ha : a ≠ 0) : 0 < idealDef_8 p m a := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Finsupp.ne_iff.mp ha
  unfold idealDef_8
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun v => a v • primeDef_202 p m v.1.2)
    (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr core_arithmetic_eq_lem_15176))
  exact Nat.mul_pos (Nat.pos_of_ne_zero core_arithmetic_eq_lem_15176) (prime_lt_lem_24 v)

omit [Fact p.Prime] in
lemma supp_iff_lem_54 {w : ℕ} {P : CoreArithmeticNs16 S fun _ : κ => m + 1} :
    P ∈ idealDef_182 p m κ S w ↔ ∀ a ∈ P.support, w < idealDef_8 p m a := by
  unfold idealDef_182
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine lt_of_lt_of_le hb ?_
  unfold idealDef_8
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _

omit [Fact p.Prime] in
lemma coeff_eq_zero_lem_42 {w : ℕ} {P : CoreArithmeticNs16 S fun _ : κ => m + 1}
    (hP : P ∈ idealDef_182 p m κ S w) {I : CombinatoricsGraphNs4 fun _ : κ => m + 1} (hI : idealDef_8 p m I ≤ w) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (supp_iff_lem_54.mp hP I (mem_support_iff.mpr h)) (not_lt.mpr hI)

lemma witt_subspace_prop_of_prime_lem_66 {P : CoreArithmeticNs16 S fun _ : κ => m + 1} (hP : constantCoeff P = 0) :
    WittSubspaceWeightNs2 p m 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact witt_subspace_lt_lem_38 this

lemma witt_subspace_mem_lem_68 {P : CoreArithmeticNs16 S fun _ : κ => m + 1} (hP : constantCoeff P = 0) (w : ℕ) :
    P ^ (w + 1) ∈ idealDef_182 p m κ S w := by
  rw [supp_iff_lem_54]
  intro a ha
  have := (witt_subspace_prop_of_prime_lem_66 (p := p) (m := m) hP).pow (w + 1) a ha
  unfold idealDef_8
  omega

lemma coeff_eq_lem_730 {w : ℕ} {F : CoreArithmeticNs16 S fun _ : κ => m + 1} (hF : WittSubspaceWeightNs2 p m w F)
    (c : CoreArithmeticNs16 S fun _ : κ => m + 1) {I : CombinatoricsGraphNs4 fun _ : κ => m + 1} (hI : idealDef_8 p m I = w) :
    (c * F).coeff I = constantCoeff c * F.coeff I := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, I)]
  · simp [constantCoeff_eq]
  · rintro ⟨α, β⟩ hab coeff_ne_zero_of_val_lem
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hα : α ≠ 0 := by
      rintro rfl
      exact coeff_ne_zero_of_val_lem (by simp at hab; simp [hab])
    have hβ : F.coeff β = 0 := by
      by_contra h
      have h1 := hF β (mem_support_iff.mpr h)
      have h2 := witt_subspace_lt_lem_38 (p := p) (m := m) hα
      have h3 : idealDef_8 p m I = idealDef_8 p m α + idealDef_8 p m β := by
        rw [← hab]; unfold idealDef_8; rw [map_add]
      unfold idealDef_8 at h1 h2 h3 hI
      omega
    rw [hβ, mul_zero]
  · intro h; exact absurd (by simp) h

end Weights

section Cancel
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ Ω : Type} [Field Ω]

lemma ideal_prop_lem_4 {w : ℕ} {b : CoreArithmeticNs16 Ω fun _ : κ => m + 1}
    (hb : constantCoeff b ≠ 0) : IsUnit (Ideal.Quotient.mk (idealDef_182 p m κ Ω w) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (idealDef_182 p m κ Ω w) (C (constantCoeff b))) :=
    (isUnit_iff_ne_zero.mpr hb).map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (idealDef_182 p m κ Ω w) (b - C (constantCoeff b))) :=
    ⟨w + 1, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact witt_subspace_mem_lem_68 (by simp) w⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

lemma coeff_eq_of_ideal_lem {w : ℕ} {F G a b : CoreArithmeticNs16 Ω fun _ : κ => m + 1} (hF : WittSubspaceWeightNs2 p m w F)
    (h : Ideal.Quotient.mk (idealDef_182 p m κ Ω w) (a * F) =
      Ideal.Quotient.mk (idealDef_182 p m κ Ω w) (b * G))
    (hb : constantCoeff b ≠ 0) {I : CombinatoricsGraphNs4 fun _ : κ => m + 1} (hI : idealDef_8 p m I = w) :
    constantCoeff a * F.coeff I = constantCoeff b * G.coeff I := by
  set mk := Ideal.Quotient.mk (idealDef_182 p m κ Ω w)
  obtain ⟨b', hb'⟩ : ∃ b', mk (b * b') = 1 := by
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (ideal_prop_lem_4 (p := p) (w := w) hb).exists_right_inv
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨b', by rw [map_mul, core_arithmetic_eq_lem_15176]⟩
  have hG : mk G = mk ((b' * a) * F) := by
    calc mk G = mk (b * b') * mk G := by rw [hb', one_mul]
    _ = mk b' * mk (b * G) := by simp only [map_mul]; ring
    _ = mk b' * mk (a * F) := by rw [h]
    _ = mk ((b' * a) * F) := by simp only [map_mul]; ring
  have hcoeff : G.coeff I = ((b' * a) * F).coeff I := by
    have h1 := coeff_eq_zero_lem_42 (Ideal.Quotient.eq.mp hG) (le_of_eq hI)
    rwa [coeff_sub, sub_eq_zero] at h1
  have hconst : constantCoeff b * constantCoeff b' = 1 := by
    have h1 : constantCoeff (b * b' - 1) = 0 := by
      rw [constantCoeff_eq]
      exact coeff_eq_zero_lem_42 (Ideal.Quotient.eq.mp (hb'.trans (map_one mk).symm))
        (by simp [idealDef_8])
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h1
    exact h1
  rw [hcoeff, coeff_eq_lem_730 hF _ hI, map_mul]
  linear_combination (-(constantCoeff a * F.coeff I)) * hconst

end Cancel

section Witt
variable {p : ℕ} [Fact p.Prime]

lemma witt_iff_lem_2 {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    PolynomialRingsNs1582 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this

omit [Fact p.Prime] in
lemma combinatorics_graph_eq_of_supp_zmod_lem_2 {K ι S : Type} [CommRing K] [CommRing S] [Algebra K S] {m : ℕ}
    {x x' : ArtinGaloisNs1088 p ι S} (h : ∀ l, PolynomialRingsNs1582 (m + 1) (x l) (x' l)) (Q : CoreArithmeticNs16 K fun _ : ι => m + 1) :
    ev K (fun _ : ι => m + 1) x Q = ev K _ x' Q := by
  unfold ev
  exact congrArg (fun g => aeval g Q) (funext fun v => h v.1.1 v.1.2 v.2)

lemma witt_subspace_eq_lem_746 {K ι S S' : Type} [CommRing K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (x : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 K dep) :
    f (ev K dep x Q) = ev K dep (ArtinGaloisNs1088.map f.toRingHom x) Q := by
  unfold ev ArtinGaloisNs1088.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1

def wittWittDef_4 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S) (c : μ → S) :
    WittVector p (CoreArithmeticNs16 S fun _ : μ => m + 1) :=
  WittVector.map C a + ∑ k, WittVector.teichmuller p (C (c k)) * threeSiteGhzOrWittVar p (fun _ : μ => m + 1) S k

def wittSubspaceDef_578 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    CoreArithmeticNs16 S fun _ : μ => m + 1 :=
  ∑ k, C (c k) * X (σ := ConvexMeasureNs106 fun _ : μ => m + 1) ⟨(k, 0), Nat.succ_pos m⟩

lemma witt_subspace_eq_zero_lem_198 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    constantCoeff (wittSubspaceDef_578 m c) = 0 := by
  unfold wittSubspaceDef_578
  rw [map_sum]
  exact Finset.sum_eq_zero fun k _ => by erw [map_mul, constantCoeff_X, mul_zero]

def wittSubspaceDef_926 (m w : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (t : S) (c : μ → S) :
    CoreArithmeticNs16 S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (w + 1), (-wittSubspaceDef_578 m c) ^ i

lemma mvpoly_poly_eq_lem_1228 (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (c : μ → S) : MvPolynomial.map f (wittSubspaceDef_578 m c) = wittSubspaceDef_578 m (f ∘ c) := by
  simp only [wittSubspaceDef_578, map_sum, map_mul, map_C, Function.comp_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (map_X f _)

lemma mvpoly_poly_eq_lem_986 (m w : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (t : S) (c : μ → S) :
    MvPolynomial.map f (wittSubspaceDef_926 m w t c) = wittSubspaceDef_926 m w (f t) (f ∘ c) := by
  unfold wittSubspaceDef_926
  simp only [map_mul, map_C, map_sum, map_pow, map_neg, mvpoly_poly_eq_lem_1228]

variable (p) in
def wittDef_38 (m w : ℕ) {ι μ S : Type} [Fintype μ] [CommRing S] (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) (y : Option ι → μ → S) :
    ArtinGaloisNs1088 p (Option ι ⊕ ι) (CoreArithmeticNs16 S fun _ : μ => m + 1) :=
  Sum.elim (fun o => o.elim (wittWittDef_4 m u (y none))
      fun l => wittWittDef_4 m (u' l) fun a => (u' l).coeff 0 * y (some l) a)
    fun l => WittVector.teichmuller p (wittSubspaceDef_926 m w (t l) (y (some l)))

lemma witt_mvpoly_poly_prop_lem_12 {μ S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (dep : μ → ℕ)
    (k : μ) :
    WittVector.map (MvPolynomial.map f) (threeSiteGhzOrWittVar p dep S k) = threeSiteGhzOrWittVar p dep S' k := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with h
  · exact map_X f _
  · exact map_zero _

lemma witt_mvpoly_poly_eq_lem_42 (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (a : WittVector p S) (c : μ → S) :
    WittVector.map (MvPolynomial.map f) (wittWittDef_4 m a c) = wittWittDef_4 m (WittVector.map f a) (f ∘ c) := by
  unfold wittWittDef_4
  simp only [map_add, map_sum, map_mul, WittVector.map_teichmuller, map_C, witt_mvpoly_poly_prop_lem_12, Function.comp]
  congr 1
  ext j
  simp [WittVector.map_coeff]

lemma witt_mvpoly_poly_eq_lem_12 (m w : ℕ) {ι μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S)
    (y : Option ι → μ → S) :
    ArtinGaloisNs1088.map (MvPolynomial.map f) (wittDef_38 p m w u u' t y) =
      wittDef_38 p m w (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t)
        (fun o a => f (y o a)) := by
  funext z
  rcases z with (_ | l) | l
  · simp [ArtinGaloisNs1088.map, wittDef_38, witt_mvpoly_poly_eq_lem_42]; rfl
  · simp [ArtinGaloisNs1088.map, wittDef_38, witt_mvpoly_poly_eq_lem_42, WittVector.map_coeff, Function.comp_def]
  · change WittVector.map _ (WittVector.teichmuller p _) = WittVector.teichmuller p _
    rw [WittVector.map_teichmuller, mvpoly_poly_eq_lem_986]
    rfl

lemma witt_subspace_prop_of_witt_lem_72 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] {a a' : WittVector p S}
    (h : PolynomialRingsNs1582 (m + 1) a a') (c : μ → S) : PolynomialRingsNs1582 (m + 1) (wittWittDef_4 m a c) (wittWittDef_4 m a' c) := by
  have hC : PolynomialRingsNs1582 (m + 1) (WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : μ => m + 1) a)
      (WittVector.map C a') :=
    fun j hj => by simp [WittVector.map_coeff, h j hj]
  rw [witt_iff_lem_2] at hC ⊢
  unfold wittWittDef_4
  rw [map_add, map_add, hC]

lemma witt_subspace_eq_of_witt_coeff_lem_8 {K : Type} [CommRing K] (m w : ℕ) {ι μ S : Type} [Fintype μ]
    [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : PolynomialRingsNs1582 (m + 1) u v)
    (hu' : ∀ l, PolynomialRingsNs1582 (m + 1) (u' l) (v' l)) (h0 : ∀ l, (u' l).coeff 0 = (v' l).coeff 0) (t : ι → S)
    (y : Option ι → μ → S) (R : CoreArithmeticNs16 K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (wittDef_38 p m w u u' t y) R = ev K _ (wittDef_38 p m w v v' t y) R := by
  apply combinatorics_graph_eq_of_supp_zmod_lem_2
  rintro ((_ | l) | l)
  · exact witt_subspace_prop_of_witt_lem_72 m hu _
  · simp only [wittDef_38, Sum.elim_inl, Option.elim, h0]
    exact witt_subspace_prop_of_witt_lem_72 m (hu' l) _
  · exact fun _ _ => rfl

lemma coeff_eq_of_witt_lem_44 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S)
    (c : μ → S) : (wittWittDef_4 m a c).coeff 0 = C (a.coeff 0) + wittSubspaceDef_578 m c := by
  have h := congrArg (fun z => WittVector.constantCoeff z) (rfl : wittWittDef_4 m a c = wittWittDef_4 m a c)
  simp only [wittWittDef_4, ← WittVector.constantCoeff_apply, map_add, map_sum, map_mul] at h ⊢
  simp [WittVector.constantCoeff_apply, WittVector.map_coeff, threeSiteGhzOrWittVar, wittSubspaceDef_578]

end Witt

end WittSubspaceWeightsNs6

end Arithmetic2.V.WittSubspaceNs66
