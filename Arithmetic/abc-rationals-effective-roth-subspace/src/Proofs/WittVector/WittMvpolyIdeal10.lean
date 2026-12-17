import Proofs.WittVector.WittMvpolyMatrix61

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

section AuxNs4698
variable {p : ℕ} {m : ℕ} {κ S : Type} [CommRing S]

private lemma AuxNs4698.mul {a b : ℕ} {P P' : AuxStruct4 S fun _ : κ => m + 1} (hP : AuxNs4698 p m a P)
    (hP' : AuxNs4698 p m b P') : AuxNs4698 p m (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [map_add]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)

private lemma AuxNs4698.pow {a : ℕ} {P : AuxStruct4 S fun _ : κ => m + 1} (hP : AuxNs4698 p m a P) (n : ℕ) :
    AuxNs4698 p m (n * a) (P ^ n) := by
  induction n with
  | zero => intro c hc; simp
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hP

end AuxNs4698

namespace AuxNs5303

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ S : Type} [CommRing S]

def finsuppDef_3 (p : ℕ) (m : ℕ) {κ : Type} (a : aux_sym_87 fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : aux_sym_384 fun _ : κ => m + 1 => aux_sym_8158 p m v.1.2) a

def idealDef_72 (p : ℕ) (m : ℕ) (κ S : Type) [CommRing S] (w : ℕ) :
    Ideal (AuxStruct4 S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | w < finsuppDef_3 p m a})

lemma aux_lt_lem_776 (v : aux_sym_384 fun _ : κ => m + 1) : 0 < aux_sym_8158 p m v.1.2 := by
  have aux_sym_6589 := v.2
  unfold aux_sym_8158
  exact Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) (by simp at aux_sym_6589; omega)

lemma aux_lt_lem_292 {a : aux_sym_87 fun _ : κ => m + 1} (ha : a ≠ 0) : 0 < finsuppDef_3 p m a := by
  obtain ⟨v, aux_sym_6589⟩ := Finsupp.ne_iff.mp ha
  unfold finsuppDef_3
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun v => a v • aux_sym_8158 p m v.1.2)
    (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr aux_sym_6589))
  exact Nat.mul_pos (Nat.pos_of_ne_zero aux_sym_6589) (aux_lt_lem_776 v)

omit [Fact p.Prime] in
lemma aux_iff_lem_1401 {w : ℕ} {P : AuxStruct4 S fun _ : κ => m + 1} :
    P ∈ idealDef_72 p m κ S w ↔ ∀ a ∈ P.support, w < finsuppDef_3 p m a := by
  unfold idealDef_72
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine lt_of_lt_of_le hb ?_
  unfold finsuppDef_3
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _

omit [Fact p.Prime] in
lemma coeff_eq_zero_lem_9 {w : ℕ} {P : AuxStruct4 S fun _ : κ => m + 1}
    (hP : P ∈ idealDef_72 p m κ S w) {I : aux_sym_87 fun _ : κ => m + 1} (hI : finsuppDef_3 p m I ≤ w) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (aux_iff_lem_1401.mp hP I (mem_support_iff.mpr h)) (not_lt.mpr hI)

lemma aux_lem_22638 {P : AuxStruct4 S fun _ : κ => m + 1} (hP : constantCoeff P = 0) :
    AuxNs4698 p m 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact aux_lt_lem_292 this

lemma aux_mem_lem_414 {P : AuxStruct4 S fun _ : κ => m + 1} (hP : constantCoeff P = 0) (w : ℕ) :
    P ^ (w + 1) ∈ idealDef_72 p m κ S w := by
  rw [aux_iff_lem_1401]
  intro a ha
  have := (aux_lem_22638 (p := p) (m := m) hP).pow (w + 1) a ha
  unfold finsuppDef_3
  omega

lemma coeff_eq_lem_144 {w : ℕ} {F : AuxStruct4 S fun _ : κ => m + 1} (hF : AuxNs4698 p m w F)
    (c : AuxStruct4 S fun _ : κ => m + 1) {I : aux_sym_87 fun _ : κ => m + 1} (hI : finsuppDef_3 p m I = w) :
    (c * F).coeff I = constantCoeff c * F.coeff I := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, I)]
  · simp [constantCoeff_eq]
  · rintro ⟨α, β⟩ hab aux_sym_8036
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hα : α ≠ 0 := by
      rintro rfl
      exact aux_sym_8036 (by simp at hab; simp [hab])
    have hβ : F.coeff β = 0 := by
      by_contra h
      have h1 := hF β (mem_support_iff.mpr h)
      have h2 := aux_lt_lem_292 (p := p) (m := m) hα
      have h3 : finsuppDef_3 p m I = finsuppDef_3 p m α + finsuppDef_3 p m β := by
        rw [← hab]; unfold finsuppDef_3; rw [map_add]
      unfold finsuppDef_3 at h1 h2 h3 hI
      omega
    rw [hβ, mul_zero]
  · intro h; exact absurd (by simp) h

end Weights

section Cancel
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ Ω : Type} [Field Ω]

lemma ideal_lem {w : ℕ} {b : AuxStruct4 Ω fun _ : κ => m + 1}
    (hb : constantCoeff b ≠ 0) : IsUnit (Ideal.Quotient.mk (idealDef_72 p m κ Ω w) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (idealDef_72 p m κ Ω w) (C (constantCoeff b))) :=
    (isUnit_iff_ne_zero.mpr hb).map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (idealDef_72 p m κ Ω w) (b - C (constantCoeff b))) :=
    ⟨w + 1, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact aux_mem_lem_414 (by simp) w⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

lemma coeff_eq_of_ideal_lem {w : ℕ} {F G a b : AuxStruct4 Ω fun _ : κ => m + 1} (hF : AuxNs4698 p m w F)
    (h : Ideal.Quotient.mk (idealDef_72 p m κ Ω w) (a * F) =
      Ideal.Quotient.mk (idealDef_72 p m κ Ω w) (b * G))
    (hb : constantCoeff b ≠ 0) {I : aux_sym_87 fun _ : κ => m + 1} (hI : finsuppDef_3 p m I = w) :
    constantCoeff a * F.coeff I = constantCoeff b * G.coeff I := by
  set mk := Ideal.Quotient.mk (idealDef_72 p m κ Ω w)
  obtain ⟨b', hb'⟩ : ∃ b', mk (b * b') = 1 := by
    obtain ⟨v, aux_sym_6589⟩ := (ideal_lem (p := p) (w := w) hb).exists_right_inv
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨b', by rw [map_mul, aux_sym_6589]⟩
  have hG : mk G = mk ((b' * a) * F) := by
    calc mk G = mk (b * b') * mk G := by rw [hb', one_mul]
    _ = mk b' * mk (b * G) := by simp only [map_mul]; ring
    _ = mk b' * mk (a * F) := by rw [h]
    _ = mk ((b' * a) * F) := by simp only [map_mul]; ring
  have hcoeff : G.coeff I = ((b' * a) * F).coeff I := by
    have h1 := coeff_eq_zero_lem_9 (Ideal.Quotient.eq.mp hG) (le_of_eq hI)
    rwa [coeff_sub, sub_eq_zero] at h1
  have hconst : constantCoeff b * constantCoeff b' = 1 := by
    have h1 : constantCoeff (b * b' - 1) = 0 := by
      rw [constantCoeff_eq]
      exact coeff_eq_zero_lem_9 (Ideal.Quotient.eq.mp (hb'.trans (map_one mk).symm))
        (by simp [finsuppDef_3])
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h1
    exact h1
  rw [hcoeff, coeff_eq_lem_144 hF _ hI, map_mul]
  linear_combination (-(constantCoeff a * F.coeff I)) * hconst

end Cancel

section Witt
variable {p : ℕ} [Fact p.Prime]

lemma aux_iff_lem_1945 {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    aux_sym_8528.wittCoeffDef_15 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this

omit [Fact p.Prime] in
lemma aux_eq_lem_8218 {K ι S : Type} [CommRing K] [CommRing S] [Algebra K S] {m : ℕ}
    {x x' : aux_sym_3628 p ι S} (h : ∀ l, aux_sym_8528.wittCoeffDef_15 (m + 1) (x l) (x' l)) (Q : AuxStruct4 K
        fun _ : ι => m + 1) :
    ev K (fun _ : ι => m + 1) x Q = ev K _ x' Q := by
  unfold ev
  exact congrArg (fun g => aeval g Q) (funext fun v => h v.1.1 v.1.2 v.2)

lemma aux_lem_7174 {K ι S S' : Type} [CommRing K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (x : aux_sym_3628 p ι S) (Q : AuxStruct4 K dep) :
    f (ev K dep x Q) = ev K dep (aux_sym_3628.map f.toRingHom x) Q := by
  unfold ev aux_sym_3628.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1

def aux_sym_5997 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S) (c : μ → S) :
    WittVector p (AuxStruct4 S fun _ : μ => m + 1) :=
  WittVector.map C a + ∑ k, WittVector.teichmuller p (C (c k)) * aux_sym_3790 p (fun _ : μ => m + 1) S k

def sumDef_137 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    AuxStruct4 S fun _ : μ => m + 1 :=
  ∑ k, C (c k) * X (σ := aux_sym_384 fun _ : μ => m + 1) ⟨(k, 0), Nat.succ_pos m⟩

lemma aux_eq_zero_lem_1541 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    constantCoeff (sumDef_137 m c) = 0 := by
  unfold sumDef_137
  rw [map_sum]
  exact Finset.sum_eq_zero fun k _ => by erw [map_mul, constantCoeff_X, mul_zero]

def finsetSumDef_139 (m w : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (t : S) (c : μ → S) :
    AuxStruct4 S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (w + 1), (-sumDef_137 m c) ^ i

lemma mvpoly_eq_of_ring_hom_lem_13 (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (c : μ → S) : MvPolynomial.map f (sumDef_137 m c) = sumDef_137 m (f ∘ c) := by
  simp only [sumDef_137, map_sum, map_mul, map_C, Function.comp_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (map_X f _)

lemma mvpoly_eq_of_ring_hom_lem_9 (m w : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (t : S) (c : μ → S) :
    MvPolynomial.map f (finsetSumDef_139 m w t c) = finsetSumDef_139 m w (f t) (f ∘ c) := by
  unfold finsetSumDef_139
  simp only [map_mul, map_C, map_sum, map_pow, map_neg, mvpoly_eq_of_ring_hom_lem_13]

variable (p) in
def wittCoeffOptionDef (m w : ℕ) {ι μ S : Type} [Fintype μ] [CommRing S] (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) (y : Option ι → μ → S) :
    aux_sym_3628 p (Option ι ⊕ ι) (AuxStruct4 S fun _ : μ => m + 1) :=
  Sum.elim (fun o => o.elim (aux_sym_5997 m u (y none))
      fun l => aux_sym_5997 m (u' l) fun a => (u' l).coeff 0 * y (some l) a)
    fun l => WittVector.teichmuller p (finsetSumDef_139 m w (t l) (y (some l)))

lemma witt_lem_55 {μ S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (dep : μ → ℕ)
    (k : μ) :
    WittVector.map (MvPolynomial.map f) (aux_sym_3790 p dep S k) = aux_sym_3790 p dep S' k := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs with h
  · exact map_X f _
  · exact map_zero _

lemma witt_mvpoly_eq_of_ring_hom_lem (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (a : WittVector p S) (c : μ → S) :
    WittVector.map (MvPolynomial.map f) (aux_sym_5997 m a c) = aux_sym_5997 m (WittVector.map f a) (f ∘ c) := by
  unfold aux_sym_5997
  simp only [map_add, map_sum, map_mul, WittVector.map_teichmuller, map_C, witt_lem_55, Function.comp]
  congr 1
  ext j
  simp [WittVector.map_coeff]

lemma witt_mvpoly_of_ring_hom_lem (m w : ℕ) {ι μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S)
    (y : Option ι → μ → S) :
    aux_sym_3628.map (MvPolynomial.map f) (wittCoeffOptionDef p m w u u' t y) =
      wittCoeffOptionDef p m w (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t)
        (fun o a => f (y o a)) := by
  funext z
  rcases z with (_ | l) | l
  · simp [aux_sym_3628.map, wittCoeffOptionDef, witt_mvpoly_eq_of_ring_hom_lem]; rfl
  · simp [aux_sym_3628.map, wittCoeffOptionDef, witt_mvpoly_eq_of_ring_hom_lem, WittVector.map_coeff, Function.comp_def]
  · change WittVector.map _ (WittVector.teichmuller p _) = WittVector.teichmuller p _
    rw [WittVector.map_teichmuller, mvpoly_eq_of_ring_hom_lem_9]
    rfl

lemma of_witt_lem_40 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] {a a' : WittVector p S}
    (h : aux_sym_8528.wittCoeffDef_15 (m + 1) a a') (c : μ → S) : aux_sym_8528.wittCoeffDef_15 (m + 1) (aux_sym_5997 m a c)
        (aux_sym_5997 m a' c) := by
  have hC : aux_sym_8528.wittCoeffDef_15 (m + 1) (WittVector.map (C : S →+* AuxStruct4 S fun _ : μ => m + 1) a)
      (WittVector.map C a') :=
    fun j hj => by simp [WittVector.map_coeff, h j hj]
  rw [aux_iff_lem_1945] at hC ⊢
  unfold aux_sym_5997
  rw [map_add, map_add, hC]

lemma eq_of_witt_coeff_lem_4 {K : Type} [CommRing K] (m w : ℕ) {ι μ S : Type} [Fintype μ]
    [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : aux_sym_8528.wittCoeffDef_15 (m + 1) u v)
    (hu' : ∀ l, aux_sym_8528.wittCoeffDef_15 (m + 1) (u' l) (v' l)) (h0 : ∀ l, (u' l).coeff 0 = (v' l).coeff 0)
        (t : ι → S)
    (y : Option ι → μ → S) (R : AuxStruct4 K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (wittCoeffOptionDef p m w u u' t y) R = ev K _ (wittCoeffOptionDef p m w v v' t y) R := by
  apply aux_eq_lem_8218
  rintro ((_ | l) | l)
  · exact of_witt_lem_40 m hu _
  · simp only [wittCoeffOptionDef, Sum.elim_inl, Option.elim, h0]
    exact of_witt_lem_40 m (hu' l) _
  · exact fun _ _ => rfl

lemma coeff_eq_of_witt_lem_18 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S)
    (c : μ → S) : (aux_sym_5997 m a c).coeff 0 = C (a.coeff 0) + sumDef_137 m c := by
  have h := congrArg (fun z => WittVector.constantCoeff z) (rfl : aux_sym_5997 m a c = aux_sym_5997 m a c)
  simp only [aux_sym_5997, ← WittVector.constantCoeff_apply, map_add, map_sum, map_mul] at h ⊢
  simp [WittVector.constantCoeff_apply, WittVector.map_coeff, aux_sym_3790, sumDef_137]

end Witt

end AuxNs5303

end aux_sym_4781.aux_sym_9190.AuxNs896
