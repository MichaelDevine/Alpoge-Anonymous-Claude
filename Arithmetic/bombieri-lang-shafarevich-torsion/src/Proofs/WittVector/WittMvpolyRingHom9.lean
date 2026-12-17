import Proofs.WittVector.WittMvpolyMatrix3
import Proofs.WittVector.WittDerivationMvpolyEq2

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.AuxNs391.AuxNs5303
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.aux_sym_10678.Core (AuxNs4661)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

namespace AuxNs3263

def finsuppDef_38 (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : aux_sym_87 dep) : ℕ :=
  Finsupp.weight (fun v : aux_sym_384 dep => p ^ v.1.2) a

def auxDef_11305 (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) :
    Set (AuxStruct4 K dep) :=
  {x | ∀ a ∈ x.support, (finsuppDef_38 p a : ℤ) ≤ γ}

lemma aux_mem_lem_1310 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x y : AuxStruct4 K dep} (hx : x ∈ auxDef_11305 p dep K γ) (hy : y ∈ auxDef_11305 p dep K δ) :
    x * y ∈ auxDef_11305 p dep K (γ + δ) := by
  classical
  intro a ha
  obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
  have e₁ := hx a₁ h₁
  have e₂ := hy a₂ h₂
  unfold finsuppDef_38 at e₁ e₂ ⊢
  rw [map_add, Nat.cast_add]
  omega

lemma aux_lem_27139 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : AuxStruct4 K dep} (hx : x ∈ auxDef_11305 p dep K γ) (h : γ ≤ δ) : x ∈ auxDef_11305 p dep K δ :=
  fun a ha => (hx a ha).trans h

lemma aux_mem_lem_1298 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : aux_sym_384 dep) :
    X v ∈ auxDef_11305 p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [finsuppDef_38, Finsupp.weight_apply, Finsupp.sum_single_index]

def auxDef_1737 (p m : ℕ) (ζ μ K : Type) [Field K] :
    aux_sym_6310.aux_sym_6440 (AuxStruct4 (AuxStruct4 K fun _ : ζ => m + 1) fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ b, P.coeff b ∈ auxDef_11305 p (fun _ : ζ => m + 1) K (γ + finsuppDef_38 p b)}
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
      simp [finsuppDef_38]
    · simp at ha
  mul := fun {x y P Q} hP hQ b a ha => by
    classical
    rw [coeff_mul] at ha
    obtain ⟨⟨b₁, b₂⟩, hb, ha'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    have h := aux_mem_lem_1310 (hP b₁) (hQ b₂) a ha'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have : finsuppDef_38 p b = finsuppDef_38 p b₁ + finsuppDef_38 p b₂ := by rw [← hb]; unfold finsuppDef_38; rw [map_add]
    rw [this, Nat.cast_add]
    linarith

lemma aux_mono_lem_158 (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (auxDef_1737 p m ζ μ K).F :=
  fun _ _ h _ hP b => aux_lem_27139 (hP b) (by linarith)

lemma aux_mem_lem_1676 {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ}
    {c : AuxStruct4 K fun _ : ζ => m + 1} (hc : c ∈ auxDef_11305 p _ K γ) :
    (C c : AuxStruct4 _ fun _ : μ => m + 1) ∈ (auxDef_1737 p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [finsuppDef_38] using hc a ha
  · simp at ha

lemma aux_mem_lem_343 {p m : ℕ} {ζ μ K : Type} [Field K] (v : aux_sym_384 fun _ : μ => m + 1) :
    (X v : AuxStruct4 (AuxStruct4 K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈
      (auxDef_1737 p m ζ μ K).F (-(p ^ v.1.2 : ℕ) : ℤ) := by
  classical
  intro b a ha
  rw [coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simp [finsuppDef_38, Finsupp.weight_apply, Finsupp.sum_single_index]
  · simp at ha

lemma aux_lem_25494 {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p m ζ μ K) (-1) m (aux_sym_3790 p (fun _ : μ => m + 1) (AuxStruct4 K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [aux_sym_3790, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := aux_mem_lem_343 (p := p) (ζ := ζ) (K := K)
    (⟨(k, j), Nat.lt_succ_of_le hj⟩ : aux_sym_384 fun _ : μ => m + 1)
  simpa using this

lemma aux_mem_lem_2561 {S : Type} [CommRing S] (Φ : aux_sym_6310.aux_sym_6440 S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx

lemma prod_mem_of_finset_lem_19 {S α : Type} [CommRing S] (Φ : aux_sym_6310.aux_sym_6440 S) (s : Finset α) (f : α → S)
    (h : ∀ i ∈ s, f i ∈ Φ.F 0) : ∏ i ∈ s, f i ∈ Φ.F 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simpa using Φ.mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma coeff_mem_lem_38 {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (aux_sym_3790 p (fun _ : ζ => m + 1) K v).coeff j ∈ auxDef_11305 p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := aux_mem_lem_1298 (p := p) (K := K) (dep := fun _ : ζ => m + 1)
    ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [aux_sym_3790, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h

lemma aux_eq_lem_10467 {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : aux_sym_87 fun _ : ζ => m + 1) :
    aux_sym_377 p 1 a * (p : ℝ) ^ m = finsuppDef_38 p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, finsuppDef_38, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [aux_sym_3308, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

lemma finsupp_eq_lem_85 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : aux_sym_87 dep) :
    Finsupp.weight (fun v : aux_sym_384 dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (finsuppDef_38 p a : ℤ) := by
  simp only [finsuppDef_38, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]

def auxDef_1191 (m : ℕ) {μ : Type} (o : μ) : aux_sym_384 fun _ : μ => m + 1 := ⟨(o, 0), Nat.succ_pos m⟩

def auxDef_3106 (m : ℕ) {μ S : Type} [CommRing S] (o : μ) : AuxStruct4 S fun _ : μ => m + 1 :=
  X (auxDef_1191 m o)

lemma coeff_lem_32 {p m : ℕ} {μ S : Type} [CommRing S] (o : μ) :
    (aux_sym_3790 p (fun _ : μ => m + 1) S o).coeff 0 = auxDef_3106 m o := by
  simp [aux_sym_3790, WittVector.coeff_mk, auxDef_3106, auxDef_1191]

def finsetSumDef_21 (m b : ℕ) {μ S : Type} [CommRing S] (t : S) (o : μ) :
    AuxStruct4 S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (b + 1), (-auxDef_3106 m o) ^ i

def wittPrimeOptionDef_3 (p : ℕ) [Fact p.Prime] (m b δ : ℕ) {ι S : Type} [CommRing S]
    (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S) :
    aux_sym_3628 p (Option ι ⊕ ι) (AuxStruct4 S fun _ : Option ι => m + 1) :=
  Sum.elim (fun o => o.elim
      (WittVector.map C u + (δ : WittVector p _) * aux_sym_3790 p (fun _ : Option ι => m + 1) S none)
      fun l => WittVector.map C (u' l) * (1 + aux_sym_3790 p (fun _ : Option ι => m + 1) S (some l)))
    fun l => WittVector.teichmuller p (finsetSumDef_21 m b (t l) (some l))

lemma witt_eq_of_prime_lem {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {δ : ℕ}
    (hδ : δ = 0 ∨ δ = 1) : ((δ : ℕ) : WittVector p A) = WittVector.teichmuller p (δ : A) := by
  rcases hδ with rfl | rfl
  · simp
  · simp

lemma witt_mvpoly_of_ring_hom_lem_2 (p : ℕ) [Fact p.Prime] (m b δ : ℕ) {ι S S' : Type} [CommRing S]
    [CommRing S'] (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S) :
    aux_sym_3628.map (MvPolynomial.map f) (wittPrimeOptionDef_3 p m b δ u u' t) =
      wittPrimeOptionDef_3 p m b δ (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t) := by
  have hC : ∀ a : WittVector p S, WittVector.map (MvPolynomial.map f)
      (WittVector.map (C : S →+* AuxStruct4 S fun _ : Option ι => m + 1) a) =
        WittVector.map C (WittVector.map f a) := fun a => by
    ext j; simp [WittVector.map_coeff]
  funext z
  rcases z with (_ | l) | l
  · simp only [aux_sym_3628.map, wittPrimeOptionDef_3, Sum.elim_inl, Option.elim, map_add, map_mul, map_natCast, hC,
      witt_lem_55]
  · simp only [aux_sym_3628.map, wittPrimeOptionDef_3, Sum.elim_inl, Option.elim, map_add, map_mul, map_one, hC,
      witt_lem_55]
  · simp only [aux_sym_3628.map, wittPrimeOptionDef_3, Sum.elim_inr, WittVector.map_teichmuller, finsetSumDef_21,
      auxDef_3106, map_mul, map_C, map_sum, map_pow, map_neg, Function.comp_apply]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [MvPolynomial.map_X]

lemma eq_of_witt_prime_lem_3 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (m b δ : ℕ)
    {ι S : Type} [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : AuxNs4661 (m + 1) u v) (hu' : ∀ l, AuxNs4661 (m + 1) (u' l) (v' l)) (t : ι → S)
    (R : AuxStruct4 K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (wittPrimeOptionDef_3 p m b δ u u' t) R = ev K _ (wittPrimeOptionDef_3 p m b δ v v' t) R := by
  have hC : ∀ {a a' : WittVector p S}, AuxNs4661 (m + 1) a a' →
      WittVector.truncate (m + 1) (WittVector.map (C : S →+* AuxStruct4 S fun _ : Option ι => m + 1) a) =
        WittVector.truncate (m + 1) (WittVector.map C a') := fun {a a'} h => by
    rw [← aux_iff_lem_1945]
    intro j hj
    simp [WittVector.map_coeff, h j hj]
  apply AuxNs5303.aux_eq_lem_8218
  rintro ((_ | l) | l)
  · rw [aux_iff_lem_1945]
    simp only [wittPrimeOptionDef_3, Sum.elim_inl, Option.elim, map_add, map_mul, hC hu]
  · rw [aux_iff_lem_1945]
    simp only [wittPrimeOptionDef_3, Sum.elim_inl, Option.elim, map_add, map_mul, hC (hu' l)]
  · exact fun _ _ => rfl

lemma aux_mem_lem_2265 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (c : K) {γ : ℤ}
    (hγ : 0 ≤ γ) : (C c : AuxStruct4 K dep) ∈ auxDef_11305 p dep K γ := by
  classical
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · subst h; simpa [finsuppDef_38] using hγ
  · exact absurd rfl ha

lemma witt_of_prime_coeff_lem {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K]
    (a : WittVector p (AuxStruct4 K fun _ : ζ => m + 1)) (γ : ℕ)
    (ha : ∀ j ≤ m, a.coeff j ∈ auxDef_11305 p (fun _ : ζ => m + 1) K (γ * p ^ j : ℕ)) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p m ζ μ K) γ m (WittVector.map C a) := by
  intro j hj
  rw [WittVector.map_coeff]
  have := aux_mem_lem_1676 (μ := μ) (ha j hj)
  simpa using this

lemma aux_mem_lem_2641 {p m : ℕ} {ζ μ K : Type} [Field K] (o : μ) :
    (auxDef_3106 m o : AuxStruct4 (AuxStruct4 K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈ (auxDef_1737 p m ζ μ K).F 0 :=
  aux_mono_lem_158 p m ζ μ K (by norm_num) (aux_mem_lem_343 (p := p) (ζ := ζ) (K := K)
    (⟨(o, 0), Nat.succ_pos m⟩ : aux_sym_384 fun _ : μ => m + 1))

def wittPrimeOptionDef_6 (p : ℕ) [Fact p.Prime] (m b δ D : ℕ) {K ι S : Type} [Field K] [CommRing S]
    [Algebra K S] [Fintype ι] (R : AuxStruct4 K fun _ : Option ι ⊕ ι => m + 1) (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) : AuxStruct4 S fun _ : Option ι => m + 1 :=
  (∏ l, (1 + auxDef_3106 m (some l)) ^ (D * p ^ m)) * ev K _ (wittPrimeOptionDef_3 p m b δ u u' t) R

def optionDef_128 (p : ℕ) (m : ℕ) (K ι κ : Type) [CommRing K] :
    aux_sym_3628 p ((Option ι ⊕ ι) ⊕ Option ι × κ) (AuxStruct4 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) :=
  aux_sym_3790 p _ K

lemma coeff_option_mem_of_prime_lem {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι κ : Type} [Field K]
    [Fintype ι] (b δ D k θ : ℕ) (hδ : δ = 0 ∨ δ = 1)
    (R : AuxStruct4 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ submoduleDef_45 p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (J : aux_sym_87 fun _ : Option ι => m + 1)
    (aux_sym_5952 : finsuppDef_38 p J < (θ + 1) * p ^ m) :
    (wittPrimeOptionDef_6 p m b δ D R (optionDef_128 p m K ι κ (.inl (.inl none)))
      (fun l => optionDef_128 p m K ι κ (.inl (.inl (some l))))
      (fun l => (optionDef_128 p m K ι κ (.inl (.inr l))).coeff 0)).coeff J ∈
      submoduleDef_45 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) K 1 (k + θ + 1 : ℕ) := by
  set ζ := (Option ι ⊕ ι) ⊕ Option ι × κ
  set univ := optionDef_128 p m K ι κ with huniv
  have hΦ := aux_mono_lem_158 p m ζ (Option ι) K
  set Φ := auxDef_1737 p m ζ (Option ι) K with h_step_8332
  have hu1 : ∀ v : ζ, aux_sym_6310.aux_sym_3264 Φ 1 m (WittVector.map C (univ v)) := fun v =>
    witt_of_prime_coeff_lem _ 1 fun j hj => by
      have := coeff_mem_lem_38 (p := p) (K := K) v j hj
      simp only [one_mul]
      exact this
  have hu2 : ∀ v : ζ, aux_sym_6310.aux_sym_3264 Φ 2 m (WittVector.map C (univ v)) := fun v =>
    witt_of_prime_coeff_lem _ 2 fun j hj => aux_lem_27139 (p := p) (x := (univ v).coeff j)
      (coeff_mem_lem_38 (p := p) (K := K) v j hj) (by
      push_cast
      have : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      linarith)
  have hargs : ∀ z, aux_sym_6310.aux_sym_3264 Φ 1 m (wittPrimeOptionDef_3 p m b δ (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · simp only [wittPrimeOptionDef_3, Sum.elim_inl, Option.elim]
      refine (hu1 _).add ?_
      rw [witt_eq_of_prime_lem hδ, ← map_natCast (C : AuxStruct4 K (fun _ : ζ => m + 1) →+* _)]
      have hc : ((δ : AuxStruct4 K fun _ : ζ => m + 1)) ∈ auxDef_11305 p (fun _ : ζ => m + 1) K 2 := by
        rw [← map_natCast (C : K →+* AuxStruct4 K fun _ : ζ => m + 1)]
        exact aux_mem_lem_2265 _ (by norm_num)
      have h := (aux_sym_6310.aux_sym_3264.aux_sym_8355 (m := m) (p := p) (aux_mem_lem_1676 (μ := Option ι) hc)).mul
        (aux_lem_25494 (p := p) (ζ := ζ) (K := K) (none : Option ι))
      norm_num at h
      exact h
    · simp only [wittPrimeOptionDef_3, Sum.elim_inl, Option.elim, mul_add, mul_one]
      have h := (hu2 (.inl (.inl (some l)))).mul
        (aux_lem_25494 (p := p) (ζ := ζ) (K := K) (some l : Option ι))
      norm_num at h
      exact (hu1 _).add h
    · simp only [wittPrimeOptionDef_3, Sum.elim_inr]
      refine aux_sym_6310.aux_sym_3264.aux_sym_8355 ?_
      have aux_sym_9449 : (univ (.inl (.inr l))).coeff 0 ∈ auxDef_11305 p (fun _ : ζ => m + 1) K 1 := by
        have := coeff_mem_lem_38 (p := p) (K := K) (m := m) (Sum.inl (Sum.inr l) : ζ) 0
          (Nat.zero_le m)
        simp only [pow_zero, Nat.cast_one] at this
        exact this
      have ht : C ((univ (.inl (.inr l))).coeff 0) ∈ Φ.F 1 := aux_mem_lem_1676 aux_sym_9449
      have hs : ∑ i ∈ Finset.range (b + 1), (-auxDef_3106 m (some l)) ^ i ∈ Φ.F 0 :=
        AddSubgroup.sum_mem _ fun i _ => aux_mem_lem_2561 _ (AddSubgroup.neg_mem _ (aux_mem_lem_2641 _)) i
      simpa [finsetSumDef_21] using Φ.mul ht hs
  have hG : ev K _ (wittPrimeOptionDef_3 p m b δ (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)) R ∈
        Φ.F ((k * p ^ m : ℕ) : ℤ) := by
    refine aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_alg_hom_lem Φ hΦ ?_ (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) _ _ R ?_ ?_
    · intro c
      classical
      rw [MvPolynomial.algebraMap_apply]
      refine aux_mem_lem_1676 (γ := 0) ?_
      intro a ha
      rw [MvPolynomial.algebraMap_apply, mem_support_iff, coeff_C] at ha
      split_ifs at ha with h
      · subst h; simp [finsuppDef_38]
      · exact absurd rfl ha
    · intro v _
      have := hargs v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      simpa using this
    · intro a ha
      rw [finsupp_eq_lem_85]
      have h1 := hR ha
      simp only [Set.mem_ofPred_eq] at h1
      have h2 := aux_eq_lem_10467 (p := p) a
      have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := by
        have := (Fact.out : p.Prime).pos; positivity
      have : (finsuppDef_38 p a : ℝ) ≤ k * (p : ℝ) ^ m := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 aux_sym_6094.le
      exact_mod_cast this
  have hP0 : ∏ l, (1 + auxDef_3106 m (some l)) ^ (D * p ^ m) ∈ Φ.F 0 :=
    prod_mem_of_finset_lem_19 _ _ _ fun l _ => aux_mem_lem_2561 _ ((Φ.F 0).add_mem (by simpa using Φ.one)
      (aux_mem_lem_2641 _)) _
  have hP := Φ.mul hP0 hG
  rw [zero_add] at hP
  rw [submoduleDef_45, mem_restrictSupport_iff]
  intro a ha
  have h1 := hP J a ha
  have h2 := aux_eq_lem_10467 (p := p) a
  have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change aux_sym_377 p 1 a ≤ ((k + θ + 1 : ℕ) : ℝ)
  have h_step_48525 : (finsuppDef_38 p a : ℝ) ≤ k * (p : ℝ) ^ m + finsuppDef_38 p J := by exact_mod_cast h1
  have hJ' : (finsuppDef_38 p J : ℝ) ≤ (θ + 1) * (p : ℝ) ^ m := by exact_mod_cast aux_sym_5952.le
  have : aux_sym_377 p 1 a * (p : ℝ) ^ m ≤ ((k + θ + 1 : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this aux_sym_6094



lemma aux_le_lem_4006 {p : ℕ} {m Γ : ℕ} {μ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (J : aux_sym_87 fun _ : μ => m + 1) : finsuppDef_38 p J ≤ index p m Γ J := by
  unfold finsuppDef_38 index
  simp only [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul]
  have aux_sym_6589 := v.2
  refine Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ?_)
  simp at aux_sym_6589; omega

lemma finsupp_eq_of_option_lem_4 {p : ℕ} {m Γ : ℕ} {ι : Type} (J : aux_sym_87 fun _ : Option ι => m + 1)
    (n : ℕ) : index p m Γ (J + Finsupp.single (auxDef_1191 m none) n) = index p m Γ J + n * Γ := by
  unfold index
  rw [map_add]
  erw [Finsupp.weight_single]
  simp [auxDef_1191, mul_comm]

lemma mem_of_witt_prime_lem_2 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K]
    [CharP K p] [CommRing S] [Algebra K S] (n : ℕ) (w : η → WittVector p S) {a : S} {d : ℝ}
    (ha : a ∈ submoduleDef_114 p K n w d) (e : ℕ) : a ^ e ∈ submoduleDef_114 p K n w (e * d) := by
  obtain ⟨_, h1, hmul, -⟩ := aux_sym_9614 p K n η S w
  induction e with
  | zero => simpa using h1
  | succ e ih =>
    rw [pow_succ]
    have := hmul _ _ _ _ ih ha
    convert this using 2
    push_cast; ring

lemma mem_of_witt_prime_lem_5 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (m : ℕ) (w : η → WittVector p S) (z : ℤ) :
    (z : S) ∈ submoduleDef_114 p K (m + 1) w 0 := by
  obtain ⟨-, -, -, -, hint, -⟩ := aux_sym_9614 p K (m + 1) η S w
  have := hint z 0 (Nat.succ_pos m)
  rw [← WittVector.constantCoeff_apply, map_intCast] at this
  simpa using this

lemma coeff_mem_of_witt_prime_lem_2 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (m c : ℕ) (w : η → WittVector p S)
    {a : WittVector p S} (ha : AuxNs1362 p K (m + 1) w c a) :
    a.coeff 0 ^ p ^ m ∈ submoduleDef_114 p K (m + 1) w c := by
  have h := mem_of_witt_prime_lem_2 aux_sym_9614 (m + 1) w (ha 0 (Nat.succ_pos m)) (p ^ m)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h using 2
  push_cast
  field_simp
  ring

end AuxNs3263

end aux_sym_5167.AuxNs1036
