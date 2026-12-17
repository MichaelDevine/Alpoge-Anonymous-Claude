module
public import Proofs.WittVector.WittMvpolyMatrix23
public import Proofs.WittVector.WittDerivationMvpolyEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_5167.aux_sym_10678.Core (AuxNs4661)
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.V.AuxNs391.AuxNs5303

private lemma coeff_prod_of_witt_lem (hL : sumDef_148) (hI : primeDef_129) {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K ι μ : Type} [Field K] [CharP K p] [Fintype ι] [Fintype μ] (Q : AuxNs536 K (m + 1) ι) (D : ℕ)
    (e : ι → ℤ) (ε N : ℕ) (R : AuxStruct4 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : aux_sym_3628 p ι A) (u : WittVector p A) (t : ι →
        A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) → (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^
          ε) →
      (∀ l, AuxNs4661 (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
            R)
    (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : aux_sym_3628 p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (I : aux_sym_87 fun _ : μ => m + 1)
    (hx : ∀ l, (x l).coeff 0 ≠ 0) (hu : u.coeff 0 ≠ 0) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hy : ε ≠ 0 → ∀ a, y none a = 0)
    (hA : AuxNs4698 p m (finsuppDef_3 p m I) (shift p m x Q)) :
    u.coeff 0 ^ (N * p ^ m) * (aux_sym_378 p m (fun l a => (x l).coeff 0 *
        (y (some l) a + e l * y none a / u.coeff 0)) (aux_decl_365 p m (finsuppDef_3 p m I) (shift p m x
            Q))).coeff I =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        (ev K _ (wittCoeffOptionDef p m (finsuppDef_3 p m I) u u' (fun l => (t l).coeff 0) y) R).coeff I := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set w := finsuppDef_3 p m I with hw
  obtain ⟨x', aux_sym_8385, hx0, hrel⟩ := witt_ideal_eq_of_prime_lem (m := m) hL e x u' u y w hu hxu
  obtain ⟨h_step_51502, aux_sym_11019⟩ := hI p m K Ω ι μ Q x _ x' w hA aux_sym_8385
  set mk := Ideal.Quotient.mk (idealDef_72 p m μ Ω w) with aux_sym_1068
  set U := aux_sym_5997 m u (y none) with hU
  set U' : aux_sym_3628 p ι (AuxStruct4 Ω fun _ : μ => m + 1) := fun l => aux_sym_5997 m (u' l) fun a => (u' l).coeff 0 * y
      (some l) a
    with hU'
  set T : ι → AuxStruct4 Ω fun _ : μ => m + 1 := fun l => finsetSumDef_139 m w ((t l).coeff 0) (y (some l)) with hT
  have h_step_23455 : U.coeff 0 = C (u.coeff 0) + sumDef_137 m (y none) := coeff_eq_of_witt_lem_18 m u _
  have hcU : constantCoeff (U.coeff 0) = u.coeff 0 := by
    rw [h_step_23455, map_add, aux_eq_zero_lem_1541, constantCoeff_C, add_zero]
  have h_step_32766 : (Ideal.Quotient.mkₐ K (idealDef_72 p m μ Ω w)).toRingHom = mk := RingHom.ext fun _ =>
      rfl
  have key := hR ((AuxStruct4 Ω fun _ : μ => m + 1) ⧸ idealDef_72 p m μ Ω w) (aux_sym_3628.map mk x') (aux_sym_3628.map mk U')
    (WittVector.map mk U) (fun l => mk (T l))
    (fun l => by
      rw [aux_sym_3628.map, WittVector.map_coeff]
      exact ideal_lem (by rw [hx0]; exact hx l))
    (by
      rw [WittVector.map_coeff]
      exact ideal_lem (by rw [hcU]; exact hu))
    (fun l => by
      have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
        have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
        simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
        exact this
      have h_step_529 : (U' l).coeff 0 = C ((u' l).coeff 0) * (1 + sumDef_137 m (y (some l))) := by
        rw [hU', coeff_eq_of_witt_lem_18, aux_eq_lem_1491]; ring
      rw [aux_sym_3628.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow, h_step_529, hT]
      simp only [finsetSumDef_139]
      have hg : C ((t l).coeff 0) * (∑ i ∈ Finset.range (w + 1), (-sumDef_137 m (y (some l))) ^ i) *
          (C ((u' l).coeff 0) * (1 + sumDef_137 m (y (some l)))) =
          C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) * (-sumDef_137 m (y (some l))) ^ (w + 1) := by
        rw [← h0, map_mul]
        have := mul_neg_geom_sum (-sumDef_137 m (y (some l))) (w + 1)
        rw [sub_neg_eq_add] at this
        linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
      rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr
        (aux_mem_lem_414 (by rw [map_neg, aux_eq_zero_lem_1541, neg_zero]) w), mul_zero,
            sub_zero]
      rcases eq_or_ne ε 0 with h | h
      · simp [h]
      · rw [h_step_23455, show y none = fun _ => 0 from funext (hy h)]
        simp [sumDef_137, map_pow])
    (fun l => by
      have := hrel l
      simpa only [map_mul, map_pow, aux_sym_3628.map] using this)
  have hL' : mk (U.coeff 0 ^ (N * p ^ m) * ev K _ x' Q) =
      mk ((∏ l, (x' l).coeff 0) ^ (D * p ^ m) * ev K _ (wittCoeffOptionDef p m w u u' (fun l => (t l).coeff
          0) y) R) := by
    have e1 : ev K _ (aux_sym_3628.map mk x') Q = mk (ev K _ x' Q) := by
      rw [← h_step_32766, ← aux_lem_7174]; rfl
    have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk U) (aux_sym_3628.map mk U'))
        fun l => WittVector.teichmuller p (mk (T l))) R =
        mk (ev K _ (wittCoeffOptionDef p m w u u' (fun l => (t l).coeff 0) y) R) := by
      refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R) (funext fun z
          => ?_))
        (aux_lem_7174 (Ideal.Quotient.mkₐ K (idealDef_72 p m μ Ω w)) _ R).symm
      rw [h_step_32766]
      rcases z with (_ | l) | l
      · rfl
      · rfl
      · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
        rw [WittVector.map_teichmuller]
    rw [e1, e2] at key
    simpa only [map_mul, map_pow, map_prod, aux_sym_3628.map, WittVector.map_coeff] using key
  have hb : constantCoeff ((∏ l, (x' l).coeff 0) ^ (D * p ^ m)) ≠ 0 := by
    rw [map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun l _ => by rw [hx0]; exact hx l)
  have hc := coeff_eq_of_ideal_lem h_step_51502 hL' hb rfl
  rw [map_pow, hcU, map_pow, map_prod] at hc
  simp only [hx0] at hc
  rw [← hc, ← aux_sym_11019]
  simp only [aux_decl_365, coeff_weightedHomogeneousComponent]
  split_ifs with h
  · rfl
  · exact (h rfl).elim

private def finsuppDef_38 (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : aux_sym_87 dep) : ℕ :=
  Finsupp.weight (fun v : aux_sym_384 dep => p ^ v.1.2) a

private def auxDef_11305 (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) : Set (AuxStruct4 K dep)
    :=
  {x | ∀ a ∈ x.support, (finsuppDef_38 p a : ℤ) ≤ γ}

private lemma aux_mem_lem_1310 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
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

private lemma aux_lem_27139 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : AuxStruct4 K dep} (hx : x ∈ auxDef_11305 p dep K γ) (h : γ ≤ δ) : x ∈ auxDef_11305 p dep K δ :=
  fun a ha => (hx a ha).trans h

private lemma aux_mem_lem_1298 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : aux_sym_384 dep) :
    X v ∈ auxDef_11305 p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [finsuppDef_38, Finsupp.weight_apply, Finsupp.sum_single_index]

private def auxDef_1737 (p m : ℕ) (ζ μ K : Type) [Field K] :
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

private lemma aux_mono_lem_158 (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (auxDef_1737 p m ζ μ K).F :=
  fun _ _ h _ hP b => aux_lem_27139 (hP b) (by linarith)

private lemma aux_mem_lem_1676 {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ} {c : AuxStruct4 K fun _ : ζ => m + 1}
    (hc : c ∈ auxDef_11305 p _ K γ) : (C c : AuxStruct4 _ fun _ : μ => m + 1) ∈ (auxDef_1737 p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [finsuppDef_38] using hc a ha
  · simp at ha

private lemma aux_mem_lem_343 {p m : ℕ} {ζ μ K : Type} [Field K] (v : aux_sym_384 fun _ : μ => m + 1) :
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

private lemma sum_mem_of_witt_prime_lem {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} {γ : ℤ} {m : ℕ}
    {α : Type} (s : Finset α) (f : α → WittVector p S) (h : ∀ i ∈ s, aux_sym_6310.aux_sym_3264 Φ γ m (f i)) :
    aux_sym_6310.aux_sym_3264 Φ γ m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _; simp [(Φ.F _).zero_mem]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun i hi' => h i (Finset.mem_insert_of_mem
        hi'))

private lemma aux_lem_25494 {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p m ζ μ K) (-1) m (aux_sym_3790 p (fun _ : μ => m + 1) (AuxStruct4 K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [aux_sym_3790, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := aux_mem_lem_343 (p := p) (ζ := ζ) (K := K) (⟨(k, j), Nat.lt_succ_of_le hj⟩ : aux_sym_384 fun _ : μ
      => m + 1)
  simpa using this

private lemma of_witt_prime_lem_6 {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    (a : WittVector p (AuxStruct4 K fun _ : ζ => m + 1)) (c : μ → AuxStruct4 K fun _ : ζ => m + 1)
    (ha : ∀ j ≤ m, a.coeff j ∈ auxDef_11305 p _ K (p ^ j : ℕ)) (hc : ∀ k, c k ∈ auxDef_11305 p _ K 2) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p m ζ μ K) 1 m (aux_sym_5997 m a c) := by
  unfold aux_sym_5997
  refine aux_sym_6310.aux_sym_3264.add ?_ (sum_mem_of_witt_prime_lem _ _ fun k _ => ?_)
  · intro j hj
    rw [WittVector.map_coeff]
    have := aux_mem_lem_1676 (μ := μ) (ha j hj)
    simpa using this
  · have h := (aux_sym_6310.aux_sym_3264.aux_sym_8355 (m := m) (p := p) (aux_mem_lem_1676 (μ := μ) (hc k))).mul (aux_lem_25494 (p :=
      p) (ζ := ζ) (K := K) k)
    norm_num at h
    exact h

private lemma aux_mem_lem_2561 {S : Type} [CommRing S] (Φ : aux_sym_6310.aux_sym_6440 S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx

private lemma aux_mem_lem_2150 {p m w : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    {t : AuxStruct4 K fun _ : ζ => m + 1} {c : μ → AuxStruct4 K fun _ : ζ => m + 1} (ht : t ∈ auxDef_11305 p _ K 1)
    (hc : ∀ k, c k ∈ auxDef_11305 p _ K 1) : finsetSumDef_139 m w t c ∈ (auxDef_1737 p m ζ μ K).F 1 := by
  unfold finsetSumDef_139
  have hL : sumDef_137 m c ∈ (auxDef_1737 p m ζ μ K).F 0 := by
    unfold sumDef_137
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    have := (auxDef_1737 p m ζ μ K).mul (aux_mem_lem_1676 (μ := μ) (hc k))
      (aux_mem_lem_343 (p := p) (ζ := ζ) (K := K) (⟨(k, 0), Nat.succ_pos m⟩ : aux_sym_384 fun _ : μ => m + 1))
    simpa using this
  have hs : ∑ i ∈ Finset.range (w + 1), (-sumDef_137 m c) ^ i ∈ (auxDef_1737 p m ζ μ K).F 0 :=
    AddSubgroup.sum_mem _ fun i _ => aux_mem_lem_2561 _ (AddSubgroup.neg_mem _ hL) i
  simpa using (auxDef_1737 p m ζ μ K).mul (aux_mem_lem_1676 (μ := μ) ht) hs

private lemma coeff_mem_lem_38 {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (aux_sym_3790 p (fun _ : ζ => m + 1) K v).coeff j ∈ auxDef_11305 p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := aux_mem_lem_1298 (p := p) (K := K) (dep := fun _ : ζ => m + 1) ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [aux_sym_3790, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h

private lemma coeff_mem_lem_56 {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) :
    (aux_sym_3790 p (fun _ : ζ => m + 1) K v).coeff 0 ∈ auxDef_11305 p (fun _ : ζ => m + 1) K 1 := by
  simpa using coeff_mem_lem_38 (p := p) (K := K) v 0 (Nat.zero_le m)

private lemma aux_eq_lem_10467 {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : aux_sym_87 fun _ : ζ => m + 1) :
    aux_sym_377 p 1 a * (p : ℝ) ^ m = finsuppDef_38 p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, finsuppDef_38, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [aux_sym_3308, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma finsupp_eq_lem_85 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : aux_sym_87 dep) :
    Finsupp.weight (fun v : aux_sym_384 dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (finsuppDef_38 p a : ℤ) := by
  simp only [finsuppDef_38, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]

private lemma of_prime_option_lem {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι μ : Type} [Field K]
    [Fintype μ] (k θ : ℕ) (R : AuxStruct4 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ submoduleDef_45 p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (I : aux_sym_87 fun _ : μ => m + 1)
    (hI : aux_sym_377 p 1 I ≤ θ) :
    let univ := aux_sym_3790 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K
    (ev K _ (wittCoeffOptionDef p m (finsuppDef_3 p m I) (univ (.inl (.inl none))) (fun l => univ (.inl (.inl
        (some l))))
      (fun l => (univ (.inl (.inr l))).coeff 0) (fun o a => (univ (.inr (o, a))).coeff 0)) R).coeff
          I ∈
      submoduleDef_45 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ) := by
  intro univ
  have hΦ := aux_mono_lem_158 p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K
  set Φ := auxDef_1737 p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K with h_step_8332
  have hargs : ∀ z, aux_sym_6310.aux_sym_3264 Φ 1 m (wittCoeffOptionDef p m (finsuppDef_3 p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · exact of_witt_prime_lem_6 _ _ (fun j hj => coeff_mem_lem_38 _ j hj)
        (fun k => aux_lem_27139 (coeff_mem_lem_56 _) (by norm_num))
    · have hc : ∀ b, (univ (.inl (.inl (some l)))).coeff 0 * (univ (.inr (some l, b))).coeff 0 ∈
          auxDef_11305 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 2 := fun b => by
        have h := aux_mem_lem_1310
          (coeff_mem_lem_56 (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inl (.inl (some l))))
          (coeff_mem_lem_56 (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inr (some l, b)))
        norm_num at h
        exact h
      exact of_witt_prime_lem_6 _ _ (fun j hj => coeff_mem_lem_38 _ j hj) hc
    · exact aux_sym_6310.aux_sym_3264.aux_sym_8355 (aux_mem_lem_2150 (coeff_mem_lem_56 _) fun k => coeff_mem_lem_56 _)
  have hG : ev K _ (wittCoeffOptionDef p m (finsuppDef_3 p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0)) R ∈ Φ.F ((k * p ^ m : ℕ) : ℤ) := by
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
  rw [submoduleDef_45, mem_restrictSupport_iff]
  intro a ha
  have h1 := hG I a ha
  have h2 := aux_eq_lem_10467 (p := p) a
  have h3 := aux_eq_lem_10467 (p := p) I
  have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change aux_sym_377 p 1 a ≤ ((k + θ : ℕ) : ℝ)
  have h_step_48525 : (finsuppDef_38 p a : ℝ) ≤ k * (p : ℝ) ^ m + finsuppDef_38 p I := by exact_mod_cast h1
  have h4 : aux_sym_377 p 1 I * (p : ℝ) ^ m ≤ θ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right hI aux_sym_6094.le
  have : aux_sym_377 p 1 a * (p : ℝ) ^ m ≤ ((k + θ : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this aux_sym_6094

theorem aux_lem_32234 : auxDef_9636 := by
  intro hL hI p _ m K ι μ _ _ _ _ Q D k θ e ε N I hT hθ
  obtain ⟨R, h_step_52766, hR⟩ := hT
  refine ⟨_, of_prime_option_lem k θ R h_step_52766 I hθ, ?_⟩
  intro Ω _ _ x u' t u y w hx hu ht hxu hy hA hw
  have hww : w = finsuppDef_3 p m I := hw.symm
  subst hww
  rw [coeff_prod_of_witt_lem hL hI Q D e ε N R hR Ω x u' t u (fun o a => (y (o, a)).coeff 0) I hx hu ht hxu
    (fun h a => by simp [hy h a]) hA]
  congr 1
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1)
    (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) with hφ
  have hφc : ∀ P : AuxStruct4 (AuxStruct4 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) fun _ : μ => m + 1,
      φ (P.coeff I) = (MvPolynomial.mapAlgHom φ P).coeff I := fun P => by
    rw [MvPolynomial.mapAlgHom_apply, coeff_map]; rfl
  have aux_sym_5060 : (MvPolynomial.mapAlgHom (σ := aux_sym_384 fun _ : μ => m + 1) φ).toRingHom =
      MvPolynomial.map (φ : _ →+* Ω) := RingHom.ext fun P => by simp
  rw [hφc, aux_lem_7174 (MvPolynomial.mapAlgHom φ), aux_sym_5060, witt_mvpoly_of_ring_hom_lem]
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × μ, ∀ j (hj : j < m + 1),
      φ (X (σ := aux_sym_384 fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) ⟨(v, j), hj⟩) =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, AuxNs4661 (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v)
      (WittVector.map (φ : _ →+* Ω) (aux_sym_3790 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v))
          := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [aux_sym_3790, WittVector.coeff_mk, dite_eq_left hj]
    exact (hX v j hj).symm
  have h0 : ∀ v, (WittVector.map (φ : _ →+* Ω)
      (aux_sym_3790 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v)).coeff 0 =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff 0 :=
    fun v => ((hE v) 0 (Nat.succ_pos m)).symm
  have hc := eq_of_witt_coeff_lem_4 (K := K) m (finsuppDef_3 p m I) (hE (.inl (.inl none)))
    (fun l => hE (.inl (.inl (some l)))) (fun l => (h0 (.inl (.inl (some l)))).symm)
    (fun l => (t l).coeff 0) (fun o a => (y (o, a)).coeff 0) R
  refine Eq.trans (congrArg (fun P => P.coeff I) hc) ?_
  have aux_sym_9449 : (fun l => (t l).coeff 0) = (φ : _ →+* Ω) ∘ fun l =>
      (aux_sym_3790 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inl (.inr l))).coeff 0 :=
    funext fun l => (h0 (.inl (.inr l))).symm.trans (by rw [WittVector.map_coeff]; rfl)
  have hy0 : (fun o a => (y (o, a)).coeff 0) = fun o a => (φ : _ →+* Ω)
      ((aux_sym_3790 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inr (o, a))).coeff 0) :=
    funext fun o => funext fun a => (h0 (.inr (o, a))).symm.trans (by rw [WittVector.map_coeff])
  rw [aux_sym_9449, hy0]

end aux_sym_5167.V.AuxNs391
