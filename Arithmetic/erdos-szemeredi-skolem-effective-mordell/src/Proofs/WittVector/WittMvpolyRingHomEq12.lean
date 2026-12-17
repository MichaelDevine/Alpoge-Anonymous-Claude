module
public import Proofs.WittVector.WittMvpolyMatrix23

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391.AuxNs4217
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs27 aux_sym_5167.aux_sym_10678.AuxNs5246 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.aux_sym_10678.Core (AuxNs4661)
open Fintype (card)

section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
lemma aux_lem_25961 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : aux_sym_384 fun _ : ι => m + 1) :
    aux_sym_378 p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
lemma aux_lem_24556 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (s : S) :
    aux_sym_378 p m J (C s : AuxStruct4 S fun _ : ι => m + 1) = C s :=
  MvPolynomial.aeval_C _ _

lemma sum_eq_lem_156 {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S] [CharP S p]
    (J : ι → κ → S) (B : κ → μ → S) (P : AuxStruct4 S fun _ : ι => m + 1) :
    aux_sym_378 p m B (aux_sym_378 p m J P) = aux_sym_378 p m (fun l a => ∑ k, J l k * B k a) P := by
  have : ExpChar S p := ExpChar.prime (Fact.out)
  have h : (aux_sym_378 p m B).comp (aux_sym_378 p m J) = aux_sym_378 p m (fun l a => ∑ k, J l k * B k a) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, aux_lem_25961, aux_lem_25961, map_sum]
    simp only [map_mul, aux_lem_24556, sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [aux_lem_25961]
    simp only [Finset.mul_sum]
  exact congrArg (fun φ => φ P) h

omit [Fact p.Prime] in
lemma aux_eq_lem_1133 {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (J : ι → κ → S) (P : AuxStruct4 S fun _ : ι => m + 1) :
    (aux_sym_378 p m J P).map f = aux_sym_378 p m (fun l k => f (J l k)) (P.map f) := by
  have h : (MvPolynomial.map f).comp (aux_sym_378 p m J).toRingHom =
      (aux_sym_378 p m (fun l k => f (J l k))).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aux_lem_24556,
        MvPolynomial.map_C]
    · intro v
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aux_lem_25961,
        MvPolynomial.map_X, map_sum, map_mul, MvPolynomial.map_C, map_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg _ (MvPolynomial.map_X _ _)
  exact congrArg (fun φ => φ P) h

lemma aux_eq_lem_16167 {ι K S S' : Type} [CommRing K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (z : aux_sym_3628 p ι S) (Q : AuxStruct4 K dep) :
    f (ev K dep z Q) = ev K dep (aux_sym_3628.map (f : S →+* S') z) Q := by
  simp only [aux_sym_4249.AuxNs4096.aux_sym_9450.ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

lemma aux_lem_12284 {ι K S S' : Type} [Field K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] (f : S →ₐ[K] S') (x : aux_sym_3628 p ι S) (Q : AuxNs536 K (m + 1) ι) :
    (shift p m x Q).map (f : S →+* S') = shift p m (aux_sym_3628.map (f : S →+* S') x) Q := by
  have h := aux_eq_lem_16167 (MvPolynomial.mapAlgHom (σ := aux_sym_384 fun _ : ι => m + 1) f)
    (aux_sym_3628.map (C : S →+* AuxStruct4 S fun _ : ι => m + 1) x + aux_sym_3790 p _ S) Q
  rw [MvPolynomial.mapAlgHom_apply] at h
  have hz : aux_sym_3628.map ((MvPolynomial.mapAlgHom (σ := aux_sym_384 fun _ : ι => m + 1) f :
      AuxStruct4 S (fun _ : ι => m + 1) →ₐ[K] AuxStruct4 S' fun _ : ι => m + 1) :
      AuxStruct4 S (fun _ : ι => m + 1) →+* AuxStruct4 S' fun _ : ι => m + 1)
      (aux_sym_3628.map (C : S →+* AuxStruct4 S fun _ : ι => m + 1) x + aux_sym_3790 p _ S) =
      aux_sym_3628.map (C : S' →+* AuxStruct4 S' fun _ : ι => m + 1) (aux_sym_3628.map (f : S →+* S') x) + aux_sym_3790 p _ S' := by
    funext l
    simp only [aux_sym_3628.map, Pi.add_apply, map_add]
    congr 1
    · refine WittVector.ext fun j => ?_
      simp [WittVector.map_coeff]
    · refine WittVector.ext fun j => ?_
      simp only [WittVector.map_coeff, aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790, WittVector.coeff_mk]
      split_ifs
      · exact MvPolynomial.map_X _ _
      · simp
  unfold shift
  rw [h, hz]

omit [Fact p.Prime] in
lemma eq_of_ring_hom_lem_446 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (w : ℕ)
    (P : AuxStruct4 S fun _ : ι => m + 1) : (aux_decl_365 p m w P).map f = aux_decl_365 p m w (P.map f) := by
  classical
  ext a
  simp only [aux_decl_365, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

omit [Fact p.Prime] in
lemma aux_lem_9703 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {w : ℕ}
    {P : AuxStruct4 S fun _ : ι => m + 1} (h : AuxNs4698 p m w P) : AuxNs4698 p m w (P.map f) :=
  fun a ha => h a (support_map_subset f P ha)

lemma aux_eq_lem_11403 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] {x y : aux_sym_3628 p ι S}
    (h : ∀ l, ∀ j < m + 1, (x l).coeff j = (y l).coeff j) (Q : AuxNs536 K (m + 1) ι) :
    shift p m x Q = shift p m y Q := by
  unfold shift
  congr 1
  apply aux_sym_4249.AuxNs4096.aux_sym_9450.aux_eq_lem_8218
  intro l
  simp only [Pi.add_apply, map_add]
  congr 1
  ext i
  simp only [aux_sym_3628.map, WittVector.coeff_truncate, WittVector.map_coeff]
  rw [h l i i.2]

omit [Fact p.Prime] in
lemma coeff_lem_44 {ι S : Type} [CommRing S] (v : aux_sym_384 fun _ : ι => m + 1) :
    (aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790 p (fun _ : ι => m + 1) S v.1.1).coeff v.1.2 = X v := by
  unfold aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790
  simp only [WittVector.coeff_mk, v.2, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
lemma aux_eq_lem_2413 {ι K S : Type} [Field K] [CommRing S] [Algebra K S]
    (I : aux_sym_87 fun _ : ι => m + 1) :
    ev K _ (aux_sym_3790 p (fun _ : ι => m + 1) S) (monomial I (1 : K)) = monomial I 1 := by
  rw [aux_sym_4249.AuxNs4096.aux_sym_9450.ev, aeval_monomial, monomial_eq, map_one, one_mul, C_1, one_mul]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact congrArg (· ^ I v) (coeff_lem_44 (p := p) v)

lemma aux_lem_10760 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : aux_sym_3628 p ι S)
    (Q : AuxNs536 K (m + 1) ι) (a : aux_sym_87 fun _ : ι => m + 1) :
    (shift p m x Q).coeff a = ev K _ x (D p K a Q) := by
  classical
  have key := aux_decl_174 (aux_sym_3628.map (C : S →+* AuxStruct4 S fun _ : ι => m + 1) x) (aux_sym_3790 p _ S) Q
    (subset_refl _)
  have hC : ∀ I, ev K _ (aux_sym_3628.map (C : S →+* AuxStruct4 S fun _ : ι => m + 1) x) (D p K I Q) =
      C (ev K _ x (D p K I Q)) := by
    intro I
    simp only [aux_sym_4249.AuxNs4096.aux_sym_9450.ev]
    rw [← MvPolynomial.algebraMap_eq, ← aeval_algebraMap_apply]
    congr 1
  rw [shift, key, coeff_sum]
  simp_rw [hC, aux_eq_lem_2413, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [aux_eq_lem_4613, h, map_zero]

lemma aux_le_lem_4989 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] [DecidableEq ι]
    (x : aux_sym_3628 p ι S) (Q : AuxNs536 K (m + 1) ι) :
    ∀ a ∈ (shift p m x Q).support, ∃ b ∈ Q.support, ∀ l, aux_sym_8248 p a l ≤ aux_sym_8248 p b l := by
  intro a ha
  rw [mem_support_iff, aux_lem_10760] at ha
  have hD : D p K a Q ≠ 0 := fun h => ha (by rw [h, map_zero])
  obtain ⟨a', ha'⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  obtain ⟨b, hb, hbt⟩ := aux_eq_lem_3130 ha'
  exact ⟨b, hb, fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _⟩

lemma coeff_eq_lem_99 {ι K : Type} [Field K] (Q : AuxNs536 K (m + 1) ι)
    (a : aux_sym_87 fun _ : ι => m + 1) : Q.coeff a = constantCoeff (D p K a Q) := by
  have h1 : shift p m (0 : aux_sym_3628 p ι K) Q = Q := by
    have h0 : aux_sym_3628.map (C : K →+* AuxStruct4 K fun _ : ι => m + 1) (0 : aux_sym_3628 p ι K) + aux_sym_3790 p _ K =
        aux_sym_3790 p _ K := by
      funext l
      simp [aux_sym_3628.map]
    rw [shift, h0]
    conv_rhs => rw [← AlgHom.id_apply (R := K) Q, ← aeval_X_left]
    simp only [aux_sym_4249.AuxNs4096.aux_sym_9450.ev]
    congr 2
    funext v
    exact coeff_lem_44 v
  have h2 := aux_lem_10760 (p := p) (m := m) (0 : aux_sym_3628 p ι K) Q a
  rw [h1] at h2
  rw [h2]
  simp only [aux_sym_4249.AuxNs4096.aux_sym_9450.ev, WittVector.zero_coeff, Pi.zero_apply]
  rw [← eval_zero, ← coe_aeval_eq_eval]
  rfl

omit [Fact p.Prime] in
lemma aux_le_lem_8309 {ι : Type} [DecidableEq ι] (a : aux_sym_87 fun _ : ι => m + 1)
    (v : aux_sym_384 fun _ : ι => m + 1) : a v * p ^ v.1.2 ≤ aux_sym_8248 p a v.1.1 := by
  classical
  rw [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum]
  by_cases aux_sym_6589 : v ∈ a.support
  · refine le_trans ?_ (Finset.single_le_sum (f := fun u => a u • (if u.1.1 = v.1.1 then
      p ^ u.1.2 else 0)) (fun _ _ => Nat.zero_le _) aux_sym_6589)
    simp
  · rw [Finsupp.notMem_support_iff.mp aux_sym_6589, zero_mul]
    exact Nat.zero_le _

lemma aux_ne_zero_lem_668 {ι K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (x : aux_sym_3628 p ι Ω)
    (Q : AuxNs536 K (m + 1) ι) (hQ : Q ≠ 0) :
    ∃ w, AuxNs4698 p m w (shift p m x Q) ∧ aux_decl_365 p m w (shift p m x Q) ≠ 0 := by
  classical
  have aux_sym_8036 : shift p m x Q ≠ 0 := by
    have hs : Q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ)
    obtain ⟨t, ht⟩ := Finset.exists_maximal (hs.image (aux_sym_8248 p))
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp ht.1
    have hsupp : ∀ a' ∈ (D p K I Q).support, a' = 0 := by
      intro a' ha'
      obtain ⟨b, hb, hbt⟩ := aux_eq_lem_3130 ha'
      have hle : aux_sym_8248 p I ≤ aux_sym_8248 p b := fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _
      have aux_sym_1561 := ht.2 (Finset.mem_image_of_mem _ hb) hle
      have hz : ∀ l, aux_sym_8248 p a' l = 0 := by
        intro l
        have h1 := aux_sym_1561 l
        rw [hbt, Pi.add_apply] at h1
        exact Nat.le_zero.mp (add_le_iff_nonpos_left.mp h1)
      ext v
      by_contra aux_sym_6589
      have h1 := aux_le_lem_8309 (p := p) a' v
      rw [hz] at h1
      have : 0 < a' v * p ^ v.1.2 :=
        Nat.mul_pos (Nat.pos_of_ne_zero aux_sym_6589) (pow_pos (Fact.out : p.Prime).pos _)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at aux_sym_6589
      omega
    have h_step_7549 : D p K I Q = C (Q.coeff I) := by
      ext a
      rw [coeff_C]
      split_ifs with h
      · subst h
        rw [coeff_eq_lem_99 (p := p) (m := m) Q I, constantCoeff_eq]
      · by_contra hc
        exact h (hsupp a (mem_support_iff.mpr hc)).symm
    intro h0
    have h1 : (shift p m x Q).coeff I = 0 := by rw [h0, aux_lem_572]
    rw [aux_lem_10760, h_step_7549] at h1
    simp only [aux_sym_4249.AuxNs4096.aux_sym_9450.ev, aeval_C] at h1
    exact (mem_support_iff.mp hI) ((map_eq_zero_iff _ (algebraMap K Ω).injective).mp h1)
  have hs : (shift p m x Q).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp aux_sym_8036)
  obtain ⟨a₀, ha₀, aux_sym_2099⟩ := (shift p m x Q).support.exists_min_image
    (Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) => aux_sym_8158 p m v.1.2)) hs
  refine ⟨Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) => aux_sym_8158 p m v.1.2) a₀,
    fun a ha => aux_sym_2099 a ha, fun h => ?_⟩
  have h1 := congrArg (fun F : AuxStruct4 Ω (fun _ : ι => m + 1) => F.coeff a₀) h
  simp only [aux_lem_572] at h1
  rw [aux_decl_365, coeff_weightedHomogeneousComponent] at h1
  simp only [↓reduceIte] at h1
  exact mem_support_iff.mp ha₀ h1

omit [Fact p.Prime] in
lemma finsupp_sum_lem {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (a : aux_sym_87 dep)
    (U : Finset ι) :
    ∑ k ∈ U, aux_sym_8248 p a k =
      Finsupp.weight (fun v : aux_sym_384 dep => if v.1.1 ∈ U then p ^ v.1.2 else 0) a := by
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]

omit [Fact p.Prime] in
lemma finsupp_eq_lem_10 {τ : Type} (ω : τ → ℕ) (v : τ) :
    Finsupp.weight ω (Finsupp.single v 1) = ω v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

lemma finsupp_le_of_mvpoly_lem {τ S : Type} [CommRing S] (ω : τ → ℕ) {F G : MvPolynomial τ S}
    {c d : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c)
    (hG : ∀ a ∈ G.support, Finsupp.weight ω a ≤ d) :
    ∀ a ∈ (F * G).support, Finsupp.weight ω a ≤ c + d := by
  classical
  intro a ha
  obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp (support_mul F G ha)
  rw [map_add]
  exact add_le_add (hF y hy) (hG z hz)

lemma finsupp_le_lem_19 {τ S : Type} [CommRing S] (ω : τ → ℕ) {F : MvPolynomial τ S}
    {c : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c) (n : ℕ) :
    ∀ a ∈ (F ^ n).support, Finsupp.weight ω a ≤ n * c := by
  induction n with
  | zero =>
    intro a ha
    rw [pow_zero, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    have := finsupp_le_of_mvpoly_lem ω ih hF a ha
    linarith [this, show (n + 1) * c = n * c + c by ring]

lemma finsupp_sum_le_of_mvpoly_lem {τ S α : Type} [CommRing S] (ω : τ → ℕ) (s : Finset α)
    (F : α → MvPolynomial τ S) (c : α → ℕ) (hF : ∀ i ∈ s, ∀ a ∈ (F i).support,
      Finsupp.weight ω a ≤ c i) :
    ∀ a ∈ (∏ i ∈ s, F i).support, Finsupp.weight ω a ≤ ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a ha
    rw [Finset.prod_empty, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | insert j s hj ih =>
    intro a ha
    rw [Finset.prod_insert hj] at ha
    rw [Finset.sum_insert hj]
    exact finsupp_le_of_mvpoly_lem ω (hF j (Finset.mem_insert_self j s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)) a ha

lemma sum_le_of_finset_lem_14 {ι κ S : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [CommRing S] (J : ι → κ → S) (P : AuxStruct4 S fun _ : ι => m + 1) (U : Finset κ) (V : Finset ι)
    (hUV : ∀ l k, k ∈ U → J l k ≠ 0 → l ∈ V) :
    ∀ a ∈ (aux_sym_378 p m J P).support, ∃ b ∈ P.support, ∑ k ∈ U, aux_sym_8248 p a k ≤ ∑ l ∈ V, aux_sym_8248 p b l := by
  classical
  set h_step_52346 : aux_sym_384 (fun _ : κ => m + 1) → ℕ := fun v => if v.1.1 ∈ U then p ^ v.1.2 else 0
  set h_step_7521 : aux_sym_384 (fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 ∈ V then p ^ v.1.2 else 0
  have hX : ∀ v : aux_sym_384 (fun _ : ι => m + 1), ∀ a ∈ (aux_sym_378 p m J (X v)).support,
      Finsupp.weight h_step_52346 a ≤ h_step_7521 v := by
    intro v a ha
    simp only [aux_sym_378, aeval_X] at ha
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (support_sum ha)
    have hk' := support_mul _ _ hk
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hk'
    rw [C_apply] at hy
    have hy0 : y = 0 := Finset.mem_singleton.mp (support_monomial_subset hy)
    change z ∈ (monomial (Finsupp.single _ 1) (1 : S)).support at hz
    have h_step_18726 := Finset.mem_singleton.mp (support_monomial_subset hz)
    subst hy0; subst h_step_18726
    rw [zero_add]
    erw [finsupp_eq_lem_10]
    simp only [h_step_52346, h_step_7521]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      refine h2 (hUV _ _ h1 fun h0 => ?_)
      rw [h0, zero_pow (pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)), C_0, zero_mul] at hk
      simp at hk
    · exact Nat.zero_le _
    · exact le_rfl
  have h_step_16576 : ∀ (b : aux_sym_87 fun _ : ι => m + 1) (c : S), ∀ a ∈ (aux_sym_378 p m J (monomial b c)).support,
      Finsupp.weight h_step_52346 a ≤ Finsupp.weight h_step_7521 b := by
    intro b c a ha
    simp only [aux_sym_378, aeval_monomial] at ha
    have h1 : ∀ a ∈ (algebraMap S (AuxStruct4 S fun _ : κ => m + 1) c).support, Finsupp.weight h_step_52346 a ≤ 0 := by
      intro a ha
      rw [MvPolynomial.algebraMap_eq, C_apply] at ha
      rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
    have h2 := finsupp_sum_le_of_mvpoly_lem h_step_52346 b.support (fun v => (aux_sym_378 p m J (X v)) ^ b v) (fun v => b v * h_step_7521 v)
      (fun v _ => finsupp_le_lem_19 h_step_52346 (hX v) (b v))
    have := finsupp_le_of_mvpoly_lem h_step_52346 h1 (by simpa [Finsupp.prod, aux_sym_378] using h2) a ha
    rw [zero_add] at this
    refine this.trans (le_of_eq ?_)
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  intro a ha
  rw [as_sum P, map_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, ?_⟩
  rw [finsupp_sum_lem, finsupp_sum_lem]
  exact h_step_16576 b _ a hab

lemma sum_eq_lem_677 {ι : Type} [Fintype ι] [DecidableEq ι] (I : aux_sym_87 fun _ : ι => m + 1) :
    aux_sym_377 p (1 : ι → ℝ) I = ((∑ i, aux_sym_8248 p I i : ℕ) : ℝ) / (p : ℝ) ^ m := by
  rw [show (∑ i, aux_sym_8248 p I i) = ∑ i ∈ Finset.univ, aux_sym_8248 p I i from rfl, finsupp_sum_lem]
  simp only [aux_sym_377, aux_sym_3308, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul,
    Finset.mem_univ, ite_true, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  rw [nsmul_eq_mul, pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring

lemma aeval_of_mvpoly_lem_73 {σ τ R : Type} [CommSemiring R] {w : σ → ℕ}
    {w' : τ → ℕ} (g : σ → MvPolynomial τ R) (hg : ∀ v, IsWeightedHomogeneous w' (g v) (w v))
    {F : MvPolynomial σ R} {n : ℕ} (hF : IsWeightedHomogeneous w F n) :
    IsWeightedHomogeneous w' (aeval g F) n := by
  classical
  rw [F.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro a ha
  rw [aeval_monomial, Finsupp.prod]
  have ha' : Finsupp.weight w a = n := hF (mem_support_iff.mp ha)
  have h := (IsWeightedHomogeneous.prod a.support (fun i => g i ^ a i) (fun i => a i • w i)
    (fun i _ => (hg i).pow (a i))).C_mul (F.coeff a)
  convert h using 1
  · rw [algebraMap_eq]
  · rw [← ha', Finsupp.weight_apply, Finsupp.sum]

omit [Fact p.Prime] in
lemma finsupp_eq_lem_116 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (w : ℕ)
    (P : AuxStruct4 S fun _ : ι => m + 1) :
    ∀ a ∈ (aux_sym_378 p m J (aux_decl_365 p m w P)).support,
      Finsupp.weight (fun v => aux_sym_8158 p m v.1.2) a = w := by
  intro a ha
  have hom := aeval_of_mvpoly_lem_73
    (w := fun v : aux_sym_384 (fun _ : ι => m + 1) => aux_sym_8158 p m v.1.2)
    (w' := fun v : aux_sym_384 (fun _ : κ => m + 1) => aux_sym_8158 p m v.1.2)
    (fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : aux_sym_384 fun _ : κ => m + 1))
    (fun v => by
      apply IsWeightedHomogeneous.sum
      intro k _
      have h := (isWeightedHomogeneous_C
        (fun v : aux_sym_384 (fun _ : κ => m + 1) => aux_sym_8158 p m v.1.2) (J v.1.1 k ^ p ^ v.1.2)).mul
        (isWeightedHomogeneous_X S (fun v : aux_sym_384 (fun _ : κ => m + 1) => aux_sym_8158 p m v.1.2)
          (⟨(k, v.1.2), v.2⟩ : aux_sym_384 fun _ : κ => m + 1))
      rw [zero_add] at h
      exact h)
    (weightedHomogeneousComponent_isWeightedHomogeneous w P)
  exact hom (mem_support_iff.mp ha)

def auxDef_10546 (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    aux_sym_384 (fun _ : μ => m + 1) → aux_sym_384 (fun _ : ν => m + 1) :=
  fun v => ⟨(e v.1.1, v.1.2), v.2⟩

lemma aux_injective_lem_335 (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    Function.Injective (auxDef_10546 m e) := by
  intro v w h
  apply Subtype.ext
  have h' := congrArg (fun z => z.1) h
  simp only [auxDef_10546, Prod.mk.injEq] at h'
  exact Prod.ext (e.injective h'.1) h'.2

omit [Fact p.Prime] in
lemma aux_lem_1029 {μ ν S : Type} [Fintype μ] [Fintype ν] [CommRing S] (e : μ ≃ ν)
    (a : μ → μ → S) (P : AuxStruct4 S fun _ : μ => m + 1) :
    aux_sym_378 p m (fun i j => a (e.symm i) (e.symm j)) (rename (auxDef_10546 m e) P) =
      rename (auxDef_10546 m e) (aux_sym_378 p m a P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro v
  simp only [aux_sym_378, AlgHom.comp_apply, rename_X, aeval_X, map_sum, map_mul, rename_C]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  · simp [auxDef_10546]
  · exact (rename_X (R := S) (auxDef_10546 m e) (⟨(k, v.1.2), v.2⟩ : aux_sym_384 fun _ : μ => m + 1)).symm

omit [Fact p.Prime] in
lemma aux_eq_lem_9674 {μ ν : Type} [DecidableEq μ] [DecidableEq ν] (e : μ ≃ ν)
    (I : aux_sym_87 fun _ : μ => m + 1) (i : μ) :
    aux_sym_8248 p (Finsupp.mapDomain (auxDef_10546 m e) I) (e i) = aux_sym_8248 p I i := by
  unfold aux_sym_8248
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp [auxDef_10546]

lemma coeff_prod_eq_lem_2 (hT : AuxNs6727) {μ : Type} [Fintype μ] [DecidableEq μ] {n : ℕ}
    (e : μ ≃ Fin n) {S : Type} [CommRing S] (P : AuxStruct4 S fun _ : μ => m + 1)
    (I : aux_sym_87 fun _ : μ => m + 1) (a : μ → μ → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => aux_sym_8248 p I' (e.symm i)) ≤
      toLex (fun i => aux_sym_8248 p I (e.symm i)))
    (ha : ∀ i j, e j < e i → a i j = 0) :
    (aux_sym_378 p m a P).coeff I = (∏ i, a i i ^ aux_sym_8248 p I i) * P.coeff I := by
  classical
  have h_step_50472 : ∀ J : aux_sym_87 fun _ : μ => m + 1,
      aux_sym_8248 p (Finsupp.mapDomain (auxDef_10546 m e) J) = fun i => aux_sym_8248 p J (e.symm i) := by
    intro J
    funext i
    simpa using aux_eq_lem_9674 (p := p) e J (e.symm i)
  have key := hT p m n S (rename (auxDef_10546 m e) P) (Finsupp.mapDomain (auxDef_10546 m e) I)
    (fun i j => a (e.symm i) (e.symm j)) ?_ ?_
  · rw [aux_lem_1029, coeff_rename_mapDomain _ (aux_injective_lem_335 m e),
      coeff_rename_mapDomain _ (aux_injective_lem_335 m e)] at key
    rw [key]
    congr 1
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [aux_eq_lem_9674]
  · intro I' hI'
    rw [support_rename_of_injective (aux_injective_lem_335 m e), Finset.mem_image] at hI'
    obtain ⟨J, aux_sym_5952, rfl⟩ := hI'
    rw [h_step_50472, h_step_50472]
    exact hI J aux_sym_5952
  · intro i j hij
    apply ha
    simpa using hij

lemma coeff_prod_eq_lem_4 (hT : AuxNs6727) {r' r : ℕ} {S : Type} [CommRing S]
    (P : AuxStruct4 S fun _ : Fin r' ⊕ Fin r => m + 1) (I : aux_sym_87 fun _ : Fin r' ⊕ Fin r => m + 1)
    (a : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => aux_sym_8248 p I' (finSumFinEquiv.symm i)) ≤
      toLex (fun i => aux_sym_8248 p I (finSumFinEquiv.symm i)))
    (ha : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → a i j = 0) :
    (aux_sym_378 p m a P).coeff I = (∏ i, a i i ^ aux_sym_8248 p I i) * P.coeff I :=
  coeff_prod_eq_lem_2 hT finSumFinEquiv P I a hI ha


end Helpers

end aux_sym_5167.V.AuxNs391.AuxNs4217
