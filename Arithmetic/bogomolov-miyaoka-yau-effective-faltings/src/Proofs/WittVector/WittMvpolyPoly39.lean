module
public import Proofs.WittVector.WittMvpolyPoly42

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K]

private def auxDef_1191 (i : ι) : aux_sym_384 fun _ : ι => 2 := ⟨(i, 0), Nat.two_pos⟩

private theorem aux_injective_lem_289 : Function.Injective (auxDef_1191 (ι := ι)) := fun i j h => by
  simpa [auxDef_1191] using congrArg (fun v : aux_sym_384 fun _ : ι => 2 => v.1.1) h

variable (K) in
private def mvpolyRingHomAevalDef_6 {σ : Type} (f : σ → ι) : MvPolynomial σ ℤ →+* AuxStruct4 K fun _ : ι => 2 :=
  (aeval fun s => (X (auxDef_1191 (f s)) : AuxStruct4 K fun _ : ι => 2)).toRingHom

private theorem finsupp_eq_lem_107 (i : ι) (k : ℕ) :
    aux_sym_377 p 1 (Finsupp.single (auxDef_1191 i) k) = k / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [aux_sym_377, Finsupp.weight_single]
  simp only [aux_sym_3308, auxDef_1191, Pi.one_apply, one_mul, nsmul_eq_mul, zero_add, pow_one]
  field_simp

private theorem aux_eq_lem_12973 {σ : Type} (f : σ → ι) (n : σ →₀ ℕ) :
    aux_sym_377 p 1 (n.mapDomain fun s => auxDef_1191 (f s)) = n.degree / p := by
  induction n using Finsupp.induction_linear with
  | zero => simp [aux_sym_377]
  | add n n' hn hn' => rw [Finsupp.mapDomain_add, aux_lem_25787, hn, hn', map_add]; push_cast; ring
  | single s k => rw [Finsupp.mapDomain_single, finsupp_eq_lem_107, Finsupp.degree_single]

omit [Fact p.Prime] in
private theorem eq_of_mvpoly_lem_116 {σ : Type} (f : σ → ι) (c : MvPolynomial σ ℤ) :
    mvpolyRingHomAevalDef_6 K f c = rename (fun s => auxDef_1191 (f s)) (map (Int.castRingHom K) c) := by
  induction c using MvPolynomial.induction_on with
  | C n => simp [mvpolyRingHomAevalDef_6]
  | add c c' hc hc' => rw [map_add, hc, hc', map_add, map_add]
  | mul_X c s hc => rw [map_mul, map_mul, map_mul, hc]; simp [mvpolyRingHomAevalDef_6]

private theorem mvpoly_mem_lem_18 {σ : Type} {f : σ → ι} (hf : Function.Injective f)
    (c : MvPolynomial σ ℤ) : mvpolyRingHomAevalDef_6 K f c ∈ submoduleDef_45 p _ K 1 (c.totalDegree / p) := by
  classical
  refine aux_sym_6919.2 fun a ha => ?_
  rw [eq_of_mvpoly_lem_116, support_rename_of_injective (f := fun s => auxDef_1191 (f s))
    (aux_injective_lem_289.comp hf)] at ha
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ha
  rw [aux_eq_lem_12973]
  gcongr
  exact_mod_cast le_totalDegree (support_map_subset _ _ hn)

private theorem coeff_eq_of_mvpoly_lem_59 (f : MvPolynomial ι ℤ) :
    (wittMvpolyAevalDef_2 p K f).coeff 0 = mvpolyRingHomAevalDef_6 K id f := by
  have h := DFunLike.congr_fun
    (comp_aeval (R := ℤ) (aux_sym_3790 p (fun _ : ι => 2) K)
      (WittVector.constantCoeff (p := p)).toIntAlgHom) f
  refine (WittVector.constantCoeff_apply _).symm.trans (h.trans ?_)
  simp [mvpolyRingHomAevalDef_6, aux_sym_3790, auxDef_1191, WittVector.constantCoeff_apply]
  rfl

private theorem coeff_eval_lem_5 (𝒟 : AuxNs385 ι) (l : {l // l ∉ 𝒟.T}) :
    (wittMvpolyAevalDef_2 p K (𝒟.rel l)).coeff 0 =
      (𝒟.ν l).eval₂ (mvpolyRingHomAevalDef_6 K Subtype.val) (X (auxDef_1191 l.1)) := by
  rw [coeff_eq_of_mvpoly_lem_59, AuxNs385.rel, mvpolyPolyAlgHomDef_9, Polynomial.hom_eval₂]
  congr 1
  · exact MvPolynomial.ringHom_ext (fun n => by simp [mvpolyRingHomAevalDef_6]) fun i => by simp [mvpolyRingHomAevalDef_6]
  · simp [mvpolyRingHomAevalDef_6]

private theorem prod_eq_lem_123 [Fintype ι] [DecidableEq ι] (𝒟 : AuxNs385 ι) (g : ℕ) :
    aux_sym_9980 p K 𝒟.lead ^ g = ∏ l, mvpolyRingHomAevalDef_6 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) := by
  rw [aux_sym_9980, coeff_eq_of_mvpoly_lem_59, AuxNs385.lead, map_prod, ← pow_mul, ← Finset.prod_pow,
    mul_comm p g]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [mvpolyRingHomAevalDef_6, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  rfl

private theorem aux_sym_927 {σ : Type} {f : σ → ι} (hf : Function.Injective f)
    (u : ι) (m : aux_sym_87 fun _ : ι => 2) (ν : Polynomial (MvPolynomial σ ℤ)) :
    monomial m (1 : K) * ν.eval₂ (mvpolyRingHomAevalDef_6 K f) (X (auxDef_1191 u)) ∈ restrictSupport K
      {a | ∃ i, ∃ n ∈ (ν.coeff i).support,
        a = m + n.mapDomain (fun s => auxDef_1191 (f s)) + Finsupp.single (auxDef_1191 u) i} := by
  classical
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mem_restrictSupport_iff]
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul _ _ ha)
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hc)
  rw [eq_of_mvpoly_lem_116, support_rename_of_injective (f := fun s => auxDef_1191 (f s))
    (aux_injective_lem_289.comp hf)] at hc₁
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hc₁
  rw [X_pow_eq_monomial] at hc₂
  rw [Finset.mem_singleton.1 (support_monomial_subset hb),
    Finset.mem_singleton.1 (support_monomial_subset hc₂)]
  exact ⟨i, n, support_map_subset _ _ hn, by rw [add_assoc]⟩

private theorem finsupp_le_lem {σ : Type} (f : σ → ι) (u : ι) (m : aux_sym_87 fun _ : ι => 2)
    (n : σ →₀ ℕ) (i : ℕ) {D : ℝ} {b : ℕ} (hm : aux_sym_377 p 1 m ≤ D) (hn : n.degree + i ≤ b * p) :
    aux_sym_377 p 1 (m.erase (auxDef_1191 u) + n.mapDomain (fun s => auxDef_1191 (f s)) +
      Finsupp.single (auxDef_1191 u) i) ≤ D + b := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hsplit := congrArg (aux_sym_377 p 1) (Finsupp.single_add_erase (auxDef_1191 u) m)
  rw [aux_lem_25787, finsupp_eq_lem_107] at hsplit
  have hk : (0 : ℝ) ≤ m (auxDef_1191 u) / p := by positivity
  have hn' : ((n.degree : ℝ) + i) / p ≤ b := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hn
  rw [aux_lem_25787, aux_lem_25787, aux_eq_lem_12973, finsupp_eq_lem_107, add_assoc, ← add_div]
  linarith

private def replace {σ : Type} (f : σ → ι) (u : ι) (B : AuxStruct4 K fun _ : ι => 2)
    (P : ℕ → Polynomial (MvPolynomial σ ℤ)) : AuxStruct4 K fun _ : ι => 2 :=
  ∑ m ∈ B.support, B.coeff m • (monomial (m.erase (auxDef_1191 u)) (1 : K) *
    (P (m (auxDef_1191 u))).eval₂ (mvpolyRingHomAevalDef_6 K f) (X (auxDef_1191 u)))

private theorem coeff_finsupp_eq_of_mvpoly_lem_36 {σ : Type} {f : σ → ι} (hf : Function.Injective f) (u : ι)
    (B : AuxStruct4 K fun _ : ι => 2) (P : ℕ → Polynomial (MvPolynomial σ ℤ)) :
    replace f u B P ∈ restrictSupport K {a | ∃ m ∈ B.support, ∃ i,
      ∃ n ∈ ((P (m (auxDef_1191 u))).coeff i).support, a = m.erase (auxDef_1191 u) +
        n.mapDomain (fun s => auxDef_1191 (f s)) + Finsupp.single (auxDef_1191 u) i} :=
  Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (restrictSupport_mono K
    (by rintro _ ⟨i, n, hn, ha⟩; exact ⟨m, hm, i, n, hn, ha⟩) (aux_sym_927 hf u _ _))

private theorem mem_of_mvpoly_poly_lem_9 {σ : Type} {f : σ → ι} (hf : Function.Injective f) (u : ι)
    {B : AuxStruct4 K fun _ : ι => 2} {P : ℕ → Polynomial (MvPolynomial σ ℤ)} {D : ℝ} {b : ℕ}
    (hB : B ∈ submoduleDef_45 p _ K 1 D) (hP : ∀ m ∈ B.support, ∀ i,
      ∀ n ∈ ((P (m (auxDef_1191 u))).coeff i).support, n.degree + i ≤ b * p) :
    replace f u B P ∈ submoduleDef_45 p _ K 1 (D + b) := by
  refine aux_sym_6919.2 fun a ha => ?_
  obtain ⟨m, hm, i, n, hn, rfl⟩ := (mem_restrictSupport_iff K).1 (coeff_finsupp_eq_of_mvpoly_lem_36 hf u B P) ha
  exact finsupp_le_lem f u m n i (aux_sym_6919.1 hB m hm) (hP m hm i n hn)

private theorem aux_sym_6652 {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDef_45 p (fun _ : ι => 2) K 1 γ ≤ submoduleDef_45 p _ K 1 γ' :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

private theorem of_submodule_lem_3 {H : Submodule K (AuxStruct4 K fun _ : ι => 2)} {γ γ' : ℝ} (h : γ ≤ γ') :
    H * submoduleDef_45 p _ K 1 γ ≤ H * submoduleDef_45 p _ K 1 γ' :=
  mul_le_mul' le_rfl (aux_sym_6652 h)

private theorem mem_of_submodule_lem_61 {H : Submodule K (AuxStruct4 K fun _ : ι => 2)} {x y : AuxStruct4 K fun _ : ι => 2}
    {γ γ' : ℝ} (hx : x ∈ H * submoduleDef_45 p _ K 1 γ) (hy : y ∈ submoduleDef_45 p _ K 1 γ') :
    x * y ∈ H * submoduleDef_45 p _ K 1 (γ + γ') := by
  refine Submodule.mul_induction_on hx (fun h hh d hd => ?_) fun u u' hu hu' => ?_
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul hh (aux_sym_3570 hd hy)
  · rw [add_mul]
    exact add_mem hu hu'

private theorem poly_lt_lem_19 (aux_sym_5406 : mvpolyPolyCoeffDef_26) {σ : Type} {f : σ → ι}
    (hf : Function.Injective f) (u : ι) (hu : ∀ s, f s ≠ u) {g : ℕ}
    {ν : Polynomial (MvPolynomial σ ℤ)} (hν : AuxNs4315 g ν) (hN : 0 < ν.natDegree) {D : ℝ}
    {B : AuxStruct4 K fun _ : ι => 2} (hB : B ∈ submoduleDef_45 p _ K 1 D)
    (he : ∀ m ∈ B.support, m (auxDef_1191 u) ≤ g * p) :
    ∃ Q R : AuxStruct4 K fun _ : ι => 2, mvpolyRingHomAevalDef_6 K f ν.leadingCoeff ^ (g * p) * B =
      Q * ν.eval₂ (mvpolyRingHomAevalDef_6 K f) (X (auxDef_1191 u)) + R ∧ Q ∈ submoduleDef_45 p _ K 1 (D + (g * (g + 2) : ℕ)) ∧
      R ∈ submoduleDef_45 p _ K 1 (D + (g * (g + 2) : ℕ)) ∧ ∀ a ∈ R.support, a (auxDef_1191 u) < ν.natDegree ∧
        ∃ m ∈ B.support, ∀ w, w ≠ u → (∀ s, f s ≠ w) → a (auxDef_1191 w) = m (auxDef_1191 w) := by
  classical
  have aux_sym_2075 : ∀ j, ∃ q r : Polynomial (MvPolynomial σ ℤ), j ≤ g * p →
      Polynomial.C ν.leadingCoeff ^ (g * p) * Polynomial.X ^ j = q * ν + r ∧
        r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
        ∀ k, aux_sym_388 (g * p * (g + 1)) (q.coeff k) ∧ aux_sym_388 (g * p * (g + 1)) (r.coeff k) := by
    intro j
    by_cases hj : j ≤ g * p
    · obtain ⟨q, r, h₁, h₂, h₃, h₄, -⟩ := aux_sym_5406 σ g (g * p) j ν hν hN hj
      exact ⟨q, r, fun _ => ⟨h₁, h₂, h₃, h₄⟩⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose q r hqr using aux_sym_2075
  have hgp : g ≤ g * p := Nat.le_mul_of_pos_right g (Fact.out : p.Prime).pos
  have hsize : g * p * (g + 1) + g * p = g * (g + 2) * p := by ring
  have aux_sym_8036 : ∀ (P : Polynomial (MvPolynomial σ ℤ)) i n, n ∈ (P.coeff i).support →
      i ≤ P.natDegree := fun P i n hn =>
    Polynomial.le_natDegree_of_ne_zero fun h0 => by simp [h0] at hn
  have h_step_36023 : ∀ (P : Polynomial (MvPolynomial σ ℤ)) i n, n ∈ (P.coeff i).support →
      aux_sym_388 (g * p * (g + 1)) (P.coeff i) → n.degree ≤ g * p * (g + 1) := fun P i n hn hb =>
    (le_totalDegree hn).trans hb.1
  refine ⟨replace f u B q, replace f u B r, ?_, mem_of_mvpoly_poly_lem_9 hf u hB fun m hm i n hn => ?_,
    mem_of_mvpoly_poly_lem_9 hf u hB fun m hm i n hn => ?_, fun a ha => ?_⟩
  · conv_lhs => rw [as_sum B]
    rw [replace, replace, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : monomial m (B.coeff m) = C (B.coeff m) * monomial
        (m.erase (auxDef_1191 u) + Finsupp.single (auxDef_1191 u) (m (auxDef_1191 u))) 1 := by
      rw [C_mul_monomial, mul_one, add_comm, Finsupp.single_add_erase]
    have key := congrArg (Polynomial.eval₂ (mvpolyRingHomAevalDef_6 K f) (X (auxDef_1191 u))) (hqr _ (he m hm)).1
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_X] at key
    rw [hm', monomial_add_single, smul_eq_C_mul, smul_eq_C_mul]
    linear_combination (C (B.coeff m) * monomial (m.erase (auxDef_1191 u)) (1 : K)) * key
  · have h₁ := h_step_36023 _ i n hn ((hqr _ (he m hm)).2.2.2 i).1
    have h₂ := (aux_sym_8036 _ i n hn).trans (hqr _ (he m hm)).2.2.1
    linarith [he m hm]
  · have h₁ := h_step_36023 _ i n hn ((hqr _ (he m hm)).2.2.2 i).2
    have h₂ := (aux_sym_8036 _ i n hn).trans_lt (hqr _ (he m hm)).2.1
    linarith [hν.1]
  · obtain ⟨m, hm, i, n, hn, rfl⟩ := (mem_restrictSupport_iff K).1 (coeff_finsupp_eq_of_mvpoly_lem_36 hf u B r) ha
    have hrange : ∀ w, (∀ s, f s ≠ w) → auxDef_1191 w ∉ Set.range fun s => auxDef_1191 (f s) :=
      fun w hw ⟨s, hs⟩ => hw s (aux_injective_lem_289 hs)
    refine ⟨?_, m, hm, fun w hw hwf => ?_⟩
    · have hi := (aux_sym_8036 _ i n hn).trans_lt (hqr _ (he m hm)).2.1
      simpa [Finsupp.mapDomain_of_notMem_range _ _ (hrange u hu)] using hi
    · have hvw : auxDef_1191 u ≠ auxDef_1191 w := fun h => hw (aux_injective_lem_289 h).symm
      simp [Finsupp.erase_ne hvw.symm, Finsupp.mapDomain_of_notMem_range _ _ (hrange w hwf), hvw]

private theorem aux_lem_15611 [Fintype ι] [DecidableEq ι] (aux_sym_5406 : mvpolyPolyCoeffDef_26) (𝒟 : AuxNs385 ι)
    {g : ℕ} (h_step_24746 : 𝒟.AuxNs302 g) {A : AuxStruct4 K fun _ : ι => 2} (hA : A ∈ submoduleDef_45 p _ K 1 g)
    (s : Finset {l // l ∉ 𝒟.T}) : ∃ r : AuxStruct4 K fun _ : ι => 2,
      r ∈ submoduleDef_45 p _ K 1 (g + s.card * (g * (g + 2)) : ℕ) ∧
      (∀ a ∈ r.support, ∀ l, (l ∈ s → a (auxDef_1191 l.1) < (𝒟.ν l).natDegree) ∧
        (l ∉ s → a (auxDef_1191 l.1) ≤ g * p)) ∧
      (∏ l ∈ s, mvpolyRingHomAevalDef_6 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - r ∈
        Submodule.span K (Set.range fun l => (wittMvpolyAevalDef_2 p K (𝒟.rel l)).coeff 0) *
          submoduleDef_45 p _ K 1 (g + s.card * (g * (g + 2)) : ℕ) := by
  classical
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨A, by simpa using hA, fun a ha l => ⟨fun h => absurd h (Finset.notMem_empty _),
      fun _ => ?_⟩, by simp⟩
    have hsplit := congrArg (aux_sym_377 p 1) (Finsupp.single_add_erase (auxDef_1191 l.1) a)
    rw [aux_lem_25787, finsupp_eq_lem_107] at hsplit
    have h₀ := aux_le_lem_931 (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one)
      (a.erase (auxDef_1191 l.1))
    have hle : (a (auxDef_1191 l.1) : ℝ) / p ≤ g := by linarith [aux_sym_6919.1 hA a ha]
    rw [div_le_iff₀ hp] at hle
    exact_mod_cast hle
  | insert l s hl ih =>
    obtain ⟨r, hr, aux_sym_4200, hmem⟩ := ih
    have hT : ∀ (w : {l // l ∉ 𝒟.T}) (t : 𝒟.T), (t : ι) ≠ w := fun w t h => w.2 (h ▸ t.2)
    obtain ⟨Q, R, hQR, hQ, hR, hRs⟩ := poly_lt_lem_19 aux_sym_5406 Subtype.val_injective l.1 (hT l)
      (h_step_24746.bounded l) (h_step_24746.pos l) hr fun m hm => (aux_sym_4200 m hm l).2 hl
    have hbound : ((g + s.card * (g * (g + 2)) : ℕ) : ℝ) + (g * (g + 2) : ℕ) =
        (g + (insert l s).card * (g * (g + 2)) : ℕ) := by
      rw [Finset.card_insert_of_notMem hl]
      push_cast
      ring
    refine ⟨R, hbound ▸ hR, fun a ha l' => ?_, ?_⟩
    · obtain ⟨hlt, m, hm, hmw⟩ := hRs a ha
      by_cases h : l' = l
      · subst h
        exact ⟨fun _ => hlt, fun h' => absurd (Finset.mem_insert_self _ _) h'⟩
      · rw [hmw l'.1 (fun h' => h (Subtype.ext h')) (hT l'), Finset.mem_insert]
        simpa [h] using aux_sym_4200 m hm l'
    · have hρ : (𝒟.ν l).eval₂ (mvpolyRingHomAevalDef_6 K Subtype.val) (X (auxDef_1191 l.1)) ∈
          Submodule.span K (Set.range fun l => (wittMvpolyAevalDef_2 p K (𝒟.rel l)).coeff 0) :=
        Submodule.subset_span ⟨l, coeff_eval_lem_5 𝒟 l⟩
      have hlc : mvpolyRingHomAevalDef_6 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) ∈
          submoduleDef_45 p _ K 1 (g * (g + 2) : ℕ) := by
        refine aux_sym_6652 ?_ (aux_mem_lem_1507 (mvpoly_mem_lem_18 Subtype.val_injective _) _)
        have hd : ((𝒟.ν l).leadingCoeff.totalDegree : ℝ) ≤ g :=
          by exact_mod_cast ((h_step_24746.bounded l).2 _).1
        have hgp := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ g * p)
        rw [mul_div_assoc', div_le_iff₀ hp]
        push_cast
        nlinarith
      rw [Finset.prod_insert hl, ← hbound]
      rw [show mvpolyRingHomAevalDef_6 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) *
          (∏ l ∈ s, mvpolyRingHomAevalDef_6 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - R =
          ((∏ l ∈ s, mvpolyRingHomAevalDef_6 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - r) *
            mvpolyRingHomAevalDef_6 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) +
          (𝒟.ν l).eval₂ (mvpolyRingHomAevalDef_6 K Subtype.val) (X (auxDef_1191 l.1)) * Q by linear_combination hQR]
      exact add_mem (mem_of_submodule_lem_61 hmem hlc)
        (of_submodule_lem_3 (by simp) (Submodule.mul_mem_mul hρ hQ))

private theorem aux_le_lem_5447 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g + g * (g * (g + 2)) ≤ G' g := by
  have aux_sym_6294 : ∀ b, b ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans' (by omega) |>.trans (hG.1.2 b)
  have h_step_25556 : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => (aux_sym_6294 b).trans (by rw [Function.iterate_succ_apply]; exact ih _)
  have aux_sym_5406 : g + g * (g * (g + 2)) ≤ (g + 2) ^ (g + 2) := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · calc g + g * (g * (g + 2)) ≤ (g + 2) ^ 3 := by nlinarith
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc g + g * (g * (g + 2)) ≤ G g := aux_sym_5406.trans (hG.1.2 g)
    _ ≤ G^[98] (G g) := h_step_25556 98 _
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

theorem aux_lem_25418 : AuxNs5564 := by
  classical
  intro _ aux_sym_5406 G G' hG _ ι _ _ 𝒟 g h_step_24746 p _ K _ _ A hA
  obtain ⟨r, hr, aux_sym_4200, hmem⟩ := aux_lem_15611 aux_sym_5406 𝒟 h_step_24746 hA Finset.univ
  refine ⟨r, fun l => (degreeOf_lt_iff (h_step_24746.pos l)).2 fun a ha =>
    (aux_sym_4200 a ha l).1 (Finset.mem_univ _), ?_⟩
  rw [prod_eq_lem_123]
  refine of_submodule_lem_3 ?_ hmem
  have hcard : (Finset.univ : Finset {l // l ∉ 𝒟.T}).card ≤ g :=
    (Fintype.card_subtype_le _).trans h_step_24746.card_le
  have := (Nat.add_le_add_left (Nat.mul_le_mul_right (g * (g + 2)) hcard) g).trans (aux_le_lem_5447 hG g)
  exact_mod_cast this

end aux_sym_5167.aux_sym_3096.aux_sym_7037
