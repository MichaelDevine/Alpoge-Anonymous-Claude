module
public import Proofs.WittVector.WittMvpolyPoly42

public section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {p : ℕ}

private theorem aeval_of_mvpoly_lem_11 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {L : Type}
    (y : L → A) (F : MvPolynomial L ℤ) : f (aeval y F) = aeval (fun l => f (y l)) F :=
  comp_aeval_apply y f.toIntAlgHom F

private theorem coeff_aeval_eq_of_witt_lem_2 [Fact p.Prime] {S L : Type} [CommRing S]
    {y y' : L → WittVector p S}
    (h : ∀ l, ∀ i < 2, (y l).coeff i = (y' l).coeff i) (F : MvPolynomial L ℤ) {j : ℕ}
    (hj : j < 2) : (aeval y F).coeff j = (aeval y' F).coeff j := by
  have key : WittVector.truncate 2 (aeval y F) = WittVector.truncate 2 (aeval y' F) := by
    have hy : (fun l => WittVector.truncate 2 (y l)) = fun l => WittVector.truncate 2 (y' l) :=
      funext fun l => TruncatedWittVector.ext fun i => by
        simpa only [WittVector.coeff_truncate] using h l i i.2
    rw [aeval_of_mvpoly_lem_11, aeval_of_mvpoly_lem_11, hy]
  simpa only [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff (⟨j, hj⟩ : Fin 2)) key

private theorem finset_sum_mem_lem_96 [hp : Fact p.Prime] {R : Type} [CommRing R] (a b : R) :
    (p : R) * ∑ i ∈ Finset.Ico 1 p, ((-((p.choose i : ℤ) / p) : ℤ) : R) * (a ^ i * b ^ (p - i)) =
      a ^ p + b ^ p - (a + b) ^ p := by
  have h_step_12338 : ∀ i ∈ Finset.Ico 1 p, (p : R) * (((-((p.choose i : ℤ) / p) : ℤ) : R) *
      (a ^ i * b ^ (p - i))) = -(a ^ i * b ^ (p - i) * p.choose i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hd : (p : ℤ) ∣ p.choose i := by
      exact_mod_cast hp.out.dvd_choose_self (by omega) hi.2
    have hc : (p : R) * (((p.choose i : ℤ) / p : ℤ) : R) = p.choose i := by
      exact_mod_cast congrArg (Int.cast (R := R)) (Int.mul_ediv_cancel' hd)
    rw [Int.cast_neg]
    linear_combination (-(a ^ i * b ^ (p - i))) * hc
  rw [Finset.mul_sum, Finset.sum_congr rfl h_step_12338, add_pow, Finset.sum_range_succ,
    Finset.sum_range_eq_add_Ico _ hp.out.pos, Finset.sum_neg_distrib]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.sub_self, Nat.choose_self,
    Nat.cast_one, one_mul, mul_one]
  ring

private theorem mvpoly_ne_zero_of_prime_lem [hp : Fact p.Prime] {σ : Type} : (p : MvPolynomial σ ℤ) ≠ 0 :=
  Nat.cast_ne_zero.2 hp.out.ne_zero

private theorem coeff_eq_of_witt_lem_3 [Fact p.Prime] {S : Type} [CommRing S] (a b : WittVector p S) :
    (a + b).coeff 1 = a.coeff 1 + b.coeff 1 + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : S) * (a.coeff 0 ^ i * b.coeff 0 ^ (p - i)) := by
  have h : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : MvPolynomial (Fin 2 × ℕ) ℤ) *
        (X (0, 0) ^ i * X (1, 0) ^ (p - i)) := by
    have hW := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
    change bind₁ (WittVector.wittAdd p) _ = _ at hW
    simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
      rename_X, WittVector.wittAdd_zero, map_natCast] at hW
    apply mul_left_cancel₀ (mvpoly_ne_zero_of_prime_lem (p := p))
    rw [mul_add, finset_sum_mem_lem_96]
    linear_combination hW
  rw [WittVector.add_coeff, h]
  simp [WittVector.peval, Function.uncurry]

private theorem coeff_eq_of_witt_lem_2 [Fact p.Prime] {S : Type} [CommRing S] (a b : WittVector p S) :
    (a * b).coeff 1 = a.coeff 0 ^ p * b.coeff 1 + a.coeff 1 * b.coeff 0 ^ p +
      p * (a.coeff 1 * b.coeff 1) := by
  have h : WittVector.wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (0, 1) * X (1, 0) ^ p +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * (X (0, 1) * X (1, 1)) := by
    have hW := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
    change bind₁ (WittVector.wittMul p) _ = _ at hW
    simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
      rename_X, WittVector.wittMul_zero, map_natCast] at hW
    apply mul_left_cancel₀ (mvpoly_ne_zero_of_prime_lem (p := p))
    linear_combination hW
  rw [WittVector.mul_coeff, h]
  simp [WittVector.peval, Function.uncurry]

section degrees
variable {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}

private theorem aux_mem_lem_568 {a b : AuxStruct4 K dep} {g g' : ℝ} (ha : a ∈ submoduleDef_45 p dep K ω g)
    (hb : b ∈ submoduleDef_45 p dep K ω g') : a * b ∈ submoduleDef_45 p dep K ω (g + g') := by
  classical
  rw [submoduleDef_45, mem_restrictSupport_iff] at ha hb ⊢
  intro m hm
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul a b hm)
  have hx' : aux_sym_377 p ω x ≤ g := ha hx
  have hy' : aux_sym_377 p ω y ≤ g' := hb hy
  change aux_sym_377 p ω (x + y) ≤ g + g'
  rw [aux_sym_377, map_add]
  exact add_le_add hx' hy'

private theorem aux_mem_lem_2473 (c : K) {g : ℝ} (hg : 0 ≤ g) : C c ∈ submoduleDef_45 p dep K ω g := by
  classical
  rw [submoduleDef_45, mem_restrictSupport_iff]
  intro m hm
  have hm0 : m = 0 := by
    by_contra h
    exact mem_support_iff.1 hm (by rw [coeff_C, ite_eq_right_iff.2 fun h' => (h h'.symm).elim])
  subst hm0
  change aux_sym_377 p ω 0 ≤ g
  rwa [aux_sym_377, map_zero]

private theorem aux_mem_lem_2330 (v : aux_sym_384 dep) : (X v : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω (ω v.1.1 * aux_sym_3308 p v) := by
  classical
  rw [submoduleDef_45, mem_restrictSupport_iff, support_X]
  intro m hm
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hm
  subst hm
  change aux_sym_377 p ω _ ≤ _
  simp [aux_sym_377, Finsupp.weight_apply]

private theorem aux_mem_lem_748 {a : AuxStruct4 K dep} {g : ℝ} (ha : a ∈ submoduleDef_45 p dep K ω g) (k : ℕ) :
    a ^ k ∈ submoduleDef_45 p dep K ω (k * g) := by
  induction k with
  | zero => simpa using aux_mem_lem_2473 (p := p) (dep := dep) (ω := ω) (1 : K) le_rfl
  | succ k ih =>
    rw [pow_succ]
    convert aux_mem_lem_568 ih ha using 2
    push_cast
    ring

private def AuxNs5315 (ω : ι → ℝ) (g : ℝ) (a : WittVector p (AuxStruct4 K dep)) : Prop :=
  a.coeff 0 ∈ submoduleDef_45 p dep K ω (g / p) ∧ a.coeff 1 ∈ submoduleDef_45 p dep K ω g

private theorem AuxNs5315.mono {g g' : ℝ} {a : WittVector p (AuxStruct4 K dep)}
    (ha : AuxNs5315 ω g a) (h : g ≤ g') : AuxNs5315 ω g' a := by
  have hmono : ∀ {c c' : ℝ}, c ≤ c' → submoduleDef_45 p dep K ω c ≤ submoduleDef_45 p dep K ω c' := fun hc =>
    restrictSupport_mono _ fun m hm => le_trans hm hc
  exact ⟨hmono (div_le_div_of_nonneg_right h (Nat.cast_nonneg p)) ha.1, hmono h ha.2⟩

variable [hp : Fact p.Prime]

private theorem witt_lem_27 (g : ℝ) :
    AuxNs5315 ω g (0 : WittVector p (AuxStruct4 K dep)) := by
  simp [AuxNs5315, WittVector.zero_coeff]

private theorem AuxNs5315.add {g : ℝ} {a b : WittVector p (AuxStruct4 K dep)}
    (ha : AuxNs5315 ω g a) (hb : AuxNs5315 ω g b) : AuxNs5315 ω g (a + b) := by
  refine ⟨by simpa [WittVector.add_coeff_zero] using add_mem ha.1 hb.1, ?_⟩
  rw [coeff_eq_of_witt_lem_3]
  refine add_mem (add_mem ha.2 hb.2) (Submodule.sum_mem _ fun i hi => ?_)
  rw [Finset.mem_Ico] at hi
  rw [← zsmul_eq_mul]
  refine Submodule.smul_of_tower_mem _ _ ?_
  convert aux_mem_lem_568 (aux_mem_lem_748 ha.1 i) (aux_mem_lem_748 hb.1 (p - i)) using 2
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hi.2.le, mul_div_cancel₀ _ hp0]

private theorem AuxNs5315.mul {g g' : ℝ} {a b : WittVector p (AuxStruct4 K dep)}
    (ha : AuxNs5315 ω g a) (hb : AuxNs5315 ω g' b) :
    AuxNs5315 ω (g + g') (a * b) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have aux_sym_5406 : ∀ {c : ℝ} {x : AuxStruct4 K dep}, x ∈ submoduleDef_45 p dep K ω (c / p) → x ^ p ∈ submoduleDef_45 p dep K ω c :=
    fun hx => by simpa [mul_div_cancel₀ _ hp0] using aux_mem_lem_748 hx p
  refine ⟨by simpa [WittVector.mul_coeff_zero, add_div] using aux_mem_lem_568 ha.1 hb.1, ?_⟩
  rw [coeff_eq_of_witt_lem_2, ← nsmul_eq_mul]
  exact add_mem (add_mem (aux_mem_lem_568 (aux_sym_5406 ha.1) hb.2) (aux_mem_lem_568 ha.2 (aux_sym_5406 hb.1)))
    (Submodule.smul_of_tower_mem _ _ (aux_mem_lem_568 ha.2 hb.2))

private theorem witt_lem_61 (c : ℤ) :
    AuxNs5315 ω 0 (c : WittVector p (AuxStruct4 K dep)) := by
  have hc : ∀ j, (c : WittVector p (AuxStruct4 K dep)).coeff j = C ((c : WittVector p K).coeff j) := by
    intro j
    rw [← map_intCast (WittVector.map (p := p) (algebraMap K (AuxStruct4 K dep))), WittVector.map_coeff,
      algebraMap_eq]
  rw [AuxNs5315, hc, hc, zero_div]
  exact ⟨aux_mem_lem_2473 _ le_rfl, aux_mem_lem_2473 _ le_rfl⟩

private theorem AuxNs5315.pow {g : ℝ} {a : WittVector p (AuxStruct4 K dep)}
    (ha : AuxNs5315 ω g a) (k : ℕ) : AuxNs5315 ω (k * g) (a ^ k) := by
  induction k with
  | zero => simpa using witt_lem_61 (p := p) (ω := ω) (dep := dep) 1
  | succ k ih =>
    rw [pow_succ]
    convert ih.mul ha using 2
    push_cast
    ring

private theorem sum_prod_mem_of_witt_lem {α : Type} (s : Finset α) (g : α → ℝ)
    (a : α → WittVector p (AuxStruct4 K dep)) (h : ∀ i ∈ s, AuxNs5315 ω (g i) (a i)) :
    AuxNs5315 ω (∑ i ∈ s, g i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_lem_61 (p := p) (ω := ω) (dep := dep) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end degrees

variable {K ι : Type} [Field K]

private theorem coeff_lem_88 (l : ι) {j : ℕ} (hj : j < 2) :
    (aux_sym_3790 p (fun _ : ι => 2) K l).coeff j = X ⟨(l, j), hj⟩ := by
  simp only [aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte]

variable [hp : Fact p.Prime]

private theorem aux_lem_4842 (τ : ι → ℝ) (l : ι) :
    AuxNs5315 τ (τ l) (aux_sym_3790 p (fun _ : ι => 2) K l) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  refine ⟨?_, ?_⟩
  · rw [coeff_lem_88 l (j := 0) (by norm_num)]
    convert aux_mem_lem_2330 (p := p) (K := K) (ω := τ) (dep := fun _ : ι => 2) ⟨(l, 0), by norm_num⟩
      using 2
    simp [aux_sym_3308]
    field_simp
  · rw [coeff_lem_88 l (j := 1) (by norm_num)]
    convert aux_mem_lem_2330 (p := p) (K := K) (ω := τ) (dep := fun _ : ι => 2) ⟨(l, 1), by norm_num⟩
      using 2
    simp [aux_sym_3308, hp0]

private theorem sum_le_of_mvpoly_lem_5 (τ : ι → ℝ) {c : ℕ} {t : ℝ} (ht : 0 ≤ t) (hτ : ∀ l, τ l ≤ t)
    (f : MvPolynomial ι ℤ) (hc : f.totalDegree ≤ c) {m : ι →₀ ℕ} (hm : m ∈ f.support) :
    ∑ l ∈ m.support, (m l : ℝ) * τ l ≤ c * t :=
  calc ∑ l ∈ m.support, (m l : ℝ) * τ l ≤ ∑ l ∈ m.support, (m l : ℝ) * t :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hτ l) (Nat.cast_nonneg _)
    _ = (m.degree : ℝ) * t := by rw [← Finset.sum_mul, Finsupp.degree_apply, Nat.cast_sum]
    _ ≤ c * t :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (le_totalDegree hm).trans hc) ht

private theorem of_mvpoly_lem_421 (τ : ι → ℝ) {c : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hτ : ∀ l, τ l ≤ t) (f : MvPolynomial ι ℤ) (hc : f.totalDegree ≤ c) :
    AuxNs5315 τ (c * t) (wittMvpolyAevalDef_2 p K f) := by
  classical
  have key : ∀ m ∈ f.support, AuxNs5315 τ (c * t)
      (aeval (aux_sym_3790 p (fun _ : ι => 2) K) (monomial m (f.coeff m))) := by
    intro m hm
    rw [aeval_monomial, algebraMap_int_eq, eq_intCast]
    refine ((witt_lem_61 _).mul (sum_prod_mem_of_witt_lem m.support _ _
      fun l _ => (aux_lem_4842 τ l).pow (m l))).mono ?_
    rw [zero_add]
    exact sum_le_of_mvpoly_lem_5 τ ht hτ f hc hm
  have hf : wittMvpolyAevalDef_2 p K f =
      ∑ m ∈ f.support, aeval (aux_sym_3790 p (fun _ : ι => 2) K) (monomial m (f.coeff m)) := by
    conv_lhs => rw [wittMvpolyAevalDef_2, as_sum f]
    exact map_sum _ _ _
  rw [hf]
  exact Finset.sum_induction _ _ (fun _ _ => AuxNs5315.add) (witt_lem_27 _) key

theorem aux_lem_14488 : mvpolyPrimeCoeffDef_20 := by
  intro p _ K ι _ _ f
  refine ⟨fun c τ t hc ht hτ => of_mvpoly_lem_421 τ ht hτ f hc, ?_,
    fun S _ _ x j hj => ?_⟩
  · have hf := aeval_of_mvpoly_lem_11 (frobenius (AuxStruct4 K fun _ : ι => 2) p)
      (fun l => (aux_sym_3790 p (fun _ : ι => 2) K l).coeff 0) f
    have h0 := aeval_of_mvpoly_lem_11 (WittVector.constantCoeff (p := p) (R := AuxStruct4 K fun _ : ι => 2))
      (aux_sym_3790 p (fun _ : ι => 2) K) f
    simp only [frobenius_def, WittVector.constantCoeff_apply] at hf h0
    rw [aux_sym_9980, wittMvpolyAevalDef_2, h0, hf, aux_sym_2528, ← algebraMap_int_eq, aeval_map_algebraMap]
    rw [show p ^ (2 - 1) = p by norm_num]
    congr 1
  · calc ev K (fun _ : ι => 2) x ((wittMvpolyAevalDef_2 p K f).coeff j)
        = (WittVector.map (ev K (fun _ : ι => 2) x).toRingHom (wittMvpolyAevalDef_2 p K f)).coeff j :=
          (WittVector.map_coeff _ _ _).symm
      _ = (aeval (fun l => WittVector.map (ev K (fun _ : ι => 2) x).toRingHom
            (aux_sym_3790 p (fun _ : ι => 2) K l)) f).coeff j := by rw [wittMvpolyAevalDef_2, aeval_of_mvpoly_lem_11]
      _ = (aeval x f).coeff j := coeff_aeval_eq_of_witt_lem_2 (fun l i hi => by
            rw [WittVector.map_coeff, coeff_lem_88 l hi]
            exact aeval_X (R := K) _ _) f hj

end aux_sym_5167.aux_sym_3096.aux_sym_7037
