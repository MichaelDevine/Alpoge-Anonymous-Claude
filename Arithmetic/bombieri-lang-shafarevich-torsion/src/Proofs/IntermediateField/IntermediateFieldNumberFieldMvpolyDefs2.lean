import Proofs.NumberField.NumberFieldPlaceValuation
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom4

namespace AuxNs
open MvPolynomial NumberField Height Filter
noncomputable section

structure AuxNs274 (U : Ultrafilter ℕ) (Φ : Type) [Field Φ] [Algebra aux_sym_7787 Φ] where
  val : ℕ → Φ → aux_sym_7787
  add : ∀ a b, ∀ᶠ n in U, val n (a + b) = val n a + val n b
  mul : ∀ a b, ∀ᶠ n in U, val n (a * b) = val n a * val n b
  const : ∀ c, ∀ᶠ n in U, val n (algebraMap aux_sym_7787 Φ c) = c
  field : ∀ G : Finset Φ, ∃ K : Subfield aux_sym_7787, NumberField K ∧ ∀ u ∈ G, ∀ᶠ n in U, val n u ∈ K

open Classical in
def aux_decl_44 (K : Subfield aux_sym_7787) (c : aux_sym_7787) : K := if h : c ∈ K then ⟨c, h⟩ else 0

theorem eq_of_subfield_lem_4 {K : Subfield aux_sym_7787} {c : aux_sym_7787} (h : c ∈ K) : (aux_decl_44 K c : aux_sym_7787) = c := by simp [aux_decl_44, h]
@[simp] theorem eq_of_subfield_lem_2 {K : Subfield aux_sym_7787} (c : K) : aux_decl_44 K c = c := by simp [aux_decl_44]
theorem aux_lem_7612 (s : Finset aux_sym_7787) : ∃ K : Subfield aux_sym_7787, NumberField K ∧ ∀ c ∈ s, c ∈ K := by
  have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
  have h : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set aux_sym_7787)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact ⟨(IntermediateField.adjoin ℚ (s : Set aux_sym_7787)).toSubfield, { to_finiteDimensional := h },
    fun c hc => IntermediateField.subset_adjoin ℚ (s : Set aux_sym_7787) hc⟩
theorem number_field_of_subfield_lem (K K' : Subfield aux_sym_7787) [NumberField K] [NumberField K'] : NumberField ↥(K ⊔ K') := by
  let E : IntermediateField ℚ aux_sym_7787 := K.toIntermediateField fun q => SubfieldClass.ratCast_mem K q
  let E' : IntermediateField ℚ aux_sym_7787 := K'.toIntermediateField fun q => SubfieldClass.ratCast_mem K' q
  have h1 : FiniteDimensional ℚ E := NumberField.to_finiteDimensional (K := K)
  have h2 : FiniteDimensional ℚ E' := NumberField.to_finiteDimensional (K := K')
  have h : FiniteDimensional ℚ ↥(E ⊔ E') := IntermediateField.finiteDimensional_sup E E'
  have e : (E ⊔ E').toSubfield = K ⊔ K' := IntermediateField.sup_toSubfield E E'
  rw [← e]
  exact { to_finiteDimensional := h }
theorem aux_lem_477 {σ : Type} (K : Subfield aux_sym_7787) (A : MvPolynomial σ aux_sym_7787) (h : ∀ α, A.coeff α ∈ K) :
    ∃ A' : MvPolynomial σ K, map K.subtype A' = A ∧ ∀ m, A.IsHomogeneous m → A'.IsHomogeneous m := by
  obtain ⟨A', hA'⟩ : ∃ A' : MvPolynomial σ K, map K.subtype A' = A := by
    refine ⟨∑ α ∈ A.support, monomial α (aux_decl_44 K (A.coeff α)), ?_⟩
    rw [map_sum]
    conv_rhs => rw [A.as_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [map_monomial, Subfield.coe_subtype, eq_of_subfield_lem_4 (h α)]
  refine ⟨A', hA', fun m hm d hd => hm ?_⟩
  rw [← hA', coeff_map]
  exact (map_ne_zero K.subtype).2 hd

abbrev AuxNs4682 (U : Ultrafilter ℕ) : Type := Germ (U : Filter ℕ) aux_sym_7787

instance h_step_41175 (U : Ultrafilter ℕ) : Algebra aux_sym_7787 (AuxNs4682 U) where
  algebraMap := (Germ.coeRingHom (U : Filter ℕ)).comp (Pi.constRingHom ℕ aux_sym_7787)
  commutes' _ _ := mul_comm _ _
  smul_def' _ x := Germ.inductionOn x fun _ => rfl

theorem aeval_of_mvpoly_lem_19 (U : Ultrafilter ℕ) {ι : Type} (w : ℕ → ι → aux_sym_7787) (A : MvPolynomial ι aux_sym_7787) :
    aeval (fun i => ((fun n => w n i : ℕ → aux_sym_7787) : AuxNs4682 U)) A = ((fun n => eval (w n) A : ℕ → aux_sym_7787) : AuxNs4682 U) := by
  induction A using MvPolynomial.induction_on with
  | C c => simp only [aeval_C, eval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]; rfl

theorem eval_eq_of_mvpoly_lem_40 {ι : Type} {A : MvPolynomial ι aux_sym_7787} {m : ℕ} (h : A.IsHomogeneous m) (c : aux_sym_7787)
    (y : ι → aux_sym_7787) : eval (fun i => c * y i) A = c ^ m * eval y A := aeval_eq_lem_68 h c y

theorem aux_lem_30252 {L κ : Type} [Field L] [Algebra aux_sym_7787 L] {F : IntermediateField aux_sym_7787 L} (y : κ → F)
    (h : F ≤ IntermediateField.adjoin aux_sym_7787 (Set.range fun i => (y i : L))) :
    IntermediateField.adjoin aux_sym_7787 (Set.range y) = ⊤ := by
  refine eq_top_iff.2 fun u _ => ?_
  have e := IntermediateField.adjoin_map aux_sym_7787 (Set.range y) F.val
  rw [← Set.range_comp] at e
  obtain ⟨v, aux_sym_6589, e2⟩ := (e.ge (h u.2) : (u : L) ∈ (IntermediateField.adjoin aux_sym_7787 (Set.range y)).map F.val)
  exact (Subtype.ext e2 : v = u) ▸ aux_sym_6589

namespace AuxNs274
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra aux_sym_7787 Φ] (σ : AuxNs274 U Φ)

theorem aux_lem_319 : ∀ᶠ n in U, σ.val n 1 = 1 := by simpa using σ.const 1
theorem aux_sym_290 : ∀ᶠ n in U, σ.val n 0 = 0 := by simpa using σ.const 0

def auxDef_93 : Φ →ₐ[aux_sym_7787] AuxNs4682 U where
  toFun u := ((fun n => σ.val n u : ℕ → aux_sym_7787) : AuxNs4682 U)
  map_one' := Germ.coe_eq.2 σ.aux_lem_319
  map_mul' a b := Germ.coe_eq.2 (σ.mul a b)
  map_zero' := Germ.coe_eq.2 σ.aux_sym_290
  map_add' a b := Germ.coe_eq.2 (σ.add a b)
  commutes' c := Germ.coe_eq.2 (σ.const c)

theorem aux_eq_lem_77 (a : Φ) : ∀ᶠ n in U, σ.val n (-a) = -σ.val n a := Germ.coe_eq.1 (map_neg σ.auxDef_93 a)
theorem aux_sym_63 (a : Φ) : ∀ᶠ n in U, σ.val n a⁻¹ = (σ.val n a)⁻¹ := Germ.coe_eq.1 (map_inv₀ σ.auxDef_93 a)
theorem aux_lem_531 (a : Φ) (i : ℕ) : ∀ᶠ n in U, σ.val n (a ^ i) = σ.val n a ^ i :=
  Germ.coe_eq.1 (map_pow σ.auxDef_93 a i)
theorem sum_lem_4 {ι : Type} (s : Finset ι) (a : ι → Φ) :
    ∀ᶠ n in U, σ.val n (∑ i ∈ s, a i) = ∑ i ∈ s, σ.val n (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using σ.aux_sym_290
  | insert i s hi ih =>
    filter_upwards [ih, σ.add (a i) (∑ i ∈ s, a i)] with n h1 h2
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h2, h1]
theorem aeval_lem_71 (t : Φ) (p : Polynomial aux_sym_7787) :
    ∀ᶠ n in U, σ.val n (Polynomial.aeval t p) = p.eval (σ.val n t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp, hq, σ.add (Polynomial.aeval t p) (Polynomial.aeval t q)] with n h1 h2 h3
    rw [map_add, h3, h1, h2, Polynomial.eval_add]
  | monomial i c =>
    filter_upwards [σ.mul (algebraMap aux_sym_7787 Φ c) (t ^ i), σ.const c, σ.aux_lem_531 t i] with n h1 h2 h3
    rw [Polynomial.aeval_monomial, h1, h2, h3, Polynomial.eval_monomial]

def aux_sym_289 (K : Subfield aux_sym_7787) : Subfield Φ where
  carrier := {u | ∀ᶠ n in U, σ.val n u ∈ K}
  mul_mem' {a b} ha hb := by
    filter_upwards [ha, hb, σ.mul a b] with n h1 h2 h3 using h3 ▸ mul_mem h1 h2
  one_mem' := σ.aux_lem_319.mono fun n h => h ▸ one_mem K
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb, σ.add a b] with n h1 h2 h3 using h3 ▸ add_mem h1 h2
  zero_mem' := σ.aux_sym_290.mono fun n h => h ▸ zero_mem K
  neg_mem' {a} ha := by
    filter_upwards [ha, σ.aux_eq_lem_77 a] with n h1 h2 using h2 ▸ neg_mem h1
  inv_mem' a ha := by
    filter_upwards [ha, σ.aux_sym_63 a] with n h1 h2 using h2 ▸ inv_mem h1

def aux_sym_2072 (K : Subfield aux_sym_7787) (n : ℕ) (u : Φ) : K := aux_decl_44 K (σ.val n u)

def AuxNs2020 {ι : Type} (y : ι → Φ) (z : ℕ → ι → aux_sym_7787) : Prop :=
  ∀ᶠ n in U, ∃ c : aux_sym_7787, c ≠ 0 ∧ ∀ i, z n i = c * σ.val n (y i)

theorem alg_hom_iff_of_subfield_lem {K : Subfield aux_sym_7787} {c : aux_sym_7787} : algebraMap aux_sym_7787 Φ c ∈ σ.aux_sym_289 K ↔ c ∈ K := by
  refine ⟨fun h => ?_, fun h => (σ.const c).mono fun n e => by rw [e]; exact h⟩
  obtain ⟨n, h1, h2⟩ := (Eventually.and h (σ.const c)).exists
  exact h2 ▸ h1
theorem aux_lem_253 {u : Φ} (hu : u ≠ 0) : ∀ᶠ n in U, σ.val n u ≠ 0 :=
  Ultrafilter.eventually_not.2 fun h => (map_ne_zero σ.auxDef_93).2 hu (Germ.coe_eq.2 h)
theorem aux_sym_10227 {ι : Type} (y : ι → Φ) (A : MvPolynomial ι aux_sym_7787) :
    ∀ᶠ n in U, σ.val n (aeval y A) = eval (fun i => σ.val n (y i)) A :=
  Germ.coe_eq.1 ((comp_aeval_apply y σ.auxDef_93 A).trans (aeval_of_mvpoly_lem_19 U (fun n i => σ.val n (y i)) A))
theorem aux_decl_31 {ι : Type} [Finite ι] (y : ι → Φ) :
    ∀ᶠ n in U, ∀ A : MvPolynomial ι aux_sym_7787, aeval y A = 0 → eval (fun i => σ.val n (y i)) A = 0 := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker (aeval y : MvPolynomial ι aux_sym_7787 →ₐ[aux_sym_7787] Φ))
  filter_upwards [(eventually_all_finset s).2 fun A _ => σ.aux_sym_10227 y A, σ.aux_sym_290] with n h1 h2 A hA
  refine (Submodule.span_le (p := RingHom.ker (eval fun i => σ.val n (y i)))).2 (fun B hB => ?_) (hs.ge hA)
  have h3 : aeval y B = 0 := hs.le (Submodule.subset_span hB)
  have h4 := h1 B hB
  rw [h3, h2] at h4
  exact h4.symm
theorem eventually_aeval_eq_of_mvpoly_lem_7 {K : Subfield aux_sym_7787} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.aux_sym_289 K) (A : MvPolynomial ι K) :
    ∀ᶠ n in U, σ.aux_sym_2072 K n (aeval y (map K.subtype A)) = eval (fun i => σ.aux_sym_2072 K n (y i)) A := by
  have key : ∀ᶠ n in U, eval (fun i => σ.val n (y i)) (map K.subtype A) =
      K.subtype (eval (fun i => σ.aux_sym_2072 K n (y i)) A) := by
    induction A using MvPolynomial.induction_on with
    | C c => exact Eventually.of_forall fun n => by simp
    | add p q hp hq =>
      filter_upwards [hp, hq] with n h1 h2
      simp only [map_add, h1, h2]
    | mul_X p i hp =>
      filter_upwards [hp, hy i] with n h1 h2
      simp only [map_mul, h1, map_X, eval_X]
      rw [Subfield.coe_subtype, aux_sym_2072, eq_of_subfield_lem_4 h2]
  filter_upwards [key, σ.aux_sym_10227 y (map K.subtype A)] with n h1 h2
  rw [aux_sym_2072, h2, h1]
  exact eq_of_subfield_lem_2 _
theorem aeval_lem_10 {K : Subfield aux_sym_7787} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.aux_sym_289 K) (A : MvPolynomial ι ℤ) :
    ∀ᶠ n in U, σ.aux_sym_2072 K n (aeval y A) = aeval (fun i => σ.aux_sym_2072 K n (y i)) A := by
  have h := σ.eventually_aeval_eq_of_mvpoly_lem_7 y hy (map (algebraMap ℤ K) A)
  rw [MvPolynomial.map_map, RingHom.ext_int (K.subtype.comp (algebraMap ℤ K)) (algebraMap ℤ aux_sym_7787), aeval_map_algebraMap] at h
  exact h.mono fun n e => by rw [e, eval_map, aeval_def]
theorem eventually_aeval_eq_of_mvpoly_lem_2 {K : Subfield aux_sym_7787} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.aux_sym_289 K) (A : MvPolynomial ι K) :
    ∀ᶠ n in U, σ.aux_sym_2072 K n (aeval y (map K.subtype A)) = eval (fun i => σ.aux_sym_2072 K n (y i)) A := σ.eventually_aeval_eq_of_mvpoly_lem_7 y hy A
theorem AuxNs2020.aeval_eval_iff_of_mvpoly_lem_2 {σ : AuxNs274 U Φ} {ι : Type} {y : ι → Φ} {z : ℕ → ι → aux_sym_7787} (h : σ.AuxNs2020 y z)
    {A : MvPolynomial ι aux_sym_7787} {r : ℕ} (hA : A.IsHomogeneous r) : aeval y A = 0 ↔ ∀ᶠ n in U, eval (z n) A = 0 := by
  have key : ∀ᶠ n in U, (eval (z n) A = 0 ↔ σ.val n (aeval y A) = 0) := by
    filter_upwards [h, σ.aux_sym_10227 y A] with n ⟨c, hc, e⟩ h2
    rw [show z n = fun i => c * σ.val n (y i) from funext e, eval_eq_of_mvpoly_lem_40 hA, h2, mul_eq_zero,
      or_iff_right (pow_ne_zero _ hc)]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0] at key
    filter_upwards [key, σ.aux_sym_290] with n h1 h2 using h1.2 h2
  · by_contra aux_sym_8036
    obtain ⟨n, h1, h2, h3⟩ := (key.and (h0.and (σ.aux_lem_253 aux_sym_8036))).exists
    exact h3 (h1.1 h2)
theorem tendsto_filter_of_number_field_lem {t : Φ} (ht : Transcendental aux_sym_7787 t) (K : Subfield aux_sym_7787) [NumberField K] (hK : t ∈ σ.aux_sym_289 K) :
    Tendsto (fun n => logHeight₁ (σ.aux_sym_2072 K n t)) U atTop := by
  refine tendsto_atTop.2 fun B => ?_
  have hfin : {x : K | logHeight₁ x ≤ B}.Finite := Northcott.finite_le B
  have h1 : ∀ c : K, ∀ᶠ n in U, σ.aux_sym_2072 K n t ≠ c := fun c => by
    have h0 : t + -algebraMap aux_sym_7787 Φ c ≠ 0 := fun e =>
      ht (by rw [add_neg_eq_zero.1 e]; exact isAlgebraic_algebraMap _)
    filter_upwards [hK, σ.aux_lem_253 h0, σ.add t (-algebraMap aux_sym_7787 Φ c), σ.aux_eq_lem_77 (algebraMap aux_sym_7787 Φ c),
      σ.const c] with n a1 a2 a3 aux_sym_6438 aux_sym_6135 e
    rw [a3, aux_sym_6438, aux_sym_6135, ← e, aux_sym_2072, eq_of_subfield_lem_4 a1, add_neg_cancel] at a2
    exact a2 rfl
  filter_upwards [(eventually_all_finite hfin).2 fun c _ => h1 c] with n hn
  by_contra hlt
  exact hn _ (not_le.1 hlt).le rfl
theorem aux_sym_33 [AuxNs699 aux_sym_7787 Φ] {t : Φ} (ht : Transcendental aux_sym_7787 t) (u : Φ) : ∃ (c : ℝ) (G : Finset Φ),
    ∀ (K : Subfield aux_sym_7787) [NumberField K], (∀ g ∈ G, g ∈ σ.aux_sym_289 K) →
      ∀ᶠ n in U, logHeight₁ (σ.aux_sym_2072 K n u) ≤ c * logHeight₁ (σ.aux_sym_2072 K n t) := by
  classical
  have := aux_lem_3407 ht
  obtain ⟨g, hg, hgu⟩ : IsAlgebraic (Algebra.adjoin aux_sym_7787 {t}) u :=
    IntermediateField.isAlgebraic_adjoin_iff.1 (IsAlgebraic.of_finite _ u)
  have hex : ∀ i : Fin (g.natDegree + 1), ∃ p : Polynomial aux_sym_7787, Polynomial.aeval t p = (g.coeff i : Φ) :=
    fun i => (Algebra.adjoin_singleton_eq_range_aeval aux_sym_7787 t).le (g.coeff i).2
  choose p hp using hex
  have hrel : ∑ i, Polynomial.aeval t (p i) * u ^ (i : ℕ) = 0 := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range] at hgu
    rw [← hgu]
    exact Finset.sum_congr rfl fun i _ => by rw [hp]; rfl
  have hlast : Polynomial.aeval t (p (Fin.last _)) ≠ 0 := by
    rw [hp]
    exact fun e => Polynomial.leadingCoeff_ne_zero.2 hg (Subtype.ext e)
  generalize g.natDegree = d at p hrel hlast
  refine ⟨∑ i, (((p i).natDegree : ℝ) + (p (Fin.last d)).natDegree) + 1, insert t (insert u
    ((Finset.univ.biUnion fun i => (p i).coeffs).image (algebraMap aux_sym_7787 Φ))), fun K _ hG => ?_⟩
  have aux_sym_9582 := hG t (Finset.mem_insert_self _ _)
  have h_step_27856 := hG u (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hex : ∀ i, ∃ q : Polynomial K, q.map K.subtype = p i := fun i => by
    refine (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun j => ?_)
    by_cases h0 : (p i).coeff j = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    · exact ⟨⟨_, σ.alg_hom_iff_of_subfield_lem.1 (hG _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2
          ⟨i, Finset.mem_univ _, Polynomial.coeff_mem_coeffs h0⟩)))))⟩, rfl⟩
  choose q hq using hex
  have aux_sym_8921 : ∀ i, (q i).natDegree = (p i).natDegree := fun i => by
    rw [← hq i, Polynomial.natDegree_map]
  choose C hC using fun i => aux_le_lem_4115 (q i)
  obtain ⟨C0, aux_sym_9176⟩ := sum_ne_zero_lem_27 (K := K) (n := d)
  filter_upwards [aux_sym_9582, h_step_27856, eventually_all.2 fun i => σ.aeval_lem_71 t (p i), σ.aux_lem_253 hlast,
    σ.sum_lem_4 Finset.univ fun i => Polynomial.aeval t (p i) * u ^ (i : ℕ), σ.aux_sym_290,
    eventually_all.2 fun i : Fin (d + 1) => σ.mul (Polynomial.aeval t (p i)) (u ^ (i : ℕ)),
    eventually_all.2 fun i : Fin (d + 1) => σ.aux_lem_531 u i,
    (σ.tendsto_filter_of_number_field_lem ht K aux_sym_9582).eventually_ge_atTop (∑ i, (C i + C (Fin.last d)) + C0)]
    with n a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 aux_sym_6807
  have aux_sym_8407 : ∀ i, K.subtype ((q i).eval (σ.aux_sym_2072 K n t)) = σ.val n (Polynomial.aeval t (p i)) := fun i => by
    rw [a3 i, ← hq i, ← eq_of_subfield_lem_4 a1]
    exact (Polynomial.eval_map_apply K.subtype _).symm
  have aux_sym_6691 : (q (Fin.last d)).eval (σ.aux_sym_2072 K n t) ≠ 0 := fun e => aux_sym_6438 (by rw [← aux_sym_8407, e, map_zero])
  have aux_sym_5404 := aux_sym_9176 (fun i => (q i).eval (σ.aux_sym_2072 K n t)) (σ.aux_sym_2072 K n u) (fun e => aux_sym_6691 (congrFun e _))
    (K.subtype.injective (by
      rw [hrel, aux_sym_1912] at aux_sym_6135
      rw [map_zero, map_sum, aux_sym_6135]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, aux_sym_8407, a7, aux_sym_10581, Subfield.coe_subtype, aux_sym_2072, eq_of_subfield_lem_4 a2]))
  have aux_sym_9087 := (sum_le_lem_42 (fun i => (q i).eval (σ.aux_sym_2072 K n t)) aux_sym_6691).trans (Finset.sum_le_sum
    (g := fun i => (((p i).natDegree : ℝ) + (p (Fin.last d)).natDegree) * logHeight₁ (σ.aux_sym_2072 K n t) +
      (C i + C (Fin.last d))) fun i _ => by
    have c1 := hC i (σ.aux_sym_2072 K n t)
    have c2 := hC (Fin.last d) (σ.aux_sym_2072 K n t)
    have aux_sym_10146 := logHeight₁_mul_le ((q i).eval (σ.aux_sym_2072 K n t)) ((q (Fin.last d)).eval (σ.aux_sym_2072 K n t))⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at aux_sym_10146
    rw [aux_sym_8921] at c1 c2
    linarith)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at aux_sym_9087
  linarith
end AuxNs274

theorem aux_lem_30877 {A : aux_sym_7951 aux_sym_7787 2} (hA : AuxNs781 A) : intermediateFieldMvpolyAevalDef_4 {A} := by
  intro L _ _ y b hb h
  by_contra hlt
  let y' : Fin 2 → IntermediateField.adjoin aux_sym_7787 (Set.range y) := fun j =>
    ⟨y (b.succAbove j), IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩⟩
  have htop : IntermediateField.adjoin aux_sym_7787 (Set.range y') = ⊤ := by
    refine aux_lem_30252 y' (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨i, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove b i with rfl | ⟨j, rfl⟩
    · rw [hb]; exact one_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin aux_sym_7787 (Set.range y')) (IntermediateField.adjoin aux_sym_7787 (Set.range y)) :=
    ⟨fun u => IntermediateField.isAlgebraic_adjoin_iff.1
      (isAlgebraic_algebraMap (⟨u, htop.ge trivial⟩ : IntermediateField.adjoin aux_sym_7787 (Set.range y')))⟩
  have : FaithfulSMul aux_sym_7787 (IntermediateField.adjoin aux_sym_7787 (Set.range y)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have hind : AlgebraicIndependent aux_sym_7787 fun j => y (b.succAbove j) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite aux_sym_7787 y' (by
      rw [Cardinal.mk_fin]
      exact Cardinal.two_le_iff_one_lt.2 (not_le.1 hlt))).1.map' (f := IntermediateField.val _)
      Subtype.val_injective
  let r : Fin 3 → MvPolynomial (Fin 2) aux_sym_7787 := Fin.insertNth b 1 X
  have hr : ∀ (M : Type) [Field M] [Algebra aux_sym_7787 M] (x : Fin 3 → M), x b = 1 →
      aeval (fun j => x (b.succAbove j)) (aeval r A) = aeval x A := fun M _ _ x hx => by
    have e : (fun i => aeval (fun j => x (b.succAbove j)) (r i)) = x := funext fun i => by
      rcases Fin.eq_self_or_eq_succAbove b i with rfl | ⟨j, rfl⟩
      · simp [r, hx]
      · simp [r]
    rw [comp_aeval_apply, e]
  have h0 : aeval r A = 0 := algebraicIndependent_iff.1 hind _ ((hr L y hb).trans (h A rfl))
  refine mul_ne_zero hA.1 (X_ne_zero b) (MvPolynomial.funext fun x => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro hx
  have h1 := hr aux_sym_7787 (fun i => (x b)⁻¹ * x i) (inv_mul_cancel₀ hx)
  rw [h0, map_zero] at h1
  exact (mul_eq_zero.1 (h1.trans (eval_eq_of_mvpoly_lem_40 hA.2 _ x)).symm).resolve_left (pow_ne_zero _ (inv_ne_zero hx))

theorem number_field_subfield_eq_of_intermediate_field_lem (U : Ultrafilter ℕ) (K : Subfield aux_sym_7787) [NumberField K] {ι : Type} (w : ℕ → ι → aux_sym_7787)
    (hw : ∀ n i, w n i ∈ K) (g : AuxNs4682 U)
    (hg : g ∈ IntermediateField.adjoin aux_sym_7787 (Set.range fun i => ((fun n => w n i : ℕ → aux_sym_7787) : AuxNs4682 U))) :
    ∃ (K' : Subfield aux_sym_7787) (f : ℕ → aux_sym_7787), NumberField K' ∧ (f : AuxNs4682 U) = g ∧ ∀ n, f n ∈ K' := by
  induction hg using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨K, _, inferInstance, rfl, fun n => hw n i⟩
  | algebraMap c =>
    obtain ⟨K', h1, h2⟩ := aux_lem_7612 {c}
    exact ⟨K', fun _ => c, h1, rfl, fun _ => h2 c (Finset.mem_singleton_self c)⟩
  | add x y _ _ hx hy =>
    obtain ⟨K1, f1, _, rfl, h1⟩ := hx
    obtain ⟨K2, f2, _, rfl, h2⟩ := hy
    exact ⟨K1 ⊔ K2, f1 + f2, number_field_of_subfield_lem K1 K2, rfl, fun n =>
      add_mem (le_sup_left (a := K1) (h1 n)) (le_sup_right (b := K2) (h2 n))⟩
  | inv x _ hx =>
    obtain ⟨K1, f1, h0, rfl, h1⟩ := hx
    exact ⟨K1, f1⁻¹, h0, rfl, fun n => inv_mem (h1 n)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨K1, f1, _, rfl, h1⟩ := hx
    obtain ⟨K2, f2, _, rfl, h2⟩ := hy
    exact ⟨K1 ⊔ K2, f1 * f2, number_field_of_subfield_lem K1 K2, rfl, fun n =>
      mul_mem (le_sup_left (a := K1) (h1 n)) (le_sup_right (b := K2) (h2 n))⟩

theorem aux_lem_27891 {N : ℕ} (U : Ultrafilter ℕ) (K : Subfield aux_sym_7787) [NumberField K] (z : ℕ → Fin (N + 1) → aux_sym_7787)
    (hK : ∀ n i, z n i ∈ K) (hz : ∀ p : Fin (N + 1) → aux_sym_7787, ∀ᶠ n in U, ∀ c : aux_sym_7787, z n ≠ c • p)
    (W : Set (aux_sym_7951 aux_sym_7787 N)) (hW : mvpolyDef_245 W) (hd : intermediateFieldMvpolyAevalDef_4 W) (h : ∀ᶠ n in U, ∀ A ∈ W, eval (z n) A = 0) :
    ∃ (P : aux_sym_3628 aux_sym_7787 N) (σ : AuxNs274 U P.Φ), σ.AuxNs2020 P.y z := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, ∀ᶠ n in U, z n b ≠ 0 := by
    by_contra hcon
    have h1 : ∀ b, ∀ᶠ n in U, z n b = 0 := fun b =>
      (Ultrafilter.eventually_not.2 fun h => hcon ⟨b, h⟩).mono fun n h => not_not.1 h
    obtain ⟨n, h2, h3⟩ := ((eventually_all.2 h1).and (hz 0)).exists
    exact h3 0 (funext fun i => by simpa using h2 i)
  let w : ℕ → Fin (N + 1) → aux_sym_7787 := fun n i => (z n b)⁻¹ * z n i
  let Y : Fin (N + 1) → AuxNs4682 U := fun i => ((fun n => w n i : ℕ → aux_sym_7787) : AuxNs4682 U)
  have hY : Y b = 1 := Germ.coe_eq.2 (hb.mono fun n h => inv_mul_cancel₀ h)
  let Φ := IntermediateField.adjoin aux_sym_7787 (Set.range Y)
  let y : Fin (N + 1) → Φ := fun i => ⟨Y i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have htop : IntermediateField.adjoin aux_sym_7787 (Set.range y) = ⊤ := aux_lem_30252 y le_rfl
  have aux_sym_6778 : Algebra.trdeg aux_sym_7787 Φ ≤ 1 := hd (AuxNs4682 U) Y b hY fun A hA => by
    obtain ⟨m, hm⟩ := hW A hA
    refine (aeval_of_mvpoly_lem_19 U w A).trans (Germ.coe_eq.2 (h.mono fun n hn => ?_))
    exact (eval_eq_of_mvpoly_lem_40 hm _ _).trans (by rw [hn A hA, mul_zero])
  obtain ⟨i0, aux_sym_8999⟩ : ∃ i, Transcendental aux_sym_7787 (y i) := by
    by_contra hcon
    have h1 : ∀ i, ∃ c : aux_sym_7787, ∀ᶠ n in U, w n i = c := fun i => by
      by_contra h2
      exact hcon ⟨i, aux_iff_lem_63.2 fun c e => h2 ⟨c, Germ.coe_eq.1 (congrArg Subtype.val e)⟩⟩
    choose p hp using h1
    obtain ⟨n, h2, h3, h4⟩ := ((eventually_all.2 hp).and ((hz p).and hb)).exists
    exact h3 (z n b) (funext fun i => by
      rw [Pi.smul_apply, ← h2 i, smul_eq_mul, mul_inv_cancel_left₀ h4])
  have : AuxNs699 aux_sym_7787 Φ := aux_lem_17649 y htop aux_sym_6778 aux_sym_8999
  choose K' f hK' hf hfK using fun u : Φ =>
    number_field_subfield_eq_of_intermediate_field_lem U K w (fun n i => mul_mem (inv_mem (hK n b)) (hK n i)) u.1 u.2
  refine ⟨⟨Φ, y, b, Subtype.ext hY, htop⟩, ⟨fun n u => f u n, fun u v => ?_, fun u v => ?_, fun c => ?_,
    fun G => ?_⟩, ?_⟩
  · exact Germ.coe_eq.1 ((hf (u + v)).trans (congrArg₂ (· + ·) (hf u).symm (hf v).symm))
  · exact Germ.coe_eq.1 ((hf (u * v)).trans (congrArg₂ (· * ·) (hf u).symm (hf v).symm))
  · exact Germ.coe_eq.1 (hf (algebraMap aux_sym_7787 Φ c))
  · induction G using Finset.induction_on with
    | empty => exact ⟨K, inferInstance, fun u hu => absurd hu (Finset.notMem_empty u)⟩
    | insert u G _ ih =>
      obtain ⟨K1, _, h1⟩ := ih
      have := hK' u
      refine ⟨K' u ⊔ K1, number_field_of_subfield_lem _ _, fun v aux_sym_6589 => ?_⟩
      rcases Finset.mem_insert.1 aux_sym_6589 with rfl | aux_sym_6589
      · exact Eventually.of_forall fun n => le_sup_left (a := K' v) (hfK v n)
      · exact (h1 v aux_sym_6589).mono fun n hn => le_sup_right (b := K1) hn
  · filter_upwards [hb, eventually_all.2 fun i => Germ.coe_eq.1 (hf (y i))] with n h1 h2
    refine ⟨z n b, h1, fun i => ?_⟩
    have h3 : f (y i) n = (z n b)⁻¹ * z n i := h2 i
    show z n i = z n b * f (y i) n
    rw [h3, mul_inv_cancel_left₀ h1]

theorem aux_lem_5192 {N : ℕ} {U : Ultrafilter ℕ} (f : aux_sym_328 aux_sym_7787 N) {P' P : aux_sym_3628 aux_sym_7787 N} (σ' : AuxNs274 U P'.Φ) (σ : AuxNs274 U P.Φ)
    {z' z : ℕ → Fin (N + 1) → aux_sym_7787} (h' : σ'.AuxNs2020 P'.y z') (h : σ.AuxNs2020 P.y z)
    (hz : ∀ᶠ n in U, z n = f.aux_sym_387 (z' n)) : Nonempty (Over f P' P) := by
  have key : ∀ᶠ n in U, σ'.val n (f.aux_sym_387 P'.y P.b) ≠ 0 ∧
      ∀ i, σ.val n (P.y i) * σ'.val n (f.aux_sym_387 P'.y P.b) = σ'.val n (f.aux_sym_387 P'.y i) := by
    filter_upwards [h', h, hz, σ.aux_lem_319, eventually_all.2 fun i => σ'.aux_sym_10227 P'.y (f.F i)]
      with n ⟨c', hc', e'⟩ ⟨c, hc, e⟩ a1 a2 a3
    have aux_sym_8407 : ∀ i, c * σ.val n (P.y i) = c' ^ f.d * σ'.val n (f.aux_sym_387 P'.y i) := fun i => by
      rw [← e i, a1, show z' n = fun i => c' * σ'.val n (P'.y i) from funext e', aux_sym_328.aux_sym_387, aux_sym_328.aux_sym_387, a3 i]
      exact eval_eq_of_mvpoly_lem_40 (f.hom i) c' _
    have aux_sym_6691 := aux_sym_8407 P.b
    rw [P.one, a2, mul_one] at aux_sym_6691
    refine ⟨fun h0 => hc (by rw [aux_sym_6691, h0, mul_zero]), fun i => mul_left_cancel₀ (pow_ne_zero f.d hc') ?_⟩
    rw [← aux_sym_8407 i, aux_sym_6691]
    ring
  have aux_sym_8036 : f.aux_sym_387 P'.y P.b ≠ 0 := fun h0 => by
    rw [h0] at key
    obtain ⟨n, h1, h2⟩ := (key.and σ'.aux_sym_290).exists
    exact h1.1 h2
  have hy : ∀ i, σ'.auxDef_93 ((f.aux_sym_387 P'.y P.b)⁻¹ * f.aux_sym_387 P'.y i) = σ.auxDef_93 (P.y i) := fun i => by
    have h1 : σ.auxDef_93 (P.y i) * σ'.auxDef_93 (f.aux_sym_387 P'.y P.b) = σ'.auxDef_93 (f.aux_sym_387 P'.y i) :=
      Germ.coe_eq.2 (key.mono fun n hn => hn.2 i)
    rw [map_mul, map_inv₀, ← h1, mul_comm, mul_inv_cancel_right₀ ((map_ne_zero σ'.auxDef_93).2 aux_sym_8036)]
  have hmem : ∀ u, σ.auxDef_93 u ∈ σ'.auxDef_93.range := fun u => by
    have h1 : IntermediateField.adjoin aux_sym_7787 (Set.range P.y) ≤ σ'.auxDef_93.fieldRange.comap σ.auxDef_93 :=
      IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨_, hy i⟩)
    exact h1 (P.gen.ge trivial)
  choose φ hφ using fun u => (AlgHom.mem_range _).1 (hmem u)
  have inj : Function.Injective σ'.auxDef_93 := σ'.auxDef_93.toRingHom.injective
  exact ⟨⟨{ toFun := φ
            map_one' := inj (by rw [hφ, map_one, map_one])
            map_mul' := fun a b => inj (by rw [hφ, map_mul, map_mul, hφ, hφ])
            map_zero' := inj (by rw [hφ, map_zero, map_zero])
            map_add' := fun a b => inj (by rw [hφ, map_add, map_add, hφ, hφ])
            commutes' := fun c => inj (by rw [hφ, AlgHom.commutes, AlgHom.commutes]) },
    (f.aux_sym_387 P'.y P.b)⁻¹, fun i => inj ((hφ _).trans (hy i).symm)⟩⟩

end
end AuxNs
