module
public import Proofs.Scheme.SchemeSheafNumberField10
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open AlgebraicGeometry CategoryTheory NumberField Module TopologicalSpace aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 AuxNs4790

namespace AuxNs736

private theorem aux_lem_7501 {e e' : ℕ} {ι F : Type} [CommRing F] {t : ι → F} (h : aux_sym_6190 e t)
    (he : e ≤ e') : aux_sym_6190 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, ht⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hc.trans (Nat.pow_le_pow_right two_pos he)⟩, ht⟩

private theorem aux_lem_33502 (n e : ℕ) : {H : MvPolynomial (Fin n) ℤ | aux_sym_388 e H}.Finite := by
  classical
  let S : Finset (Fin n →₀ ℕ) := (Finset.univ : Finset (Fin n → Fin (e + 1))).image
    fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have hS : ∀ H : MvPolynomial (Fin n) ℤ, aux_sym_388 e H → ∀ m ∈ H.support, m ∈ S := by
    intro H hH m hm
    refine Finset.mem_image.2 ⟨fun i => ⟨m i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩
    · exact ((MvPolynomial.le_degreeOf_of_mem_support i hm).trans
        (MvPolynomial.degreeOf_le_totalDegree H i)).trans hH.1
    · ext i
      simp
  have hc : ∀ H : MvPolynomial (Fin n) ℤ, aux_sym_388 e H → ∀ m, |H.coeff m| ≤ 2 ^ e := by
    intro H hH m
    by_cases hm : m ∈ H.support
    · have h1 : (H.coeff m).natAbs ≤ 2 ^ e :=
        (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hH.2
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    · rw [MvPolynomial.notMem_support_iff.1 hm, abs_zero]
      positivity
  let φ : MvPolynomial (Fin n) ℤ → S → ℤ := fun H m => H.coeff m
  refine Set.Finite.of_finite_image (f := φ) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ : S => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨H, hH, rfl⟩
    exact Set.mem_univ_pi.2 fun m => abs_le.1 (hc H hH m)
  · intro H hH H' h_step_47210 h
    ext m
    by_cases hm : m ∈ S
    · exact congrFun h ⟨m, hm⟩
    · rw [MvPolynomial.notMem_support_iff.1 fun h' => hm (hS H hH m h'),
        MvPolynomial.notMem_support_iff.1 fun h' => hm (hS H' h_step_47210 m h')]

private theorem aux_lem_14694 (h_step_35767 : auxDef_13547) {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ}
    (𝒜 : V.AuxStruct20 q s) : ∃ g, 𝒜.AuxNs32 g := by
  choose e he using fun i j => (h_step_35767 k V 𝒜.τ 𝒜.independent).1 (𝒜.t i j)
  refine ⟨q + s + ∑ i, ∑ j, e i j, by omega, fun i j => aux_lem_7501 (he i j) ?_⟩
  calc e i j ≤ ∑ j, e i j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, e i j :=
      Finset.single_le_sum (f := fun i => ∑ j, e i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ _ := by omega

private theorem mvpoly_aeval_ne_zero_of_number_field_lem_2 (h_step_50695 : AuxNs965) {k : Type} [Field k] [NumberField k] (V : AuxNs4790 k)
    {n : ℕ} (τ : Fin n → V.K) (hτ : AlgebraicIndependent ℚ τ) (e : ℕ) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ x ∉ Z, ∀ H : MvPolynomial (Fin n) ℤ, H ≠ 0 → aux_sym_388 e H → AuxNs5534 x (MvPolynomial.aeval τ H) := by
  obtain ⟨Z, aux_sym_5944, h⟩ := (h_step_50695 k V).1 ((fun H => MvPolynomial.aeval τ H) '' {H | H ≠ 0 ∧ aux_sym_388 e H})
    (((aux_lem_33502 n e).subset fun H hH => hH.2).image _) (by
      rintro ⟨H, ⟨hH, -⟩, h0⟩
      apply hH
      have h1 : MvPolynomial.aeval τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
        rw [MvPolynomial.aeval_map_algebraMap]
        exact h0
      exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
        ((hτ.eq_zero_of_aeval_eq_zero _ h1).trans (map_zero _).symm))
  exact ⟨Z, aux_sym_5944, fun x hx H hH he => h x hx _ ⟨H, ⟨hH, he⟩, rfl⟩⟩

private theorem sum_eq_lem_214 {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] {ι : Type} [Fintype ι] (g : ι → X.functionField) (hg : ∀ j, ∀ x ∈ U, AuxNs1037 x (g j))
    (hu : ∀ x ∈ U, ∃ j, g j ≠ 0 ∧ AuxNs1037 x (g j)⁻¹) :
    ∃ c : ι → X.functionField, (∀ j, ∀ x ∈ U, AuxNs1037 x (c j)) ∧ ∑ j, c j * g j = 1 := by
  choose s hs using fun j => (aux_sym_9764 hU (g j)).2 (hg j)
  by_cases hI : Ideal.span (Set.range s) = ⊤
  · have h1 : (1 : Γ(X, U)) ∈ Ideal.span (Set.range s) := hI ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    refine ⟨fun j => X.germToFunctionField U (c j),
      fun j => (aux_sym_9764 hU _).1 ⟨c j, rfl⟩, ?_⟩
    have h2 := congrArg (X.germToFunctionField U) hc
    simpa [map_sum, map_mul, hs] using h2
  · obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
    obtain ⟨j, hj0, hj⟩ := hu _ (aux_mem_lem_2780 hU ⟨m, hm.isPrime⟩)
    obtain ⟨a, ha, b, hb⟩ := (aux_iff_lem_1551 hU ⟨m, hm.isPrime⟩ _).1 hj
    exfalso
    apply ha
    have hab : a = b * s j := by
      apply Scheme.germToFunctionField_injective X U
      rw [map_mul, hb, hs j, inv_mul_cancel_right₀ hj0]
    rw [hab]
    exact m.mul_mem_left _ (hIm (Ideal.subset_span ⟨j, rfl⟩))

section Values
variable {k : Type} [Field k] {V : AuxNs4790 k} {F : Type} [Field F] [Algebra k F] (P : V.AuxStruct13 F)

private theorem aeval_eq_lem_55 {ι : Type} (y : ι → V.K) (hy : ∀ i, AuxNs1037 P.pt (y i))
    (H : MvPolynomial ι ℤ) : AuxNs1037 P.pt (MvPolynomial.aeval y H) ∧
      P.aux_sym_42 (MvPolynomial.aeval y H) = MvPolynomial.aeval (P.aux_sym_42 ∘ y) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : (MvPolynomial.aeval y (MvPolynomial.C a) : V.K) = algebraMap k V.K (a : k) := by simp
    refine ⟨h ▸ alg_hom_lem_211 _ _, ?_⟩
    rw [h, P.aux_lem_450]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.aux_lem_4782 hp.1 hr.1, hp.2, hr.2]
    exact ⟨(aux_sym_5398 P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.aux_lem_10141 hp.1 (hy i), hp.2]
    exact ⟨(aux_sym_5398 P.pt).mul_mem hp.1 (hy i), rfl⟩

private theorem aux_lem_32152 : P.aux_sym_42 1 = 1 := by
  have h := P.aux_lem_450 1
  rwa [map_one, map_one] at h

private theorem sum_lem_261 {ι : Type} (s : Finset ι) (f : ι → V.K) (hf : ∀ j, AuxNs1037 P.pt (f j)) :
    AuxNs1037 P.pt (∑ j ∈ s, f j) ∧ P.aux_sym_42 (∑ j ∈ s, f j) = ∑ j ∈ s, P.aux_sym_42 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := P.aux_lem_450 0
    rw [map_zero, map_zero] at h
    exact ⟨(aux_sym_5398 P.pt).zero_mem, by simpa using h⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, P.aux_lem_4782 (hf j) ih.1, ih.2]
    exact ⟨(aux_sym_5398 P.pt).add_mem (hf j) ih.1, rfl⟩

end Values

section Norms
variable (hPL : AuxNs1230) {F : Type} [Field F] [NumberField F]
include hPL

private theorem norm_eq_lem_7 (w : aux_sym_9762 F) : w.norm 1 = 1 := by
  have h := (hPL F).1 w 1 1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero (h.2.2.2.1.1 h0)
  have h1 := h.1
  rw [mul_one] at h1
  exact mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm)

private theorem norm_eq_zero_lem (w : aux_sym_9762 F) : w.norm 0 = 0 := ((hPL F).1 w 0 0).2.2.2.1.2 rfl

private theorem norm_sum_le_lem (w : aux_sym_9762 F) {ι : Type} (s : Finset ι) (z : ι → F) (T : ℝ)
    (hz : ∀ j ∈ s, w.norm (z j) ≤ T) (hT : 0 ≤ T) : w.norm (∑ j ∈ s, z j) ≤ w.bound 2 ^ s.card * T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [norm_eq_zero_lem hPL w] using hT
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, pow_succ]
    have hb : 1 ≤ w.bound 2 := ((hPL F).2.1 w 2 2).1
    have h1 := ((hPL F).1 w (z j) (∑ i ∈ s, z i)).2.2.2.2
    have ih' := ih fun i hi => hz i (Finset.mem_insert_of_mem hi)
    have h_step_281 := hz j (Finset.mem_insert_self j s)
    have hp : 1 ≤ w.bound 2 ^ s.card := one_le_pow₀ hb
    calc _ ≤ w.bound 2 * max (w.norm (z j)) (w.norm (∑ i ∈ s, z i)) := h1
      _ ≤ w.bound 2 * (w.bound 2 ^ s.card * T) := by
        gcongr
        exact max_le (h_step_281.trans (le_mul_of_one_le_left hT hp)) ih'
      _ = _ := by ring

private theorem aux_lem_19031 (w : aux_sym_9762 F) : w.bound 1 = 1 := by
  have h := ((hPL F).2.1 w 1 1)
  rw [mul_one] at h
  have h0 : w.bound 1 ≠ 0 := by linarith [h.1]
  exact mul_right_cancel₀ h0 (h.2.1.symm.trans (one_mul _).symm)

private theorem aux_lem_10955 (w : aux_sym_9762 F) (N : ℕ+) (m : ℕ) : w.bound (N ^ m) = w.bound N ^ m := by
  induction m with
  | zero => simpa using aux_lem_19031 hPL w
  | succ m ih => rw [pow_succ, ((hPL F).2.1 w _ _).2.1, ih, pow_succ]

private theorem aux_le_lem_6726 (w : aux_sym_9762 F) {N N' : ℕ+} (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨c, rfl⟩ := h
  rw [((hPL F).2.1 w N c).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hPL F).2.1 w N c).1) ((hPL F).2.1 w c N).1

end Norms

private theorem log_le_lem_238 {L y S β β₂ : ℝ} {M : ℕ} (hy : 0 < y) (hβ : 1 ≤ β) (h_step_44594 : 1 ≤ β₂)
    (hl : |L + Real.log y| ≤ Real.log β) (aux_sym_10764 : S * y ≤ β) (aux_sym_8976 : 1 ≤ β₂ ^ M * (β * (S * y))) :
    0 < S ∧ |L - Real.log S| ≤ Real.log (β₂ ^ M * β ^ 3) := by
  have h_step_20614 : 1 ≤ β₂ ^ M := one_le_pow₀ h_step_44594
  have h_step_2653 : 0 < S * y := by
    by_contra h
    push_neg at h
    have : β₂ ^ M * (β * (S * y)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos (by linarith) h)
    linarith
  have hS : 0 < S := pos_of_mul_pos_left h_step_2653 hy.le
  refine ⟨hS, ?_⟩
  have aux_sym_5417 : Real.log S = Real.log (S * y) - Real.log y := by
    rw [Real.log_mul hS.ne' hy.ne']
    ring
  have hu : Real.log (S * y) ≤ Real.log β := Real.log_le_log h_step_2653 aux_sym_10764
  have hd : 0 < β₂ ^ M * β := by positivity
  have hl' : 0 ≤ Real.log (β₂ ^ M * β) + Real.log (S * y) := by
    rw [← Real.log_mul hd.ne' h_step_2653.ne']
    exact Real.log_nonneg (by rw [mul_assoc]; exact aux_sym_8976)
  have h_step_36946 : 0 ≤ Real.log β := Real.log_nonneg hβ
  have h_step_33150 : 0 ≤ (M : ℝ) * Real.log β₂ := mul_nonneg (Nat.cast_nonneg M) (Real.log_nonneg h_step_44594)
  have e1 : Real.log (β₂ ^ M * β ^ 3) = M * Real.log β₂ + 3 * Real.log β := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have e2 : Real.log (β₂ ^ M * β) = M * Real.log β₂ + Real.log β := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [e2] at hl'
  rw [e1, aux_sym_5417]
  rw [abs_le] at hl ⊢
  constructor <;> linarith [hl.1, hl.2]

private theorem aux_lem_23328 {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ} (𝒜 : V.AuxStruct20 q s)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (w : aux_sym_9762 F)
    (hP : ∀ i, P.pt ∈ (𝒜.U i).1) : ∃ i, 𝒜.auxDef_13083 P w i := by
  let m : Fin (q + 1) → ℝ := fun i => max 1 (⨆ j, w.norm (P.aux_sym_42 (𝒜.t i j)))
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  refine ⟨i, hP i, fun i' _ B hB hB' j => ?_⟩
  have h1 : m i' ≤ B := max_le hB (Real.iSup_le hB' (zero_le_one.trans hB))
  exact (le_ciSup (f := fun j => w.norm (P.aux_sym_42 (𝒜.t i j))) (Set.finite_range _).bddAbove j).trans
    ((le_max_right _ _).trans ((hi i' (Finset.mem_univ _)).trans h1))

private theorem norm_log_le_of_number_field_lem_5 (hPL : AuxNs1230) {k : Type} [Field k] {V : AuxNs4790 k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (l : V.AuxNs5602) {M : ℕ} (σ : Fin M → V.K) (P : V.AuxStruct13 F) (w : aux_sym_9762 F)
    (a : V.K) (c : Fin M → V.K) (aux_sym_2733 : ℕ+) (hσ : ∀ j, AuxNs1037 P.pt (σ j)) (ha : AuxNs5534 P.pt a)
    (hc : ∀ j, AuxNs1037 P.pt (c j)) (hsum : ∑ j, c j * (σ j * a) = 1)
    (hl : |l F P w + Real.log (w.norm (P.aux_sym_42 a))| ≤ Real.log (w.bound aux_sym_2733))
    (aux_sym_10764 : ∀ j, w.norm (P.aux_sym_42 (σ j * a)) ≤ w.bound aux_sym_2733) (hcb : ∀ j, w.norm (P.aux_sym_42 (c j)) ≤ w.bound aux_sym_2733) :
    0 < ⨆ j, w.norm (P.aux_sym_42 (σ j)) ∧
      |l F P w - Real.log (⨆ j, w.norm (P.aux_sym_42 (σ j)))| ≤ Real.log (w.bound (2 ^ M * aux_sym_2733 ^ 3)) := by
  have aux_sym_8186 := (hPL F).1 w
  have hβ : 1 ≤ w.bound aux_sym_2733 := ((hPL F).2.1 w aux_sym_2733 1).1
  have h_step_44594 : 1 ≤ w.bound 2 := ((hPL F).2.1 w 2 1).1
  have hy0 : P.aux_sym_42 a ≠ 0 := P.aux_sym_6882.2 ha
  have hy : 0 < w.norm (P.aux_sym_42 a) :=
    lt_of_le_of_ne (aux_sym_8186 (P.aux_sym_42 a) 0).2.2.1 (fun h => hy0 ((aux_sym_8186 (P.aux_sym_42 a) 0).2.2.2.1.1 h.symm))
  have hnorm : ∀ j, w.norm (P.aux_sym_42 (σ j * a)) = w.norm (P.aux_sym_42 (σ j)) * w.norm (P.aux_sym_42 a) := fun j => by
    rw [P.aux_lem_10141 (hσ j) ha.2.1, (aux_sym_8186 _ _).1]
  have h_step_16336 : ∀ j, w.norm (P.aux_sym_42 (σ j)) ≤ ⨆ j, w.norm (P.aux_sym_42 (σ j)) :=
    fun j => le_ciSup (f := fun j => w.norm (P.aux_sym_42 (σ j))) (Set.finite_range _).bddAbove j
  have hS0 : 0 ≤ ⨆ j, w.norm (P.aux_sym_42 (σ j)) := Real.iSup_nonneg fun j => (aux_sym_8186 _ 0).2.2.1
  have h_step_46294 : (⨆ j, w.norm (P.aux_sym_42 (σ j))) * w.norm (P.aux_sym_42 a) ≤ w.bound aux_sym_2733 :=
    (le_div_iff₀ hy).1 (Real.iSup_le (fun j => (le_div_iff₀ hy).2 (hnorm j ▸ aux_sym_10764 j))
      (div_nonneg (zero_le_one.trans hβ) hy.le))
  have aux_sym_8976 : 1 ≤ w.bound 2 ^ M * (w.bound aux_sym_2733 * ((⨆ j, w.norm (P.aux_sym_42 (σ j))) * w.norm (P.aux_sym_42 a))) := by
    have hreg : ∀ j, AuxNs1037 P.pt (c j * (σ j * a)) :=
      fun j => (aux_sym_5398 P.pt).mul_mem (hc j) ((aux_sym_5398 P.pt).mul_mem (hσ j) ha.2.1)
    have h1 := (sum_lem_261 P Finset.univ _ hreg).2
    rw [hsum, aux_lem_32152] at h1
    have h2 := norm_sum_le_lem hPL w Finset.univ (fun j => P.aux_sym_42 (c j * (σ j * a)))
      (w.bound aux_sym_2733 * ((⨆ j, w.norm (P.aux_sym_42 (σ j))) * w.norm (P.aux_sym_42 a))) (fun j _ => by
        rw [P.aux_lem_10141 (hc j) ((aux_sym_5398 P.pt).mul_mem (hσ j) ha.2.1), (aux_sym_8186 _ _).1, hnorm j]
        exact mul_le_mul (hcb j) (mul_le_mul_of_nonneg_right (h_step_16336 j) hy.le)
          (mul_nonneg (aux_sym_8186 _ 0).2.2.1 hy.le) (zero_le_one.trans hβ)) (by positivity)
    rw [← h1, norm_eq_lem_7 hPL w, Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  have h := log_le_lem_238 hy hβ h_step_44594 hl h_step_46294 aux_sym_8976
  rw [((hPL F).2.1 w _ _).2.1, aux_lem_10955 hPL w, aux_lem_10955 hPL w]
  exact h

private theorem finrank_log_le_of_number_field_lem_9 (hPL : AuxNs1230) {k : Type} [Field k] [NumberField k] {F : Type} [Field F]
    [NumberField F] [Algebra k F] {M : ℕ} (x : Fin M → F) (lam : aux_sym_9762 F → ℝ) (N : ℕ+)
    (h : ∀ w, 0 < ⨆ j, w.norm (x j) ∧ |lam w - Real.log (⨆ j, w.norm (x j))| ≤ Real.log (w.bound N)) :
    |(∑ᶠ w, lam w) / finrank k F - Height.logHeight x / finrank k F| ≤ 2 * finrank ℚ k * Real.log (N : ℕ) := by
  classical
  have aux_sym_8186 := hPL F
  obtain ⟨aux_sym_3336, hj0⟩ : ∃ j, x j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have w : aux_sym_9762 F := Sum.inl (Classical.arbitrary _)
    have h0 : (⨆ j, w.norm (x j)) ≤ 0 :=
      Real.iSup_le (fun j => by rw [hcon j, norm_eq_zero_lem hPL w]) le_rfl
    linarith [(h w).1]
  have hx : x ≠ 0 := fun h0 => hj0 (congrFun h0 aux_sym_3336)
  have h_step_39743 : (Function.support fun w : aux_sym_9762 F => Real.log (⨆ j, w.norm (x j))).Finite := by
    have hE : ∀ j, {w : aux_sym_9762 F | x j ≠ 0 ∧ w.norm (x j) ≠ 1}.Finite := fun j => by
      by_cases hj : x j = 0
      · simp [hj]
      · exact (aux_sym_8186.2.2.1 (x j) hj).1.subset fun w hw => hw.2
    refine (Set.finite_iUnion hE).subset fun w hw => ?_
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_not] at hno
    have hle : ∀ j, w.norm (x j) ≤ 1 := fun j => by
      by_cases hj : x j = 0
      · rw [hj, norm_eq_zero_lem hPL w]
        exact zero_le_one
      · exact (hno j hj).le
    have h1 : (⨆ j, w.norm (x j)) = 1 := le_antisymm (Real.iSup_le hle zero_le_one)
      (le_ciSup_of_le (f := fun j => w.norm (x j)) (Set.finite_range _).bddAbove aux_sym_3336 (hno aux_sym_3336 hj0).ge)
    exact hw (by simp only [h1, Real.log_one])
  have aux_sym_6804 : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hB := (aux_sym_8186.2.2.1 _ aux_sym_6804).1
  have h_step_37778 : ∀ w : aux_sym_9762 F, w ∉ {w : aux_sym_9762 F | w.norm ((N : ℕ) : F) ≠ 1} → Real.log (w.bound N) = 0 := by
    intro w hw
    simp only [Set.mem_setOf_eq, not_not] at hw
    simp [aux_sym_9762.bound, hw]
  set d : aux_sym_9762 F → ℝ := fun w => lam w - Real.log (⨆ j, w.norm (x j)) with hd
  have h_step_33835 : Function.support d ⊆ hB.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset]
    by_contra hno
    have := (h w).2
    rw [h_step_37778 w hno] at this
    exact hw (abs_nonpos_iff.1 this)
  have h_step_12549 : (Function.support fun w : aux_sym_9762 F => Real.log (w.bound N)) ⊆ hB.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset]
    by_contra hno
    exact hw (h_step_37778 w hno)
  have hsplit : (∑ᶠ w, lam w) = (∑ᶠ w, d w) + ∑ᶠ w : aux_sym_9762 F, Real.log (⨆ j, w.norm (x j)) := by
    rw [← finsum_add_distrib ((hB.toFinset.finite_toSet).subset h_step_33835) h_step_39743]
    exact finsum_congr fun w => by simp [hd]
  have hsum : |∑ᶠ w, d w| ≤ 2 * finrank ℚ F * Real.log (N : ℕ) := by
    rw [← aux_sym_8186.2.2.2.1 N, finsum_eq_sum_of_support_subset _ h_step_33835, finsum_eq_sum_of_support_subset _ h_step_12549]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => (h w).2)
  rw [aux_sym_8186.2.2.2.2 (Fin M) x hx, hsplit, ← sub_div, add_sub_cancel_right, abs_div, Nat.abs_cast]
  have h_step_33088 : 0 ≤ Real.log (N : ℕ) := Real.log_nonneg (by exact_mod_cast N.one_le)
  rcases Nat.eq_zero_or_pos (finrank k F) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    refine hsum.trans (le_of_eq ?_)
    rw [← Module.finrank_mul_finrank ℚ k F]
    push_cast
    ring

end AuxNs736

open AuxNs736 in
theorem aux_lem_18452 : AuxNs736 := by
  intro hPL h_step_6701 h_step_35767 h_step_55255 h_step_28534 h_step_50695 G hBC k _ _ V A l M σ hl hσ h_step_2752
  obtain ⟨q, s, 𝒜, aux_sym_8036, hA⟩ := h_step_6701 k V Unit fun _ => A
  choose a ha using hA ()
  obtain ⟨g, hg⟩ := aux_lem_14694 h_step_35767 𝒜
  have h_step_25537 : ∀ x, x ∉ A.aux_decl_382 → AuxNs5534 x (A.eqn x) := fun x hx => not_not.1 hx
  have h_step_2030 : ∀ i j x, σ j * a i = σ j * A.eqn x * (a i / A.eqn x) := fun i j x => by
    have he := A.aux_ne_zero_lem_859 x
    field_simp
  have h_step_35766 : ∀ i j, ∀ x ∈ (𝒜.U i).1, AuxNs1037 x (σ j * a i) := fun i j x hx => by
    rw [h_step_2030 i j x]
    have h := hσ j x
    rw [pow_one] at h
    exact (aux_sym_5398 x).mul_mem h (ha i x hx).2.1
  have hunit : ∀ i, ∀ x ∈ (𝒜.U i).1, ∃ j, σ j * a i ≠ 0 ∧ AuxNs1037 x (σ j * a i)⁻¹ := fun i x hx => by
    obtain ⟨j, hj⟩ := h_step_2752 x
    have h := hj.mul (ha i x hx)
    rw [← h_step_2030 i j x] at h
    exact ⟨j, h.1, h.2.2⟩
  have aux_sym_11019 : ∀ i, ∃ c : Fin M → V.K, (∀ j, ∀ x ∈ (𝒜.U i).1, AuxNs1037 x (c j)) ∧
      ∑ j, c j * (σ j * a i) = 1 := fun i => by
    obtain ⟨x, hx⟩ := aux_sym_8036 i
    have : Nonempty (𝒜.U i).1 := ⟨⟨x, hx⟩⟩
    exact sum_eq_lem_214 (𝒜.U i).2 (fun j => σ j * a i) (h_step_35766 i) (hunit i)
  choose c hc h_step_48676 using aux_sym_11019
  choose aux_sym_10678 hN1 using fun i => h_step_28534 k V A l (𝒜.U i) (a i) s (𝒜.t i) hl (ha i) (𝒜.aux_sym_9165 i)
    (aux_decl_18 (G g))
  choose N2 hN2 using fun i j => h_step_55255 k V (Fin s) (𝒜.t i) (σ j * a i) ((𝒜.aux_sym_9165 i _).1 (h_step_35766 i j))
    (aux_decl_18 (G g))
  choose aux_sym_5246 aux_sym_4271 using fun i j => h_step_55255 k V (Fin s) (𝒜.t i) (c i j) ((𝒜.aux_sym_9165 i _).1 (hc i j))
    (aux_decl_18 (G g))
  obtain ⟨aux_sym_2733, h_step_16038⟩ : ∃ aux_sym_2733 : ℕ+, aux_sym_2733 = ∏ i, (aux_sym_10678 i * ∏ j, (N2 i j * aux_sym_5246 i j)) := ⟨_, rfl⟩
  have aux_sym_1538 : ∀ i, aux_sym_10678 i ∣ aux_sym_2733 := fun i => h_step_16038 ▸
    (dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem (fun i => aux_sym_10678 i * ∏ j, (N2 i j * aux_sym_5246 i j)) (Finset.mem_univ i))
  have h_step_17125 : ∀ i j, N2 i j * aux_sym_5246 i j ∣ aux_sym_2733 := fun i j => h_step_16038 ▸
    (Finset.dvd_prod_of_mem (fun j => N2 i j * aux_sym_5246 i j) (Finset.mem_univ j)).trans ((dvd_mul_left _ _).trans
      (Finset.dvd_prod_of_mem (fun i => aux_sym_10678 i * ∏ j, (N2 i j * aux_sym_5246 i j)) (Finset.mem_univ i)))
  obtain ⟨aux_sym_10725, aux_sym_1266, h_step_46196⟩ := (h_step_50695 k V).2.1 A
  obtain ⟨aux_sym_8725, h_step_52626, h_step_3137⟩ := mvpoly_aeval_ne_zero_of_number_field_lem_2 h_step_50695 V 𝒜.τ 𝒜.independent (G g)
  let aux_sym_8426 : Fin (q + 1) → Closeds V.X := fun i => ⟨((𝒜.U i).1 : Set V.X)ᶜ, (𝒜.U i).1.isOpen.isClosed_compl⟩
  have hZ2 : ∀ i, aux_sym_8426 i ≠ ⊤ := fun i h => by
    obtain ⟨x, hx⟩ := aux_sym_8036 i
    have hx' : x ∈ (aux_sym_8426 i : Set V.X) := by
      rw [h, Closeds.coe_top]
      trivial
    exact hx' hx
  obtain ⟨Z, aux_sym_5944, h_step_43784⟩ := (h_step_50695 k V).2.2 (Option (Option (Fin (q + 1))))
    (fun o => o.elim aux_sym_10725 fun o' => o'.elim aux_sym_8725 aux_sym_8426) (by rintro (_ | _ | i); exacts [aux_sym_1266, h_step_52626, hZ2 i])
  refine ⟨Z, 2 ^ M * aux_sym_2733 ^ 3, 2 * finrank ℚ k * Real.log ((2 ^ M * aux_sym_2733 ^ 3 : ℕ+) : ℕ), aux_sym_5944, ?_⟩
  intro F _ _ _ P h_step_8033
  have hmem : ∀ i, P.pt ∈ (𝒜.U i).1 := fun i => by
    by_contra h
    exact h_step_8033 (h_step_43784 (some (some i)) h)
  have hsupp : P.pt ∉ A.aux_decl_382 := fun h => h_step_8033 (h_step_43784 none (h_step_46196 h))
  have hgen : ¬ aux_sym_6190 (G g) (P.aux_sym_42 ∘ 𝒜.τ) := by
    rintro ⟨H, h_step_8519, h_step_53716, hH⟩
    have hu := h_step_3137 P.pt (fun h => h_step_8033 (h_step_43784 (some none) h)) H h_step_8519 h_step_53716
    have hτ : ∀ b, AuxNs1037 P.pt (𝒜.τ b) :=
      fun b => (𝒜.aux_sym_9165 0 _).2 (Algebra.subset_adjoin ⟨_, rfl⟩) _ (hmem 0)
    exact (P.aux_sym_6882.2 hu) ((aeval_eq_lem_55 P 𝒜.τ hτ H).2.trans hH)
  have h_step_6270 := (hBC g k V q s 𝒜 hg F P hmem).resolve_left hgen
  have hE := h_step_25537 _ hsupp
  have h_step_52280 : ∀ j, AuxNs1037 P.pt (σ j) := fun j => by
    have h := (aux_sym_5398 P.pt).mul_mem (hσ j P.pt) hE.2.2
    rwa [pow_one, mul_inv_cancel_right₀ (A.aux_ne_zero_lem_859 _)] at h
  have h_step_12597 : ∀ w : aux_sym_9762 F, 0 < ⨆ j, w.norm (P.aux_sym_42 (σ j)) ∧
      |l F P w - Real.log (⨆ j, w.norm (P.aux_sym_42 (σ j)))| ≤ Real.log (w.bound (2 ^ M * aux_sym_2733 ^ 3)) := by
    intro w
    obtain ⟨i, hi⟩ := aux_lem_23328 𝒜 P w hmem
    have hti := h_step_6270 w i hi
    have h_step_29658 : ∀ j, AuxNs1037 P.pt (𝒜.t i j) :=
      fun j => (𝒜.aux_sym_9165 i _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ (hmem i)
    have hau : AuxNs5534 P.pt (a i) := by
      have h := (ha i _ (hmem i)).mul hE
      rwa [div_mul_cancel₀ _ (A.aux_ne_zero_lem_859 _)] at h
    have hpos : 0 < w.bound aux_sym_2733 := zero_lt_one.trans_le ((hPL F).2.1 w aux_sym_2733 1).1
    refine norm_log_le_of_number_field_lem_5 hPL l σ P w (a i) (c i) aux_sym_2733 h_step_52280 hau (fun j => hc i j _ (hmem i)) (h_step_48676 i) ?_
      (fun j => ?_) (fun j => ?_)
    · exact (hN1 i F P w (hmem i) hsupp hti).trans
        (Real.log_le_log (zero_lt_one.trans_le ((hPL F).2.1 w _ 1).1) (aux_le_lem_6726 hPL w (aux_sym_1538 i)))
    · exact (hN2 i j F P w h_step_29658 hti).2.trans
        (aux_le_lem_6726 hPL w ((dvd_mul_right _ _).trans (h_step_17125 i j)))
    · exact (aux_sym_4271 i j F P w h_step_29658 hti).2.trans
        (aux_le_lem_6726 hPL w ((dvd_mul_left _ _).trans (h_step_17125 i j)))
  exact ⟨fun w => (h_step_12597 w).2, finrank_log_le_of_number_field_lem_9 hPL (P.aux_sym_42 ∘ σ) (l F P) _ h_step_12597⟩

end aux_sym_5167.AuxNs416
