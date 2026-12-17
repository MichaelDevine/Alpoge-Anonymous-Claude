import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs
import Proofs.Galois.GaloisIntermediateFieldValuationEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial IntermediateField Filter AuxNs ENNReal
noncomputable section

theorem aux_sym_10109.aeval_mem_of_intermediate_field_mvpoly_lem_4 {ι : Type} (K : IntermediateField ℚ aux_sym_7787) (P : MvPolynomial ι aux_sym_7787)
    (y : ι → aux_sym_7787) (hP : ∀ α, P.coeff α ∈ K) (hy : ∀ i, y i ∈ K) : aeval y P ∈ K := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d _ => mul_mem (by simpa using hP d) (prod_mem fun i _ => pow_mem (hy i) _)

theorem aux_sym_10109.intermediate_field_ideal_eq_lem (S : aux_sym_10109 aux_sym_7787) (x : S.ι → aux_sym_7787) : ∃ K : IntermediateField ℚ aux_sym_7787, FiniteDimensional ℚ K ∧
    (∀ n i, S.aux_sym_387^[n] x i ∈ K) ∧ (∀ i α, (S.F i).coeff α ∈ K) ∧
    ∃ s : Finset S.R, Ideal.span (s : Set S.R) = S.I ∧ ∀ P ∈ s, ∀ α, P.coeff α ∈ K := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian S.I : S.I.FG)
  set T : Set aux_sym_7787 := (Set.range x ∪ ⋃ i, ((S.F i).coeffs : Set aux_sym_7787)) ∪ ⋃ P ∈ s, (P.coeffs : Set aux_sym_7787)
  have hfin : T.Finite := ((Set.finite_range x).union (Set.finite_iUnion fun i => (S.F i).coeffs.finite_toSet)).union
    (s.finite_toSet.biUnion fun P _ => P.coeffs.finite_toSet)
  have : Finite T := hfin.to_subtype
  have hcoeff : ∀ P : S.R, (P.coeffs : Set aux_sym_7787) ⊆ T → ∀ α, P.coeff α ∈ adjoin ℚ T := by
    intro P hP α
    by_cases h : P.coeff α = 0
    · rw [h]; exact zero_mem _
    · exact subset_adjoin ℚ T (hP (P.coeff_mem_coeffs α h))
  have hF : ∀ i α, (S.F i).coeff α ∈ adjoin ℚ T := fun i => hcoeff _ fun a ha =>
    Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, ha⟩))
  refine ⟨adjoin ℚ T, finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral,
    ?_, hF, s, hs, fun P hP => hcoeff _ fun a ha => Set.mem_union_right _ (Set.mem_biUnion hP ha)⟩
  intro n
  induction n with
  | zero => exact fun i => subset_adjoin ℚ T (Set.mem_union_left _ (Set.mem_union_left _ ⟨i, rfl⟩))
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact aux_sym_10109.aeval_mem_of_intermediate_field_mvpoly_lem_4 _ _ _ (hF i) ih
theorem aux_sym_10109.eventually_filter_le_lem_96 (S : aux_sym_10109 aux_sym_7787) (σ : AuxStruct286) (y : σ.I → S.ι → aux_sym_7787) (h_step_18365 : ∀ i, S.aux_sym_7508 (y i))
    (hy0 : ∀ i, y i ≠ 0) : ∃ C : ℝ, ∀ᶠ i in (σ.U : Filter σ.I), |aux_decl_372 (S.aux_sym_387 (y i)) - S.d * aux_decl_372 (y i)| ≤ C := by
  let Y : S.ι → σ.Q := fun j => ((fun i => y i j : σ.I → aux_sym_7787) : σ.Q)
  have h_step_21836 : ∀ᶠ i in (σ.U : Filter σ.I), (fun j => σ.rep (Y j) i) = y i := by
    filter_upwards [Filter.eventually_all.2 fun j => σ.aux_eq_lem_16547 (fun i => y i j)] with i hi
    funext j
    exact hi j
  have aux_sym_6647 : ∀ a : σ.Q, (∀ᶠ i in (σ.U : Filter σ.I), σ.rep a i = 0) → a = 0 := by
    intro a ha
    obtain ⟨i, hi, h⟩ := (ha.and (σ.alg_hom_eventually_iff_lem a 0 0 0)).exists
    exact h.2.2.2.2.2.1 hi
  have h_step_23016 : S.aux_sym_7508 Y := by
    intro P hP
    refine RingHom.mem_ker.2 (aux_sym_6647 _ ?_)
    filter_upwards [σ.aeval_lem_41 Y P, h_step_21836] with i hi hi'
    rw [hi, hi']
    exact RingHom.mem_ker.1 (h_step_18365 i hP)
  have h_step_49691 : ∀ᶠ i in (σ.U : Filter σ.I), (fun j => σ.rep (S.aux_sym_387 Y j) i) = S.aux_sym_387 (y i) := by
    filter_upwards [Filter.eventually_all.2 fun j => σ.aeval_lem_41 Y (S.F j), h_step_21836] with i hi hi'
    funext j
    rw [show S.aux_sym_387 Y j = aeval Y (S.F j) from rfl, hi j, hi']
    rfl
  have hY : Y ≠ 0 := by
    intro h
    obtain ⟨i, hi, hi'⟩ := ((Filter.eventually_all.2 fun j => (σ.alg_hom_eventually_iff_lem (Y j) 0 0 0)).and h_step_21836).exists
    apply hy0 i
    rw [← hi']
    funext j
    exact (hi j).2.2.2.2.2.2 (congrFun h j)
  have aux_sym_6589 := fun (O : ValuationSubring σ.Q) (hO : Over aux_sym_7787 O) => aux_sym_10109.aux_eq_lem_6177 S h_step_23016 O hO
  have hA : S.aux_sym_387 Y ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ : ∃ j, Y j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hY (funext hc)
    have hO : Over aux_sym_7787 (⊤ : ValuationSubring σ.Q) := fun _ => trivial
    have h1 : (⊤ : ValuationSubring σ.Q).valuation (Y j) ≤ aux_sym_9734 ⊤ Y :=
      Finset.le_sup (f := fun i => (⊤ : ValuationSubring σ.Q).valuation (Y i)) (Finset.mem_univ j)
    have h2 : aux_sym_9734 ⊤ (S.aux_sym_387 Y) ≤ 0 := Finset.sup_le fun i _ => by simp [h]
    rw [(aux_sym_6589 ⊤ hO).1] at h2
    have h3 : (⊤ : ValuationSubring σ.Q).valuation (Y j) ≠ 0 := by simpa using hj
    have h4 : aux_sym_9734 ⊤ Y ≠ 0 := fun h0 => h3 (le_antisymm (h0 ▸ h1) zero_le)
    exact pow_ne_zero _ h4 (le_antisymm h2 zero_le)
  obtain ⟨C₁, h₁⟩ := σ.eventually_le_lem_47 (S.aux_sym_387 Y) Y hA 1 S.d one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, (aux_sym_6589 O hO).1]
  obtain ⟨C₂, h₂⟩ := σ.eventually_le_lem_47 Y (S.aux_sym_387 Y) hY S.d 1 one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, (aux_sym_6589 O hO).1]
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [h₁, h₂, h_step_21836, h_step_49691] with i h₁ h₂ hY' hA'
  rw [hY', hA'] at h₁ h₂
  push_cast at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [le_max_left C₁ C₂, le_max_right C₁ C₂]

theorem aux_sym_10109.aux_le_lem_8971 (S : aux_sym_10109 aux_sym_7787) : ∃ C : ℝ, ∀ y, S.aux_sym_7508 y → |aux_decl_372 (S.aux_sym_387 y) - S.d * aux_decl_372 y| ≤ C := by
  set K₀ : ℝ := |aux_decl_372 (S.aux_sym_387 (0 : S.ι → aux_sym_7787)) - S.d * aux_decl_372 (0 : S.ι → aux_sym_7787)|
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  choose y h_step_18365 hy using fun n : ℕ => aux_sym_8036 (max (n : ℝ) K₀)
  have hy0 : ∀ n, y n ≠ 0 := by
    intro n h
    have := hy n
    rw [h] at this
    exact absurd this (not_lt.2 (le_max_right _ _))
  have aux_sym_6638 : Tendsto (fun n : ℕ => (n : ℝ)) (hyperfilter ℕ : Filter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  obtain ⟨C, hC⟩ := aux_sym_10109.eventually_filter_le_lem_96 S ⟨ℕ, hyperfilter ℕ, fun n => n, aux_sym_6638⟩ y h_step_18365 hy0
  obtain ⟨n, hn, hn'⟩ := (hC.and (aux_sym_6638.eventually_ge_atTop C)).exists
  linarith [hy n, le_max_left (n : ℝ) K₀]
theorem aux_sym_10109.aux_eq_zero_lem_1104 (S : aux_sym_10109 aux_sym_7787) : S.aux_sym_387 (0 : S.ι → aux_sym_7787) = 0 := by
  funext i
  have hd : S.d ≠ 0 := by have := S.two_le; omega
  change aeval (0 : S.ι → aux_sym_7787) (S.F i) = 0
  rw [aeval_zero, constantCoeff_eq, (S.aux_sym_2222 i).coeff_eq_zero (by simpa using hd.symm),
    map_zero]

theorem aux_sym_10109.aux_ne_zero_lem_375 (S : aux_sym_10109 aux_sym_7787) {x} (hx : S.AuxNs235 x) (n : ℕ) : S.aux_sym_387^[n] x ≠ 0 := by
  intro h0
  have hX : (X (Sum.inl ⟨0, S.pos⟩) : S.R) ∉ S.I := fun h =>
    X_ne_zero (R := aux_sym_7787) (⟨0, S.pos⟩ : Fin S.n) (S.indep _ (by simpa using h))
  obtain ⟨j, hj⟩ := hx.2 n 1 1 _ one_pos (isHomogeneous_X _ _) hX
  apply hj
  rw [one_mul, add_comm, Function.iterate_add_apply, h0,
    Function.iterate_fixed S.aux_eq_zero_lem_1104 j, eval_X, Pi.zero_apply]
theorem aux_sym_10109.eval_eq_of_mvpoly_lem_18 {R ι : Type} [CommRing R] [Fintype ι] {P : MvPolynomial ι R} {m : ℕ}
    (hP : P.IsHomogeneous m) (c : R) (y : ι → R) : eval (c • y) P = c ^ m * eval y P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have aux_sym_8921 : ∑ i, s i = m := by
    have := hP (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem aux_sym_10109.aux_eq_lem_13928 (S : aux_sym_10109 aux_sym_7787) (c : aux_sym_7787) (y : S.ι → aux_sym_7787) :
    S.aux_sym_387 (c • y) = c ^ S.d • S.aux_sym_387 y := by
  funext i
  simp only [AuxStruct217.aux_sym_387, Pi.smul_apply, smul_eq_mul]
  exact aux_sym_10109.eval_eq_of_mvpoly_lem_18 (S.aux_sym_2222 i) c y

theorem aux_sym_10109.aux_eq_lem_12800 (S : aux_sym_10109 aux_sym_7787) (c : aux_sym_7787) (y : S.ι → aux_sym_7787) (k : ℕ) :
    S.aux_sym_387^[k] (c • y) = c ^ S.d ^ k • S.aux_sym_387^[k] y := by
  induction k generalizing c y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, aux_sym_10109.aux_eq_lem_13928, ih, pow_succ',
      pow_mul]

theorem aux_sym_10109.aux_eq_lem_8679 (S : aux_sym_10109 aux_sym_7787) {z : S.ι → aux_sym_7787} {p : ℕ} {t : aux_sym_7787}
    (h : S.aux_sym_387^[p] z = t • z) (j : ℕ) : ∃ s : aux_sym_7787, S.aux_sym_387^[p * j] z = s • z := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s ^ S.d ^ p * t, ?_⟩
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hs, aux_sym_10109.aux_eq_lem_12800, h, smul_smul]

theorem aux_sym_10109.mvpoly_eval_ne_zero_lem_11 {n : ℕ} (hn : 1 < n) (w : Fin n → aux_sym_7787) :
    ∃ Q : MvPolynomial (Fin n) aux_sym_7787, Q ≠ 0 ∧ Q.IsHomogeneous 1 ∧ eval w Q = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have aux_sym_8036 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  by_cases hw : w i₀ = 0
  · exact ⟨X i₀, X_ne_zero i₀, isHomogeneous_X aux_sym_7787 i₀, by simpa using hw⟩
  · refine ⟨C (w i₁) * X i₀ - C (w i₀) * X i₁, ?_, (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _),
      by simp; ring⟩
    intro hQ
    have := congrArg (eval (Pi.single i₁ 1)) hQ
    simp [aux_sym_8036] at this
    exact hw this

theorem aux_sym_10109.aux_ne_lem_40 (S : aux_sym_10109 aux_sym_7787) {x} (hx : S.AuxNs235 x) (hn : 1 < S.n) {m n : ℕ} (h : m ≠ n) (c : aux_sym_7787) :
    S.aux_sym_387^[m] x ≠ c • S.aux_sym_387^[n] x := by
  intro hmn
  obtain ⟨a, p, t, hp, hat⟩ : ∃ a p : ℕ, ∃ t : aux_sym_7787, 0 < p ∧ S.aux_sym_387^[p] (S.aux_sym_387^[a] x) = t • S.aux_sym_387^[a] x := by
    rcases lt_or_gt_of_ne h with hlt | hlt
    · have hc : c ≠ 0 := by
        rintro rfl
        exact S.aux_ne_zero_lem_375 hx m (by simpa using hmn)
      refine ⟨m, n - m, c⁻¹, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hmn, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · refine ⟨n, m - n, c, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hmn]
  obtain ⟨Q, h_step_17208, h_step_8187, hQz⟩ := aux_sym_10109.mvpoly_eval_ne_zero_lem_11 hn fun i => S.aux_sym_387^[a] x (.inl i)
  have hP1 : (rename Sum.inl Q : S.R).IsHomogeneous 1 := h_step_8187.rename_isHomogeneous
  have h_step_50880 : (rename Sum.inl Q : S.R) ∉ S.I := fun hP => h_step_17208 (S.indep Q hP)
  obtain ⟨j, hj⟩ := hx.2 a p 1 _ hp hP1 h_step_50880
  obtain ⟨s, hs⟩ := S.aux_eq_lem_8679 hat j
  apply hj
  rw [add_comm, Function.iterate_add_apply, hs, aux_sym_10109.eval_eq_of_mvpoly_lem_18 hP1, eval_rename]
  simp [Function.comp_def, hQz]
theorem aux_sym_10109.aux_lem_31661 (S : aux_sym_10109 aux_sym_7787) {x : S.ι → aux_sym_7787} (hx : S.aux_sym_7508 x) (n : ℕ) :
    S.aux_sym_7508 (S.aux_sym_387^[n] x) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro P hP
    change aeval (fun i => aeval (S.aux_sym_387^[n] x) (S.F i)) P = 0
    rw [← aeval_bind₁]
    exact ih (S.maps P hP)

open Height in
theorem aux_sym_10109.aux_ne_lem_163 {ι : Type} [Fintype ι] (K : aux_sym_349) (y : ℕ → ι → aux_sym_7787)
    (hK : ∀ n i, y n i ∈ K.F) (h0 : ∀ n, y n ≠ 0) (B : ℝ) (hB : ∀ n, aux_decl_372 (y n) ≤ B) :
    ∃ m n, m ≠ n ∧ ∃ c : aux_sym_7787, y m = c • y n := by
  set y' : ℕ → ι → K.F := fun n i => ⟨y n i, hK n i⟩ with hy'
  have hpos : (0 : ℝ) < Module.finrank ℚ K.F := by
    have := K.fin
    exact_mod_cast Module.finrank_pos
  have aux_sym_5417 : ∀ n, logHeight (y' n) ≤ B * Module.finrank ℚ K.F := by
    intro n
    have h := aux_eq_lem_7967 K (y' n)
    have h' : aux_decl_372 (fun i => ((y' n i : K.F) : aux_sym_7787)) = aux_decl_372 (y n) := rfl
    have hb := hB n
    rw [← h', h, div_le_iff₀ hpos] at hb
    exact hb
  have hi : ∀ n, ∃ i, y n i ≠ 0 := fun n => Function.ne_iff.1 (h0 n)
  choose i hi using hi
  set z : ℕ → ι → K.F := fun n j => y' n j / y' n (i n) with hz
  have hzt : ∀ n, z n ∈ Set.pi Set.univ fun _ => {a : K.F | logHeight₁ a ≤ B * Module.finrank ℚ K.F} := by
    intro n j _
    change logHeight₁ (y' n j / y' n (i n)) ≤ _
    rw [logHeight₁_div_eq_logHeight]
    have hc : ![y' n j, y' n (i n)] = y' n ∘ ![j, i n] := by
      funext k
      fin_cases k <;> rfl
    rw [hc]
    exact (logHeight_comp_le _ _).trans (aux_sym_5417 n)
  have hfin := Set.Finite.pi (t := fun (_ : ι) => {a : K.F | logHeight₁ a ≤ B * Module.finrank ℚ K.F})
    fun _ => NumberField.finite_setOfPred_logHeight₁_le K.F _
  obtain ⟨m, n, hmn, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hzt hfin
  refine ⟨m, n, hmn.ne, y m (i m) / y n (i n), ?_⟩
  funext j
  have hj := congrArg (fun w : ι → K.F => ((w j : K.F) : aux_sym_7787)) he
  simp only [hz, hy', IntermediateField.coe_div] at hj
  have hm := hi m
  have hn := hi n
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at hj ⊢
  linear_combination hj

theorem aux_sym_10109.eventually_filter_le_lem_32 (S : aux_sym_10109 aux_sym_7787) {x} (hx : S.AuxNs235 x) (hn : 1 < S.n) : ∃ c C : ℝ, 0 < c ∧
    ∀ᶠ n in atTop, c * S.d ^ n ≤ aux_decl_372 (S.aux_sym_387^[n] x) ∧ aux_decl_372 (S.aux_sym_387^[n] x) ≤ C * S.d ^ n := by
  obtain ⟨C0, aux_sym_9176⟩ := S.aux_le_lem_8971
  have hon := S.aux_lem_31661 hx.1
  set h : ℕ → ℝ := fun n => aux_decl_372 (S.aux_sym_387^[n] x) with hh
  have hrec : ∀ n, |h (n + 1) - S.d * h n| ≤ C0 := by
    intro n
    simp only [hh, Function.iterate_succ_apply']
    exact aux_sym_9176 _ (hon n)
  have h_step_43709 : 0 ≤ C0 := (abs_nonneg _).trans (hrec 0)
  have hd : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
  set B : ℝ := C0 / (S.d - 1) with hB
  have hB0 : 0 ≤ B := div_nonneg h_step_43709 (by linarith)
  have h_step_14542 : ((S.d : ℝ) - 1) * B = C0 := by
    have aux_sym_1538 : (S.d : ℝ) - 1 ≠ 0 := by linarith
    rw [hB, mul_div_cancel₀ _ aux_sym_1538]
  have up : ∀ n, h n + B ≤ (S.d : ℝ) ^ n * (h 0 + B) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := (abs_le.1 (hrec n)).2
      have hdn : (0 : ℝ) ≤ S.d := by linarith
      calc h (n + 1) + B ≤ S.d * (h n + B) := by nlinarith
        _ ≤ S.d * ((S.d : ℝ) ^ n * (h 0 + B)) := mul_le_mul_of_nonneg_left ih hdn
        _ = (S.d : ℝ) ^ (n + 1) * (h 0 + B) := by ring
  by_cases hN : ∃ N, B < h N
  · obtain ⟨N, hN⟩ := hN
    have h_step_27621 : (0 : ℝ) < (S.d : ℝ) ^ N := by positivity
    refine ⟨(h N - B) / (S.d : ℝ) ^ N, h 0 + B, div_pos (by linarith) h_step_27621, ?_⟩
    rw [eventually_atTop]
    refine ⟨N, fun n h_step_45970 => ⟨?_, ?_⟩⟩
    · have low : ∀ n, N ≤ n → (S.d : ℝ) ^ (n - N) * (h N - B) ≤ h n - B := by
        intro n h_step_45970
        induction n, h_step_45970 using Nat.le_induction with
        | base => simp
        | succ n hn ih =>
          have := (abs_le.1 (hrec n)).1
          have hdn : (0 : ℝ) ≤ S.d := by linarith
          calc (S.d : ℝ) ^ (n + 1 - N) * (h N - B) = S.d * ((S.d : ℝ) ^ (n - N) * (h N - B)) := by
                rw [Nat.sub_add_comm hn, pow_succ]; ring
            _ ≤ S.d * (h n - B) := mul_le_mul_of_nonneg_left ih hdn
            _ ≤ h (n + 1) - B := by nlinarith
      have aux_sym_5406 : (S.d : ℝ) ^ n = (S.d : ℝ) ^ (n - N) * (S.d : ℝ) ^ N := by
        rw [← pow_add, Nat.sub_add_cancel h_step_45970]
      have := low n h_step_45970
      change (h N - B) / (S.d : ℝ) ^ N * (S.d : ℝ) ^ n ≤ h n
      have he : (h N - B) / (S.d : ℝ) ^ N * (S.d : ℝ) ^ n = (S.d : ℝ) ^ (n - N) * (h N - B) := by
        rw [aux_sym_5406]; field_simp
      linarith
    · change h n ≤ (h 0 + B) * (S.d : ℝ) ^ n
      have := up n
      nlinarith
  · simp only [not_exists, not_lt] at hN
    exfalso
    obtain ⟨K, hKf, hK, -⟩ := S.intermediate_field_ideal_eq_lem x
    obtain ⟨m, n, hmn, c, hc⟩ := aux_sym_10109.aux_ne_lem_163 ⟨K, hKf⟩ (fun n => S.aux_sym_387^[n] x)
      (fun n i => hK n i) (fun n => S.aux_ne_zero_lem_375 hx n) B hN
    exact S.aux_ne_lem_40 hx hn hmn c hc
theorem aux_sym_10109.mvpoly_option_le_lem_5 {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*}
    [Finite ι] {d : ℕ} (hd : 2 ≤ d) (F : ι → MvPolynomial ι K) (hF : ∀ i, (F i).IsHomogeneous d) :
    ∃ B : ℝ, ∀ (z : ι → K) (n : ℕ), Height.logHeight (fun o : Option ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (F i))^[n] z)) ≤
        d ^ n * (Height.logHeight (fun o : Option ι => o.elim 1 z) + B) := by
  classical
  let G : Option ι → MvPolynomial (Option ι) K :=
    fun o => o.elim (MvPolynomial.X none ^ d) fun i => MvPolynomial.rename some (F i)
  have hG : ∀ o, (G o).IsHomogeneous d := by
    rintro (_ | i)
    · exact MvPolynomial.isHomogeneous_X_pow _ _
    · exact (hF i).rename_isHomogeneous
  have aux_sym_5024 : ∀ y : ι → K, (fun o => MvPolynomial.eval (fun o : Option ι => o.elim 1 y) (G o)) =
      fun o : Option ι => o.elim 1 fun i => MvPolynomial.eval y (F i) := by
    intro y
    funext o
    rcases o with _ | i
    · simp [G]
    · simp only [G, Option.elim_some, MvPolynomial.eval_rename]
      rfl
  set B := Real.log (max (Height.mulHeightBound G) 1) with h_step_18648
  have hB : 0 ≤ B := Real.log_nonneg (le_max_right _ _)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨B, fun z n => ?_⟩
  have key : ∀ n : ℕ, Height.logHeight (fun o : Option ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (F i))^[n] z)) + B ≤
        d ^ n * (Height.logHeight (fun o : Option ι => o.elim 1 z) + B) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := Height.logHeight_eval_le hG
        (fun o : Option ι => o.elim 1 ((fun y i => MvPolynomial.eval y (F i))^[n] z))
      rw [aux_sym_5024] at h1
      rw [Function.iterate_succ_apply', pow_succ]
      have h0 := Height.logHeight_nonneg (fun o : Option ι => o.elim 1
        ((fun y i => MvPolynomial.eval y (F i))^[n] z))
      nlinarith
  linarith [key n]

theorem aux_sym_10109.aux_le_lem_4418 (S : aux_sym_10109 aux_sym_7787) (x : S.ι → aux_sym_7787) : ∃ C : ℝ, ∀ n j, aux_decl_372 ![1, S.aux_sym_387^[n] x j] ≤ C * S.d ^ n := by
  classical
  let c : S.ι ⊕ (Σ i, (S.F i).support) → aux_sym_7787 := Sum.elim x fun p => (S.F p.1).coeff p.2
  let K := aux_sym_349.gen c
  have hx : ∀ i, x i ∈ K.F := fun i => aux_sym_349.aux_sym_6336 c (Sum.inl i)
  have hF : ∀ i, S.F i ∈ Set.range (MvPolynomial.map (algebraMap K.F aux_sym_7787)) := by
    intro i
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp ha
    exact ⟨⟨_, aux_sym_349.aux_sym_6336 c (Sum.inr ⟨i, ⟨m, hm⟩⟩)⟩, rfl⟩
  choose aux_sym_6675 h_step_21389 using hF
  have hom : ∀ i, (aux_sym_6675 i).IsHomogeneous S.d := by
    intro i m hm
    apply S.aux_sym_2222 i
    rw [← h_step_21389 i, MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ (algebraMap K.F aux_sym_7787).injective).mpr hm
  obtain ⟨B, hB⟩ := aux_sym_10109.mvpoly_option_le_lem_5 S.two_le aux_sym_6675 hom
  let z : S.ι → K.F := fun i => ⟨x i, hx i⟩
  have happ : ∀ y : S.ι → K.F, S.aux_sym_387 (fun i => (y i : aux_sym_7787)) =
      fun i => ((MvPolynomial.eval y (aux_sym_6675 i) : K.F) : aux_sym_7787) := by
    intro y
    funext i
    show MvPolynomial.aeval _ (S.F i) = _
    rw [← h_step_21389 i, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_def]
    exact (MvPolynomial.eval₂_comp_left (algebraMap K.F aux_sym_7787) (RingHom.id _) y (aux_sym_6675 i)).symm
  have h_step_25556 : ∀ n, S.aux_sym_387^[n] x =
      fun i => (((fun y i => MvPolynomial.eval y (aux_sym_6675 i))^[n] z i : K.F) : aux_sym_7787) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, happ]
  refine ⟨(Height.logHeight (fun o : Option S.ι => o.elim 1 z) + B) / Module.finrank ℚ K.F,
    fun n j => ?_⟩
  have hw : ![(1 : aux_sym_7787), S.aux_sym_387^[n] x j] = fun k => ((((fun o : Option S.ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (aux_sym_6675 i))^[n] z)) ∘ ![none, some j]) k : K.F) : aux_sym_7787) := by
    rw [h_step_25556]
    funext k
    fin_cases k <;> rfl
  rw [hw, aux_eq_lem_7967]
  have hr : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.mpr Module.finrank_pos
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr]
  calc _ ≤ _ := Height.logHeight_comp_le _ _
    _ ≤ _ := hB z n
    _ = _ := mul_comm _ _
theorem aux_sym_10109.ne_of_ideal_lem_2 (S : aux_sym_10109 aux_sym_7787) {D : Ideal S.R} (hD : S.AuxNs190 D) : D ≠ S.I := by
  rintro rfl
  obtain ⟨-, -, aux_sym_6778⟩ := hD
  let y : Fin S.n → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X (Sum.inl i))
  have hy : AlgebraicIndependent aux_sym_7787 y := by
    rw [algebraicIndependent_iff_injective_aeval]
    have hcomp : (aeval y : MvPolynomial (Fin S.n) aux_sym_7787 →ₐ[aux_sym_7787] S.R ⧸ S.I) =
        (Ideal.Quotient.mkₐ aux_sym_7787 S.I).comp (rename Sum.inl) := by
      ext i; simp [y]
    rw [hcomp, injective_iff_map_eq_zero]
    intro P hP
    exact S.indep P (Ideal.Quotient.eq_zero_iff_mem.mp hP)
  have hle := hy.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin] at hle
  have hfin : Algebra.trdeg aux_sym_7787 (S.R ⧸ S.I) < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans aux_sym_6778.le) Cardinal.natCast_lt_aleph0
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 hfin
  rw [ht] at aux_sym_6778 hle
  norm_cast at aux_sym_6778 hle
  omega

theorem aux_sym_10109.mem_of_ideal_lem_33 (S : aux_sym_10109 aux_sym_7787) {D : Ideal S.R} (hD : S.AuxNs190 D) (h : S.AuxNs5436 D) :
    ∃ (m : ℕ) (g : S.R), g.IsHomogeneous m ∧ g ∉ S.I ∧ g ∈ D := by
  have hT : S.AuxNs5212 := fun p hp hp0 => absurd (Nat.cast_eq_zero.mp hp0) hp.ne_zero
  have hH : Hom D := S.aux_lem_23753 hT hD h
  obtain ⟨P, h_step_49761, h_step_50880⟩ : ∃ P ∈ D, P ∉ S.I := by
    by_contra hc
    push Not at hc
    exact S.ne_of_ideal_lem_2 hD (le_antisymm (fun P hP => hc P hP) hD.2.1)
  by_contra hc
  push Not at hc
  apply h_step_50880
  rw [← sum_homogeneousComponent P]
  refine Ideal.sum_mem _ fun m _ => ?_
  by_contra hm
  exact hc m _ (homogeneousComponent_isHomogeneous m P) hm (hH P h_step_49761 m)

theorem aux_sym_10109.le_of_ideal_lem_58 (S : aux_sym_10109 aux_sym_7787) {x : S.ι → aux_sym_7787} {D : Ideal S.R} (h : D ≤ aux_sym_407 aux_sym_7787 x) (j : ℕ) :
    S.push^[j] D ≤ aux_sym_407 aux_sym_7787 (S.aux_sym_387^[j] x) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', S.aux_lem_21274]
    exact Ideal.comap_mono ih

theorem aux_sym_10109.eval_ne_zero_lem_26 (S : aux_sym_10109 aux_sym_7787) {x} (hx : S.AuxNs235 x) {D} (hD : S.AuxNs190 D) (h : S.AuxNs5436 D) : ∃ P ∈ D, eval x P ≠ 0 := by
  have key : ∀ (y : S.ι → aux_sym_7787) (P : S.R), (aeval y : S.R →ₐ[aux_sym_7787] aux_sym_7787) P = eval y P := fun _ _ => rfl
  by_contra hc
  push Not at hc
  have hle : D ≤ aux_sym_407 aux_sym_7787 x := fun P hP => by
    rw [aux_sym_407, RingHom.mem_ker, key]
    exact hc P hP
  obtain ⟨π, hπ, hper⟩ := (S.aux_iff_lem_1000 hD).1 h
  have hfix : S.push^[π] D = D := (hper D hD).2 rfl
  obtain ⟨m, g, hg, h_step_13974, h_step_234⟩ := S.mem_of_ideal_lem_33 hD h
  obtain ⟨j, hj⟩ := hx.2 0 π m g hπ hg h_step_13974
  rw [zero_add] at hj
  have hD' : D ≤ aux_sym_407 aux_sym_7787 (S.aux_sym_387^[π * j] x) := by
    have aux_sym_6565 := S.le_of_ideal_lem_58 hle (π * j)
    rwa [Function.iterate_mul, Function.iterate_fixed hfix] at aux_sym_6565
  have aux_sym_6647 := hD' h_step_234
  rw [aux_sym_407, RingHom.mem_ker, key] at aux_sym_6647
  exact hj aux_sym_6647

namespace AuxStruct286
variable (σ : AuxStruct286) {ι : Type} [Fintype ι]
def aux_sym_1032 (S : aux_sym_10109 aux_sym_7787) (x : S.ι → aux_sym_7787) (n : σ.I → ℕ) : S.ι → σ.Q := fun j => ((fun i => S.aux_sym_387^[n i] x j : σ.I → aux_sym_7787) : σ.Q)
def aux_sym_5586 (d : ℕ) (n : σ.I → ℕ) : Prop := ∃ c C : ℝ, 0 < c ∧ ∀ᶠ i in σ.U, c * d ^ n i ≤ σ.J i ∧ σ.J i ≤ C * d ^ n i
theorem aux_lem_26209 {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (S : aux_sym_10109 aux_sym_7787) {y : S.ι → Ω} (hy : S.aux_sym_7508 y) :
    S.aux_sym_7508 (S.aux_sym_387 y) := by
  intro P hP
  have h := hy (S.maps P hP)
  rw [aux_sym_407, RingHom.mem_ker, MvPolynomial.aeval_bind₁] at h
  rw [aux_sym_407, RingHom.mem_ker]
  exact h

theorem aux_lem_16485 {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (S : aux_sym_10109 aux_sym_7787) {y : S.ι → Ω} (hy : S.aux_sym_7508 y)
    (m : ℕ) : S.aux_sym_7508 (S.aux_sym_387^[m] y) := by
  induction m with
  | zero => exact hy
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact aux_lem_26209 S ih

theorem aux_lem_14622 (S : aux_sym_10109 aux_sym_7787) {x} (hx : S.aux_sym_7508 x) (n : σ.I → ℕ) : S.aux_sym_7508 (σ.aux_sym_1032 S x n) := by
  intro P hP
  rw [aux_sym_407, RingHom.mem_ker]
  let φ : (σ.I → aux_sym_7787) →ₐ[aux_sym_7787] σ.Q := { Germ.coeRingHom (σ.U : Filter σ.I) with commutes' := fun _ => rfl }
  have hφ : σ.aux_sym_1032 S x n = fun j => φ (fun i => S.aux_sym_387^[n i] x j) := rfl
  have hP0 : aeval (fun j i => S.aux_sym_387^[n i] x j) P = 0 := by
    funext i
    have h := aux_lem_16485 S hx (n i) hP
    rw [aux_sym_407, RingHom.mem_ker] at h
    have e := MvPolynomial.comp_aeval_apply (fun j i => S.aux_sym_387^[n i] x j) (Pi.evalAlgHom aux_sym_7787 (fun _ => aux_sym_7787) i) P
    simpa using e.trans h
  rw [hφ, ← MvPolynomial.comp_aeval_apply, hP0, map_zero]
theorem aux_eq_lem_967 (S : aux_sym_10109 aux_sym_7787) (x) (n : σ.I → ℕ) : S.aux_sym_387 (σ.aux_sym_1032 S x n) = σ.aux_sym_1032 S x fun i => n i + 1 := by
  funext j
  have key : ∀ (f : S.ι → σ.I → aux_sym_7787) (P : MvPolynomial S.ι aux_sym_7787),
      aeval (fun k => ((f k : σ.I → aux_sym_7787) : σ.Q)) P = ((fun i => aeval (fun k => f k i) P : σ.I → aux_sym_7787) : σ.Q) := by
    intro f P
    have h1 : (fun i => aeval (fun k => f k i) P) = eval₂ (Pi.constRingHom σ.I aux_sym_7787) f P := by
      funext i
      exact (MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : σ.I => aux_sym_7787) i)
        (Pi.constRingHom σ.I aux_sym_7787) f P).symm
    rw [h1]
    exact (MvPolynomial.eval₂_comp_left (Germ.coeRingHom (σ.U : Filter σ.I)) (Pi.constRingHom σ.I aux_sym_7787) f P).symm
  show aeval (fun k => ((fun i => S.aux_sym_387^[n i] x k : σ.I → aux_sym_7787) : σ.Q)) (S.F j) = _
  rw [key]
  congr 1
  funext i
  rw [Function.iterate_succ_apply']
  rfl
theorem aux_sym_5586.aux_sym_60 {σ : AuxStruct286} {d : ℕ} {n : σ.I → ℕ} (h : σ.aux_sym_5586 d n) (hd : 0 < d) (u : ℕ) :
    (∀ᶠ i in σ.U, u ≤ n i) ∧ σ.aux_sym_5586 d fun i => n i - u := by
  obtain ⟨c, C, hc, aux_sym_398⟩ := h
  have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdu : (0 : ℝ) < (d : ℝ) ^ u := pow_pos (by exact_mod_cast hd) u
  have aux_sym_5952 : ∀ᶠ i in σ.U, |C| * (d : ℝ) ^ u < σ.J i := σ.aux_sym_6638.eventually (eventually_gt_atTop _)
  have hu : ∀ᶠ i in σ.U, u ≤ n i := by
    filter_upwards [aux_sym_398, aux_sym_5952] with i hi hJi
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (d : ℝ) ^ n i ≤ (d : ℝ) ^ u := pow_le_pow_right₀ aux_sym_1538 hlt.le
    have h2 : C * (d : ℝ) ^ n i ≤ |C| * (d : ℝ) ^ u :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))
    linarith [hi.2]
  refine ⟨hu, c * (d : ℝ) ^ u, C * (d : ℝ) ^ u, mul_pos hc hdu, ?_⟩
  filter_upwards [aux_sym_398, hu] with i hi hui
  have e : (d : ℝ) ^ n i = (d : ℝ) ^ u * (d : ℝ) ^ (n i - u) := by
    rw [← pow_add, Nat.add_sub_cancel' hui]
  rw [e] at hi
  exact ⟨by rw [mul_assoc]; exact hi.1, by rw [mul_assoc]; exact hi.2⟩
theorem aux_lem_18195 (S : aux_sym_10109 aux_sym_7787) (x) (n : σ.I → ℕ) (h : σ.aux_sym_5586 S.d n) (j) : σ.aux_sym_270 (σ.aux_sym_1032 S x n j) := by
  obtain ⟨K, hK, hmem, -⟩ := S.intermediate_field_ideal_eq_lem x
  have hrep : ∀ᶠ i in σ.U, σ.rep (σ.aux_sym_1032 S x n j) i = S.aux_sym_387^[n i] x j :=
    σ.aux_eq_lem_16547 fun i => S.aux_sym_387^[n i] x j
  refine ⟨⟨Module.finrank ℚ K, hrep.mono fun i hi => ?_⟩, ?_, ?_⟩
  · rw [hi]
    have aux_sym_8921 := minpoly.natDegree_le (A := ℚ) (⟨_, hmem (n i) j⟩ : K)
    rwa [IntermediateField.minpoly_eq] at aux_sym_8921
  · obtain ⟨C, hC⟩ := le_of_intermediate_field_lem_3 K
    refine le_antisymm ?_ bot_le
    rw [aux_sym_5212, aux_eq_lem_283]
    calc σ.aux_sym_6583 (fun i => ENNReal.ofReal (auxDef_8983 (σ.rep (σ.aux_sym_1032 S x n j) i)))
        ≤ σ.aux_sym_6583 (fun _ => ENNReal.ofReal C) := σ.le_of_eventually_ennreal_lem (hrep.mono fun i hi => by
          rw [hi]; exact ENNReal.ofReal_le_ofReal (hC _ (hmem _ _)))
      _ = 0 := σ.eq_zero_of_ennreal_nnreal_lem ENNReal.ofReal_ne_top
  · obtain ⟨c, _, hc, aux_sym_5952⟩ := h
    obtain ⟨C, hC⟩ := S.aux_le_lem_4418 x
    have aux_sym_3753 : ∀ᶠ i in σ.U, σ.rep 1 i = 1 :=
      (σ.alg_hom_eventually_iff_lem 1 1 1 0).mono fun i hi => by simpa using hi.2.2.2.2.1
    have hf : ∀ᶠ i in σ.U, (fun l => σ.rep (![1, σ.aux_sym_1032 S x n j] l) i) = ![1, S.aux_sym_387^[n i] x j] :=
      (aux_sym_3753.and hrep).mono fun i hi => by
        funext l; fin_cases l <;> simp [hi.1, hi.2]
    have hle : ∀ᶠ i in σ.U,
        c * aux_decl_372 (fun l => σ.rep (![1, σ.aux_sym_1032 S x n j] l) i) ≤ max C 0 * σ.J i + 0 :=
      (hf.and aux_sym_5952).mono fun i hi' => by
        obtain ⟨hi, hJi, -⟩ := hi'
        rw [hi, add_zero]
        have hd : (0 : ℝ) ≤ (S.d : ℝ) ^ n i := by positivity
        calc c * aux_decl_372 ![1, S.aux_sym_387^[n i] x j] ≤ c * (max C 0 * S.d ^ n i) := by
              gcongr; exact (hC _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
          _ = max C 0 * (c * S.d ^ n i) := by ring
          _ ≤ max C 0 * σ.J i := by gcongr
    have hlim := σ.le_of_eventually_lem hc.le (le_max_right C 0) hle
    rw [σ.aux_eq_lem_10624, mul_one] at hlim
    intro htop
    change σ.aux_decl_25 _ = ⊤ at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at hlim
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hlim)
theorem aux_eq_lem_11101 (S : aux_sym_10109 aux_sym_7787) (x : S.ι → aux_sym_7787) (n : σ.I → ℕ) :
    σ.aux_sym_9676 (σ.aux_sym_1032 S x n) = σ.aux_decl_25 fun i => aux_decl_372 (S.aux_sym_387^[n i] x) := by
  have h : ∀ᶠ i in σ.U, ∀ j, σ.rep (σ.aux_sym_1032 S x n j) i = S.aux_sym_387^[n i] x j :=
    Filter.eventually_all.2 fun j => σ.aux_eq_lem_16547 (fun i => S.aux_sym_387^[n i] x j)
  unfold aux_sym_9676 aux_decl_25
  refine Filter.limsup_congr (h.mono fun i hi => ?_)
  dsimp only
  rw [show (fun j => σ.rep (σ.aux_sym_1032 S x n j) i) = S.aux_sym_387^[n i] x from funext hi]
theorem aux_le_lem_9653 (S : aux_sym_10109 aux_sym_7787) (u : ℕ) : ∃ B : ℝ, ∀ y : S.ι → aux_sym_7787, S.aux_sym_7508 y →
    |aux_decl_372 (S.aux_sym_387^[u] y) - (S.d : ℝ) ^ u * aux_decl_372 y| ≤ B := by
  obtain ⟨C, hC⟩ := S.aux_le_lem_8971
  induction u with
  | zero => exact ⟨0, fun y _ => by simp⟩
  | succ u ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨C + S.d * B, fun y hy => ?_⟩
    have hon : ∀ m : ℕ, S.aux_sym_7508 (S.aux_sym_387^[m] y) := by
      intro m
      induction m with
      | zero => exact hy
      | succ m hm => rw [Function.iterate_succ_apply']; exact AuxStruct217.aux_sym_7508.aux_sym_387 hm
    have h1 := hC _ (hon u)
    have h2 := hB y hy
    have hd : (0 : ℝ) ≤ S.d := Nat.cast_nonneg _
    rw [Function.iterate_succ_apply']
    calc |aux_decl_372 (S.aux_sym_387 (S.aux_sym_387^[u] y)) - (S.d : ℝ) ^ (u + 1) * aux_decl_372 y|
        = |(aux_decl_372 (S.aux_sym_387 (S.aux_sym_387^[u] y)) - S.d * aux_decl_372 (S.aux_sym_387^[u] y)) +
            S.d * (aux_decl_372 (S.aux_sym_387^[u] y) - (S.d : ℝ) ^ u * aux_decl_372 y)| := by ring_nf
      _ ≤ |aux_decl_372 (S.aux_sym_387 (S.aux_sym_387^[u] y)) - S.d * aux_decl_372 (S.aux_sym_387^[u] y)| +
            |(S.d : ℝ) * (aux_decl_372 (S.aux_sym_387^[u] y) - (S.d : ℝ) ^ u * aux_decl_372 y)| := abs_add_le _ _
      _ ≤ C + S.d * B := by
        rw [abs_mul, abs_of_nonneg hd]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hd)
theorem eventually_le_lem_45 (S : aux_sym_10109 aux_sym_7787) {x} (hx : S.AuxNs235 x) (hn : 1 < S.n) (n : σ.I → ℕ)
    (h : σ.aux_sym_5586 S.d n) : ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
      ∀ᶠ i in σ.U, a * σ.J i ≤ aux_decl_372 (S.aux_sym_387^[n i] x) ∧ aux_decl_372 (S.aux_sym_387^[n i] x) ≤ b * σ.J i := by
  obtain ⟨c, C, hc, h_step_43568⟩ := h
  obtain ⟨c', C', hc', h_step_29901⟩ := S.eventually_filter_le_lem_32 hx hn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h_step_29901
  have hd : 0 < S.d := lt_of_lt_of_le two_pos S.two_le
  have hnN : ∀ᶠ i in σ.U, N ≤ n i := (aux_sym_5586.aux_sym_60 ⟨c, C, hc, h_step_43568⟩ hd N).1
  refine ⟨c' / max C 1, max (C' / c) 0, div_pos hc' (lt_of_lt_of_le one_pos (le_max_right _ _)),
    le_max_right _ _, (h_step_43568.and hnN).mono fun i ⟨⟨h1, h2⟩, h3⟩ => ?_⟩
  obtain ⟨h4, h5⟩ := hN (n i) h3
  have hp : (0 : ℝ) < (S.d : ℝ) ^ n i := pow_pos (Nat.cast_pos.2 hd) _
  have hM : (0 : ℝ) < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    calc c' * σ.J i ≤ c' * (max C 1 * (S.d : ℝ) ^ n i) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)) hc'.le
      _ = c' * (S.d : ℝ) ^ n i * max C 1 := by ring
      _ ≤ aux_decl_372 (S.aux_sym_387^[n i] x) * max C 1 := mul_le_mul_of_nonneg_right h4 hM.le
  · calc aux_decl_372 (S.aux_sym_387^[n i] x) ≤ C' * (S.d : ℝ) ^ n i := h5
      _ = C' / c * (c * (S.d : ℝ) ^ n i) := by field_simp
      _ ≤ max (C' / c) 0 * σ.J i := by
        apply mul_le_mul (le_max_left _ _) h1 (mul_pos hc hp).le (le_max_right _ _)
theorem ennreal_nnreal_ne_zero_lem_2 (S : aux_sym_10109 aux_sym_7787) {x} (hx : S.AuxNs235 x) (hn : 1 < S.n) (n : σ.I → ℕ) (h : σ.aux_sym_5586 S.d n) :
    σ.aux_sym_9676 (σ.aux_sym_1032 S x n) ≠ 0 ∧ σ.aux_sym_9676 (σ.aux_sym_1032 S x n) ≠ ⊤ ∧
      ∀ u : ℕ, (S.d : ℝ≥0∞) ^ u * σ.aux_sym_9676 (σ.aux_sym_1032 S x fun i => n i - u) = σ.aux_sym_9676 (σ.aux_sym_1032 S x n) := by
  obtain ⟨a, b, ha, hb, hab⟩ := σ.eventually_le_lem_45 S hx hn n h
  rw [σ.aux_eq_lem_11101]
  refine ⟨?_, ?_, fun u => ?_⟩
  · intro h0
    have := σ.le_of_eventually_lem (f := σ.J) (g := fun i => aux_decl_372 (S.aux_sym_387^[n i] x)) (C := 0) ha.le zero_le_one
      (hab.mono fun i hi => by simpa using hi.1)
    rw [h0, σ.aux_eq_lem_10624, mul_zero, mul_one] at this
    exact (ENNReal.ofReal_pos.2 ha).ne' (nonpos_iff_eq_zero.1 this)
  · have := σ.le_of_eventually_lem (f := fun i => aux_decl_372 (S.aux_sym_387^[n i] x)) (g := σ.J) (C := 0) zero_le_one hb
      (hab.mono fun i hi => by simpa using hi.2)
    rw [σ.aux_eq_lem_10624, mul_one, ENNReal.ofReal_one, one_mul] at this
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  · rw [σ.aux_eq_lem_11101]
    obtain ⟨B, hB⟩ := aux_le_lem_9653 S u
    have hd : 0 < S.d := lt_of_lt_of_le two_pos S.two_le
    have hon : ∀ m : ℕ, S.aux_sym_7508 (S.aux_sym_387^[m] x) := by
      intro m
      induction m with
      | zero => exact hx.1
      | succ m hm => rw [Function.iterate_succ_apply']; exact AuxStruct217.aux_sym_7508.aux_sym_387 hm
    have aux_sym_398 : ∀ᶠ i in σ.U, |aux_decl_372 (S.aux_sym_387^[n i] x) - (S.d : ℝ) ^ u * aux_decl_372 (S.aux_sym_387^[n i - u] x)| ≤ B :=
      (aux_sym_5586.aux_sym_60 h hd u).1.mono fun i hi => by
        have := hB _ (hon (n i - u))
        rwa [← Function.iterate_add_apply, Nat.add_sub_cancel' hi] at this
    have hdu : (0 : ℝ) ≤ (S.d : ℝ) ^ u := pow_nonneg (Nat.cast_nonneg _) _
    have e : ENNReal.ofReal ((S.d : ℝ) ^ u) = (S.d : ℝ≥0∞) ^ u := by
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have h1 := σ.le_of_eventually_lem (f := fun i => aux_decl_372 (S.aux_sym_387^[n i] x)) (g := fun i => aux_decl_372 (S.aux_sym_387^[n i - u] x))
      (C := B) zero_le_one hdu (aux_sym_398.mono fun i hi => by linarith [(abs_le.1 hi).2])
    have h2 := σ.le_of_eventually_lem (f := fun i => aux_decl_372 (S.aux_sym_387^[n i - u] x)) (g := fun i => aux_decl_372 (S.aux_sym_387^[n i] x))
      (C := B) hdu zero_le_one (aux_sym_398.mono fun i hi => by linarith [(abs_le.1 hi).1])
    rw [ENNReal.ofReal_one, one_mul, e] at h1 h2
    exact le_antisymm h2 h1
theorem poly_finrank_le_lem_2 (y : ι → aux_sym_7787) :
    Module.finrank ℚ (aux_sym_349.gen y).F ≤ ∏ j, (minpoly ℚ (y j)).natDegree := by
  classical
  have key : ∀ s : Finset ι, Module.finrank ℚ (IntermediateField.adjoin ℚ (y '' s)) ≤
      ∏ j ∈ s, (minpoly ℚ (y j)).natDegree := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]
      exact le_of_eq Finset.prod_empty.symm
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.coe_insert, Set.image_insert_eq, Set.insert_eq,
        IntermediateField.adjoin_union]
      refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact IntermediateField.adjoin.finrank (Algebra.IsAlgebraic.isAlgebraic (y a)).isIntegral
  have hu := key Finset.univ
  rw [Finset.coe_univ, Set.image_univ] at hu
  exact hu

theorem sum_eq_zero_lem_9 (f : ι → σ.I → ℝ) (hf : ∀ j, σ.aux_decl_25 (f j) = 0) :
    (σ.aux_decl_25 fun i => ∑ j, f j i) = 0 := by
  classical
  have key : ∀ s : Finset ι, (σ.aux_decl_25 fun i => ∑ j ∈ s, f j i) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [σ.aux_eq_lem_283] using σ.eq_zero_of_ennreal_nnreal_lem (c := 0) ENNReal.zero_ne_top
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact le_antisymm ((σ.aux_le_lem_3051 _ _).trans (by rw [hf a, ih, zero_add])) (by simp)
  exact key Finset.univ

theorem aux_le_lem_334 {ι' : Type} [Fintype ι'] {a : ι → σ.Q} {b : ι' → σ.Q} (ha : a ≠ 0)
    (h : ∀ j, ∃ k, a j = b k) : σ.aux_sym_9676 a ≤ σ.aux_sym_9676 b := by
  have key := σ.aux_sym_2097 a b ha 1 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one, pow_one]
    unfold aux_sym_9734
    refine Finset.sup_le fun j _ => ?_
    obtain ⟨k, hk⟩ := h j
    rw [hk]
    exact Finset.le_sup (f := fun k => O.valuation (b k)) (Finset.mem_univ k)
  simpa using key

theorem option_ne_lem (x : ι → σ.Q) (h : ∀ j, σ.aux_sym_9676 ![1, x j] ≠ ⊤) :
    σ.aux_sym_9676 (fun o : Option ι => o.elim 1 x) ≠ ⊤ := by
  classical
  have key : ∀ s : Finset ι,
      σ.aux_sym_9676 (fun o : Option ι => o.elim 1 fun j => if j ∈ s then x j else 1) ≠ ⊤ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : (fun o : Option ι => o.elim 1 fun j => if j ∈ (∅ : Finset ι) then x j else 1) = fun _ => 1 := by
        funext o
        cases o <;> simp
      rw [h1, σ.aux_eq_zero_lem_306]
      exact ENNReal.zero_ne_top
    | @insert a s ha ih =>
      have hz : (fun o : Option ι => o.elim 1 fun j => if j ∈ s then x j else 1) ≠ 0 := fun h0 => by
        simpa using congrFun h0 none
      have aux_sym_6589 : (![1, x a] : Fin 2 → σ.Q) ≠ 0 := fun h0 => by
        simpa using congrFun h0 0
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ih, h a⟩) ?_
      rw [← σ.aux_eq_lem_1115 hz aux_sym_6589]
      refine σ.aux_le_lem_334 (fun h0 => by simpa using congrFun h0 none) ?_
      rintro (_ | j)
      · exact ⟨(none, 0), by simp⟩
      · by_cases hj : j = a
        · subst hj
          exact ⟨(none, 1), by simp⟩
        · by_cases hs : j ∈ s
          · exact ⟨(some j, 0), by simp [hj, hs]⟩
          · exact ⟨(none, 0), by simp [hj, hs]⟩
  simpa using key Finset.univ

theorem finrank_lem_8 (x : ι → σ.Q) (h : ∀ j, σ.aux_sym_270 (x j)) : (∃ d, ∀ᶠ i in σ.U,
    Module.finrank ℚ (aux_sym_349.gen fun j => σ.rep (x j) i).F = d) ∧ (σ.aux_decl_25 fun i => ∑ j, auxDef_8983 (σ.rep (x j) i)) = 0 ∧
    (σ.aux_decl_25 fun i => Real.log |(NumberField.discr (aux_sym_349.gen fun j => σ.rep (x j) i).F : ℝ)|) = 0 ∧ σ.aux_sym_9676 x ≠ ⊤ := by
  have h_step_5122 : (σ.aux_decl_25 fun i => ∑ j, auxDef_8983 (σ.rep (x j) i)) = 0 :=
    σ.sum_eq_zero_lem_9 (fun j i => auxDef_8983 (σ.rep (x j) i)) fun j => (h j).2.1
  obtain ⟨d, hd⟩ : ∃ d, ∀ᶠ i in σ.U, Module.finrank ℚ (aux_sym_349.gen fun j => σ.rep (x j) i).F = d := by
    choose D hD using fun j => (h j).1
    have hB : ∀ᶠ i in σ.U, ∃ a : Fin (∏ j, D j + 1),
        Module.finrank ℚ (aux_sym_349.gen fun j => σ.rep (x j) i).F = a := by
      filter_upwards [Filter.eventually_all.2 hD] with i hi
      refine ⟨⟨_, Nat.lt_succ_of_le ((poly_finrank_le_lem_2 _).trans ?_)⟩, rfl⟩
      exact Finset.prod_le_prod fun j _ => hi j
    obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff.1 hB
    exact ⟨a, ha⟩
  refine ⟨⟨d, hd⟩, h_step_5122, ?_, ?_⟩
  · have key := σ.le_of_eventually_lem (f := fun i => Real.log |(NumberField.discr (aux_sym_349.gen fun j => σ.rep (x j) i).F : ℝ)|)
      (g := fun i => ∑ j, auxDef_8983 (σ.rep (x j) i)) (p := 1) (q := (d : ℝ) ^ 3) (C := 0) zero_le_one
      (by positivity) (by
        filter_upwards [hd] with i hi
        have hle := aux_sym_2048 fun j => σ.rep (x j) i
        rw [hi] at hle
        linarith)
    rw [h_step_5122, mul_zero, ENNReal.ofReal_one, one_mul] at key
    exact le_antisymm key (by simp)
  · by_cases hx : x = 0
    · rw [hx, show (0 : ι → σ.Q) = fun _ => 0 from rfl, σ.aux_eq_zero_lem_306]
      exact ENNReal.zero_ne_top
    · exact ne_top_of_le_ne_top (σ.option_ne_lem x fun j => (h j).2.2)
        (σ.aux_le_lem_334 hx fun j => ⟨some j, rfl⟩)
theorem poly_le_lem_110 {x y z : aux_sym_7787} (hz : z ∈ ℚ⟮x⟯ ⊔ ℚ⟮y⟯) :
    (minpoly ℚ z).natDegree ≤ (minpoly ℚ x).natDegree * (minpoly ℚ y).natDegree := by
  have hx : IsIntegral ℚ x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hy : IsIntegral ℚ y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have := adjoin.finiteDimensional hx
  have := adjoin.finiteDimensional hy
  calc (minpoly ℚ z).natDegree = (minpoly ℚ (⟨z, hz⟩ : ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯))).natDegree := by
        rw [IntermediateField.minpoly_eq]
    _ ≤ Module.finrank ℚ ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯) := minpoly.natDegree_le _
    _ ≤ Module.finrank ℚ ℚ⟮x⟯ * Module.finrank ℚ ℚ⟮y⟯ := finrank_sup_le _ _
    _ = _ := by rw [adjoin.finrank hx, adjoin.finrank hy]

theorem aux_le_lem_8974 {M : Type} [CommMonoid M] [LinearOrder M] [IsOrderedMonoid M]
    {x y s : M} (h1 : 1 ≤ s) (hx : x ≤ s) (hy : y ≤ s) (hxy : x * y ≤ s) : max 1 x * max 1 y ≤ s := by
  rcases le_total 1 x with h | h <;> rcases le_total 1 y with h' | h'
  · rwa [max_eq_right h, max_eq_right h']
  · rwa [max_eq_right h, max_eq_left h', mul_one]
  · rwa [max_eq_left h, max_eq_right h', one_mul]
  · rwa [max_eq_left h, max_eq_left h', one_mul]

theorem aux_le_lem_5024 {a b c g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over aux_sym_7787 O →
      O.valuation g * max 1 (O.valuation c) ≤ max 1 (O.valuation a) * max 1 (O.valuation b)) :
    σ.aux_sym_9676 ![1, c] ≤ σ.aux_sym_9676 ![1, a] + σ.aux_sym_9676 ![1, b] := by
  have aux_sym_8036 : ∀ t : σ.Q, (![1, t] : Fin 2 → σ.Q) ≠ 0 := fun t ht => by
    simpa using congr_fun ht 0
  rw [← σ.aux_eq_lem_1115 (aux_sym_8036 a) (aux_sym_8036 b)]
  have key := σ.aux_sym_2097 ![1, c] (fun p : Fin 2 × Fin 2 => ![1, a] p.1 * ![1, b] p.2) (aux_sym_8036 c) 1 1 hg
    (fun O hO => by
      have aux_sym_6589 : ∀ t : σ.Q, aux_sym_9734 O ![1, t] = max 1 (O.valuation t) := fun t => by
        simp [aux_sym_9734, Fin.univ_succ]
      have hle : ∀ p : Fin 2 × Fin 2, O.valuation (![1, a] p.1 * ![1, b] p.2) ≤
          aux_sym_9734 O fun p : Fin 2 × Fin 2 => ![1, a] p.1 * ![1, b] p.2 := fun p =>
        Finset.le_sup (f := fun p : Fin 2 × Fin 2 => O.valuation (![1, a] p.1 * ![1, b] p.2))
          (Finset.mem_univ p)
      rw [pow_one, pow_one, aux_sym_6589]
      refine (h O hO).trans (aux_le_lem_8974 ?_ ?_ ?_ ?_)
      · simpa using hle (0, 0)
      · simpa using hle (1, 0)
      · simpa using hle (0, 1)
      · simpa using hle (1, 1))
  simpa using key

theorem alg_hom_lem_116 (c : aux_sym_7787) : σ.aux_sym_270 (algebraMap aux_sym_7787 σ.Q c) := by
  have hrep : ∀ᶠ i in σ.U, σ.rep (algebraMap aux_sym_7787 σ.Q c) i = c :=
    (σ.alg_hom_eventually_iff_lem 0 0 c 0).mono fun i h => h.2.2.2.2.1
  refine ⟨⟨(minpoly ℚ c).natDegree, hrep.mono fun i hi => by rw [hi]⟩, ?_, ?_⟩
  · have hle := σ.le_of_eventually_lem (f := fun i => auxDef_8983 (σ.rep (algebraMap aux_sym_7787 σ.Q c) i)) (g := fun _ => 0)
      (p := 1) (q := 1) (C := auxDef_8983 c) zero_le_one zero_le_one (hrep.mono fun i hi => by simp [hi])
    have h0 : σ.aux_decl_25 (fun _ => (0 : ℝ)) = 0 := by
      rw [aux_eq_lem_283]; exact σ.eq_zero_of_ennreal_nnreal_lem ENNReal.ofReal_ne_top
    simp only [ENNReal.ofReal_one, one_mul, h0] at hle
    exact le_antisymm hle zero_le
  · have key := σ.aux_sym_2097 ![1, algebraMap aux_sym_7787 σ.Q c] (fun _ : Fin 1 => (1 : σ.Q))
      (fun h => by simpa using congr_fun h 0) 1 1 one_ne_zero (fun O hO => by
        have hc : O.valuation (algebraMap aux_sym_7787 σ.Q c) ≤ 1 := O.valuation_le_one ⟨_, hO c⟩
        simp [aux_sym_9734, Fin.univ_succ, hc])
    rw [σ.aux_eq_zero_lem_306] at key
    exact ne_top_of_le_ne_top ENNReal.zero_ne_top (by simpa using key)

theorem of_subfield_eventually_lem {a b c : σ.Q} (ha : σ.aux_sym_270 a) (hb : σ.aux_sym_270 b)
    (hc : ∀ᶠ i in σ.U, ∀ E : Subfield aux_sym_7787, σ.rep a i ∈ E → σ.rep b i ∈ E → σ.rep c i ∈ E)
    (hg : σ.aux_sym_9676 ![1, c] ≤ σ.aux_sym_9676 ![1, a] + σ.aux_sym_9676 ![1, b]) : σ.aux_sym_270 c := by
  obtain ⟨⟨D, hD⟩, hra, hga⟩ := ha
  obtain ⟨⟨D', hD'⟩, aux_sym_9763, hgb⟩ := hb
  refine ⟨⟨D * D', ?_⟩, ?_, ?_⟩
  · filter_upwards [hc, hD, hD'] with i hi h1 h2
    refine (poly_le_lem_110 ?_).trans (Nat.mul_le_mul h1 h2)
    exact hi (ℚ⟮σ.rep a i⟯ ⊔ ℚ⟮σ.rep b i⟯).toSubfield
      ((le_sup_left : ℚ⟮σ.rep a i⟯ ≤ _) (mem_adjoin_simple_self ℚ _))
      ((le_sup_right : ℚ⟮σ.rep b i⟯ ≤ _) (mem_adjoin_simple_self ℚ _))
  · have hle := σ.le_of_eventually_lem (f := fun i => auxDef_8983 (σ.rep c i)) (g := fun i => auxDef_8983 (σ.rep a i) + auxDef_8983 (σ.rep b i))
      (p := 1) (q := 1) (C := 0) zero_le_one zero_le_one (hc.mono fun i hi => by
        have := sum_le_of_subfield_lem ![σ.rep a i, σ.rep b i] (a := σ.rep c i) fun E hE => hi E (hE 0) (hE 1)
        simpa [Fin.sum_univ_two] using this)
    simp only [ENNReal.ofReal_one, one_mul] at hle
    have := hle.trans (σ.aux_le_lem_3051 _ _)
    unfold aux_sym_5212 at hra aux_sym_9763 ⊢
    rw [hra, aux_sym_9763, add_zero] at this
    exact le_antisymm this zero_le
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hga, hgb⟩) hg

theorem aux_lem_443 : ∃ E : IntermediateField aux_sym_7787 σ.Q, ∀ a, a ∈ E ↔ σ.aux_sym_270 a := by
  refine ⟨{ carrier := {a | σ.aux_sym_270 a}
            mul_mem' := fun {a b} ha hb => σ.of_subfield_eventually_lem ha hb
              ((σ.alg_hom_eventually_iff_lem a b 0 0).mono fun i hi E h1 h2 => by rw [hi.2.1]; exact mul_mem h1 h2)
              (σ.aux_le_lem_5024 one_ne_zero fun O _ => by
                rw [map_one, one_mul, O.valuation.map_mul]
                exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _))
                  (mul_le_mul' (le_max_right _ _) (le_max_right _ _)))
            one_mem' := by simpa using σ.alg_hom_lem_116 1
            add_mem' := fun {a b} ha hb => σ.of_subfield_eventually_lem ha hb
              ((σ.alg_hom_eventually_iff_lem a b 0 0).mono fun i hi E h1 h2 => by rw [hi.1]; exact add_mem h1 h2)
              (σ.aux_le_lem_5024 one_ne_zero fun O _ => by
                rw [map_one, one_mul]
                refine max_le (one_le_mul (le_max_left _ _) (le_max_left _ _))
                  ((O.valuation.map_add a b).trans (max_le ?_ ?_))
                · exact le_mul_of_le_of_one_le (le_max_right _ _) (le_max_left _ _)
                · exact le_mul_of_one_le_of_le (le_max_left _ _) (le_max_right _ _))
            zero_mem' := by simpa using σ.alg_hom_lem_116 0
            algebraMap_mem' := σ.alg_hom_lem_116
            inv_mem' := fun a ha => by
              by_cases h0 : a = 0
              · simpa [h0] using σ.alg_hom_lem_116 0
              refine σ.of_subfield_eventually_lem (b := a) ha ha
                ((σ.alg_hom_eventually_iff_lem a a 0 0).mono fun i hi E h1 _ => by rw [hi.2.2.1]; exact inv_mem h1)
                (σ.aux_le_lem_5024 h0 fun O _ => ?_)
              have aux_sym_6589 : O.valuation a ≠ 0 := by simpa using h0
              rw [mul_max, mul_one, map_inv₀, mul_inv_cancel₀ aux_sym_6589, max_comm]
              exact le_mul_of_le_of_one_le (le_refl _) (le_max_left _ _) }, fun _ => Iff.rfl⟩
theorem poly_coeff_le_of_eval_lem_2 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {χ : Polynomial Ω}
    (hm : χ.Monic) {a : Ω} (h : χ.eval a = 0) :
    aux_sym_9734 O ![1, a] ≤ aux_sym_9734 O fun k : Fin (χ.natDegree + 1) => χ.coeff k := by
  set M := aux_sym_9734 O fun k : Fin (χ.natDegree + 1) => χ.coeff k
  have hc : ∀ k, k ≤ χ.natDegree → O.valuation (χ.coeff k) ≤ M := fun k hk =>
    Finset.le_sup (f := fun k : Fin (χ.natDegree + 1) => O.valuation (χ.coeff k)) (Finset.mem_univ ⟨k, by omega⟩)
  have h1 : 1 ≤ M := by simpa [hm.coeff_natDegree] using hc _ le_rfl
  have ha : O.valuation a ≤ M := by
    by_contra hlt
    push Not at hlt
    have ha0 : O.valuation a ≠ 0 := (lt_of_lt_of_le zero_lt_one (h1.trans hlt.le)).ne'
    have hn : χ.natDegree ≠ 0 := by
      intro h0
      rw [hm.natDegree_eq_zero] at h0
      simp [h0] at h
    obtain ⟨n, hn'⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    have hlead : χ.coeff (n + 1) = 1 := hn' ▸ hm.coeff_natDegree
    rw [Polynomial.eval_eq_sum_range, hn', Finset.sum_range_succ, hlead, one_mul, add_eq_zero_iff_eq_neg] at h
    have hlt' : O.valuation (∑ i ∈ Finset.range (n + 1), χ.coeff i * a ^ i) < O.valuation (a ^ (n + 1)) := by
      refine Valuation.map_sum_lt _ (by simpa using ha0) fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [map_mul, map_pow, map_pow, pow_succ]
      calc O.valuation (χ.coeff i) * O.valuation a ^ i ≤ M * O.valuation a ^ n :=
            mul_le_mul' (hc i (by omega)) (pow_le_pow_right₀ (h1.trans hlt.le) (by omega))
        _ < O.valuation a ^ n * O.valuation a := by
            rw [mul_comm]; exact mul_lt_mul_of_pos_left hlt (pow_pos (zero_lt_iff.2 ha0) n)
    rw [h, Valuation.map_neg] at hlt'
    exact lt_irrefl _ hlt'
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · simpa using h1
  · simpa using ha

theorem poly_finrank_le_of_intermediate_field_lem_6 (F : IntermediateField ℚ aux_sym_7787) [FiniteDimensional ℚ F]
    {p : Polynomial aux_sym_7787} (hp : p ≠ 0) (hc : ∀ k, p.coeff k ∈ F) {x : aux_sym_7787} (hx : p.eval x = 0) :
    (minpoly ℚ x).natDegree ≤ p.natDegree * Module.finrank ℚ F := by
  obtain ⟨q, hq⟩ : p ∈ Polynomial.lifts (algebraMap F aux_sym_7787) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hc k⟩, rfl⟩
  replace hq : q.map (algebraMap F aux_sym_7787) = p := hq
  have aux_sym_2439 : q ≠ 0 := by rintro rfl; exact hp (by simpa using hq.symm)
  have h_step_14307 : Polynomial.aeval x q = 0 := by rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq, hx]
  have hint : IsIntegral F x := IsAlgebraic.isIntegral ⟨q, aux_sym_2439, h_step_14307⟩
  have aux_sym_8921 : (minpoly F x).natDegree ≤ p.natDegree := by
    rw [← hq, Polynomial.natDegree_map]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd F x h_step_14307) aux_sym_2439
  have : FiniteDimensional F F⟮x⟯ := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ F⟮x⟯ := FiniteDimensional.trans ℚ F F⟮x⟯
  have h1 := minpoly.natDegree_le (A := ℚ) (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯)
  rw [← Module.finrank_mul_finrank ℚ F F⟮x⟯, IntermediateField.adjoin.finrank hint] at h1
  have h2 : minpoly ℚ x = minpoly ℚ (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯) := by
    convert (minpoly.algebraMap_eq (A := ℚ) (algebraMap F⟮x⟯ aux_sym_7787).injective
      ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩) using 2
    rfl
  rw [h2]
  calc _ ≤ _ := h1
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ aux_sym_8921

theorem aux_lem_3973 (s : Set σ.Q) (hs : ∀ b ∈ s, σ.aux_sym_270 b) {a : σ.Q} (ha : IsAlgebraic (adjoin aux_sym_7787 s) a)
    (h : σ.aux_sym_5212 a = 0) : σ.aux_sym_270 a := by
  obtain ⟨E, hE⟩ := σ.aux_lem_443
  have h_step_2048 : adjoin aux_sym_7787 s ≤ E := IntermediateField.adjoin_le_iff.2 fun b hb => (hE b).2 (hs b hb)
  set χ : Polynomial σ.Q := (minpoly (adjoin aux_sym_7787 s) a).map (algebraMap (adjoin aux_sym_7787 s) σ.Q) with hχ
  have hm : χ.Monic := (minpoly.monic ha.isIntegral).map _
  have aux_sym_5102 : χ.eval a = 0 := by rw [hχ, Polynomial.eval_map_algebraMap, minpoly.aeval]
  have h_step_36023 : ∀ n, χ.coeff n ∈ adjoin aux_sym_7787 s := fun n => by
    rw [hχ, Polynomial.coeff_map]
    exact SetLike.coe_mem _
  have h_step_41736 : ∀ k : Fin (χ.natDegree + 1), σ.aux_sym_270 (χ.coeff k) := fun k => (hE _).1 (h_step_2048 (h_step_36023 k))
  obtain ⟨⟨d, hd⟩, -, -, hfin⟩ := σ.finrank_lem_8 (fun k : Fin (χ.natDegree + 1) => χ.coeff k) h_step_41736
  refine ⟨⟨χ.natDegree * d, ?_⟩, h, ?_⟩
  · obtain ⟨P, hP, hPe⟩ := σ.poly_eventually_eq_zero_lem χ
    have hn : χ.natDegree ≠ 0 := by
      intro h0
      rw [hm.natDegree_eq_zero] at h0
      simp [h0] at aux_sym_5102
    filter_upwards [hP, hd, hPe a, σ.alg_hom_eventually_iff_lem 0 0 0 0] with i hPi hdi aux_sym_5070 h0
    have aux_sym_8036 : P i ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
    have := (aux_sym_349.gen fun k : Fin (χ.natDegree + 1) => σ.rep (χ.coeff k) i).fin
    refine (poly_finrank_le_of_intermediate_field_lem_6
      (aux_sym_349.gen fun k : Fin (χ.natDegree + 1) => σ.rep (χ.coeff k) i).F aux_sym_8036 (fun k => ?_) ?_).trans
      (by rw [hPi.1, hdi])
    · rcases hPi.2 k with ⟨hk, -⟩ | ⟨hk, hk'⟩
      · rw [hk]
        exact zero_mem _
      · rw [hk']
        have := Polynomial.le_natDegree_of_mem_supp k hk
        exact aux_sym_349.aux_sym_6336 (fun j : Fin (χ.natDegree + 1) => σ.rep (χ.coeff j) i) ⟨k, by omega⟩
    · rw [← aux_sym_5070.1, aux_sym_5102]
      exact h0.2.2.2.2.2.2 rfl
  · have := σ.aux_sym_2097 ![1, a] (fun k : Fin (χ.natDegree + 1) => χ.coeff k) (by simp) 1 1 one_ne_zero
      fun O _ => by simpa using poly_coeff_le_of_eval_lem_2 O hm aux_sym_5102
    simp only [Nat.cast_one, one_mul] at this
    exact ne_top_of_le_ne_top hfin this
theorem poly_finrank_le_of_intermediate_field_lem {D : ℕ} (K : IntermediateField ℚ aux_sym_7787) [FiniteDimensional ℚ K]
    (c : ℕ → aux_sym_7787) (hc : ∀ n ≤ D, c n ∈ K) (h0 : ∃ n ≤ D, c n ≠ 0) {x : aux_sym_7787}
    (hx : ∑ n ∈ Finset.range (D + 1), c n * x ^ n = 0) :
    (minpoly ℚ x).natDegree ≤ D * Module.finrank ℚ K := by
  classical
  set c' : ℕ → K := fun n => if h : n ≤ D then ⟨c n, hc n h⟩ else 0 with hc'
  set q : Polynomial K := ∑ n ∈ Finset.range (D + 1), Polynomial.C (c' n) * Polynomial.X ^ n with hq
  have hcoeff : ∀ m, q.coeff m = if m ∈ Finset.range (D + 1) then c' m else 0 := by
    intro m
    simp only [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  obtain ⟨n₀, hn₀, h_step_18059⟩ := h0
  have aux_sym_2439 : q ≠ 0 := by
    intro h
    have := hcoeff n₀
    rw [h, Polynomial.coeff_zero] at this
    have h' := congrArg (fun y : K => (y : aux_sym_7787)) this
    exact h_step_18059 (by simpa [hc', hn₀, Nat.lt_succ_of_le hn₀] using h'.symm)
  have h_step_14307 : Polynomial.aeval x q = 0 := by
    rw [← hx, hq, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h_step_25156 : n ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    simp [hc', h_step_25156]
  have h_step_45902 : q.natDegree ≤ D :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have hint : IsIntegral K x := (show IsAlgebraic K x from ⟨q, aux_sym_2439, h_step_14307⟩).isIntegral
  have hK : (minpoly K x).natDegree ≤ D := by
    have := minpoly.degree_le_of_ne_zero K x aux_sym_2439 h_step_14307
    exact (Polynomial.natDegree_le_natDegree this).trans h_step_45902
  set L : IntermediateField ℚ aux_sym_7787 := (IntermediateField.adjoin K {x}).restrictScalars ℚ
  have hxL : x ∈ L := (IntermediateField.mem_restrictScalars ℚ).2 (IntermediateField.mem_adjoin_simple_self K x)
  have hL : Module.finrank ℚ L = Module.finrank ℚ K * Module.finrank K (IntermediateField.adjoin K {x}) :=
    (Module.finrank_mul_finrank ℚ K (IntermediateField.adjoin K {x})).symm
  have h_step_25778 : FiniteDimensional ℚ L := by
    refine Module.finite_of_finrank_pos ?_
    rw [hL, IntermediateField.adjoin.finrank hint]
    exact Nat.mul_pos Module.finrank_pos (minpoly.natDegree_pos hint)
  have aux_sym_2099 := minpoly.natDegree_le (A := ℚ) (⟨x, hxL⟩ : L)
  rw [IntermediateField.minpoly_eq] at aux_sym_2099
  calc (minpoly ℚ x).natDegree ≤ Module.finrank ℚ L := aux_sym_2099
    _ = Module.finrank ℚ K * (minpoly K x).natDegree := by rw [hL, IntermediateField.adjoin.finrank hint]
    _ ≤ Module.finrank ℚ K * D := Nat.mul_le_mul_left _ hK
    _ = D * Module.finrank ℚ K := Nat.mul_comm _ _
theorem finrank_of_intermediate_field_poly_lem {D : ℕ} (K : IntermediateField ℚ aux_sym_7787) [FiniteDimensional ℚ K] (χ : Polynomial σ.Q) (h0 : χ ≠ 0)
    (hc : ∀ n, ∀ᶠ i in σ.U, σ.rep (χ.coeff n) i ∈ K) (hD : χ.natDegree ≤ D) {a : σ.Q} (h : χ.eval a = 0) :
    σ.AuxNs823 a (D * Module.finrank ℚ K) := by
  classical
  have hrep : ∀ b : σ.Q, ((σ.rep b : σ.I → aux_sym_7787) : σ.Q) = b := fun b => Quotient.out_eq b
  have hK : ∀ᶠ i in σ.U, ∀ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i ∈ K :=
    (Filter.eventually_all_finset _).2 fun n _ => hc n
  have hlead : ∀ᶠ i in σ.U, σ.rep (χ.coeff χ.natDegree) i ≠ 0 := by
    refine Ultrafilter.eventually_not.2 fun hz => ?_
    apply Polynomial.leadingCoeff_ne_zero.2 h0
    rw [Polynomial.leadingCoeff, ← hrep (χ.coeff χ.natDegree)]
    exact Filter.Germ.coe_eq.2 hz
  have hsum : ((fun i => ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i * σ.rep a i ^ n :
      σ.I → aux_sym_7787) : σ.Q) = ((0 : σ.I → aux_sym_7787) : σ.Q) := by
    have e : (fun i => ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i * σ.rep a i ^ n) =
        ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) * σ.rep a ^ n := by
      ext i
      simp [Finset.sum_apply]
    have h2 : ((∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) * σ.rep a ^ n : σ.I → aux_sym_7787) : σ.Q) =
        ∑ n ∈ Finset.range (D + 1), ((σ.rep (χ.coeff n) * σ.rep a ^ n : σ.I → aux_sym_7787) : σ.Q) :=
      map_sum (Filter.Germ.coeRingHom (σ.U : Filter σ.I)) _ _
    rw [e, h2]
    simp only [Filter.Germ.coe_mul, Filter.Germ.coe_pow, hrep]
    rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD), h]
    rfl
  filter_upwards [hK, hlead, Filter.Germ.coe_eq.1 hsum] with i h_step_15994 hli aux_sym_5070
  refine poly_finrank_le_of_intermediate_field_lem K (fun n => σ.rep (χ.coeff n) i)
    (fun n hn => h_step_15994 n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))) ⟨_, hD, hli⟩ aux_sym_5070

end AuxStruct286

end
end aux_sym_10583
