module
public import Proofs.NumberField.NumberFieldPlaceFinrank41

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

theorem eq_of_place_lem_38 (w : InfinitePlace ℚ) (k : ℤ) : w (k : ℚ) = |(k : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

theorem place_sum_eq_lem_4 : ∑ v : InfinitePlace ℚ, v.mult = 1 := by
  rw [InfinitePlace.sum_mult_eq, Module.finrank_self]

theorem eq_of_place_lem_94 (w : InfinitePlace ℚ) : w.mult = 1 := by
  have hle : w.mult ≤ ∑ v : InfinitePlace ℚ, v.mult :=
    Finset.single_le_sum (fun v _ => Nat.zero_le v.mult) (Finset.mem_univ w)
  have hpos : 0 < w.mult := w.mult_pos
  rw [place_sum_eq_lem_4] at hle
  omega

theorem place_card_eq_lem : Fintype.card (InfinitePlace ℚ) = 1 := by
  have hs := place_sum_eq_lem_4
  simp only [eq_of_place_lem_94, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] at hs
  exact hs

theorem place_nonempty_lem : Nonempty (InfinitePlace ℚ) :=
  Fintype.card_pos_iff.mp (by rw [place_card_eq_lem]; exact Nat.one_pos)

theorem le_of_place_lem_28 (v : FinitePlace ℚ) (k : ℤ) : v (k : ℚ) ≤ 1 := by
  have h := FinitePlace.norm_le_one ℚ v.maximalIdeal (k : 𝓞 ℚ)
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  simpa using h

theorem eq_of_place_lem_34 (v : FinitePlace ℚ) : v (1 : ℚ) = 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, map_one, norm_one]

theorem eq_of_place_lem_49 {n : ℕ} (v : FinitePlace ℚ) (z : Fin n → ℤ) (i₀ : Fin n)
    (h1 : z i₀ = 1) : placeISupDef v (fun i => (z i : ℚ)) = 1 := by
  have : Nonempty (Fin n) := ⟨i₀⟩
  apply le_antisymm
  · exact ciSup_le fun i => le_of_place_lem_28 v (z i)
  · have h := le_ciSup (Set.finite_range fun i => v (z i : ℚ)).bddAbove i₀
    simp only [h1, Int.cast_one, eq_of_place_lem_34] at h
    exact h

theorem eq_of_place_lem_61 {n : ℕ} (w : InfinitePlace ℚ) (z : Fin n → ℤ) :
    placeISupDef_2 w (fun i => (z i : ℚ)) = aux_sym_7327 z := by
  unfold placeISupDef_2 aux_sym_7327
  simp only [eq_of_place_lem_38]

theorem aux_eq_lem_1340 {n : ℕ} (z : Fin n → ℤ) (i₀ : Fin n) (h1 : z i₀ = 1) :
    auxDef_2074 (fun i => (z i : ℚ)) = aux_sym_7327 z := by
  have hw : ∀ w : InfinitePlace ℚ, placeISupDef_2 w (fun i => (z i : ℚ)) ^ w.mult = aux_sym_7327 z := fun w => by
    rw [eq_of_place_lem_94, pow_one, eq_of_place_lem_61]
  unfold auxDef_2074
  rw [finprod_congr fun v => eq_of_place_lem_49 v z i₀ h1, finprod_one, mul_one,
    Finset.prod_congr rfl fun w _ => hw w, Finset.prod_const, Finset.card_univ,
    place_card_eq_lem, pow_one]

theorem log_eq_lem_65 {n : ℕ} (z : Fin n → ℤ) (i₀ : Fin n) (h1 : z i₀ = 1) :
    aux_decl_372 (fun i => (z i : ℚ)) = Real.log (aux_sym_7327 z) := by
  unfold aux_decl_372
  rw [aux_eq_lem_1340 z i₀ h1, Module.finrank_self, Nat.cast_one, div_one]

theorem aux_eq_lem_5523 {n : ℕ} (z : Fin n → ℤ) (M : ℝ) (j : Fin n) (hj : |(z j : ℝ)| = M)
    (h : ∀ i, |(z i : ℝ)| ≤ M) : aux_sym_7327 z = M := by
  have : Nonempty (Fin n) := ⟨j⟩
  apply le_antisymm (ciSup_le h)
  rw [← hj]
  exact le_ciSup (Set.finite_range fun i => |(z i : ℝ)|).bddAbove j

theorem log_eq_zero_lem_8 : Real.log |(discr ℚ : ℝ)| = 0 := by
  rw [NumberField.discr_rat]; simp

theorem log_le_lem_212 (B : ℝ) : ∃ N : ℕ, 1 ≤ N ∧ B < Real.log N := by
  refine ⟨⌈Real.exp B⌉₊ + 1, by omega, ?_⟩
  have h : Real.exp B < ((⌈Real.exp B⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (Real.exp B)]
  have := Real.log_lt_log (Real.exp_pos B) h
  rwa [Real.log_exp] at this

def auxDef_8204 : Fin 3 → Fin 3 → ℚ := fun r => Pi.single r 1

theorem aux_eq_lem_4295 (r : Fin 3) (x : Fin 3 → ℚ) : auxDef_8204 r ⬝ᵥ x = x r := by
  simp [auxDef_8204, dotProduct, Pi.single_apply]

theorem lin_indep_lem_46 : LinearIndependent ℚ auxDef_8204 := by
  convert (Pi.basisFun ℚ (Fin 3)).linearIndependent using 1
  funext r
  simp [auxDef_8204]

theorem place_finset_lem :
    AuxNs100 auxDef_8204 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) :=
  ⟨fun _ => lin_indep_lem_46, fun v aux_sym_6589 => by simp at aux_sym_6589⟩

theorem aux_eq_zero_lem_2019 (r : Fin 3) : aux_sym_9179 (auxDef_8204 r) = 0 := by
  have e : (Fin.cons 1 (auxDef_8204 r) : Fin (3 + 1) → ℚ) =
      fun i => (((Fin.cons (1 : ℤ) (Pi.single r (1 : ℤ)) : Fin (3 + 1) → ℤ) i : ℤ) : ℚ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · by_cases h : j = r <;> simp [auxDef_8204, h]
  have hb : ∀ i, |(((Fin.cons (1 : ℤ) (Pi.single r (1 : ℤ)) : Fin (3 + 1) → ℤ) i : ℤ) : ℝ)| ≤ 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · by_cases h : j = r <;> simp [h]
  unfold aux_sym_9179
  rw [e, log_eq_lem_65 _ 0 (by simp), aux_eq_lem_5523 _ 1 0 (by simp) hb, Real.log_one]

theorem aux_eq_zero_lem_1540 : aux_sym_2782 auxDef_8204 = 0 := by
  unfold aux_sym_2782
  simp [aux_eq_zero_lem_2019]

theorem place_finset_eq_lem_3 : aux_sym_260 auxDef_8204 (∅ : Finset (FinitePlace ℚ)) = 1 := by
  unfold aux_sym_260 placeIdealFinsetDef
  rw [aux_eq_zero_lem_1540, log_eq_zero_lem_8, Finset.prod_empty, Real.log_one]
  norm_num

theorem aux_eq_lem_16404 : aux_sym_7731 auxDef_8204 = 1 := by
  unfold aux_sym_7731
  rw [aux_eq_zero_lem_1540, log_eq_zero_lem_8]
  norm_num

theorem place_finset_eq_zero_lem (x : Fin 3 → ℚ) (hx : x 2 = 0) :
    lhs auxDef_8204 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x = 0 := by
  obtain ⟨w⟩ := place_nonempty_lem
  have h0 : w (0 : ℚ) = 0 := by simp
  unfold lhs
  rw [Finset.prod_empty, mul_one]
  refine Finset.prod_eq_zero (Finset.mem_univ w) (Finset.prod_eq_zero (Finset.mem_univ 2) ?_)
  simp only [id, aux_eq_lem_4295, hx, eq_of_place_lem_94, pow_one]
  rw [h0, zero_div]

def auxDef_4308 (N : ℕ) : Fin 3 → ℤ := ![1, N, 0]

def auxDef_2701 : Fin 3 → ℤ := ![0, 0, 1]

def auxDef_558 (N : ℕ) : Fin 3 → ℤ := ![1, N, -((N : ℤ) + 1)]

theorem aux_eq_lem_6885 (N : ℕ) (hN : 1 ≤ N) : aux_sym_7327 (auxDef_4308 N) = N := by
  refine aux_eq_lem_5523 _ _ 1 (by simp [auxDef_4308]) fun i => ?_
  fin_cases i <;> simp [auxDef_4308, hN]

theorem aux_eq_lem_10168 : aux_sym_7327 auxDef_2701 = 1 := by
  refine aux_eq_lem_5523 _ _ 2 (by simp [auxDef_2701]) fun i => ?_
  fin_cases i <;> simp [auxDef_2701]

theorem aux_eq_lem_1306 (N : ℕ) : aux_sym_7327 (auxDef_558 N) = (N : ℝ) + 1 := by
  have h0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hj : |((auxDef_558 N 2 : ℤ) : ℝ)| = (N : ℝ) + 1 := by
    show |(((-((N : ℤ) + 1)) : ℤ) : ℝ)| = _
    push_cast
    rw [abs_neg, abs_of_nonneg h0]
  refine aux_eq_lem_5523 _ _ 2 hj fun i => ?_
  fin_cases i
  · simp [auxDef_558]
  · simp [auxDef_558]
  · exact hj.le

theorem place_finset_ne_zero_lem (t : ℕ) (B : ℝ) :
    ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      lhs auxDef_8204 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x ≤
        auxDef_2074 x ^ (-(((3 : ℕ) : ℝ) + 1 / ((t : ℝ) + 1))) ∧
      B < aux_decl_372 x ∧ ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ aux_decl_372 y = 0 := by
  obtain ⟨N, hN, hB⟩ := log_le_lem_212 B
  refine ⟨fun i => (auxDef_4308 N i : ℚ), ?_, ?_, ?_, fun i => (auxDef_2701 i : ℚ), ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [auxDef_4308] at this
  · rw [place_finset_eq_zero_lem _ (by simp [auxDef_4308]),
      aux_eq_lem_1340 (auxDef_4308 N) 0 (by simp [auxDef_4308]), aux_eq_lem_6885 N hN]
    positivity
  · rwa [log_eq_lem_65 (auxDef_4308 N) 0 (by simp [auxDef_4308]), aux_eq_lem_6885 N hN]
  · intro h
    have := congrFun h 2
    simp [auxDef_2701] at this
  · simp [dotProduct, Fin.sum_univ_three, auxDef_4308, auxDef_2701]
  · rw [log_eq_lem_65 auxDef_2701 2 (by simp [auxDef_2701]), aux_eq_lem_10168, Real.log_one]

theorem place_finrank_ne_zero_lem (t A : ℕ) :
    Module.finrank ℚ ℚ = 1 ∧
      AuxNs100 auxDef_8204 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) ∧
      ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
        lhs auxDef_8204 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x ≤
          auxDef_2074 x ^ (-(((3 : ℕ) : ℝ) + 1 / ((t : ℝ) + 1))) ∧
        (A : ℝ) * aux_sym_260 auxDef_8204 (∅ : Finset (FinitePlace ℚ)) < aux_decl_372 x ∧
        ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧
          aux_decl_372 y ≤ A * aux_sym_260 auxDef_8204 (∅ : Finset (FinitePlace ℚ)) := by
  obtain ⟨x, hx, hl, hB, y, hy, hxy, hy0⟩ :=
    place_finset_ne_zero_lem t ((A : ℝ) * aux_sym_260 auxDef_8204 (∅ : Finset (FinitePlace ℚ)))
  refine ⟨Module.finrank_self ℚ, place_finset_lem, x, hx, hl, hB, y, hy, hxy, ?_⟩
  rw [hy0, place_finset_eq_lem_3]
  positivity

theorem finrank_lin_indep_ne_zero_lem (t A : ℕ) :
    Module.finrank ℚ ℚ = 1 ∧ LinearIndependent ℚ (fun i : Fin 3 => auxDef_8204 (id i)) ∧
      ∃ x : Fin 3 → ℤ, x ≠ 0 ∧
        ∏ i : Fin 3, ‖∑ j : Fin 3, (Rat.castHom ℂ) (auxDef_8204 (id i) j) * (x j : ℂ)‖ ≤
          aux_sym_7327 x ^ (-(1 / ((t : ℝ) + 1))) ∧
        (A : ℝ) * aux_sym_7731 auxDef_8204 < Real.log (aux_sym_7327 x) ∧
        ∃ y : Fin 3 → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (aux_sym_7327 y) ≤ A * aux_sym_7731 auxDef_8204 := by
  obtain ⟨N, hN, hB⟩ := log_le_lem_212 ((A : ℝ) * aux_sym_7731 auxDef_8204)
  refine ⟨Module.finrank_self ℚ, lin_indep_lem_46, auxDef_4308 N, ?_, ?_, ?_,
    auxDef_2701, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [auxDef_4308] at this
  · rw [Finset.prod_eq_zero (Finset.mem_univ 2)
      (by simp [auxDef_8204, Pi.single_apply, auxDef_4308]),
      aux_eq_lem_6885 N hN]
    positivity
  · rwa [aux_eq_lem_6885 N hN]
  · intro h
    have := congrFun h 2
    simp [auxDef_2701] at this
  · simp [dotProduct, Fin.sum_univ_three, auxDef_4308, auxDef_2701]
  · rw [aux_eq_lem_10168, Real.log_one, aux_eq_lem_16404]
    positivity

theorem sum_eq_zero_lem_28 (N : ℕ) : ∑ i : Fin 3, (auxDef_558 N i : ℚ) = 0 := by
  simp [Fin.sum_univ_three, auxDef_558]
  ring

theorem aux_lem_7173 (N : ℕ) (hN : 1 ≤ N) :
    finsetSumDef_128 (n := 2) (fun i : Fin 3 => (auxDef_558 N i : ℚ)) := by
  have hN' : (1 : ℚ) ≤ N := by exact_mod_cast hN
  intro I aux_sym_8036 huniv
  have e : ∑ i ∈ I, (auxDef_558 N i : ℚ) =
      ∑ i : Fin 3, if i ∈ I then (auxDef_558 N i : ℚ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e, Fin.sum_univ_three]
  by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h1 : (1 : Fin 3) ∈ I <;>
    by_cases h2 : (2 : Fin 3) ∈ I
  · exact absurd (Finset.eq_univ_of_forall fun i => by fin_cases i <;> assumption) huniv
  all_goals first
    | (obtain ⟨i, hi⟩ := aux_sym_8036; fin_cases i <;> contradiction)
    | (simp only [h0, h1, h2, ite_true, ite_false]
       simp only [auxDef_558, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
         Matrix.cons_val_two, Matrix.tail_cons]
       push_cast
       intro h
       linarith)

theorem sum_eq_zero_lem_13 (B : ℝ) :
    ∃ x : Fin 3 → ℚ, ∑ i, x i = 0 ∧ finsetSumDef_128 (n := 2) x ∧ B < aux_decl_372 x := by
  obtain ⟨N, hN, hB⟩ := log_le_lem_212 B
  refine ⟨fun i => (auxDef_558 N i : ℚ), sum_eq_zero_lem_28 N,
    aux_lem_7173 N hN, ?_⟩
  rw [log_eq_lem_65 (auxDef_558 N) 0 (by simp [auxDef_558]), aux_eq_lem_1306 N]
  exact hB.trans (Real.log_lt_log (by exact_mod_cast hN) (by linarith))


theorem finset_ne_zero_lem_6 {n : ℕ} (y : Fin n → ℚ) (hy : y ≠ 0) :
    ∃ (c : ℚ) (z : Fin n → ℤ), c ≠ 0 ∧ Finset.univ.gcd z = 1 ∧ y = c • fun i => (z i : ℚ) := by
  classical
  have hD : (∏ j, ((y j).den : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast (y j).den_ne_zero
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℤ, ∀ i, (w i : ℚ) = (∏ j, ((y j).den : ℚ)) * y i := by
    refine ⟨fun i => (y i).num * ∏ j ∈ Finset.univ.erase i, ((y j).den : ℤ), fun i => ?_⟩
    have hp : ((y i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((y j).den : ℚ) =
        ∏ j, ((y j).den : ℚ) :=
      Finset.mul_prod_erase _ (fun j => ((y j).den : ℚ)) (Finset.mem_univ i)
    push_cast
    rw [← hp, ← Rat.mul_den_eq_num]
    ring
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨z, hz, hgcd⟩ := Finset.extract_gcd w Finset.univ_nonempty
  have hg : ((Finset.univ.gcd w : ℤ) : ℚ) ≠ 0 := by
    intro h0
    have h1 : w i₀ = 0 :=
      Finset.gcd_eq_zero_iff.mp (by exact_mod_cast h0) i₀ (Finset.mem_univ _)
    have h2 := hw i₀
    rw [h1, Int.cast_zero] at h2
    exact mul_ne_zero hD hi₀ h2.symm
  refine ⟨((Finset.univ.gcd w : ℤ) : ℚ) / ∏ j, ((y j).den : ℚ), z, div_ne_zero hg hD, hgcd, ?_⟩
  funext i
  have h1 := hw i
  rw [hz i (Finset.mem_univ i)] at h1
  push_cast at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hD]
  linear_combination -h1

private theorem aux_eq_lem_11690 {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K)
    (hx : x ≠ 0) : auxDef_2074 x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem log_i_sup_eq_of_finset_lem {n : ℕ} [Nonempty (Fin n)] (c : ℚ) (z : Fin n → ℤ) (hc : c ≠ 0)
    (hz : Finset.univ.gcd z = 1) :
    aux_decl_372 (c • fun i => (z i : ℚ)) = Real.log (((⨆ i, |z i| : ℤ)) : ℝ) := by
  have h_step_18726 : (fun i => (z i : ℚ)) ≠ 0 := by
    intro h
    apply one_ne_zero (α := ℤ)
    rw [← hz]
    refine Finset.gcd_eq_zero_iff.mpr fun i _ => ?_
    have := congrFun h i
    simpa using this
  unfold aux_decl_372
  rw [aux_eq_lem_11690 _ (smul_ne_zero hc h_step_18726), Height.mulHeight_smul_eq_mulHeight _ hc,
    Module.finrank_self, Nat.cast_one, div_one,
    show (fun i => (z i : ℚ)) = Int.cast ∘ z from rfl, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hz]

def aux_sym_5376 (N : ℕ) : Fin 3 → ℤ := ![1, N, (N : ℤ) ^ 2]

theorem aux_eq_zero_lem_1582 (N : ℕ) (hN : 1 ≤ N) (a b c : ℤ) (ha : |a| < N)
    (hb : |b| < N) (h : a + b * N + c * (N : ℤ) ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have aux_sym_6804 : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have ha0 : a = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-(b + c * N), by linear_combination h⟩ ha
  subst ha0
  have h' : b + c * N = 0 := by
    have h2 : (N : ℤ) * (b + c * N) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left aux_sym_6804
  have aux_sym_989 : b = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-c, by linear_combination h'⟩ hb
  subst aux_sym_989
  refine ⟨rfl, rfl, ?_⟩
  have h3 : c * N = 0 := by linear_combination h'
  exact (mul_eq_zero.mp h3).resolve_right aux_sym_6804

theorem log_le_lem_150 (N : ℕ) (hN : 1 ≤ N) (y : Fin 3 → ℚ) (hy : y ≠ 0)
    (hyx : y ⬝ᵥ (fun i => (aux_sym_5376 N i : ℚ)) = 0) : Real.log N ≤ aux_decl_372 y := by
  obtain ⟨c, z, hc, hz, hyz⟩ := finset_ne_zero_lem_6 y hy
  subst hyz
  rw [log_i_sup_eq_of_finset_lem c z hc hz]
  have hrel : z 0 + z 1 * N + z 2 * (N : ℤ) ^ 2 = 0 := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, aux_sym_5376,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hyx
    push_cast at hyx
    have h1 : c * (((z 0 + z 1 * N + z 2 * (N : ℤ) ^ 2 : ℤ)) : ℚ) = 0 := by
      push_cast
      linear_combination hyx
    exact_mod_cast (mul_eq_zero.mp h1).resolve_left hc
  have hM : ∀ i, |z i| ≤ ⨆ j, |z j| := fun i =>
    le_ciSup (Set.finite_range fun j => |z j|).bddAbove i
  have hNM : (N : ℤ) ≤ ⨆ j, |z j| := by
    refine not_lt.mp fun hlt => ?_
    obtain ⟨h0, h1, h2⟩ := aux_eq_zero_lem_1582 N hN (z 0) (z 1) (z 2)
      ((hM 0).trans_lt hlt) ((hM 1).trans_lt hlt) hrel
    have h3 : Finset.univ.gcd z = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun i _ => by fin_cases i <;> assumption
    rw [hz] at h3
    exact one_ne_zero h3
  exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hNM)

theorem aux_eq_lem_7433 (N : ℕ) (hN : 1 ≤ N) : aux_sym_7327 (aux_sym_5376 N) = (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have aux_sym_4271 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hj : |((aux_sym_5376 N 2 : ℤ) : ℝ)| = (N : ℝ) ^ 2 := by
    show |((((N : ℤ) ^ 2) : ℤ) : ℝ)| = _
    push_cast
    exact abs_of_nonneg (by positivity)
  refine aux_eq_lem_5523 _ _ 2 hj fun i => ?_
  fin_cases i
  · show |(((1 : ℤ)) : ℝ)| ≤ _
    rw [Int.cast_one, abs_one]
    exact hN2
  · show |(((N : ℤ)) : ℝ)| ≤ _
    rw [Int.cast_natCast, Nat.abs_cast]
    exact aux_sym_4271
  · exact hj.le

theorem aux_eq_lem_1603 : aux_sym_8602 auxDef_8204 = 1 := by
  unfold aux_sym_8602
  rw [aux_eq_zero_lem_1540, log_eq_zero_lem_8]
  norm_num

theorem aux_ne_zero_lem_899 (A : ℕ) :
    ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      (∀ y : Fin 3 → ℚ, y ≠ 0 → aux_decl_372 y ≤ A * aux_sym_8602 auxDef_8204 → y ⬝ᵥ x ≠ 0) ∧
      (A : ℝ) * aux_sym_8602 auxDef_8204 < aux_decl_372 x := by
  obtain ⟨N, hN, hB⟩ := log_le_lem_212 ((A : ℝ) * aux_sym_8602 auxDef_8204)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨fun i => (aux_sym_5376 N i : ℚ), ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [aux_sym_5376] at this
  · intro y hy hyA hyx
    have := log_le_lem_150 N hN y hy hyx
    linarith
  · rw [log_eq_lem_65 (aux_sym_5376 N) 0 (by simp [aux_sym_5376]), aux_eq_lem_7433 N hN]
    exact hB.trans_le (Real.log_le_log (by linarith) (by nlinarith))

end aux_sym_5167.AuxNs191.AuxNs380
