module
public import Proofs.MvPolynomial.MvpolyPrimeSqrt
public import Proofs.MvPolynomial.MvpolyPolyRingHomMem2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem of_mvpoly_lem_409 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : AuxNs477 d F) (hd : 3 ≤ d) :
    AuxStruct29 1 1 d F where
  pos := one_pos
  le := le_rfl
  aux_sym_1175 := Nat.coprime_one_left 1
  aux_sym_7269 := by omega
  iso := by
    have h : wt 1 1 = 1 := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    exact hF.1
  aux_sym_5767 := hF.2
  aux_sym_9431 := Or.inl ⟨rfl, rfl⟩

theorem aux_eq_lem_1687 : auxDef_10857 1 1 = 1 := by
  funext i
  fin_cases i <;> simp [auxDef_10857]

theorem aux_mem_lem_567 (p : ℕ) [Fact p.Prime] (a b E : ℕ) (Q : aux_sym_9507.aux_sym_1448 p) (hQ : aux_sym_9507.coeffDef_16 p a b E Q) :
    aux_sym_9507.aux_sym_240 p a b Q ∈ submoduleDef_85 p aux_decl_560 (aux_sym_1256.aux_sym_7932 p) (auxDef_10857 a b) ((E : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hh : (aux_sym_9507.aux_sym_240 p a b Q).IsWeightedHomogeneous (fun v : aux_sym_384 aux_decl_560 => auxDef_10857 a b v.1.1 * aux_sym_3308 p v)
      ((E : ℝ) / p) := by
    rw [aux_sym_9507.aux_sym_240, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    refine aux_sym_9507.sum_mem_of_mvpoly_finset_lem_7 _ _ fun j _ => ?_
    by_cases hj : p * (a + b) * j ≤ E
    · have e : ((E - p * (a + b) * j : ℕ) : ℝ) / p + j • ((a : ℝ) + b) = (E : ℝ) / p := by
        rw [Nat.cast_sub hj, nsmul_eq_mul]
        push_cast
        field_simp <;> ring
      rw [← e]
      exact (aux_sym_9507.of_prime_lem_35 a b _ (hQ j).1).mul ((aux_sym_9507.of_prime_lem_110 p a b).pow j)
    · rw [(hQ j).2 (not_le.1 hj), map_zero, zero_mul]
      intro m hm
      exact absurd (by simp) hm
  exact aux_iff_lem_956.2 fun m hm => hh (mem_support_iff.1 hm)

theorem eq_of_prime_lem_92 (p : ℕ) [Fact p.Prime] :
    aux_sym_2528 p (auxDef_9200 2) (aux_sym_1256.aux_sym_7932 p) (X 1) = X (aux_sym_9507.aux_sym_3836 1 0) ^ p := by
  rw [aux_sym_2528, aeval_X]
  simp only [aux_sym_3790, WittVector.coeff_mk]
  rw [dif_pos (by norm_num), show auxDef_9200 2 1 - 1 = 1 from rfl, pow_one]
  rfl

theorem mem_of_prime_lem_6 (p : ℕ) [Fact p.Prime] (K : ℕ) :
    aux_sym_2528 p (auxDef_9200 2) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K ∈ submoduleDef_85 p (auxDef_9200 2) (aux_sym_1256.aux_sym_7932 p) 1 (K : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := ((isWeightedHomogeneous_X (aux_sym_1256.aux_sym_7932 p)
    (fun v : aux_sym_384 (auxDef_9200 2) => (1 : Fin 2 → ℝ) v.1.1 * aux_sym_3308 p v) (aux_sym_9507.aux_sym_3836 1 0)).pow p).pow K
  have e : K • (p • ((1 : Fin 2 → ℝ) (aux_sym_9507.aux_sym_3836 1 0).1.1 * aux_sym_3308 p (aux_sym_9507.aux_sym_3836 1 0))) = (K : ℝ) := by
    have hd : aux_sym_3308 p (aux_sym_9507.aux_sym_3836 1 0) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
    rw [hd, nsmul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul, zero_add, pow_one]
    field_simp <;> ring
  rw [e] at h
  rw [eq_of_prime_lem_92]
  exact aux_iff_lem_956.2 fun m hm => h (mem_support_iff.1 hm)

theorem coeff_mem_of_witt_prime_lem (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (f : WittVector p (AuxStruct4 K dep)) {ν j : ℕ} (hj : j ≤ ν) :
    f.coeff 0 ^ (p * (ν - j)) * f.coeff 1 ^ j ∈ wittIdealPrimeDef p K dep 2 f ν := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  set v₀ : aux_sym_384 (fun _ : Unit => 2) := ⟨((), 0), by norm_num⟩ with hv₀
  set v₁ : aux_sym_384 (fun _ : Unit => 2) := ⟨((), 1), by norm_num⟩ with hv₁
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨X v₀ ^ (p * (ν - j)) * X v₁ ^ j, ?_, ?_⟩)
  · have h := ((isWeightedHomogeneous_X K
      (fun v : aux_sym_384 (fun _ : Unit => 2) => (1 : Unit → ℝ) v.1.1 * aux_sym_3308 p v) v₀).pow (p * (ν - j))).mul
      ((isWeightedHomogeneous_X K
      (fun v : aux_sym_384 (fun _ : Unit => 2) => (1 : Unit → ℝ) v.1.1 * aux_sym_3308 p v) v₁).pow j)
    have e : (p * (ν - j)) • ((1 : Unit → ℝ) v₀.1.1 * aux_sym_3308 p v₀) + j • ((1 : Unit → ℝ) v₁.1.1 * aux_sym_3308 p v₁) =
        (ν : ℝ) := by
      have h0 : aux_sym_3308 p v₀ = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
      have h1 : aux_sym_3308 p v₁ = (p : ℝ) ^ (1 + 1) / (p : ℝ) ^ 2 := rfl
      rw [h0, h1, nsmul_eq_mul, nsmul_eq_mul]
      simp only [Pi.one_apply, one_mul]
      rw [Nat.cast_mul, Nat.cast_sub hj]
      field_simp <;> ring
    rw [e] at h
    exact aux_iff_lem_1923.2 fun m hm => (h (mem_support_iff.1 hm)).ge
  · rw [AlgHom.toLinearMap_apply, map_mul, map_pow, map_pow, aux_lem_23598, aux_lem_23598]

theorem aux_lem_27731 (h2 : aux_sym_9507.mvpolyPolyZmodDef_2) (hS : aux_sym_9507.mvpolyZmodPrimeDef_4) (hD : aux_sym_9507.mvpolyZmodPrimeDef) (hE : aux_sym_9507.primeDef_175) (h3 : aux_sym_9507.mvpolyPolyZmodDef)
    (aux_sym_5944 : aux_sym_9507.polyPrimeEvalDef_6) : mvpolyPrimeSqrtDef := by
  intro p _ d ν F x y hF hd hν hp h_step_52168 hxy
  have hΦ : AuxStruct29 1 1 d F := of_mvpoly_lem_409 hF hd
  have aux_sym_8215 : d + 2 < p := by
    have h1 : d + ν + 2 ≤ (d + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have hx : ¬ (p : ℤ) ∣ (![x, y] : Fin 2 → ℤ) 0 * (![x, y] : Fin 2 → ℤ) 1 * eval ![x, y] F := hxy
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, -, -, hr₁, hd₁, -, -, -, -, -⟩ := hD p 1 1 d F hΦ h_step_52168 aux_sym_8215
  obtain ⟨Q, E, T, hT, h_step_44532, hiso, h_step_8288, hind, aux_sym_8036⟩ := h2 p 1 1 d ν l₁ m₁ F ![x, y] hΦ h_step_52168 hν hp hr₁ hd₁ hx
  obtain ⟨K', A, hK', -, hsum⟩ := h3 p 1 1 d ν E T F Q hΦ h_step_52168 hν hp hT h_step_44532 hiso
    (fun l m hr hdm => hS p 1 1 d (p * ν) F l₁ m₁ l m Q hΦ h_step_52168 aux_sym_8215 hr₁ hd₁ hr hdm hind) 1
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨(((d + ν + 2) ^ 3 : ℕ) : ℝ) + (E : ℝ) / p, aux_sym_9507.aux_sym_240 p 1 1 Q, ?_, ?_, ?_, ?_, ?_⟩
  · have h_step_42058 : (E : ℝ) / p ≤ Real.sqrt (2 * d) * (ν + 1 / 2) + 1 := by
      rw [div_le_iff₀ hpos]
      simp only [Nat.cast_one] at h_step_8288
      rw [show (d : ℝ) * (1 + 1) = 2 * d by ring] at h_step_8288
      linarith [mul_comm (p : ℝ) (Real.sqrt (2 * d) * (ν + 1 / 2) + 1)]
    push_cast
    linarith
  · rw [add_sub_cancel_left]
    have h := hE p 1 1 E Q hiso
    rwa [aux_eq_lem_1687] at h
  · have hq := aux_mem_lem_567 p 1 1 E Q hiso
    rw [aux_eq_lem_1687] at hq
    exact aux_mem_lem_745 (mem_of_prime_lem_6 p ((d + ν + 2) ^ 3)) hq
  · rw [← Nat.sub_add_cancel hK', pow_add, mul_assoc]
    have hs : aux_sym_2528 p (auxDef_9200 2) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K' * aux_sym_9507.aux_sym_240 p 1 1 Q =
        ∑ j ∈ Finset.range (ν + 1), (wittMvpolyPrimeDef_30 p 2 F).coeff 0 ^ (p * (ν - j)) * (wittMvpolyPrimeDef_30 p 2 F).coeff 1 ^ j * A j :=
      hsum
    rw [hs]
    refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j hj => Ideal.mul_mem_right _ _ ?_)
    exact coeff_mem_of_witt_prime_lem p (wittMvpolyPrimeDef_30 p 2 F) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  · have h_step_36098 : aux_sym_2528 p (auxDef_9200 2) (aux_sym_1256.aux_sym_7932 p) (X 1) = aux_sym_9507.aux_sym_240 p 1 1 (Polynomial.C (X 1 ^ p)) := by
      rw [eq_of_prime_lem_92, aux_sym_9507.aux_sym_240, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      show X (aux_sym_9507.aux_sym_3836 1 0) ^ p = aux_sym_9507.lo p (X 1 ^ p)
      rw [map_pow, aux_sym_9507.lo, rename_X]
    have hy : ¬ (p : ℤ) ∣ y := fun h => hxy (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h x) _)
    rw [h_step_36098, map_mul, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) aux_sym_8036
    show aux_sym_9507.aux_decl_613 p 1 1 ![x, y] (Polynomial.C (X 1 ^ p)) ≠ 0
    rw [aux_sym_5944]
    simp only [eval_pow, eval_X, Matrix.cons_val_one, Matrix.head_cons]
    exact pow_ne_zero _ fun h => hy ((CharP.intCast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p y).1 h)

end aux_sym_5167.AuxNs191
