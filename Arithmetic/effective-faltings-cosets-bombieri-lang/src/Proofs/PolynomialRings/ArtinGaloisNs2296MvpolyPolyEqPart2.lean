module
public import Proofs.LinearRecurrence.ArtinGaloisNs2296SeparableCoeffNat
public import Proofs.PolynomialRings.ArtinGaloisNs2296PolynomialRingsEqPart2

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset

private theorem mvpoly_poly_eq_lem_2374 (f : ℤ[X]) (x : Fin 1 → ℤ) :
    MvPolynomial.eval x (mvpolyPolyDef_708 f) = f.eval (x 0) := by
  rw [mvpolyPolyDef_708, Polynomial.aeval_def, Polynomial.hom_eval₂, MvPolynomial.eval_X,
    show (MvPolynomial.eval x).comp (algebraMap ℤ (MvPolynomial (Fin 1) ℤ)) = RingHom.id ℤ
      from RingHom.ext_int _ _, Polynomial.eval₂_id]

private theorem abs_mem_lem_194 (a b : Fin 1 → ℤ) (s : Finset ℤ)
    (hs : ∀ m, m ∈ s ↔ a 0 ≤ m ∧ m ≤ b 0) (P : (Fin 1 → ℤ) → Prop) (Q : ℤ → Prop)
    {hP : DecidablePred P} {hQ : DecidablePred Q} (hPQ : ∀ x, P x ↔ Q (x 0)) :
    #{x ∈ Icc a b | P x} = #{m ∈ s | Q m} := by
  refine Finset.card_bij (fun x _ => x 0) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨(hs _).2 ⟨Pi.le_def.1 hx.1.1 0, Pi.le_def.1 hx.1.2 0⟩, (hPQ x).1 hx.2⟩
  · intro x _ y _ h
    funext i
    rw [Subsingleton.elim i 0]
    exact h
  · intro m hm
    simp only [Finset.mem_filter] at hm
    have hm' := (hs m).1 hm.1
    refine ⟨fun _ => m, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc, Pi.le_def]
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, (hPQ _).2 hm.2⟩
    · rw [Subsingleton.elim i 0]
      exact hm'.1
    · rw [Subsingleton.elim i 0]
      exact hm'.2

private theorem polynomial_rings_eq_lem_6224 (f : ℤ[X]) (q : ℕ) :
    mvpolyPolyAbsDef_4 (mvpolyPolyDef_708 f) q = absDef_74 f q := by
  unfold mvpolyPolyAbsDef_4 absDef_74
  rw [abs_mem_lem_194 _ _ ((range q).map Nat.castEmbedding) ?_ _
      (fun m => (q : ℤ) ∣ f.eval m) (fun x => by rw [mvpoly_poly_eq_lem_2374]),
    Finset.filter_map, Finset.card_map]
  · rfl
  · intro m
    simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, Pi.zero_apply]
    constructor
    · rintro ⟨n, hn, rfl⟩
      omega
    · intro h
      exact ⟨m.toNat, by omega, by omega⟩

private theorem abs_mem_lem_422 (P : ℤ → Prop) [DecidablePred P] {a b c : ℤ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    #{m ∈ Ioc a c | P m} = #{m ∈ Ioc a b | P m} + #{m ∈ Ioc b c | P m} := by
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hx hx'
  omega

private theorem abs_mem_lem_88 (P : ℤ → Prop) [DecidablePred P] {Q : ℤ}
    (hQ : 0 < Q) (hP : ∀ m m', Q ∣ m - m' → (P m ↔ P m')) (a : ℤ) :
    #{m ∈ Ioc a (a + Q) | P m} = #{m ∈ Ico 0 Q | P m} := by
  refine Finset.card_bij (fun m _ => m % Q) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico] at hm ⊢
    refine ⟨⟨Int.emod_nonneg _ hQ.ne', Int.emod_lt_of_pos _ hQ⟩, (hP _ _ ?_).2 hm.2⟩
    exact ⟨-(m / Q), by rw [Int.emod_def]; ring⟩
  · intro m hm m' hm' h
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm hm'
    obtain ⟨c, hc⟩ := Int.ModEq.dvd (show m ≡ m' [ZMOD Q] from h)
    rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
    · nlinarith
    · subst hc0
      linarith
    · nlinarith
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Ico] at hr
    have h_step_hyp_50860 := Int.emod_def (r - (a + 1)) Q
    have h0 := Int.emod_nonneg (r - (a + 1)) hQ.ne'
    have h1 := Int.emod_lt_of_pos (r - (a + 1)) hQ
    refine ⟨r + Q * (-((r - (a + 1)) / Q)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by linarith, by linarith⟩, (hP _ _ ⟨-((r - (a + 1)) / Q), by ring⟩).2 hr.2⟩
    · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr.1.1 hr.1.2]

private theorem abs_mem_lem_384 (P : ℤ → Prop) [DecidablePred P] {Q : ℤ}
    (hQ : 0 < Q) (hP : ∀ m m', Q ∣ m - m' → (P m ↔ P m')) (a : ℤ) (q : ℕ) :
    #{m ∈ Ioc a (a + q * Q) | P m} = q * #{m ∈ Ico 0 Q | P m} := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hq : (0 : ℤ) ≤ q * Q := mul_nonneg (Nat.cast_nonneg q) hQ.le
    rw [abs_mem_lem_422 P (b := a + q * Q) (by linarith) (by push_cast; linarith), ih,
      show a + ((q + 1 : ℕ) : ℤ) * Q = a + q * Q + Q by push_cast; ring,
      abs_mem_lem_88 P hQ hP]
    ring

private theorem abs_lt_lem_458 (P : ℤ → Prop) [DecidablePred P] {Q : ℕ}
    (hQ : 0 < Q) (hP : ∀ m m', (Q : ℤ) ∣ m - m' → (P m ↔ P m')) (a : ℤ) (L : ℕ) :
    |(#{m ∈ Ioc a (a + L) | P m} : ℝ) -
        L * ((#{m ∈ Ico 0 (Q : ℤ) | P m} : ℕ) : ℝ) / Q| < Q := by
  set G := #{m ∈ Ico 0 (Q : ℤ) | P m} with hG
  have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
  have h_le_hyp_3070 : G ≤ Q := by
    calc G ≤ #(Ico 0 (Q : ℤ)) := Finset.card_filter_le _ _
      _ = Q := by rw [Int.card_Ico]; simp
  have hL : L = L / Q * Q + L % Q := (Nat.div_add_mod' L Q).symm
  have hr : L % Q < Q := Nat.mod_lt L hQ
  set q := L / Q
  set r := L % Q
  clear_value q r
  have hq : (0 : ℤ) ≤ q * Q := by positivity
  have hsplit := abs_mem_lem_422 P (a := a) (b := a + q * (Q : ℤ)) (c := a + L)
    (by linarith) (by rw [hL]; push_cast; linarith)
  rw [abs_mem_lem_384 P hQ' hP a q] at hsplit
  set c' := #{m ∈ Ioc (a + q * (Q : ℤ)) (a + L) | P m}
  have hc' : c' ≤ r := by
    calc c' ≤ #(Ioc (a + q * (Q : ℤ)) (a + L)) := Finset.card_filter_le _ _
      _ = r := by
        rw [Int.card_Ioc, show a + (L : ℤ) - (a + q * Q) = (r : ℤ) by rw [hL]; push_cast; ring]
        simp
  have h_eq_hyp_6570 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h_mem_hyp_3442 : (G : ℝ) ≤ Q := by exact_mod_cast h_le_hyp_3070
  have h_mem_hyp_2964 : (c' : ℝ) ≤ r := by exact_mod_cast hc'
  have h_ne_zero_hyp_1326 : (r : ℝ) < Q := by exact_mod_cast hr
  have hLr : (L : ℝ) = q * Q + r := by rw [hL]; push_cast; ring
  have h_card_hyp_132 : (#{m ∈ Ioc a (a + L) | P m} : ℝ) = q * G + c' := by
    rw [hsplit]; push_cast; ring
  have h_le_hyp_12014 : (r : ℝ) * G / Q ≤ r := by
    rw [div_le_iff₀ h_eq_hyp_6570]
    exact mul_le_mul_of_nonneg_left h_mem_hyp_3442 (Nat.cast_nonneg r)
  have h_le_hyp_6880 : 0 ≤ (r : ℝ) * G / Q :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg G)) h_eq_hyp_6570.le
  have heq : (#{m ∈ Ioc a (a + L) | P m} : ℝ) - L * (G : ℝ) / Q = c' - r * G / Q := by
    rw [h_card_hyp_132, hLr]
    field_simp
    ring
  rw [heq, abs_lt]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) c']

private theorem prime_prod_lt_lem (k z : ℕ) :
    0 < ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k :=
  Finset.prod_pos fun _ hp => pow_pos (Finset.mem_filter.1 hp).2.pos k

private theorem prime_prod_le_lem_2 (k z : ℕ) :
    ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k ≤ 4 ^ (k * z) := by
  rw [Finset.prod_pow, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (primorial_le_four_pow z) k

private theorem prime_iff_of_prod_lem (f : ℤ[X]) (k z : ℕ) (m m' : ℤ)
    (h : ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℤ) ∣ m - m') :
    (∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ f.eval m) ↔
      ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ f.eval m' := by
  refine forall₂_congr fun p hp => not_congr (dvd_iff_dvd_of_dvd_sub ?_)
  have hpQ : ((p ^ k : ℕ) : ℤ) ∣ ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun p => p ^ k) hp)
  rw [Nat.cast_pow] at hpQ
  exact (hpQ.trans h).trans (Polynomial.sub_dvd_eval_sub m m' f)

private theorem prime_abs_prod_mem_lem (f : ℤ[X]) (k z : ℕ)
    [DecidablePred fun m : ℤ => ∀ p ∈ (range (z + 1)).filter Nat.Prime,
      ¬ (p : ℤ) ^ k ∣ f.eval m] :
    ((#{m ∈ Ico 0 ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℤ) |
        ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ f.eval m} : ℕ) : ℝ) =
      ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℝ) *
        ∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k) := by
  classical
  have h := prime_mem_lem_2 1 (mvpolyPolyDef_708 f) k z
  rw [abs_mem_lem_194 _ _ (Ico 0 ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℤ))
      ?_ _ (fun m => ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ f.eval m)
      (fun x => by simp only [mvpoly_poly_eq_lem_2374])] at h
  · convert h using 2
    · rw [pow_one]
    · unfold mvpolyPolyPrimeDef_22 mvpolyPolyMvpolyDef_12
      simp only [polynomial_rings_eq_lem_6224, mul_one]
  · intro m
    simp only [Finset.mem_Ico, Pi.zero_apply]
    omega

theorem polynomial_rings_eq_lem_4288 : IsPrimeAbsProdLePred := by
  intro f k z N L
  classical
  have hQ := prime_prod_lt_lem k z
  have h_mem_hyp_1032 : ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℝ) ≤ 4 ^ (k * z) := by
    exact_mod_cast prime_prod_le_lem_2 k z
  have h_eq_hyp_1326 := abs_lt_lem_458
    (fun m : ℤ => ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ f.eval m) hQ
    (prime_iff_of_prod_lem f k z) (N : ℤ) L
  rw [prime_abs_prod_mem_lem f k z, mul_div_assoc, mul_div_cancel_left₀ _
    (by exact_mod_cast hQ.ne' : ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℝ) ≠ 0)]
    at h_eq_hyp_1326
  convert (h_eq_hyp_1326.trans_le h_mem_hyp_1032).le

end Corollaries.ArtinGaloisNs2296
