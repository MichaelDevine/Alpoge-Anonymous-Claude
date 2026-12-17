module
public import Proofs.Derivation.DerivationMvpolyMatrix
public import Proofs.Derivation.DerivationMvpolyMatrixEq38
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq25
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs5464
open aux_sym_4157 Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs1934.aux_sym_66
open aux_sym_5167.V.aux_sym_6479.AuxNs5464 (aux_sym_133 aux_decl_196)
open aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs1421

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P)
    (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : aux_sym_9536 g y x) (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, aux_sym_6714 hb hg, he⟩

private theorem aux_le_lem_7899 (q : ℚ) : 0 ≤ ht q := by
  rw [aux_eq_lem_8207]; exact Real.log_natCast_nonneg _

private theorem aux_lem_20275 {X : AuxStruct121} {g g' e e' : ℕ} {J : ℝ} (h : X.AuxNs1374 g e J) (hg : g ≤ g')
    (he : e' ≤ e) : X.AuxNs1374 g' e' J := by
  unfold AuxStruct121.AuxNs1374 AuxStruct121.AuxNs32 AuxStruct121.aux_sym_7257 AuxStruct121.AuxNs296 at h ⊢
  obtain ⟨hs, hT, aux_sym_8119, hgen⟩ := h
  have aux_sym_5952 : (0 : ℝ) ≤ J := (Nat.cast_nonneg e).trans aux_sym_8119.1
  have h_step_52882 : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have heR : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨⟨hs.indep, hs.base, hs.top, hs.card_le.trans hg, fun j => aux_sym_10705 (hs.size.1 j) hg,
    fun l => aux_sym_10705 (hs.size.2.1 l) hg, fun i => aux_sym_10705 (hs.size.2.2 i) hg⟩,
    ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right h_step_52882 aux_sym_5952),
      fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right h_step_52882 aux_sym_5952)⟩,
    ⟨heR.trans aux_sym_8119.1, fun k => (mul_le_mul_of_nonneg_right heR (aux_le_lem_7899 _)).trans (aux_sym_8119.2 k)⟩,
    fun f hf => hgen f (aux_sym_10705 hf he)⟩

private theorem aux_sym_10227 {K : Type} [Field K] (z : AuxStruct13 K ℚ) {N : ℕ} (u : Fin N → K)
    (hu : ∀ l, u l ∈ z.A) (P : MvPolynomial (Fin N) ℤ) :
    MvPolynomial.aeval u P ∈ z.A ∧
      z.val (MvPolynomial.aeval u P) = MvPolynomial.aeval (fun l => z.val (u l)) P := by
  induction P using MvPolynomial.induction_on
  next c =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A c, aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_eq_lem_60 z c⟩
  next p q hp hq =>
    rw [map_add, map_add]
    exact ⟨z.A.add_mem hp.1 hq.1, by
      rw [aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_lem_530 z hp.1 hq.1, hp.2, hq.2]⟩
  next p n hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨z.A.mul_mem hp.1 (hu n), by
      rw [aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_lem_585 z hp.1 (hu n), hp.2]⟩

private theorem mvpoly_exp_mem_lem {N : ℕ} (P : MvPolynomial (Fin N) ℤ) (q : Fin N → ℚ) (d : ℕ) (B : ℝ)
    (hd : P.totalDegree ≤ d) (hq : ∀ n, ht (q n) ≤ B) :
    AuxNs2776 ((∏ n, ((q n).den : ℚ) ^ d) * MvPolynomial.aeval q P)
      ((∑ α ∈ P.support, ((P.coeff α).natAbs : ℝ)) * Real.exp B ^ (N * d)) := by
  classical
  have hsum : MvPolynomial.aeval q P = ∑ α ∈ P.support, (P.coeff α : ℚ) * ∏ n, q n ^ α n := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp
  rw [hsum, Finset.mul_sum, Finset.sum_mul]
  refine AuxNs2776.aux_sym_39 P.support
    (fun α => (∏ n, ((q n).den : ℚ) ^ d) * ((P.coeff α : ℚ) * ∏ n, q n ^ α n))
    (fun α => ((P.coeff α).natAbs : ℝ) * Real.exp B ^ (N * d)) fun α hα => ?_
  have h_step_54590 : ∀ n, α n ≤ d := fun n => (MvPolynomial.monomial_le_degreeOf n hα).trans
    ((MvPolynomial.degreeOf_le_totalDegree _ n).trans hd)
  have hsplit : (∏ n, ((q n).den : ℚ) ^ d) * ((P.coeff α : ℚ) * ∏ n, q n ^ α n) =
      (P.coeff α : ℚ) * ∏ n, (((q n).den : ℚ) ^ (d - α n) * (((q n).den : ℚ) * q n) ^ α n) := by
    have h : ∀ n, ((q n).den : ℚ) ^ (d - α n) * (((q n).den : ℚ) * q n) ^ α n =
        ((q n).den : ℚ) ^ d * q n ^ α n := by
      intro n; rw [mul_pow, ← mul_assoc, pow_sub_mul_pow _ (h_step_54590 n)]
    simp_rw [h, Finset.prod_mul_distrib]
    ring
  have aux_sym_4200 : Real.exp B ^ (N * d) = ∏ n : Fin N, (Real.exp B ^ (d - α n) * Real.exp B ^ α n) := by
    rw [Finset.prod_congr rfl fun n _ => pow_sub_mul_pow _ (h_step_54590 n), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm d N]
  rw [hsplit, aux_sym_4200]
  refine AuxNs2776.mul ⟨P.coeff α, rfl, by rw [Nat.cast_natAbs, Int.cast_abs]⟩
    (AuxNs2776.aux_decl_100 _ _ _ fun n _ => ?_)
  exact (((AuxNs2776.natCast _).mono ((exp_le_lem_303 _).trans (Real.exp_le_exp.2 (hq n)))).pow _).mul
    (((exp_lem_59 _).mono (Real.exp_le_exp.2 (hq n))).pow _)

private theorem aux_lem_11 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G' g ∧
    g + 1 + G (g + (g + 1) + (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g +
      g * ((G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g)) ≤ G' g ∧
    G (G g) ≤ G' g := by
  have h := hL.1
  have e1 : g + 1 ≤ G^[1] g := h.aux_sym_117 g
  have h_step_44587 : G g ≤ G^[1] g := le_rfl
  have g1 : g ≤ G^[1] g := h.aux_sym_582 1 g
  have c1 : G (G g) ≤ G^[2] g := le_rfl
  have e2 : G g * g ≤ G^[2] g := h.aux_sym_351 h_step_44587 g1
  have aux_sym_10146 : g + 1 + G g * g ≤ G^[3] g := h.aux_sym_266 (h.up (j := 2) e1 (by norm_num)) e2
  have aux_sym_3185 : G g * (g + 1 + G g * g) ≤ G^[4] g := h.aux_sym_351 (h.up (j := 3) h_step_44587 (by norm_num)) aux_sym_10146
  have aux_sym_8362 : G g * (g + 1 + G g * g) * G (G g) ≤ G^[5] g :=
    h.aux_sym_351 aux_sym_3185 (h.up (j := 4) c1 (by norm_num))
  have h_step_3199 : 2 ≤ G^[5] g := by have := h.aux_le_lem_9459 5 g; omega
  have aux_sym_4723 : G g * (g + 1 + G g * g) * G (G g) + 2 ≤ G^[6] g := h.aux_sym_266 aux_sym_8362 h_step_3199
  have p2 : (g + 1) ^ g ≤ G^[2] g := h.aux_sym_32 e1 g1
  have aux_sym_9378 : (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G^[7] g :=
    h.aux_sym_351 aux_sym_4723 (h.up (j := 6) p2 (by norm_num))
  have h_step_11517 : g * ((G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g) ≤ G^[8] g :=
    h.aux_sym_351 (h.up (j := 7) g1 (by norm_num)) aux_sym_9378
  have s2 : g + (g + 1) ≤ G^[2] g := h.aux_sym_266 g1 e1
  have h_step_12797 : g + (g + 1) + (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G^[8] g :=
    h.aux_sym_266 (h.up (j := 7) s2 (by norm_num)) aux_sym_9378
  have h_step_5113 := h.aux_sym_266 h_step_12797 h_step_11517
  have h_step_54903 := h.aux_le_lem_6 h_step_5113
  have aux_sym_3650 := h.aux_sym_266 (h.up (j := 10) e1 (by norm_num)) h_step_54903
  exact ⟨hL.le aux_sym_9378 (by norm_num), hL.le aux_sym_3650 (by norm_num), hL.le c1 (by norm_num)⟩

theorem aux_lem_8680 : auxDef_4901 := by
  intro G G' hL values aux_sym_4798 degree g
  classical
  obtain ⟨h_step_515, hbG, aux_sym_4071⟩ := aux_lem_11 hL g
  have hmono : Monotone G := hL.1.1
  set c1 : ℕ := G (G g) with hc1
  set aux_sym_10146 : ℕ := g + 1 + G g * g with hc3
  set aux_sym_10389 : ℕ := G g * aux_sym_10146 * c1 with h_step_24035
  set k : ℕ := (aux_sym_10389 + 2) * (g + 1) ^ g with hk
  set aux_sym_10304 : ℕ := G (g + (g + 1) + k + g * k) with h_step_4260
  have aux_sym_6142 : 0 < k := by positivity
  refine ⟨k, h_step_515, aux_sym_6142, fun X r v i J h_step_14730 h_step_31574 hcomm => ?_⟩
  have hr : X.AuxNs32 g ∧ X.aux_sym_7257 g J ∧ X.AuxNs296 (G' g) J ∧ auxDef_12161 (G' g) X.y X.z := h_step_14730
  have aux_sym_2965 : AuxNs302 g X.toAuxStruct16 X.y X.c X.w := hr.1
  have aux_sym_5952 : ((G' g : ℕ) : ℝ) ≤ J := hr.2.2.1.1
  have h_step_35628 : 0 ≤ J := (Nat.cast_nonneg _).trans aux_sym_5952
  have h_step_47391 : r ≤ g := by
    have h1 := (aux_sym_4798 X g (Fin r) v hr.1 h_step_31574).1
    have h2 := aux_sym_2965.card_le
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨N, u, hN, hu, hP⟩ := degree X r g v hr.1 h_step_31574
  have h_step_14415 : X.AuxNs1374 (G g) (G (G g)) J := aux_lem_20275 h_step_14730 (hL.1.aux_sym_117 g).le aux_sym_4071
  have h_step_5188 : auxDef_12161 (G (G g)) X.y X.z := h_step_14415.2.2.2
  have aux_sym_1515 : ∀ l, u l ∈ X.z.A ∧ ht (X.z.val (u l)) ≤ (c1 : ℝ) * J := fun l =>
    ⟨h_step_5188 (u l) (aux_sym_10705 (hu l) (hL.1.aux_sym_117 _).le),
      ((values X (G g) J).2 h_step_14415 (u l) (hu l)).2.1⟩
  let x : (Fin r → Fin (g * k)) → (Fin (r + 1) → Fin k) → X.K := fun e b =>
    if h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, aux_decl_297 p.2 j = e j then
      aux_sym_133 (v ∘ h.choose.2) (aux_decl_196 (X.T ∘ i) b) else 0
  have hx : ∀ m < g * k, ∀ a : Fin m → Fin r, ∃ e, ∀ b,
      aux_sym_133 (v ∘ a) (aux_decl_196 (X.T ∘ i) b) = x e b := by
    intro m hm a
    let e : Fin r → Fin (g * k) := fun j => ⟨aux_decl_297 a j, (aux_le_lem_100 a j).trans_lt hm⟩
    have h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, aux_decl_297 p.2 j = e j :=
      ⟨⟨⟨m, hm⟩, a⟩, fun j => rfl⟩
    refine ⟨e, fun b => ?_⟩
    have hxe : x e b = aux_sym_133 (v ∘ h.choose.2) (aux_decl_196 (X.T ∘ i) b) := by
      simp only [x, dite_eq_left h]
    rw [hxe, eq_of_derivation_lem_291 v hcomm a h.choose.2 fun j => (h.choose_spec j).symm]
  have hPx : ∀ e b, ∃ P : MvPolynomial (Fin N) ℤ, P.totalDegree ≤ aux_sym_10146 * k ∧
      ∑ α ∈ P.support, (P.coeff α).natAbs ≤ 2 ^ aux_sym_10304 ∧ MvPolynomial.aeval u P = x e b := by
    intro e b
    by_cases h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, aux_decl_297 p.2 j = e j
    · obtain ⟨P, h_step_28935, hPb, hPe⟩ := hP (r + 1) k h.choose.1 i h.choose.2 b
      have hm : (h.choose.1 : ℕ) < g * k := h.choose.1.2
      refine ⟨P, h_step_28935.trans ?_, hPb.2.trans (Nat.pow_le_pow_right two_pos (hmono ?_)), ?_⟩
      · calc (r + 1) * k + G g * (h.choose.1 : ℕ) ≤ (g + 1) * k + G g * (g * k) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ hm.le)
          _ = aux_sym_10146 * k := by rw [hc3]; ring_nf
      · exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (by omega) g) k) hm.le
      · rw [hPe]; simp only [x, dite_eq_left h]
    · exact ⟨0, by simp, by simp, by simp only [x, dite_eq_right h, map_zero]⟩
  choose P h_step_28935 hPc hPe using hPx
  set Δ : ℚ := ∏ l, ((X.z.val (u l)).den : ℚ) ^ (aux_sym_10146 * k) with hΔ
  have h_step_36501 : Δ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (Rat.den_nz _))
  have hvx : ∀ e b, X.z.val (x e b) = MvPolynomial.aeval (fun l => X.z.val (u l)) (P e b) :=
    fun e b => by rw [← hPe e b]; exact (aux_sym_10227 X.z u (fun l => (aux_sym_1515 l).1) (P e b)).2
  set B : ℝ := aux_sym_10304 + aux_sym_10389 * k * J with hB
  have hB0 : 0 ≤ B := by positivity
  have hentry : ∀ e b, AuxNs2776 (Δ * X.z.val (x e b)) (Real.exp B) := by
    intro e b
    rw [hvx]
    refine (mvpoly_exp_mem_lem (P e b) _ (aux_sym_10146 * k) (c1 * J) (h_step_28935 e b) fun l => (aux_sym_1515 l).2).mono ?_
    have hc : (∑ α ∈ (P e b).support, (((P e b).coeff α).natAbs : ℝ)) ≤ Real.exp aux_sym_10304 := by
      have h1 : (∑ α ∈ (P e b).support, (((P e b).coeff α).natAbs : ℝ)) ≤ (2 : ℝ) ^ aux_sym_10304 := by
        exact_mod_cast hPc e b
      refine h1.trans ?_
      calc (2 : ℝ) ^ aux_sym_10304 ≤ Real.exp 1 ^ aux_sym_10304 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
        _ = Real.exp aux_sym_10304 := by rw [← Real.exp_nat_mul, mul_one]
    have he : Real.exp (c1 * J) ^ (N * (aux_sym_10146 * k)) ≤ Real.exp (aux_sym_10389 * k * J) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h_step_42370 : (N : ℝ) ≤ G g := by exact_mod_cast hN
      have h0 : 0 ≤ (aux_sym_10146 : ℝ) * k * (c1 * J) := by positivity
      rw [h_step_24035]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right h_step_42370 h0]
    calc _ ≤ Real.exp aux_sym_10304 * Real.exp (aux_sym_10389 * k * J) :=
          mul_le_mul hc he (by positivity) (by positivity)
      _ = Real.exp B := by rw [← Real.exp_add]
  let M : Matrix (Fin r → Fin (g * k)) (Fin (r + 1) → Fin k) ℤ := fun e b => (hentry e b).choose
  have h_step_43725 : ∀ e b, (M e b : ℚ) = Δ * X.z.val (x e b) := fun e b => (hentry e b).choose_spec.1
  have hMb : ∀ e b, |(M e b : ℝ)| ≤ Real.exp B := fun e b => (hentry e b).choose_spec.2
  have aux_sym_1276 : (aux_sym_10389 + 2) * (g * k) ^ r ≤ k ^ (r + 1) := by
    have hg : g ^ r ≤ (g + 1) ^ g := (Nat.pow_le_pow_left (Nat.le_succ g) r).trans
      (Nat.pow_le_pow_right (Nat.succ_pos g) h_step_47391)
    calc (aux_sym_10389 + 2) * (g * k) ^ r = (aux_sym_10389 + 2) * g ^ r * k ^ r := by ring_nf
      _ ≤ (aux_sym_10389 + 2) * (g + 1) ^ g * k ^ r := Nat.mul_le_mul_right _     (Nat.mul_le_mul_left _ hg)
      _ = k ^ (r + 1) := by rw [hk]; ring_nf
  have h_step_9238 : Fintype.card (Fin r → Fin (g * k)) = (g * k) ^ r := by simp
  have h_step_5765 : Fintype.card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
  have hlt : (g * k) ^ r < k ^ (r + 1) := by
    have : 0 < k ^ (r + 1) := pow_pos aux_sym_6142 _
    rcases Nat.eq_zero_or_pos ((g * k) ^ r) with h0 | h0
    · omega
    · nlinarith [Nat.zero_le (aux_sym_10389 * (g * k) ^ r)]
  have hsize : (((g * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B) ≤
      (((k ^ (r + 1) : ℕ) : ℝ) - ((g * k) ^ r : ℕ)) * (k * J) := by
    have h_step_51366 : ((aux_sym_10389 : ℝ) + 2) * (((g * k) ^ r : ℕ) : ℝ) ≤ ((k ^ (r + 1) : ℕ) : ℝ) := by
      exact_mod_cast aux_sym_1276
    have h_step_12408 : (0 : ℝ) ≤ (((g * k) ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
    have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6142
    have aux_sym_5417 : Real.log ((k ^ (r + 1) : ℕ) : ℝ) ≤ (g + 1) * k := by
      rw [Nat.cast_pow, Real.log_pow]
      have h1 : Real.log k ≤ k := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h2 : ((r + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.succ_le_succ h_step_47391
      have h3 : 0 ≤ Real.log k := Real.log_nonneg aux_sym_6640
      have h4 : (0 : ℝ) ≤ k := by positivity
      nlinarith [mul_le_mul h2 h1 h3 (by positivity)]
    have h_step_44171 : (g : ℝ) + 1 + aux_sym_10304 ≤ J := by
      have : ((g + 1 + aux_sym_10304 : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hbG
      push_cast at this
      linarith
    have h_step_27728 : 0 ≤ (k : ℝ) * J := by positivity
    have h_step_8069 : (0 : ℝ) ≤ aux_sym_10304 := Nat.cast_nonneg _
    have h_step_35130 : ((g : ℝ) + 1) * k + aux_sym_10304 ≤ k * J := by
      nlinarith [mul_le_mul_of_nonneg_left h_step_44171 (by positivity : (0 : ℝ) ≤ k),
        mul_le_mul_of_nonneg_right aux_sym_6640 h_step_8069]
    have hL' : Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B ≤ ((aux_sym_10389 : ℝ) + 1) * (k * J) := by
      rw [hB]; nlinarith
    calc (((g * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B)
        ≤ (((g * k) ^ r : ℕ) : ℝ) * (((aux_sym_10389 : ℝ) + 1) * (k * J)) := mul_le_mul_of_nonneg_left hL' h_step_12408
      _ = ((aux_sym_10389 : ℝ) + 1) * (((g * k) ^ r : ℕ) : ℝ) * (k * J) := by ring_nf
      _ ≤ (((k ^ (r + 1) : ℕ) : ℝ) - ((g * k) ^ r : ℕ)) * (k * J) :=
          mul_le_mul_of_nonneg_right (by linarith) h_step_27728
  obtain ⟨t, aux_sym_9449, h_step_13727, aux_sym_8993⟩ := matrix_exp_ne_zero_of_log_lem M B (k * J) hB0 hMb
    (by rw [h_step_9238, h_step_5765]; exact hlt) (by rw [h_step_9238, h_step_5765]; exact hsize)
  refine ⟨fun b => (t b : ℚ), fun h => aux_sym_9449 (funext fun b => by have := congrFun h b; simpa using this), ?_, ?_⟩
  · intro w b
    cases w with
    | none => simpa [aux_sym_5179, bound] using aux_sym_8993 b
    | some q =>
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have := padicNorm.of_int (p := q) (t b)
      simp only [aux_sym_5179, bound, Option.elim]
      exact_mod_cast this
  · intro m hm a
    obtain ⟨e, he⟩ := hx m hm a
    have h := congrFun h_step_13727 e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    have h' : Δ * ∑ b, (t b : ℚ) * X.z.val (x e b) = 0 := by
      rw [Finset.mul_sum]
      have h0 : ∑ b, ((M e b * t b : ℤ) : ℚ) = 0 := by exact_mod_cast h
      rw [← h0]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      rw [h_step_43725]
      ring_nf
    rw [show (∑ b, (t b : ℚ) * X.z.val (aux_sym_133 (v ∘ a) (aux_decl_196 (X.T ∘ i) b))) =
        ∑ b, (t b : ℚ) * X.z.val (x e b) from Finset.sum_congr rfl fun b _ => by rw [he b]]
    exact (mul_eq_zero.1 h').resolve_left h_step_36501

end aux_sym_5167.V.AuxNs1934.AuxNs5464
