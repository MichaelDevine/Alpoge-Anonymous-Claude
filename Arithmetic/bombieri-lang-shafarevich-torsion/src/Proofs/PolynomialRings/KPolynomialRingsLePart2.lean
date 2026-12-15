import Proofs.ArtinGalois.KArtinGaloisSubset
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.K
open MvPolynomial Module
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)
open ArtinGaloisNs3042.D ArtinGaloisNs3042.PolynomialRingsNs1896 Set
variable {N L W c₀ p₀ : ℕ}
theorem polynomial_rings_le_lem_388 (h : 2 ≤ W) {a b : ℕ} (k : a ≤ b) : W ^ a ≤ W ^ b := Nat.pow_le_pow_right (by omega) k
theorem core_arithmetic_eq_lem_15122 (h : 2 ≤ W) {x y a b c : ℕ} (p : x ≤ W ^ a) (q : y ≤ W ^ b) (k : a < c ∧ b < c) : x + y ≤ W ^ c := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt k.1)
  have := p.trans (polynomial_rings_le_lem_388 h (Nat.le_of_lt_succ k.1))
  have := q.trans (polynomial_rings_le_lem_388 h (Nat.le_of_lt_succ k.2))
  rw [pow_succ]; nlinarith
theorem core_arithmetic_eq_lem_826 (h : 2 ≤ W) {x y a b c : ℕ} (p : x ≤ W ^ a) (q : y ≤ W ^ b) (k : a + b ≤ c) : x * y ≤ W ^ c :=
  (Nat.mul_le_mul p q).trans ((pow_add W a b).ge.trans (polynomial_rings_le_lem_388 h k))
theorem convex_measure_eq_lem_7308 (h : 2 ≤ W) {x a b c : ℕ} (p : x ≤ W ^ a) (k : a * b ≤ c) : x ^ b ≤ W ^ c :=
  (Nat.pow_le_pow_left p b).trans ((pow_mul W a b).ge.trans (polynomial_rings_le_lem_388 h k))
theorem polynomial_rings_le_lem_1244 (h : 2 ≤ W) {a : ℕ} (k : 1 ≤ a) : 2 ≤ W ^ a := h.trans (Nat.le_self_pow (by omega) W)
namespace ConvexMeasureNs1968
variable (w : ConvexMeasureNs1968 N L W c₀ p₀) {I : Type} (cc : I → w.μ.X → ArtinGaloisStruct462) (ε : ℝ)
def matrix_linear_eq_zero_of_norm_lem_2 (j : ℕ) (t : Fin (w.n j)) : (Fin N → ArtinGaloisStruct462) → ArtinGaloisStruct462 := absMeasurableDef (w.f' j) (w.A j t) (w.m j)
def ConvexMeasureGenNs (j : ℕ) : PolynomialRingsNs756 N := fun a b => ∀ t i, w.μ.artinGaloisDef_44 (cc i) (w.matrix_linear_eq_zero_of_norm_lem_2 j t) a b ≤ ε
def ArtinGaloisNs2082 (j n : ℕ) : PolynomialRingsNs756 N := fun a b => (∃ a₀ b₀, w.Dg a₀ b₀ ∧ a = abelian_heights_le_lem_94 w.f 0 a₀ j) ∧ ConvexMeasureSitesNs2 w.f' j n b ∧
  computable_eq_lem_34 (abelian_heights_le_lem_94 w.f' j b n) ≤ w.U + w.U ∧ ∀ i < n, w.ConvexMeasureGenNs cc ε (j + i) (abelian_heights_le_lem_94 w.f j a i) (abelian_heights_le_lem_94 w.f' j b i)
def IsPolynomialRingsNeZeroPred18 : Prop := ∀ j < L, ∀ a₀ b₀, w.Dg a₀ b₀ → ∀ y y', den (w.f' j) y ≠ 0 → den (w.f' j) y' ≠ 0 →
  arithmeticAction (w.f' j) y = arithmeticAction (w.f' j) y' → w.ConvexMeasureGenNs cc ε j (abelian_heights_le_lem_94 w.f 0 a₀ j) y → w.ConvexMeasureGenNs cc ε j (abelian_heights_le_lem_94 w.f 0 a₀ j) y' → y = y'
structure ComplexAnalyticNs18 [Fintype I] (e : ℕ) : Prop where
  s : ArtinGaloisNs818 w.f L W w.U
  s' : ArtinGaloisNs818 w.f' L W w.U
  e1 : c₀ + 2 ≤ e
  mem : ∀ i x, cc i x ∈ w.E
  card : W ^ c₀ * Fintype.card I ≤ W ^ e
  cont_eq_zero_lem : w.IsPolynomialRingsNeZeroPred18 cc (1 / (W ^ e : ℕ) + 1 / (W ^ e : ℕ))
theorem polynomial_rings_prop_lem_904 (h : 2 ≤ W) {j : ℕ} (hj : j < L) (t) {e : ℕ} (he : c₀ + 2 ≤ e) :
    ConvexMeasureDynNs w.E (W ^ e) (w.matrix_linear_eq_zero_of_norm_lem_2 j t) (polynomialRingsDef_188 (w.f' j) 0 ^ w.m j) :=
  have d := w.deg j hj
  have k := w.core_arithmetic_dvd_lem_44 j hj
  ⟨w.A j t, (k.2.2.2 t).1, pow_mem (S := mvpolyPolyDef_1420 w.E _) (tot_deg_exists_lem_2 d.2.2.2 0) _, (k.2.2.2 t).2.trans (polynomial_rings_le_lem_388 h (by omega)),
    (totalDegree_pow _ _).trans (core_arithmetic_eq_lem_826 h k.2.1 ((tot_deg_le_lem_70 _ _).trans (d.2.2.1.trans_le d.2.1)) he),
    fun y _ => by rw [map_pow]; exact congrArg (_ / · ^ _) (ideal_eq_zero_lem_10 _ _ y).symm⟩
theorem polynomial_rings_le_lem_644 (h : 2 ≤ W) {e : ℕ} (he : c₀ + 1 ≤ e) : w.U + w.U ≤ w.θ * (W ^ e : ℕ) := by
  have t : 0 < w.θ := pos_of_mul_pos_left (one_pos.trans_le (w.hU.1.trans w.hU.2)) (by positivity)
  have : ((W ^ c₀ + W ^ c₀ : ℕ) : ℝ) ≤ (W ^ e : ℕ) := Nat.cast_le.2 (core_arithmetic_eq_lem_15122 h le_rfl le_rfl ⟨he, he⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this t.le)
  push_cast; linarith [w.hU.2]
theorem PolynomialRingsStruct466 (hq : PolynomialRingsStruct318) (core_arithmetic_ne_zero_lem_632 : ArtinGaloisStruct360) (matrixDetMatrixDef_20 : IsFinrankEqZeroPred4) (h : 2 ≤ W) (hp : W ^ c₀ ≤ p₀) :
    ∃ (I : Type) (_ : Fintype I) (cc : I → w.μ.X → ArtinGaloisStruct462), w.ComplexAnalyticNs18 cc (8 * (c₀ + 2)) := by
  haveI := w.fin
  have u := w.polynomial_rings_le_lem_644 h (e := c₀ + 2) (by omega)
  have u1 := w.hU.1
  have CoreArithmeticNs1156 : 4 ≤ W ^ (c₀ + 2) := core_arithmetic_eq_lem_826 h (polynomial_rings_le_lem_1244 h le_rfl) (polynomial_rings_le_lem_1244 h le_rfl) (by omega)
  obtain ⟨cc, c1, c2⟩ := artin_galois_mem_of_finrank_lem_2 core_arithmetic_ne_zero_lem_632 matrixDetMatrixDef_20 w.μ w.finrank_le_fld_8.2 N CoreArithmeticNs1156 (by linarith)
  refine ⟨_, _, cc, ⟨h, u1, fun a => (hq.2.1 N a).1, fun j k => ⟨(w.deg j k).1, (w.deg j k).2.1⟩, fun j k a => (w.cr j k a).1⟩,
    ⟨h, u1, fun a => (hq.2.1 N a).1, fun j k => (w.deg j k).2.2.1 ▸ ⟨(w.deg j k).1, (w.deg j k).2.1⟩,
      fun j k a => (w.cr j k a).2⟩, by omega, c1, core_arithmetic_eq_lem_826 h le_rfl ((Fintype.card_fin _).trans_le (core_arithmetic_eq_lem_15122 h (core_arithmetic_eq_lem_826 h
        (polynomial_rings_le_lem_1244 h le_rfl) (convex_measure_eq_lem_7308 h le_rfl le_rfl) le_rfl) (pow_zero W).ge (c := 4 * c₀ + 10) (by omega))) (by omega),
    fun j hj a₀ b₀ d y y' n n' e k k' => ?_⟩
  obtain ⟨-, o, d⟩ := w.dg _ _ d
  obtain ⟨-, -, d1, d2, d3⟩ := d j hj.le
  have o := o j hj
  rw [zero_add] at o
  have le : 1 / ((W ^ (8 * (c₀ + 2)) : ℕ) : ℝ) + 1 / (W ^ (8 * (c₀ + 2)) : ℕ) ≤ 1 / ((W ^ (c₀ + 2) : ℕ) : ℝ) ^ 7 := by
    have p : (4 : ℝ) ≤ (W ^ (c₀ + 2) : ℕ) := by exact_mod_cast CoreArithmeticNs1156
    rw [mul_comm 8, pow_mul, Nat.cast_pow _ 8, ← add_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ _ 7]
    nlinarith [pow_pos (show (0 : ℝ) < (W ^ (c₀ + 2) : ℕ) by linarith) 7]
  obtain ⟨x, hx⟩ := c2 (Fin (w.n j) × Bool) Finset.univ (fun p => w.matrix_linear_eq_zero_of_norm_lem_2 j p.1) _ _ (fun p => cond p.2 y' y)
    (by simpa using core_arithmetic_eq_lem_826 h (w.core_arithmetic_dvd_lem_44 j hj).1 (polynomial_rings_le_lem_1244 h le_rfl) (by omega)) d2 fun p _ =>
      ⟨div_mem (mvpoly_poly_supp_le_lem_8 ((w.core_arithmetic_dvd_lem_44 j hj).2.2.2 _).1 fun l => (d1 l).2) (pow_mem ((congrArg (· ∈ w.E) (ideal_eq_zero_lem_10 _ 0 _)).mp
        (mvpoly_poly_supp_le_lem_8 (tot_deg_exists_lem_2 (w.deg j hj).2.2.2 0) fun l => (d1 l).2)) _), div_ne_zero (d3 hj _).1 (pow_ne_zero _ o),
        (d3 hj _).2.trans (by linarith), fun i => le_trans (by rcases p with ⟨t, _ | _⟩; exacts [k t i, k' t i]) le⟩
  exact (w.core_arithmetic_dvd_lem_44 j hj).2.2.1 _ (w.μ.sum_le_lem_288 x) (fun m a b => w.μ.int x m a (b.trans hp)) y y' n n' e fun t =>
    ⟨_, hx (t, false) (Finset.mem_univ _), hx (t, true) (Finset.mem_univ _)⟩
variable {w cc ε} {j n : ℕ} {a b : Fin N → ArtinGaloisStruct462}
theorem ArtinGaloisNs2082.left (h : w.ArtinGaloisNs2082 cc ε j n a b) (k : j + n ≤ L) : ConvexMeasureSitesNs2 w.f j n a ∧ computable_eq_lem_34 (abelian_heights_le_lem_94 w.f j a n) ≤ w.U + w.U := by
  obtain ⟨⟨a₀, b₀, d, rfl⟩, -⟩ := h
  obtain ⟨o, -, d⟩ := w.dg _ _ d
  have := o.shift k
  have e := (d _ k).1
  rw [abs_le_lem_936] at e
  rw [zero_add] at this e
  exact ⟨this, by linarith [w.hU.1]⟩
theorem ArtinGaloisNs2082.shift (s : ArtinGaloisNs818 w.f' L W w.U) (h : w.ArtinGaloisNs2082 cc ε j n a b) (k : j + n ≤ L) {i t : ℕ} (l : i + t ≤ n) :
    w.ArtinGaloisNs2082 cc ε (j + i) t (abelian_heights_le_lem_94 w.f j a i) (abelian_heights_le_lem_94 w.f' j b i) := by
  obtain ⟨⟨a₀, b₀, d, rfl⟩, o, e, c⟩ := h
  refine ⟨⟨a₀, b₀, d, by rw [abs_le_lem_936, zero_add]⟩, o.shift l, ?_, fun u hu => ?_⟩
  · rw [← abs_le_lem_936]; exact s.artin_galois_le_lem_1608 (zero_le_one.trans s.one) k o e l
  · rw [← abs_le_lem_936 (j := j), ← abs_le_lem_936 (j := j), add_assoc]; exact c _ (by omega)
theorem ArtinGaloisNs2082.le (s : ArtinGaloisNs818 w.f' L W w.U) (h : w.ArtinGaloisNs2082 cc ε j n a b) (k : j + n ≤ L) {t : ℕ} (l : t ≤ n) : w.ArtinGaloisNs2082 cc ε j t a b :=
  h.shift s k (i := 0) (by omega)
theorem polynomial_rings_ne_zero_lem_390 (w : ConvexMeasureNs1968 N L W c₀ p₀) (k : j + n ≤ L) : (mvpoly_poly_tot_deg_ne_zero_lem w.f' j n).d = (mvpoly_poly_tot_deg_ne_zero_lem w.f j n).d :=
  abs_eq_lem_1568 fun i _ => (w.deg _ (by omega)).2.2.1
end ConvexMeasureNs1968
theorem polynomial_rings_eq_lem_1480 {f : ℕ → PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N} {j n : ℕ} {b b' : Fin N → ArtinGaloisStruct462} (e : arithmeticAction (f j) b = arithmeticAction (f j) b')
    (d : den (f j) b' ≠ 0) (o : ConvexMeasureSitesNs2 f j (n + 1) b) : ConvexMeasureSitesNs2 f j (n + 1) b' ∧ abelian_heights_le_lem_94 f j b' (n + 1) = abelian_heights_le_lem_94 f j b (n + 1) := by
  have k : ∀ t, abelian_heights_le_lem_94 f j b' (t + 1) = abelian_heights_le_lem_94 f j b (t + 1) := fun t => by
    induction t with
    | zero => exact e.symm
    | succ t ih => exact congrArg (arithmeticAction _) ih
  refine ⟨fun i hi => ?_, k n⟩
  cases i with
  | zero => exact d
  | succ i => rw [k]; exact o _ hi
def ArtinGaloisNs94 (N e n κ m : ℕ) : Prop := ∀ L W c₀ p₀ (w : ConvexMeasureNs1968 N L W c₀ p₀) (I : Type) [Fintype I] (cc : I → w.μ.X → ArtinGaloisStruct462), w.ComplexAnalyticNs18 cc e →
  ∀ j, j + n ≤ L → PolynomialRingsNs216 (PolynomialRingsNs2168 (w.ArtinGaloisNs2082 cc (1 / (W ^ e : ℕ)) j n) (W ^ κ)) m
theorem polynomial_rings_exists_lem_184 (g1 : CoreArithmeticNs3954) (int : MvpolyPolyTotDegStruct20) (dom : MatrixLinearNs1186) (deg : IsArtinGaloisExistsPred578) (fix : ArtinGaloisStruct484) (IsSumPrimeExistsPred2 : IsMatrixDetLogNeZeroPred) {e n κ m : ℕ} (hm : N ≤ m) (hκ : 1 ≤ κ)
    (H : ArtinGaloisNs94 N e n κ (m + 1)) : ∃ n' κ', 1 ≤ κ' ∧ ArtinGaloisNs94 N e n' κ' m := by
  obtain ⟨c₁, g1⟩ := artin_galois_le_lem_3588 g1 N
  obtain ⟨c₂, nb⟩ := artin_galois_ne_lem_2 deg dom fix N
  obtain ⟨c₃, IsSumPrimeExistsPred2⟩ := artin_galois_prop_of_finrank_lem_2 IsSumPrimeExistsPred2 N
  obtain ⟨c₄, co⟩ := tot_deg_ne_zero_lem int dom N
  obtain ⟨a, matrix_linear_eq_lem_13958⟩ : ∃ a, a = κ * c₂ + 1 := ⟨_, rfl⟩
  obtain ⟨n₁, en⟩ : ∃ a, a = e * c₃ := ⟨_, rfl⟩
  obtain ⟨t, measurableDef_2⟩ : ∃ t, t = κ + e + 2 * (n₁ + 1) * c₃ + 4 := ⟨_, rfl⟩
  refine ⟨a + n + (n₁ + 1), t * c₄ + t + 2 * a + 1 + κ * c₁ + 1, by omega, fun L W c₀ p₀ w I _ cc B j hj Ω _ _ _ ξ η i o => ?_⟩
  haveI := w.fin
  have h := B.s.two
  have MatrixLinearNs352 := polynomial_rings_le_lem_1244 h hκ
  by_contra! r
  replace r : ((m + 1 : ℕ) : ℕ∞) ≤ artinGaloisDef_56 ArtinGaloisStruct462 (Sum.elim ξ η) := Order.add_one_le_of_lt r
  have H := H L W c₀ p₀ w I cc B
  have matrixLinearDef_936 := g1 _ (W ^ (t * c₄ + t + 2 * a + 1)) _ _ Ω ξ η MatrixLinearNs352 ((H j (by omega)).top i (o.matrix_det_eq_lem_252 (fun _ _ p => p.le B.s' hj
    (by omega)) (polynomial_rings_le_lem_388 h (by omega))) r) (fun _ _ p => p.le B.s' hj (by omega))
    (o.matrix_det_eq_lem_252 (fun _ _ p => p) (core_arithmetic_eq_lem_15122 h le_rfl (convex_measure_eq_lem_7308 h le_rfl le_rfl) (by omega)))
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := matrixLinearDef_936.IsAnalyticLtPred fun _ _ p => ⟨(p.left hj).1, p.2.1⟩
  have core_arithmetic_eq_of_matrix_lem_476 : ∀ s ≤ a, ArtinGaloisNs1940 (abelian_heights_le_lem_94 w.f j ξ s) (abelian_heights_le_lem_94 w.f' j η s) (W ^ (t * c₄ + t)) (w.ArtinGaloisNs2082 cc _ (j + s) (n + (n₁ + 1))) ∧
      CoreArithmeticNs146 (abelian_heights_le_lem_94 w.f j ξ s) ∧ ((m + 1 : ℕ) : ℕ∞) ≤ artinGaloisDef_56 ArtinGaloisStruct462 (Sum.elim (abelian_heights_le_lem_94 w.f j ξ s) (abelian_heights_le_lem_94 w.f' j η s)) ∧
      Top (PolynomialRingsNs2168 (w.ArtinGaloisNs2082 cc (1 / (W ^ e : ℕ)) (j + s) n) (W ^ κ)) (Sum.elim (abelian_heights_le_lem_94 w.f j ξ s) (abelian_heights_le_lem_94 w.f' j η s)) := fun s hs => by
    have l : s ≤ a + n + (n₁ + 1) := by omega
    have g := ArtinGaloisNs1940.push (w.polynomial_rings_ne_zero_lem_390 (j := j) (n := s) (by omega)) (matrixLinearDef_936.mono (fun _ _ p => p) (core_arithmetic_eq_lem_826 h le_rfl (core_arithmetic_eq_lem_826 h
      (polynomial_rings_le_lem_1244 h le_rfl) (B.s.abs_le_lem_1524 (by omega)).2 le_rfl) (a := t * c₄ + t) (by omega))) (matrix_linear_le_lem_2040.le l).mvpoly_poly_tot_deg_ne_zero_lem.1 (polynomial_rings_le_lem_1078.le l).mvpoly_poly_tot_deg_ne_zero_lem.1
      (P' := w.ArtinGaloisNs2082 cc _ (j + s) (n + (n₁ + 1))) fun x y p => ⟨((p.left hj).1.le l).mvpoly_poly_tot_deg_ne_zero_lem.1, (p.2.1.le l).mvpoly_poly_tot_deg_ne_zero_lem.1, by
        rw [((p.left hj).1.le l).mvpoly_poly_tot_deg_ne_zero_lem.2, (p.2.1.le l).mvpoly_poly_tot_deg_ne_zero_lem.2]; exact p.shift B.s' hj (by omega)⟩
    rw [(matrix_linear_le_lem_2040.le l).mvpoly_poly_tot_deg_ne_zero_lem.2, (polynomial_rings_le_lem_1078.le l).mvpoly_poly_tot_deg_ne_zero_lem.2] at g
    have i' := ncard_iff_lem.2 ((ncard_iff_lem.1 i).trans (card_ncard_le_lem_4 (artin_galois_subset_lem_20 dom (matrix_linear_le_lem_2040.le l))))
    have r' := r.trans (card_ncard_le_lem_4 (artin_galois_subset_lem_4 (artin_galois_subset_lem_20 dom (matrix_linear_le_lem_2040.le l)) (artin_galois_subset_lem_20 dom (polynomial_rings_le_lem_1078.le l))))
    exact ⟨g, i', r', (H _ (by omega)).top i' (g.mono (fun _ _ p => p.le B.s' (by omega) (by omega))
      (polynomial_rings_le_lem_388 h (by omega))).on r'⟩
  obtain ⟨s, hs, η', core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := nb _ _ w.f w.f' j a Ω ξ η MatrixLinearNs352 (fun _ h => h.1) (matrix_linear_le_lem_2040.le (by omega)) (polynomial_rings_le_lem_1078.le (by omega))
    (core_arithmetic_eq_of_matrix_lem_476 a le_rfl).2.2.2 (lt_of_lt_of_le (by norm_cast; omega) (core_arithmetic_eq_of_matrix_lem_476 a le_rfl).2.2.1)
    ((convex_measure_eq_lem_7308 h le_rfl le_rfl).trans_lt ((Nat.pow_lt_pow_right h (by omega)).trans_le (B.s'.abs_le_lem_1524 (by omega)).1))
  obtain ⟨g, i', -, submoduleDef_184⟩ := core_arithmetic_eq_of_matrix_lem_476 s hs.le
  have val_fld_6522 := polynomial_rings_le_lem_1078 s (by omega)
  have l1 : j + s + (n₁ + 1) ≤ L := by omega
  have sqrtNormIntegralDef : j + s + (n + (n₁ + 1)) ≤ L := by omega
  have core_arithmetic_le_lem_1308 : j + s < L := by omega
  replace g := g.mono (fun _ _ p => p.le B.s' sqrtNormIntegralDef (Nat.le_add_left _ n)) le_rfl
  have d := B.s.abs_le_lem_1524 l1
  have d' := convex_measure_eq_lem_7308 h d.2 (b := c₃) le_rfl
  have e1 := B.e1
  have matrix_linear_le_lem_2338 : ∀ x y, w.ArtinGaloisNs2082 cc (1 / (W ^ e : ℕ)) (j + s) (n₁ + 1) x y → CoreArithmeticNs3798 (mvpoly_poly_tot_deg_ne_zero_lem w.f (j + s) (n₁ + 1)) (w.U + w.U) x :=
    fun x y p => B.s.matrix_linear_le_lem_2338 l1 (p.left l1).1 (p.left l1).2
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := IsSumPrimeExistsPred2 _ _ _ _ w.μ _ _ Ω _ _ (W ^ e) _ (1 / (W ^ e : ℕ)) (Fin (w.n (j + s)) × I) (fun p => cc p.2)
    (fun p => w.matrix_linear_eq_zero_of_norm_lem_2 _ p.1) (polynomial_rings_le_lem_1244 h (by omega)) ((convex_measure_eq_lem_7308 h le_rfl (by omega)).trans d.1) (w.polynomial_rings_ne_zero_lem_390 l1)
    (w.finrank_le_fld_8.1.trans (Nat.le_self_pow (by omega) W)) (by linarith [w.hU.1]) (w.polynomial_rings_le_lem_644 h (by omega)) i'
    (fun p => ⟨_, w.polynomial_rings_prop_lem_904 h core_arithmetic_le_lem_1308 p.1 e1, by rw [map_pow, ideal_eq_zero_lem_10]; exact pow_ne_zero _ val_fld_6522⟩)
    (g.mono (fun x y p => ⟨matrix_linear_le_lem_2338 x y p, B.s'.matrix_linear_le_lem_2338 l1 p.2.1 p.2.2.1, fun u => p.2.2.2 0 (by omega) u.1 u.2⟩)
      (d'.trans (polynomial_rings_le_lem_388 h (by omega))))
  rw [Fintype.card_prod, Fintype.card_fin] at witt_subspace_eq_lem_336
  obtain ⟨ρ, r1, r2, matrix_linear_le_lem_238⟩ := co (W ^ t) _ _ Ω _ _ η' q (polynomial_rings_le_lem_1244 h (by omega)) (fun _ p => p.1.trans (polynomial_rings_le_lem_388 h (by omega)))
    (core_arithmetic_eq_lem_15122 h (witt_subspace_eq_lem_336.trans (core_arithmetic_eq_lem_826 h ((Nat.mul_le_mul_right _ (w.core_arithmetic_dvd_lem_44 _ core_arithmetic_le_lem_1308).1).trans B.card) d' le_rfl))
      (core_arithmetic_eq_lem_826 h (polynomial_rings_le_lem_1244 h le_rfl) (B.s'.deg _ core_arithmetic_le_lem_1308).2 le_rfl) (by omega)) submoduleDef_184 val_fld_6522 core_arithmetic_le_lem_1694 y2 h_val_hyp_172 core_arithmetic_exists_lem_182
  obtain ⟨x, y, p, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := g ρ (r1.trans (convex_measure_eq_lem_7308 h le_rfl (by omega))) r2
  obtain ⟨y', matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754, h_step_hyp_15942⟩ := matrix_linear_le_lem_238 x y linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 (p.2.1 0 (by omega))
  obtain ⟨h_norm_hyp_106, h_step_hyp_48712⟩ := polynomial_rings_eq_lem_1480 h_step_hyp_15942 polynomialRingsDef_754 p.2.1
  have := matrix_linear_ne_zero_lem_334 x y' matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 (matrix_linear_le_lem_2338 x y p) (B.s'.matrix_linear_le_lem_2338 l1 h_norm_hyp_106 (h_step_hyp_48712 ▸ p.2.2.1))
  obtain ⟨⟨a₀, b₀, dg, rfl⟩, p1, -, p2⟩ := p
  exact matrix_linear_mem_lem_1776 (B.cont_eq_zero_lem _ core_arithmetic_le_lem_1308 a₀ b₀ dg y y' (p1 0 (by omega)) polynomialRingsDef_754 h_step_hyp_15942
    (fun u v => (p2 0 (by omega) u v).trans (le_add_of_nonneg_right (by positivity))) fun u v => this (u, v)).symm
theorem sqrtNormIntegralDef (g1 : CoreArithmeticNs3954) (int : MvpolyPolyTotDegStruct20) (dom : MatrixLinearNs1186) (deg : IsArtinGaloisExistsPred578) (fix : ArtinGaloisStruct484) (IsSumPrimeExistsPred2 : IsMatrixDetLogNeZeroPred) (N e : ℕ) :
    ∃ n κ, 1 ≤ κ ∧ ArtinGaloisNs94 N e n κ N := by
  have : ∀ t ≤ N, ∃ n κ, 1 ≤ κ ∧ ArtinGaloisNs94 N e n κ (N + t) := fun t ht => by
    induction ht using Nat.decreasingInduction with
    | self => exact ⟨0, 1, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ξ η _ _ => by simpa using card_ncard_iff_lem (Sum.elim ξ η)⟩
    | of_succ t _ ih =>
      obtain ⟨n, κ, a, b⟩ := ih
      exact polynomial_rings_exists_lem_184 g1 int dom deg fix IsSumPrimeExistsPred2 (by omega) a b
  exact this 0 N.zero_le

end ArtinGaloisNs2890.K
