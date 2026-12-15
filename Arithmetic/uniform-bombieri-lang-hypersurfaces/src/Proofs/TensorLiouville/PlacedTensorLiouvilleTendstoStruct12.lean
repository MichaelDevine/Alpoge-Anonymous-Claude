module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart8

@[expose] public section

open Set Filter Topology

namespace PlacedTensorLiouville

namespace CoreArithmeticNs2526

theorem TendstoStruct12 {P : ℕ → Type} (G : ∀ n, ConvexMeasureNs1390 (P n)) (o : ∀ n, P n) (𝒰 : Ultrafilter ℕ) :
    ∃ (Q : Type) (H : ConvexMeasureNs1390 Q) (π : ∀ n, Q → P n),
      (∀ x : ∀ n, P n, (∃ b, ∀ n, (G n).d (o n) (x n) ≤ b) → ∃ q, ∀ n, π n q = x n) ∧
      (∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, π n (H.polynomial_rings_eq_lem_2166 p q r) = (G n).polynomial_rings_eq_lem_2166 (π n p) (π n q) r) ∧
      ∀ p q, Tendsto (fun n => (G n).d (π n p) (π n q)) 𝒰 (𝓝 (H.d p q)) := by
  classical
  let Q := {x : ∀ n, P n // ∃ b, ∀ n, (G n).d (o n) (x n) ≤ b}
  have bdd : ∀ p q : Q, ∃ b, ∀ n, (G n).d (p.1 n) (q.1 n) ≤ b := fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ =>
    ⟨b + b', fun n => ((G n).tensor_liouville_le_lem_212 _ (o n) _).trans (add_le_add ((G n).log_card_ne_zero_lem _ _ ▸ hb n) (hb' n))⟩
  obtain ⟨F, hF, -⟩ := LogPlacedTensorCost.tendsto_eventually_lem_12 𝒰 (fun n => (G n).tensorLiouvilleDef_10 fun q : Q => q.1 n) fun p q =>
    (bdd p q).imp fun b hb => .of_forall fun n => by rw [LogPlacedTensorCost.tensor_liouville_eq_lem_166]; exact hb n
  have lim : ∀ p q : Q, Tendsto (fun n => (G n).d (p.1 n) (q.1 n)) 𝒰 (𝓝 (F.d p q)) := fun p q => by
    simpa only [LogPlacedTensorCost.tensor_liouville_eq_lem_166] using LogPlacedTensorCost.tendsto_eq_lem_152 hF p q
  have h_step_hyp_29504 : ∀ p q : Q, ∀ r ∈ Icc (0 : ℝ) 1, ∃ b, ∀ n, (G n).d (o n) ((G n).polynomial_rings_eq_lem_2166 (p.1 n) (q.1 n) r) ≤ b :=
    fun p q r hr => by
      obtain ⟨b, hb⟩ := p.2
      obtain ⟨b', hb'⟩ := bdd p q
      refine ⟨b + b', fun n => ((G n).tensor_liouville_le_lem_212 _ (p.1 n) _).trans (add_le_add (hb n) ?_)⟩
      rw [((G n).prop_fld_1826 _ _ r hr).1]
      exact (mul_le_of_le_one_left ((G n).tensor_liouville_eq_zero_lem_14 _ _) hr.2).trans (hb' n)
  let polynomial_rings_eq_lem_2166 : Q → Q → ℝ → Q := fun p q r =>
    if hr : r ∈ Icc (0 : ℝ) 1 then ⟨fun n => (G n).polynomial_rings_eq_lem_2166 (p.1 n) (q.1 n) r, h_step_hyp_29504 p q r hr⟩ else p
  have h_eq_hyp_6910 : ∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, (polynomial_rings_eq_lem_2166 p q r).1 n = (G n).polynomial_rings_eq_lem_2166 (p.1 n) (q.1 n) r := fun n p q r hr => by
    simp only [polynomial_rings_eq_lem_2166, dite_eq_left hr]
  refine ⟨Q, ⟨F, polynomial_rings_eq_lem_2166, fun p q r hr => ⟨?_, ?_⟩⟩, fun n q => q.1 n, fun x hx => ⟨⟨x, hx⟩, fun _ => rfl⟩, h_eq_hyp_6910, lim⟩
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul r).congr fun n => ?_)
    rw [h_eq_hyp_6910 n p q r hr, ((G n).prop_fld_1826 _ _ r hr).1]
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul (1 - r)).congr fun n => ?_)
    rw [h_eq_hyp_6910 n p q r hr, ((G n).prop_fld_1826 _ _ r hr).2]

variable {Λ P : Type} {pos : Λ → EuclideanPlaneR2} {R : ℝ} {c : Bool → Bool → Λ}

noncomputable def mvpoly_poly_exists_lem_126 (R t : ℝ) : ℝ := (t + R) / (2 * R)

theorem tensor_liouville_lt_of_abs_lem (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R) : mvpoly_poly_exists_lem_126 R t ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith [(abs_le.1 ht).1]) (by positivity),
    (div_le_one (by positivity)).2 (by linarith [(abs_le.1 ht).2])⟩

theorem tensor_liouville_lt_lem_2 (hR : 0 < R) (s t : ℝ) : (mvpoly_poly_exists_lem_126 R s - mvpoly_poly_exists_lem_126 R t) * (2 * R) = s - t := by
  unfold mvpoly_poly_exists_lem_126; field_simp; ring

theorem tensor_liouville_eq_zero_lem_54 (hR : 0 < R) : mvpoly_poly_exists_lem_126 R R = 1 := by
  unfold mvpoly_poly_exists_lem_126; field_simp; ring

theorem tensor_liouville_eq_zero_lem_32 : mvpoly_poly_exists_lem_126 R (-R) = 0 := by simp [mvpoly_poly_exists_lem_126]

theorem abs_le_lem_16 (hR : 0 < R) (a b : EuclideanPlaneR2) :
    dist a b ^ 2 = (2 * R) ^ 2 * ((mvpoly_poly_exists_lem_126 R (a 0) - mvpoly_poly_exists_lem_126 R (b 0)) ^ 2 + (mvpoly_poly_exists_lem_126 R (a 1) - mvpoly_poly_exists_lem_126 R (b 1)) ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, ← tensor_liouville_lt_lem_2 hR (a 0),
    ← tensor_liouville_lt_lem_2 hR (a 1)]
  ring

noncomputable def val_exists_lem (G : ConvexMeasureNs1390 P) (k : Bool → Bool → P) (R : ℝ) (a : EuclideanPlaneR2) : P :=
  IsCoreArithmeticLePred118 G (k false false) (k true false) (k true true) (k false true) (mvpoly_poly_exists_lem_126 R (a 0)) (mvpoly_poly_exists_lem_126 R (a 1))

def CoreArithmeticNs1004 (pos : Λ → EuclideanPlaneR2) (c : Bool → Bool → Λ) (G : ConvexMeasureNs1390 P) (ι : Λ → P) : Prop :=
  ∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)

section
variable (hR : 0 < R) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc

theorem tensor_liouville_eq_lem_666 {i j i' j' : Bool} (h : c i j = c i' j') : i = i' ∧ j = j' := by
  have h' := (hc i j).symm.trans ((congrArg pos h).trans (hc i' j'))
  have h0 : (if i then R else -R) = if i' then R else -R := congrArg (· 0) h'
  have h1 : (if j then R else -R) = if j' then R else -R := congrArg (· 1) h'
  constructor
  · cases i <;> cases i' <;> simp at h0 ⊢ <;> linarith
  · cases j <;> cases j' <;> simp at h1 ⊢ <;> linarith

theorem CoreArithmeticNs1004.IsMatrixCoeffMatrixEqZeroPred {G : ConvexMeasureNs1390 P} {ι : Λ → P} (h : CoreArithmeticNs1004 pos c G ι) (i j : Bool) {p : Λ} (hp : p ≠ c (!i) (!j)) :
    G.d (ι (c i j)) (ι p) ≤ dist (pos (c i j)) (pos p) := by
  refine h _ _ fun i' j' he => hp ?_
  obtain ⟨rfl, rfl⟩ := tensor_liouville_eq_lem_666 hR hc (congrArg Prod.fst he)
  exact congrArg Prod.snd he

theorem tensor_liouville_eq_lem_134 (i j : Bool) (a : EuclideanPlaneR2) : dist (pos (c i j)) a ^ 2 =
    (2 * R) ^ 2 * (((if i then 1 else 0) - mvpoly_poly_exists_lem_126 R (a 0)) ^ 2 + ((if j then 1 else 0) - mvpoly_poly_exists_lem_126 R (a 1)) ^ 2) := by
  rw [abs_le_lem_16 hR, hc]
  cases i <;> cases j <;> simp [tensor_liouville_eq_zero_lem_54 hR, tensor_liouville_eq_zero_lem_32]

theorem CoreArithmeticNs1004.fourCycleEndpoints {G : ConvexMeasureNs1390 P} {ι : Λ → P} (h : CoreArithmeticNs1004 pos c G ι) {i j i' j' : Bool} (hij : (i == i') ≠ (j == j')) :
    G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R := by
  refine (h.IsMatrixCoeffMatrixEqZeroPred hR hc i j fun he => hij ?_).trans (le_of_sq_le_sq ?_ (by positivity))
  · obtain ⟨rfl, rfl⟩ := tensor_liouville_eq_lem_666 hR hc he
    cases i <;> cases j <;> rfl
  · rw [tensor_liouville_eq_lem_134 hR hc, hc]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp [tensor_liouville_eq_zero_lem_54 hR, tensor_liouville_eq_zero_lem_32] at hij ⊢

theorem CoreArithmeticNs1004.abs_le_lem_258 {G : ConvexMeasureNs1390 P} {ι : Λ → P} (h : CoreArithmeticNs1004 pos c G ι) {a a' : EuclideanPlaneR2} (ha : ∀ i, |a i| ≤ R)
    (ha' : ∀ i, |a' i| ≤ R) :
    G.d (val_exists_lem G (fun i j => ι (c i j)) R a) (val_exists_lem G (fun i j => ι (c i j)) R a') ≤ |a 0 - a' 0| + |a 1 - a' 1| := by
  refine (abs_le_lem_1674 (L := 2 * R) (h.fourCycleEndpoints hR hc (by simp)) (h.fourCycleEndpoints hR hc (by simp)) (h.fourCycleEndpoints hR hc (by simp))
    (h.fourCycleEndpoints hR hc (by simp)) (tensor_liouville_lt_of_abs_lem hR (ha 0)) (tensor_liouville_lt_of_abs_lem hR (ha 1)) (tensor_liouville_lt_of_abs_lem hR (ha' 0))
    (tensor_liouville_lt_of_abs_lem hR (ha' 1))).trans_eq ?_
  rw [← tensor_liouville_lt_lem_2 hR (a 0), ← tensor_liouville_lt_lem_2 hR (a 1), abs_mul _ (2 * R), abs_mul _ (2 * R),
    abs_of_pos (show 0 < 2 * R by positivity)]

theorem CoreArithmeticNs1004.zmod_eq_lem_268 {G : ConvexMeasureNs1390 P} {ι : Λ → P} (h : CoreArithmeticNs1004 pos c G ι)
    (hd : 4 * √2 * R ≤ G.d (ι (c true true)) (ι (c false false)) + G.d (ι (c true false)) (ι (c false true)))
    {a : EuclideanPlaneR2} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    G.d (val_exists_lem G (fun i j => ι (c i j)) R a) (ι p) = dist a (pos p) := by
  have sq : CoreArithmeticNs8 G.toLogPlacedTensorCost (2 * R) (ι (c false false)) (ι (c true false)) (ι (c true true)) (ι (c false true)) :=
    core_arithmetic_prop_lem_1616 _ (h.fourCycleEndpoints hR hc (by simp)) (h.fourCycleEndpoints hR hc (by simp)) (h.fourCycleEndpoints hR hc (by simp))
      (h.fourCycleEndpoints hR hc (by simp)) (by rw [G.log_card_ne_zero_lem (ι (c false false))]; linarith)
  have sum_ne_zero_of_abs_lem : ∀ i j, G.d (ι (c i j)) (ι p) ^ 2 ≤ (2 * R) ^ 2 *
      (((if i then 1 else 0) - mvpoly_poly_exists_lem_126 R (pos p 0)) ^ 2 + ((if j then 1 else 0) - mvpoly_poly_exists_lem_126 R (pos p 1)) ^ 2) := fun i j => by
    by_cases he : p = c (!i) (!j)
    · have diag : G.d (ι (c i j)) (ι (c (!i) (!j))) ^ 2 = 2 * (2 * R) ^ 2 := by
        cases i <;> cases j
        exacts [sq.ac, G.log_card_ne_zero_lem _ _ ▸ sq.IsMvpolyPolyCardExistsPred10, sq.IsMvpolyPolyCardExistsPred10, G.log_card_ne_zero_lem _ _ ▸ sq.ac]
      rw [he, diag, hc]
      cases i <;> cases j <;> simp [tensor_liouville_eq_zero_lem_54 hR, tensor_liouville_eq_zero_lem_32] <;> linarith
    · rw [← tensor_liouville_eq_lem_134 hR hc]
      exact pow_le_pow_left₀ (G.tensor_liouville_eq_zero_lem_14 _ _) (h.IsMatrixCoeffMatrixEqZeroPred hR hc i j he) 2
  refine (sq_eq_sq₀ (G.tensor_liouville_eq_zero_lem_14 _ _) dist_nonneg).1 ?_
  rw [abs_le_lem_16 hR]
  exact sq.core_arithmetic_eq_lem_20464 ⟨by simpa using sum_ne_zero_of_abs_lem false false, by simpa using sum_ne_zero_of_abs_lem true false, by simpa using sum_ne_zero_of_abs_lem true true,
    by simpa using sum_ne_zero_of_abs_lem false true⟩ (tensor_liouville_lt_of_abs_lem hR (hp 0)) (tensor_liouville_lt_of_abs_lem hR (hp 1)) (tensor_liouville_lt_of_abs_lem hR (ha 0)) (tensor_liouville_lt_of_abs_lem hR (ha 1))

theorem CoreArithmeticNs1004.bound {G : ConvexMeasureNs1390 P} {ι : Λ → P} (h : CoreArithmeticNs1004 pos c G ι) (p : Λ) :
    G.d (ι (c false false)) (ι p) ≤ dist (pos (c false false)) (pos p) + 4 * R := by
  by_cases he : p = c true true
  · have := G.tensor_liouville_le_lem_212 (ι (c false false)) (ι (c true false)) (ι (c true true))
    have h₁ := h.fourCycleEndpoints hR hc (i := false) (j := false) (i' := true) (j' := false) (by simp)
    have h₂ := h.fourCycleEndpoints hR hc (i := true) (j := false) (i' := true) (j' := true) (by simp)
    rw [he]
    linarith [dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
  · linarith [h.IsMatrixCoeffMatrixEqZeroPred hR hc false false he]

theorem tendsto_eq_of_abs_lem {P : ℕ → Type} (G : ∀ n, ConvexMeasureNs1390 (P n)) (ι : ∀ n, Λ → P n) (h : ∀ n, CoreArithmeticNs1004 pos c (G n) (ι n))
    (hd : ∀ n : ℕ, 4 * √2 * R - 1 / (n + 1) ≤
      (G n).d (ι n (c true true)) (ι n (c false false)) + (G n).d (ι n (c true false)) (ι n (c false true)))
    {a : EuclideanPlaneR2} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    Tendsto (fun n => (G n).d (val_exists_lem (G n) (fun i j => ι n (c i j)) R a) (ι n p)) (hyperfilter ℕ)
      (𝓝 (dist a (pos p))) := by
  obtain ⟨Q, H, π, hsurj, h_eq_hyp_6910, hlim⟩ := TendstoStruct12 G (fun n => ι n (c false false)) (hyperfilter ℕ)
  choose ι' hι using fun p => hsurj (fun n => ι n p) ⟨_, fun n => (h n).bound hR hc p⟩
  have short : CoreArithmeticNs1004 pos c H ι' := fun p q hpq =>
    le_of_tendsto' (hlim _ _) fun n => by rw [hι, hι]; exact h n p q hpq
  have full : 4 * √2 * R - 0 ≤
      H.d (ι' (c true true)) (ι' (c false false)) + H.d (ι' (c true false)) (ι' (c false true)) :=
    le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))
      ((hlim _ _).add (hlim _ _)) fun n => by simpa only [hι] using hd n
  rw [← short.zmod_eq_lem_268 hR hc (by linarith) ha hp]
  refine (hlim _ _).congr fun n => ?_
  simp only [val_exists_lem, IsCoreArithmeticLePred118, h_eq_hyp_6910 n _ _ _ (tensor_liouville_lt_of_abs_lem hR (ha 0)), h_eq_hyp_6910 n _ _ _ (tensor_liouville_lt_of_abs_lem hR (ha 1)), hι]

end

end CoreArithmeticNs2526

end PlacedTensorLiouville
