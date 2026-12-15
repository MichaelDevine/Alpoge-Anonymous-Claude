module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart17

@[expose] public section

open Set Filter Topology

namespace PlacedTensorLiouville

namespace CoreArithmeticNs2526

theorem TendstoStruct12 {P : ℕ → Type} (G : ∀ n, ConvexMeasureNs1390 (P n)) (o : ∀ n, P n)
    (𝒰 : Ultrafilter ℕ) :
    ∃ (Q : Type) (H : ConvexMeasureNs1390 Q) (π : ∀ n, Q → P n),
      (∀ x : ∀ n, P n, (∃ b, ∀ n, (G n).d (o n) (x n) ≤ b) → ∃ q, ∀ n, π n q = x n) ∧
      (∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, π n (H.polynomial_rings_eq_lem_2166 p q r) = (G n).polynomial_rings_eq_lem_2166 (π n p) (π n q) r) ∧
      ∀ p q, Tendsto (fun n => (G n).d (π n p) (π n q)) 𝒰 (𝓝 (H.d p q)) := by
  let Q := {x : ∀ n, P n // ∃ b, ∀ n, (G n).d (o n) (x n) ≤ b}
  obtain ⟨F, hF, -⟩ := LogPlacedTensorCost.tendsto_eventually_lem_12 𝒰 (fun n => (G n).toLogPlacedTensorCost.tensorLiouvilleDef_10 fun q : Q => q.1 n)
    fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ => ⟨b + b', Eventually.of_forall fun n => by
      have := (G n).tensor_liouville_le_lem_212 (p n) (o n) (q n)
      rw [(G n).log_card_ne_zero_lem (p n) (o n)] at this
      simp only [LogPlacedTensorCost.tensor_liouville_eq_lem_166]
      linarith [hb n, hb' n]⟩
  have hg : ∀ (p q : Q) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
      ∃ b, ∀ n, (G n).d (o n) ((G n).polynomial_rings_eq_lem_2166 (p.1 n) (q.1 n) r) ≤ b := by
    rintro ⟨p, b, hb⟩ ⟨q, b', hb'⟩ r hr
    refine ⟨b + (b + b'), fun n => ?_⟩
    have h1 := (G n).tensor_liouville_le_lem_212 (o n) (p n) ((G n).polynomial_rings_eq_lem_2166 (p n) (q n) r)
    have h2 := (G n).tensor_liouville_le_lem_212 (p n) (o n) (q n)
    have h3 := mul_le_of_le_one_left ((G n).tensor_liouville_eq_zero_lem_14 (p n) (q n)) hr.2
    rw [((G n).prop_fld_1826 _ _ r hr).1] at h1
    rw [(G n).log_card_ne_zero_lem (p n) (o n)] at h2
    linarith [hb n, hb' n]
  let polynomial_rings_eq_lem_2166 : Q → Q → ℝ → Q := fun p q r =>
    if hr : r ∈ Icc (0 : ℝ) 1 then ⟨fun n => (G n).polynomial_rings_eq_lem_2166 (p.1 n) (q.1 n) r, hg p q r hr⟩ else p
  have hπ : ∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, (polynomial_rings_eq_lem_2166 p q r).1 n = (G n).polynomial_rings_eq_lem_2166 (p.1 n) (q.1 n) r :=
    fun n p q r hr => by simp only [polynomial_rings_eq_lem_2166, hr, ↓reduceDIte]
  have hd : ∀ p q, Tendsto (fun n => (G n).d (p.1 n) (q.1 n)) 𝒰 (𝓝 (F.d p q)) := fun p q => by
    simpa using LogPlacedTensorCost.tendsto_eq_lem_152 hF p q
  refine ⟨Q, ⟨F, polynomial_rings_eq_lem_2166, fun p q r hr => ?_⟩, fun n q => q.1 n, fun x hx => ⟨⟨x, hx⟩, fun _ => rfl⟩,
    hπ, hd⟩
  have e := fun n => (G n).prop_fld_1826 (p.1 n) (q.1 n) r hr
  refine ⟨tendsto_nhds_unique (hd p (polynomial_rings_eq_lem_2166 p q r)) ?_, tendsto_nhds_unique (hd (polynomial_rings_eq_lem_2166 p q r) q) ?_⟩
  · simpa only [hπ _ p q r hr, fun n => (e n).1] using (hd p q).const_mul r
  · simpa only [hπ _ p q r hr, fun n => (e n).2] using (hd p q).const_mul (1 - r)

variable {Λ P : Type} {pos : Λ → EuclideanPlaneR2} {R : ℝ} {c : Bool → Bool → Λ}

noncomputable def mvpoly_poly_exists_lem_126 (R t : ℝ) : ℝ := (t + R) / (2 * R)

theorem tensor_liouville_lt_of_abs_lem (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R) : mvpoly_poly_exists_lem_126 R t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem tensor_liouville_lt_lem_2 (hR : 0 < R) (s t : ℝ) : (mvpoly_poly_exists_lem_126 R s - mvpoly_poly_exists_lem_126 R t) * (2 * R) = s - t := by
  rw [mvpoly_poly_exists_lem_126, mvpoly_poly_exists_lem_126, ← sub_div, div_mul_cancel₀ _ (by positivity)]
  ring

theorem tensor_liouville_eq_zero_lem_54 (hR : 0 < R) : mvpoly_poly_exists_lem_126 R R = 1 := by
  rw [mvpoly_poly_exists_lem_126, div_eq_one_iff_eq (by positivity)]
  ring

theorem tensor_liouville_eq_zero_lem_32 : mvpoly_poly_exists_lem_126 R (-R) = 0 := by
  simp [mvpoly_poly_exists_lem_126]

theorem abs_le_lem_16 (hR : 0 < R) (a b : EuclideanPlaneR2) :
    dist a b ^ 2 =
      (2 * R) ^ 2 * ((mvpoly_poly_exists_lem_126 R (a 0) - mvpoly_poly_exists_lem_126 R (b 0)) ^ 2 + (mvpoly_poly_exists_lem_126 R (a 1) - mvpoly_poly_exists_lem_126 R (b 1)) ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    ← tensor_liouville_lt_lem_2 hR (a 0), ← tensor_liouville_lt_lem_2 hR (a 1)]
  ring

noncomputable def val_exists_lem (G : ConvexMeasureNs1390 P) (k : Bool → Bool → P) (R : ℝ) (a : EuclideanPlaneR2) : P :=
  IsCoreArithmeticLePred118 G (k false false) (k true false) (k true true) (k false true) (mvpoly_poly_exists_lem_126 R (a 0)) (mvpoly_poly_exists_lem_126 R (a 1))

def CoreArithmeticNs1004 (pos : Λ → EuclideanPlaneR2) (c : Bool → Bool → Λ) (G : ConvexMeasureNs1390 P) (ι : Λ → P) : Prop :=
  ∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)

section
variable (hR : 0 < R) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc

theorem tensor_liouville_eq_lem_666 {i j i' j' : Bool} (h : c i j = c i' j') : i = i' ∧ j = j' := by
  have h0 := congrArg (fun x => pos x 0) h
  have h1 := congrArg (fun x => pos x 1) h
  cases i <;> cases j <;> cases i' <;> cases j' <;> simp [hc] at h0 h1 ⊢ <;> linarith

theorem CoreArithmeticNs1004.IsMatrixCoeffMatrixEqZeroPred {G : ConvexMeasureNs1390 P} {ι : Λ → P} (h : CoreArithmeticNs1004 pos c G ι) (i j : Bool) {p : Λ}
    (hp : p ≠ c (!i) (!j)) :
    G.d (ι (c i j)) (ι p) ≤ dist (pos (c i j)) (pos p) :=
  h _ _ fun i' j' he => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := tensor_liouville_eq_lem_666 hR hc h1
    exact hp h2

theorem tensor_liouville_eq_lem_134 (i j : Bool) (a : EuclideanPlaneR2) : dist (pos (c i j)) a ^ 2 =
    (2 * R) ^ 2 *
      (((if i then 1 else 0) - mvpoly_poly_exists_lem_126 R (a 0)) ^ 2 + ((if j then 1 else 0) - mvpoly_poly_exists_lem_126 R (a 1)) ^ 2) := by
  rw [abs_le_lem_16 hR, hc]
  cases i <;> cases j <;> simp [tensor_liouville_eq_zero_lem_54 hR, tensor_liouville_eq_zero_lem_32]

theorem CoreArithmeticNs1004.fourCycleEndpoints {G : ConvexMeasureNs1390 P} {ι : Λ → P} (h : CoreArithmeticNs1004 pos c G ι) {i j i' j' : Bool}
    (hij : (i == i') ≠ (j == j')) :
    G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R := by
  refine (h.IsMatrixCoeffMatrixEqZeroPred hR hc i j fun he => ?_).trans
    ((pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_)
  · obtain ⟨rfl, rfl⟩ := tensor_liouville_eq_lem_666 hR hc he
    cases i <;> cases j <;> simp at hij
  · rw [tensor_liouville_eq_lem_134 hR hc, hc]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp [tensor_liouville_eq_zero_lem_54 hR, tensor_liouville_eq_zero_lem_32] at hij ⊢

private theorem CoreArithmeticNs1004.tensor_liouville_prop_lem_168 {G : ConvexMeasureNs1390 P} {ι : Λ → P} (h : CoreArithmeticNs1004 pos c G ι) (i j i' j' : Bool)
    (hij : (i == i') ≠ (j == j') := by decide) : G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R :=
  h.fourCycleEndpoints hR hc hij

theorem CoreArithmeticNs1004.abs_le_lem_258 {G : ConvexMeasureNs1390 P} {ι : Λ → P} (h : CoreArithmeticNs1004 pos c G ι) {a a' : EuclideanPlaneR2}
    (ha : ∀ i, |a i| ≤ R) (ha' : ∀ i, |a' i| ≤ R) :
    G.d (val_exists_lem G (fun i j => ι (c i j)) R a) (val_exists_lem G (fun i j => ι (c i j)) R a') ≤
      |a 0 - a' 0| + |a 1 - a' 1| := by
  have e : ∀ s t, |mvpoly_poly_exists_lem_126 R s - mvpoly_poly_exists_lem_126 R t| * (2 * R) = |s - t| := fun s t => by
    rw [← tensor_liouville_lt_lem_2 hR s t, abs_mul, abs_of_pos (mul_pos two_pos hR)]
  rw [← e (a 0), ← e (a 1)]
  exact abs_le_lem_1674 (h.tensor_liouville_prop_lem_168 hR hc false false true false)
    (h.tensor_liouville_prop_lem_168 hR hc true false true true) (h.tensor_liouville_prop_lem_168 hR hc true true false true)
    (h.tensor_liouville_prop_lem_168 hR hc false true false false) (tensor_liouville_lt_of_abs_lem hR (ha 0)) (tensor_liouville_lt_of_abs_lem hR (ha 1))
    (tensor_liouville_lt_of_abs_lem hR (ha' 0)) (tensor_liouville_lt_of_abs_lem hR (ha' 1))

theorem CoreArithmeticNs1004.zmod_eq_lem_268 {G : ConvexMeasureNs1390 P} {ι : Λ → P} (h : CoreArithmeticNs1004 pos c G ι)
    (hd : 4 * √2 * R ≤ G.d (ι (c true true)) (ι (c false false)) +
      G.d (ι (c true false)) (ι (c false true)))
    {a : EuclideanPlaneR2} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    G.d (val_exists_lem G (fun i j => ι (c i j)) R a) (ι p) = dist a (pos p) := by
  have sq := core_arithmetic_prop_lem_1616 G.toLogPlacedTensorCost (h.tensor_liouville_prop_lem_168 hR hc false false true false)
    (h.tensor_liouville_prop_lem_168 hR hc true false true true) (h.tensor_liouville_prop_lem_168 hR hc true true false true)
    (h.tensor_liouville_prop_lem_168 hR hc false true false false) (by rw [G.log_card_ne_zero_lem (ι (c false false))]; linarith)
  have key : ∀ i j, G.d (ι (c i j)) (ι p) ^ 2 ≤ (2 * R) ^ 2 * (((if i then 1 else 0) -
      mvpoly_poly_exists_lem_126 R (pos p 0)) ^ 2 + ((if j then 1 else 0) - mvpoly_poly_exists_lem_126 R (pos p 1)) ^ 2) := fun i j => by
    rw [← tensor_liouville_eq_lem_134 hR hc]
    by_cases hp' : p = c (!i) (!j)
    · subst hp'
      rw [tensor_liouville_eq_lem_134 hR hc, hc (!i) (!j)]
      cases i <;> cases j <;> simp [tensor_liouville_eq_zero_lem_54 hR, tensor_liouville_eq_zero_lem_32, G.log_card_ne_zero_lem (ι (c true true)),
        G.log_card_ne_zero_lem (ι (c false true)), sq.ac, sq.IsMvpolyPolyCardExistsPred10] <;> nlinarith
    · exact pow_le_pow_left₀ (G.tensor_liouville_eq_zero_lem_14 _ _) (h.IsMatrixCoeffMatrixEqZeroPred hR hc i j hp') 2
  simp only [Bool.forall_bool, Bool.false_eq_true, ↓reduceIte] at key
  obtain ⟨⟨matrixLinearDef_800, det_le_lem_16⟩, coreArithmeticDef_352, IsNormNormLePred⟩ := key
  refine (sq_eq_sq₀ (G.tensor_liouville_eq_zero_lem_14 _ _) dist_nonneg).1 ?_
  rw [abs_le_lem_16 hR]
  exact sq.core_arithmetic_eq_lem_20464 ⟨by linarith, by linarith, by linarith, by linarith⟩ (tensor_liouville_lt_of_abs_lem hR (hp 0))
    (tensor_liouville_lt_of_abs_lem hR (hp 1)) (tensor_liouville_lt_of_abs_lem hR (ha 0)) (tensor_liouville_lt_of_abs_lem hR (ha 1))

theorem CoreArithmeticNs1004.bound {G : ConvexMeasureNs1390 P} {ι : Λ → P} (h : CoreArithmeticNs1004 pos c G ι) (p : Λ) :
    G.d (ι (c false false)) (ι p) ≤ dist (pos (c false false)) (pos p) + 4 * R := by
  by_cases hp : p = c true true
  · subst hp
    linarith [G.tensor_liouville_le_lem_212 (ι (c false false)) (ι (c true false)) (ι (c true true)),
      h.tensor_liouville_prop_lem_168 hR hc false false true false, h.tensor_liouville_prop_lem_168 hR hc true false true true,
      dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
  · linarith [h.IsMatrixCoeffMatrixEqZeroPred hR hc false false hp]

theorem tendsto_eq_of_abs_lem {P : ℕ → Type} (G : ∀ n, ConvexMeasureNs1390 (P n)) (ι : ∀ n, Λ → P n)
    (h : ∀ n, CoreArithmeticNs1004 pos c (G n) (ι n))
    (hd : ∀ n : ℕ, 4 * √2 * R - 1 / (n + 1) ≤
      (G n).d (ι n (c true true)) (ι n (c false false)) +
        (G n).d (ι n (c true false)) (ι n (c false true)))
    {a : EuclideanPlaneR2} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    Tendsto (fun n => (G n).d (val_exists_lem (G n) (fun i j => ι n (c i j)) R a) (ι n p)) (hyperfilter ℕ)
      (𝓝 (dist a (pos p))) := by
  obtain ⟨Q, H, π, hlift, hπ, hlim⟩ := TendstoStruct12 G (fun n => ι n (c false false))
    (hyperfilter ℕ)
  choose ι' hι' using fun l => hlift (fun n => ι n l) ⟨_, fun n => (h n).bound hR hc l⟩
  have hd' : ∀ l m, Tendsto (fun n => (G n).d (ι n l) (ι n m)) (hyperfilter ℕ)
      (𝓝 (H.d (ι' l) (ι' m))) := fun l m => by
    simpa only [hι'] using hlim (ι' l) (ι' m)
  have hS : CoreArithmeticNs1004 pos c H ι' := fun l m hlm => le_of_tendsto' (hd' l m) fun n => h n l m hlm
  have hdiag := le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := 4 * √2 * R)).sub
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop))
    ((hd' _ _).add (hd' _ _)) hd
  rw [sub_zero] at hdiag
  have key := hlim (val_exists_lem H (fun i j => ι' (c i j)) R a) (ι' p)
  rw [hS.zmod_eq_lem_268 hR hc hdiag ha hp] at key
  simpa only [val_exists_lem, IsCoreArithmeticLePred118, hπ, hι', tensor_liouville_lt_of_abs_lem hR (ha 0), tensor_liouville_lt_of_abs_lem hR (ha 1)] using key

end

end CoreArithmeticNs2526

end PlacedTensorLiouville
