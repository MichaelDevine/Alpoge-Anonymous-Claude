import Mathlib
import Proofs.MatrixLinear.SchemesCurvesNsPrime258

set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618

section schemesCurvesDef_280
variable (T : CombinatoricsGraphNs618)

theorem artin_galois_eq_zero_lem_906 (f : T.R) (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn AlgebraicNumbers id ({f} : Set T.R) := (linearIndepOn_singleton_iff AlgebraicNumbers).2 hf
  have h2 := T.ind {f} h1
  have h3 := (linearIndepOn_singleton_iff ℂ).1 h2
  apply h3
  funext x
  exact h x

theorem artin_galois_eq_zero_of_sum_lem_38 (g : ℕ → T.R) (L : ℕ) (hg : ∀ j, T.PolynomialRingsNs64 j (g j))
    (hs : ∑ j ∈ Finset.range L, g j = 0) (j : ℕ) (hj : j < L) : g j = 0 := by
  apply artin_galois_eq_zero_lem_906
  intro x
  let P : Polynomial ℂ := ∑ i ∈ Finset.range L, Polynomial.C (T.ev x (g i)) * Polynomial.X ^ i
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ s : ℂ, s ≠ 0 → P.eval s = 0 := by
    intro s hs0
    have e : ∀ i, T.ev (Units.mk0 s hs0 • x) (g i) = s ^ i * T.ev x (g i) := fun i => hg i _ x
    have h0 : T.ev (Units.mk0 s hs0 • x) (∑ i ∈ Finset.range L, g i) = 0 := by rw [hs, map_zero]
    rw [map_sum] at h0
    simp only [e] at h0
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h0]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro s hs
    exact witt_subspace_prop_of_mvpoly_poly_lem_138 s hs
  have hc := congrArg (fun q => Polynomial.coeff q j) hP
  simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  simpa [Finset.sum_ite_eq, hj] using hc

theorem artin_galois_eq_lem_10120 (j : ℕ) : T.PolynomialRingsNs64 j 0 := fun s x => by simp

theorem artin_galois_eq_lem_6318 {j : ℕ} {f g : T.R} (hf : T.PolynomialRingsNs64 j f) (hg : T.PolynomialRingsNs64 j g) : T.PolynomialRingsNs64 j (f + g) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    have h2 : T.ev (s • x) g = s.1 ^ j * T.ev x g := hg s x
    show T.ev (s • x) (f + g) = s.1 ^ j * T.ev x (f + g)
    rw [map_add, map_add, h1, h2]; ring

theorem artin_galois_eq_lem_10460 {j : ℕ} {f : T.R} (hf : T.PolynomialRingsNs64 j f) : T.PolynomialRingsNs64 j (-f) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    show T.ev (s • x) (-f) = s.1 ^ j * T.ev x (-f)
    rw [map_neg, map_neg, h1]; ring

theorem artin_galois_eq_lem_2476 {j : ℕ} {f g : T.R} (hf : T.PolynomialRingsNs64 j f) (hg : T.PolynomialRingsNs64 j g) : T.PolynomialRingsNs64 j (f - g) := by
  rw [sub_eq_add_neg]; exact artin_galois_eq_lem_6318 T hf (artin_galois_eq_lem_10460 T hg)

theorem artin_galois_eq_lem_2458 {j l : ℕ} {f g : T.R} (hf : T.PolynomialRingsNs64 j f) (hg : T.PolynomialRingsNs64 l g) : T.PolynomialRingsNs64 (j + l) (f * g) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    have h2 : T.ev (s • x) g = s.1 ^ l * T.ev x g := hg s x
    show T.ev (s • x) (f * g) = s.1 ^ (j + l) * T.ev x (f * g)
    rw [map_mul, map_mul, h1, h2]; ring

theorem artin_galois_eq_lem_7532 : T.PolynomialRingsNs64 0 1 := fun s x => by simp

theorem artin_galois_eq_lem_1338 (b : AlgebraicNumbers) : T.PolynomialRingsNs64 0 (algebraMap AlgebraicNumbers T.R b) := fun s x => by simp

noncomputable def artinGaloisDef_264 (f : T.R) : ℕ := Classical.choose (T.matrixLinearDef_1292 f)
noncomputable def artinGaloisDef_412 (f : T.R) : ℕ → T.R := Classical.choose (Classical.choose_spec (T.matrixLinearDef_1292 f))
noncomputable def IsArtinGaloisLtPred66 (j : ℕ) (f : T.R) : T.R := if j < artinGaloisDef_264 T f then artinGaloisDef_412 T f j else 0

theorem sum_mem_lem_2090 (f : T.R) (j : ℕ) : T.PolynomialRingsNs64 j (artinGaloisDef_412 T f j) :=
  (Classical.choose_spec (Classical.choose_spec (T.matrixLinearDef_1292 f))).1 j

theorem sum_mem_lem_1404 (f : T.R) : f = ∑ j ∈ Finset.range (artinGaloisDef_264 T f), artinGaloisDef_412 T f j :=
  (Classical.choose_spec (Classical.choose_spec (T.matrixLinearDef_1292 f))).2

theorem artin_galois_eq_zero_lem_1000 (j : ℕ) (f : T.R) : T.PolynomialRingsNs64 j (IsArtinGaloisLtPred66 T j f) := by
  unfold IsArtinGaloisLtPred66; split_ifs
  · exact sum_mem_lem_2090 T f j
  · exact artin_galois_eq_lem_10120 T j

theorem sum_eq_zero_lem_96 (j : ℕ) (f : T.R) (h : artinGaloisDef_264 T f ≤ j) : IsArtinGaloisLtPred66 T j f = 0 := by
  unfold IsArtinGaloisLtPred66; rw [if_neg (by omega)]

theorem sum_mem_lem_740 (u : ℕ → T.R) (n L : ℕ) (prop_fld_1452 : n ≤ L) (hu : ∀ j, n ≤ j → u j = 0) :
    ∑ j ∈ Finset.range L, u j = ∑ j ∈ Finset.range n, u j := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.2 prop_fld_1452)
  intro j _ hj
  exact hu j (by simpa using hj)

theorem sum_eq_zero_lem_54 (f : T.R) : f = ∑ j ∈ Finset.range (artinGaloisDef_264 T f), IsArtinGaloisLtPred66 T j f := by
  conv_lhs => rw [sum_mem_lem_1404 T f]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  unfold IsArtinGaloisLtPred66; rw [if_pos (Finset.mem_range.1 hj)]

theorem artin_galois_eq_of_sum_lem_16 (f : T.R) (h : ℕ → T.R) (M : ℕ) (hh : ∀ j, T.PolynomialRingsNs64 j (h j))
    (hM : ∀ j, M ≤ j → h j = 0) (hf : f = ∑ j ∈ Finset.range M, h j) (j : ℕ) :
    IsArtinGaloisLtPred66 T j f = h j := by
  by_cases hj : j < artinGaloisDef_264 T f + M
  · have hs : ∑ i ∈ Finset.range (artinGaloisDef_264 T f + M), (IsArtinGaloisLtPred66 T i f - h i) = 0 := by
      rw [Finset.sum_sub_distrib,
        sum_mem_lem_740 T _ (artinGaloisDef_264 T f) _ (by omega) (fun i hi => sum_eq_zero_lem_96 T i f hi),
        sum_mem_lem_740 T _ M _ (by omega) hM, ← sum_eq_zero_lem_54 T f, ← hf, sub_self]
    exact sub_eq_zero.1 (artin_galois_eq_zero_of_sum_lem_38 T (fun i => IsArtinGaloisLtPred66 T i f - h i) _
      (fun i => artin_galois_eq_lem_2476 T (artin_galois_eq_zero_lem_1000 T i f) (hh i)) hs j hj)
  · rw [sum_eq_zero_lem_96 T j f (by omega), hM j (by omega)]

theorem artin_galois_eq_lem_7072 (d : ℕ) (e : T.R) (he : T.PolynomialRingsNs64 d e) (j : ℕ) :
    IsArtinGaloisLtPred66 T j e = if j = d then e else 0 := by
  refine artin_galois_eq_of_sum_lem_16 T e (fun j => if j = d then e else 0) (d + 1) (fun j => ?_) (fun j hj => ?_) ?_ j
  · split_ifs with h
    · subst h; exact he
    · exact artin_galois_eq_lem_10120 T j
  · rw [if_neg (by omega)]
  · rw [Finset.sum_ite_eq' (Finset.range (d + 1)) d, if_pos (Finset.mem_range.2 (by omega))]

theorem artin_galois_eq_zero_lem_126 (j : ℕ) : IsArtinGaloisLtPred66 T j 0 = 0 := by
  rw [artin_galois_eq_lem_7072 T 0 0 (artin_galois_eq_lem_10120 T 0) j]; split_ifs <;> rfl

theorem artin_galois_eq_lem_1724 (f g : T.R) (j : ℕ) : IsArtinGaloisLtPred66 T j (f + g) = IsArtinGaloisLtPred66 T j f + IsArtinGaloisLtPred66 T j g := by
  refine artin_galois_eq_of_sum_lem_16 T (f + g) (fun j => IsArtinGaloisLtPred66 T j f + IsArtinGaloisLtPred66 T j g) (artinGaloisDef_264 T f + artinGaloisDef_264 T g)
    (fun j => artin_galois_eq_lem_6318 T (artin_galois_eq_zero_lem_1000 T j f) (artin_galois_eq_zero_lem_1000 T j g)) (fun j hj => ?_) ?_ j
  · rw [sum_eq_zero_lem_96 T j f (by omega), sum_eq_zero_lem_96 T j g (by omega), add_zero]
  · rw [Finset.sum_add_distrib,
      sum_mem_lem_740 T _ (artinGaloisDef_264 T f) _ (by omega) (fun i hi => sum_eq_zero_lem_96 T i f hi),
      sum_mem_lem_740 T _ (artinGaloisDef_264 T g) _ (by omega) (fun i hi => sum_eq_zero_lem_96 T i g hi),
      ← sum_eq_zero_lem_54 T f, ← sum_eq_zero_lem_54 T g]

theorem artin_galois_eq_lem_1348 (f : T.R) (j : ℕ) : IsArtinGaloisLtPred66 T j (-f) = -IsArtinGaloisLtPred66 T j f := by
  have h := artin_galois_eq_lem_1724 T f (-f) j
  rw [add_neg_cancel, artin_galois_eq_zero_lem_126] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem artin_galois_le_lem_1224 (f g : T.R) (j : ℕ) : IsArtinGaloisLtPred66 T j (f - g) = IsArtinGaloisLtPred66 T j f - IsArtinGaloisLtPred66 T j g := by
  rw [sub_eq_add_neg, artin_galois_eq_lem_1724, artin_galois_eq_lem_1348, ← sub_eq_add_neg]

theorem artin_galois_le_lem_3254 (d : ℕ) (e : T.R) (he : T.PolynomialRingsNs64 d e) (f : T.R) (j : ℕ) :
    IsArtinGaloisLtPred66 T j (e * f) = if d ≤ j then e * IsArtinGaloisLtPred66 T (j - d) f else 0 := by
  refine artin_galois_eq_of_sum_lem_16 T (e * f) (fun j => if d ≤ j then e * IsArtinGaloisLtPred66 T (j - d) f else 0)
    (d + artinGaloisDef_264 T f) (fun j => ?_) (fun j hj => ?_) ?_ j
  · split_ifs with h
    · have := artin_galois_eq_lem_2458 T he (artin_galois_eq_zero_lem_1000 T (j - d) f)
      rwa [Nat.add_sub_cancel' h] at this
    · exact artin_galois_eq_lem_10120 T j
  · split_ifs with h
    · rw [sum_eq_zero_lem_96 T (j - d) f (by omega), mul_zero]
    · rfl
  · rw [Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range d, (if d ≤ x then e * IsArtinGaloisLtPred66 T (x - d) f else 0) = 0 :=
      Finset.sum_eq_zero (fun x hx => if_neg (by simp at hx; omega))
    have h2 : ∀ x, (if d ≤ d + x then e * IsArtinGaloisLtPred66 T (d + x - d) f else 0) = e * IsArtinGaloisLtPred66 T x f :=
      fun x => by rw [if_pos (by omega), Nat.add_sub_cancel_left]
    rw [h1, zero_add, Finset.sum_congr rfl (fun x _ => h2 x), ← Finset.mul_sum, ← sum_eq_zero_lem_54 T f]

theorem artin_galois_mem_lem_1136 (G : Set T.R) (hG : ∀ g ∈ G, ∃ d, T.PolynomialRingsNs64 d g) (f : T.R)
    (hf : f ∈ Subring.closure G) (j : ℕ) : IsArtinGaloisLtPred66 T j f ∈ Subring.closure G := by
  rw [Subring.mem_closure_iff] at hf
  revert j
  induction hf using AddSubgroup.closure_induction with
  | mem y hy =>
    induction hy using Submonoid.closure_induction_left with
    | one =>
      intro j
      rw [artin_galois_eq_lem_7072 T 0 1 (artin_galois_eq_lem_7532 T) j]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    | mul_left g hg y hy ih =>
      intro j
      obtain ⟨d, hd⟩ := hG g hg
      rw [artin_galois_le_lem_3254 T d g hd y j]
      split_ifs
      · exact mul_mem (Subring.subset_closure hg) (ih (j - d))
      · exact zero_mem _
  | zero => intro j; rw [artin_galois_eq_zero_lem_126]; exact zero_mem _
  | add x y hx hy ihx ihy => intro j; rw [artin_galois_eq_lem_1724]; exact add_mem (ihx j) (ihy j)
  | neg x hx ih => intro j; rw [artin_galois_eq_lem_1348]; exact neg_mem (ih j)

end schemesCurvesDef_280

section tower
variable {T : CombinatoricsGraphNs618} (m : T.MatrixLinearNs1644) (V : ValuationSubring ℂ)

theorem abs_mem_lem_388 (a : m.A V ⊤) (j : ℕ) : IsArtinGaloisLtPred66 T j a.1 ∈ m.A V ⊤ := by
  refine artin_galois_mem_lem_1136 T ((T.IsAbelianHeightsLePred24 V ⊤ : Set T.R) ∪ Set.range m.z) ?_ a.1 a.2 j
  rintro g (hg | ⟨i, rfl⟩)
  · obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hg
    exact ⟨0, artin_galois_eq_lem_1338 T b⟩
  · exact ⟨1, m.matrix_linear_mem_lem_1776 i⟩

theorem artin_galois_exists_lem_244 (w : m.A V ⊤) (hw : w ∈ m.coreArithmeticDef_62 V ⊤) (j : ℕ) :
    ∃ u ∈ m.coreArithmeticDef_62 V ⊤, u.1 = IsArtinGaloisLtPred66 T j w.1 := by
  suffices H : ∀ c : m.A V ⊤, ∀ j, ∃ u ∈ m.coreArithmeticDef_62 V ⊤, u.1 = IsArtinGaloisLtPred66 T j (c.1 * w.1) by
    simpa using H 1 j
  have hw' : w ∈ Submodule.span (m.A V ⊤)
      {a : m.A V ⊤ | ∃ b : AlgebraicNumbers, V.valuation (b : ℂ) < 1 ∧ a.1 = algebraMap AlgebraicNumbers T.R b} := hw
  clear hw
  induction hw' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, hxb⟩ := hx
    intro c j
    have hx' : x ∈ m.coreArithmeticDef_62 V ⊤ := Ideal.subset_span ⟨b, hb, hxb⟩
    refine ⟨⟨IsArtinGaloisLtPred66 T j c.1, abs_mem_lem_388 m V c j⟩ * x, Ideal.mul_mem_left _ _ hx', ?_⟩
    rw [mul_comm c.1 x.1, hxb, artin_galois_le_lem_3254 T 0 _ (artin_galois_eq_lem_1338 T b), if_pos (Nat.zero_le _),
      Nat.sub_zero, ← hxb, mul_comm]
    rfl
  | zero => intro c j; exact ⟨0, zero_mem _, by simp [artin_galois_eq_zero_lem_126]⟩
  | add x y hx hy ihx ihy =>
    intro c j
    obtain ⟨u₁, h₁, e₁⟩ := ihx c j
    obtain ⟨tensorLiouvilleDef_56, h₂, e₂⟩ := ihy c j
    exact ⟨u₁ + tensorLiouvilleDef_56, add_mem h₁ h₂, by simp only [AddMemClass.coe_add, mul_add, artin_galois_eq_lem_1724, e₁, e₂]⟩
  | smul c' x hx ih =>
    intro c j
    obtain ⟨u, hu, e⟩ := ih (c * c') j
    exact ⟨u, hu, by rw [e]; simp only [smul_eq_mul, MulMemClass.coe_mul, mul_assoc]⟩

theorem artin_galois_eq_lem_718 {κ : Type} [Field κ] (r : m.A V ⊤ →+* κ) (hr : ConvexMeasureNs1340 r) (d : ℕ) (D : m.A V ⊤)
    (hD : T.PolynomialRingsNs64 d D.1) (j : ℕ) (b : κ) (hb : idealDerivDef_2 r j b) (c : m.A V ⊤) (hc : r D * b = r c) :
    ∃ a : m.A V ⊤, T.PolynomialRingsNs64 (d + j) a.1 ∧ r D * b = r a := by
  obtain ⟨d₀, a₁, a₂, h1, h2, h_ne_zero_hyp_740, hba⟩ := hb
  have hw : c * a₂ - D * a₁ ∈ m.coreArithmeticDef_62 V ⊤ := by
    rw [← hr.1]
    rw [map_sub, map_mul, map_mul, ← hc, ← hba]; ring
  obtain ⟨u, hu, h_step_hyp_13926⟩ := artin_galois_exists_lem_244 m V _ hw (d + j + d₀)
  refine ⟨⟨IsArtinGaloisLtPred66 T (d + j) c.1, abs_mem_lem_388 m V c _⟩, artin_galois_eq_zero_lem_1000 T _ _, ?_⟩
  have h_eq_hyp_8248 : T.PolynomialRingsNs64 (d + j + d₀) (D.1 * a₁.1) := by
    have := artin_galois_eq_lem_2458 T hD h1
    rwa [show d + (d₀ + j) = d + j + d₀ by ring] at this
  have e : IsArtinGaloisLtPred66 T (d + j + d₀) (c * a₂ - D * a₁).1 = IsArtinGaloisLtPred66 T (d + j) c.1 * a₂.1 - D.1 * a₁.1 := by
    rw [show (c * a₂ - D * a₁).1 = a₂.1 * c.1 - D.1 * a₁.1 by push_cast; ring, artin_galois_le_lem_1224,
      artin_galois_le_lem_3254 T d₀ a₂.1 h2 c.1, if_pos (by omega), Nat.add_sub_cancel,
      artin_galois_eq_lem_7072 T _ _ h_eq_hyp_8248, if_pos rfl]
    ring
  have hr0 : r u = 0 := (hr.1 u).2 hu
  have hu' : u = ⟨IsArtinGaloisLtPred66 T (d + j) c.1, abs_mem_lem_388 m V c _⟩ * a₂ - D * a₁ :=
    Subtype.ext (h_step_hyp_13926.trans (e.trans rfl))
  rw [hu', map_sub, map_mul, map_mul, sub_eq_zero] at hr0
  have h3 : (r D * b) * r a₂ = r ⟨IsArtinGaloisLtPred66 T (d + j) c.1, abs_mem_lem_388 m V c _⟩ * r a₂ := by
    rw [hr0, mul_assoc, hba]
  exact mul_right_cancel₀ h_ne_zero_hyp_740 h3

end tower

def IsArtinGaloisExistsPred434 : Prop := ∀ (T : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644) K π s, m.PolynomialRingsNs30 K → ∃ (d : ℕ) (D : T.R), T.PolynomialRingsNs64 d D ∧
  ∀ K' V p, K ≤ K' → m.PolynomialRingsNs30 K' → m.CoreArithmeticNs3170 V K' π s p → ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), ConvexMeasureNs1340 r →
    ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧ ∀ b, r.IsIntegralElem b → ∃ c : m.A V ⊤, r D' * b = r c

theorem artin_galois_eq_lem_596 (h : IsArtinGaloisExistsPred434) : IsMatrixLinearExistsPred592 := by
  intro T m K π s hK
  obtain ⟨d, D, hD, H⟩ := h T m K π s hK
  refine ⟨d, D, hD, fun K' V p hKK' hK' hg κ _ r hr => ?_⟩
  obtain ⟨D', hD', coeff_ne_zero_of_val_lem, hc⟩ := H K' V p hKK' hK' hg κ r hr
  refine ⟨D', hD', coeff_ne_zero_of_val_lem, fun j b hb hint => ?_⟩
  obtain ⟨c, hc'⟩ := hc b hint
  exact artin_galois_eq_lem_718 m V r hr d D' (by rw [hD']; exact hD) j b hb c hc'

section euler
open Polynomial
open scoped Pointwise

theorem deriv_mem_of_inj_lem {R₀ κ : Type} [CommRing R₀] [IsDomain R₀] [IsIntegrallyClosed R₀] [Field κ]
    [Algebra R₀ κ] (hinj : Function.Injective (algebraMap R₀ κ)) (θ : κ) (G : R₀[X]) (hG : G.Monic)
    (h_step_hyp_18622 : aeval θ G = 0) (hG' : aeval θ (derivative G) ≠ 0)
    (hgen : ∀ y : κ, ∃ u ∈ Algebra.adjoin R₀ {θ}, ∃ v ∈ Algebra.adjoin R₀ {θ}, v ≠ 0 ∧ y * v = u)
    (b : κ) (hb : IsIntegral R₀ b) : aeval θ (derivative G) * b ∈ Algebra.adjoin R₀ {θ} := by
  have : FaithfulSMul R₀ κ := (faithfulSMul_iff_algebraMap_injective R₀ κ).2 hinj
  letI : Algebra (FractionRing R₀) κ := FractionRing.liftAlgebra R₀ κ
  haveI : IsScalarTower R₀ (FractionRing R₀) κ := FractionRing.isScalarTower_liftAlgebra R₀ κ
  have hθ : IsIntegral R₀ θ := ⟨G, hG, h_step_hyp_18622⟩
  obtain ⟨H, hH⟩ := minpoly.isIntegrallyClosed_dvd hθ h_step_hyp_18622
  have prop_fld_1538 : aeval θ (minpoly R₀ θ) = 0 := minpoly.aeval R₀ θ
  have diff_deriv_eq_lem_12 : aeval θ (derivative G) = aeval θ (derivative (minpoly R₀ θ)) * aeval θ H := by
    rw [hH, derivative_mul, map_add, map_mul, map_mul, prop_fld_1538, zero_mul, add_zero]
  have hM' : aeval θ (derivative (minpoly R₀ θ)) ≠ 0 := by
    intro h; apply hG'; rw [diff_deriv_eq_lem_12, h, zero_mul]
  have core_arithmetic_le_lem_5014 : aeval θ (derivative (minpoly (FractionRing R₀) θ)) = aeval θ (derivative (minpoly R₀ θ)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing R₀) hθ, derivative_map,
      aeval_map_algebraMap]
  have h_le_hyp_2330 : IsIntegral (FractionRing R₀) θ := hθ.tower_top
  have htop : Algebra.adjoin (FractionRing R₀) {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_le_hyp_2330.isAlgebraic, eq_top_iff]
    intro y _
    obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246, hyv⟩ := hgen y
    have hle : Algebra.adjoin R₀ {θ} ≤
        (IntermediateField.adjoin (FractionRing R₀) {θ}).toSubalgebra.restrictScalars R₀ := by
      rw [Algebra.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff.1 hz]
      exact IntermediateField.mem_adjoin_simple_self (FractionRing R₀) θ
    have hy : y = u * v⁻¹ := by rw [← hyv, mul_assoc, mul_inv_cancel₀ abs_sum_le_lem_246, mul_one]
    rw [hy]
    exact (IntermediateField.adjoin (FractionRing R₀) {θ}).mul_mem (hle hu)
      ((IntermediateField.adjoin (FractionRing R₀) {θ}).inv_mem (hle core_arithmetic_eq_lem_15176))
  have h_step_hyp_32760 : IntermediateField.adjoin (FractionRing R₀) {θ} = ⊤ := by
    rw [← IntermediateField.toSubalgebra_inj, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_le_hyp_2330.isAlgebraic,
      htop, IntermediateField.top_toSubalgebra]
  haveI : FiniteDimensional (FractionRing R₀) κ := by
    have h1 := IntermediateField.adjoin.finiteDimensional h_le_hyp_2330
    rw [h_step_hyp_32760] at h1
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have h_separable_hyp_6 : IsSeparable (FractionRing R₀) θ := by
    apply (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible h_le_hyp_2330)).2
    intro h0
    apply hM'
    rw [← core_arithmetic_le_lem_5014, h0, map_zero]
  haveI : Algebra.IsSeparable (FractionRing R₀) κ := by
    haveI h2 := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (FractionRing R₀) κ).2 h_separable_hyp_6
    refine ⟨fun y => ?_⟩
    have hy : y ∈ IntermediateField.adjoin (FractionRing R₀) {θ} := by rw [h_step_hyp_32760]; trivial
    have h3 := Algebra.IsSeparable.isSeparable (FractionRing R₀) (⟨y, hy⟩ : IntermediateField.adjoin (FractionRing R₀) {θ})
    unfold IsSeparable at h3 ⊢
    rwa [IntermediateField.minpoly_eq] at h3
  have key := traceForm_dualSubmodule_adjoin R₀ (FractionRing R₀) htop hθ
  have h_exists_hyp_286 : b ∈ (Algebra.traceForm (FractionRing R₀) κ).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin R₀ {θ})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have hint : IsIntegral R₀ (b * a) := hb.mul (adjoin_le_integralClosure hθ ha)
    have matrix_linear_mem_lem_1702 := Algebra.isIntegral_trace (L := FractionRing R₀) hint
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 matrix_linear_mem_lem_1702
    rw [Submodule.mem_one]
    exact ⟨c, by rw [hc, Algebra.traceForm_apply]⟩
  rw [key] at h_exists_hyp_286
  obtain ⟨a, ha, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h_exists_hyp_286
  have e : aeval θ (derivative G) *
      ((aeval θ (derivative (minpoly (FractionRing R₀) θ)))⁻¹ • a) = aeval θ H * a := by
    rw [core_arithmetic_le_lem_5014, smul_eq_mul, diff_deriv_eq_lem_12]
    field_simp
  rw [e]
  exact Subalgebra.mul_mem _ (Polynomial.aeval_mem_adjoin_singleton R₀ θ) ha

end euler

end PureShimura.SchemesCurvesNs
