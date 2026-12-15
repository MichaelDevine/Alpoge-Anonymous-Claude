import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs760

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem artin_galois_exists_lem_16 (k : ArtinGaloisNs206) (hb : CoreArithmeticValuesNs L t) (N : CoreArithmeticNs172 L t) (b₀ : ArtinGaloisDefsNs6 L t) (s : ℝ≥0) : ∃ c : Ω, c ≠ 0 ∧
    ∀ b, (ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b₀ → s ≤ b.1 c) ∧ (¬ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b₀ → b.1 c ≤ 1) := by
  obtain ⟨hc, π, -, h1, h2, -⟩ := (k.artin_galois_eq_lem_4804 hb).card_le_lem_860 N
  obtain ⟨Q, hQ⟩ := @exists_ne _ (@Infinite.instNontrivial _ (k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_5518 L N.1)) (π b₀)
  obtain ⟨f, f1, f2⟩ := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_5480 L N.1 {Q} (π b₀) (fun _ => Q.polynomial_rings_exists_lem_18) (fun _ => 2) (by simpa using hQ.symm)
  have witt_subspace_eq_lem_336 := Q.matrix_linear_exists_lem_1188 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_3306
  have mvpolyPolyProdDef_12 : Q.nat_deg_exists_lem f = 1 := by
    rcases f1 Q (by simp) with h | h
    · rw [sub_eq_zero.1 h, witt_subspace_eq_lem_336]
    · rw [← add_sub_cancel Q.polynomial_rings_exists_lem_18 f, Q.core_arithmetic_eq_lem_19856 k.polynomial_rings_mem_of_has_deriv_deriv_lem (Q.matrix_linear_ne_zero_lem_230 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_3306) (by omega), witt_subspace_eq_lem_336]
  have linear_recurrence_eq_lem_96 : f ≠ 0 := fun h => by simp [h, Place.artin_galois_eq_zero_lem_4] at mvpolyPolyProdDef_12
  have reg : ∀ P, P ≠ π b₀ → P.suppSumProdDef 0 f := fun P hP => by
    by_cases h : P = Q
    · exact .inr (by rw [h, mvpolyPolyProdDef_12]; norm_num)
    · exact f2 P (by simpa using h) hP
  have neg : (π b₀).nat_deg_exists_lem f < 0 := not_le.1 fun h => by
    obtain ⟨c, rfl⟩ := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_4084 L N.1 f fun P => (em (P = π b₀)).elim (fun e => .inr (e ▸ h)) (reg P)
    rw [k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_270 L N.1 Q c (by simpa using linear_recurrence_eq_lem_96)] at mvpolyPolyProdDef_12
    omega
  have v0 : ∀ b : ArtinGaloisDefsNs6 L t, b.1 (f : Ω) ≠ 0 := fun b => by simpa using linear_recurrence_eq_lem_96
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 1 < b₀.1 (f : Ω) := not_le.1 fun h => by
    have := (log_iff_lem_6 one_ne_zero (v0 b₀)).2 h
    rw [matrix_linear_eq_zero_lem_146, h2] at this
    exact absurd (mul_neg_of_neg_of_pos (by exact_mod_cast neg) ((k.artin_galois_eq_lem_4804 hb).deriv_norm_eventually_lem N b₀).1) this.not_gt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt s matrix_linear_mem_of_mvpoly_poly_lem_134
  refine ⟨(f : Ω) ^ m, pow_ne_zero _ (by simpa using linear_recurrence_eq_lem_96), fun b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [map_pow, h _ f.2]
    exact hm.le
  · rw [map_pow]
    refine pow_le_one₀ zero_le ((log_iff_lem_6 one_ne_zero (v0 b)).1 ?_)
    rw [matrix_linear_eq_zero_lem_146, h2]
    exact mul_nonneg (by exact_mod_cast ((π b).matrix_linear_iff_lem_570 linear_recurrence_eq_lem_96).1 (reg _ (mt (h1 b b₀).1 h))) ((k.artin_galois_eq_lem_4804 hb).deriv_norm_eventually_lem N b).1.le

end ArtinGaloisNs760

theorem artin_galois_eq_lem_616 : IsWittSubspaceEqPred322 := by
  intro k L Ω _ _ _ t hb I N matrix_linear_le_lem_2338 mv p dom hc hm hex hg hmono hs supp_coeff_le_of_mvpoly_poly_lem_80
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 hb
  choose D hD using hex
  choose lv hlv using hc
  obtain ⟨b₀⟩ := k.artin_galois_eq_lem_5900 hb
  obtain ⟨a, a0, ha⟩ := hg b₀ _ (hD b₀)
  obtain ⟨s, hs₁⟩ := mvpolyPolySumDef_62.finite N (fun b => b.1 a = 1) ⟨a, a0, fun _ h => h⟩
  obtain ⟨N₁, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := schemes_curves_exists_of_scheme_lem_6 mvpolyPolySumDef_62 (s.biUnion D) lv N {a}
  have step : ∀ b : ArtinGaloisDefsNs6 L t, ∃ d, (b.1 a = 1 → d = D b₀) ∧ ∀ b', ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N₁ b' b → p b' d := fun b => by
    by_cases h : b.1 a = 1
    · exact ⟨_, fun _ => rfl, fun b' e => ha b' ((e a (convexMeasureDef_106 a (by simp))).trans h)⟩
    obtain ⟨b₁, hb₁, e⟩ := (hs₁ b).resolve_left h
    obtain ⟨γ, hγ⟩ := mvpolyPolySumDef_62.conj N b b₁ e
    refine ⟨(D b₁).image (mv γ), fun h' => (h h').elim, fun b' e' => ?_⟩
    obtain ⟨δ, hδ⟩ := mvpolyPolySumDef_62.conj N₁ b' b e'
    have := hm (γ.trans (sum_le_lem_4 n1 δ)) b' b₁ _ (fun c => by rw [hγ c, hδ]; rfl) (hD b₁)
    rwa [Finset.image_congr (g := mv γ) fun i hi => hlv i _ _ fun c hc => ?_] at this
    have hc' : c ∈ N₁.1 := polynomial_rings_not_lem_24 i (Finset.mem_biUnion.2 ⟨b₁, hb₁, hi⟩) hc
    have e2 := ((γ.restrictScalars L⟮t⟯).restrictNormal_commutes N₁.1 ⟨c, hc'⟩).symm
    have : γ c ∈ N₁.1 := by
      rw [show γ c = _ from e2]
      exact SetLike.coe_mem _
    exact δ.commutes ⟨γ c, this⟩
  choose D' hD1 val_fld_5152 using step
  obtain ⟨s₁, hs₂⟩ := mvpolyPolySumDef_62.finite N₁ (fun b => b.1 a = 1) ⟨a, a0, fun _ h => h⟩
  set T : Finset (Finset I) := insert (D b₀) (s₁.image D') with hT
  have h_prime_mem_hyp_6 : ∀ d ∈ T, ∃ b, p b d := fun d hd => by
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact ⟨_, hD b₀⟩
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hd
      exact ⟨b, val_fld_5152 b b fun _ _ => rfl⟩
  have hA : ∀ d d' : T, ∃ A : Finset Ω, ∀ b c c', c ≠ 0 → b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) →
      ∀ i ∈ d'.1, dom b (d.1.image (matrix_linear_le_lem_2338 c)) (matrix_linear_le_lem_2338 c' i) := fun d d' =>
    let ⟨b, h⟩ := h_prime_mem_hyp_6 d.1 d.2
    let ⟨b', h'⟩ := h_prime_mem_hyp_6 d'.1 d'.2
    supp_coeff_le_of_mvpoly_poly_lem_80 b b' _ _ h h'
  choose A hA using hA
  set A₀ : Finset Ω := insert 1 (Finset.univ.biUnion fun q : T × T => A q.1 q.2) with hA₀
  obtain ⟨N₂, m1, log_sum_prod_exists_lem, -⟩ := mvpolyPolySumDef_62.level N₁ A₀
  obtain ⟨hc₂, π, hπ, hπ', -⟩ := mvpolyPolySumDef_62.card_le_lem_860 N₂
  obtain ⟨s₂, hs₃⟩ := mvpolyPolySumDef_62.finite N₂ _ (mvpolyPolySumDef_62.both _ _ ⟨a, a0, fun _ h => h⟩ (artin_galois_ne_zero_lem_380 mvpolyPolySumDef_62 A₀))
  choose rep hrep using hπ
  have pick : ∀ b : ArtinGaloisDefsNs6 L t, ∃ d : T, ∀ b', ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N₂ b' b → p b' d.1 := fun b => by
    rcases hs₂ b with h | ⟨b₁, hb₁, e⟩
    · exact ⟨⟨_, Finset.mem_insert_self _ _⟩, fun b' e => ha b' ((e a (m1 (convexMeasureDef_106 a (by simp)))).trans h)⟩
    · exact ⟨⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem D' hb₁)⟩,
        fun b' e' => val_fld_5152 b₁ b' fun c hc => (e' c (m1 hc)).trans (e c hc)⟩
  choose U hU using pick
  choose c c0 hc using fun b : ArtinGaloisDefsNs6 L t => ArtinGaloisNs760.artin_galois_exists_lem_16 k hb N₂ b (A₀.sup b.1)
  have one : (1 : Ω) ∈ A₀ := Finset.mem_insert_self _ _
  have sub : ∀ d d', ∀ a ∈ A d d', a ∈ A₀ := fun d d' a ha =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨(d, d'), Finset.mem_univ _, ha⟩)
  have key : ∀ (b : ArtinGaloisDefsNs6 L t) (d d' : T) e e', e ≠ 0 → (∀ a ∈ A₀, b.1 a ≤ b.1 e) → b.1 e' ≤ 1 →
      ∀ i ∈ d'.1.image (matrix_linear_le_lem_2338 e'), dom b (d.1.image (matrix_linear_le_lem_2338 e)) i := fun b d d' e e' e0 h1 h2 i hi => by
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 hi
    refine hA d d' b e e' e0 (h2.trans (by simpa using h1 1 one)) (fun a ha => ?_) i hi'
    rw [map_mul]
    exact (mul_le_of_le_one_left' h2).trans (h1 a (sub d d' a ha))
  refine ⟨(D b₀).image (matrix_linear_le_lem_2338 1) ∪ (s₂.image π).biUnion fun P => (U (rep P)).1.image (matrix_linear_le_lem_2338 (c (rep P))), fun b => ?_⟩
  have log_eventually_lem_8 : ∀ P, P ≠ π b → b.1 (c (rep P)) ≤ 1 := fun P hP =>
    (hc _ b).2 fun e => hP ((hrep P).symm.trans ((hπ' _ _).2 e).symm)
  by_cases h : π b ∈ s₂.image π
  · have e : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N₂ b (rep (π b)) := (hπ' _ _).1 (hrep _).symm
    have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ a ∈ A₀, b.1 a ≤ b.1 (c (rep (π b))) := fun a ha =>
      ((e a (log_sum_prod_exists_lem a ha)).le.trans (Finset.le_sup (f := (rep (π b)).1) ha)).trans ((hc _ b).1 e)
    refine hmono b _ _ (hs b _ _ (c0 (rep (π b))) (hU _ b e))
      (fun i hi => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, h, hi⟩)) fun i hi => ?_
    rcases Finset.mem_union.1 hi with hi | hi
    · exact .inr (key b _ ⟨_, Finset.mem_insert_self _ _⟩ _ 1 (c0 _) matrix_linear_mem_of_mvpoly_poly_lem_134 (by simp) i hi)
    obtain ⟨P, -, hi⟩ := Finset.mem_biUnion.1 hi
    by_cases hP : P = π b
    · exact .inl (hP ▸ hi)
    · exact .inr (key b _ _ _ _ (c0 _) matrix_linear_mem_of_mvpoly_poly_lem_134 (log_eventually_lem_8 P hP) i hi)
  · obtain ⟨g1, g2⟩ := (hs₃ b).resolve_right fun ⟨b', hb', e⟩ => h (Finset.mem_image.2 ⟨b', hb', ((hπ' _ _).2 e).symm⟩)
    refine hmono b _ _ (hs b _ 1 one_ne_zero (ha b g1)) Finset.subset_union_left fun i hi => ?_
    refine (Finset.mem_union.1 hi).imp id fun hi => ?_
    obtain ⟨P, hP, hi⟩ := Finset.mem_biUnion.1 hi
    exact key b ⟨_, Finset.mem_insert_self _ _⟩ _ 1 _ one_ne_zero (fun a ha => by simpa using (g2 a ha).1)
      (log_eventually_lem_8 P fun e => h (e ▸ hP)) i hi

end Arithmetic2.Parshin.ArtinGaloisNs2
