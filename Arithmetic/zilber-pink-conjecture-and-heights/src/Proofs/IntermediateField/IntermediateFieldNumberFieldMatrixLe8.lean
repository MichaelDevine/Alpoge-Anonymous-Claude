import Proofs.MvPolynomial.MvpolyPolyIdealLe10
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq12
import Proofs.NumberField.NumberFieldMatrixTrace3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.AuxNs34
open Matrix aux_sym_6671.AuxStruct54 aux_sym_6671.H aux_sym_6671.L aux_sym_6671.aux_sym_2902 IntermediateField Module NumberField
open aux_sym_4729 (A aux_sym_1701)
open aux_sym_4729.Z (aux_le_lem_6523 aux_eq_lem_9196 aux_sym_9569 aux_sym_1134 aux_le_lem_2368)

theorem finset_card_le_lem_28 (D : AuxStruct54) {M : ℕ} (M0 : 0 < M) : ∃ Δ : Finset (aux_sym_5527 D.n), Δ.card ≤ (M ^ D.n) ^ D.n ∧
    ∀ γ ∈ D.aux_sym_5807 3, ∃ δ ∈ Δ, δ ∈ D.aux_sym_5807 3 ∧ γ * δ⁻¹ ∈ D.aux_sym_5807 M := by
  classical
  haveI : NeZero M := ⟨M0.ne'⟩
  choose! r r1 r2 using fun (t : Fin D.n → Fin D.n → ZMod M) (h : ∃ γ ∈ D.aux_sym_5807 3, γ.1.map (Int.castRingHom (ZMod M)) = t) => h
  exact ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp), fun γ g => ⟨_, Finset.mem_image_of_mem r (Finset.mem_univ _),
    r1 _ ⟨γ, g, rfl⟩, (aux_iff_lem_611 g (r1 _ ⟨γ, g, rfl⟩)).2 (aux_lem_1067.2 (r2 _ ⟨γ, g, rfl⟩).symm)⟩⟩
theorem aux_lem_25059 {d d' Y c : ℕ} {l R : ℝ} (aux_sym_7579 : 0 ≤ R) (d0 : 0 < d') (h : d' ≤ d * Y) (h' : l ≤ d' ^ 2 * (R + Y))
    (e : Y + 1 + Y ≤ c) : l / d' + d' ≤ (d + 2) ^ c * (R + 1) := by
  have t : Y + 1 ≤ (d + 2) ^ Y := Nat.lt_pow_self (by omega)
  have k : (d' * (Y + 1) : ℝ) ≤ (d + 2) ^ c := by
    exact_mod_cast (Nat.mul_le_mul (h.trans (Nat.mul_le_mul (d.le_add_right 2) (Y.le_succ.trans t))) t).trans
      (by rw [← pow_succ', ← pow_add]; exact Nat.pow_le_pow_right (by omega) e)
  have u : l / d' ≤ d' * (R + Y) := (div_le_iff₀' (Nat.cast_pos.2 d0)).2 (h'.trans_eq (by ring))
  linarith [mul_le_mul_of_nonneg_right k (show 0 ≤ R + 1 by linarith), mul_nonneg (mul_nonneg d'.cast_nonneg Y.cast_nonneg) aux_sym_7579]

theorem aux_lem_32752 (f1 : aux_sym_2859.aux_sym_5369) (aux_sym_5212 : aux_sym_9078.aux_sym_6091.auxDef_3853) (r2 : numberFieldPrimeComplexDef) (ga : AuxNs6879) (fl : aux_sym_4729.K.auxDef_9620) (fr : aux_sym_4729.Z.auxDef_9714) : aux_sym_4729.Z.numberFieldFinrankComplexDef_6 := by
  intro D C b M a 𝒜 B aux_sym_5109 y k _ R I aux_sym_6549 x m p c₀
  classical
  have L := aux_sym_5109.lv.1
  have aux_sym_7414 := aux_sym_162 L
  have hN := fr D C b M a 𝒜 B aux_sym_5109
  obtain ⟨Δ, h_step_4767, hΔ⟩ := finset_card_le_lem_28 D L.1
  obtain ⟨E, _, e1, e2, aux_sym_7858⟩ : ∃ (E : IntermediateField ℚ ℂ) (_ : NumberField E), (∀ z : ℂ, aux_sym_1701 b z → z ∈ E) ∧
      finrank ℚ E ≤ A 1 b ∧ |discr E| ≤ A 1 b := by
    obtain ⟨-, -, ζ, -, i, e, -, h⟩ := fl b {z | aux_sym_1701 b z} B fun _ => id
    haveI : FiniteDimensional ℚ (adjoin ℚ {z : ℂ | aux_sym_1701 b z}) := e ▸ adjoin.finiteDimensional i.tower_top
    haveI aux_sym_1319 : NumberField (adjoin ℚ {z : ℂ | aux_sym_1701 b z}) := {}
    exact ⟨_, aux_sym_1319, fun z m => subset_adjoin _ _ m, h⟩
  have aux_sym_5737 := mul_ne_zero (A 30 b).factorial_ne_zero (Int.natAbs_ne_zero.2 (discr_ne_zero E))
  have aux_sym_4170 : (A 30 b).factorial * (discr E).natAbs ≤ A 31 b := (Nat.mul_le_mul (Nat.factorial_le_pow _)
    (le_trans (by rw [Int.abs_eq_natAbs] at aux_sym_7858; exact_mod_cast aux_sym_7858) (aux_le_lem_6523 (by omega) b))).trans
      (((pow_succ _ _).ge.trans (aux_sym_9569 (by omega) (by omega))).trans_eq (aux_eq_lem_9196 1 30 b))
  have sz := aux_sym_5109.sz.1
  have aux_sym_10278 : finrank ℚ E * Δ.card ≤ A 31 b := ((Nat.mul_le_mul (e2.trans (aux_le_lem_2368 1 _)) (h_step_4767.trans (aux_sym_9569 (b := A 1 b)
    ((aux_sym_9569 (by omega) (by omega)).trans (Nat.le_add_right _ _)) (by have := aux_le_lem_2368 1 b; omega)))).trans
      ((pow_two _).ge.trans (aux_sym_9569 (Nat.le_add_right _ 3) (by omega)))).trans (by rw [aux_eq_lem_9196, aux_eq_lem_9196]; exact aux_le_lem_6523 (by omega) b)
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((aux_sym_5404 C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) → (∀ b ∈ E, σ b = b) → ∃ γ ∈ D.aux_sym_5807 3,
      aux_sym_9078.F.AuxNs39 D.X (C.θ M) σ x (aux_sym_47 γ x) ∧ ∀ c₀ j, σ (aux_sym_36 C M 𝒜 c₀ x j) = aux_sym_36 C M 𝒜 c₀ (aux_sym_47 γ x) j := fun σ s z => by
    have aux_sym_10683 := z _ (e1 _ aux_sym_5109.sz.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := aux_lem_12954 C L.1 aux_sym_7414 (s _ I.2.2.1) aux_sym_10683 m n1 fun i =>
      s _ (Set.mem_of_eq_of_mem (aux_lem_26092 p c₁ i) (I.2.2.2 i c₁))
    exact ⟨γ, g, (C.ex M σ L.1 aux_sym_7414 aux_sym_10683).2 _ _ _ a1 a2, ga D C M _ 𝒜 σ x _ u L (s _ I.2.2.1) aux_sym_10683 a1 a2⟩
  have fin := fun c₀ => f1 (k ⊔ E) _ (aux_sym_36 C M 𝒜 c₀ x) (Δ.image fun δ => aux_sym_36 C M 𝒜 c₀ (aux_sym_47 δ x)) fun σ s => by
    obtain ⟨γ, g, -, h⟩ := key σ (fun b w => s b (le_sup_left (a := k) w)) fun b w => s b (le_sup_right (a := k) w)
    obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
    refine Finset.mem_image.2 ⟨δ, d1, ?_⟩
    rw [funext (h c₀), ← aux_eq_lem_13398 C L d3 (aux_sym_3705 d2 m), ← aux_sym_10665.P.aux_sym_10662, inv_mul_cancel_right]
  obtain ⟨K, _, K0, K1, K2⟩ := fin c₀
  have le : adjoin ℚ (Set.range (aux_sym_36 C M 𝒜 c₀ x)) ⊔ E ≤ K :=
    sup_le (adjoin_le_iff.2 (Set.range_subset_iff.2 K2)) (le_sup_right.trans K0)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI aux_sym_1319 : NumberField ↥(adjoin ℚ (Set.range (aux_sym_36 C M 𝒜 c₀ x)) ⊔ E) := {}
  have aux_sym_6360 : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  refine ⟨_, aux_sym_1319, fun j => le_sup_left (b := E) (subset_adjoin _ _ ⟨j, rfl⟩), fun z w => le_sup_right (b := E) (e1 z w),
    aux_lem_25059 (Y := A 31 b) (Finset.sum_empty.ge.trans (aux_sym_6549 ∅ (by simp))) finrank_pos ((LinearMap.finrank_le_finrank_of_injective
      (f := (inclusion le).toLinearMap) (inclusion le).injective).trans (K1.trans ((Nat.mul_le_mul (finrank_sup_le _ _)
        Finset.card_image_le).trans ((mul_assoc _ _ _).trans_le (Nat.mul_le_mul_left _ aux_sym_10278)))))
      ((aux_sym_9078.aux_sym_6397.AuxNs3154.P.aux_sym_4887 _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      ((le_trans (by rw [pow_two]; nlinarith only []) (aux_sym_9569 (b := A 31 b) (k := 2) le_rfl (by omega))).trans
        (by rw [aux_eq_lem_9196]; exact aux_le_lem_6523 (by omega) b))⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ fun q : ℕ => (q : ℤ) ∣ discr k ∨
    ∃ O : ValuationSubring ℂ, O.valuation (q : ℂ) < 1 ∧ aux_sym_9380 C y O]
  refine add_le_add (aux_sym_6549 _ fun q h => (Finset.mem_filter.1 h).imp_left Nat.prime_of_mem_primeFactors)
    ((Finset.sum_le_sum_of_subset_of_nonneg (t := ((A 30 b).factorial * (discr E).natAbs).primeFactors) (fun q h => ?_)
      fun q _ _ => aux_sym_6360 q).trans ?_)
  swap
  · rw [← Real.log_prod fun q h => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors h).ne', ← Nat.cast_prod]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero aux_sym_5737) (Nat.prod_primeFactors_dvd _)).trans aux_sym_4170))
  obtain ⟨h, h'⟩ := Finset.mem_filter.1 h
  have qp := Nat.prime_of_mem_primeFactors h
  refine Nat.mem_primeFactors.2 ⟨qp, by_contra fun nd => ?_, aux_sym_5737⟩
  obtain ⟨O, σ, v, aux_sym_8025, b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_5212 _ q qp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors h))
  have aux_sym_4639 : ∀ b ∈ E, σ b = b := fun b w => by_contra fun z =>
    nd ((Int.natCast_dvd.1 (r2 _ q O σ qp v aux_sym_8025 ⟨_, w, z⟩)).mul_left _)
  obtain ⟨γ, g, j, h⟩ := key σ (fun b w => by_contra fun z => h' (.inl (r2 k q O σ qp v aux_sym_8025 ⟨b, w, z⟩))) aux_sym_4639
  obtain ⟨s, s1, s2⟩ := aux_lem_12891 O ((C.base M L.1 aux_sym_7414).1.model.ne x m)
  obtain ⟨K', _, -, -, aux_sym_5953⟩ := fin s
  have aux_sym_3479 := hN q qp (not_le.1 fun z => nd ((qp.dvd_factorial.2 z).mul_right _)) O v x m γ g s
    (fun ⟨t, t1, t2, aux_sym_9222⟩ => h' (.inr ⟨O, v, t, by simpa only [aux_lem_26092 p] using t1, (aux_lem_28682 p t).1 t2,
      by simpa only [aux_lem_26092 p] using aux_sym_9222⟩)) s1 ((of_complex_lem_913 j s).2 s1) fun i => ⟨s2 i, by
        rw [← eq_of_complex_lem_246 j]
        exact aux_sym_8025 _ (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, aux_sym_5953 (.inl i)⟩ : K'))) (s2 i)⟩
  obtain ⟨F, hF⟩ := iff_of_ring_hom_complex_lem_10 σ
  exact aux_sym_6691 ((hF b).1 (sup_le (c := F) (adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hF _).2 ((h c₀ i).trans
    (congrFun (aux_eq_lem_13398 C L aux_sym_3479 m c₀) i)))) (fun z w => (hF z).2 (aux_sym_4639 z w)) aux_sym_8407))

end aux_sym_6671.Z.AuxNs34
