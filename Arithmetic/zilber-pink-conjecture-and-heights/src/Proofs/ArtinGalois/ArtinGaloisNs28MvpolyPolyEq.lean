import Proofs.MatrixLinear.SchemesCurvesNsPrime258
import Proofs.MatrixLinear.MatrixLinearNs1644IdealCoeffMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs.ArtinGaloisNs28
open PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.TensorLiouvilleNs16.T

theorem mvpoly_poly_eq_lem_4 {G B : Type} [Group G] [Fintype G] [CommRing B] [MulSemiringAction G B] (Q : Ideal B) [hQ : Q.IsPrime]
    (n : (Nat.card G : B) ∉ Q) (t : B) (h : ∀ g : G, (∀ b, g • b ∈ Q ↔ b ∈ Q) → g • t - t ∈ Q) :
    ∃ a c : B, (∀ g : G, g • a = a) ∧ (∀ g : G, g • c = c) ∧ c ∉ Q ∧ c * t - a ∈ Q := by
  classical
  let D : Subgroup G :=
    { carrier := {g | ∀ b, g • b ∈ Q ↔ b ∈ Q}
      mul_mem' := fun {g g'} a a' b => by rw [mul_smul, a, a']
      one_mem' := fun b => by rw [one_smul]
      inv_mem' := fun {g} a b => by rw [← a, smul_inv_smul] }
  have ex : ∀ g : G, ∃ u, u ∉ Q ∧ (g ∉ D → g • u ∈ Q) := fun g => by
    by_cases k : g ∈ D
    · exact ⟨1, (Ideal.ne_top_iff_one Q).1 hQ.ne_top, fun k' => (k' k).elim⟩
    by_contra z
    have matrix_linear_mem_lem_1776 : ∀ b, g • b ∈ Q → b ∈ Q := fun b a => by_contra fun a' => z ⟨b, a', fun _ => a⟩
    have matrix_linear_ne_zero_lem_38 : ∀ (j : ℕ) b, g ^ j • b ∈ Q → b ∈ Q := fun j => by
      induction j with
      | zero => intro b a; rwa [pow_zero, one_smul] at a
      | succ j ih => intro b a; rw [pow_succ', mul_smul] at a; exact ih b (matrix_linear_mem_lem_1776 _ a)
    refine k fun b => ⟨matrix_linear_mem_lem_1776 b, fun a => matrix_linear_ne_zero_lem_38 (orderOf g - 1) _ ?_⟩
    rwa [← mul_smul, ← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one, one_smul]
  choose u u1 core_arithmetic_eq_lem_20322 using ex
  have polynomial_rings_exists_of_coeff_lem_6 : ∀ {ι : Type} [Fintype ι] (f : ι → B), (∀ i, f i ∉ Q) → ∏ i, f i ∉ Q := fun f k a =>
    let ⟨i, _, b⟩ := Ideal.IsPrime.prod_mem_iff.1 a; k i b
  let v : B := ∏ δ : D, δ.1 • ∏ g, u g
  have v0 : v ∉ Q := polynomial_rings_exists_of_coeff_lem_6 _ fun δ k => polynomial_rings_exists_of_coeff_lem_6 u u1 ((δ.2 _).1 k)
  have v1 : ∀ g ∈ D, g • v = v := fun g k => by
    rw [Finset.smul_prod']
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨g, k⟩ : D)) _ _ fun δ => (mul_smul _ _ _).symm
  have v2 : ∀ g, g ∉ D → g • v ∈ Q := fun g k => by
    rw [Finset.smul_prod']
    refine Ideal.IsPrime.prod_mem_iff.2 ⟨1, Finset.mem_univ _, ?_⟩
    rw [OneMemClass.coe_one, one_smul, Finset.smul_prod']
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨g, Finset.mem_univ _, core_arithmetic_eq_lem_20322 g k⟩
  have core_arithmetic_iff_lem_206 : ∀ (b : B) (g : G), g • ∑ g' : G, g' • b = ∑ g' : G, g' • b := fun b g => by
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun δ => (mul_smul _ _ _).symm
  refine ⟨∑ g : G, g • (v * t), ∑ g : G, g • v, core_arithmetic_iff_lem_206 _, core_arithmetic_iff_lem_206 _, fun k => ?_, ?_⟩
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ D),
      Q.add_mem_iff_left (sum_mem fun g a => v2 g (Finset.mem_filter.1 a).2),
      Finset.sum_congr rfl fun g a => v1 g (Finset.mem_filter.1 a).2, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card] at k
    obtain ⟨j, e⟩ := D.card_subgroup_dvd_card
    exact n (by rw [e, Nat.cast_mul]; exact Q.mul_mem_right _ ((hQ.mem_or_mem k).resolve_right v0))
  · rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine sum_mem fun g _ => ?_
    rw [smul_mul', ← mul_sub]
    by_cases k : g ∈ D
    · exact Q.mul_mem_left _ (by rw [← neg_sub]; exact neg_mem (h g k))
    · exact Q.mul_mem_right _ (v2 g k)

variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} {A : Subgroup T.G}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ}

theorem ArtinGaloisStruct12 (h : m.CoreArithmeticNs3170 V K π s p) (hp : p.Prime) (u : m.PolynomialRingsNs106 V w) (l : m.ConvexMeasureSitesNs A) (n : ¬ p ∣ A.relIndex m.Γ) (t : m.B V A)
    {f f' : T.R} (a : f ∈ T.polynomial_rings_exists_lem m.Γ) (a' : f' ∈ T.polynomial_rings_exists_lem m.Γ) (linear_recurrence_eq_lem_96 : f' ≠ 0) (k : w.valuation (T.ι t.1 ^ p - T.ι f / T.ι f') < 1) :
    ∃ b ∈ T.polynomial_rings_exists_lem m.Γ, ∃ c ∈ T.polynomial_rings_exists_lem m.Γ, w.valuation (T.ι t.1 - T.ι b / T.ι c) < 1 := by
  obtain ⟨G, _, _, _, q, qs, -, cd, ac⟩ := l.SchemesCurvesNs32 V
  obtain ⟨Q, hQ, mQ⟩ := u.cen A
  have h_step_hyp_51692 : ∀ b : m.B V A, T.ι b.1 ∈ w := fun b => u.int (m.val_exists_lem_148.1 b.2).2
  have h_step_hyp_8410 : (p : m.B V A) ∈ Q := (mQ _).2 (by simpa using (u.val_iff_lem_138 (p : AlgebraicNumbers)).2 (by simpa using h.polynomial_rings_eq_zero_of_inj_lem_4.1))
  have h_eq_hyp_8096 : (Nat.card G : m.B V A) ∉ Q := fun z => by
    obtain ⟨x, y, e⟩ := Nat.Coprime.cast (R := m.B V A) ((hp.coprime_iff_not_dvd (n := Nat.card G)).2 (cd ▸ n))
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 (e ▸ add_mem (Q.mul_mem_left _ h_step_hyp_8410) (Q.mul_mem_left _ z)))
  obtain ⟨c, hc, r, hr, c1, e⟩ := h.core_arithmetic_eq_lem_236 le_rfl u a a' linear_recurrence_eq_lem_96 (by
    have := sub_mem (pow_mem (h_step_hyp_51692 t) p) ((w.valuation_le_one_iff _).1 k.le)
    rwa [sub_sub_cancel] at this)
  have up : ∀ y ∈ m.B V m.Γ, ∃ y' : m.B V A, y'.1 = y ∧ ∀ g : G, g • y' = y' := fun y z =>
    ⟨⟨y, m.val_exists_lem_148.2 ⟨fun g x => (m.val_exists_lem_148.1 z).1 g (l.le x), (m.val_exists_lem_148.1 z).2⟩⟩, rfl, fun g => by
      obtain ⟨g, rfl⟩ := qs g
      rw [ac]; exact Subtype.ext ((m.val_exists_lem_148.1 z).1 g g.2)⟩
  obtain ⟨c, rfl, c2⟩ := up c hc
  obtain ⟨r, rfl, r2⟩ := up r hr
  have i0 : T.ι f' ≠ 0 := (map_ne_zero_iff _ inj_eq_lem_352).2 linear_recurrence_eq_lem_96
  have linear_recurrence_eq_lem_486 : c * t ^ p - r ∈ Q := (mQ _).2 (by
    have e' := congrArg T.ι e
    rw [map_mul, map_mul] at e'
    have : T.ι (c * t ^ p - r).1 = T.ι c.1 * (T.ι t.1 ^ p - T.ι f / T.ι f') := by
      rw [mul_sub, ← mul_div_assoc, e', mul_div_cancel_right₀ _ i0]; simp
    rwa [this, map_mul, c1, one_mul])
  obtain ⟨b, d, polynomial_rings_eq_lem_4406, d2, d0, linear_recurrence_eq_lem_500⟩ := mvpoly_poly_eq_lem_4 Q h_eq_hyp_8096 t fun g z => by
    have linear_recurrence_eq_lem_500 := (z _).2 linear_recurrence_eq_lem_486
    rw [smul_sub, smul_mul', smul_pow', c2, r2] at linear_recurrence_eq_lem_500
    have linear_recurrence_eq_lem_320 := sub_mem linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_486
    rw [sub_sub_sub_cancel_right, ← mul_sub] at linear_recurrence_eq_lem_320
    have linear_recurrence_eq_lem_844 := (hQ.mem_or_mem linear_recurrence_eq_lem_320).resolve_left fun y => ((mQ _).1 y).ne c1
    have linear_recurrence_eq_lem_372 : (p : m.B V A) ∣ (g • t - t + t) ^ p - (g • t - t) ^ p - t ^ p := by
      obtain ⟨y, e⟩ := exists_add_pow_prime_eq hp (g • t - t) t
      rw [e, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
      simp only [mul_assoc, dvd_mul_right]
    rw [sub_add_cancel] at linear_recurrence_eq_lem_372
    have core_arithmetic_le_of_matrix_zmod_lem := sub_mem linear_recurrence_eq_lem_844 (Q.mem_of_dvd linear_recurrence_eq_lem_372 h_step_hyp_8410)
    exact hQ.mem_of_pow_mem p (by convert core_arithmetic_le_of_matrix_zmod_lem using 1; ring)
  have deriv_norm_integral_le_lem_2 : ∀ y : m.B V A, (∀ g : G, g • y = y) → y.1 ∈ T.polynomial_rings_exists_lem m.Γ := fun y z g x =>
    congrArg Subtype.val ((ac ⟨g, x⟩ y).symm.trans (z _))
  have d1 : w.valuation (T.ι d.1) = 1 := (mvpoly_poly_tot_deg_iff_lem_10 w (h_step_hyp_51692 d)).2 (mt (mQ d).2 d0)
  have d3 : T.ι d.1 ≠ 0 := fun z => by simp [z] at d1
  refine ⟨_, deriv_norm_integral_le_lem_2 b polynomial_rings_eq_lem_4406, _, deriv_norm_integral_le_lem_2 d d2, ?_⟩
  have : T.ι t.1 - T.ι b.1 / T.ι d.1 = T.ι (d * t - b).1 / T.ι d.1 := by
    rw [eq_div_iff d3, sub_mul, div_mul_cancel₀ _ d3, mul_comm]; simp
  rw [this, map_div₀, d1, div_one]
  exact (mQ _).1 linear_recurrence_eq_lem_500

theorem artin_galois_mem_lem_62 (Φ : T.R ≃ₐ[AlgebraicNumbers] T.R) {f : T.R} (a : f ∈ T.polynomial_rings_exists_lem m.Γ) : T.ι (Φ f) ∈ SchemesCurvesNs922 T ⊤ (submoduleDef_176 m Φ) :=
  m.core_arithmetic_le_lem_2526 (V := ⊤) (K := ⊤) (S := (SchemesCurvesNs922 T ⊤ (submoduleDef_176 m Φ)).toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
    (fun c k => Subfield.subset_closure ⟨_, .inl ⟨c, ⟨k, trivial⟩, rfl⟩, congrArg T.ι (Φ.commutes c).symm⟩)
    (fun i => Subfield.subset_closure ⟨_, .inr ⟨i, rfl⟩, rfl⟩) (m.submodule_ne_zero_lem_26 a)
theorem artin_galois_exists_lem_238 (Φ : T.R ≃ₐ[AlgebraicNumbers] T.R) {y : T.Ω} (a : y ∈ SchemesCurvesNs922 T K (submoduleDef_176 m Φ)) :
    ∃ f ∈ T.polynomial_rings_exists_lem m.Γ, ∃ f' ∈ T.polynomial_rings_exists_lem m.Γ, f' ≠ 0 ∧ y = T.ι (Φ f) / T.ι (Φ f') := by
  obtain ⟨b, hb, c, hc, rfl⟩ := Subfield.mem_closure_iff.1 a
  have le : Subring.closure (T.ι '' ((T.IsAbelianHeightsLePred24 ⊤ K : Set T.R) ∪ submoduleDef_176 m Φ)) ≤ (SchemesCurvesNs450 m.Γ).toSubring.map (T.ι.comp (Φ : T.R →+* T.R)) :=
    Subring.closure_le.2 (by
      rintro _ ⟨_, (⟨c, -, rfl⟩ | ⟨i, rfl⟩), rfl⟩
      exacts [⟨_, (SchemesCurvesNs450 m.Γ).algebraMap_mem c, congrArg T.ι (Φ.commutes c)⟩, ⟨_, m.core_arithmetic_mem_lem_118 i, rfl⟩])
  obtain ⟨f, k, rfl⟩ := le hb
  obtain ⟨f', k', rfl⟩ := le hc
  by_cases z : f' = 0
  · exact ⟨0, (SchemesCurvesNs450 m.Γ).zero_mem, 1, (SchemesCurvesNs450 m.Γ).one_mem, one_ne_zero, by simp [z]⟩
  · exact ⟨f, k, f', k', z, rfl⟩

theorem core_arithmetic_eq_lem_300 (ins : IsArtinGaloisEqPred1272) (core_arithmetic_eq_of_matrix_lem_476 : CoreArithmeticNs2850) : IsValExistsPred78 := by
  intro T m m' V p s g Φ x cr sl N o norm_sum_eq_lem_28 val_lt_lem_128
  by_contra n
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := ins T m m' V p s g Φ cr
  obtain ⟨w, u', matrix_linear_mem_lem_1776⟩ := core_arithmetic_le_lem_3670 x sl
  obtain ⟨u, matrixLinearDef_900⟩ := core_arithmetic_le_lem_2850 w u' matrix_linear_mem_lem_1776
  obtain ⟨hp, K, π, s', -, h⟩ := cr.tac_step_4.2.2.1
  have l : m'.ConvexMeasureSitesNs (N ⊓ m'.Γ) := ⟨(T.up N o).2.1 _ m'.op.1, inf_le_right, by rwa [Subgroup.inf_subgroupOf_right]⟩
  have pb : ∀ y f, T.ev y (Φ.symm f) = T.ev (g⁻¹ • s⁻¹ • y) f := fun y f => by
    have := cr.pb.1 (g⁻¹ • s⁻¹ • y) (Φ.symm f)
    rw [Φ.apply_symm_apply, smul_inv_smul, smul_inv_smul] at this
    exact this.symm
  have fx : ∀ i, Φ.symm (m.z i) ∈ T.polynomial_rings_exists_lem (N ⊓ m'.Γ) := fun i γ a => polynomial_rings_eq_of_mvpoly_poly_lem_898 fun y => by
    rw [artin_galois_eq_lem_146, pb, pb]
    conv_rhs => rw [← m.core_arithmetic_mem_lem_118 i _ (val_lt_lem_128 γ a.1 a.2), artin_galois_eq_lem_146]
    rw [← T.polynomialRingsDef_124]
    simp only [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
  have ex : ∀ f, (T.ext Φ.toRingEquiv).toRingHom (T.ι f) = T.ι (Φ f) := fun f => matrix_linear_eq_lem_8470 _ f
  obtain ⟨K₁, π₁, r₁, -⟩ := core_arithmetic_eq_of_matrix_lem_476.1 T V p _ hp h.polynomial_rings_eq_zero_of_inj_lem_4.1 matrixLinearDef_900 0 Fin.elim0 Fin.elim0 fun i => i.elim0
  have H : ∀ i, ∃ y ∈ SchemesCurvesNs922 T ⊤ (submoduleDef_176 m' Φ), w.valuation (T.ι (m.z i) - y) < 1 := fun i => by
    obtain ⟨a, ha, k⟩ := r₁.2.1 (T.ι (m.z i)) (Subfield.subset_closure ⟨_, .inr (.inr ⟨i, rfl⟩), rfl⟩) (u (zmodZmodDef_140 m V i)).1
    obtain ⟨f, hf, f', hf', linear_recurrence_eq_lem_96, rfl⟩ := artin_galois_exists_lem_238 Φ ha
    obtain ⟨b, hb, c, hc, k'⟩ := ArtinGaloisStruct12 h hp u' l (by rwa [Subgroup.inf_relIndex_right]) ⟨_, m'.val_exists_lem_148.2 ⟨fx i, core_arithmetic_le_lem_4728 i⟩⟩ hf hf' linear_recurrence_eq_lem_96
      (by rwa [matrixLinearDef_962, val_iff_lem_178, map_sub, map_pow, map_div₀, ex, ex, ex, Φ.apply_symm_apply])
    rw [matrixLinearDef_962, val_iff_lem_178, map_sub, map_div₀, ex, ex, ex, Φ.apply_symm_apply] at k'
    exact ⟨_, div_mem (artin_galois_mem_lem_62 Φ hb) (artin_galois_mem_lem_62 Φ hc), k'⟩
  choose y core_arithmetic_le_lem_1694 y2 using H
  obtain ⟨K₂, π₂, r₂, h_val_hyp_172⟩ := core_arithmetic_eq_of_matrix_lem_476.1 T V p _ hp h.polynomial_rings_eq_zero_of_inj_lem_4.1 matrixLinearDef_900 _ (fun _ => submoduleDef_176 m' Φ) (fun j => y ((Fintype.equivFin m.κ).symm j))
    fun j => core_arithmetic_le_lem_1694 _
  obtain ⟨b, hb⟩ := r₂.2.2
  exact (y2 b).not_ge (hb _ (by simpa using h_val_hyp_172 (Fintype.equivFin m.κ b)))

end PureShimura.SchemesCurvesNs.ArtinGaloisNs28
