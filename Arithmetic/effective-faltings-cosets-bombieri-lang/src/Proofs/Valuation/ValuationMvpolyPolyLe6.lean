module
public import Proofs.Galois.GaloisIntermediateFieldNumberField24
public import Proofs.Valuation.ValuationPolyLinearMapEq
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyLocalRingRingHom2
public import Proofs.MvPolynomial.MvpolyLogFinset
public import Proofs.Valuation.ValuationMvpolyFinsetMem

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs5481
open Polynomial aux_sym_5167.V.aux_sym_7037 AuxNs2587 AuxNs4270

theorem mvpoly_aeval_le_lem_7 {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have aux_sym_8200 : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans
        (Finset.sum_mul _ _ _).symm.le)
  have := MvPolynomial.le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, MvPolynomial.totalDegree_C, zero_add]
  exact aux_sym_8200.trans (Nat.mul_le_mul_right D this)

theorem mvpoly_le_lem_192 {S : AuxNs1802} {g : ℕ} {θ : S.k} (h : S.AuxNs3915 g θ) (j : Fin S.G.n)
    (l : Fin (S.r + 1)) : (S.G.law j l).totalDegree ≤ g := by
  obtain ⟨_, -, h_step_25479⟩ := h
  obtain ⟨q, hq, h_step_18431⟩ := h_step_25479 j l
  rw [← h_step_18431]
  refine (mvpoly_aeval_le_lem_7 (D := 1) _ (fun o => ?_) q).trans (by simpa using hq.1)
  cases o with
  | none => simp
  | some i => simp

theorem aux_le_lem_8530 {S : AuxNs1802} {g : ℕ} {θ : S.k} (h : S.AuxNs3915 g θ) : S.r + 1 ≤ g := by
  obtain ⟨_, ⟨-, -, -, hr, -⟩, -⟩ := h
  exact hr

theorem aux_le_lem_3376 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') {g : ℕ} (hg : 2 ≤ g) : G (5 * (g + 2) ^ 2) ≤ G' g := by
  have h1 : 5 * (g + 2) ^ 2 ≤ G g := by
    have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hx : 5 ≤ (g + 2) ^ 2 := by nlinarith
    have h5 : 5 * (g + 2) ^ 2 ≤ (g + 2) ^ 4 :=
      calc 5 * (g + 2) ^ 2 ≤ (g + 2) ^ 2 * (g + 2) ^ 2 := Nat.mul_le_mul_right _ hx
        _ = (g + 2) ^ 4 := by ring
    exact h5.trans (h4.trans (aux_sym_5952.1.2 g))
  have h2 : G (5 * (g + 2) ^ 2) ≤ G^[2] g := aux_sym_5952.1.1 h1
  have h3 : G^[2] g ≤ G^[G^[99] g] g := aux_sym_5952.1.aux_sym_3857 (by have := aux_sym_5952.1.aux_le_lem_9459 99 g; omega) le_rfl
  exact h2.trans (h3.trans (aux_sym_5952.2 g))

end AuxNs5481

open Polynomial aux_sym_5167.V.aux_sym_7037 AuxNs2587 AuxNs4270 AuxNs5481 in
theorem aux_lem_28500 : AuxNs5481 := by
  intro aux_sym_8921 _ hCE h_step_50127 G G' aux_sym_5952 h_step_13420 S g θ hab O hO q σ hq h_step_21268 hσ
  obtain ⟨hsize, hΛ, K₀, _, _, _, _, Z, -, -, -, -, aux_sym_5944⟩ := hab
  obtain ⟨H, H₁, hH, hH₁, h_step_45267⟩ := h_step_50127 S O hO
  obtain ⟨law, c, h_step_9504, hc⟩ := mvpoly_local_ring_iff_lem_2 S O hO H H₁ hH h_step_45267
  have := local_ring_lem_5 O
  have h_step_11270 : ∀ a, a ∈ O → σ a ∈ O := fun a => (hσ.1 a).1
  have h_step_45 : ∀ a, O.valuation a = 1 → O.valuation (σ a) = 1 := fun a ha => by
    have h_step_15612 : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have h2 : O.valuation (a ^ q) = 1 := by rw [map_pow, ha, one_pow]
    refine le_antisymm ((O.valuation_le_one_iff _).2 (h_step_11270 a h_step_15612)) (not_lt.1 fun hlt => ?_)
    have h3 : O.valuation (-(σ a - a ^ q)) < 1 := by rw [Valuation.map_neg]; exact hσ.2 a h_step_15612
    have := Valuation.map_add_lt O.valuation hlt h3
    rw [show σ a + -(σ a - a ^ q) = a ^ q by ring, h2] at this
    exact lt_irrefl _ this
  have h_step_41736 : ∀ d, O.valuation d < 1 → O.valuation (σ d) < 1 := fun d hd => by
    have h_step_52063 : d ∈ O := (O.valuation_le_one_iff d).1 hd.le
    have h2 : O.valuation (d ^ q) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le hd (by omega)
    have := Valuation.map_add_lt O.valuation (hσ.2 d h_step_52063) h2
    rwa [sub_add_cancel] at this
  have h_step_23599 : ∀ a, a ∈ O → reduce O (σ a) = reduce O a ^ q := fun a ha => by
    rw [← aux_lem_18831 O ha, aux_iff_lem_982 O (h_step_11270 a ha) (pow_mem ha q)]
    exact hσ.2 a ha
  have h_step_46825 : ∀ y, S.AuxNs294 O y → S.AuxNs294 O fun l => σ (y l) := fun y hy =>
    ⟨fun l => h_step_11270 _ (hy.1 l), hy.2.choose, hy.2.choose_spec.1, h_step_45 _ hy.2.choose_spec.2⟩
  have h_step_13608 : ∀ p ∈ H, S.aux_sym_47 σ p ∈ H := fun p hp => by
    obtain ⟨y, hy, hyp⟩ := (hH p).1 hp
    exact (hH _).2 ⟨_, S.G.aux_lem_17408 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy, h_step_46825 y hyp⟩
  have h_step_26845 : ∀ p ∈ H₁, S.aux_sym_47 σ p ∈ H₁ := fun p hp => by
    obtain ⟨x, y, hx, hy, hxp, hxy⟩ := (hH₁ p).1 hp
    refine (hH₁ _).2 ⟨_, fun l => σ (y l), S.G.aux_lem_17408 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hx, ?_, h_step_46825 x hxp,
      fun l => ?_⟩
    · have := S.G.aux_lem_17408 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy
      rwa [map_zero] at this
    · change O.valuation (σ (x l) - σ (y l)) < 1
      rw [← map_sub]
      exact h_step_41736 _ (hxy l)
  let h_step_23502 : H →+ H := ((S.aux_sym_47 σ).toAddMonoidHom.comp H.subtype).codRestrict H fun p => h_step_13608 p p.2
  have hle : H₁.addSubgroupOf H ≤ (H₁.addSubgroupOf H).comap h_step_23502 := fun p hp => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact h_step_26845 _ hp
  let π : Module.End ℤ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.map _ _ h_step_23502 hle).toIntLinearMap
  have hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q := by
    intro v x aux_sym_6589
    obtain ⟨p, rfl, y, hy, hyp, rfl⟩ := (hc v x).1 aux_sym_6589
    refine (hc _ _).2 ⟨h_step_23502 p, rfl, fun l => σ (y l), S.G.aux_lem_17408 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy,
      h_step_46825 y hyp, ?_⟩
    funext l
    exact (h_step_23599 (y l) (hyp.1 l)).symm
  have hint : ∀ p, p ∈ H := fun p => (hH p).2 (aux_lem_4880 S hΛ O p)
  have h_step_36430 := aux_lem_10772 S hCE aux_sym_5944
  let φ : S.G.AuxStruct13 S.E →+ H ⧸ H₁.addSubgroupOf H :=
    (QuotientAddGroup.mk' _).comp ((AddMonoidHom.id _).codRestrict H hint)
  have hφ : ∀ p, φ (S.aux_sym_47 σ p) = π (φ p) := fun _ => rfl
  let W : AddSubgroup (H ⧸ H₁.addSubgroupOf H) := (AddCommGroup.torsion (S.G.AuxStruct13 S.E)).map φ
  have h_step_676 : ∀ v, v ∈ W ↔ ∃ u, IsOfFinAddOrder u ∧ φ u = v := fun v => by
    simp [W, AddSubgroup.mem_map, AddCommGroup.mem_torsion]
  have h_step_41519 : ∀ m : ℕ, m ≠ 0 → ∀ w ∈ W, ∃ w' ∈ W, m • w' = w := by
    intro m hm w hw
    obtain ⟨u, hu, rfl⟩ := (h_step_676 w).1 hw
    obtain ⟨t, -, hmt⟩ := h_step_36430 m hm u (AddSubgroup.mem_top u)
    have h_step_36891 : IsOfFinAddOrder t := by
      obtain ⟨N, hN, h_step_3933⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
      refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N * m, Nat.mul_pos hN (Nat.pos_of_ne_zero hm), ?_⟩
      rw [mul_nsmul', hmt, h_step_3933]
    exact ⟨φ t, (h_step_676 _).2 ⟨t, h_step_36891, rfl⟩, by rw [← map_nsmul, hmt]⟩
  have h_step_18831 : ∀ w ∈ W, π w ∈ W := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (h_step_676 w).1 hw
    obtain ⟨N, hN, h_step_3933⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (h_step_676 _).2 ⟨S.aux_sym_47 σ u, (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, ?_⟩, hφ u⟩
    rw [← map_nsmul, h_step_3933, map_zero]
  let s : Module.End ℤ W :=
    ((π.toAddMonoidHom.comp W.subtype).codRestrict W fun w => h_step_18831 w w.2).toIntLinearMap
  have h_step_38905 : AuxNs53 (⊤ : AddSubgroup W) := fun m hm w _ => by
    obtain ⟨w', hw', h⟩ := h_step_41519 m hm w w.2
    exact ⟨⟨w', hw'⟩, AddSubgroup.mem_top _, Subtype.ext h⟩
  have h_step_44106 : ∀ w : W, IsOfFinAddOrder w := fun w => by
    obtain ⟨u, hu, hw⟩ := (h_step_676 w).1 w.2
    obtain ⟨N, hN, h_step_3933⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, Subtype.ext ?_⟩
    rw [AddSubgroup.coe_nsmul, ← hw, ← map_nsmul, h_step_3933, map_zero, AddSubgroup.coe_zero]
  obtain ⟨C, hC⟩ := aux_ne_zero_lem_636 c aux_sym_8921 W h_step_41519
  have hg : 2 ≤ g := hq.trans h_step_21268
  have hL : auxDef_12550 law ≤ g :=
    Finset.sup_le fun p _ => (h_step_9504 p.1 p.2).trans (mvpoly_le_lem_192 hsize _ _)
  have hr := aux_le_lem_8530 hsize
  have hgg : g ≤ 5 * (g + 2) ^ 2 := by nlinarith
  have aux_sym_4200 : 4 * (auxDef_12550 law + 2) * (S.r + 1) ≤ 5 * (g + 2) ^ 2 := by
    have h1 : 4 * (auxDef_12550 law + 2) * (S.r + 1) ≤ 4 * (g + 2) * g :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
    exact h1.trans (by nlinarith)
  obtain ⟨Φ, hΦ, hΦs, h_step_43393⟩ := h_step_13420 (5 * (g + 2) ^ 2) (IsLocalRing.ResidueField O) S.r S.G.n law _ c q π hq
    (by nlinarith) (fun j l => (h_step_9504 j l).trans ((mvpoly_le_lem_192 hsize j l).trans hgg)) hπ W s W.subtype
    (fun _ => rfl) h_step_38905 h_step_44106 (fun m hm => (hC m hm).1)
    ⟨C, fun m hm => (hC m hm).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm) aux_sym_4200))⟩
  have hb := aux_le_lem_3376 aux_sym_5952 hg
  refine ⟨Φ, hΦ, ⟨hΦs.1.trans hb, fun i => (hΦs.2 i).trans hb⟩, fun u hu => ?_⟩
  have h0 := h_step_43393 ⟨φ u, (h_step_676 _).2 ⟨u, hu, rfl⟩⟩
  have aux_sym_5060 := aeval_lem φ (S.aux_sym_47 σ) π hφ Φ u
  change aeval π Φ (φ u) = 0 at h0
  rw [← aux_sym_5060] at h0
  change ((⟨_, hint _⟩ : H) : H ⧸ H₁.addSubgroupOf H) = 0 at h0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
  exact (hH₁ _).1 h0

end AuxNs3019.AuxNs3294
