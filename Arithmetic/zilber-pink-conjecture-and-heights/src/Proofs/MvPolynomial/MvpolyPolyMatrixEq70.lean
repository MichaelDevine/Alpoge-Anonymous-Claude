import Proofs.Matrix.MatrixTraceSubgroupNeZero3
import Proofs.MvPolynomial.MvpolyPolyMatrix231
import Proofs.Matrix.MatrixDetRingHom33
import Proofs.MvPolynomial.MvpolyMatrixSubgroup9
import Proofs.MvPolynomial.MvpolyMatrixDetDefs15
set_option autoImplicit false
namespace AuxNs383.aux_sym_5238
open Matrix Complex Set AuxNs383.AuxNs4960 AuxNs383.aux_sym_5538 AuxNs383.AuxNs6120 AuxNs383.aux_sym_2533 AuxNs383.aux_sym_4958
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 Lie aux_sym_6119 aux_sym_108 aux_sym_5808 aux_sym_47 den aux_sym_472 aux_sym_9136 aux_sym_4076 aux_sym_179 aux_sym_5787 AuxNs5727 ComplexNormStruct2 mvpolyIdealComplexDef_48 aux_decl_194)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w k M : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → aux_sym_3628 g → aux_sym_3628 g} {j : G → aux_sym_3628 g → ℂ} {Λ G₀ : Subgroup G}
  {Δ : Subgroup (aux_sym_5458 g)} {f : aux_sym_3628 g → ℂ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

theorem aux_lem_296 (δ γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) :
    (den (δ * γ).1 τ).det = (den δ.1 (aux_sym_47 γ.1 τ)).det * (den γ.1 τ).det :=
  (congrArg det ((((aux_sym_9078.aux_lem_15994 g).2.1 γ).2 τ h).2 δ)).trans (det_mul _ _)
theorem aux_sym_3930 (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : (den γ.1 τ).det ≠ 0 := (((aux_sym_9078.aux_lem_15994 g).2.1 γ).2 τ h).1
theorem aux_lem_32942 (d : aux_sym_2482 𝔥 a j w) (δ γ : G) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_108 𝔥) : j (δ * γ) τ = j δ (a γ τ) * j γ τ :=
  (((d.mul τ h).2 γ).2 δ).2
theorem aux_lem_27141 (d : aux_sym_2482 𝔥 a j w) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_108 𝔥) : j 1 τ ^ 2 = (den (1 : aux_sym_5458 g).1 τ).det ^ (2 * w) := by
  have e1 := aux_lem_32942 d 1 1 h
  have e2 := aux_lem_296 1 1 h.1
  rw [mul_one, (d.mul τ h).1] at e1
  rw [mul_one, aux_sym_324] at e2
  rw [(mul_eq_right₀ (aux_ne_zero_lem_550 d 1 h)).1 e1.symm, (mul_eq_right₀ (aux_sym_3930 1 h.1)).1 e2.symm, one_pow, one_pow]
def detSubgroupDef (d : aux_sym_2482 𝔥 a j w) : Subgroup (G × aux_sym_5458 g) where
  carrier := {p | ∀ σ ∈ aux_sym_108 𝔥, a p.1 σ = aux_sym_47 p.2.1 σ ∧ j p.1 σ ^ 2 = (den p.2.1 σ).det ^ (2 * w)}
  mul_mem' := fun {p q} hp hq σ t => by
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := hp _ (aux_sym_2764 d q.1 t)
    rw [Prod.fst_mul, Prod.snd_mul, aux_lem_16729 d _ _ t, aux_lem_32942 d _ _ t, aux_sym_10662 _ _ t.1, aux_lem_296 _ _ t.1, mul_pow, mul_pow,
      aux_sym_8407, aux_sym_6691, (hq σ t).2, (hq σ t).1]
    exact ⟨rfl, rfl⟩
  one_mem' := fun σ t => ⟨(d.mul σ t).1.trans aux_sym_324.symm, aux_lem_27141 d t⟩
  inv_mem' := fun {p} hp σ t => by
    have m := aux_sym_2764 d p.1⁻¹ t
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := hp _ m
    have e : a p.1⁻¹ σ = aux_sym_47 (p.2⁻¹).1 σ := by rw [← aux_sym_2533.aux_eq_lem_11418 p.2 m.1, ← aux_sym_8407, aux_eq_lem_10896 d _ t]
    have e1 := aux_lem_27141 d t
    rw [← mul_inv_cancel p.1, ← mul_inv_cancel p.2, aux_lem_32942 d _ _ t, aux_lem_296 _ _ t.1, mul_pow, mul_pow, aux_sym_6691, ← e] at e1
    exact ⟨e, mul_left_cancel₀ (pow_ne_zero _ (aux_sym_3930 _ m.1)) e1⟩
theorem aux_sym_204 {K A : Type} [Group K] [Group A] (p : K →* A) (L : Subgroup K) (h : L.FiniteIndex) :
    (L.map p).relIndex p.range ≠ 0 :=
  Subgroup.index_comap _ p ▸ (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map p L)).index_ne_zero
theorem aux_sym_10401 {K A : Type} [Group K] [Group A] (p : K →* A) (L : Subgroup A) (h : L.FiniteIndex) :
    (L.comap p).FiniteIndex := ⟨(Subgroup.index_comap L p).symm ▸ Subgroup.FiniteIndex.index_ne_zero⟩
structure Pair (d : aux_sym_2482 𝔥 a j w) (M : ℕ) (Λ : Subgroup G) (Δ : Subgroup (aux_sym_5458 g)) : Prop where
  aux_sym_9307 : Λ.Normal
  fin : Λ.FiniteIndex
  le : Δ ≤ aux_sym_472 g M
  up : ∀ γ ∈ Λ, ∃ δ ∈ Δ, (γ, δ) ∈ detSubgroupDef d
  aux_sym_9054 : ∀ δ ∈ Δ, ∃ γ ∈ Λ, (γ, δ) ∈ detSubgroupDef d
  cof : ∀ W ⊆ aux_sym_108 𝔥, W.Nonempty → AuxNs3202 M W (Δ ⊓ aux_decl_445 W)
theorem aux_sym_357 (S : AuxStruct23 𝔥 a j w G₀ M 𝒯) (aux_sym_4494 : Λ.FiniteIndex) : ∃ Λ₀ ≤ Λ, ∃ Δ, Pair S.aux_sym_10990 M Λ₀ Δ := by
  let p := (MonoidHom.fst G (aux_sym_5458 g)).comp (detSubgroupDef S.aux_sym_10990).subtype
  let q := (MonoidHom.snd G (aux_sym_5458 g)).comp (detSubgroupDef S.aux_sym_10990).subtype
  have s := aux_sym_10401 q _ (aux_sym_9078.aux_lem_5356 g M 𝒯 S.aux_sym_5190).2.2.1
  have := S.fin
  have r : p.range.FiniteIndex := Subgroup.finiteIndex_of_le (H := G₀) fun γ u => (S.rep γ u).elim fun δ v =>
    ⟨⟨(γ, δ), fun σ t => ⟨(v σ t).1, by rw [(v σ t).2, ← pow_mul, mul_comm]⟩⟩, rfl⟩
  have f1 : (((aux_sym_472 g M).comap q).map p).FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_top_right]
    exact Subgroup.relIndex_ne_zero_trans (aux_sym_204 p _ s) ((Subgroup.relIndex_top_right p.range).trans_ne r.index_ne_zero)⟩
  have f2 : (Λ ⊓ ((aux_sym_472 g M).comap q).map p).normalCore.FiniteIndex := inferInstance
  have le := (Λ ⊓ ((aux_sym_472 g M).comap q).map p).normalCore_le
  have := aux_sym_10401 p _ f2
  have aux_sym_9722 : (((Λ ⊓ ((aux_sym_472 g M).comap q).map p).normalCore.comap p ⊓ (aux_sym_472 g M).comap q).map q) ≤ aux_sym_472 g M :=
    fun _ ⟨_, u, e⟩ => e ▸ u.2
  refine ⟨_, le.trans inf_le_left, _, inferInstance, f2, aux_sym_9722, fun γ u => ?_, fun _ ⟨x, u, e⟩ => ⟨_, u.1, e ▸ x.2⟩,
    fun W hW ⟨τ, t⟩ => ⟨inf_le_left.trans aux_sym_9722, inf_le_right, ⟨?_⟩⟩⟩
  · obtain ⟨x, v, rfl⟩ := (le u).2
    exact ⟨_, ⟨x, ⟨u, v⟩, rfl⟩, x.2⟩
  · rw [Subgroup.inf_subgroupOf_right]
    exact Subgroup.relIndex_ne_zero_trans (aux_sym_204 q _ inferInstance) fun z => (of_finset_lem_381 S.aux_sym_5190 W).fin.index_ne_zero
      (Subgroup.relIndex_eq_zero_of_le_left (K := q.range) (fun δ u => (S.sep δ u.1 τ (hW t) (hW ((u.2 τ (hW t).1).2 t))).elim
        fun γ v => ⟨⟨(γ, δ), v.2⟩, rfl⟩) z)

theorem aux_lem_28268 (H : AuxNs1785.aux_sym_10496) : detNormDef_3 g := fun γ _ h => (AuxNs1785.det_norm_eq_lem_4 H.ac γ h).2.2
theorem aux_sym_196 (H : AuxNs1785.aux_sym_10496) (l : AuxNs5727 g M 𝒯) : ∃ e : ℕ, 0 < e ∧ ∀ δ ∈ aux_sym_472 g M, ∀ τ ∈ aux_sym_5808 g, ∀ s : ℂ,
    aux_sym_9136 M (aux_sym_47 δ.1 τ) = s • aux_sym_9136 M τ → s ^ (2 * e) = (den δ.1 τ).det ^ e := by
  obtain ⟨e, e0, -, st⟩ := H.st g M 𝒯 l
  refine ⟨e, e0, fun δ m τ t s hs => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 l).2.2.2.1 τ t)
  have e1 := (st 1 _ (MvPolynomial.isHomogeneous_X ℂ i)).inv δ m τ t
  simp only [MvPolynomial.eval_X, hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at e1
  exact mul_right_cancel₀ (pow_ne_zero _ hi) e1
theorem low (H : AuxNs1785.aux_sym_10496) (l : AuxNs5727 g M 𝒯) : ∃ B : ℝ, ∀ τ ∈ aux_sym_5808 g, 1 ≤ B * ‖aux_sym_9136 M τ‖ ^ 2 * aux_sym_6 τ := by
  obtain ⟨-, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id l
  obtain ⟨B, aux_sym_9577, hB⟩ := AuxNs1785.aux_le_lem_3249 (g := g) H.aux_sym_9858 hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  refine ⟨(1 + B) / δ ^ 2, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t
  replace r := (H.aux_sym_6329 g).2.1 c₁ c _ hc cc r
  obtain ⟨i, hi⟩ := (hD _ r).1
  have aux_sym_8407 := pow_le_pow_left₀ δ0.le (hi.trans (norm_le_pi_norm _ i)) 2
  have aux_sym_6691 : aux_sym_6 (aux_sym_47 γ.1 τ) * ‖(den γ.1 τ).det‖ = aux_sym_6 τ := (aux_decl_255 (aux_lem_28268 H) ⊤).aux_sym_9867 ⟨γ, trivial⟩ ⟨τ, t⟩
  obtain ⟨aux_sym_5404, aux_sym_9087⟩ := aux_lt_lem_31 r.1
  have aux_sym_7089 := (hB _ r).2.2.1.trans (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left r.1.2.det_pos.le
    (one_le_pow₀ (n := g) one_le_two)).trans_eq aux_sym_9087.symm) aux_sym_9577.le)
  have aux_sym_4226 : 1 ≤ (1 + B) * aux_sym_6 (aux_sym_47 γ.1 τ) := by
    by_contra z
    have := mul_pos aux_sym_9577 aux_sym_5404
    nlinarith
  rw [(H.a2 g M 𝒯 l).2.2.2.2.2.2.1 γ τ t] at aux_sym_8407
  rw [← aux_sym_6691, div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div (by positivity)]
  exact (one_mul _).ge.trans ((mul_le_mul aux_sym_4226 aux_sym_8407 (by positivity) (by positivity)).trans_eq (by ring))
theorem aux_lt_lem_1260 (H : AuxNs1785.aux_sym_10496) (l : AuxNs5727 g M 𝒯) (le : Δ ≤ aux_sym_472 g M) (h : AuxNs3361 Δ k f) :
    ∃ e b : ℕ, 0 < e ∧ SubgroupComplexNormStruct (aux_sym_5808 g) Δ M b fun τ => f τ ^ e := by
  obtain ⟨e, e0, he⟩ := aux_sym_196 H l
  obtain ⟨B, hB⟩ := low H l
  obtain ⟨C, hC⟩ := (h.pow e).bdd
  refine ⟨e, 2 * (k * e), e0, (h.pow e).aux_sym_5811, ?_, C * B ^ (k * e), fun τ t => ?_⟩
  · rintro τ t _ - s ⟨⟨δ, u, rfl⟩, v⟩
    rw [(h.pow e).inv δ u τ t, mul_comm k, ← mul_assoc, pow_mul s, he δ (le u) τ t s v, pow_mul]
  · have p := (aux_lt_lem_31 t).1
    have q := pos_of_mul_pos_left (one_pos.trans_le (hB τ t)) p.le
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k * e) (hB τ t))).trans ?_
    rw [mul_pow, mul_left_comm, mul_assoc, pow_mul _ 2, ← mul_pow B, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC τ t) (by positivity)
theorem aux_lem_22657 {W W' : Set (aux_sym_3628 g)} {Δ' : Subgroup (aux_sym_5458 g)} (h : SubgroupComplexNormStruct W Δ M k f) (s : W' ⊆ W) (le : Δ' ≤ Δ) :
    SubgroupComplexNormStruct W' Δ' M k f :=
  ⟨h.aux_sym_5811.mono fun _ u => s u, fun τ t τ' t' c ⟨⟨δ, u, e⟩, v⟩ => h.inv τ (s t) τ' (s t') c ⟨⟨δ, le u, e⟩, v⟩,
    h.bdd.imp fun _ u τ t => u τ (s t)⟩
theorem lt_of_finset_lem_15 (H : AuxNs1785.aux_sym_10496) (S : AuxStruct23 𝔥 a j w G₀ M 𝒯) (P : Pair S.aux_sym_10990 M Λ Δ) (h : SubgroupComplexNormStruct (aux_sym_5808 g) Δ M k f)
    {T : Finset (aux_sym_6119 g M)} (hT : T ∈ 𝒯) : ∃ n, 0 < n ∧ (fun τ => (aux_sym_4076 M T τ * f τ) ^ n) ∈ aux_sym_4531 𝔥 a j w Λ := by
  obtain ⟨e, e0, he⟩ := aux_sym_196 H S.aux_sym_5190
  obtain ⟨st, -, -, -, -, -, -, aux_sym_10778⟩ := H.a2 g M 𝒯 S.aux_sym_5190
  have ch : ComplexNormStruct2 M (4 ^ g) (aux_sym_4076 M T) := by
    convert aux_sym_10778 _ _ (AuxNs1785.mvpoly_complex_mem_of_finset_lem_4 S.aux_sym_5190 hT) using 1
    funext τ
    simp [aux_sym_4076]
  have v := of_complex_lem_45 (aux_lem_623 subset_rfl ch) h
  obtain ⟨C, δ, n, C0, δ0, hs⟩ := AuxNs1785.aux_decl_373 H S (aux_lem_33045 1)
  obtain ⟨K, hK⟩ := AuxNs1785.exp_le_lem_255 δ0 (g * (4 ^ g + k))
  obtain ⟨C', hC'⟩ := h.bdd
  have aux_sym_6643 := S.aux_sym_10990.pos
  simp only [norm_one] at hs
  generalize 4 ^ g = N at v hs hK
  refine ⟨4 * (e * w), by positivity, 2 * (e * (N + k)), (v.aux_sym_5811.mono fun _ u => u.1).pow _, fun γ u τ t => ?_,
    ((C * C') ^ 4 * C ^ (N + k) * K) ^ (2 * (e * w)), 0, fun τ t _ _ => ?_⟩
  · obtain ⟨d, d1, d2⟩ := P.up γ u
    obtain ⟨s, -, hs⟩ := (st d).1 (P.le d1) τ t.1
    have e1 : a γ τ = aux_sym_47 d.1 τ := (d2 τ t).1
    have e2 : j γ τ ^ 2 = (den d.1 τ).det ^ (2 * w) := (d2 τ t).2
    have aux_sym_7858 : (s ^ (N + k)) ^ (4 * (e * w)) = j γ τ ^ (2 * (e * (N + k))) :=
      calc _ = (s ^ (2 * e)) ^ (2 * w * (N + k)) := by ring
        _ = _ := by rw [he d (P.le d1) τ t.1 s hs, pow_mul (j γ τ), e2]; ring
    rw [e1, v.inv τ t.1 _ (aux_sym_2533.aux_sym_9938 d t.1) s ⟨⟨d, d1, rfl⟩, hs⟩, mul_pow, aux_sym_7858]
  · obtain ⟨x, x0, -, h2, h3⟩ := hs τ t
    have p := det_lt_lem t
    have aux_sym_8407 := pow_le_pow_left₀ (by positivity) (mul_le_mul (h2 T hT) (hC' τ t.1) (norm_nonneg _) (by positivity)) 4
    have aux_sym_6691 := pow_le_pow_left₀ (by positivity) h3 (N + k)
    have aux_sym_5404 : Real.exp (-(δ * x)) ^ 4 ≤ Real.exp (-(δ * x)) :=
      pow_le_of_le_one (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (by norm_num)
    have aux_sym_9087 : ‖aux_sym_4076 M T τ * f τ‖ ^ 4 * (τ.map im).det ^ (N + k) ≤ (C * C') ^ 4 * C ^ (N + k) * K :=
      calc _ ≤ _ := norm_mul (aux_sym_4076 M T τ) (f τ) ▸ mul_le_mul_of_nonneg_right aux_sym_8407 (pow_pos p (N + k)).le
        _ = (C * C') ^ 4 * (Real.exp (-(δ * x)) ^ 4 * (‖aux_sym_9136 M τ‖ ^ 4 * (τ.map im).det) ^ (N + k)) := by ring
        _ ≤ (C * C') ^ 4 * (Real.exp (-(δ * x)) * (C * (1 + x) ^ g) ^ (N + k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul aux_sym_5404 aux_sym_6691 (by positivity) (by positivity)) (by positivity)
        _ = (C * C') ^ 4 * C ^ (N + k) * (Real.exp (-(δ * x)) * (1 + x) ^ (g * (N + k))) := by
          rw [mul_pow C (_ ^ g), ← pow_mul]
          generalize (1 + x) ^ _ = z
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hK x x0) (by positivity)
    rw [pow_zero, mul_one, norm_pow]
    refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) aux_sym_9087 _)
    generalize ‖aux_sym_4076 M T τ * f τ‖ = z
    ring

theorem aux_sym_6591 (hF : mvpolyIdealComplexDef_48) (H : AuxNs1785.aux_sym_10496) (S : AuxStruct23 𝔥 a j w G₀ M 𝒯) (P : Pair S.aux_sym_10990 M Λ Δ) {𝔩 : Lie g} {τ₀ : aux_sym_3628 g}
    (hN : aux_sym_5787 𝔩 τ₀) (hW : aux_sym_179 𝔩 τ₀ ⊆ aux_sym_108 𝔥) : auxDef_14139 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Λ) (aux_decl_279 a Λ (aux_sym_179 𝔩 τ₀)) := by
  have d := S.aux_sym_10990
  have t₀ : τ₀ ∈ aux_sym_179 𝔩 τ₀ := (aux_sym_9078.aux_lem_17283 g 𝔩 τ₀ hN).1
  have aux_sym_9323 := aux_sym_11011 (of_subgroup_lem_24 d Λ) hW
  refine ⟨aux_iff_lem_658.2 ⟨aux_subset_lem_46 (of_subgroup_lem_24 d Λ) hW, fun q hq n => by_contra fun z => n ?_⟩, ⟨_, aux_sym_9323 t₀⟩,
    fun Y Z y z u => ?_⟩
  · have := P.fin
    obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := id S.aux_sym_5190
    obtain ⟨T, hT, hq'⟩ := bs.aux_sym_4076 q hq.1
    obtain ⟨k, f, f1, f2, aux_sym_2616⟩ := aux_decl_321 (aux_lem_28268 H) Δ hq.1 ((finite_range fun c : G ⧸ Λ => a c.out⁻¹ q).inter_of_left
      {t | ∀ δ ∈ Δ, aux_sym_47 δ.1 q ≠ t}) fun _ ⟨⟨c, e⟩, v⟩ => ⟨e ▸ (aux_sym_2764 d _ hq).1, v⟩
    obtain ⟨e, b, e0, u⟩ := aux_lt_lem_1260 H S.aux_sym_5190 P.le f1
    obtain ⟨s, s0, σ, hσ, hx⟩ := aux_sym_84 hF S.aux_sym_5190 hN (P.cof _ hW ⟨_, t₀⟩) (fun _ : Unit => b) (fun _ τ => f τ ^ e)
      (fun _ => aux_lem_22657 u (fun _ v => v.1) inf_le_left) (Sum.elim (aux_sym_9136 M q) fun _ => f q ^ e) (fun R hR => by
        set B : aux_sym_6119 g M ⊕ Unit → ℕ := Sum.elim (fun _ => 1) fun _ => b
        set U : aux_sym_6119 g M ⊕ Unit → aux_sym_3628 g → ℂ := Sum.elim (fun i τ => aux_sym_9136 M τ i) fun _ τ => f τ ^ e
        have hU : ∀ i, SubgroupComplexNormStruct (aux_sym_5808 g) Δ M (B i) (U i) := by
          rintro (i | i)
          exacts [aux_lem_623 subset_rfl (by
            simpa [B, U] using (H.a2 g M 𝒯 S.aux_sym_5190).2.2.2.2.2.2.2 1 _ (MvPolynomial.isHomogeneous_X ℂ i)), u]
        have aux_sym_7933 : ∀ τ ∈ aux_sym_179 𝔩 τ₀, aux_sym_215 B U τ R = 0 := fun τ t => Polynomial.eq_zero_of_infinite_isRoot _
          ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s hs =>
            (eval_eq_of_mvpoly_complex_lem_22 B U τ R s).trans (hR _ ⟨s, hs, τ, t, fun _ => rfl⟩))
        have l1 : aux_sym_215 B U q R = 0 := Polynomial.ext fun n => by_contra fun ne => by
          obtain ⟨m, m0, k', F⟩ := lt_of_finset_lem_15 H S P (coeff_of_mvpoly_complex_lem hU R n) hT
          refine z ⟨_, ⟨k', F⟩, pow_ne_zero _ (mul_ne_zero hq' ne), ?_⟩
          rintro _ ⟨γ, v, τ, t, rfl⟩
          refine (F.inv γ v τ (hW t)).trans ?_
          rw [aux_sym_7933 τ t, Polynomial.coeff_zero, mul_zero, zero_pow m0.ne', mul_zero]
        have aux_sym_1247 := eval_eq_of_mvpoly_complex_lem_22 B U q R 1
        rw [l1, Polynomial.eval_zero, show (fun i => 1 ^ B i * U i q) = Sum.elim (aux_sym_9136 M q) fun _ => f q ^ e from
          funext (by rintro (i | i) <;> simp [U])] at aux_sym_1247
        exact aux_sym_1247.symm) ⟨T, hT, hq'⟩
    have m := hW hσ
    have aux_sym_9157 : f σ ≠ 0 := fun v => pow_ne_zero e f2 ((hx (.inr ())).trans (by simp [v, e0.ne']))
    obtain ⟨δ, h_step_52365, aux_sym_2499⟩ := bs.sep σ hσ.1 q hq.1 ⟨s, s0, funext fun i => by simpa using hx (.inl i)⟩
    obtain ⟨γ, -, h_step_44019⟩ := S.sep δ h_step_52365 σ m (aux_sym_2499 ▸ hq)
    obtain ⟨r, hr⟩ := QuotientGroup.mk_out_eq_mul Λ γ
    have e1 : a (γ : G ⧸ Λ).out⁻¹ q = a r.1⁻¹ σ := by
      rw [hr, aux_sym_2499, ← (h_step_44019 σ m).1, ← aux_lem_16729 d _ _ m, _root_.mul_inv_rev, inv_mul_cancel_right]
    obtain ⟨β, h_step_39726, h_step_6302⟩ := P.up _ (inv_mem r.2)
    by_contra n
    refine mul_ne_zero (pow_ne_zero k (aux_sym_3930 β hσ.1)) aux_sym_9157 ((f1.inv β h_step_39726 σ hσ.1).symm.trans
      (aux_sym_2616 _ ⟨⟨γ, e1.trans (h_step_6302 σ m).1⟩, fun δ' v e' => n ?_⟩))
    obtain ⟨γ', v1, v2⟩ := P.aux_sym_9054 δ' v
    exact ⟨γ'⁻¹ * r.1⁻¹, mul_mem (inv_mem v1) (inv_mem r.2), σ, hσ, by
      rw [aux_lem_16729 d _ _ m, ((h_step_6302 σ m).1.trans e'.symm).trans (v2 q hq).1.symm, aux_lem_19507 d _ hq]⟩
  · have k : ∀ Y, aux_sym_223 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Λ) Y → ¬ aux_decl_279 a Λ (aux_sym_179 𝔩 τ₀) ⊆ Y → ∃ f, aux_sym_8435 (aux_sym_108 𝔥) f ∧
        (∃ x ∈ aux_sym_179 𝔩 τ₀, f x ≠ 0) ∧ ∀ x ∈ Y, f x = 0 := fun Y y n => by
      obtain ⟨_, ⟨γ, v, x, t, rfl⟩, n⟩ := not_subset.1 n
      obtain ⟨f, ⟨_, f1⟩, f2, aux_sym_2616⟩ := (aux_iff_lem_658.1 y).2 x (hW t) fun c => n (aux_lem_21327 d y γ v x c)
      exact ⟨f, f1.holo, ⟨x, t, f2⟩, aux_sym_2616⟩
    by_contra n
    obtain ⟨f, f1, ⟨x, t, f2⟩, aux_sym_2616⟩ := k Y y fun c => n (.inl c)
    obtain ⟨f', h_step_34432, ⟨x', t', h_step_10618⟩, h_step_2436⟩ := k Z z fun c => n (.inr c)
    obtain ⟨D, Φ, c⟩ := aux_sym_9078.aux_lem_3222 g 𝔩 τ₀ hN
    obtain ⟨p, hp, rfl⟩ := c.aux_sym_4418.ge t
    obtain ⟨p', hp', rfl⟩ := c.aux_sym_4418.ge t'
    exact ((aux_sym_9078.aux_sym_7925 _ D _ c.op c.conv (complex_deriv_lem_85 c (u := f) (f1.mono fun _ v => hW v))).2 _
      (complex_deriv_lem_85 c (u := f') (h_step_34432.mono fun _ v => hW v)) fun x v => mul_eq_zero.2
        ((u (aux_sym_9323 (c.aux_sym_4418.le ⟨x, v, rfl⟩))).imp (aux_sym_2616 _) (h_step_2436 _))).elim (fun v => f2 (v p hp)) fun v => h_step_10618 (v p' hp')

end AuxNs383.aux_sym_5238
