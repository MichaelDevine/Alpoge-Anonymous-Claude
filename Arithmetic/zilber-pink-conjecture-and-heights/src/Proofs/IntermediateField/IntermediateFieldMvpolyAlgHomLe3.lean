import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq2
import Proofs.MvPolynomial.MvpolyPolySubmoduleMem
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe8
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly69
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly59

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786.G

open aux_sym_1422 aux_sym_2662 AuxNs1566 MvPolynomial
open aux_sym_2662.Z (complexDef_406 AuxNs38 intermediateFieldMvpolyAlgHomDef_8)
open AuxNs4326 (aux_sym_7125)

theorem le_of_intermediate_field_complex_lem_7 {D : ℕ} {K : IntermediateField ℚ ℂ} (h : AuxNs317 D K) : Countable K ∧ 1 ≤ D := by
  obtain ⟨r, t, K₀, -, hf, hD, rfl⟩ := h
  have : Countable (aux_sym_1422.C.aux_sym_3604 t) := R.aux_lem_15669 (Set.countable_range t)
  have h1 : Countable K₀ := (Module.finBasis (aux_sym_1422.C.aux_sym_3604 t) K₀).equivFun.injective.countable
  exact ⟨h1, le_trans Module.finrank_pos hD⟩

theorem aux_lem_9357 {m n : ℕ} (h : m ≤ n) : ex m ≤ ex n := aux_lem_19385 3 (by omega)
theorem aux_lem_17856 (n : ℕ) : 1 ≤ ex n := le_trans (by omega) (aux_le_lem_8309 3 (n + 8))
theorem aux_lem_4512 {m n a b : ℕ} (h : m ≤ n) (h' : a ≤ b) : ex m ^ a ≤ ex n ^ b :=
  (Nat.pow_le_pow_left (aux_lem_9357 h) _).trans (Nat.pow_le_pow_right (aux_lem_17856 n) h')

variable {A B D n δ v : ℕ} {ν : ℕ → ℕ}

theorem aux_lem_4395 (h : AuxNs327 A B ν n) {a b : ℕ} (hab : a ≤ b) :
    (4 * A * D * ν a) ^ (2 * aux_sym_10288 B) ≤ (4 * A * D * ν b) ^ (2 * aux_sym_10288 B) :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (h.mono hab)) _

theorem aux_le_lem_6916 (h : AuxNs327 A B ν n) (hD : 1 ≤ D) (a : ℕ) : a ≤ (4 * A * D * ν a) ^ (2 * aux_sym_10288 B) := by
  have h1 : 2 * aux_sym_10288 B ≠ 0 := by unfold aux_sym_10288; positivity
  have h2 : 0 < 4 * A * D := Nat.mul_pos (Nat.mul_pos (by norm_num) h.one) hD
  exact ((h.le a).trans (Nat.le_mul_of_pos_left _ h2)).trans (Nat.le_self_pow h1 _)

theorem aux_lem_5010 (h : AuxNs327 A B ν n) {m : ℕ} (hm : m ≤ n) : AuxNs327 A B ν m :=
  ⟨h.one, h.abc, h.mono, h.le, fun k hk => h.aux_sym_9569 k (hk.trans hm)⟩

theorem of_complex_lem_816 {m X Y : ℕ} {e : Fin m → Fin n} (he : Function.Injective e) {x : Fin n → ℂ} (h : aux_decl_789 X (x ∘ e))
    (hX : X ≤ Y) : aux_decl_789 Y x := by
  obtain ⟨i, k, N, hN, h1, h2⟩ := h
  exact ⟨e i, e k, N, hN.trans hX, h1, fun h' => h2 (he h')⟩

theorem le_of_intermediate_field_complex_lem_3 {K : IntermediateField ℚ ℂ} {y : Fin n → ℂ} (h : AuxStruct23 K δ v y) : aux_sym_7125 K y ≤ v := by
  by_contra hc
  obtain ⟨I, hI, hi, -⟩ := R.aux_decl_210 (k := K) y
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (s := I) (n := v + 1) (by omega)
  obtain ⟨G, g1, -, aux_sym_8244, aux_sym_10718⟩ := h S hc
  exact g1 (R.aux_eq_zero_lem_1016 hi (fun i h => hS (aux_sym_8244 i h)) aux_sym_10718)

theorem of_mvpoly_complex_lem_78 (phi : auxDef_5472) {K : IntermediateField ℚ ℂ} {ξ x : Fin n → ℂ}
    (h : ∀ G : MvPolynomial (Fin n) K, aeval ξ G = 0 → aeval x G = 0) {N : ℕ} {i a : Fin n}
    (hN : complexDef_349 N (ξ i) (ξ a)) : complexDef_349 N (x i) (x a) := by
  have h1 : 1 ≤ N := by
    obtain ⟨τ, τ', e, -⟩ := hN
    refine Nat.pos_of_ne_zero fun h0 => τ'.ne_zero ?_
    rw [e, h0, Nat.cast_zero, zero_mul]
  obtain ⟨Φ, -, hΦ⟩ := phi N h1
  have e : ∀ y : Fin n → ℂ, aeval y (rename ![i, a] (map (algebraMap ℚ K) Φ)) = aeval ![y i, y a] Φ := fun y => by
    rw [aeval_rename, aeval_map_algebraMap, show y ∘ ![i, a] = ![y i, y a] from funext fun j => by fin_cases j <;> rfl]
  exact (hΦ _ _).1 ((e x).symm.trans (h _ ((e ξ).trans ((hΦ _ _).2 hN))))

theorem le_of_intermediate_field_complex_lem_6 {K : IntermediateField ℚ ℂ} (h : AuxNs317 D K) {ι : Type} [Fintype ι] {u : ι → ℂ}
    (hu : AlgebraicIndependent K u) : ∃ K', AuxNs317 D K' ∧ K ≤ K' ∧ ∀ i, u i ∈ K' := by
  obtain ⟨r, t, K₀, ht, hf, hD, rfl⟩ := h
  let e := Fintype.equivFin (ι ⊕ Fin r)
  have h1 : AlgebraicIndependent ℚ (Sum.elim u t) := ht.sumElim_of_tower (S := K₀.restrictScalars ℚ) (by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨t j, K₀.algebraMap_mem ⟨t j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩⟩, rfl⟩) hu
  have hm : ∀ s, Sum.elim u t s ∈ aux_sym_1422.C.aux_sym_3604 (Sum.elim u t ∘ e.symm) := fun s =>
    IntermediateField.subset_adjoin _ _ ⟨e s, by simp⟩
  obtain ⟨K0, a, b, c⟩ := IntermediateFieldMvpolyNs35.aux_lem_20466 (F := aux_sym_1422.C.aux_sym_3604 t) (E := aux_sym_1422.C.aux_sym_3604 (Sum.elim u t ∘ e.symm))
    (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact hm (.inr j))) K₀
  exact ⟨K0.restrictScalars ℚ, ⟨_, _, K0, h1.comp _ e.symm.injective, a, b.trans hD, rfl⟩, c,
    fun i => K0.algebraMap_mem ⟨_, hm (.inl i)⟩⟩

theorem of_intermediate_field_complex_lem_10 {K K' : IntermediateField ℚ ℂ} (hK : K ≤ K') {x : Fin n → ℂ} {I : Finset (Fin n)}
    (hI : AlgebraicIndependent K fun i : I => x i) (hm : ∀ i : I, x i ∈ K') (h : AuxStruct23 K δ (v + I.card) x) (hδ : 1 ≤ δ) :
    AuxStruct23 K' δ v x := by
  intro S hS
  by_cases hd : Disjoint S I
  swap
  · obtain ⟨i, h1, h2⟩ := Finset.not_disjoint_iff.1 hd
    refine ⟨X i - C ⟨x i, hm ⟨i, h2⟩⟩, fun h0 => ?_, (totalDegree_sub_C_le _ _).trans ((totalDegree_X i).le.trans hδ),
      fun j hj => ?_, by simp⟩
    · have := congrArg (aeval (fun _ => x i + 1) : MvPolynomial (Fin n) K' →ₐ[K'] ℂ) h0
      simp at this
    · have := vars_sub_subset _ hj
      simp only [vars_X, vars_C, Finset.union_empty, Finset.mem_singleton] at this
      exact this ▸ h1
  obtain ⟨G, g1, g2, aux_sym_8244, aux_sym_10718⟩ := h (S ∪ I) (by rw [Finset.card_union_of_disjoint hd]; omega)
  letI : Algebra K K' := (IntermediateField.inclusion hK).toAlgebra
  haveI : IsScalarTower K K' ℂ := .of_algebraMap_eq fun _ => rfl
  have h1 : AlgebraicIndependent K fun i : I => (⟨x i, hm i⟩ : K') :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom K K' ℂ) hI
  let g : Fin n → Fin n ⊕ I := fun i => if h : i ∈ I then .inr ⟨i, h⟩ else .inl i
  have hg : Function.Injective g := Function.LeftInverse.injective (g := Sum.elim id Subtype.val) fun i => by
    simp only [g]; split_ifs <;> rfl
  have h2 := (h1.sumElim_comp (algebraicIndependent_X (Fin n) K')).comp g hg
  generalize hf : Sum.elim X (algebraMap K' (MvPolynomial (Fin n) K') ∘ fun i : I => (⟨x i, hm i⟩ : K')) ∘ g = f at h2
  have f1 : ∀ i (h : i ∈ I), f i = C ⟨x i, hm ⟨i, h⟩⟩ := fun i h => by rw [← hf]; simp [g, h]
  have f2 : ∀ i, i ∉ I → f i = X i := fun i h => by rw [← hf]; simp [g, h]
  have e : bind₁ f (map (algebraMap K K') G) = aeval f G := by rw [← aeval_eq_bind₁, aeval_map_algebraMap]
  refine ⟨aeval f G, fun h0 => g1 (h2.eq_zero_of_aeval_eq_zero G h0), ?_, fun j hj => ?_, ?_⟩
  · refine (mem_restrictTotalDegree _ _ _).1 (R.aeval_mem_of_mvpoly_submodule_lem (fun e => (restrictTotalDegree (Fin n) K' e).restrictScalars K)
      ((mem_restrictTotalDegree _ _ _).2 totalDegree_one.le)
      ((mem_restrictTotalDegree _ _ _).2 (totalDegree_one.le.trans zero_le_one))
      (fun a b p q hp hq => (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul p q).trans
        (add_le_add ((mem_restrictTotalDegree _ _ _).1 hp) ((mem_restrictTotalDegree _ _ _).1 hq))))
      f (fun i => (mem_restrictTotalDegree _ _ _).2 ?_) g2)
    by_cases hi : i ∈ I
    · rw [f1 i hi, totalDegree_C]; exact zero_le_one
    · rw [f2 i hi, totalDegree_X]
  · rw [← e] at hj
    obtain ⟨i, hi, hj⟩ := mem_vars_bind₁ _ _ hj
    by_cases hi' : i ∈ I
    · rw [f1 i hi', vars_C] at hj; simp at hj
    · rw [f2 i hi', vars_X, Finset.mem_singleton] at hj
      exact hj ▸ (Finset.mem_union.1 (aux_sym_8244 i (vars_map _ _ hi))).resolve_right hi'
  · rw [← e, aeval_bind₁, aeval_map_algebraMap, ← aux_sym_10718]
    congr 2
    funext i
    by_cases hi : i ∈ I
    · rw [f1 i hi, aeval_C]; rfl
    · rw [f2 i hi, aeval_X]

end AuxNs3786.G

namespace AuxNs3786

open aux_sym_1422 aux_sym_2662 AuxNs1566 MvPolynomial G aux_sym_2662.Z.aux_sym_8946
open aux_sym_2662.Z (complexDef_406 AuxNs38 intermediateFieldMvpolyAlgHomDef_8)
open AuxNs4326 (aux_sym_7125)

theorem aux_lem_23826 : Core True → Core False := by
  intro h A B ν n δ D r v K x hy hK hδ _ hs hr hlt
  obtain ⟨I, hc, hI, ha⟩ := R.aux_decl_210 (k := K) x
  obtain ⟨K', h1, h2, h3⟩ := le_of_intermediate_field_complex_lem_6 hK hI
  obtain ⟨w, rfl⟩ : ∃ w, v = w + I.card := ⟨v - I.card, by have := le_of_intermediate_field_complex_lem_3 hs; omega⟩
  refine h A B ν n δ D r w K' x hy h1 hδ (fun _ i => of_intermediate_field_complex_lem_14 _ K' (fun z hz => ?_) (ha i))
    (of_intermediate_field_complex_lem_10 h2 hI h3 hs (by omega)) hr (by omega)
  exact (IntermediateField.adjoin_le_iff (T := IntermediateField.extendScalars h2)).2
    (by rintro _ ⟨j, rfl⟩; exact h3 j) hz

theorem aux_lem_7031 : Core False → aux_sym_3143 := by
  intro h A B ν n δ D K p q hy hK hδ hp hq hpq hd hlt
  have h_step_54058 := aux_sym_2662.Z.IntermediateFieldMvpolyNs10.aux_lem_11004
  have h_step_2571 := aux_sym_2662.Z.IntermediateFieldMvpolyNs10.aux_lem_1624
  obtain ⟨T', hT⟩ := exists_of_mvpoly_ideal_lem_5 p
  obtain ⟨x, hx, hr, hg⟩ := h_step_54058 n q hq K (le_of_intermediate_field_complex_lem_7 hK).1
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := h_step_2571 n q hq x hx hg
  have hxp := aux_lem_6352 hpq hx
  let e : Fin T'.card → Fin n := fun a => T'.equivFin.symm a
  have he : Function.Injective e := Subtype.val_injective.comp T'.equivFin.symm.injective
  have hm : T'.card ≤ n := by simpa using T'.card_le_univ
  have aux_sym_2720 : complexFinsetCardDef_6 (mvpolyIdealComplexDef_50 q) (sInf {r | complexFinsetCardDef_6 (mvpolyIdealComplexDef_50 q) r}) := Nat.sInf_mem (s := {r | complexFinsetCardDef_6 (mvpolyIdealComplexDef_50 q) r}) ⟨n, of_complex_lem_514 _⟩
  have htd : mvpolyIdealComplexDef_34 q ≤ aux_sym_7125 K (aux_decl_284 T' x) := by
    have := hr.trans (le_of_intermediate_field_mvpoly_lem_2 aux_sym_2662.S.IntermediateFieldMvpolyNs13.aux_lem_24910 aux_sym_2662.Z.IntermediateFieldMvpolyNs15.aux_lem_31619 hT.1 hxp K)
    rw [← AuxNs4326.aux_sym_7320.aux_eq_lem_7652] at this
    exact_mod_cast this
  have hst : AuxStruct23 K δ (mvpolyIdealComplexDef_34 p) (aux_decl_284 T' x) := fun S hS => by
    obtain ⟨G, aux_sym_6713, g1, g2, aux_sym_8244, aux_sym_10718⟩ := hd (S.image e) (by rw [Finset.card_image_of_injective _ he, hS])
    obtain ⟨G', rfl⟩ := IntermediateFieldMvpolyNs35.eq_of_complex_lem_373 K aux_sym_10718
    refine (R.iff_of_finset_lem_35 he (y := x)).1 ⟨G', fun h0 => g1 (by rw [h0, map_zero]), ?_,
      fun i hi => aux_sym_8244 (by rwa [vars_map_of_injective _ (algebraMap K ℂ).injective]),
      (aeval_map_algebraMap ℂ x G').symm.trans (hxp _ aux_sym_6713)⟩
    rwa [totalDegree, support_map_of_injective _ (algebraMap K ℂ).injective] at g2
  obtain ⟨i, k, N, hN, hR⟩ := h A B ν _ δ D _ (mvpolyIdealComplexDef_34 p) K (aux_decl_284 T' x) (aux_lem_5010 hy hm) hK hδ False.elim hst
    (of_mvpoly_ideal_lem_17 hT.1 hxp ((aux_sym_6691 _).1 aux_sym_2720)) (by unfold aux_sym_3781 at hlt; rw [← hT.2] at hlt; omega)
  exact ⟨e i, e k, N, hN.trans (aux_lem_4395 hy (Nat.pow_le_pow_right (by omega) (aux_lem_4512 hm (by omega)))), aux_sym_8407 N _ _ hR.1,
    fun aux_sym_3246 => mem_of_mvpoly_ideal_lem_25 h_step_54058 h_step_2571 p hp T' hT (e i) (T'.equivFin.symm i).2 (e k) (T'.equivFin.symm k).2 N
      fun y hy => ⟨aux_sym_3246 y hy, fun h' => hR.2 (he h')⟩⟩

theorem aux_lem_29454 : AuxNs452 → intermediateFieldMvpolyComplexDef → auxDef_2668 → auxDef_5472 → Core True := by
  intro aux_sym_5555 acc wz phi A B ν n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro δ D r v K x hy hK hδ ha hs hr hlt
  classical
  have ha := ha trivial
  have h0 : aux_sym_7125 K x ≤ 0 := AuxNs6287.aux_sym_7729.card_le_lem_299 x (Empty.elim) fun i => AuxNs6287.aux_sym_7729.intermediate_field_iff_lem_2.2 ((ha i).tower_top _)
  have e1 : ex n ≤ ex n ^ (n + 1) := Nat.le_self_pow (by omega) _
  have e2 : δ ≤ δ ^ ex n := Nat.le_self_pow (by have := aux_lem_17856 n; omega) _
  have aux_sym_7858 : δ ^ ex n ≤ δ ^ ex n ^ (n + 1) := Nat.pow_le_pow_right (by omega) e1
  unfold AuxStruct23 aux_sym_3505 at hs
  choose! aux_sym_7260 g1 g2 aux_sym_8244 aux_sym_10718 using hs
  let aux_sym_4881 := (Finset.univ.filter fun S : Finset (Fin n) => S.card = v + 1).image aux_sym_7260
  rcases aux_sym_5555 A B ν n δ D r K x aux_sym_4881 hy hK hδ ha hr (by omega) (fun G hG => by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hG
    exact ⟨g2 S (Finset.mem_filter.1 hS).2, aux_sym_10718 S (Finset.mem_filter.1 hS).2⟩) with
    ht | ⟨σ, T, aux_sym_1951, a, p, hT, h_step_45126, hp, hacc, hj⟩
  · exact of_complex_lem_816 Function.injective_id ht (aux_lem_4395 hy (e2.trans aux_sym_7858))
  obtain ⟨k, x', J, T1, I, hk, pos, hc, hG, aux_sym_2720⟩ := acc n K aux_sym_4881 T aux_sym_1951 a p (le_of_intermediate_field_complex_lem_7 hK).1 hp h_step_45126.2.1
    (fun i hi => (h_step_45126.2.2.2 i hi).1) hacc
  obtain ⟨ξ, ⟨d1, d2, d3⟩, hl, hw⟩ := wz n δ K k x' J T1 I hk pos hδ
  have sp : ∀ G : MvPolynomial (Fin n) K, aeval ξ G = 0 → aeval x G = 0 := fun G h => by
    have := aux_sym_2720 G (d1 G h)
    rw [hj, ← comp_aeval_apply] at this
    exact (map_eq_zero σ).1 this
  have aux_sym_6589 : aux_sym_7125 K ξ ≤ v := le_of_intermediate_field_complex_lem_3 (δ := δ) fun S hS => ⟨aux_sym_7260 S, g1 S hS, g2 S hS, aux_sym_8244 S hS,
    d2 _ (g2 S hS) (hG _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩)))⟩
  by_cases hc' : ∃ i, i ∉ J ∧ ∃ b, i ≠ b ∧ ∃ N, complexDef_349 N (ξ i) (ξ b)
  · obtain ⟨i, hi, b, aux_sym_8036, N, hN⟩ := hc'
    exact ⟨i, b, N, ((hl i b N hi hN).trans aux_sym_7858).trans (aux_le_lem_6916 hy (le_of_intermediate_field_complex_lem_7 hK).2 _), of_mvpoly_complex_lem_78 phi sp hN,
      fun h => absurd h aux_sym_8036⟩
  have h1 := hw Jᶜ disjoint_compl_left fun i hi b _ aux_sym_8036 N hN => hc' ⟨i, Finset.mem_compl.1 hi, b, aux_sym_8036, N, hN⟩
  rw [Finset.card_compl, Fintype.card_fin] at h1
  have aux_sym_5952 : J.card < n := by
    obtain ⟨i, hi⟩ := pos.ne
    simpa using Finset.card_lt_univ_of_notMem (s := J) fun h => pos.ind.transcendental ⟨i, hi⟩ ((pos.mem i).1 h)
  let e : Fin J.card → Fin n := fun s => J.equivFin.symm s
  have he : Function.Injective e := Subtype.val_injective.comp J.equivFin.symm.injective
  have h_step_54970 : ∀ s, e s ∈ J := fun s => (J.equivFin.symm s).2
  refine of_complex_lem_816 he (ih J.card aux_sym_5952 (δ ^ ex n) D ((J \ aux_sym_1951).image a).card (aux_sym_7125 K fun i : J => ξ i) K (x ∘ e)
    (aux_lem_5010 hy aux_sym_5952.le) hK (hδ.trans e2) (fun _ i => ha _) (fun S hS => ?_) ?_ (by omega)) (aux_lem_4395 hy ?_)
  · rcases d3 (S.image e) with hi | ⟨G, u1, aux_sym_8753, aux_sym_10939, u4⟩
    · have := AuxNs6287.aux_sym_7729.card_le_lem_235 (fun i : J => ξ i) (fun s : S.image e => ⟨s, by
        obtain ⟨s', -, h⟩ := Finset.mem_image.1 s.2
        exact h ▸ h_step_54970 s'⟩) hi
      rw [Fintype.card_coe, Finset.card_image_of_injective _ he] at this
      omega
    · exact (R.iff_of_finset_lem_35 he).1 ⟨G, u1, aux_sym_8753, aux_sym_10939, sp G u4⟩
  · have : Nonempty (Fin J.card) := ⟨⟨0, by omega⟩⟩
    have hc : ∀ b ∈ (J \ aux_sym_1951).image a, ∃ s : Fin J.card, e s ∉ aux_sym_1951 ∧ a (e s) = b := fun b hb => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
      have : e (J.equivFin ⟨i, (Finset.mem_sdiff.1 hi).1⟩) = i := by simp [e]
      exact ⟨_, this.symm ▸ (Finset.mem_sdiff.1 hi).2, congrArg a this⟩
    choose! c c1 c2 using hc
    refine (finset_card_iff_of_complex_lem _ _).2 ⟨((J \ aux_sym_1951).image a).image c, Finset.card_image_le, fun i => ?_⟩
    by_cases hi : e i ∈ aux_sym_1951
    · exact Or.inl ((h_step_45126.1 _).1 hi)
    have hb : a (e i) ∈ (J \ aux_sym_1951).image a := Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨h_step_54970 i, hi⟩)
    obtain ⟨aux_sym_10678, n1⟩ := (h_step_45126.2.2.2 _ (c1 _ hb)).2.2
    obtain ⟨N2, aux_sym_6544⟩ := (h_step_45126.2.2.2 _ hi).2.2
    rw [c2 _ hb] at n1
    exact Or.inr ⟨_, Finset.mem_image_of_mem _ hb, exists_of_complex_lem_39 (aux_sym_1422.J.aux_lem_25185 _ _ _ n1) aux_sym_6544⟩
  · rw [← pow_mul, pow_succ' (ex n)]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (aux_lem_4512 aux_sym_5952.le aux_sym_5952))

end AuxNs3786
