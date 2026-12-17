module
public import Proofs.NumberField.NumberFieldMod17
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehler12
public import Proofs.Finset.FinsetSumProdEq
public import Proofs.MvPolynomial.MvpolyPolyMatrix117
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_388.AuxNs3439

open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V.aux_sym_7037
open scoped IntermediateField.algebraAdjoinAdjoin

namespace AuxNs1176

theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e') (he : aux_sym_6190 e t) :
    aux_sym_6190 e' t :=
  let ⟨H, hH, hb, hz⟩ := he
  ⟨H, hH, AuxNs3435.aux_sym_6714 h hb, hz⟩

theorem aux_sym_6400 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) {u : K} (hu : u ∈ z.A) :
    z.val u = z.φ ⟨u, hu⟩ := by
  simp [aux_sym_5167.V.AuxStruct13.val, hu]

theorem aux_sym_10227 {K F ι : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) {u : ι → K} (hu : ∀ i, u i ∈ z.A)
    (c : MvPolynomial ι ℤ) : aeval u c ∈ z.A ∧ z.val (aeval u c) = aeval (fun i => z.val (u i)) c := by
  let u' : ι → z.A := fun i => ⟨u i, hu i⟩
  have h1 : aeval u c = ((aeval u' c : z.A) : K) := (comp_aeval_apply (f := u') z.A.subtype.toIntAlgHom c).symm
  have hm : aeval u c ∈ z.A := h1 ▸ (aeval u' c).2
  refine ⟨hm, ?_⟩
  rw [aux_sym_6400 z hm]
  have h2 : (⟨aeval u c, hm⟩ : z.A) = aeval u' c := Subtype.ext h1
  have h3 : z.φ (aeval u' c) = aeval (fun i => z.φ.toIntAlgHom (u' i)) c := comp_aeval_apply (f := u') z.φ.toIntAlgHom c
  rw [h2, h3]
  exact congrArg (fun v => aeval v c) (funext fun i => (aux_sym_6400 z (hu i)).symm)

theorem aux_lem_585 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) {u v : K} (hu : u ∈ z.A) (aux_sym_6589 : v ∈ z.A) :
    z.val (u * v) = z.val u * z.val v := by
  rw [aux_sym_6400 z (z.A.mul_mem hu aux_sym_6589), aux_sym_6400 z hu, aux_sym_6400 z aux_sym_6589, ← map_mul]
  rfl

theorem aux_lem_253 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) {u : K} (hu : u ∈ z.A)
    (hi : u⁻¹ ∈ z.A) (h0 : u ≠ 0) : z.val u ≠ 0 := by
  intro h
  have h1 := aux_lem_585 z hu hi
  rw [mul_inv_cancel₀ h0, aux_sym_6400 z z.A.one_mem, h, zero_mul] at h1
  exact one_ne_zero ((map_one z.φ).symm.trans h1)

theorem aux_sym_290 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) : z.val 0 = 0 := by
  rw [aux_sym_6400 z z.A.zero_mem]
  exact map_zero z.φ

theorem aeval_eval_of_mvpoly_lem_8 {σ K : Type} [CommRing K] (y : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

theorem aeval_ne_zero_lem_28 {σ K : Type} [Field K] [CharZero K] {y : σ → K} (hy : AlgebraicIndependent ℚ y)
    {p : MvPolynomial σ ℤ} (hp : p ≠ 0) : aeval y p ≠ 0 := by
  intro h
  apply hp
  have h' : aeval y (map (algebraMap ℤ ℚ) p) = aeval y (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  have h'' : map (algebraMap ℤ ℚ) p = map (algebraMap ℤ ℚ) (0 : MvPolynomial σ ℤ) := by
    rw [hy h', map_zero]
  exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) h''

theorem aux_sym_282 {G : ℕ → ℕ} (aux_sym_8186 : AuxNs32.AuxNs263 G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : auxDef_4018 g P T) (hn : P.n + 1 ≤ G g) (hg : g ≤ G g) {r : Fin P.n → P.K}
    (hr : AlgebraicIndependent ℚ r) (hrs : ∀ i, aux_sym_9536 (G g) (P.x ∘ T) (r i)) (b : Fin (P.M + 1)) :
    ∃ H : MvPolynomial (Option (Fin P.n)) ℤ, H ≠ 0 ∧ aux_sym_388 (G (G g)) H ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x b) r) H = 0 := by
  let E : AuxNs1828 := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have aux_sym_9871 : E.AuxStruct302 (G g) (fun o : Option (Fin P.n) => o.elim (P.x b) r) := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ G g
      simp only [Fintype.card_fin]
      omega
    · simp only [Fintype.card_option, Fintype.card_fin]
      exact hn
    · rintro (_ | i)
      · exact aux_lem_7501 hg (hP.2.2.1 b)
      · exact hrs i
  have h_step_32633 : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin P.n) => o.elim (P.x b) r) := by
    intro h
    have ht := (hr.option_iff_transcendental (P.x b)).1 h
    rw [← IntermediateField.transcendental_adjoin_iff] at ht
    exact ht ((aux_lem_18668 P r hr).isAlgebraic (P.x b))
  exact aux_sym_8186.2.2.1 E (G g) _ _ aux_sym_9871 h_step_32633

end AuxNs1176

open AuxNs1176 in
theorem aux_lem_1539 : AuxNs1176 := by
  classical
  intro G G' hL aux_sym_8186 point root g P T f hP hind hq
  have hG : aux_sym_8606 G := hL.1
  have aux_sym_10764 : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => hG.aux_sym_3857 h le_rfl
  have hr1 : 0 < P.r := by
    obtain ⟨j, _⟩ := P.proper
    exact j.pos
  have h_step_40366 : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have h_step_47354 : g < G^[1] g := hG.aux_sym_117 g
  have hn1 : P.n + 1 ≤ G^[1] g := by have := hP.1; omega
  have hM1 : P.M + 1 ≤ G^[1] g := by have := hP.1; omega
  have hg2 : g + P.n * g ≤ G^[2] g := by
    have := hG.aux_sym_351 (i := 1) hn1 h_step_47354.le
    calc g + P.n * g = (P.n + 1) * g := by ring
      _ ≤ _ := this
  choose a b ha hb aux_sym_989 hab using hq
  obtain ⟨p, hp⟩ : ∃ p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ,
      ∀ i, p i = a i * ∏ j ∈ Finset.univ.erase i, b j := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : P.K, q = (∏ j, aeval P.x (b j)) / f 0 := ⟨_, rfl⟩
  have h_step_6366 : ∀ i, q * f i = aeval P.x (p i) := by
    intro i
    rw [hp, hq, map_mul, map_prod, ← hab i,
      ← Finset.mul_prod_erase Finset.univ (fun j => aeval P.x (b j)) (Finset.mem_univ i)]
    ring
  have hpb : ∀ i, aux_sym_388 (G^[2] g) (p i) := by
    intro i
    rw [hp]
    have h1 := AuxNs3435.aux_lem_8754 (ha i) (AuxNs3435.prod_of_mvpoly_lem_2 (Finset.univ.erase i) b fun j _ => hb j)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h1
    exact AuxNs3435.aux_sym_6714 hg2 h1
  refine ⟨p, q, fun i => ⟨AuxNs3435.aux_sym_6714 (hL.le (i := 2) le_rfl (by norm_num)) (hpb i), h_step_6366 i⟩, ?_⟩
  set r : Fin P.n → P.K := fun i => f i.succ / f 0 with hr
  let E : AuxNs1828 := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hx : ∀ l, aux_sym_9536 g (P.x ∘ T) (P.x l) := hP.2.2.1
  have hxm : ∀ {e}, g ≤ e → ∀ l, aux_sym_9536 e (P.x ∘ T) (P.x l) := fun he l => aux_lem_7501 he (hx l)
  have hrs : ∀ i, aux_sym_9536 (G g) (P.x ∘ T) (r i) := fun i =>
    (aux_sym_8186.2.1 E g (Fin (P.M + 1))).1 P.x (r i) hx ⟨a i.succ, b i.succ, ha _, hb _, aux_sym_989 _, hab _⟩
  choose H h_step_8519 h_step_53716 h_step_21811 using fun l => aux_sym_282 aux_sym_8186 hP hn1 h_step_47354.le hind hrs l
  obtain ⟨R, hR⟩ : ∃ R : Fin (P.M + 1) → Polynomial (MvPolynomial (Fin P.n) ℤ),
      ∀ l, R l = optionEquivLeft ℤ (Fin P.n) (H l) := ⟨_, fun _ => rfl⟩
  have h_step_12408 : ∀ l, R l ≠ 0 := fun l => by
    rw [hR]
    exact (map_ne_zero_iff _ (optionEquivLeft ℤ (Fin P.n)).injective).2 (h_step_8519 l)
  have hRb : ∀ l, AuxNs4315 (G^[2] g) (R l) := fun l => by
    rw [hR]
    exact AuxNs3435.of_mvpoly_option_lem_19 (h_step_53716 l)
  have h_step_36781 : ∀ l, aeval r (R l).leadingCoeff ≠ 0 := fun l =>
    aeval_ne_zero_lem_28 hind (Polynomial.leadingCoeff_ne_zero.2 (h_step_12408 l))
  have aux_sym_8683 : ∀ {ι : Type} (w : ι → P.K) (v : P.K), (∀ l, aux_sym_9536 (G^[2] g) (P.x ∘ T) (w l)) →
      AuxNs6360 (G^[2] g) w v → aux_sym_9536 (G^[3] g) (P.x ∘ T) v := fun w v hw aux_sym_6589 =>
    (aux_sym_8186.2.1 E (G^[2] g) _).1 w v hw aux_sym_6589
  have hinv : ∀ {ι : Type} (w : ι → P.K) (c : MvPolynomial ι ℤ), aux_sym_388 (G^[2] g) c →
      (∀ l, aux_sym_9536 (G^[2] g) (P.x ∘ T) (w l)) → aux_sym_9536 (G^[3] g) (P.x ∘ T) (aeval w c)⁻¹ := by
    intro ι w c hc hw
    have h1 : aux_sym_388 (G^[2] g) (C 1 : MvPolynomial ι ℤ) := AuxNs3435.mvpoly_lem_66 (by simpa using Nat.one_le_two_pow)
    by_cases h0 : aeval w c = 0
    · rw [h0, inv_zero]
      exact aux_sym_8683 w 0 hw ⟨0, C 1, AuxNs3435.mvpoly_lem_83 _, h1, by simp, by simp⟩
    · exact aux_sym_8683 w _ hw ⟨C 1, c, h1, hc, h0, by simp [h0]⟩
  let 𝒢 : Finset P.K := Finset.univ.image r ∪
    insert (aeval P.x (p 0))⁻¹ (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)
  have h_step_44751 : Field.AuxNs1384 (G^[3] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have c1 : (Finset.univ.image r).card ≤ P.n := Finset.card_image_le.trans (by simp)
      have c2 : (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹).card ≤ P.M + 1 :=
        Finset.card_image_le.trans (by simp)
      have aux_sym_10146 := Finset.card_union_le (Finset.univ.image r)
        (insert (aeval P.x (p 0))⁻¹ (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹))
      have aux_sym_10046 := Finset.card_insert_le (aeval P.x (p 0))⁻¹
        (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)
      have h1 : P.n + 1 + (P.M + 1) ≤ G^[2] g := hG.aux_sym_266 (i := 1) hn1 hM1
      have h2 := aux_sym_10764 (show 2 ≤ 3 by norm_num)
      change (Finset.univ.image r ∪ insert (aeval P.x (p 0))⁻¹
        (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)).card ≤ G^[3] g
      omega
    · intro v aux_sym_6589
      simp only [𝒢, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at aux_sym_6589
      rcases aux_sym_6589 with ⟨i, rfl⟩ | rfl | ⟨l, rfl⟩
      · exact aux_lem_7501 (aux_sym_10764 (by norm_num : 1 ≤ 3)) (hrs i)
      · exact hinv P.x (p 0) (hpb 0) (hxm (aux_sym_10764 (by norm_num : 0 ≤ 2)))
      · exact hinv r _ ((hRb l).2 _) fun i => aux_lem_7501 (aux_sym_10764 (by norm_num : 1 ≤ 2)) (hrs i)
  have aux_sym_9871 : E.AuxStruct302 (G^[3] g) P.x := by
    refine ⟨?_, ?_, hxm (aux_sym_10764 (by norm_num : 0 ≤ 3))⟩
    · change Fintype.card (Fin P.n) ≤ _
      have := aux_sym_10764 (show 1 ≤ 3 by norm_num)
      rw [Fintype.card_fin]
      omega
    · have := aux_sym_10764 (show 1 ≤ 3 by norm_num)
      rw [Fintype.card_fin]
      omega
  obtain ⟨h, h_step_28942, aux_sym_8602, aux_sym_2202⟩ := point E (G^[3] g) (Fin (P.M + 1)) P.x 𝒢 aux_sym_9871 P.intermediate_field_fld_3 h_step_44751
  obtain ⟨N, aux_sym_6804, h_step_16038, h_step_55697⟩ := aux_sym_8186.2.2.2.2.2.2.2.2.1 E (G (G^[3] g)) (Fin (P.M + 1)) P.x T h rfl
    (hxm (aux_sym_10764 (by norm_num : 0 ≤ 4))) h_step_28942 aux_sym_8602
  intro F _ _ y hy
  by_cases hyh : aeval y h = 0
  · left
    exact ⟨N, aux_sym_6804, AuxNs3435.aux_sym_6714 (hL.le (i := 5) le_rfl (by norm_num)) h_step_16038, h_step_55697 F y hy hyh⟩
  right
  obtain ⟨z, h_step_50332, hzx⟩ := aux_sym_2202 F y hy hyh
  have hxA : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
  have h_step_11615 : ∀ i, r i ∈ z.A := fun i =>
    h_step_50332 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
  have h_step_47421 : ∀ j, aeval P.x (p j) ∈ z.A ∧ z.val (aeval P.x (p j)) = aeval y (p j) := by
    intro j
    obtain ⟨h1, h2⟩ := aux_sym_10227 z hxA (p j)
    exact ⟨h1, h2.trans (congrArg (fun v => aeval v (p j)) (funext fun l => (hzx l).2))⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin P.n → F, w = fun i => z.val (r i) := ⟨_, rfl⟩
  have hwq : ∀ i, w i = aeval y (p i.succ) / aeval y (p 0) := by
    intro i
    have aux_sym_706 : f 0 ≠ 0 := fun h0 => hind.ne_zero i (by simp [hr, h0])
    have hp0 : aeval P.x (p 0) ≠ 0 := by
      rw [← h_step_6366, hq, div_mul_cancel₀ _ aux_sym_706]
      exact Finset.prod_ne_zero_iff.2 fun j _ => aux_sym_989 j
    have h_step_6673 : (aeval P.x (p 0))⁻¹ ∈ z.A :=
      h_step_50332 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have hy0 : aeval y (p 0) ≠ 0 := by
      rw [← (h_step_47421 0).2]
      exact aux_lem_253 z (h_step_47421 0).1 h_step_6673 hp0
    have hrel : r i * aeval P.x (p 0) = aeval P.x (p i.succ) := by
      rw [← h_step_6366, ← h_step_6366, hr]
      field_simp
    have h1 := aux_lem_585 z (h_step_11615 i) (h_step_47421 0).1
    rw [hrel, (h_step_47421 0).2, (h_step_47421 i.succ).2] at h1
    rw [hw]
    exact eq_div_of_mul_eq hy0 h1.symm
  set L := logHeight fun j => aeval y (p j) with h_step_47527
  have h_step_16362 : ∀ i, ht (w i) ≤ L / finrank ℚ F := by
    intro i
    rw [ht, hwq i, logHeight₁_div_eq_logHeight]
    gcongr
    have h1 : (![aeval y (p i.succ), aeval y (p 0)] : Fin 2 → F) = (fun j => aeval y (p j)) ∘ ![i.succ, 0] := by
      funext k
      fin_cases k <;> rfl
    rw [h1]
    exact logHeight_comp_le _ _
  have aux_sym_5102 : ∀ l, ht (y l) ≤ G (G^[2] g) * (1 + ∑ i, ht (w i)) := by
    intro l
    have h_step_54585 := aux_sym_10227 z h_step_11615 (R l).leadingCoeff
    have hci : (aeval r (R l).leadingCoeff)⁻¹ ∈ z.A :=
      h_step_50332 _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ l))))
    have h_step_19795 : aeval w ((R l).coeff (R l).natDegree) ≠ 0 := by
      rw [hw, ← Polynomial.leadingCoeff, ← h_step_54585.2]
      exact aux_lem_253 z h_step_54585.1 hci (h_step_36781 l)
    have hu : ∀ o : Option (Fin P.n), o.elim (P.x l) r ∈ z.A := by
      rintro (_ | i)
      · exact hxA l
      · exact h_step_11615 i
    have h0 : z.val (aeval (fun o : Option (Fin P.n) => o.elim (P.x l) r) (H l)) =
        aeval (fun o : Option (Fin P.n) => z.val (o.elim (P.x l) r)) (H l) := (aux_sym_10227 z hu (H l)).2
    rw [h_step_21811 l, aux_sym_290] at h0
    have h_step_55675 : (fun o : Option (Fin P.n) => o.elim (y l) w) = fun o => z.val (o.elim (P.x l) r) := by
      funext o
      cases o <;> simp [(hzx l).2, hw]
    have heval : (R l).eval₂ (aeval w).toRingHom (y l) = 0 := by
      rw [hR, aeval_eval_of_mvpoly_lem_8, h_step_55675, ← h0]
    exact root (G^[2] g) F (Fin P.n) w (y l) (R l) (hRb l) ⟨_, h_step_19795⟩ heval
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h_step_14704 : 0 ≤ L := logHeight_nonneg _
  have h_step_40667 : ∀ l, logHeight₁ (y l) ≤ (((P.n + 1) * G (G^[2] g) : ℕ) : ℝ) * (finrank ℚ F + L) := by
    intro l
    have h1 : ∑ i, ht (w i) ≤ P.n * (L / finrank ℚ F) := by
      calc ∑ i, ht (w i) ≤ ∑ _i : Fin P.n, L / finrank ℚ F := Finset.sum_le_sum fun i _ => h_step_16362 i
        _ = P.n * (L / finrank ℚ F) := by simp
    have h2 : ht (y l) ≤ G (G^[2] g) * (1 + P.n * (L / finrank ℚ F)) := (aux_sym_5102 l).trans (by gcongr)
    have aux_sym_4173 : logHeight₁ (y l) = finrank ℚ F * ht (y l) := by
      rw [ht]
      field_simp
    have aux_sym_9176 : (0 : ℝ) ≤ G (G^[2] g) := Nat.cast_nonneg _
    have aux_sym_1930 : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
    rw [aux_sym_4173]
    calc (finrank ℚ F : ℝ) * ht (y l) ≤ finrank ℚ F * (G (G^[2] g) * (1 + P.n * (L / finrank ℚ F))) := by
          gcongr
      _ = G (G^[2] g) * (finrank ℚ F + P.n * L) := by
          field_simp
      _ ≤ _ := by
          push_cast
          nlinarith [mul_nonneg (mul_nonneg aux_sym_9176 aux_sym_1930) hd.le, mul_nonneg aux_sym_9176 h_step_14704]
  have h_step_34892 : (P.M + 1) * ((P.n + 1) * G (G^[2] g)) ≤ G' g := by
    have e1 : (P.n + 1) * G (G^[2] g) ≤ G^[4] g := hG.aux_sym_351 (i := 3) (hn1.trans (aux_sym_10764 (by norm_num))) le_rfl
    exact hL.le (hG.aux_sym_351 (i := 4) (hM1.trans (aux_sym_10764 (by norm_num))) e1) (by norm_num)
  calc logHeight y ≤ ∑ l, logHeight₁ (y l) := sum_le_lem_110 y
    _ ≤ ∑ _l : Fin (P.M + 1), (((P.n + 1) * G (G^[2] g) : ℕ) : ℝ) * (finrank ℚ F + L) :=
        Finset.sum_le_sum fun l _ => h_step_40667 l
    _ = (((P.M + 1) * ((P.n + 1) * G (G^[2] g)) : ℕ) : ℝ) * (finrank ℚ F + L) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ G' g * (finrank ℚ F + L) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_34892) (by positivity)

end aux_sym_5167.V.aux_sym_388.AuxNs3439
