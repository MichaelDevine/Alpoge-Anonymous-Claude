module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal25
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq37
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace40
public import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs4247

theorem eq_of_number_field_place_lem_18 {F n ι' : Type} [Field F] [NumberField F] (e : ℕ) (x : n → F) (t : ι' → F) {c : F}
    (hc : c ≠ 0) (V : Finset (FinitePlace F)) :
    sumDef_4 e (c • x) (fun i => c ^ e * t i) V = sumDef_4 e x t V := by
  have key : ∀ a : AbsoluteValue F ℝ, a c ≠ 0 → Real.log ((⨆ l, a ((c • x) l)) ^ e / ⨆ i, a (c ^ e * t i)) =
      Real.log ((⨆ l, a (x l)) ^ e / ⨆ i, a (t i)) := by
    intro a ha
    have h1 : (⨆ l, a ((c • x) l)) = a c * ⨆ l, a (x l) := by
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp [map_mul]
    have h2 : (⨆ i, a (c ^ e * t i)) = a c ^ e * ⨆ i, a (t i) := by
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp [map_mul, map_pow]
    rw [h1, h2, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ ha)]
  unfold sumDef_4
  congr 1
  · exact Finset.sum_congr rfl fun v _ => congrArg (fun s => (v.mult : ℝ) * s) (key v.1 (v.1.pos hc).ne')
  · exact Finset.sum_congr rfl fun w _ => key w.1 (w.1.pos hc).ne'

theorem eq_zero_of_number_field_lem_15 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : AuxNs3590 ρ) (hΛ : ∀ b, ω.Λ b = ∅) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    ω.aux_sym_2182 z = 0 := by
  unfold AuxNs3590.aux_sym_2182
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  rw [finsum_eq_if, if_neg]
  intro aux_sym_6589
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun l => v.valuation F (z l)) Finset.univ_nonempty
  obtain ⟨j, hj⟩ := aux_sym_6589 o (hΛ o)
  exact absurd (ho j (Finset.mem_univ j)) (not_le.2 hj)

theorem aeval_of_mvpoly_lem_11 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : τ → A)
    (q : MvPolynomial τ ℤ) : φ (aeval v q) = aeval (fun i => φ (v i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aux_sym_10227 {K F τ : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) (t : τ → K) (ht : ∀ i, t i ∈ z.A)
    (q : MvPolynomial τ ℤ) : z.val (aeval t q) = aeval (fun i => z.val (t i)) q := by
  set t' : τ → z.A := fun i => ⟨t i, ht i⟩
  have e : ((aeval t' q : z.A) : K) = aeval t q := by
    rw [show ((aeval t' q : z.A) : K) = z.A.subtype (aeval t' q) from rfl, aeval_of_mvpoly_lem_11]
    rfl
  have hmem : aeval t q ∈ z.A := e ▸ (aeval t' q).2
  rw [aux_sym_5167.V.AuxStruct13.val, dif_pos hmem]
  have h1 : (⟨aeval t q, hmem⟩ : z.A) = aeval t' q := Subtype.ext e.symm
  rw [h1, aeval_of_mvpoly_lem_11]
  exact congrArg (fun v => aeval v q) (funext fun i => by rw [aux_sym_5167.V.AuxStruct13.val, dif_pos (ht i)])

theorem aux_le_lem_7490 {G G' G'' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (hJ' : AuxNs156 1 G' G'') {g m d : ℕ} (hgm : g ≤ m)
    (hm : G^[50] m ≤ G' g) : g ≤ G^[4] m ∧ G (G^[4] m) ≤ G'' g ∧
      G (G^[4] m) * G^[4] m * G^[30] (m + d) + G (G^[4] m + d) ≤ G'' (g + d) := by
  have hG := aux_sym_5952.1
  have hG' := hJ'.1
  obtain ⟨hlt, -, -, h_step_25556, hsum, -⟩ := aux_lem_6251 G hG
  obtain ⟨hlt', -, -, h_step_23235, hsum', -, -, -, h_step_47368, -⟩ := aux_lem_6251 G' hG'
  have hGG' : ∀ x, G x ≤ G' x := fun x => (hG.aux_sym_5424 x).trans (aux_sym_5952.2 x)
  have h_step_28784 : ∀ x, G' x ≤ G'' x := fun x => (hG'.aux_sym_5424 x).trans (hJ'.2 x)
  have aux_sym_6565 : ∀ n y, G^[n] y ≤ G'^[n] y := by
    intro n
    induction n with
    | zero => intro y; exact le_rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hGG' _).trans (hG'.1 (ih y))
  have h5 : G (G^[4] m) = G^[5] m := (Function.iterate_succ_apply' G 4 m).symm
  set M := m + d with hM
  have hmM : m ≤ M := Nat.le_add_right m d
  have h_step_53173 : d ≤ G^[30] M := (Nat.le_add_left d m).trans (h_step_25556 0 30 M M (by norm_num) le_rfl)
  have u1 : G (G^[4] m) ≤ G^[30] M := h5 ▸ h_step_25556 5 30 m M (by norm_num) hmM
  have aux_sym_8753 : G^[4] m ≤ G^[30] M := h_step_25556 4 30 m M (by norm_num) hmM
  have aux_sym_10939 : G^[30] M ≤ G^[31] M := h_step_25556 30 31 M M (by norm_num) le_rfl
  have p1 := (hsum 30 M _ _ u1 aux_sym_8753).2.1
  have p2 := (hsum 31 M _ _ p1 aux_sym_10939).2.1
  have s1 := (hsum 30 M _ _ aux_sym_8753 h_step_53173).1
  have s2 := (hsum 31 M _ _ s1 s1).2.2.2.2.2
  have p2' : G (G^[4] m) * G^[4] m * G^[30] M ≤ G^[32] M := p2
  have tot : G (G^[4] m) * G^[4] m * G^[30] M + G (G^[4] m + d) ≤ G^[33] M := (hsum 32 M _ _ p2' s2).1
  have h_step_44385 : m ≤ G' g := (h_step_25556 0 50 m m (by norm_num) le_rfl).trans hm
  have h_step_54427 : M ≤ G'^[2] (g + d) :=
    (hsum' 1 (g + d) m d (h_step_44385.trans (hG'.1 (Nat.le_add_right g d)))
      ((Nat.le_add_left d g).trans (hlt' _).le)).1
  have hy : ∀ y, G'^[35] y ≤ G'' y := fun y =>
    ((h_step_23235 35 99 y y (by norm_num) le_rfl).trans (by simpa using h_step_47368 1 (by norm_num) y)).trans (hJ'.2 y)
  have h_step_40784 : G^[4] m ≤ G^[50] m := h_step_25556 4 50 m m (by norm_num) le_rfl
  refine ⟨hgm.trans (h_step_25556 0 4 m m (by norm_num) le_rfl), ?_, ?_⟩
  · rw [h5]
    exact ((h_step_25556 5 50 m m (by norm_num) le_rfl).trans hm).trans (h_step_28784 g)
  · refine tot.trans ((aux_sym_6565 33 M).trans (((h_step_23235 33 33 M _ le_rfl h_step_54427).trans ?_).trans (hy (g + d))))
    rw [← Function.iterate_add_apply]

theorem aux_lem_24726 {S : AuxNs1802} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.AuxNs3915 g θ) : S.AuxNs3915 g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, h_step_34433, h_step_41775⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, h_step_34433.mono h, h_step_41775⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

theorem mvpoly_lem_226 {g : ℕ} {σ : Type} (i : σ) (hg : 1 ≤ g) : aux_sym_388 g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [support_X]; simp [Nat.one_le_two_pow]⟩

theorem aux_sym_413 {g : ℕ} {σ : Type} : aux_sym_388 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

theorem aeval_of_mvpoly_lem_96 {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    aeval y (AuxNs4389.aux_sym_9076 θ q) = aeval (fun o => o.elim (algebraMap k L θ) y) q := by
  rw [AuxNs4389.aux_sym_9076]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem eq_of_mvpoly_ring_hom_lem_60 {k k' : Type} [Field k] [Field k'] (f : k →+* k') {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    map f (AuxNs4389.aux_sym_9076 θ q) = AuxNs4389.aux_sym_9076 (f θ) q := by
  rw [AuxNs4389.aux_sym_9076, AuxNs4389.aux_sym_9076]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem finrank_ideal_le_of_number_field_lem_14 {G G' G'' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (hJ' : AuxNs156 1 G' G'') (hT : AuxNs210 G)
    (h_step_10666 : numberFieldDerivationMvpolyDef_2) (h_step_52494 : AuxNs2489 G G') (h_step_39906 : AuxNs3112 G) (h_step_21301 : intermediateFieldFinsetDef_2 G)
    (h_step_33947 : derivationAlgHomFinsetDef_2 G) (h_step_32104 : numberFieldPlaceDerivationDef_2 G) (hDE : mvpolyAevalDef_94 G) (h_step_42658 : numberFieldPlaceMvpolyDef_8 G) (S : AuxNs1802)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {g : ℕ} {θ : S.k} (hS : S.AuxNs3915 g θ) (K : Type) [Field K] [Algebra S.k K]
    (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.intermediateFieldMvpolyAevalDef o₁ ζ) {ι' : Type} [Fintype ι']
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} {e : ℕ} (hσ : ∀ i, (σ i).IsHomogeneous e)
    (hcard : Fintype.card ι' ≤ g) (h_step_34880 : ∀ i, AuxNs302 g θ (σ i)) (F : Type) [Field F] [NumberField F]
    [Algebra S.k F] [Algebra F S.E] [IsScalarTower S.k F S.E] {o : Fin (S.r + 1)} (x : Fin (S.r + 1) → F)
    (hx : S.ω.auxDef_5983 o x) (h_step_38859 : ∃ i, aeval x (σ i) ≠ 0) (V : Finset (FinitePlace F)) :
    sumDef_4 e x (fun i => aeval x (σ i)) V ≤ (1 / (g + 1) : ℝ) * logHeight x +
      G'' g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
        auxDef_4561 G'' g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : aux_sym_8606 G := aux_sym_5952.1
  obtain ⟨hlt, -, -, h_step_25556, hsum, -⟩ := aux_lem_6251 G hG
  set h_step_15380 : Fin (S.r + 1) → S.E := fun l => algebraMap F S.E (x l) with h_step_46963
  have h_step_12412 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, aeval h_step_15380 p = algebraMap F S.E (aeval x p) := fun p => by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have h_step_17709 : S.ω.auxDef_5983 o h_step_15380 := ⟨hx.1, by simp [h_step_15380, hx.2.1], fun i => by rw [h_step_12412, hx.2.2 i, map_zero]⟩
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, h_step_44385, hξ, -, hbasis, h_step_18957, hspec, h_step_7366⟩ :=
    AuxNs5908.aux_lem_15065 hG h_step_52494 S hS
      (σ := (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1)) S.k)) (fun i => Empty.elim i) h_step_17709
      (fun i => Empty.elim i) le_rfl
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨aux_sym_1448, h_step_48667⟩ : ∃ aux_sym_1448 : S.G.AuxStruct13 Ω, aux_sym_1448.AuxNs346 ξ :=
    AuxNs3590.AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have h_step_50624 : S.AuxNs3915 m θ := aux_lem_24726 hgm hS
  obtain ⟨C, ⟨Γ⟩⟩ := h_step_21301 S m θ h_step_50624 Ω aux_sym_1448 o ξ T ⟨hξ, h_step_48667, hbasis.1, h_step_18957⟩ hbasis
  obtain ⟨γ, _, k', K', _, _, _, _, _, f, c, j₀, aux_sym_444, φ, Φ, U, T', aux_sym_6973, aux_sym_1391, h_step_31833, h_step_16012, h_step_32676, h_step_5237, hcases⟩ :=
    AuxNs5895 hG hT h_step_10666 S hΛ (aux_lem_24726 (hlt m).le h_step_50624) K o₁ ζ hgen Γ
  set g₁ := G^[3] (G m) with hg₁
  have h_step_11580 : g₁ = G^[4] m := (Function.iterate_succ_apply G 3 m).symm
  obtain ⟨h_step_34859, h_step_35149, hchain⟩ := aux_le_lem_7490 aux_sym_5952 hJ' hgm (d := finrank ℚ F) h_step_44385
  rw [← h_step_11580] at h_step_34859 h_step_35149 hchain
  have hm1 : 1 ≤ G m := (Nat.zero_le m).trans_lt (hlt m)
  have h_step_15463 : G m ≤ g₁ := by rw [h_step_11580]; exact h_step_25556 1 4 m m (by norm_num) le_rfl
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ with h_step_33335
  set aux_sym_10451 : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) x with h_step_13999
  set h_step_12131 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) h_step_15380 with h_step_7195
  have h_step_11431 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval h_step_12131 h = algebraMap F S.E (aeval aux_sym_10451 h) := by
    intro h
    rw [aeval_of_mvpoly_lem_11]
    refine congrArg (fun v => aeval v h) (funext fun i => ?_)
    cases i with
    | none => exact IsScalarTower.algebraMap_apply S.k F S.E θ
    | some l => rfl
  have hWx : AuxNs2546 S.E W h_step_12131 := by
    have h := AuxNs5908.alg_hom_option_lem (algebraMap S.k S.E θ) hspec
    have e : W = fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.E Ω (algebraMap S.k S.E θ)) ξ := by
      funext i
      cases i with
      | none => exact IsScalarTower.algebraMap_apply S.k S.E Ω θ
      | some l => rfl
    rw [e]
    exact h
  have h_step_44253 : AuxNs3351 W aux_sym_10451 := by
    intro h h0
    have h1 := hWx (map (algebraMap ℤ S.E) h) (by rw [aeval_map_algebraMap]; exact h0)
    rw [aeval_map_algebraMap, h_step_11431] at h1
    exact (map_eq_zero_iff _ (algebraMap F S.E).injective).1 h1
  have h_step_46339 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aux_sym_388 (G^[50] m) h → aeval W h ≠ 0 →
      aeval aux_sym_10451 h ≠ 0 := fun h hb hW h0 => h_step_7366 h hb hW (by rw [h_step_11431, h0, map_zero])
  set w : γ ⊕ Fin (S.r + 1) → K' := Sum.elim (fun j => algebraMap k' K' (c j)) aux_sym_444 with h_step_21501
  have hquot : ∀ q, ∃ a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aux_sym_388 (G m) a ∧ aux_sym_388 (G m) b ∧
      aeval W b ≠ 0 ∧ aeval W b * φ (w q) = aeval W a := by
    rintro (j | l)
    · rcases hcases j with h | ⟨i, h⟩ | ⟨i, b, h⟩
      · exact ⟨X none, 1, mvpoly_lem_226 _ hm1, aux_sym_413, by simp, by simp [w, h, W]⟩
      · rw [show φ (w (Sum.inl j)) = _ from h]
        exact Γ.quot i
      · rw [show φ (w (Sum.inl j)) = _ from h]
        exact (Γ.fld_125 i b).2
    · exact ⟨X (some l), 1, mvpoly_lem_226 _ hm1, aux_sym_413, by simp, by simp [w, h_step_31833, W]⟩
  choose aux_sym_4055 aux_sym_5581 hqa hqb h_step_4304 h_step_29398 using hquot
  set aux_sym_5996 : γ ⊕ Fin (S.r + 1) → F := fun q => aeval aux_sym_10451 (aux_sym_4055 q) / aeval aux_sym_10451 (aux_sym_5581 q) with h_step_51893
  have h_step_41297 : ∀ q, aeval aux_sym_10451 (aux_sym_5581 q) ≠ 0 := fun q =>
    h_step_46339 _ ((hqb q).mono (h_step_25556 1 50 m m (by norm_num) le_rfl)) (h_step_4304 q)
  have hcons : ∀ q (t : MvPolynomial (Option (Fin (S.r + 1))) ℤ), φ (w q) = aeval W t → aux_sym_5996 q = aeval aux_sym_10451 t := by
    intro q t ht
    have h0 := h_step_44253 (aux_sym_5581 q * t - aux_sym_4055 q) (by rw [map_sub, map_mul, ← ht, h_step_29398, sub_self])
    rw [map_sub, map_mul, sub_eq_zero] at h0
    show aeval aux_sym_10451 (aux_sym_4055 q) / aeval aux_sym_10451 (aux_sym_5581 q) = aeval aux_sym_10451 t
    rw [← h0, mul_div_cancel_left₀ _ (h_step_41297 q)]
  have h_step_39170 : AuxNs70 fun i => map f (S.ρ i) := fun i => by
    obtain ⟨e', aux_sym_7719⟩ := S.homogeneous i
    exact ⟨e', aux_sym_7719.map f⟩
  have h_step_46660 : ∀ b, (S.ω.aux_sym_125 f).Λ b = ∅ := hΛ
  have h_step_10068 : Fintype.card γ + S.r + 1 ≤ g₁ := by
    have := aux_sym_6973.2.1
    omega
  let E' : AuxNs1828 := { K := K', τ := U ⊕ T', y := finsetDef_443 c U aux_sym_444 T', indep := aux_sym_6973.2.2.2.2.1 }
  have aux_sym_10797 : E'.AuxStruct302 (G g₁) w := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (U ⊕ T') ≤ G g₁
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      have h1 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
      have h2 : T'.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T'
      have := hlt g₁
      omega
    · rw [Fintype.card_sum, Fintype.card_fin]
      have := hlt g₁
      omega
    · rintro (j | l)
      · exact (h_step_32676 j).mono (hlt g₁).le
      · exact (aux_sym_6973.2.2.2.2.2.2 l).1.mono (hlt g₁).le
  obtain ⟨h, h_step_28942, h_step_21191, hz⟩ := hDE E' (G g₁) (γ ⊕ Fin (S.r + 1)) w aux_sym_10797 h_step_5237
  have hφw : aeval (fun q => φ (w q)) h ≠ 0 := by
    rw [← aeval_of_mvpoly_lem_11 φ w h]
    exact (map_ne_zero φ).2 h_step_21191
  have hM : G (G m + G (G g₁) + Fintype.card (γ ⊕ Fin (S.r + 1))) ≤ G^[50] m := by
    have aux_sym_8197 : G (G g₁) = G^[6] m := by rw [h_step_11580]; simp only [Function.iterate_succ_apply']
    have a1 : G m ≤ G^[6] m := h_step_25556 1 6 m m (by norm_num) le_rfl
    have a3 : Fintype.card (γ ⊕ Fin (S.r + 1)) ≤ G^[7] m := by
      rw [Fintype.card_sum, Fintype.card_fin]
      exact (show Fintype.card γ + (S.r + 1) ≤ G^[4] m by rw [← h_step_11580]; omega).trans
        (h_step_25556 4 7 m m (by norm_num) le_rfl)
    have aux_sym_8407 := (hsum 6 m _ _ a1 (aux_sym_8197 ▸ le_rfl : G (G g₁) ≤ G^[6] m)).1
    have aux_sym_6691 := (hsum 7 m _ _ aux_sym_8407 a3).1
    exact (hsum 8 m _ _ aux_sym_6691 aux_sym_6691).2.2.2.2.2.trans (h_step_25556 9 50 m m (by norm_num) le_rfl)
  have h_step_31656 : aeval aux_sym_5996 h ≠ 0 := by
    have h1 := AuxNs5908.aeval_ne_zero_of_mvpoly_card_lem hG hM W h_step_12131 h_step_7366 aux_sym_4055 aux_sym_5581 (fun j => ⟨hqa j, hqb j⟩)
      (fun q => φ (w q)) h_step_4304 h_step_29398 h h_step_28942 hφw
    have e : (fun j => aeval h_step_12131 (aux_sym_4055 j) / aeval h_step_12131 (aux_sym_5581 j)) = fun j => algebraMap F S.E (aux_sym_5996 j) := by
      funext j
      simp only [aux_sym_5996, h_step_11431, map_div₀]
    rw [e, ← aeval_of_mvpoly_lem_11 (algebraMap F S.E) aux_sym_5996 h] at h1
    exact fun h0 => h1 (by rw [h0, map_zero])
  obtain ⟨A, ψ, -, h_step_3140, -, -, h_step_39040, -⟩ := AuxNs5908.aux_lem_29186 W h_step_12131 hWx aux_sym_4055 aux_sym_5581
    (fun q => φ (w q)) (fun q => by rw [h_step_11431]; exact (map_ne_zero _).2 (h_step_41297 q)) h_step_29398 (Empty.elim : Empty → Ω)
    (Empty.elim : Empty → Polynomial (MvPolynomial (γ ⊕ Fin (S.r + 1)) ℤ)) (fun l => l.elim) (fun l => l.elim)
  have h_step_33762 : AuxNs3351 w aux_sym_5996 := by
    have h1 := AuxNs5908.aux_sym_1130 A ψ (fun q => φ (w q)) h_step_3140 aux_sym_5996 fun q => by
      rw [h_step_39040 q, h_step_11431, h_step_11431, ← map_div₀]
    intro p hp
    exact h1 p (by rw [← aeval_of_mvpoly_lem_11 φ w p, hp, map_zero])
  obtain ⟨z', h_step_45035, aux_sym_1515⟩ := hz F aux_sym_5996 h_step_33762 h_step_31656
  have h_step_32574 : ∀ l, z'.val (aux_sym_444 l) = x l := fun l => by
    rw [show aux_sym_444 l = w (Sum.inr l) from rfl, aux_sym_1515, hcons (Sum.inr l) (X (some l)) (by simp [w, h_step_31833, W])]
    simp [aux_sym_10451]
  have h_step_22674 : z'.val (algebraMap k' K' (f θ)) = algebraMap S.k F θ := by
    rw [← aux_sym_1391, show algebraMap k' K' (c j₀) = w (Sum.inl j₀) from rfl, aux_sym_1515,
      hcons (Sum.inl j₀) (X none) (by simp [w, aux_sym_1391, h_step_16012, W])]
    simp [aux_sym_10451]
  have h_step_37906 : ∀ q, w q ∈ z'.A := fun q => (h_step_45035 _ (aux_sym_10797.2.2 q)).1
  have h_step_18722 : ∀ i, z'.val (aeval aux_sym_444 (map f (σ i))) = aeval x (σ i) := by
    intro i
    obtain ⟨q, -, hq⟩ := h_step_34880 i
    rw [← hq, eq_of_mvpoly_ring_hom_lem_60, aeval_of_mvpoly_lem_96, aeval_of_mvpoly_lem_96]
    have e : (fun o : Option (Fin (S.r + 1)) => o.elim (algebraMap k' K' (f θ)) aux_sym_444) =
        fun o => o.elim (w (Sum.inl j₀)) fun l => w (Sum.inr l) := by
      funext o
      cases o <;> simp [w, aux_sym_1391]
    rw [e, aux_sym_10227 z' _ (fun o => by
      cases o with
      | none => exact h_step_37906 (Sum.inl j₀)
      | some l => exact h_step_37906 (Sum.inr l))]
    refine congrArg (fun v => aeval v q) (funext fun o => ?_)
    cases o with
    | none => exact (congrArg z'.val (by simp [w, aux_sym_1391])).trans h_step_22674
    | some l => exact h_step_32574 l
  have h_step_7634 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, φ (aeval aux_sym_444 (map f p)) = aeval ξ p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [h_step_16012]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp [hp, h_step_31833]
  have h_step_48863 : ∃ i, aeval aux_sym_444 (map f (σ i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := h_step_38859
    refine ⟨i, fun h0 => hi ?_⟩
    have h1 : aeval ξ (σ i) = 0 := by rw [← h_step_7634, h0, map_zero]
    have h2 := hspec (map (algebraMap S.k S.E) (σ i)) (by rw [aeval_map_algebraMap]; exact h1)
    rw [aeval_map_algebraMap, h_step_12412] at h2
    exact (map_eq_zero_iff _ (algebraMap F S.E).injective).1 h2
  have h_step_39017 : ∀ i, mvpolyAevalDef_56 g₁ c (map f (σ i)) := by
    intro i
    obtain ⟨q, h_step_15593, hq⟩ := h_step_34880 i
    refine ⟨rename (fun o : Option (Fin (S.r + 1)) => o.elim (Sum.inl j₀) Sum.inr) q, (h_step_15593.rename _).mono h_step_34859, ?_⟩
    rw [← hq, eq_of_mvpoly_ring_hom_lem_60, aeval_rename, AuxNs4389.aux_sym_9076]
    exact congrArg (fun v => aeval v q) (funext fun o => by cases o <;> simp [aux_sym_1391])
  have h_step_12015 := AuxNs3590.AuxNs5043 h_step_10666 S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen hΛ f o aux_sym_444
    Φ.aux_sym_9201
  have h_step_10895 := AuxNs3590.of_mvpoly_aeval_lem_3 h_step_39170 Φ h_step_46660 (fun i => ⟨e, (hσ i).map f⟩) h_step_48863
  have key := h_step_42658 g₁ γ k' c S.r S.ι (fun i => map f (S.ρ i)) h_step_39170 (S.ω.aux_sym_125 f) K' o aux_sym_444 Φ U T' aux_sym_6973 h_step_12015 ι'
    (fun i => map f (σ i)) e (fun i => (hσ i).map f) (hcard.trans h_step_34859) h_step_39017 h_step_10895 F z' h_step_45035 V
  have hxv : (fun l => z'.val (aux_sym_444 l)) = x := funext h_step_32574
  have h_step_19508 : (fun i => z'.val (aeval aux_sym_444 (map f (σ i)))) = fun i => aeval x (σ i) := funext h_step_18722
  rw [hxv, h_step_19508] at key
  unfold AuxNs3590.numberFieldMvpolyFinrankDef_63 at key
  rw [eq_zero_of_number_field_lem_15 _ h_step_46660, zero_add] at key
  have aux_sym_6163 : G m ≤ G^[5] m := h_step_25556 1 5 m m (by norm_num) le_rfl
  have hB : ∀ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤
      (G^[30] (m + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    intro j
    rw [show algebraMap k' K' (c j) = w (Sum.inl j) from rfl, aux_sym_1515]
    exact finrank_alg_hom_le_of_intermediate_field_lem hG hT h_step_39906 h_step_33947 h_step_32104 S hΛ h_step_50624 K o₁ ζ hgen Γ F x h_step_44253 h_step_46339 (φ (w (Sum.inl j))) (hcases j)
      (aux_sym_4055 _) (aux_sym_5581 _) ((hqa _).mono aux_sym_6163) ((hqb _).mono aux_sym_6163) (h_step_4304 _) (h_step_29398 _)
  set d := finrank ℚ F with hd
  set aux_sym_5128 := 1 + Real.log |(discr F : ℝ)| with h_step_48459
  set B := (G^[30] (m + d) : ℝ) with h_step_18648
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have aux_sym_9303 : 0 ≤ aux_sym_5128 := by linarith
  have h_step_34918 : 0 ≤ ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have aux_sym_8602 : 0 ≤ logHeight x := logHeight_nonneg x
  have h_step_31557 : (Fintype.card γ : ℝ) ≤ g₁ := by exact_mod_cast (by omega : Fintype.card γ ≤ g₁)
  have h_step_27164 : 0 ≤ B * aux_sym_5128 := mul_nonneg (Nat.cast_nonneg _) aux_sym_9303
  have h_step_37358 : ∑ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤ (g₁ : ℝ) * (B * aux_sym_5128) := by
    calc _ ≤ ∑ _j : γ, B * aux_sym_5128 := Finset.sum_le_sum fun j _ => hB j
      _ = (Fintype.card γ : ℝ) * (B * aux_sym_5128) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h_step_31557 h_step_27164
  have h_step_52882 : 1 / ((g₁ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h_step_34859 1)
  have t1 := mul_le_mul_of_nonneg_right h_step_52882 aux_sym_8602
  have t2 := mul_le_mul_of_nonneg_right (show (G g₁ : ℝ) ≤ G'' g by exact_mod_cast h_step_35149) h_step_34918
  have aux_sym_9222 : (G g₁ : ℝ) * ∑ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤ G g₁ * ((g₁ : ℝ) * (B * aux_sym_5128)) :=
    mul_le_mul_of_nonneg_left h_step_37358 (Nat.cast_nonneg _)
  have h_step_18245 : (G g₁ : ℝ) * g₁ * B + G (g₁ + d) ≤ G'' (g + d) := by
    simp only [h_step_18648]
    exact_mod_cast hchain
  have aux_sym_8421 := mul_le_mul_of_nonneg_right h_step_18245 aux_sym_9303
  have aux_sym_755 : ((G g₁ : ℝ) * g₁ * B + G (g₁ + d)) * aux_sym_5128 = (G g₁ : ℝ) * ((g₁ : ℝ) * (B * aux_sym_5128)) + G (g₁ + d) * aux_sym_5128 := by ring
  unfold auxDef_4561
  linarith [key, t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_755]

end AuxNs4247

open AuxNs4247 in
theorem aux_lem_17324 : AuxNs4247 := by
  intro h_step_10666 G G' G'' aux_sym_5952 hJ' hT h_step_52494 h_step_39906 h_step_21301 h_step_33947 h_step_32104 hDE h_step_42658 g k _ _ θ r ι _ ρ hρ ω G₀ aux_sym_2720 aux_sym_446 hΛ hsize h_step_25479 K _ _ o
    ζ hgen ι' _ σ e hσ hcard h_step_34880 F _ _ _ z h_step_18726 hzρ h_step_17063 V
  haveI : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  haveI : IsAlgClosure k (AlgebraicClosure F) := IsAlgClosure.ofAlgebraic k F (AlgebraicClosure F)
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra h
    push_neg at h
    exact h_step_18726 (funext h)
  set x : Fin (r + 1) → F := (z b)⁻¹ • z with h_step_5469
  have hxs : ∀ {e' : ℕ} {p : MvPolynomial (Fin (r + 1)) k}, p.IsHomogeneous e' → aeval x p = (z b)⁻¹ ^ e' * aeval z p :=
    fun hp => AuxNs6160.aeval_eq_of_mvpoly_lem_114 hp _ _
  have h_step_30614 : sumDef_4 e z (fun i => aeval z (σ i)) V = sumDef_4 e x (fun i => aeval x (σ i)) V := by
    have h := eq_of_number_field_place_lem_18 e x (fun i => aeval x (σ i)) hb V
    simp only [h_step_5469, smul_smul, mul_inv_cancel₀ hb, one_smul] at h
    rw [← h]
    congr 1
    funext i
    rw [hxs (hσ i), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]
  have hh : logHeight x = logHeight z := logHeight_smul_eq_logHeight z (inv_ne_zero hb)
  rw [h_step_30614, ← hh]
  have hx : ω.auxDef_5983 b x := ⟨hΛ b, by simp [x, hb], fun i => by
    obtain ⟨e', aux_sym_7719⟩ := hρ i
    rw [hxs aux_sym_7719, hzρ i, mul_zero]⟩
  have h_step_38859 : ∃ i, aeval x (σ i) ≠ 0 := by
    obtain ⟨i, hi⟩ := h_step_17063
    exact ⟨i, by rw [hxs (hσ i)]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) hi⟩
  exact finrank_ideal_le_of_number_field_lem_14 aux_sym_5952 hJ' hT h_step_10666 h_step_52494 h_step_39906 h_step_21301 h_step_33947 h_step_32104 hDE h_step_42658
    ⟨k, r, ι, ρ, hρ, ω, G₀, aux_sym_2720, aux_sym_446, AlgebraicClosure F⟩ hΛ ⟨inferInstance, hsize, h_step_25479⟩ K o ζ hgen hσ hcard h_step_34880 F
    x hx h_step_38859 V

end AuxNs3019.AuxNs3294
