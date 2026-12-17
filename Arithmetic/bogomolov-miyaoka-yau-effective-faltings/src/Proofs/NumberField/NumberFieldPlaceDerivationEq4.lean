module
public import Proofs.MvPolynomial.MvpolyMatrixDet138
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly86
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation49
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly81
public import Proofs.NumberField.NumberFieldPlaceIdealLe3
public import Proofs.NumberField.NumberFieldMvpolyPoly59
public import Proofs.MvPolynomial.MvpolyAlgHomFinset6
public import Proofs.NumberField.NumberFieldPlaceIdealNeZero2
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq30
public import Proofs.NumberField.NumberFieldPlaceFinrankLe38
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3816
open NumberField Height Module MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

private theorem aeval_of_mvpoly_lem_11 {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (Q : MvPolynomial σ ℤ) : φ (aeval x Q) = aeval (φ ∘ x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aux_lem_27106 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {e : ℕ} {w : τ → A}
    {x : A} (h : aux_sym_9536 e w x) : aux_sym_9536 e (φ ∘ w) (φ x) := by
  obtain ⟨H, h0, hb, he⟩ := h
  refine ⟨H, h0, hb, ?_⟩
  have hc : (fun o : Option τ => o.elim (φ x) (φ ∘ w)) = φ ∘ fun o => o.elim x w := by
    funext o
    cases o <;> rfl
  rw [hc, ← aeval_of_mvpoly_lem_11, he, map_zero]

private theorem aux_lem_19447 {τ R : Type} [CommRing R] (v : τ → R) : aux_sym_9536 1 v 0 :=
  ⟨X none, X_ne_zero _, (aux_lem_31905 (Option τ) τ 1 1 0 0).2.2.1 none, by simp⟩

private theorem aeval_of_mvpoly_lem_77 {τ R : Type} [CommRing R] (v : τ → R) {e : ℕ} (he : 1 ≤ e)
    {H : MvPolynomial τ ℤ} (hH : aux_sym_388 e H) : aux_sym_9536 (e + 1) v (aeval v H) := by
  have hX : aux_sym_388 e (X none : MvPolynomial (Option τ) ℤ) :=
    (aux_lem_31905 (Option τ) τ 1 e (X none) 0).1 he ((aux_lem_31905 (Option τ) τ 1 e 0 0).2.2.1 none)
  have hR : aux_sym_388 e (-(rename some H)) :=
    (aux_lem_31905 (Option τ) τ e e (rename some H) 0).2.2.2.2.1
      ((aux_lem_31905 τ (Option τ) e e H 0).2.2.2.2.2.2.2.2.2.1 hH some)
  refine ⟨X none + -(rename some H), ?_, (aux_lem_31905 (Option τ) τ e e _ _).2.2.2.2.2.1 hX hR, ?_⟩
  · intro h0
    have e1 : eval (fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) (rename some H) =
        eval (fun _ => (0 : ℤ)) H := by rw [eval_rename]; rfl
    have e0 : eval (fun o : Option τ => o.elim (0 : ℤ) fun _ => 0) (rename some H) =
        eval (fun _ => (0 : ℤ)) H := by rw [eval_rename]; rfl
    have h1 := congrArg (eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h0
    have h2 := congrArg (eval fun o : Option τ => o.elim (0 : ℤ) fun _ => 0) h0
    rw [map_add, map_neg, eval_X, e1, map_zero] at h1
    rw [map_add, map_neg, eval_X, e0, map_zero] at h2
    simp only [Option.elim] at h1 h2
    omega
  · have hc : (fun o : Option τ => o.elim (aeval v H) v) ∘ some = v := rfl
    rw [map_add, map_neg, aeval_X, aeval_rename, hc]
    simp

private theorem aux_sym_3880 {τ R : Type} [CommRing R] {e e' : ℕ} {w : τ → R} {x : R} (h : e ≤ e')
    (hx : AuxNs6360 e w x) : AuxNs6360 e' w x := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ := hx
  exact ⟨a, b, (aux_lem_31905 _ ℤ _ _ a a).1 h ha, (aux_lem_31905 _ ℤ _ _ b b).1 h hb, aux_sym_989, hab⟩

private theorem aeval_eq_of_mvpoly_lem_137 {K F σ : Type} [Field K] [Field F] (z : AuxStruct13 K F) (x : σ → K)
    (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℤ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have ha : ((a : K) : K) ∈ z.A := intCast_mem z.A a
    refine ⟨by simpa using ha, ?_⟩
    rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ K) a, eq_intCast (algebraMap ℤ F) a,
      AuxNs5603.aux_sym_6400 z ha]
    have : (⟨(a : K), ha⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [AuxNs5603.aux_lem_530 z hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [AuxNs5603.aux_lem_585 z hp.1 (hx i), hp.2]⟩

private def aux_sym_9060 {L K F : Type} [Field L] [Field K] [Field F] (φ : L →+* K) (z : AuxStruct13 K F) : AuxStruct13 L F where
  A := z.A.comap φ
  φ := z.φ.comp (φ.restrict (z.A.comap φ) z.A fun _ h => h)

private theorem eq_of_ring_hom_lem_305 {L K F : Type} [Field L] [Field K] [Field F] (φ : L →+* K) (z : AuxStruct13 K F) (x : L) :
    (aux_sym_9060 φ z).val x = z.val (φ x) := by
  unfold AuxStruct13.val
  by_cases h : φ x ∈ z.A
  · rw [dif_pos (show x ∈ (aux_sym_9060 φ z).A from h), dif_pos h]
    rfl
  · rw [dif_neg (show x ∉ (aux_sym_9060 φ z).A from h), dif_neg h]

private theorem place_log_eq_zero_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] {q : F} (hq : q ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v q) + ∑ᶠ w : FinitePlace F, Real.log (w q) = 0 := by
  classical
  have aux_sym_6589 : ∀ v : InfinitePlace F, 0 < v q := fun v => v.1.pos hq
  have hw : ∀ w : FinitePlace F, 0 < w q := fun w => w.1.pos hq
  have hfin : (Function.mulSupport fun w : FinitePlace F => w q).Finite := FinitePlace.hasFiniteMulSupport hq
  set S := hfin.toFinset
  have hS : ∀ w, w ∉ S → w q = 1 := fun w hw => by
    simpa [S, Function.mem_mulSupport] using hw
  have h_step_1283 : ∏ᶠ w : FinitePlace F, w q = ∏ w ∈ S, w q :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw => by simpa [S] using hw
  have h_step_11705 : ∑ᶠ w : FinitePlace F, Real.log (w q) = ∑ w ∈ S, Real.log (w q) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      by_contra h
      exact hw (show Real.log (w q) = 0 by rw [hS w h, Real.log_one])
  have aux_sym_8200 := NumberField.prod_abs_eq_one hq
  rw [h_step_1283] at aux_sym_8200
  have h := congrArg Real.log aux_sym_8200
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (aux_sym_6589 v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · rw [h_step_11705]
    simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (aux_sym_6589 v) _).ne'

theorem finrank_alg_hom_le_of_number_field_lem_8 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (hT : AuxNs210 G) {g : ℕ} {γ k : Type}
    [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : AuxNs3590 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    {Φ : ω.AuxNs1344 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))} (hΦ : Φ.AuxNs3915 g c U T) {Y : Type}
    [Fintype Y] (y : Y → Fin Φ.n → K) (hY : Fintype.card Y ≤ G^[20] g)
    (hy : ∀ f m, aux_sym_9536 (G^[20] g) (finsetDef_443 c U ξ T) (y f m)) (h_step_42791 : ∀ f, matrixDetDef_17 Φ (y f) ≠ 0)
    {F : Type} [Field F] [NumberField F] (z : AuxStruct13 K F) (hz : auxDef_6647 (G' g) (finsetDef_443 c U ξ T) z)
    (a : InfinitePlace F → Y) (b : FinitePlace F → Y) :
    aux_sym_5267 (fun f => z.val (matrixDetDef_17 Φ (y f))) (fun f m => z.val (y f m)) a b ≤
      (1 / (g + 1) : ℝ) * logHeight (fun l => z.val (ξ l)) +
        (G' g / 4 : ℝ) * ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) +
        (G' (g + finrank ℚ F) / 4 : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  haveI := AuxNs5603.aux_lem_26268 (k := k) (K := K)
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have aux_sym_4553 := aux_lem_6251 G hG
  have h_step_51950 : ∀ b, G^[99] b ≤ G' b := ((aux_sym_4553.2.2.2.2.2.2.2.2.2.2 0 G' aux_sym_5952).1).2
  have hmono : ∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b' := aux_sym_4553.2.2.2.1
  have aux_sym_5024 : ∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b :=
    fun i b x y hx hy => ⟨(aux_sym_4553.2.2.2.2.1 i b x y hx hy).1, (aux_sym_4553.2.2.2.2.1 i b x y hx hy).2.1⟩
  have aux_sym_6294 : ∀ i b, b ≤ G^[i] b := fun i b => hmono 0 i b b (Nat.zero_le _) le_rfl
  have h_step_34892 : ∀ i b, 3 ≤ i → 10 ^ 9 ≤ G^[i] b := fun i b hi => (aux_sym_4553.2.2.2.2.2.1 b).trans (hmono 3 i b b hi le_rfl)
  have hG' : ∀ i ≤ 99, ∀ b, G^[i] b ≤ G' b := fun i hi b => (hmono i 99 b b hi le_rfl).trans (h_step_51950 b)
  have hsucc : ∀ i b, G (G^[i] b) = G^[i + 1] b := fun i b => (Function.iterate_succ_apply' G i b).symm
  have hL : AuxNs32.AuxNs263 G := hT.1
  have hind : AlgebraicIndependent ℚ (finsetDef_443 c U ξ T) := hΦ.2.2.2.2.1
  have hn : Φ.n = T.card := AuxNs100.card_eq_lem_88 hΦ
  have hcard : Fintype.card γ + r + 1 ≤ g := by have := hΦ.2.1; omega
  have h_step_19766 : T.card ≤ r + 1 := by simpa using T.card_le_univ
  have hng : Φ.n ≤ g := by omega
  have hUg : Fintype.card U ≤ g := by
    rw [Fintype.card_coe]
    exact U.card_le_univ.trans (by omega)
  have hy0 : ∀ f m, y f m ≠ 0 := by
    intro f m h0
    apply h_step_42791 f
    unfold matrixDetDef_17
    exact Matrix.det_eq_zero_of_row_eq_zero m fun t => by simp [h0]
  have h_step_25843 : ∀ j, aux_sym_9536 g (finsetDef_443 c U ξ T) (algebraMap k K (c j)) := AuxNs4442.alg_hom_lem_79 hΦ
  have h_step_15286 : ∀ i l, aux_sym_9536 g (finsetDef_443 c U ξ T) (Φ.D i (ξ l)) := fun i l => (hΦ.2.2.2.2.2.2 l).2 i
  have aux_sym_2965 : ∀ i, aux_sym_9536 (G^[27] g) (finsetDef_443 c U ξ T) (AuxNs100.aux_sym_77 c ξ y i) := by
    rintro ((j | l) | ⟨f, m⟩)
    · exact AuxNs4442.aux_sym_10705 (aux_sym_6294 27 g) (h_step_25843 j)
    · exact AuxNs4442.aux_sym_10705 (aux_sym_6294 27 g) (hΦ.2.2.2.2.2.2 l).1
    · exact AuxNs4442.aux_sym_10705 (hmono 20 27 g g (by omega) le_rfl) (hy f m)
  have hm : Fintype.card (AuxNs100.AuxNs73 γ r Y Φ.n) + 2 ≤ G^[27] g := by
    have h1 : Fintype.card Y * Φ.n ≤ G^[21] g :=
      (aux_sym_5024 20 g _ _ hY ((hng.trans (aux_sym_6294 20 g)))).2
    have h2 : Fintype.card γ + (r + 1) + 2 ≤ G^[21] g :=
      (aux_sym_5024 20 g _ _ ((by omega : Fintype.card γ + (r + 1) ≤ g).trans (aux_sym_6294 20 g))
        ((by norm_num : 2 ≤ 10 ^ 9).trans (h_step_34892 20 g (by omega)))).1
    have h3 : Fintype.card Y * Φ.n + (Fintype.card γ + (r + 1) + 2) ≤ G^[22] g := (aux_sym_5024 21 g _ _ h1 h2).1
    have h4 := hmono 22 27 g g (by omega) le_rfl
    have hc : Fintype.card (AuxNs100.AuxNs73 γ r Y Φ.n) = Fintype.card γ + (r + 1) + Fintype.card Y * Φ.n := by
      simp [AuxNs100.AuxNs73]
    omega
  obtain ⟨P, aux_sym_9859, emb, e, u, σ, h_step_13798, h_step_55255, h_step_35907, h_step_45446, h_step_13691, hquot, hframe, h_step_4656⟩ :=
    AuxNs100.aux_lem_5438 hL hG hn hind y hy0 hm aux_sym_2965
  set g₀ := G (G^[27] g) with hg₀
  have h_step_855 : g₀ = G^[28] g := hsucc 27 g
  have h_step_42954 : G g₀ = G^[29] g := by rw [h_step_855, hsucc]
  have h_step_36148 : 1 ≤ g₀ := h_step_855 ▸ (by norm_num : 1 ≤ 10 ^ 9).trans (h_step_34892 28 g (by omega))
  have aux_sym_4939 : G g₀ + 1 ≤ G^[30] g := h_step_42954 ▸ (aux_sym_5024 29 g _ _ le_rfl
    ((by norm_num : 1 ≤ 10 ^ 9).trans (h_step_34892 29 g (by omega)))).1
  have h_step_45035 : ∀ x, aux_sym_9536 (G^[30] g) (finsetDef_443 c U ξ T) x → x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) :=
    fun x hx => hz x (AuxNs4442.aux_sym_10705 (hG' 30 (by omega) g) hx)
  have h_step_3190 : ∀ a, finsetDef_443 c U ξ T a ∈ z.A := by
    intro a
    have h := aeval_of_mvpoly_lem_77 (finsetDef_443 c U ξ T) le_rfl ((aux_lem_31905 (U ⊕ T) ℤ 1 1 0 0).2.2.1 a)
    rw [aeval_X] at h
    exact (h_step_45035 _ (AuxNs4442.aux_sym_10705 ((by norm_num : 2 ≤ 10 ^ 9).trans (h_step_34892 30 g (by omega))) h)).1
  have h_step_28707 : Fintype.card Y ≤ g₀ := hY.trans ((hmono 20 28 g g (by omega) le_rfl).trans h_step_855.ge)
  have h_step_2082 : ∀ f s, AuxNs6360 g₀ P.x (u f s) := fun f s => aux_sym_3880 h_step_36148 (hquot f s)
  have h_step_53267 : ∀ f, P.aux_sym_10671 (u f) ≠ 0 := fun f h0 => h_step_42791 f (by rw [h_step_4656 f, h0, map_zero, mul_zero])
  obtain ⟨𝒢, h_step_54399, h𝒢⟩ := hT.2.2.2.2.2.2.2.2 g₀ P aux_sym_9859 Y u h_step_55255 h_step_35907 h_step_28707 h_step_2082 h_step_53267
  have h_step_34727 : ∀ x, (aux_sym_9060 emb z).val x = z.val (emb x) := eq_of_ring_hom_lem_305 emb z
  have h_step_2847 : ∀ f ∈ 𝒢, f ∈ (aux_sym_9060 emb z).A := by
    intro f hf
    have h1 := aux_lem_27106 emb (h_step_54399.2 f hf)
    have h2 : emb ∘ (P.x ∘ aux_sym_9859) = finsetDef_443 c U ξ T ∘ e := funext h_step_45446
    rw [h2] at h1
    have h3 := AuxNs100.aux_lem_15362 e.symm h1
    have h4 : (finsetDef_443 c U ξ T ∘ e) ∘ e.symm = finsetDef_443 c U ξ T := by
      funext a
      simp
    rw [h4] at h3
    exact (h_step_45035 _ (AuxNs4442.aux_sym_10705 (h_step_42954 ▸ hmono 29 30 g g (by omega) le_rfl) h3)).1
  rcases h𝒢 F (aux_sym_9060 emb z) h_step_2847 with hex | hsum
  · exfalso
    obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := hex
    have aux_sym_2871 : rename e H ≠ 0 := fun h => h_step_8519 (rename_injective e e.injective (by rw [h, map_zero]))
    have h_step_34113 : aux_sym_388 (G g₀) (rename e H) := (aux_lem_31905 _ (U ⊕ T) (G g₀) (G g₀) H 0).2.2.2.2.2.2.2.2.2.1 h_step_53716 e
    have h_step_55675 : (fun a => z.val (finsetDef_443 c U ξ T a)) ∘ e = fun i => (aux_sym_9060 emb z).val (P.x (aux_sym_9859 i)) := by
      funext i
      simp only [Function.comp_apply, h_step_34727, h_step_45446]
    have aux_sym_6647 : aeval (fun a => z.val (finsetDef_443 c U ξ T a)) (rename e H) = 0 := by
      rw [aeval_rename, h_step_55675, h_step_21811]
    have aux_sym_8036 : aeval (finsetDef_443 c U ξ T) (rename e H) ≠ 0 := by
      intro h0
      apply aux_sym_2871
      refine MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_
      rw [map_zero]
      refine algebraicIndependent_iff.1 hind _ ?_
      rw [MvPolynomial.aeval_map_algebraMap]
      exact h0
    have hsz' := aeval_of_mvpoly_lem_77 (finsetDef_443 c U ξ T) (h_step_36148.trans (aux_sym_6294 1 g₀)) h_step_34113
    have hd := h_step_45035 _ (AuxNs4442.aux_sym_10705 aux_sym_4939 hsz')
    apply hd.2 aux_sym_8036
    rw [(aeval_eq_of_mvpoly_lem_137 z _ h_step_3190 _).2]
    exact aux_sym_6647
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hR : AuxNs5666.AuxNs1919 G := hT.2.2.2.2.2.2.1
  set δ := (Matrix.of fun i' i => Φ.D i (ξ (σ.symm i'))).det with hδ
  set aux_sym_8100 := ∏ j : U, algebraMap k K (c j) with hPc
  have h_step_28364 : δ * aux_sym_8100 ≠ 0 := by
    intro h0
    apply h_step_42791 (a v₀)
    rw [h_step_4656, h0, zero_mul]
  have h_step_44127 : 1 ≤ g := by omega
  have h_step_50180 := hL.2.1 (AuxNs4442.auxDef_3569 hΦ)
  have h_step_32240 := hL.1 (AuxNs4442.auxDef_3569 hΦ)
  have h_step_1855 : aux_sym_9536 (G g) (finsetDef_443 c U ξ T) δ :=
    (h_step_50180 g (Fin Φ.n)).2 _ (by simpa using hng) fun i' i => h_step_15286 i _
  have h_step_7838 : aux_sym_9536 (G g) (finsetDef_443 c U ξ T) aux_sym_8100 := by
    have h : aux_sym_9536 (G g) (finsetDef_443 c U ξ T) (Matrix.diagonal fun j : U => algebraMap k K (c j)).det :=
      (h_step_50180 g U).2 (Matrix.diagonal fun j : U => algebraMap k K (c j)) hUg fun i j => by
        show aux_sym_9536 g (finsetDef_443 c U ξ T) (Matrix.diagonal (fun j : U => algebraMap k K (c j)) i j)
        by_cases hij : i = j
        · subst hij
          rw [Matrix.diagonal_apply_eq]
          exact h_step_25843 i
        · rw [Matrix.diagonal_apply_ne _ hij]
          exact AuxNs4442.aux_sym_10705 h_step_44127 (aux_lem_19447 (finsetDef_443 c U ξ T))
    rwa [Matrix.det_diagonal] at h
  have hτ : Fintype.card (U ⊕ T) ≤ G^[20] g := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h1 := U.card_le_univ
    have h2 := aux_sym_6294 20 g
    omega
  have h_step_25477 : ∀ f, aux_sym_9536 (G^[24] g) (finsetDef_443 c U ξ T) (matrixDetDef_17 Φ (y f)) := by
    intro f
    have hentry : ∀ m t, aux_sym_9536 (G^[23] g) (finsetDef_443 c U ξ T) (Φ.D t (y f m) / y f m) := by
      intro m t
      have aux_sym_9871 : (AuxNs4442.auxDef_3569 hΦ).AuxStruct302 (G^[20] g)
          fun i => ((Φ.D t).restrictScalars ℚ) ((AuxNs4442.auxDef_3569 hΦ).y i) := by
        refine ⟨show Fintype.card (U ⊕ T) ≤ _ from hτ, show Fintype.card (U ⊕ T) ≤ _ from hτ, ?_⟩
        rintro (j | t')
        · show aux_sym_9536 (G^[20] g) (finsetDef_443 c U ξ T) (Φ.D t (algebraMap k K (c j)))
          rw [Derivation.map_algebraMap]
          exact AuxNs4442.aux_sym_10705 (h_step_44127.trans (aux_sym_6294 20 g)) (aux_lem_19447 _)
        · exact AuxNs4442.aux_sym_10705 (aux_sym_6294 20 g) (h_step_15286 t t')
      have hD := hL.2.2.2.2.2.2.2.1 (AuxNs4442.auxDef_3569 hΦ) (G^[20] g) ((Φ.D t).restrictScalars ℚ) (y f m) aux_sym_9871
        (hy f m)
      have hinv := (h_step_32240 (G^[20] g) (y f m) (y f m) (hy f m) (hy f m)).2.2.2.1
      have hq := (h_step_32240 (G (G^[20] g)) _ _ hD hinv).2.1
      rw [div_eq_mul_inv]
      exact AuxNs4442.aux_sym_10705 (by rw [hsucc, hsucc]; exact hmono 22 23 g g (by omega) le_rfl) hq
    have aux_sym_6395 := (h_step_50180 (G^[23] g) (Fin Φ.n)).2 (Matrix.of fun m t => Φ.D t (y f m) / y f m)
      (by simpa using hng.trans (aux_sym_6294 23 g)) fun m t => hentry m t
    rw [hsucc] at aux_sym_6395
    exact aux_sym_6395
  have h_step_5667 : ∀ f, emb (P.aux_sym_10671 (u f)) = matrixDetDef_17 Φ (y f) * (δ * aux_sym_8100)⁻¹ := fun f => by
    rw [h_step_4656 f, mul_comm (δ * aux_sym_8100), mul_assoc, mul_inv_cancel₀ h_step_28364, mul_one]
  have h_step_12308 : ∀ f, aux_sym_9536 (G^[25] g) (finsetDef_443 c U ξ T) (emb (P.aux_sym_10671 (u f))) := by
    intro f
    rw [h_step_5667 f]
    have h1 := (h_step_32240 (G g) δ aux_sym_8100 h_step_1855 h_step_7838).2.1
    have h2 := (h_step_32240 (G (G g)) _ _ h1 h1).2.2.2.1
    have h3 := (h_step_32240 (G^[24] g) _ _ (h_step_25477 f) (AuxNs4442.aux_sym_10705 (hmono 3 24 g g (by omega) le_rfl) h2)).2.1
    rw [hsucc] at h3
    exact h3
  have h_step_39284 : ∀ i ≤ 30, ∀ x, aux_sym_9536 (G^[i] g) (finsetDef_443 c U ξ T) x → x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) :=
    fun i hi x hx => h_step_45035 x (AuxNs4442.aux_sym_10705 (hmono i 30 g g hi le_rfl) hx)
  have hyA : ∀ f m, y f m ∈ z.A ∧ z.val (y f m) ≠ 0 := fun f m =>
    ⟨(h_step_39284 20 (by omega) _ (hy f m)).1, (h_step_39284 20 (by omega) _ (hy f m)).2 (hy0 f m)⟩
  have hcU : ∀ j : U, z.val (algebraMap k K (c j)) ≠ 0 := fun j =>
    (h_step_39284 0 (by omega) _ (h_step_25843 j)).2 (hind.ne_zero (.inl j))
  have h_step_39441 := h_step_39284 1 (by omega) δ h_step_1855
  have h_step_1223 := h_step_39284 1 (by omega) aux_sym_8100 h_step_7838
  have h_step_290 : δ * aux_sym_8100 ∈ z.A := mul_mem h_step_39441.1 h_step_1223.1
  have aux_sym_2439 : z.val (δ * aux_sym_8100) ≠ 0 := by
    rw [AuxNs5603.aux_lem_585 z h_step_39441.1 h_step_1223.1]
    exact mul_ne_zero (h_step_39441.2 (left_ne_zero_of_mul h_step_28364)) (h_step_1223.2 (right_ne_zero_of_mul h_step_28364))
  have h_step_32148 : ∀ f, emb (P.aux_sym_10671 (u f)) ∈ z.A ∧ z.val (emb (P.aux_sym_10671 (u f))) ≠ 0 := fun f =>
    ⟨(h_step_39284 25 (by omega) _ (h_step_12308 f)).1, (h_step_39284 25 (by omega) _ (h_step_12308 f)).2
      fun h0 => h_step_53267 f (h_step_13798 (h0.trans (map_zero emb).symm))⟩
  have h_step_33973 : ∀ f, z.val (matrixDetDef_17 Φ (y f)) =
      z.val (δ * aux_sym_8100) * (aux_sym_9060 emb z).val (P.aux_sym_10671 (u f)) := by
    intro f
    rw [h_step_34727, h_step_4656 f, AuxNs5603.aux_lem_585 z h_step_290 (h_step_32148 f).1]
  have hu' : ∀ f s, (aux_sym_9060 emb z).val (u f s) ≠ 0 := by
    intro f s
    rw [h_step_34727]
    rcases hframe f s with ⟨j, hj⟩ | ⟨m, hm⟩
    · rw [hj]
      exact hcU j
    · rw [hm]
      exact (hyA f m).2
  have h_step_208 := AuxNs100.place_ideal_le_of_number_field_lem_6 (fun j : U => z.val (algebraMap k K (c j))) hcU
  have h_step_16312 : (Function.support fun w : FinitePlace F => Real.log (w (z.val (δ * aux_sym_8100)))).Finite :=
    (FinitePlace.hasFiniteMulSupport aux_sym_2439).subset fun w hw h1 => hw (by simp [h1])
  have hcomp := AuxNs5603.place_ideal_le_of_number_field_lem_3
    (fun f => z.val (matrixDetDef_17 Φ (y f))) (fun f m => z.val (y f m)) a b
    (fun f => (aux_sym_9060 emb z).val (P.aux_sym_10671 (u f))) (fun f s => (aux_sym_9060 emb z).val (u f s)) a b
    (fun f m => (hyA f m).2) hu' (fun v => Real.log (v (z.val (δ * aux_sym_8100))))
    (fun w => Real.log (w (z.val (δ * aux_sym_8100)))) h_step_16312
    (fun w => ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1) h_step_208.1
    (fun v => by
      beta_reduce
      rw [h_step_33973, map_mul, Real.log_mul (InfinitePlace.pos_iff.2 aux_sym_2439).ne'
        (InfinitePlace.pos_iff.2 (by rw [h_step_34727]; exact (h_step_32148 _).2)).ne'])
    (fun w => by
      beta_reduce
      have hN : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_natCast_nonneg _
      rw [h_step_33973, map_mul, Real.log_mul (FinitePlace.pos_iff.2 aux_sym_2439).ne'
        (FinitePlace.pos_iff.2 (by rw [h_step_34727]; exact (h_step_32148 _).2)).ne']
      by_cases hA : ∃ t, w (z.val (y (b w) t)) ≠ 1 <;>
      by_cases hB : ∃ s, w ((aux_sym_9060 emb z).val (u (b w) s)) ≠ 1 <;>
      by_cases hC : ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1 <;>
      simp only [hA, hB, hC, if_true, if_false] <;> first
        | linarith
        | (exfalso
           obtain ⟨s, hs⟩ := hB
           rcases hframe (b w) s with ⟨j, hj⟩ | ⟨m, hm⟩
           · exact hC ⟨j, by rwa [h_step_34727, hj] at hs⟩
           · exact hA ⟨m, by rwa [h_step_34727, hm] at hs⟩))
  have aux_sym_8200 := place_log_eq_zero_of_number_field_lem_2 aux_sym_2439
  have h_step_137 : 0 ≤ logHeight (fun l => z.val (ξ l)) := logHeight_nonneg _
  have h_step_3871 : 0 ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h_step_33205 : ∑ j : U, logHeight₁ (z.val (algebraMap k K (c j))) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := by
    rw [Finset.sum_coe_sort U (fun j => logHeight₁ (z.val (algebraMap k K (c j))))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun j _ _ => zero_le_logHeight₁ _
  have h_step_7688 : aux_sym_5267 (fun f => z.val (matrixDetDef_17 Φ (y f))) (fun f m => z.val (y f m)) a b ≤
      aux_sym_5267 (fun f => (aux_sym_9060 emb z).val (P.aux_sym_10671 (u f))) (fun f s => (aux_sym_9060 emb z).val (u f s)) a b
        + 2 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := by
    have h := hcomp
    have h2 := h_step_208.2
    beta_reduce at h h2
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (z.val (δ * aux_sym_8100))) +
        ∑ᶠ w : FinitePlace F, Real.log (w (z.val (δ * aux_sym_8100))) = 0 := aux_sym_8200
    refine h.trans ?_
    rw [add_assoc (aux_sym_5267 (fun f => (aux_sym_9060 emb z).val (P.aux_sym_10671 (u f)))
      (fun f s => (aux_sym_9060 emb z).val (u f s)) a b), e, add_zero]
    have h4 := h2.trans (by linarith [h_step_33205] : 2 * ∑ j : U, logHeight₁ (z.val (algebraMap k K (c j))) ≤
      2 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))))
    convert add_le_add (le_refl (aux_sym_5267 (fun f => (aux_sym_9060 emb z).val (P.aux_sym_10671 (u f)))
      (fun f s => (aux_sym_9060 emb z).val (u f s)) a b)) h4 using 3
    congr 1
    funext w
    by_cases hc : ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
  have h_step_52872 : z.val (ξ o) = 1 := by
    rw [Φ.aux_sym_9201.2.1]
    exact AuxNs5603.aux_lem_319 z
  have h_step_20649 : ∀ l, logHeight₁ (z.val (ξ l)) ≤ logHeight (fun l => z.val (ξ l)) := by
    intro l
    rw [logHeight₁_eq_logHeight]
    have h : ![z.val (ξ l), 1] = (fun l => z.val (ξ l)) ∘ ![l, o] := by
      ext i
      fin_cases i
      · rfl
      · exact h_step_52872.symm
    rw [h]
    exact logHeight_comp_le _ _
  have h_step_6693 : ∑ a', logHeight₁ (z.val (finsetDef_443 c U ξ T a')) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) := by
    rw [Fintype.sum_sum_type]
    have h2 : ∑ t : T, logHeight₁ (z.val (ξ t)) ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := by
      calc _ ≤ ∑ _t : T, logHeight (fun l => z.val (ξ l)) := Finset.sum_le_sum fun t _ => h_step_20649 t
        _ = (T.card : ℝ) * logHeight (fun l => z.val (ξ l)) := by simp
        _ ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_19766) h_step_137
    exact add_le_add h_step_33205 h2
  have h_step_41701 : G^[20] g + 1 ≤ G' g := by
    have h1 : G^[20] g < G^[21] g := by
      have h := aux_sym_4553.1 (G^[20] g)
      rw [hsucc] at h
      exact h
    have h2 := hG' 21 (by omega) g
    omega
  have h_step_17361 : ∀ f m, logHeight₁ (z.val (y f m)) ≤
      (G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)))) := by
    intro f m
    have h := AuxNs100.finrank_sum_le_of_number_field_lem_4 hR hind h_step_41701 (hy f m) z hz
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    linarith
  have hW : ∑ i, logHeight₁ (z.val (AuxNs100.aux_sym_77 c ξ y i)) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [AuxNs100.aux_sym_77, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ l, logHeight₁ (z.val (ξ l)) ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := by
      calc _ ≤ ∑ _l : Fin (r + 1), logHeight (fun l => z.val (ξ l)) := Finset.sum_le_sum fun l _ => h_step_20649 l
        _ = (r + 1) * logHeight (fun l => z.val (ξ l)) := by simp
    have h2 : ∑ f, ∑ m, logHeight₁ (z.val (y f m)) ≤ ((Fintype.card Y : ℝ) * Φ.n) *
        ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
      calc _ ≤ ∑ _f : Y, ∑ _m : Fin Φ.n,
            ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) :=
            Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun m _ => h_step_17361 f m
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    linarith
  have h_step_39491 : logHeight (fun i => (aux_sym_9060 emb z).val (P.x i)) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
    have h : (fun i => (aux_sym_9060 emb z).val (P.x i)) = fun i => z.val (emb (P.x i)) := funext fun i => h_step_34727 _
    rw [h]
    exact (h_step_13691 F z).trans hW
  have h_step_7862 : 1 ≤ G^[22] g := (by norm_num : 1 ≤ 10 ^ 9).trans (h_step_34892 22 g (by omega))
  have n1 : Fintype.card Y * Φ.n ≤ G^[21] g := (aux_sym_5024 20 g _ _ hY (hng.trans (aux_sym_6294 20 g))).2
  have aux_sym_6544 : Fintype.card Y * Φ.n * G (G^[20] g) ≤ G^[22] g := by
    rw [hsucc]
    exact (aux_sym_5024 21 g _ _ n1 le_rfl).2
  have aux_sym_1186 : 1 + Fintype.card Y * Φ.n * G (G^[20] g) ≤ G^[23] g := (aux_sym_5024 22 g _ _ h_step_7862 aux_sym_6544).1
  have aux_sym_9071 : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) ≤ G^[24] g :=
    (aux_sym_5024 23 g _ _ ((by omega : r + 1 ≤ g).trans (aux_sym_6294 23 g)) aux_sym_1186).2
  have hg1 : g + 1 ≤ G^[24] g := (aux_sym_4553.1 g).trans_le (hmono 1 24 g g (by omega) le_rfl)
  have aux_sym_9878 : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) ≤ G^[25] g :=
    (aux_sym_5024 24 g _ _ aux_sym_9071 hg1).2
  have aux_sym_6223 : G^[25] g ≤ g₀ := (hmono 25 28 g g (by omega) le_rfl).trans h_step_855.ge
  have aux_sym_9923 : G^[23] g ≤ g₀ := (hmono 23 28 g g (by omega) le_rfl).trans h_step_855.ge
  have hB : 12 ≤ G' g := (by norm_num : 12 ≤ 10 ^ 9).trans ((h_step_34892 3 g le_rfl).trans (hG' 3 (by omega) g))
  have hC : 4 * (finrank ℚ F + G (g₀ + finrank ℚ F)) ≤ G' (g + finrank ℚ F) := by
    have c1 : g₀ ≤ G^[28] (g + finrank ℚ F) := h_step_855.le.trans (hmono 28 28 _ _ le_rfl (by omega))
    have c2 : finrank ℚ F ≤ G^[28] (g + finrank ℚ F) := (by omega : finrank ℚ F ≤ g + finrank ℚ F).trans (aux_sym_6294 28 _)
    have aux_sym_10146 := (aux_sym_5024 28 _ _ _ c1 c2).1
    have aux_sym_10046 : G (g₀ + finrank ℚ F) ≤ G^[30] (g + finrank ℚ F) := by
      have h : G (g₀ + finrank ℚ F) ≤ G (G^[29] (g + finrank ℚ F)) := hmono 1 1 _ _ le_rfl aux_sym_10146
      rw [hsucc] at h
      exact h
    have aux_sym_4544 : finrank ℚ F ≤ G^[30] (g + finrank ℚ F) := (by omega : finrank ℚ F ≤ g + finrank ℚ F).trans (aux_sym_6294 30 _)
    have aux_sym_6327 := (aux_sym_5024 30 _ _ _ aux_sym_4544 aux_sym_10046).1
    have aux_sym_6317 := (aux_sym_5024 31 _ _ _ ((by norm_num : 4 ≤ 10 ^ 9).trans (h_step_34892 31 _ (by omega))) aux_sym_6327).2
    exact (aux_sym_6317 : 4 * (finrank ℚ F + G (g₀ + finrank ℚ F)) ≤ G^[32] (g + finrank ℚ F)).trans
      (hG' 32 (by omega) _)
  have h_step_30822 : 1 ≤ 1 + Real.log |(discr F : ℝ)| := AuxNs5603.log_le_lem_414 F
  have aux_sym_6653 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) := Nat.cast_nonneg _
  have aux_sym_6804 : 0 ≤ ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)) := by positivity
  have h_step_25605 : (0 : ℝ) < (g₀ : ℝ) + 1 := by positivity
  have hα1 : (1 / ((g₀ : ℝ) + 1)) * ((r + 1) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)))) ≤ 1 / ((g : ℝ) + 1) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ h_step_25605 (by positivity)]
    have hc : ((((r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) : ℕ) : ℝ)) ≤ ((g₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) ≤ g₀ + 1)
    push_cast at hc
    linarith
  have hα2 : (1 / ((g₀ : ℝ) + 1)) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one h_step_25605]
    have hc : (((1 + Fintype.card Y * Φ.n * G (G^[20] g) : ℕ) : ℝ)) ≤ ((g₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 + Fintype.card Y * Φ.n * G (G^[20] g) ≤ g₀ + 1)
    push_cast at hc
    linarith
  have hα0 : (0 : ℝ) ≤ 1 / ((g₀ : ℝ) + 1) := by positivity
  have hα3 : (1 / ((g₀ : ℝ) + 1)) * ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)) ≤ 1 := by nlinarith
  have hs := hsum a b
  have h_step_13412 := mul_le_mul_of_nonneg_left h_step_39491 hα0
  have aux_sym_4200 : (1 / ((g₀ : ℝ) + 1)) * ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)))))) =
      ((1 / ((g₀ : ℝ) + 1)) * ((r + 1) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))))) * logHeight (fun l => z.val (ξ l)) +
        ((1 / ((g₀ : ℝ) + 1)) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)))) * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + ((1 / ((g₀ : ℝ) + 1)) * ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))) * (finrank ℚ F : ℝ) := by
    ring
  have t1 := mul_le_mul_of_nonneg_right hα1 h_step_137
  have t2 := mul_le_mul_of_nonneg_right hα2 h_step_3871
  have aux_sym_9222 := mul_le_mul_of_nonneg_right hα3 aux_sym_6653
  have hB' : (12 : ℝ) ≤ G' g := by exact_mod_cast hB
  have aux_sym_8421 : 3 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) ≤ (G' g / 4 : ℝ) * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := mul_le_mul_of_nonneg_right (by linarith) h_step_3871
  have hC' : (4 : ℝ) * ((finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ)) ≤ (G' (g + finrank ℚ F) : ℝ) := by
    exact_mod_cast hC
  have aux_sym_9739 : (finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      (G' (g + finrank ℚ F) / 4 : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    have h_step_12493 : (finrank ℚ F : ℝ) ≤ (finrank ℚ F : ℝ) * (1 + Real.log |(discr F : ℝ)|) := le_mul_of_one_le_right aux_sym_6653 h_step_30822
    have hle : (finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ) ≤ (G' (g + finrank ℚ F) / 4 : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_right hle (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    rw [add_mul] at this
    linarith
  linarith

end AuxNs3019.AuxNs3294.AuxNs3816
