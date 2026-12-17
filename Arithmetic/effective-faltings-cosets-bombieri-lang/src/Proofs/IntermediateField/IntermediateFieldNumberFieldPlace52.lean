module
public import Proofs.Derivation.DerivationMvpolyMatrix
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyMem3
public import Proofs.NumberField.NumberFieldPlaceLogNe
public import Proofs.NumberField.NumberFieldFinrankLogLt
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq25

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs5464
open aux_sym_4157 Module MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.AuxNs370 aux_sym_5167.V.AuxNs289
open aux_sym_5167.V.aux_sym_6479.AuxNs3730.AuxNs207
open Fintype (card)

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : aux_sym_9536 g y x)
    (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, aux_sym_6714 hb hg, he⟩

private theorem aux_sym_3880 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : AuxNs6360 g w x)
    (hg : g ≤ g') : AuxNs6360 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := h
  exact ⟨a, b, aux_sym_6714 ha hg, aux_sym_6714 hb hg, h0, he⟩

private theorem iff_of_ring_hom_lem_12 {σ A K : Type} [CommRing A] [CommRing K] (f : A →+* K)
    (hf : Function.Injective f) (e : ℕ) (t : σ → A) : aux_sym_6190 e (fun i => f (t i)) ↔ aux_sym_6190 e t := by
  have key : ∀ H : MvPolynomial σ ℤ, aeval (fun i => f (t i)) H = f (aeval t H) := fun H => by
    induction H using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp]
  constructor
  · rintro ⟨H, h0, hb, he⟩
    exact ⟨H, h0, hb, hf (by rw [← key, he, map_zero])⟩
  · rintro ⟨H, h0, hb, he⟩
    exact ⟨H, h0, hb, by rw [key, he, map_zero]⟩

private theorem iff_of_ring_hom_lem_31 {τ A K : Type} [CommRing A] [CommRing K] (f : A →+* K)
    (hf : Function.Injective f) (g : ℕ) (y : τ → A) (x : A) :
    aux_sym_9536 g (fun i => f (y i)) (f x) ↔ aux_sym_9536 g y x := by
  unfold aux_sym_9536
  rw [← iff_of_ring_hom_lem_12 f hf]
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [this]

private theorem of_intermediate_field_lem_58 {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {ι ι' : Type} {u : ι → K}
    {v : ι' → K} (hu : AlgebraicIndependent ℚ u) (h_step_42448 : ∀ i, u i ∈ κ) (aux_sym_6589 : AlgebraicIndependent κ v) :
    AlgebraicIndependent ℚ (Sum.elim u v) := by
  have h := hu.sumElim_of_tower (S := κ) (y := v) (by rintro _ ⟨i, rfl⟩; exact ⟨⟨u i, h_step_42448 i⟩, rfl⟩) aux_sym_6589
  have h' := h.comp (Equiv.sumComm ι ι') (Equiv.injective _)
  convert h' using 1
  funext i
  cases i <;> rfl

private def intermediateFieldRingHomComapDef {K : Type} [Field K] [CharZero K] (A : IntermediateField ℚ K) (z : AuxStruct13 K ℚ) : AuxStruct13 A ℚ where
  A := z.A.comap (A.val : A →+* K)
  φ := z.φ.comp (((A.val : A →+* K).comp (z.A.comap (A.val : A →+* K)).subtype).codRestrict z.A fun x => x.2)

private theorem eq_of_intermediate_field_lem_8 {K : Type} [Field K] [CharZero K] (A : IntermediateField ℚ K) (z : AuxStruct13 K ℚ) (x : A) :
    (intermediateFieldRingHomComapDef A z).val x = z.val x := by
  classical
  unfold AuxStruct13.val
  by_cases h : (x : K) ∈ z.A
  · have h' : x ∈ (intermediateFieldRingHomComapDef A z).A := h
    simp only [h, h', ↓reduceDIte]
    rfl
  · have h' : x ∉ (intermediateFieldRingHomComapDef A z).A := h
    simp only [h, h', ↓reduceDIte]

private theorem aux_ne_lem_254 (aux_sym_5528 : placeIdealDef_3) {x : ℚ} (hx : x ≠ 0) :
    {q : Nat.Primes | aux_sym_5179 (some q) x ≠ 1}.Finite := by
  obtain ⟨e, he⟩ := aux_sym_5528
  have h : (Function.mulSupport fun w : NumberField.FinitePlace ℚ => w x).Finite :=
    NumberField.FinitePlace.hasFiniteMulSupport hx
  have h_step_10179 : {q : Nat.Primes | aux_sym_5179 (some q) x ≠ 1} =
      e.symm ⁻¹' Function.mulSupport fun w : NumberField.FinitePlace ℚ => w x := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.mem_mulSupport, (he (e.symm q)).2 x,
      Equiv.apply_symm_apply]
  rw [h_step_10179]
  exact h.preimage e.symm.injective.injOn

private theorem aux_sym_7553 {X : AuxStruct121} {g g' : ℕ} (h : X.AuxNs32 g) (hg : g ≤ g') : X.AuxNs32 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => aux_sym_10705 (h.size.1 j) hg,
    fun l => aux_sym_10705 (h.size.2.1 l) hg, fun i => aux_sym_10705 (h.size.2.2 i) hg⟩

private theorem aux_lem_22205 {σ : Type} {e e' : ℕ} {r r' : ℝ} {t : σ → ℚ} (h : mvpolyDef_257 e r t) (he : e ≤ e')
    (hr : r ≤ r') : mvpolyDef_257 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem aux_lem_29941 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((aux_lem_6251 G hG).2.2.2.1 i j b b hij le_rfl)

private theorem aux_lem_10809 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  ((aux_lem_6251 G hG).2.2.2.2.1 i b x y hx hy).1

private theorem aux_lem_16789 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  ((aux_lem_6251 G hG).2.2.2.2.1 i b x y hx hy).2.1

private theorem aux_le_lem_1567 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b :=
  ((aux_lem_6251 G hG).2.2.2.2.1 i b x y hx hy).2.2.1

private theorem aux_lem_18281 {G G' : ℕ → ℕ} (h_step_39252 : auxDef_9063) (hV : aux_sym_5167.V.AuxNs1934.AuxNs1781 G) (hL : Lift G G')
    {X : AuxStruct121} {g : ℕ} {J : ℝ} (hd : X.aux_decl_607 G' g J) {k aux_sym_533 : ℕ} (hk : k ≤ 95) (hg : g ≤ aux_sym_533)
    (h_step_52882 : aux_sym_533 ≤ G^[k] g) : X.AuxNs1374 aux_sym_533 (G aux_sym_533) J := by
  have hG := hL.1
  have h_step_27164 := aux_lem_6251 G hG
  have hd' : X.aux_decl_607 G (G aux_sym_533) J := by
    refine h_step_39252 G G' X g (G aux_sym_533) (k + 1) J hG ?_ ?_ ?_ hd
    · exact hg.trans (h_step_27164.1 aux_sym_533).le
    · rw [Function.iterate_succ_apply']
      exact hG.1 h_step_52882
    · intro b _
      exact (h_step_27164.2.2.2.1 (k + 1 + 3) 99 b b (by omega) le_rfl).trans (hL.2 b)
  obtain ⟨-, -, h_step_26619, hgen⟩ := (hV X (G aux_sym_533) J).1 hd'
  obtain ⟨hsize, h_step_3968, -⟩ := hd
  have aux_sym_5952 : 0 ≤ J := le_trans (Nat.cast_nonneg _) h_step_26619.1
  refine ⟨aux_sym_7553 hsize hg, ⟨fun l => ?_, fun i => ?_⟩, h_step_26619, hgen⟩
  · exact (h_step_3968.1 l).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) aux_sym_5952)
  · exact (h_step_3968.2 i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) aux_sym_5952)

private theorem option_injective_lem_3 (m s : ℕ) : Function.Injective
    (fun o : Option (Fin m ⊕ Fin s) => o.elim (Sum.inl none) (Sum.elim (fun i => Sum.inl (some i)) Sum.inr) :
      Option (Fin m ⊕ Fin s) → Option (Fin m) ⊕ Fin s) := by
  rintro (_ | (i | i)) (_ | (i' | i')) h <;> simp_all

private theorem aux_le_lem_8981 {a S M J p g₂ γ : ℝ} (ha : 0 ≤ a) (hp1 : 1 ≤ p) (h_step_35628 : 0 ≤ J)
    (aux_sym_3331 : 3 * p * p * a ≤ M) (h_step_14827 : 3 * p * a ≤ g₂) (h_step_37880 : 0 < g₂) (hSM : S * M ≤ γ * J) (hγ : γ ≤ p)
    (h_step_52482 : 0 < M) (h_step_19980 : M ≤ J) : a * (1 + 1 / g₂ * J + S) ≤ J / p := by
  have hp : 0 < p := by linarith
  have t1 : a * p * 3 ≤ J := by nlinarith [mul_nonneg ha hp.le]
  have t2 : a * (1 / g₂ * J) * p * 3 ≤ J := by
    have e : a * (1 / g₂ * J) * p * 3 = (3 * p * a) / g₂ * J := by field_simp
    rw [e]
    exact mul_le_of_le_one_left h_step_35628 ((div_le_one h_step_37880).2 h_step_14827)
  have aux_sym_9222 : a * S * p * 3 ≤ J := by
    have aux_sym_5336 : 3 * a * p * (S * M) ≤ 3 * a * p * (γ * J) :=
      mul_le_mul_of_nonneg_left hSM (by positivity)
    have aux_sym_5555 : 3 * a * p * (γ * J) ≤ 3 * a * p * (p * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ h_step_35628) (by positivity)
    have aux_sym_3657 : 3 * a * p * (p * J) ≤ M * J := by nlinarith
    have : a * S * p * 3 * M ≤ J * M := by nlinarith
    exact le_of_mul_le_mul_right this h_step_52482
  rw [le_div_iff₀ hp]
  nlinarith

theorem aux_lem_24068 : auxDef_8182 := by
  intro h_step_39252 hDE h_step_3064 h_step_40482 G G' hL hS hV hC h_step_33053 h_step_18235 X b g t D J τ h_step_47722 hind h_step_51338 hD hτ
  classical
  have hG : aux_sym_8606 G := hL.1
  have h_step_27164 := aux_lem_6251 G hG
  obtain ⟨hsize, h_step_3968, g', hg', h_step_26619, h_step_20195⟩ := id h_step_47722
  have h_step_35628 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) h_step_26619.1
  have h_step_8896 : ∀ w k, τ w k ≠ 0 := by
    intro w k h
    apply (hτ w).1
    unfold aux_sym_7846
    exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [h]
  rcases Nat.eq_zero_or_pos b with rfl | aux_sym_989
  · have h0 : ∀ w, logDef_105 X D (τ w) w = 0 := by
      intro w
      have h1 : aux_sym_7846 D (τ w) = 1 := by
        unfold aux_sym_7846
        exact Matrix.det_isEmpty
      cases w <;> simp [logDef_105, h1, aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_lem_319, aux_sym_5179]
    simp only [h0]
    refine ⟨by simp, ?_⟩
    rw [finsum_zero]
    positivity
  have aux_sym_514 : X.m + X.s + card X.γ + card X.ι + X.s ≤ g := by simpa [Fintype.card_sum] using hsize.card_le
  have hbs : b ≤ X.s := by
    have h1 := hind.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg] at h1
    simpa using h1
  have hgg' : g ≤ g' := hg'
  let aux_sym_5432 : AuxNs1828 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hsize.indep }
  have h_step_15435 : ∀ k, X.c k ∈ X.κ := fun k => by
    rw [hsize.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
  let aux_sym_5154 : Fin X.m ⊕ Fin b → X.K := Sum.elim (X.c ∘ X.j) t
  have h_step_15471 : AlgebraicIndependent ℚ aux_sym_5154 :=
    of_intermediate_field_lem_58 X.κ (by exact hsize.indep.comp Sum.inl Sum.inl_injective) (fun i => h_step_15435 _) hind
  let aux_sym_10280 : AuxNs1828 := { K := X.K, τ := Fin X.m ⊕ Fin b, y := aux_sym_5154, indep := h_step_15471 }
  have h_step_44361 : ∀ x : X.K, aux_sym_9536 g X.y x → aux_sym_5432.AuxStruct302 g (fun o : Option (Fin X.m ⊕ Fin b) => o.elim x aux_sym_5154) := by
    intro x hx
    refine ⟨?_, ?_, ?_⟩
    · show card (Fin X.m ⊕ Fin X.s) ≤ g
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (_ | (i | i))
      · exact hx
      · exact hsize.size.1 _
      · exact h_step_51338 i
  have h_step_55273 : ∀ k, aux_sym_9536 (G g) aux_sym_5154 (X.c k) := by
    intro k
    apply hS.2.2.1 aux_sym_5432 g (Option (Fin X.m ⊕ Fin b)) _ (h_step_44361 _ (hsize.size.1 k))
    intro hz
    have hu : AlgebraicIndependent ℚ (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) := by
      have := hz.comp (fun o : Option (Fin X.m) => o.map Sum.inl) (Option.map_injective Sum.inl_injective)
      convert this using 1
      funext o
      cases o <;> rfl
    have aux_sym_3246 := of_intermediate_field_lem_58 X.κ hu (by rintro (_ | i) <;> exact h_step_15435 _) X.basis.1
    obtain ⟨H, h0, -, he⟩ := hsize.size.1 k
    have h_step_50504 := aux_sym_3246.comp _ (option_injective_lem_3 X.m X.s)
    have hcomp : (Sum.elim (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) X.T) ∘
        (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (Sum.inl none) (Sum.elim (fun i => Sum.inl (some i)) Sum.inr)) =
        fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y := by
      funext o
      rcases o with _ | (i | i) <;> rfl
    rw [hcomp] at h_step_50504
    have aux_sym_5944 : AlgebraicIndependent ℤ (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y) :=
      h_step_50504.restrictScalars (R := ℤ) (by exact Int.cast_injective)
    exact h0 ((algebraicIndependent_iff.1 aux_sym_5944) H he)
  have aux_sym_9582 : ∀ k, aux_sym_9536 (G g) aux_sym_5154 (t k) := by
    intro k
    apply hS.2.2.1 aux_sym_5432 g (Option (Fin X.m ⊕ Fin b)) _ (h_step_44361 _ (h_step_51338 k))
    intro hz
    exact absurd (hz.injective (a₁ := none) (a₂ := some (Sum.inr k)) rfl) (by simp)

  have h_step_51812 : gen (Sum.elim X.c t) = intermediateFieldDef_48 X.κ t := by
    unfold gen intermediateFieldDef_48
    rw [Set.Sum.elim_range, IntermediateField.adjoin_union, hsize.base]
  have h_step_1308 : ∀ x : X.K, x ∈ intermediateFieldDef_48 X.κ t → aux_sym_9536 g X.y x → aux_sym_9536 (G (G g)) aux_sym_5154 x := by
    intro x hxA hx
    have hq := hS.2.2.2.2.1 aux_sym_5432 g (X.γ ⊕ Fin b) (Sum.elim X.c t) x
      ⟨by show card (Fin X.m ⊕ Fin X.s) ≤ g; simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by rintro (k | k); exacts [hsize.size.1 k, h_step_51338 k]⟩ hx (h_step_51812 ▸ hxA)
    exact (hS.2.1 aux_sym_10280 (G g) (X.γ ⊕ Fin b)).1 (Sum.elim X.c t) x
      (by rintro (k | k); exacts [h_step_55273 k, aux_sym_9582 k]) hq
  let A := intermediateFieldDef_48 X.κ t
  have : CharZero A := (A.val : A →+* X.K).charZero
  let κ' := X.κ.comap A.val
  let t' : Fin b → A := fun k => ⟨t k, aux_mem_lem_1258 X.κ t k⟩
  have htop : IntermediateField.adjoin κ' (Set.range t') = ⊤ := intermediate_field_comap_eq_lem X.κ t
  have h_step_5858 : AlgebraicIndependent κ' t' := comap_lem_37 X.κ t hind
  have halg : Algebra.IsAlgebraic (Algebra.adjoin κ' (Set.range t')) A := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  have hbasis : IsTranscendenceBasis κ' t' := (h_step_5858.isTranscendenceBasis_iff_isAlgebraic).2 halg
  obtain ⟨D', h_step_20501, h_step_35907⟩ := hDE A κ' b t' hbasis
  have hres : ∀ a (x : A), ((D' a x : A) : X.K) = D a (x : X.K) :=
    h_step_3064 A X.K (A.val : A →+* X.K) κ' X.κ b t' D' D hbasis (fun _ hx => hx) ⟨h_step_20501, h_step_35907⟩ hD
  have aux_sym_5417 : ∀ u : Fin b → A, ((aux_sym_7846 D' u : A) : X.K) = aux_sym_7846 D fun k => (u k : X.K) := by
    intro u
    unfold aux_sym_7846
    rw [show ((Matrix.det (Matrix.of fun a i => D' a (u i) / u i) : A) : X.K) =
      (A.val : A →+* X.K) (Matrix.det (Matrix.of fun a i => D' a (u i) / u i)) from rfl, RingHom.map_det]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀]
    exact congrArg₂ (· / ·) (hres a (u i)) rfl
  have h_step_48565 : ∀ {ι : Type} (u : ι → A) (x : A), x ∈ gen u ↔ (x : X.K) ∈ gen (fun i => (u i : X.K)) := by
    intro ι u x
    have aux_sym_5060 : (gen u).map A.val = gen (fun i => (u i : X.K)) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    rw [← aux_sym_5060, IntermediateField.mem_map]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      rwa [← Subtype.ext hyx]
  let c' : X.γ → A := fun k => ⟨X.c k, (le_sup_left : X.κ ≤ A) (h_step_15435 k)⟩
  have hbase : κ' = gen c' := by
    ext x
    rw [h_step_48565]
    change (x : X.K) ∈ X.κ ↔ _
    rw [hsize.base]
  let Y : AuxStruct16 :=
    { K := A, κ := κ'
      fld_2344 := ⟨Finset.univ.image c', by rw [hbase, Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
      fg := ⟨Finset.univ.image t', by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, htop]⟩
      s := b, T := t', basis := hbasis, D := D', vertical := h_step_20501, dual := h_step_35907 }
  let y' : Fin X.m ⊕ Fin b → A := Sum.elim (c' ∘ X.j) t'
  have aux_sym_2965 : ∀ n (x : A), aux_sym_9536 n y' x ↔ aux_sym_9536 n aux_sym_5154 (x : X.K) := by
    intro n x
    rw [← iff_of_ring_hom_lem_31 (A.val : A →+* X.K) (A.val : A →+* X.K).injective n y' x]
    have hy : (fun i => (A.val : A →+* X.K) (y' i)) = aux_sym_5154 := by
      funext i
      rcases i with i | i <;> rfl
    rw [hy]
    rfl
  have aux_sym_9303 : g ≤ G g := (h_step_27164.1 g).le
  have h2g : g + g ≤ G^[2] g := aux_lem_29941 hG (aux_lem_10809 hG (i := 0) le_rfl le_rfl) (by norm_num)
  have h_step_35680 : G g ≤ G^[2] g := aux_lem_29941 hG (i := 1) le_rfl (by norm_num)
  have h_step_28800 : AuxNs302 (G^[2] g) Y y' c' t' :=
    { indep := by
        apply AlgebraicIndependent.of_comp A.val
        convert h_step_15471 using 1
        funext i
        rcases i with i | i <;> rfl
      base := hbase
      top := by
        refine eq_top_iff.2 fun x _ => (h_step_48565 _ x).2 ?_
        have h1 : (fun i => ((Sum.elim c' t' i : A) : X.K)) = Sum.elim X.c t := by
          funext i
          rcases i with i | i <;> rfl
        rw [h1, h_step_51812]
        exact x.2
      card_le := by
        show card (Fin X.m ⊕ Fin b) + card X.γ + card (Fin b) + b ≤ G^[2] g
        simp only [Fintype.card_sum, Fintype.card_fin]
        omega
      size := ⟨fun k => (aux_sym_2965 _ _).2 (aux_sym_10705 (h_step_55273 k) h_step_35680),
        fun l => (aux_sym_2965 _ _).2 (aux_sym_10705 (aux_sym_9582 l) h_step_35680), fun i => (aux_sym_2965 _ _).2 (aux_sym_10705 (aux_sym_9582 i) h_step_35680)⟩ }

  have hg3 : g ≤ G^[3] g := aux_lem_29941 hG (i := 0) le_rfl (by norm_num)
  have h_step_28395 : g ≤ G^[4] g := aux_lem_29941 hG (i := 0) le_rfl (by norm_num)
  have h_step_45095 : G g ≤ G^[3] g := aux_lem_29941 hG (i := 1) le_rfl (by norm_num)
  have h_step_14939 : ∀ x : A, aux_sym_9536 (G^[3] g) aux_sym_5154 (x : X.K) → aux_sym_9536 (G^[5] g) X.y (x : X.K) := by
    intro x hx
    have hq := hS.2.2.2.2.1 aux_sym_10280 (G^[3] g) (X.γ ⊕ Fin b) (Sum.elim X.c t) (x : X.K)
      ⟨by show card (Fin X.m ⊕ Fin b) ≤ G^[3] g; simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by rintro (k | k); exacts [aux_sym_10705 (h_step_55273 k) h_step_45095, aux_sym_10705 (aux_sym_9582 k) h_step_45095]⟩ hx
        (by rw [h_step_51812]; exact x.2)
    exact (hS.2.1 aux_sym_5432 (G^[4] g) (X.γ ⊕ Fin b)).1 (Sum.elim X.c t) (x : X.K)
      (by rintro (k | k); exacts [aux_sym_10705 (hsize.size.1 k) h_step_28395, aux_sym_10705 (h_step_51338 k) h_step_28395]) hq
  let aux_sym_9070 := Set.range τ
  have h_step_39743 := hC aux_sym_5432 g (by show card (Fin X.m ⊕ Fin X.s) ≤ g; simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have h_step_19817 : aux_sym_9070.Finite := by
    refine (Set.Finite.pi (t := fun _ : Fin b => {f | aux_sym_9536 g aux_sym_5432.y f}) fun _ => h_step_39743.1).subset ?_
    rintro _ ⟨w, rfl⟩ k -
    exact ((hτ w).2 k).2
  have : Fintype aux_sym_9070 := h_step_19817.fintype
  have h_step_21567 : card aux_sym_9070 ≤ G^[2] g := by
    have : Finite {f | aux_sym_9536 g aux_sym_5432.y f} := h_step_39743.1.to_subtype
    have h1 : Nat.card aux_sym_9070 ≤ Nat.card (Fin b → {f | aux_sym_9536 g aux_sym_5432.y f}) := by
      refine Nat.card_le_card_of_injective (fun β k => ⟨β.1 k, ?_⟩) ?_
      · obtain ⟨w, hw⟩ := β.2
        rw [← hw]
        exact ((hτ w).2 k).2
      · intro β β' h
        apply Subtype.ext
        funext k
        exact congrArg Subtype.val (congrFun h k)
    have e1 : Nat.card (Fin b → {f | aux_sym_9536 g aux_sym_5432.y f}) = {f | aux_sym_9536 g aux_sym_5432.y f}.ncard ^ b := by
      rw [Nat.card_fun, Nat.card_coe_set_eq]
      simp
    have e2 : Nat.card aux_sym_9070 = card aux_sym_9070 := Nat.card_eq_fintype_card
    rw [e1, e2] at h1
    calc card aux_sym_9070 ≤ {f | aux_sym_9536 g aux_sym_5432.y f}.ncard ^ b := h1
      _ ≤ G g ^ b := Nat.pow_le_pow_left h_step_39743.2 b
      _ ≤ G^[2] g := aux_le_lem_1567 hG (i := 1) le_rfl (by show b ≤ G g; omega)
  let ξ : aux_sym_9070 → Fin b → A := fun β k => ⟨β.1 k, by obtain ⟨w, hw⟩ := β.2; rw [← hw]; exact ((hτ w).2 k).1⟩
  have h_step_56110 : ∀ β i, aux_sym_9536 (G^[2] g) y' (ξ β i) := by
    intro β i
    obtain ⟨w, hw⟩ := β.2
    rw [aux_sym_2965]
    show aux_sym_9536 (G^[2] g) aux_sym_5154 (β.1 i)
    rw [← hw]
    exact h_step_1308 _ ((hτ w).2 i).1 ((hτ w).2 i).2
  have h_step_29169 : ∀ β, ((aux_sym_7846 Y.D (ξ β) : A) : X.K) = aux_sym_7846 D β.1 := fun β => aux_sym_5417 (ξ β)
  have h_step_40222 : ∀ β, aux_sym_7846 Y.D (ξ β) ≠ 0 := by
    intro β h
    obtain ⟨w, hw⟩ := β.2
    apply (hτ w).1
    have := h_step_29169 β
    rw [h] at this
    simpa [hw] using this.symm
  obtain ⟨𝒢, h𝒢, hgate⟩ := h_step_18235 (G^[2] g) Y (Fin X.m ⊕ Fin b) X.γ (Fin b) y' c' t' h_step_28800 aux_sym_989 aux_sym_9070 ξ h_step_21567
    h_step_56110 h_step_40222
  let z' := intermediateFieldRingHomComapDef A X.z
  have h_step_17805 : ∀ x : A, z'.val x = X.z.val x := eq_of_intermediate_field_lem_8 A X.z
  have hR1 : X.AuxNs1374 (G^[5] g) (G (G^[5] g)) J :=
    aux_lem_18281 h_step_39252 hV hL h_step_47722 (k := 5) (by norm_num) (aux_lem_29941 hG (i := 0) le_rfl (by norm_num)) le_rfl
  have h_step_49090 : X.AuxNs1374 (G^[7] g) (G (G^[7] g)) J :=
    aux_lem_18281 h_step_39252 hV hL h_step_47722 (k := 7) (by norm_num) (aux_lem_29941 hG (i := 0) le_rfl (by norm_num)) le_rfl
  have h_step_42318 : ∀ f ∈ 𝒢, aux_sym_9536 (G^[5] g) X.y (f : X.K) := fun f hf => h_step_14939 f ((aux_sym_2965 _ _).1 (h𝒢.2 f hf))
  have h_step_40671 : ∀ x : ℚ, 0 ≤ ht x := fun x => ((aux_sym_9712.1 ℚ).2.2 x x).1
  set g2 : ℕ := 3 * (g' + 1) * (g' + 1) * G (G^[7] g) + G (G^[5] g) + 1 with h_step_46209
  have h_step_22220 : G (G^[7] g) ≤ G^[8] g' := h_step_27164.2.2.2.1 8 8 g g' le_rfl hgg'
  have h1 : g' + 1 ≤ G^[8] g' := aux_lem_29941 hG (i := 1) (h_step_27164.1 g') (by norm_num)
  have h3 : 3 ≤ G^[8] g' := aux_lem_29941 hG (i := 3) (le_trans (by norm_num) (h_step_27164.2.2.2.2.2.1 g')) (by norm_num)
  have aux_sym_5044 : 3 * (g' + 1) ≤ G^[9] g' := aux_lem_16789 hG h3 h1
  have aux_sym_8842 : 3 * (g' + 1) * (g' + 1) ≤ G^[10] g' := aux_lem_16789 hG aux_sym_5044 (aux_lem_29941 hG h1 (by norm_num))
  have aux_sym_2909 : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) ≤ G^[11] g' :=
    aux_lem_16789 hG aux_sym_8842 (aux_lem_29941 hG h_step_22220 (by norm_num))
  have aux_sym_5308 : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) + G (G^[5] g) ≤ G^[12] g' :=
    aux_lem_10809 hG aux_sym_2909 (show G^[6] g ≤ G^[11] g' from h_step_27164.2.2.2.1 6 11 g g' (by norm_num) hgg')
  have aux_sym_3652 : g2 ≤ G^[13] g' := aux_lem_10809 hG aux_sym_5308 (aux_lem_29941 hG (le_trans (by omega) h1) (by norm_num))
  have h_step_13018 : G g2 ≤ G' g' :=
    (show G g2 ≤ G^[14] g' from (hG.1 aux_sym_3652).trans_eq (Function.iterate_succ_apply' G 13 g').symm).trans
      ((h_step_27164.2.2.2.1 14 99 g' g' (by norm_num) le_rfl).trans (hL.2 g'))
  have hN : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) ≤ G' g' :=
    (aux_lem_29941 hG aux_sym_2909 (by norm_num : 11 ≤ 99)).trans (hL.2 g')
  have aux_sym_1374 : G (G^[7] g) ≤ G' g := (show G^[8] g ≤ G^[99] g from h_step_27164.2.2.2.1 8 99 g g (by norm_num) le_rfl).trans (hL.2 g)
  have h_step_52537 : G^[2] g ≤ G (G^[5] g) := show G^[2] g ≤ G^[6] g from aux_lem_29941 hG le_rfl (by norm_num)
  have hδ : (1 : ℝ) ≤ (G (G^[5] g) : ℝ) * (1 / ((g : ℝ) + 1)) := by
    have : g + 1 ≤ G (G^[5] g) :=
      show g + 1 ≤ G^[6] g from aux_lem_29941 hG (i := 1) (h_step_27164.1 g) (by norm_num)
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast this
  have h_step_37880 : (0 : ℝ) < g2 := by positivity
  have hr : (1 : ℝ) ≤ g2 * (1 / (g2 : ℝ)) := by rw [mul_one_div_cancel h_step_37880.ne']
  have h_step_49924 : G (G^[5] g) + finrank ℚ ℚ ≤ g2 := by rw [Module.finrank_self]; omega
  have h_step_2847 : ∀ f ∈ 𝒢, f ∈ z'.A := fun f hf =>
    show (f : X.K) ∈ X.z.A from hR1.2.2.2 (f : X.K) (aux_sym_10705 (h_step_42318 f hf) (h_step_27164.1 _).le)
  have hdisc : (G g2 : ℝ) * (1 + Real.log |((NumberField.discr ℚ : ℤ) : ℝ)|) ≤ J := by
    rw [NumberField.discr_rat]
    simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_one]
    exact (Nat.cast_le.2 h_step_13018).trans h_step_26619.1
  have hconst : ∀ j, (G g2 : ℝ) * ht (z'.val (c' j)) ≤ J := fun j => by
    rw [h_step_17805]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_13018) (h_step_40671 _)).trans (h_step_26619.2 j)
  have h_step_40993 : ∀ f ∈ 𝒢, ht (z'.val f) ≤ (G (G^[5] g) : ℝ) * J := fun f hf => by
    rw [h_step_17805]
    exact ((hV X _ J).2 hR1 _ (h_step_42318 f hf)).2.1
  have hgate' := hgate (G (G^[5] g)) (1 / ((g : ℝ) + 1)) (G (G^[5] g)) h_step_52537 hδ le_rfl ℚ g2 (1 / (g2 : ℝ)) h_step_49924
    hr z' J h_step_2847 hdisc hconst h_step_40993

  have h_step_51702 : ¬ mvpolyDef_257 (G (G (G^[5] g))) (1 / (g2 : ℝ) * J) fun i => z'.val (Y.T i) := by
    intro hrel
    have h_step_49645 : mvpolyDef_257 (G^[7] g) (1 / (g2 : ℝ) * J) (X.z.val ∘ t) := by
      have : (fun i => z'.val (Y.T i)) = X.z.val ∘ t := funext fun i => h_step_17805 (t' i)
      rw [this] at hrel
      exact hrel
    have h_step_27571 := h_step_33053 X (G^[7] g) b t (1 / (g2 : ℝ) * J) J h_step_49090 hind
      (fun k => aux_sym_10705 (h_step_51338 k) (aux_lem_29941 hG (i := 0) le_rfl (by norm_num))) h_step_49645
    apply h_step_20195
    right
    refine aux_lem_22205 h_step_27571 aux_sym_1374 ?_
    have ha : (0 : ℝ) ≤ (G (G^[7] g) : ℝ) := Nat.cast_nonneg _
    have hS0 : (0 : ℝ) ≤ ∑ k, ht (X.z.val (X.c k)) := Finset.sum_nonneg fun k _ => h_step_40671 _
    have hp : (0 : ℝ) < (g' : ℝ) + 1 := by positivity
    have hp1 : (1 : ℝ) ≤ (g' : ℝ) + 1 := by simp
    have aux_sym_3331 : 3 * ((g' : ℝ) + 1) * ((g' : ℝ) + 1) * (G (G^[7] g) : ℝ) ≤ (G' g' : ℝ) := by exact_mod_cast hN
    have h_step_14827 : 3 * ((g' : ℝ) + 1) * (G (G^[7] g) : ℝ) ≤ g2 := by
      have : 3 * (g' + 1) * G (G^[7] g) ≤ g2 := by
        rw [h_step_46209]
        nlinarith [Nat.zero_le (G (G^[7] g)), Nat.zero_le g']
      exact_mod_cast this
    have hSM : (∑ k, ht (X.z.val (X.c k))) * (G' g' : ℝ) ≤ card X.γ * J := by
      rw [Finset.sum_mul]
      calc ∑ k, ht (X.z.val (X.c k)) * (G' g' : ℝ) ≤ ∑ _k : X.γ, J :=
            Finset.sum_le_sum fun k _ => by rw [mul_comm]; exact h_step_26619.2 k
        _ = card X.γ * J := by simp
    have hγ : (card X.γ : ℝ) ≤ (g' : ℝ) + 1 := by exact_mod_cast (by omega : card X.γ ≤ g' + 1)
    have h_step_52482 : (0 : ℝ) < (G' g' : ℝ) := by
      have : 0 < G' g' := lt_of_le_of_lt (Nat.zero_le g') ((h_step_27164.1 g').trans_le
        (((h_step_27164.2.2.2.1 1 99 g' g' (by norm_num) le_rfl)).trans (hL.2 g')))
      exact_mod_cast this
    have h_step_19980 : (G' g' : ℝ) ≤ J := h_step_26619.1
    exact aux_le_lem_8981 ha hp1 h_step_35628 aux_sym_3331 h_step_14827 h_step_37880 hSM hγ h_step_52482 h_step_19980
  let aux_sym_10603 : aux_sym_9070 → ℚ := fun β => z'.val (aux_sym_7846 Y.D (ξ β))
  let u : aux_sym_9070 → Fin b → ℚ := fun β i => z'.val (ξ β i)
  let cidx : Option Nat.Primes → aux_sym_9070 := fun w => ⟨τ w, w, rfl⟩
  have hu0 : ∀ β k, u β k ≠ 0 := by
    intro β k
    obtain ⟨w, hw⟩ := β.2
    show z'.val (ξ β k) ≠ 0
    rw [h_step_17805]
    show X.z.val (β.1 k) ≠ 0
    rw [← hw]
    exact ((hV X _ J).2 hR1 _ (aux_sym_10705 ((hτ w).2 k).2
      (aux_lem_29941 hG (i := 0) le_rfl (by norm_num)))).1 (h_step_8896 w k)
  have h_step_9721 : ∀ w, aux_sym_10603 (cidx w) = X.z.val (aux_sym_7846 D (τ w)) := fun w => by
    show z'.val _ = _
    rw [h_step_17805, h_step_29169]
  have hu : ∀ w k, u (cidx w) k = X.z.val (τ w k) := fun w k => h_step_17805 _
  have h_step_12338 : ∀ w, logDef_105 X D (τ w) w = Real.log (aux_sym_5179 w (aux_sym_10603 (cidx w))) -
      w.elim 0 fun q => if ∃ k, aux_sym_5179 w (u (cidx w) k) ≠ 1 then Real.log (q : ℕ) else 0 := by
    intro w
    simp only [logDef_105, h_step_9721, hu]
  obtain ⟨a, b', hsum⟩ := aux_lem_15113 h_step_40482 aux_sym_9070 (Fin b) aux_sym_10603 u hu0 cidx
  refine ⟨?_, ?_⟩
  · let aux_sym_5369 : aux_sym_9070 → Set Nat.Primes := fun β => {q | aux_sym_10603 β ≠ 0 ∧ aux_sym_5179 (some q) (aux_sym_10603 β) ≠ 1}
    have aux_sym_2568 : ∀ β, (aux_sym_5369 β).Finite := by
      intro β
      by_cases h : aux_sym_10603 β = 0
      · exact Set.finite_empty.subset fun q hq => hq.1 h
      · exact (aux_ne_lem_254 h_step_40482 h).subset fun q hq => hq.2
    have hF : (⋃ β, (aux_sym_5369 β ∪ ⋃ k, {q : Nat.Primes | aux_sym_5179 (some q) (u β k) ≠ 1})).Finite :=
      Set.finite_iUnion fun β => (aux_sym_2568 β).union (Set.finite_iUnion fun k => aux_ne_lem_254 h_step_40482 (hu0 β k))
    refine ((hF.image some).insert none).subset ?_
    intro w hw
    rw [Function.mem_support] at hw
    rcases w with _ | q
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨q, ?_, rfl⟩
      by_contra hq
      apply hw
      simp only [Set.mem_iUnion, Set.mem_union, not_exists, not_or, Set.mem_ofPred_eq] at hq
      obtain ⟨h1, h2⟩ := hq (cidx (some q))
      have hk : ¬ ∃ k, aux_sym_5179 (some q) (u (cidx (some q)) k) ≠ 1 := fun ⟨k, hk⟩ => h2 k hk
      rw [h_step_12338]
      simp only [Option.elim, hk, ite_false, sub_zero]
      by_cases h0 : aux_sym_10603 (cidx (some q)) = 0
      · rw [h0]
        simp [aux_sym_5179]
      · have h3 : aux_sym_5179 (some q) (aux_sym_10603 (cidx (some q))) = 1 := by
          by_contra h3
          exact h1 ⟨h0, h3⟩
        rw [h3, Real.log_one]
  · rw [finsum_congr h_step_12338]
    by_contra hlt
    have hlt' := lt_of_not_ge hlt
    apply h_step_51702
    apply hgate' a b'
    rw [Module.finrank_self, Nat.cast_one, mul_one]
    have : 1 / ((g : ℝ) + 1) * J = J / (g + 1) := by ring
    rw [this]
    refine le_trans hlt'.le (le_of_eq (Eq.trans ?_ hsum.symm))
    congr 1
    funext w
    congr
    funext q
    by_cases h : ∃ k, aux_sym_5179 w (u (cidx w) k) ≠ 1 <;> simp only [h, ↓reduceIte]

end aux_sym_5167.V.AuxNs1934.AuxNs5464
