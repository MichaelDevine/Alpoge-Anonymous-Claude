import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.NumberField.NumberFieldFinrankLog18

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938

open NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_279
open NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_279

namespace AuxNs3905
open MvPolynomial

section
variable {σ : Type}

theorem aux_sym_6714 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

theorem mvpoly_lem_307 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (i : σ) :
    aux_sym_388 (2 * g) (pderiv i P) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem aux_sym_10023 {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (f : σ → τ) :
    aux_sym_388 g (rename f P) :=
  (aux_lem_31905 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem aux_sym_6705 (i : σ) (p : MvPolynomial σ ℤ) (k : ℕ)
    (hp : p.totalDegree ≤ k + 1) : (pderiv i p).totalDegree ≤ k := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single i 1 ∈ p.support := by
    rw [MvPolynomial.mem_support_iff]; intro h; exact hm (by rw [h, zero_mul])
  have h2 := (le_totalDegree h1).trans hp
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h2
  omega

theorem mvpoly_ne_zero_lem_27 {i : σ} {p : MvPolynomial σ ℤ} (hi : i ∈ p.vars) : pderiv i p ≠ 0 := by
  classical
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
  intro h
  have hc := congrArg (fun q : MvPolynomial σ ℤ => q.coeff (m - Finsupp.single i 1)) h
  have hle : Finsupp.single i 1 ≤ m := by
    rw [Finsupp.single_le_iff]
    have := Finsupp.mem_support_iff.mp hmi
    omega
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  have hc0 : p.coeff m * (((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℤ) + 1) = 0 := hc.trans (by simp)
  rcases mul_eq_zero.mp hc0 with h' | h'
  · exact (MvPolynomial.mem_support_iff.mp hm) h'
  · have : (0 : ℤ) ≤ ((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℤ) := Int.natCast_nonneg _
    omega

theorem aeval_ne_zero_of_mvpoly_lem_19 {F : Type} [Field F] [CharZero F] (z : σ → F)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) (h : P.totalDegree = 0) : aeval z P ≠ 0 := by
  have hC := totalDegree_eq_zero_iff_eq_C.mp h
  intro hz
  rw [hC, aeval_C, eq_intCast, Int.cast_eq_zero] at hz
  exact hP (by rw [hC, hz, C_0])

theorem aux_sym_1058 {F : Type} [Field F] [CharZero F] (z : σ → F) :
    ∀ (k c : ℕ) (P : MvPolynomial σ ℤ), P ≠ 0 → P.totalDegree ≤ k → aux_sym_388 c P →
      aeval z P = 0 → ∃ Q : MvPolynomial σ ℤ, aux_sym_388 (2 ^ k * c) Q ∧ aeval z Q = 0 ∧
        ∃ j, aeval z (pderiv j Q) ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro c P hP aux_sym_8921 _ hz
    exact absurd hz (aeval_ne_zero_of_mvpoly_lem_19 z hP (Nat.le_zero.mp aux_sym_8921))
  | succ k ih =>
    intro c P hP aux_sym_8921 hb hz
    by_cases h : ∃ j, aeval z (pderiv j P) ≠ 0
    · exact ⟨P, aux_sym_6714 (Nat.le_mul_of_pos_left c (by positivity)) hb, hz, h⟩
    · push Not at h
      by_cases h0 : P.totalDegree = 0
      · exact absurd hz (aeval_ne_zero_of_mvpoly_lem_19 z hP h0)
      · have h_step_51736 := (totalDegree_eq_zero_iff σ P).not.mp h0
        push Not at h_step_51736
        obtain ⟨m, hm, i, hmi⟩ := h_step_51736
        have hi : i ∈ P.vars :=
          (mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmi⟩
        obtain ⟨Q, hQ, hQz, h_step_49126⟩ := ih (2 * c) (pderiv i P) (mvpoly_ne_zero_lem_27 hi)
          (aux_sym_6705 i P k aux_sym_8921) (mvpoly_lem_307 hb i) (h i)
        refine ⟨Q, ?_, hQz, h_step_49126⟩
        rw [pow_succ, mul_assoc]
        exact hQ
end

theorem aux_eq_zero_lem_557 {ι K : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : AlgebraicIndependent ℚ x) {H : MvPolynomial ι ℤ} (hz : aeval x H = 0) : H = 0 := by
  have h1 : aeval x (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact hz
  have h2 : map (algebraMap ℤ ℚ) H = 0 := hx (h1.trans (map_zero _).symm)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

theorem aux_lem_15362 {ι κ K : Type} [CommRing K] {g : ℕ} (e : κ ≃ ι) {y : ι → K} {x : K}
    (h : aux_sym_9536 g y x) : aux_sym_9536 g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hi : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH (rename_injective _ hi (by rw [h0, map_zero])),
    aux_sym_10023 hb _, ?_⟩
  have hc : ((fun o => o.elim x (y ∘ e)) ∘ Option.map e.symm) = fun o => o.elim x y := by
    funext o
    cases o <;> simp
  rw [aeval_rename, hc]
  exact hz


theorem mem_of_mvpoly_finset_lem (lift : AuxNs5184) (h_step_15959 : AuxNs6622) (dual : AuxNs5957.intermediateFieldDerivationDef_9)
    (ext : AuxNs5957.intermediateFieldDerivationDef_13) {G : ℕ → ℕ} (hG : aux_sym_8606 G) (aux_sym_8186 : AuxNs32.AuxNs263 G) {d b : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    {T : Finset (Fin (d + 2))} {ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ}
    (h_step_22640 : ρ 0 = X 0) (h_step_36804 : ρ 1 = X 1 - 1) (h0 : (0 : Fin (d + 2)) ∉ T)
    (h1 : (1 : Fin (d + 2)) ∉ T) (hb : ∀ i ∉ T, aux_sym_388 b (ρ i)) (het : mvpolyFinsetAevalDef_14 T ρ y)
    (hdb : d + 2 ≤ b) :
    ∃ X : AuxNs6477 d, X.AuxStruct302 (G b) X.y ∧ AuxNs3351 X.y y ∧ (∀ j, X.T j ∈ T) ∧
      Function.Injective X.T := by
  obtain ⟨K, _, _, w, htop, hspec, aux_sym_6647, hind⟩ := lift (Fin (d + 2)) F T ρ y het
  have h_step_577 := h_step_15959 (Fin (d + 2)) K F T ρ w y hspec aux_sym_6647 het
  have aux_sym_2965 := aux_sym_8186.2.2.2.2.2.2.2.2.2.1 b (Fin (d + 2)) K T ρ w (by simpa using hdb) hb h_step_577
  obtain ⟨e⟩ : Nonempty (Fin T.card ≃ T) := ⟨T.equivFin.symm⟩
  let aux_sym_3548 : Fin T.card → Fin (d + 2) := fun j => (e j : Fin (d + 2))
  have h_step_16102 : Function.Injective aux_sym_3548 := fun a b h => e.injective (Subtype.ext h)
  have h_step_7201 : AlgebraicIndependent ℚ ((fun t : T => w t) ∘ e) := hind.comp e e.injective
  have h_step_5858 : AlgebraicIndependent ℚ (w ∘ aux_sym_3548) := h_step_7201
  have h_step_45645 : ∀ l, aux_sym_9536 (G b) ((fun t : T => w t) ∘ e) (w l) :=
    fun l => aux_lem_15362 (y := fun t : T => w t) e (aux_sym_2965 l)
  have hsz' : ∀ l, aux_sym_9536 (G b) (w ∘ aux_sym_3548) (w l) := h_step_45645
  have hinj : Function.Injective w := by
    intro a c hac
    apply hy
    have := hspec (X a - X c) (by simp [hac])
    simpa [sub_eq_zero] using this
  have hw0 : w 0 = 0 := by simpa [h_step_22640] using aux_sym_6647 0 h0
  have hw1 : w 1 = 1 := by
    have := aux_sym_6647 1 h1
    rw [h_step_36804] at this
    simpa [sub_eq_zero] using this
  have halg : ∀ l, IsAlgebraic (Algebra.adjoin ℚ (Set.range (w ∘ aux_sym_3548))) (w l) := by
    intro l
    obtain ⟨H, hH, _, hz⟩ := hsz' l
    by_contra hna
    have hI : AlgebraicIndependent ℚ (fun o : Option (Fin T.card) => o.elim (w l) (w ∘ aux_sym_3548)) :=
      AlgebraicIndependent.option_iff.mpr ⟨h_step_5858, hna⟩
    exact hH (aux_eq_zero_lem_557 hI hz)
  have hbasis : IsTranscendenceBasis ℚ (w ∘ aux_sym_3548) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨h_step_5858, ?_⟩
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    set L := IntermediateField.adjoin ℚ (Set.range (w ∘ aux_sym_3548))
    have hL : ∀ l, IsAlgebraic L (w l) := fun l =>
      IntermediateField.isAlgebraic_adjoin_iff.mpr (halg l)
    have hA : Algebra.IsAlgebraic L (IntermediateField.adjoin L (Set.range w)) :=
      (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic L K).mpr
        (by rintro _ ⟨l, rfl⟩; exact hL l)
    have hle : IntermediateField.adjoin ℚ (Set.range w) ≤
        (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => IntermediateField.subset_adjoin L _ hz
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin L (Set.range w) := by
      have : x ∈ gen w := by rw [htop]; trivial
      exact hle this
    exact IntermediateField.isAlgebraic_iff.mp
      (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : IntermediateField.adjoin L (Set.range w)))
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (w ∘ aux_sym_3548) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp hbasis
  obtain ⟨D, _, h_step_46488⟩ := dual K ⊥ (Fin T.card) (w ∘ aux_sym_3548) hbot
  have h_step_4290 : ∀ i j, D i (w (aux_sym_3548 j)) = if i = j then 1 else 0 := h_step_46488
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrArg (fun δ : Derivation ℚ K K => δ ((w ∘ aux_sym_3548) j)) hc
    simpa [h_step_4290] using this
  have aux_sym_2720 : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro δ _
    have hδ : δ = ∑ i, δ ((w ∘ aux_sym_3548) i) • D i := by
      refine sub_eq_zero.mp (ext K ⊥ K (Fin T.card) (w ∘ aux_sym_3548) hbot _ ?_ ?_)
      · intro x hx
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
        exact Derivation.map_algebraMap _ q
      · intro j
        simp [h_step_4290]
    rw [hδ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_step_20432 : derivationDef_74 (Module.Basis.mk hli aux_sym_2720) (w ∘ aux_sym_3548) := by
    intro i j
    rw [Module.Basis.mk_apply]
    exact h_step_46488 i j
  let X : AuxNs6477 d := AuxNs6477.mk K T.card w aux_sym_3548 (Module.Basis.mk hli aux_sym_2720) hinj hw0 hw1 htop hbasis h_step_20432
  refine ⟨X, ?_, hspec, fun j => (e j).2, h_step_16102⟩
  show d + 2 ≤ G b ∧ ∀ i, aux_sym_9536 (G b) (w ∘ aux_sym_3548) (w i)
  exact ⟨hdb.trans (hG.aux_sym_117 b).le, hsz'⟩


theorem aux_sym_186 (lift : AuxNs5184) (h_step_15959 : AuxNs6622) (dual : AuxNs5957.intermediateFieldDerivationDef_9)
    (ext : AuxNs5957.intermediateFieldDerivationDef_13) {G : ℕ → ℕ} (hG : aux_sym_8606 G) (aux_sym_8186 : AuxNs32.AuxNs263 G) {g d b : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    (aux_sym_4448 : d + 2 ≤ g) {T : Finset (Fin (d + 2))} {ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ}
    (h_step_22640 : ρ 0 = X 0) (h_step_36804 : ρ 1 = X 1 - 1) (h0 : (0 : Fin (d + 2)) ∉ T)
    (h1 : (1 : Fin (d + 2)) ∉ T) (hb : ∀ i ∉ T, aux_sym_388 b (ρ i)) (het : mvpolyFinsetAevalDef_14 T ρ y)
    (hgb : g ≤ b) :
    (∃ (s : ℕ) (X : AuxNs6477 d), g ≤ s ∧ G^[9] s ≤ G^[10] b ∧ X.AuxStruct302 s X.y ∧ AuxNs3351 X.y y ∧
      ¬ aux_sym_6190 (G^[9] s) (y ∘ X.T)) ∨
    ∃ (t : Fin (d + 2)) (ρ' : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ), t ∈ T ∧
      ρ' 0 = X 0 ∧ ρ' 1 = X 1 - 1 ∧ (∀ i ∉ T.erase t, aux_sym_388 (G^[12] b) (ρ' i)) ∧
        mvpolyFinsetAevalDef_14 (T.erase t) ρ' y := by
  obtain ⟨X, aux_sym_9871, hspec, hT, hTi⟩ :=
    mem_of_mvpoly_finset_lem lift h_step_15959 dual ext hG aux_sym_8186 hy h_step_22640 h_step_36804 h0 h1 hb het (aux_sym_4448.trans hgb)
  have h_step_256 : G^[9] (G b) = G^[10] b := (Function.iterate_succ_apply G 9 b).symm
  by_cases hex : aux_sym_6190 (G^[10] b) (y ∘ X.T)
  · right
    obtain ⟨H, hH, h_step_53716, h_step_21811⟩ := hex
    obtain ⟨Q, hQb, hQz, j, hj⟩ :=
      aux_sym_1058 (y ∘ X.T) (G^[10] b) (G^[10] b) H hH h_step_53716.1 h_step_53716 h_step_21811
    have h_step_34892 : 2 ^ G^[10] b * G^[10] b ≤ G^[12] b :=
      hG.aux_sym_351 (hG.aux_sym_1341 le_rfl) (hG.up le_rfl (by norm_num))
    have h_step_10306 : (0 : Fin (d + 2)) ≠ X.T j := fun h => h0 (h ▸ hT j)
    have hne1 : (1 : Fin (d + 2)) ≠ X.T j := fun h => h1 (h ▸ hT j)
    refine ⟨X.T j, Function.update ρ (X.T j) (rename X.T Q), hT j, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne h_step_10306, h_step_22640]
    · rw [Function.update_of_ne hne1, h_step_36804]
    · intro i hi
      by_cases aux_sym_6565 : i = X.T j
      · subst aux_sym_6565
        rw [Function.update_self]
        exact aux_sym_6714 h_step_34892 (aux_sym_10023 hQb _)
      · rw [Function.update_of_ne aux_sym_6565]
        exact aux_sym_6714 (hG.aux_sym_582 12 b)
          (hb i fun h_step_53039 => hi (Finset.mem_erase.mpr ⟨aux_sym_6565, h_step_53039⟩))
    · constructor
      · intro i hi
        by_cases aux_sym_6565 : i = X.T j
        · subst aux_sym_6565
          rw [Function.update_self, aeval_rename]
          exact hQz
        · rw [Function.update_of_ne aux_sym_6565]
          exact het.1 i fun h_step_53039 => hi (Finset.mem_erase.mpr ⟨aux_sym_6565, h_step_53039⟩)
      · intro v aux_sym_6589 hsum
        have h_step_43950 := hsum (X.T j) (Finset.notMem_erase _ _)
        rw [Function.update_self] at h_step_43950
        have h_step_12338 : ∀ l, l ≠ X.T j → v l * aeval y (pderiv l (rename X.T Q)) = 0 := by
          intro l hl
          by_cases h_step_10141 : l ∈ T
          · rw [aux_sym_6589 l (Finset.mem_erase.mpr ⟨hl, h_step_10141⟩), zero_mul]
          · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
            intro hlv
            obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp (vars_rename X.T Q hlv)
            exact h_step_10141 (hT j')
        rw [Finset.sum_eq_single (X.T j) (fun l _ hl => h_step_12338 l hl)
          (fun h => absurd (Finset.mem_univ _) h), pderiv_rename hTi, aeval_rename] at h_step_43950
        have hvt : v (X.T j) = 0 := by
          rcases mul_eq_zero.mp h_step_43950 with h | h
          · exact h
          · exact absurd h hj
        have h_step_37996 : ∀ l ∈ T, v l = 0 := by
          intro l hl
          by_cases hlt : l = X.T j
          · rw [hlt]
            exact hvt
          · exact aux_sym_6589 l (Finset.mem_erase.mpr ⟨hlt, hl⟩)
        refine het.2 v h_step_37996 fun i hi => ?_
        have aux_sym_6565 : i ≠ X.T j := fun h => hi (h ▸ hT j)
        have := hsum i fun h => hi (Finset.mem_of_mem_erase h)
        rwa [Function.update_of_ne aux_sym_6565] at this
  · left
    refine ⟨G b, X, hgb.trans (hG.aux_sym_117 b).le, h_step_256.le, aux_sym_9871, hspec, ?_⟩
    rwa [h_step_256]

theorem aux_sym_10209 (lift : AuxNs5184) (h_step_15959 : AuxNs6622) (dual : AuxNs5957.intermediateFieldDerivationDef_9)
    (ext : AuxNs5957.intermediateFieldDerivationDef_13) {G : ℕ → ℕ} (hG : aux_sym_8606 G) (aux_sym_8186 : AuxNs32.AuxNs263 G) {g d : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    (aux_sym_4448 : d + 2 ≤ g) : ∀ (m b : ℕ) (T : Finset (Fin (d + 2)))
      (ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ), T.card ≤ m → ρ 0 = X 0 →
      ρ 1 = X 1 - 1 → (0 : Fin (d + 2)) ∉ T → (1 : Fin (d + 2)) ∉ T →
      (∀ i ∉ T, aux_sym_388 b (ρ i)) → mvpolyFinsetAevalDef_14 T ρ y → g ≤ b →
      ∃ (s : ℕ) (X : AuxNs6477 d), g ≤ s ∧ G^[9] s ≤ G^[12 * m + 10] b ∧ X.AuxStruct302 s X.y ∧
        AuxNs3351 X.y y ∧ ¬ aux_sym_6190 (G^[9] s) (y ∘ X.T) := by
  intro m
  induction m with
  | zero =>
    intro b T ρ hm h_step_22640 h_step_36804 h0 h1 hb het hgb
    rcases aux_sym_186 lift h_step_15959 dual ext hG aux_sym_8186 hy aux_sym_4448 h_step_22640 h_step_36804 h0 h1 hb het hgb with
      ⟨s, X, h_step_48525, h2', h_step_54981, h_step_6129, h_step_5302⟩ | ⟨t, _, ht, _⟩
    · exact ⟨s, X, h_step_48525, h2', h_step_54981, h_step_6129, h_step_5302⟩
    · have := Finset.card_pos.mpr ⟨t, ht⟩
      omega
  | succ m ih =>
    intro b T ρ hm h_step_22640 h_step_36804 h0 h1 hb het hgb
    rcases aux_sym_186 lift h_step_15959 dual ext hG aux_sym_8186 hy aux_sym_4448 h_step_22640 h_step_36804 h0 h1 hb het hgb with
      ⟨s, X, h_step_48525, h2', h_step_54981, h_step_6129, h_step_5302⟩ | ⟨t, ρ', ht, h_step_26751, h_step_9398, hb', h_step_47661⟩
    · exact ⟨s, X, h_step_48525, h2'.trans (hG.aux_sym_3857 (by omega) le_rfl), h_step_54981, h_step_6129, h_step_5302⟩
    · have hcard : (T.erase t).card ≤ m := by
        rw [Finset.card_erase_of_mem ht]
        omega
      obtain ⟨s, X, h_step_48525, h2', h_step_54981, h_step_6129, h_step_5302⟩ := ih (G^[12] b) (T.erase t) ρ' hcard h_step_26751 h_step_9398
        (fun h => h0 (Finset.mem_of_mem_erase h)) (fun h => h1 (Finset.mem_of_mem_erase h)) hb'
        h_step_47661 (hgb.trans (hG.aux_sym_582 12 b))
      refine ⟨s, X, h_step_48525, h2'.trans ?_, h_step_54981, h_step_6129, h_step_5302⟩
      rw [← Function.iterate_add_apply]
      exact hG.aux_sym_3857 (by omega) le_rfl

end AuxNs3905

theorem AuxNs3905 : AuxNs4548 := by
  intro lift h_step_15959 dual ext G hG aux_sym_8186 g d F _ _ y aux_sym_4448 hy hy0 hy1
  have aux_sym_3145 : (0 : Fin (d + 2)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  let aux_sym_8380 : Finset (Fin (d + 2)) := Finset.univ.filter fun i => i ≠ 0 ∧ i ≠ 1
  let aux_sym_9724 : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ := fun i =>
    if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1 - 1
  have aux_sym_4786 : ∀ i, i ∉ aux_sym_8380 ↔ i = 0 ∨ i = 1 := by
    intro i
    simp only [aux_sym_8380, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h_step_55177 : aux_sym_9724 0 = MvPolynomial.X 0 := by simp [aux_sym_9724]
  have h_step_50593 : aux_sym_9724 1 = MvPolynomial.X 1 - 1 := by simp [aux_sym_9724, aux_sym_3145.symm]
  have hX1 : (MvPolynomial.X 1 - 1 : MvPolynomial (Fin (d + 2)) ℤ) =
      MvPolynomial.X 1 + MvPolynomial.C (-1) := by
    rw [map_neg, MvPolynomial.C_1, sub_eq_add_neg]
  have aux_sym_989 : ∀ i ∉ aux_sym_8380, aux_sym_388 g (aux_sym_9724 i) := by
    intro i hi
    have L := aux_lem_31905 (Fin (d + 2)) (Fin (d + 2)) 1 1 0 0
    rcases (aux_sym_4786 i).mp hi with rfl | rfl
    · rw [h_step_55177]
      exact AuxNs3905.aux_sym_6714 (by omega) (L.2.2.1 0)
    · rw [h_step_50593, hX1]
      have L2 := aux_lem_31905 (Fin (d + 2)) (Fin (d + 2)) 1 1 (MvPolynomial.X 1)
        (MvPolynomial.C (-1))
      exact AuxNs3905.aux_sym_6714 (by omega)
        (L2.2.2.2.2.2.1 (L.2.2.1 1) (L.2.2.2.1 (-1) (by norm_num)))
  have h_step_49217 : mvpolyFinsetAevalDef_14 aux_sym_8380 aux_sym_9724 y := by
    constructor
    · intro i hi
      rcases (aux_sym_4786 i).mp hi with rfl | rfl
      · rw [h_step_55177, MvPolynomial.aeval_X]
        exact hy0
      · rw [h_step_50593]
        simp [hy1]
    · intro v aux_sym_6589 hsum
      have e0 := hsum 0 ((aux_sym_4786 0).mpr (Or.inl rfl))
      have e1 := hsum 1 ((aux_sym_4786 1).mpr (Or.inr rfl))
      rw [h_step_55177] at e0
      rw [h_step_50593] at e1
      simp [MvPolynomial.pderiv_X, Pi.single_apply] at e0 e1
      funext l
      by_cases h_step_17229 : l = 0
      · rw [h_step_17229]
        exact e0
      · by_cases aux_sym_2961 : l = 1
        · rw [aux_sym_2961]
          exact e1
        · exact aux_sym_6589 l ((Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_step_17229, aux_sym_2961⟩))
  have hcard : aux_sym_8380.card ≤ d + 2 := by
    simpa using Finset.card_le_univ aux_sym_8380
  obtain ⟨s, X, h1, h2, h3, h4, h5⟩ := AuxNs3905.aux_sym_10209 lift h_step_15959 dual ext hG aux_sym_8186 hy aux_sym_4448
    (d + 2) g aux_sym_8380 aux_sym_9724 hcard h_step_55177 h_step_50593 (fun h => ((aux_sym_4786 0).mpr (Or.inl rfl)) h)
    (fun h => ((aux_sym_4786 1).mpr (Or.inr rfl)) h) aux_sym_989 h_step_49217 le_rfl
  refine ⟨s, X, h1, h2.trans (hG.aux_le_lem_5661 ?_), h3, h4, h5⟩
  have a : d + 2 ≤ G^[3] g := aux_sym_4448.trans (hG.aux_sym_582 3 g)
  have c : 12 ≤ G^[3] g := le_trans (by norm_num) (hG.aux_le_lem_152 g)
  have p : 12 * (d + 2) ≤ G^[4] g := hG.aux_sym_351 c a
  have q : 12 * (d + 2) + 10 ≤ G^[5] g :=
    hG.aux_sym_266 p (hG.up c (by norm_num) |>.trans' (by norm_num))
  exact hG.up q (by norm_num)

end aux_sym_5167.aux_sym_7962.AuxNs2938
