import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNeZero17
import Proofs.MvPolynomial.MvpolyComplexFinset2
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq8
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq2

set_option autoImplicit false
noncomputable section
namespace AuxNs893.K
open MvPolynomial Finset aux_sym_9078 aux_sym_9078.aux_sym_3096 AuxNs6287.aux_sym_7729
open aux_sym_3620 (aux_sym_6058 E)
open aux_sym_2832 (aux_sym_6554)
open aux_sym_9078.aux_sym_5475 (aux_sym_6959)
open AuxNs4326 (aux_sym_7125)

variable {κ σ ι L : Type} [Field L] [CharZero L]

theorem aux_lem_29270 {v : σ → L} {P : MvPolynomial σ ℤ} (h0 : P ≠ 0) (h : aeval v P = 0) : ¬ AlgebraicIndependent ℚ v :=
  fun u => h0 ((u.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero P h)

theorem of_mvpoly_complex_lem_29 {v : σ → L} {w : σ → ℂ} (h : ∀ f : MvPolynomial σ ℤ, aeval v f = 0 → aeval w f = 0)
    (u : AlgebraicIndependent ℚ w) : AlgebraicIndependent ℚ v :=
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  (algebraicIndependent_iff.2 fun f a => by_contra fun b => aux_lem_29270 b (h f a) u).extendScalars ℚ

theorem aux_sym_378 {R : ℕ} (h : 1 ≤ R) (i j : σ) : aux_sym_4958 (X i - X j) R (2 ^ R) :=
  ((aux_sym_4958.X _).aux_sym_60 (aux_sym_4958.X _)).mono h (by rw [one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega))

theorem card_le_lem_396 [Fintype σ] {v : σ → L} (h : AlgebraicIndependent ℚ v) : Fintype.card σ ≤ aux_sym_7125 ℚ v := card_le_lem_235 v id h

theorem aux_sym_2745 [Algebra ℂ L] [Fintype κ] {S : κ → ℂ} {R : ℕ} (hR : 1 ≤ R) {I : Finset κ}
    (aux_sym_4725 : AlgebraicIndependent ℚ fun l : I => S l) {y : κ → L}
    (t : aux_sym_4578 R (Sum.elim (fun l : I => S l) S) (Sum.elim (fun l : I => algebraMap ℂ L (S l)) y)) (h : aux_sym_7125 ℚ y ≤ I.card)
    (i : κ) : y i = algebraMap ℂ L (S i) := by
  have d : ¬ AlgebraicIndependent ℚ fun o : Option I => o.elim (y i) fun l => algebraMap ℂ L (S l) := fun u => by
    have := (card_le_lem_396 u).trans ((AuxNs3786.R.aux_le_lem_7781 (g := y) (by
      rintro (_ | l)
      · exact aux_subset_lem_181 _ ⟨i, rfl⟩
      · have := t.2 _ (aux_sym_378 hR (.inr l.1) (.inl l)) (by simp)
        rw [map_sub, aeval_X, aeval_X, sub_eq_zero] at this
        exact aux_subset_lem_181 _ ⟨l, this⟩)).trans h)
    rw [Fintype.card_option, Fintype.card_coe] at this
    omega
  rw [algebraicIndependent_iff, not_forall] at d
  obtain ⟨G, g⟩ := d
  obtain ⟨g1, g2⟩ := Classical.not_imp.1 g
  have e : (algebraMap ℂ L).comp (aeval fun l : I => S l : _ →ₐ[ℚ] ℂ).toRingHom =
      (aeval fun l : I => algebraMap ℂ L (S l) : _ →ₐ[ℚ] L).toRingHom :=
    ringHom_ext' (Subsingleton.elim _ _) fun l => by simp
  rw [aeval_of_mvpoly_option_lem_5, ← e, ← Polynomial.eval₂_map, ← Polynomial.aeval_def] at g1
  have al : IsAlgebraic ℂ (y i) := ⟨_, (Polynomial.map_ne_zero_iff (algebraicIndependent_iff_injective_aeval.1 aux_sym_4725)).2
    ((map_ne_zero_iff _ (optionEquivLeft ℚ I).injective).2 g2), g1⟩
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ _
    (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible al.isIntegral))
  have := t.1 (X (.inr i) - C c) (by rw [map_sub, aeval_X, aeval_C, hc, Sum.elim_inr, sub_self])
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at this
  exact hc.symm.trans (congrArg _ this.symm)

theorem mvpoly_complex_eq_zero_of_card_lem (cut : aux_sym_3620.Q.mvpolyComplexFinsetDef_13) [Fintype κ] (S : κ → ℂ) {R : ℕ} (hR : aux_sym_6058 R) (hκ : Fintype.card κ ≤ R)
    (h : ∀ (L : Type) [Field L] [CharZero L] [Algebra ℂ L] (y : κ → L), aux_sym_4578 R S y → aux_sym_7125 ℚ y ≤ aux_sym_7125 ℚ S) :
    ∃ 𝓔 : Finset (MvPolynomial κ ℤ), (∀ f ∈ 𝓔, aux_sym_4958 f (E 5 (E 2 R)) (2 ^ E 5 (E 2 R)) ∧ aeval S f = 0) ∧
      ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∀ f : MvPolynomial κ ℤ, aeval S f = 0 → aeval x f = 0 := by
  obtain ⟨I, aux_sym_7635, aux_sym_4725, -⟩ := AuxNs3786.R.aux_decl_210 (k := ℚ) S
  exact cut κ I S Subtype.val (E 2 R) (hR.E 2) (hκ.trans (aux_sym_3620.aux_le_lem_6896 2 R)) aux_sym_4725 fun i => by
    obtain ⟨f, f1, f2, k, aux_sym_2616⟩ := aux_lem_23796 hR ((Fintype.card_subtype_le _).trans hκ) hκ (a := fun l : I => S l) (b := S)
      (j := i) fun L _ _ y t =>
        have := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
        aux_sym_2745 (le_trans (by norm_num) hR) aux_sym_4725 t ((h L y (t.comp le_rfl .inr)).trans aux_sym_7635.ge) i
    refine ⟨f, fun e => aux_sym_2616 (by rw [e, map_zero, Polynomial.coeff_zero, map_zero]), f1, ?_⟩
    rw [← f2]
    exact congrArg (aeval · f) (_root_.funext fun o => by cases o <;> rfl)

theorem aux_sym_7739 [Fintype ι] {n : ℕ} {u : σ → L} (hu : AlgebraicIndependent ℚ u) (B : ι → L)
    (h : ∀ c : Fin (n + 1) → ι, ¬ AlgebraicIndependent ℚ (Sum.elim (B ∘ c) u)) : ∃ J : Finset ι, J.card ≤ n ∧
      ∀ s : Set L, (∀ i, u i ∈ s) → (∀ c ∈ J, B c ∈ s) → ∀ c, B c ∈ intermediateFieldDef_15 ℚ s := by
  obtain ⟨J, -, aux_sym_7167, aux_sym_4350⟩ := AuxNs3786.R.aux_decl_210 (k := IntermediateField.adjoin ℚ (Set.range u)) B
  refine ⟨J, not_lt.1 fun v => h _ (hu.sumElim_of_tower (Set.range_subset_iff.2 fun i =>
    ⟨⟨_, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩, rfl⟩) (aux_sym_7167.comp _ (J.equivFin.symm.injective.comp
      (Fin.castLE_injective (Nat.succ_le_of_lt v))))), fun s a b c => aux_le_lem_4483 (Set.union_subset
    (Set.range_subset_iff.2 fun i => aux_subset_lem_181 _ (a i)) (Set.range_subset_iff.2 fun i : J => aux_subset_lem_181 _ (b i i.2)))
      (intermediate_field_iff_lem_2.2 ?_)⟩
  rw [← IntermediateField.adjoin_adjoin_left]
  exact aux_sym_4350 c

def aux_sym_9805 {r : ℕ} (p : aux_sym_6959 r) : Option (Fin 3 × ι) → Option (aux_sym_6554 r × ι) :=
  Option.map (Prod.map ![none, some ⟨(p.1.1, p.1.1), le_rfl⟩, some ⟨(p.1.2, p.1.2), le_rfl⟩] id)

theorem aux_sym_9268 [Algebra ℂ L] [Fintype ι] [Fintype σ] {g r R d N : ℕ} {S : Option (aux_sym_6554 r × ι) → ℂ} {f : σ → ι}
    (h0 : AlgebraicIndependent ℚ fun i => S (some (none, f i))) (aux_sym_3759 : 0 < N) (aux_sym_10678 : N ≤ R) (hz : S none ^ N = 1)
    (h1 : ∀ c, ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ aux_sym_4958 P R (2 ^ R) ∧ aeval (fun o => S (some (none, o.elim c f))) P = 0)
    (h2 : ∀ o (c : Fin (g + 2) → ι), ∃ P : MvPolynomial (σ ⊕ Fin (g + 2)) ℤ, P ≠ 0 ∧ aux_sym_4958 P R (2 ^ R) ∧
      aeval (S ∘ Sum.elim (fun i => some (none, f i)) fun j => some (o, c j)) P = 0) (hd : 1 + d + d ≤ R)
    (h3 : ∀ p : aux_sym_6959 r, p.1.1 ≠ p.1.2 → (∃ c, S (some (some p, c)) ≠ 0) ∧ ∃ t ≠ 0, ∀ c,
      ∃ A Q : MvPolynomial (Option (Fin 3 × ι)) ℤ, aux_sym_4958 A d (2 ^ d) ∧ aux_sym_4958 Q d (2 ^ d) ∧ aeval (S ∘ aux_sym_9805 p) A ≠ 0 ∧
        t * (S (some (some p, c)) * aeval (S ∘ aux_sym_9805 p) A) = aeval (S ∘ aux_sym_9805 p) Q)
    {y : Option (aux_sym_6554 r × ι) → L} (h : aux_sym_4578 R S y) : aux_sym_7125 ℚ y ≤ Fintype.card σ + (r * g + Fintype.card (aux_sym_6959 r)) := by
  classical
  have hu : AlgebraicIndependent ℚ fun i => y (some (none, f i)) :=
    of_mvpoly_complex_lem_29 (fun _ => (h.comp le_rfl fun i => some (none, f i)).int) h0
  obtain ⟨aux_sym_9461, aux_sym_7167, aux_sym_4350⟩ := aux_sym_7739 (n := 0) hu (fun c => y (some (none, c))) fun c v => by
    obtain ⟨P, p0, p1, p2⟩ := h1 (c 0)
    refine aux_lem_29270 p0 ((h.comp le_rfl fun o : Option σ => some (none, o.elim (c 0) f)).2 P p1 p2) ?_
    convert v.comp (fun o : Option σ => o.elim (.inl 0) .inr) (by rintro (_ | a) (_ | b) <;> simp) using 1
    exact _root_.funext fun o => by cases o <;> rfl
  choose J aux_sym_5336 aux_sym_5555 aux_sym_3657 using fun p : aux_sym_6959 r => show ∃ J : Finset ι, J.card ≤ (if p.1.1 = p.1.2 then g else 0) + 1 ∧
      (p.1.1 = p.1.2 → ∀ s : Set L, (∀ i, y (some (none, f i)) ∈ s) → (∀ c ∈ J, y (some (some p, c)) ∈ s) →
        ∀ c, y (some (some p, c)) ∈ intermediateFieldDef_15 ℚ s) ∧ (p.1.1 ≠ p.1.2 → ∃ c ∈ J, S (some (some p, c)) ≠ 0) by
    split_ifs with e
    · refine (aux_sym_7739 hu (fun c => y (some (some p, c))) fun c v => ?_).imp fun J a => ⟨a.1, fun _ => a.2, fun v => absurd e v⟩
      obtain ⟨P, p0, p1, p2⟩ := h2 (some p) c
      refine aux_lem_29270 p0 ((h.comp le_rfl _).2 P p1 p2) ?_
      convert v.comp _ (Equiv.sumComm _ _).injective using 1
      exact _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)
    · exact (h3 p e).1.elim fun c a => ⟨{c}, le_rfl, fun v => absurd v e, fun _ => ⟨c, mem_singleton_self c, a⟩⟩
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ : ∃ w : σ ⊕ (Σ p : aux_sym_6959 r, J p) → L, (∀ i, y (some (none, f i)) ∈ Set.range w) ∧
      ∀ p, ∀ c ∈ J p, y (some (some p, c)) ∈ Set.range w := ⟨Sum.elim (fun i => y (some (none, f i)))
    fun q => y (some (some q.1, q.2)), fun i => ⟨.inl i, rfl⟩, fun p c v => ⟨.inr ⟨p, c, v⟩, rfl⟩⟩
  have a0 : y none ∈ intermediateFieldDef_15 ℚ (Set.range w) := by
    have := h.2 (X none ^ N - 1) ((((aux_sym_4958.X _).pow _).aux_sym_60 (aux_sym_4958.aux_sym_62.mono (Nat.zero_le _) le_rfl)).mono (by omega) (by
      rw [one_pow, one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega))) (by simp [hz])
    rw [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at this
    exact intermediate_field_iff_lem_2.2 (.of_pow aux_sym_3759 (this ▸ isAlgebraic_one))
  have a1 := aux_sym_4350 _ aux_sym_3055 fun c v => absurd (card_pos.2 ⟨c, v⟩) (by omega)
  refine (card_le_lem_299 y w ?_).trans ?_
  · rintro (_ | ⟨_ | p, c⟩)
    · exact a0
    · exact a1 c
    by_cases e : p.1.1 = p.1.2
    · exact aux_sym_5555 p e _ aux_sym_3055 (aux_sym_2416 p) c
    obtain ⟨c', c1, c2⟩ := aux_sym_3657 p e
    obtain ⟨t, t0, t1⟩ := (h3 p e).2
    obtain ⟨A, Q, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := t1 c
    obtain ⟨A', Q', d1, d2, d3, aux_sym_5663⟩ := t1 c'
    have m : ∀ P : MvPolynomial (Option (Fin 3 × ι)) ℤ, aeval (y ∘ aux_sym_9805 p) P ∈ intermediateFieldDef_15 ℚ (Set.range w) := aux_sym_8037 _ (by
      rintro (_ | ⟨i, c⟩)
      · exact a0
      · fin_cases i
        exacts [a1 c, aux_sym_5555 _ rfl _ aux_sym_3055 (aux_sym_2416 _) c, aux_sym_5555 _ rfl _ aux_sym_3055 (aux_sym_2416 _) c])
    have aux_sym_1009 : ∀ {P : MvPolynomial (Option (Fin 3 × ι)) ℤ}, aux_sym_4958 P d (2 ^ d) → aux_sym_4958 (rename (aux_sym_9805 p) P) d (2 ^ d) :=
      fun v t ρ a b => by rw [aeval_rename]; exact v _ ρ a fun i => b _
    have := h.2 _ (aux_lem_9291 (((((aux_sym_4958.X (some (some p, c))).mul (aux_sym_1009 aux_sym_8407)).mul (aux_sym_1009 d2)).aux_sym_60 (((aux_sym_4958.X (some (some p, c'))).mul
      (aux_sym_1009 d1)).mul (aux_sym_1009 aux_sym_6691))).mono le_rfl (le_of_eq (by ring))) hd) (by
        simp only [map_sub, map_mul, aeval_X, aeval_rename]
        rw [← aux_sym_9087, ← aux_sym_5663]; ring)
    simp only [map_sub, map_mul, aeval_X, aeval_rename] at this
    rw [sub_eq_zero, mul_assoc, ← eq_div_iff (mul_ne_zero (mt (h.comp le_rfl _).int aux_sym_5404)
      (mt (h.comp le_rfl _).int (aux_sym_5663.symm.trans_ne (mul_ne_zero t0 (mul_ne_zero c2 d3)))))] at this
    rw [this]
    exact div_mem (mul_mem (mul_mem (aux_subset_lem_181 _ (aux_sym_2416 p c' c1)) (m _)) (m _)) (mul_mem (m _) (m _))
  · rw [Fintype.card_sum, Fintype.card_sigma]
    refine Nat.add_le_add_left ((sum_le_sum fun p _ => (Fintype.card_coe _).trans_le (aux_sym_5336 p)).trans ?_) _
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
    refine Nat.add_le_add_right (Nat.mul_le_mul_right _ ((card_le_card_of_injOn (fun p => p.1.1) (fun _ _ => mem_univ _)
      fun p a q b e => Subtype.ext (Prod.ext e ?_)).trans_eq (card_fin r))) _
    exact (mem_filter.1 a).2.symm.trans (e.trans (mem_filter.1 b).2)

theorem aux_sym_79 (K : Type) [Field K] [Algebra K ℂ] [Countable K] : ∃ s : ℂ, Transcendental K s :=
  not_forall.1 fun h => not_countable_complex ((Algebraic.countable K ℂ).mono fun s _ => h s)

theorem complex_option_exists_lem [Fintype σ] {ρ : σ → ℂ} (h : AlgebraicIndependent ℚ ρ) :
    ∃ s : ℂ, AlgebraicIndependent ℚ fun o : Option σ => s * o.elim 1 ρ := by
  have := AuxNs3786.R.aux_lem_15669 (k := ℚ) (Set.countable_range ρ)
  obtain ⟨s, hs⟩ := aux_sym_79 (IntermediateField.adjoin ℚ (Set.range ρ))
  have s0 : s ≠ 0 := fun e => hs (e ▸ isAlgebraic_zero)
  have s1 : s ∈ intermediateFieldDef_15 ℚ (Set.range fun o : Option σ => s * o.elim 1 ρ) := aux_subset_lem_181 _ ⟨none, mul_one s⟩
  refine ⟨s, AuxNs3786.R.of_card_lem_92 (le_trans (by simp [add_comm]) ((card_le_lem_235 _ id (h.sumElim_of_tower
    (Set.range_subset_iff.2 fun i => ⟨⟨_, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩, rfl⟩)
    ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => s)).2 hs))).trans (AuxNs3786.R.aux_le_lem_7781
      (Sum.rec (fun _ => s1) fun i => ?_))))⟩
  rw [Sum.elim_inr, ← mul_div_cancel_left₀ (ρ i) s0]
  exact div_mem (aux_subset_lem_181 _ ⟨some i, rfl⟩) s1

theorem aeval_lem_16 {k : Type} [Field k] [Algebra k ℂ] (z : k) (x : κ → ℂ) (f : MvPolynomial (Option κ) ℤ) :
    aeval x (aeval (fun o : Option κ => (o.elim (C z) X : MvPolynomial κ k)) f) =
      aeval (fun o : Option κ => o.elim (algebraMap k ℂ z) x) f :=
  (comp_aeval_apply _ (aeval x : MvPolynomial κ k →ₐ[k] ℂ).toRingHom.toIntAlgHom f).trans
    (congrArg (aeval · f) (_root_.funext fun o => by cases o <;> simp))

theorem mvpoly_option_ne_zero_of_complex_lem [Finite κ] {A : Type} {Y : Set A} {θ : A → κ → ℂ} {p : A} (gen : Y ⊆ F.aux_decl_367 Y θ F.aux_sym_4014 p) {ζ : ℂ}
    (hz : ζ ∈ F.aux_sym_4014) : ∃ s ≠ 0, ∀ f : MvPolynomial (Option κ) ℤ, aeval (fun o => o.elim ζ fun k => s * θ p k) f = 0 →
      ∀ T ∈ Y, ∀ t, aeval (fun o => o.elim ζ fun k => t * θ T k) f = 0 := by
  classical
  have : Countable F.aux_sym_4014 := ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype
  have := AuxNs3786.R.aux_lem_15669 (k := F.aux_sym_4014) (Set.countable_range (θ p))
  have hm := fun k => IntermediateField.subset_adjoin F.aux_sym_4014 _ (Set.mem_range_self (f := θ p) k)
  generalize IntermediateField.adjoin F.aux_sym_4014 (Set.range (θ p)) = K at *
  obtain ⟨s, hs⟩ := aux_sym_79 K
  refine ⟨s, fun e => hs (e ▸ isAlgebraic_zero), fun f h T hT t => (aeval_lem_16 (⟨ζ, hz⟩ : F.aux_sym_4014) _ f).symm.trans ?_⟩
  replace h := (aeval_lem_16 (⟨ζ, hz⟩ : F.aux_sym_4014) _ f).trans h
  generalize aeval (fun o : Option κ => (o.elim (C ⟨ζ, hz⟩) X : MvPolynomial κ F.aux_sym_4014)) f = Q at h ⊢
  have h0 := comp_aeval_apply (fun k => Polynomial.X * Polynomial.C (⟨_, hm k⟩ : K))
    ((Polynomial.aeval s).restrictScalars F.aux_sym_4014) Q
  simp only [AlgHom.coe_restrictScalars', map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h0
  have h1 := aux_sym_3620.X.aeval_of_mvpoly_lem_42 (transcendental_iff.1 hs _ (h0.trans h))
  rw [← sum_homogeneousComponent Q, map_sum]
  refine sum_eq_zero fun n _ => ?_
  have h2 := homogeneousComponent_isHomogeneous n Q
  rw [aux_sym_3620.X.of_mvpoly_lem_378 h2]
  refine mul_eq_zero_of_right _ ((gen hT).2 (fun τ => aeval (θ τ) (homogeneousComponent n Q)) ⟨n, _,
    h2.map (algebraMap F.aux_sym_4014 ℂ), fun m => by rw [coeff_map]; exact Subtype.prop _,
    _root_.funext fun τ => (eval_map _ _ _).symm⟩ ?_)
  exact (comp_aeval_apply (fun k => (⟨_, hm k⟩ : K)) K.val _).symm.trans (by rw [h1 n, map_zero])

theorem aux_decl_209 {ζ : ℂ} {Q : MvPolynomial κ ℂ} (h : ∀ m, Q.coeff m ∈ Subfield.closure {ζ}) :
    ∃ b ≠ 0, ∃ f : MvPolynomial (Option κ) ℤ, ∀ x, aeval (fun o : Option κ => o.elim ζ x) f = b * eval x Q := by
  let φ : MvPolynomial (Option κ) ℤ →+* MvPolynomial κ ℂ := (aeval fun o => o.elim (C ζ) X : _ →ₐ[ℤ] _).toRingHom
  have aux_sym_3582 : ∀ c, X c ∈ φ.range := fun c => ⟨X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap C)).2
    (Set.singleton_subset_iff.2 ⟨X none, by simp [φ]⟩)
  have mono : ∀ m, ∃ b ≠ 0, C b ∈ φ.range ∧ C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
    obtain ⟨u, hu, v, aux_sym_6589, w⟩ := Subfield.mem_closure_iff.1 (h m)
    obtain rfl | v0 := eq_or_ne v 0
    · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
    refine ⟨v, v0, xC v aux_sym_6589, ?_⟩
    rw [monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
    exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (aux_sym_3582 i) _)
  obtain ⟨b, aux_sym_3389, -, f, aux_sym_8407⟩ := sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
    (fun F => ∃ b ≠ 0, C b ∈ φ.range ∧ C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ =>
      ⟨a * b, mul_ne_zero a0 aux_sym_3389, by
        rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (C a) (C b), mul_assoc]
        exact ⟨mul_mem aux_sym_8407 a1, add_mem (mul_mem aux_sym_8407 a2) (mul_mem a1 aux_sym_6691)⟩⟩)
    ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
  rw [← Q.as_sum] at aux_sym_8407
  exact ⟨b, aux_sym_3389, f, fun x => (aeval_lem_16 ζ x f).symm.trans ((congrArg (eval x) aux_sym_8407).trans (by rw [map_mul, eval_C]))⟩

end AuxNs893.K
