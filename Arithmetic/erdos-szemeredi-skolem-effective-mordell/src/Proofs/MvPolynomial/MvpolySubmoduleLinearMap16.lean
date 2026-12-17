module
public import Proofs.MvPolynomial.MvpolyPolyMatrix65
public import Proofs.Measure.MeasureDerivationMvpolyEq2
public import Proofs.MvPolynomial.MvpolyLinIndepRingHomEqZero
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs5683

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 aux_sym_5167.AuxStruct51 aux_sym_5167.aux_sym_6953 Fintype
open scoped Nat

variable {g : ℕ}

private theorem of_mvpoly_lem_82 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

private theorem mvpoly_lem_121 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  simpa using (aux_lem_31905 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private theorem mvpoly_prod_lem_5 {ι : Type} {m : ℕ} (γ : Fin m → ι) :
    aux_sym_388 m (∏ i, X (γ i) : MvPolynomial ι ℤ) := by
  have hX := (aux_lem_31905 ι ι 1 1 0 0).2.2.1
  have := ((aux_lem_31905 ι (Fin m) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ (fun i => X (γ i))
    fun i _ => hX (γ i)).2
  simpa using this

private theorem of_mvpoly_lem_451 {Λ : Type} {wt : Λ → ℕ} {g : ℕ} {P : MvPolynomial Λ ℤ} (hP : aux_sym_388 g P)
    (d : ℕ) : aux_sym_388 g (weightedHomogeneousComponent wt d P) := by
  classical
  have hsub : (weightedHomogeneousComponent wt d P).support ⊆ P.support := by
    rw [support_weightedHomogeneousComponent]
    exact Finset.filter_subset _ _
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hP.1, le_trans ?_ hP.2⟩
  calc ∑ a ∈ (weightedHomogeneousComponent wt d P).support,
        ((weightedHomogeneousComponent wt d P).coeff a).natAbs
      = ∑ a ∈ (weightedHomogeneousComponent wt d P).support, (P.coeff a).natAbs := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := ha
        rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha'
        simp [coeff_weightedHomogeneousComponent, ha'.2]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private theorem aux_sym_10705 {K τ : Type} [Field K] {y₀ : τ → K} {g g' : ℕ} (h : g ≤ g') {z : K}
    (hz : aux_sym_9536 g y₀ z) : aux_sym_9536 g' y₀ z := by
  obtain ⟨P, hP0, hP, hPz⟩ := hz
  exact ⟨P, hP0, of_mvpoly_lem_82 h hP, hPz⟩

private theorem aeval_of_mvpoly_lem_77 {G : ℕ → ℕ} (h_step_50180 : AuxNs32.aux_sym_309 G) (E : AuxNs1828) {Λ : Type} (x : Λ → E.K)
    {g : ℕ} (hx : ∀ l, aux_sym_9536 g E.y (x l)) {P : MvPolynomial Λ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_9536 (G g) E.y (aeval x P) :=
  (h_step_50180 E g Λ).1 x _ hx ⟨P, 1, hP, mvpoly_lem_121 g, by simp, by simp⟩

private theorem aeval_mem_of_mvpoly_lem_13 {Λ K : Type} [Field K] [CharZero K] (N : ℕ) (x : Λ → K)
    (P : MvPolynomial Λ ℤ) : aeval x P ∈ subringDef_8 N x := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [intCast_mem]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨l, rfl⟩))

private theorem sum_eq_of_ideal_lem_3 {A θ : Type} [CommRing A] [Fintype θ] (t : θ → A)
    (h_step_26873 : Ideal.span (Set.range t) = ⊤) (n : ℕ) : ∃ u : θ → A, ∑ a, u a * t a ^ n = 1 := by
  have h1 : Ideal.span (Set.range fun a => t a ^ n) = ⊤ := by
    rw [← Ideal.span_pow_eq_top _ h_step_26873 n, ← Set.range_comp]
    rfl
  exact Ideal.mem_span_range_iff_exists_fun.1 (h1 ▸ Submodule.mem_top)


theorem mvpoly_linear_map_le_of_ideal_lem {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hA : auxDef_3832 G) {s : ℕ}
    (aux_sym_2965 : auxDef_11311 s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, aux_sym_388 s (H i)) (h_step_8519 : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (aux_sym_6804 : 0 < N) (hN : (G^[25] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (wt : Λ → ℕ) (hwt : ∀ l, wt l ≤ s)
    (hgr : ∀ F : MvPolynomial Λ ℤ, aeval w F = 0 → ∀ d, aeval w (weightedHomogeneousComponent wt d F) = 0)
    (σ : K →+* K) (h_step_38827 : ∀ l, σ (algebraMap R K (w l)) = 2 ^ wt l * algebraMap R K (w l))
    (h_step_10138 : ∀ a, σ (y a) = y a)
    {θ : Type} [Fintype θ] (t : θ → Λ) (ht : ∀ a, wt (t a) = 1)
    (h_step_26873 : ∀ i, Ideal.span (Set.range fun a => algebraMap R (aux_decl_45 K (D i)) (w (t a))) = ⊤) (m : ℕ)
    (hm : m ≤ G^[21] s) (hp : ∀ i, Module.Projective (aux_decl_45 K (D i)) (aux_sym_2433 (aux_decl_45 K (D i)) y m)) :
    ∃ (L d : ℕ) (V : Fin L → (Fin m → ι) → MvPolynomial Λ ℤ)
      (l : ∀ i, Fin L → aux_sym_2433 (aux_decl_45 K (D i)) y m →ₗ[aux_decl_45 K (D i)] aux_decl_45 K (D i)),
      L ≤ G^[40] s ∧ d ≤ G^[40] s ∧ (∀ j γ, aux_sym_388 (G^[40] s) (V j γ) ∧ (V j γ).IsWeightedHomogeneous wt d) ∧
      (∀ i j γ, l i j ⟨aux_sym_4545 y γ, aux_sym_4486 _ _ _⟩ = algebraMap R (aux_decl_45 K (D i)) (aeval w (V j γ))) ∧
      ∀ i, ∃ t' : Fin L → aux_sym_2433 (aux_decl_45 K (D i)) y m, ∀ u, u = ∑ j, l i j u • t' j := by
  classical
  obtain ⟨⟨⟨-, h_step_50180, -⟩, -⟩, -, ⟨-, -, h_step_30335, -⟩⟩ := hA
  obtain ⟨τ, _, y₀, h₀, h_step_29340, hcard, hsz'⟩ := aux_sym_2965
  let E : AuxNs1828 := AuxNs1828.mk K τ y₀ h₀
  set x : Λ → K := fun l => algebraMap R K (w l) with h_step_5469
  have hx : ∀ P : MvPolynomial Λ ℤ, algebraMap R K (aeval w P) = aeval x P := fun P =>
    (aeval_algebraMap_apply K w P).symm
  have hxs : ∀ l, aux_sym_9536 s y₀ (x l) := fun l => hsz' (Sum.inl l)
  have aux_sym_3988 : ∀ a, aux_sym_9536 s y₀ (y a) := fun a => hsz' (Sum.inr a)
  have h_step_27084 : Fintype.card Λ ≤ s := by rw [Fintype.card_sum] at hcard; omega
  have h_step_44439 : Fintype.card ι ≤ s := by rw [Fintype.card_sum] at hcard; omega
  have it : ∀ n, G (G^[n] s) = G^[n + 1] s := fun n => (Function.iterate_succ_apply' G n s).symm
  have up : ∀ {i j : ℕ} {z : ℕ}, z ≤ G^[i] s → i ≤ j → z ≤ G^[j] s := fun hz hij => hG.up hz hij
  have hs : ∀ n, s ≤ G^[n] s := fun n => hG.aux_sym_582 n s
  have hmono : ∀ γ : Fin m → ι, aux_sym_9536 (G^[22] s) y₀ (aux_sym_4545 y γ) := by
    intro γ
    rw [← it 21]
    exact (h_step_50180 E (G^[21] s) ι).1 y _ (fun a => aux_sym_10705 (hs 21) (aux_sym_3988 a))
      ⟨∏ i, X (γ i), 1, of_mvpoly_lem_82 hm (mvpoly_prod_lem_5 γ), mvpoly_lem_121 _, by simp,
        by simp [aux_sym_4545, map_prod]⟩
  have h_step_15435 : Fintype.card (Fin m → ι) ≤ G^[22] s := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.aux_sym_32 (h_step_44439.trans (hs 21)) hm
  have hfx : ∀ n, E.AuxStruct302 (G^[n] s) x := fun n =>
    ⟨h_step_29340.trans (hs n), h_step_27084.trans (hs n), fun l => aux_sym_10705 (hs n) (hxs l)⟩
  let v₁ : (Fin m → ι) × Unit → K := fun p => aux_sym_4545 y p.1
  have h_step_15068 : E.AuxStruct302 (G^[22] s) v₁ :=
    ⟨h_step_29340.trans (hs 22), by simpa [Fintype.card_prod] using h_step_15435, fun p => hmono p.1⟩
  obtain ⟨b₁, h_step_31502, h_step_32761, h_step_27907⟩ := h_step_30335 E (G^[22] s) Λ (Fin m → ι) Unit x v₁ (hfx 22) h_step_15068 h_step_15435
  have h_step_5756 : ∀ i j, aux_sym_388 (G^[23] s) (b₁ i j) := fun i j => by rw [← it 22]; exact h_step_31502 i j
  let v₂ : (Fin m → ι) × Fin (G (G^[22] s)) → K := fun p => aeval x (b₁ p.2 p.1)
  have h_step_1866 : E.AuxStruct302 (G^[24] s) v₂ := by
    refine ⟨h_step_29340.trans (hs 24), ?_, fun p => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin, it 22]
      exact hG.aux_sym_351 (up h_step_15435 (by norm_num)) le_rfl
    · rw [← it 23]
      exact aeval_of_mvpoly_lem_77 h_step_50180 E x (fun l => aux_sym_10705 (hs 23) (hxs l)) (h_step_5756 _ _)
  obtain ⟨c, h_step_30259, h_step_36709, h_step_41900⟩ :=
    h_step_30335 E (G^[24] s) Λ (Fin m → ι) (Fin (G (G^[22] s))) x v₂ (hfx 24) h_step_1866 (up h_step_15435 (by norm_num))
  have h_step_31434 : ∀ i j, aux_sym_388 (G^[25] s) (c i j) := fun i j => by rw [← it 24]; exact h_step_30259 i j
  have hR : ∀ (N : ℕ) (r : R), algebraMap R K r ∈ subringDef_8 N x := fun N r => by
    obtain ⟨P, rfl⟩ := hw r
    rw [hx]
    exact aeval_mem_of_mvpoly_lem_13 N x P
  have h_step_41327 : ∀ j, AuxNs3129 R y m fun γ => aeval x (c j γ) := by
    intro j b hb
    obtain ⟨z, hz⟩ := h_step_27907 (G (G^[22] s))! (Nat.factorial_ne_zero _) dvd_rfl
      (fun γ => ⟨_, hR _ (b γ)⟩) (fun _ => by simpa [v₁] using hb)
    calc ∑ γ, algebraMap R K (b γ) * aeval x (c j γ)
        = ∑ γ, (∑ k, (z k : K) * aeval x (b₁ k γ)) * aeval x (c j γ) :=
          Finset.sum_congr rfl fun γ _ => by rw [← hz γ]
      _ = ∑ k, (z k : K) * ∑ γ, aeval x (c j γ) * v₂ (γ, k) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun γ _ => by ring
      _ = 0 := by simp only [h_step_36709 j, mul_zero, Finset.sum_const_zero]
  set D₀ := s * G^[25] s + 1 with h_step_19176
  let T := Fin (G (G^[24] s)) × Fin D₀ × Set.range t
  let aux_sym_7438 : T → (Fin m → ι) → MvPolynomial Λ ℤ := fun q γ =>
    X (q.2.2 : Λ) ^ (D₀ - q.2.1) * weightedHomogeneousComponent wt q.2.1 (c q.1 γ)
  let eT := Fintype.equivFin T
  let V : Fin (Fintype.card T) → (Fin m → ι) → MvPolynomial Λ ℤ := fun j => aux_sym_7438 (eT.symm j)
  have h_step_54297 : ∀ j, AuxNs3129 R y m fun γ => algebraMap R K (aeval w (V j γ)) := by
    intro j
    have := (alg_hom_aeval_of_mvpoly_lem_10 hw σ h_step_38827 h_step_10138 (h_step_41327 (eT.symm j).1) (eT.symm j).2.1).aux_lem_188
      (x (eT.symm j).2.2 ^ (D₀ - (eT.symm j).2.1))
    simpa [hx, V, aux_sym_7438] using this
  have h_step_31253 : ∀ j γ, aeval x (c j γ) = ∑ d' : Fin D₀, aeval x (weightedHomogeneousComponent wt d' (c j γ)) := by
    intro j γ
    rw [← map_sum, Fin.sum_univ_eq_sum_range (fun d => weightedHomogeneousComponent wt d (c j γ)) D₀,
      finset_sum_eq_of_mvpoly_lem_4 _ fun a ha => ?_]
    have := mvpoly_finsupp_le_lem hwt ha
    have h2 := Nat.mul_le_mul_left s (h_step_31434 j γ).1
    omega
  have hD0 : ∀ i, D i ≠ 0 := by
    intro i h0
    have := congrArg (algebraMap R K) (hD i)
    rw [h0, map_zero, map_mul, map_natCast, hx] at this
    have hHK : aeval x (H i) ≠ 0 := by rw [← hx]; exact fun h => h_step_8519 i (hinj (by rw [h, map_zero]))
    exact mul_ne_zero (by exact_mod_cast aux_sym_6804.ne') hHK this.symm
  have hgen : ∀ i, ∀ a : (Fin m → ι) → aux_decl_45 K (D i), (∀ b : (Fin m → ι) → aux_decl_45 K (D i),
      ∑ γ, (b γ : K) * aux_sym_4545 y γ = 0 → ∑ γ, (b γ : K) * a γ = 0) →
      ∃ z : Fin (Fintype.card T) → aux_decl_45 K (D i), ∀ γ,
        (a γ : K) = ∑ j, (z j : K) * algebraMap R K (aeval w (V j γ)) := by
    intro i a ha
    have h_step_41128 : algebraMap R K (D i) = (N : K) * aeval x (H i) := by rw [hD, map_mul, map_natCast, hx]
    have hHK : aeval x (H i) ≠ 0 := by rw [← hx]; exact fun h => h_step_8519 i (hinj (by rw [h, map_zero]))
    have aux_sym_1206 : (N : K) ≠ 0 := by exact_mod_cast aux_sym_6804.ne'
    have h_step_12262 : (algebraMap R K (D i))⁻¹ ∈ aux_decl_45 K (D i) := Algebra.subset_adjoin rfl
    have h_step_7920 : (N : K)⁻¹ ∈ aux_decl_45 K (D i) := by
      have e : (N : K)⁻¹ = aeval x (H i) * (algebraMap R K (D i))⁻¹ := by
        rw [h_step_41128]; field_simp
      rw [e, ← hx]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) h_step_12262
    have h_step_40777 : (aeval x (H i))⁻¹ ∈ aux_decl_45 K (D i) := by
      have e : (aeval x (H i))⁻¹ = (N : K) * (algebraMap R K (D i))⁻¹ := by
        rw [h_step_41128]; field_simp
      rw [e]
      exact mul_mem (natCast_mem _ N) h_step_12262
    have hle : ∀ z ∈ subringDef_8 N x, z ∈ aux_decl_45 K (D i) := by
      intro z hz
      refine (Subring.closure_le (t := (aux_decl_45 K (D i)).toSubring)).2 ?_ hz
      rintro _ (rfl | ⟨l, rfl⟩)
      · exact h_step_7920
      · exact Subalgebra.algebraMap_mem _ (w l)
    have hcoe : ∀ r : R, ((algebraMap R (aux_decl_45 K (D i)) r : aux_decl_45 K (D i)) : K) = algebraMap R K r := fun r => rfl
    have h1 : ∀ k, ∑ γ, (a γ : K) * v₂ (γ, k) = 0 := by
      intro k
      have := ha (fun γ => algebraMap R _ (aeval w (b₁ k γ))) (by
        simp only [hcoe, hx]
        exact h_step_32761 k ())
      rw [← this]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [hcoe, hx, mul_comm]
    obtain ⟨e, r, hr⟩ := alg_hom_eq_lem_333 hinj (hD0 i) a
    have ha' : ∀ γ, (N : K)⁻¹ ^ e * algebraMap R K (r γ) ∈ subringDef_8 N x := fun γ =>
      mul_mem (pow_mem (Subring.subset_closure (Set.mem_insert _ _)) e) (hR N (r γ))
    have aux_sym_1515 : ∀ γ, (N : K)⁻¹ ^ e * algebraMap R K (r γ) = aeval x (H i) ^ e * a γ := fun γ => by
      rw [hr, h_step_41128, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ aux_sym_1206, one_pow, one_mul]
    obtain ⟨z, hz⟩ := h_step_41900 N aux_sym_6804.ne' (by rw [it 24]; exact hN) (fun γ => ⟨_, ha' γ⟩) (fun k => by
      simp only [aux_sym_1515]
      simp_rw [mul_assoc, ← Finset.mul_sum, h1 k, mul_zero])
    have h_step_27437 : Ideal.span (Set.range fun l : Set.range t => algebraMap R (aux_decl_45 K (D i)) (w l)) = ⊤ := by
      rw [← h_step_26873 i]
      congr 1
      ext u
      constructor
      · rintro ⟨⟨_, a₀, rfl⟩, rfl⟩
        exact ⟨a₀, rfl⟩
      · rintro ⟨a₀, rfl⟩
        exact ⟨⟨_, a₀, rfl⟩, rfl⟩
    choose u hu using fun d' : Fin D₀ => sum_eq_of_ideal_lem_3 _ h_step_27437 (D₀ - d')
    have hu' : ∀ d' : Fin D₀, ∑ l : Set.range t, (u d' l : K) * x l ^ (D₀ - d') = 1 := fun d' => by
      simpa using congrArg Subtype.val (hu d')
    let h_step_21064 : T → aux_decl_45 K (D i) := fun q =>
      (⟨_, h_step_40777⟩ : aux_decl_45 K (D i)) ^ e * ⟨z q.1, hle _ (z q.1).2⟩ * u q.2.1 q.2.2
    refine ⟨fun j => h_step_21064 (eT.symm j), fun γ => ?_⟩
    have key : (a γ : K) = (aeval x (H i))⁻¹ ^ e * ∑ j, (z j : K) * ∑ d' : Fin D₀,
        aeval x (weightedHomogeneousComponent wt d' (c j γ)) * ∑ l : Set.range t, (u d' l : K) * x l ^ (D₀ - d') := by
      simp_rw [hu', mul_one, ← h_step_31253, ← hz γ]
      change _ = _ * ((N : K)⁻¹ ^ e * algebraMap R K (r γ))
      rw [aux_sym_1515, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hHK, one_pow, one_mul]
    calc (a γ : K) = _ := key
      _ = ∑ q : Fin (G (G^[24] s)) × Fin D₀ × Set.range t, (h_step_21064 q : K) * algebraMap R K (aeval w (aux_sym_7438 q γ)) := by
        simp only [hx, aux_sym_7438, h_step_21064]
        simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun l _ => ?_
        push_cast
        simp only [map_mul, map_pow, aeval_X]
        ring
      _ = _ := (Equiv.sum_comp eT.symm _).symm
  choose l hl hsplit using fun i => by
    haveI := hp i
    exact linear_map_alg_hom_eq_lem hinj (hD0 i) (fun j γ => aeval w (V j γ)) h_step_54297 (hgen i)
  have h_step_50130 : D₀ ≤ G^[27] s := by
    have h1 : s * G^[25] s ≤ G^[26] s := hG.aux_sym_351 (hs 25) le_rfl
    have h2 : 1 ≤ G^[26] s := by have := hG.aux_le_lem_9459 26 s; omega
    exact hG.aux_sym_266 h1 h2
  have h_step_55692 : Fintype.card T ≤ G^[29] s := by
    have hθ : Fintype.card (Set.range t) ≤ s :=
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans h_step_27084
    show Fintype.card (Fin (G (G^[24] s)) × Fin D₀ × Set.range t) ≤ _
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [it 24]
    have h3 : D₀ * Fintype.card (Set.range t) ≤ G^[28] s := hG.aux_sym_351 h_step_50130 (hθ.trans (hs 27))
    exact hG.aux_sym_351 (hG.aux_sym_3857 (by norm_num) le_rfl) h3
  refine ⟨Fintype.card T, D₀, V, l, up h_step_55692 (by norm_num), up h_step_50130 (by norm_num), fun j γ => ⟨?_, ?_⟩, hl,
    hsplit⟩
  · have h_step_6856 := (aux_lem_31905 Λ Λ 1 1 (X ((eT.symm j).2.2 : Λ)) 0).2.2.2.2.2.2.2.1
      ((aux_lem_31905 Λ Λ 1 1 0 0).2.2.1 _) (D₀ - (eT.symm j).2.1)
    have hmul := (aux_lem_31905 Λ Λ ((D₀ - (eT.symm j).2.1) * 1) (G^[25] s) (X ((eT.symm j).2.2 : Λ) ^
      (D₀ - (eT.symm j).2.1))
      (weightedHomogeneousComponent wt (eT.symm j).2.1 (c (eT.symm j).1 γ))).2.2.2.2.2.2.1 h_step_6856
      (of_mvpoly_lem_451 (wt := wt) (h_step_31434 (eT.symm j).1 γ) (eT.symm j).2.1)
    refine of_mvpoly_lem_82 ?_ hmul
    have h4 : (D₀ - (eT.symm j).2.1) * 1 ≤ G^[27] s := by rw [mul_one]; exact (Nat.sub_le _ _).trans h_step_50130
    exact up (hG.aux_sym_266 h4 (hG.aux_sym_3857 (by norm_num) le_rfl)) (by norm_num)
  · obtain ⟨a₀, ha₀⟩ := (eT.symm j).2.2.2
    have hX := ((isWeightedHomogeneous_X (R := ℤ) wt ((eT.symm j).2.2 : Λ)).pow (D₀ - (eT.symm j).2.1)).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous ((eT.symm j).2.1 : ℕ) (c (eT.symm j).1 γ))
    convert hX using 1
    rw [← ha₀, ht, smul_eq_mul, mul_one]
    have := (eT.symm j).2.1.2
    omega

end aux_sym_5167.aux_sym_6953.AuxNs5683
