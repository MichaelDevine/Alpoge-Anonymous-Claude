import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation5
import Proofs.General.AuxLemmas239

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace aux_sym_10004.aux_sym_10866
open MvPolynomial NumberField Filter IntermediateField aux_sym_10583 AuxNs
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)

theorem eventually_filter_le_of_mvpoly_lem_2 {σ : Type} (P : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, ∀ g', g ≤ g' → aux_sym_388 g' P :=
  (eventually_ge_atTop (P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs)).mono fun _ h _ h' =>
    ⟨((Nat.le_add_right _ _).trans h).trans h', (((Nat.le_add_left _ _).trans h).trans h').trans Nat.lt_two_pow_self.le⟩

theorem mvpoly_ne_zero_lem_19 {σ : Type} [Fintype σ] (e : ℕ) : {H : MvPolynomial σ ℤ | H ≠ 0 ∧ aux_sym_388 e H}.Finite := by
  classical
  refine Set.Finite.of_injOn (f := fun H (μ : σ → Fin (e + 1)) => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℕ) : ℤ) (2 ^ e : ℕ)) (fun H h μ _ => ?_) (fun H h H' h' q => ?_)
    (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · generalize (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)) = s
    have : (H.coeff s).natAbs ≤ 2 ^ e := by
      by_cases hs : s ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs).trans h.2.2
      · simp [notMem_support_iff.1 hs]
    constructor <;> omega
  · ext s
    by_cases hs : ∀ i, s i ≤ e
    · have a := congrFun q fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩
      simpa using a
    · have z : ∀ P : MvPolynomial σ ℤ, P.totalDegree ≤ e → P.coeff s = 0 := fun P d => notMem_support_iff.1 fun m =>
        hs fun i => ((monomial_le_degreeOf i m).trans (degreeOf_le_totalDegree P i)).trans d
      rw [z H h.2.1, z H' h'.2.1]

theorem mvpoly_aeval_eq_lem_70 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (x v : ι → F) (k : ι) (c : F) :
    ∑ l, v l * (aeval x (pderiv l (X k : MvPolynomial ι ℤ)) * c) = v k * c := by
  rw [Finset.sum_eq_single k (fun l _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp), pderiv_X_self]; simp

section
open Module aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681

theorem aux_le_lem_2231 (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * auxDef_26 B F ≤
    ((B * finrank ℚ F ^ (B + 1) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg d1))
    (show 1 + Real.log (finrank ℚ F : ℝ) ≤ finrank ℚ F by linarith [Real.log_le_sub_one_of_pos d0]) B) d0.le
  have h2 := le_mul_of_one_le_left (Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (one_le_pow₀ (n := B + 1) d1)
  have h3 : finrank ℚ F * numberFieldFinrankLogDef_102 F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ d0.ne'
  rw [auxDef_26, mul_left_comm, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [pow_succ] at h2 ⊢
  linarith

end

variable {Ω : Type} [Field Ω]

theorem mvpoly_aeval_ne_zero_lem_44 {τ : Type} [CharZero Ω] (ξ : τ → Ω) (P : MvPolynomial τ ℤ) (h0 : P ≠ 0) (h : aeval ξ P = 0) :
    ∃ Q : MvPolynomial τ ℤ, aeval ξ Q = 0 ∧ ∃ l, aeval ξ (pderiv l Q) ≠ 0 := by
  induction hn : P.totalDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_contra hc
    have h1 : ∀ l, pderiv l P = 0 := fun l => by
      by_contra h2
      obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h2) fun s : τ →₀ ℕ => s.sum fun _ e => e
      have h3 := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv P m ▸ mem_support_iff.1 hm)))
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl, ← e, hn] at h3
      exact hc (ih _ h3 _ h2 (by_contra fun h4 => hc ⟨P, h, l, h4⟩) rfl)
    have h2 : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ P).2 fun m hm l => by
      by_contra h3
      have h4 := coeff_pderiv (i := l) P (m - Finsupp.single l 1)
      rw [h1, Finsupp.sub_add_single_one_cancel h3] at h4
      exact mul_ne_zero (mem_support_iff.1 hm) (by positivity) h4.symm)
    rw [h2, algHom_C, eq_intCast, Int.cast_eq_zero] at h
    exact h0 (by rw [h2, h, map_zero])

theorem aux_decl_49 {R τ : Type} [CommRing R] [Algebra R Ω] [Fintype τ] (D : Derivation R Ω Ω) (ξ : τ → Ω)
    (P : MvPolynomial τ ℤ) : D (aeval ξ P) = ∑ l, D (ξ l) * aeval ξ (pderiv l P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [algHom_C, eq_intCast (algebraMap ℤ Ω), Derivation.map_intCast]
    simp only [pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have := mvpoly_aeval_eq_lem_70 ξ (fun l => D (ξ l)) k (aeval ξ p)
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_comm (aeval ξ p), this, mul_left_comm (ξ k)]
    exact add_comm _ _

theorem aux_sym_12 {F : Type} [Field F] (z : aux_sym_5167.V.AuxStruct13 Ω F) (a : z.A) : z.val a = z.φ a := dif_pos a.2

theorem aux_sym_303 {F : Type} [Field F] (z : aux_sym_5167.V.AuxStruct13 Ω F) (a : z.A) (h0 : (a : Ω) ≠ 0) (h : (a : Ω)⁻¹ ∈ z.A) :
    z.φ a * z.φ ⟨_, h⟩ = 1 := by
  rw [← map_mul, ← z.φ.map_one]
  exact congrArg _ (Subtype.ext (mul_inv_cancel₀ h0))

theorem aeval_eq_of_ring_hom_lem {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B) (ξ : τ → A) (P : MvPolynomial τ ℤ) :
    f (aeval ξ P) = aeval (fun l => f (ξ l)) P := DFunLike.congr_fun (comp_aeval ξ f.toIntAlgHom) P

theorem aux_lem_31707 {E : ℕ → ℕ} (h : aux_sym_5167.AuxNs395.AuxNs5905 E) : numberFieldDerivationFinrankDef := by
  intro Ω B _ _ _ n D y u hy hu alg ε hε
  classical
  have := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 Ω).injective
  obtain ⟨K, hK⟩ : ∃ K, K = Subfield.closure (Set.range (optionDef_146 y u)) := ⟨_, rfl⟩
  have hx : ∀ o, optionDef_146 y u o ∈ K := fun o => hK ▸ Subfield.subset_closure ⟨o, rfl⟩
  have st : ∀ a, ∀ g ∈ K, D a g ∈ K := fun a g hg => by
    obtain ⟨l, hl⟩ := Submodule.mem_one.1 (aux_lem_3550 ((D a).restrictScalars ℚ) (Set.range y)
      (K.toIntermediateField fun q => by simp) (Set.range_subset_iff.2 fun b => hx (some (.inl b))) 1
      (Set.forall_mem_range.2 fun b => Submodule.mem_one.2 ⟨if a = b then 1 else 0, by
        refine .trans ?_ (hy a b).symm; split_ifs <;> rfl⟩) hg
      (of_alg_hom_subfield_lem_5 _ y u alg (fun b => ⟨⟨y b, subset_adjoin _ _ ⟨b, rfl⟩⟩, rfl⟩) (hK.le hg)))
    exact (show (l : Ω) = D a g from hl) ▸ l.2
  rw [← hK]
  have ind : AlgebraicIndependent ℤ y := algebraicIndependent_iff.2 fun P hP => by
    by_contra h0
    obtain ⟨Q, aux_sym_1323, l, aux_sym_1492⟩ := mvpoly_aeval_ne_zero_lem_44 y P h0 hP
    have := aux_decl_49 (D l) y Q
    rw [aux_sym_1323, map_zero] at this
    exact aux_sym_1492 (by simpa [hy] using this.symm)
  haveI : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  haveI : Algebra.IsAlgebraic ℤ aux_sym_7787 := Algebra.IsAlgebraic.trans ℤ ℚ aux_sym_7787
  have ex : ∀ k : B × Fin n, ∃ Q : MvPolynomial (Option (Fin n)) ℤ, aeval (fun o => o.elim (u k.1 k.2) y) Q = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (u k.1 k.2) y) (pderiv none Q) ≠ 0 := fun k => by
    have h1 : ¬AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim (u k.1 k.2) y := fun h =>
      transcendental_adjoin_iff.2 (AlgebraicIndependent.option_iff.1 (h.extendScalars aux_sym_7787)).2 (alg k.1 k.2)
    rw [algebraicIndependent_iff] at h1
    push Not at h1
    obtain ⟨P, p1, p0⟩ := h1
    obtain ⟨Q, aux_sym_1323, l, aux_sym_1492⟩ := mvpoly_aeval_ne_zero_lem_44 _ P p0 p1
    refine ⟨Q, aux_sym_1323, fun aux_sym_4257 => ?_⟩
    rcases l with _ | l
    · exact aux_sym_1492 aux_sym_4257
    have := aux_decl_49 (D l) (fun o : Option (Fin n) => o.elim (u k.1 k.2) y) Q
    rw [aux_sym_1323, map_zero, Fintype.sum_option, aux_sym_4257] at this
    exact aux_sym_1492 (by simpa [hy] using this.symm)
  choose Q aux_sym_1323 aux_sym_1492 using ex
  let ξ : Fin n ⊕ B × Fin n → Ω := fun l => optionDef_146 y u (some l)
  let ι : B × Fin n → Option (Fin n) → Fin n ⊕ B × Fin n := fun k o => o.elim (.inr k) .inl
  have hι : ∀ k, Function.Injective (ι k) := by
    rintro k (_ | a) (_ | b) e
    exacts [rfl, absurd e Sum.inr_ne_inl, absurd e Sum.inl_ne_inr, congrArg some (Sum.inl_injective e)]
  have eι : ∀ k, ξ ∘ ι k = fun o => o.elim (u k.1 k.2) y := fun k => _root_.funext fun o => by cases o <;> rfl
  obtain ⟨ρ, r1, r2, aux_sym_1252⟩ : ∃ ρ : B × Fin n → MvPolynomial (Fin n ⊕ B × Fin n) ℤ, (∀ k, aeval ξ (ρ k) = 0) ∧
      (∀ k, aeval ξ (pderiv (.inr k) (ρ k)) ≠ 0) ∧ ∀ k j, k ≠ j → pderiv (.inr j) (ρ k) = 0 := by
    refine ⟨fun k => rename (ι k) (Q k), fun k => by rw [aeval_rename, eι, aux_sym_1323], fun k => ?_, fun k j e =>
      pderiv_eq_zero_of_notMem_vars fun m => ?_⟩
    · rw [show pderiv (.inr k) (rename (ι k) (Q k)) = _ from pderiv_rename (hι k) none _, aeval_rename, eι]
      exact aux_sym_1492 k
    · obtain ⟨_ | o, -, e'⟩ := mem_vars_rename _ _ m
      exacts [e (Sum.inr_injective e'), Sum.inl_ne_inr e']
  have h_step_42480 : ∀ {τ : Type} (w : τ → Ω) (P : MvPolynomial τ ℤ), (∀ l, w l ∈ K) → aeval w P ∈ K := fun w P hw =>
    aeval_eq_of_ring_hom_lem K.subtype (fun l => ⟨w l, hw l⟩) P ▸ Subtype.prop _
  have aux_sym_1988 : ∀ β, auxDef_7729 D (u β) ∈ K := fun β => by
    rw [auxDef_7729, Matrix.det_apply']
    exact sum_mem fun s _ => mul_mem (intCast_mem K _) (prod_mem fun i _ =>
      div_mem (st _ _ (hx (some (.inr (β, i))))) (hx (some (.inr (β, i)))))
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (Fin n ⊕ B × Fin n) := ⟨_, rfl⟩
  obtain ⟨g, ⟨g1, g2⟩, aux_sym_10718, aux_sym_1654, aux_sym_4651⟩ := (((eventually_all.2 fun i => eventually_filter_le_of_mvpoly_lem_2 (ρ i)).and
    (eventually_all.2 fun l : Fin n ⊕ B × Fin n => eventually_filter_le_of_mvpoly_lem_2 (X l))).and ((eventually_filter_le_of_mvpoly_lem_2 (σ := Fin n ⊕ B × Fin n) 1).and
    ((eventually_ge_atTop (Fintype.card (Fin n ⊕ B × Fin n) + Fintype.card (B × Fin n))).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_le_nhds
      (show 0 < ε / (N + 1) by positivity)))))).exists
  obtain ⟨G, hG, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362, aux_sym_4723⟩ : ∃ G : Finset Ω, (∀ t ∈ G, t ∈ K) ∧ (∀ l, ξ l ∈ G) ∧ (∀ s l, D s (ξ l) ∈ G) ∧
      (∀ l, (ξ l)⁻¹ ∈ G) ∧ (∀ k, (aeval ξ (pderiv (.inr k) (ρ k)))⁻¹ ∈ G) ∧ (∀ β, (auxDef_7729 D (u β))⁻¹ ∈ G) ∧
      ∀ H : MvPolynomial (Fin n) ℤ, H ≠ 0 → aux_sym_388 (E g) H → (aeval y H)⁻¹ ∈ G := by
    have fin := (Set.finite_range ξ).union ((Set.finite_range fun p : Fin n × _ => D p.1 (ξ p.2)).union
      ((Set.finite_range fun l => (ξ l)⁻¹).union ((Set.finite_range fun k => (aeval ξ (pderiv (.inr k) (ρ k)))⁻¹).union
      ((Set.finite_range fun β => (auxDef_7729 D (u β))⁻¹).union
      ((mvpoly_ne_zero_lem_19 (σ := Fin n) (E g)).image fun H => (aeval y H)⁻¹)))))
    refine ⟨fin.toFinset, fun t ht => ?_, ?_⟩
    · rcases fin.mem_toFinset.1 ht with ⟨l, rfl⟩ | ⟨p, rfl⟩ | ⟨l, rfl⟩ | ⟨k, rfl⟩ | ⟨β, rfl⟩ | ⟨H, -, rfl⟩
      exacts [hx _, st _ _ (hx _), inv_mem (hx _), inv_mem (h_step_42480 _ _ fun l => hx _), inv_mem (aux_sym_1988 β),
        inv_mem (h_step_42480 _ _ fun b => hx (some (.inl b)))]
    · simp only [fin.mem_toFinset]
      exact ⟨fun l => .inl ⟨l, rfl⟩, fun s l => .inr (.inl ⟨(s, l), rfl⟩), fun l => .inr (.inr (.inl ⟨l, rfl⟩)),
        fun k => .inr (.inr (.inr (.inl ⟨k, rfl⟩))), fun β => .inr (.inr (.inr (.inr (.inl ⟨β, rfl⟩)))),
        fun H a b => .inr (.inr (.inr (.inr (.inr ⟨H, ⟨a, b⟩, rfl⟩))))⟩
  refine ⟨aux_sym_1988, G, hG, E g, fun F _ _ z hz a b => ?_⟩
  let aux_sym_444 : Fin n ⊕ B × Fin n → z.A := fun l => ⟨ξ l, hz _ (m1 l)⟩
  let V : Fin n → Fin n ⊕ B × Fin n → z.A := fun s l => ⟨D s (ξ l), hz _ (aux_sym_1112 s l)⟩
  have c1 : ∀ P : MvPolynomial (Fin n ⊕ B × Fin n) ℤ, ((aeval aux_sym_444 P : z.A) : Ω) = aeval ξ P :=
    aeval_eq_of_ring_hom_lem z.A.subtype aux_sym_444
  have u1 : ∀ l, z.φ ⟨_, hz _ (aux_sym_9946 l)⟩ = (z.φ (aux_sym_444 l))⁻¹ := fun l =>
    eq_inv_of_mul_eq_one_right (aux_sym_303 z (aux_sym_444 l) (ne_zero_of_derivation_lem_32 hy hu (some l)) _)
  have aux_sym_5952 : ∀ β, z.val (auxDef_7729 D (u β)) = (Matrix.of fun s t => z.φ (V s (.inr (β, t))) / z.φ (aux_sym_444 (.inr (β, t)))).det ∧
      z.val (auxDef_7729 D (u β)) ≠ 0 := fun β => by
    have e : auxDef_7729 D (u β) = ((Matrix.of fun s t => V s (.inr (β, t)) * ⟨_, hz _ (aux_sym_9946 (.inr (β, t)))⟩).det : z.A) := by
      show _ = z.A.subtype _
      rw [RingHom.map_det]
      exact congrArg Matrix.det (Matrix.ext fun s t => div_eq_mul_inv (D s (u β t)) (u β t))
    refine ⟨?_, ?_⟩
    · rw [e, aux_sym_12, z.φ.map_det]
      exact congrArg Matrix.det (Matrix.ext fun s t => (z.φ.map_mul _ _).trans (by rw [u1, ← div_eq_mul_inv]; rfl))
    · have aux_sym_5336 := hu β
      have aux_sym_5555 := hz _ (aux_sym_8362 β)
      rw [e] at aux_sym_5336 aux_sym_5555 ⊢
      rw [aux_sym_12]
      exact left_ne_zero_of_mul_eq_one (aux_sym_303 z _ aux_sym_5336 aux_sym_5555)
  rcases h g (Fin n) (B × Fin n) (B × Fin n) ρ (fun k => X (.inr k)) (fun _ => 1) aux_sym_1654
    (fun i => g1 i _ (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) (fun k => ⟨g2 _ g le_rfl, aux_sym_10718 g le_rfl⟩) F
    (fun l => z.φ (aux_sym_444 l)) (fun s l => z.φ (V s l)) (fun k => z.φ (aux_sym_444 (.inr k))) (fun s k => z.φ (V s (.inr k)))
    ⟨fun k => by rw [← aeval_eq_of_ring_hom_lem, show aeval aux_sym_444 (ρ k) = 0 from Subtype.ext ((c1 _).trans (r1 k)), map_zero],
      by
        rw [show (Matrix.of fun i j => aeval (fun l => z.φ (aux_sym_444 l)) (pderiv (.inr j) (ρ i))) =
          Matrix.diagonal fun k => z.φ (aeval aux_sym_444 (pderiv (.inr k) (ρ k))) from Matrix.ext fun i j => by
            rw [Matrix.of_apply, Matrix.diagonal_apply]
            split_ifs with e
            · rw [← e, aeval_eq_of_ring_hom_lem]
            · rw [aux_sym_1252 i j e, map_zero], Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.2 fun k _ => left_ne_zero_of_mul_eq_one
          (aux_sym_303 z _ (by rw [c1]; exact r2 k) (by rw [c1]; exact hz _ (aux_sym_3185 k))),
      fun s t => by
        beta_reduce
        rw [show V s (.inl t) = if s = t then 1 else 0 from Subtype.ext ((hy s t).trans (by split_ifs <;> rfl))]
        split_ifs
        exacts [map_one _, map_zero _],
      fun s k => by
        simp only [← aeval_eq_of_ring_hom_lem, ← map_mul, ← map_sum]
        rw [← z.φ.map_zero]
        refine congrArg _ (Subtype.ext ?_)
        have := aux_decl_49 (D s) ξ (ρ k)
        rw [r1, map_zero] at this
        refine Eq.trans ?_ this.symm
        rw [AddSubmonoidClass.coe_finset_sum]
        exact Finset.sum_congr rfl fun l _ => congrArg (D s (ξ l) * ·) (c1 _)⟩
    (fun k => by simp) (fun s k => by
      simpa [-pderiv_X] using (mvpoly_aeval_eq_lem_70 (fun l => z.φ (aux_sym_444 l)) (fun l => z.φ (V s l)) (.inr k) 1).symm)
    with ⟨H, h0, h1, h2⟩ | key
  · have e : ((aeval (fun l => aux_sym_444 (.inl l)) H : z.A) : Ω) = aeval y H := aeval_eq_of_ring_hom_lem z.A.subtype _ H
    exact (left_ne_zero_of_mul_eq_one (aux_sym_303 z _ (by rw [e]; exact fun c => h0 (ind.eq_zero_of_aeval_eq_zero H c))
      (by rw [e]; exact hz _ (aux_sym_4723 H h0 h1))) ((aeval_eq_of_ring_hom_lem z.φ _ H).trans h2)).elim
  have k := key (fun w s => (a w, s)) (fun w s => (b w, s)) (fun w c => (aux_sym_5952 _).2 ((aux_sym_5952 _).1.trans c))
    fun w c => (aux_sym_5952 _).2 ((aux_sym_5952 _).1.trans c)
  have e2 : ∀ l, z.val (optionDef_146 y u (some l)) = z.φ (aux_sym_444 l) := fun l => aux_sym_12 z (aux_sym_444 l)
  rw [_root_.funext fun β => (aux_sym_5952 β).1, show (fun β i => z.val (u β i)) = fun β i => z.φ (aux_sym_444 (.inr (β, i))) from
    _root_.funext fun β => _root_.funext fun i => e2 (.inr (β, i))]
  refine le_trans k (add_le_add ?_ ((aux_le_lem_2231 _ F).trans_eq (by rw [Nat.cast_mul, Nat.cast_pow])))
  have h0 := Height.logHeight_nonneg fun o => z.val (optionDef_146 y u o)
  have h1 := Finset.sum_le_card_nsmul Finset.univ (fun l => Height.logHeight₁ (z.φ (aux_sym_444 l))) _ fun l _ => by
    refine le_trans (le_of_eq ?_) (Height.logHeight_comp_le ![some l, none] fun o => z.val (optionDef_146 y u o))
    rw [Height.logHeight₁_eq_logHeight]
    congr 1
    funext i
    fin_cases i
    exacts [(e2 l).symm, ((aux_sym_12 z 1).trans z.φ.map_one).symm]
  rw [nsmul_eq_mul, Finset.card_univ, ← hN] at h1
  refine (mul_le_mul aux_sym_4651 h1 (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (by positivity)).trans ?_
  rw [← mul_assoc, div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right ?_ h0
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem aux_lem_1955 : numberFieldDerivationFinrankDef :=
  aux_lem_31707 (aux_sym_5167.AuxNs395.aux_lem_31764 aux_sym_5167.aux_sym_10058.aux_sym_5681.aux_lem_21760 _ aux_sym_5167.AuxNs395.aux_lem_10243)

end aux_sym_10004.aux_sym_10866
