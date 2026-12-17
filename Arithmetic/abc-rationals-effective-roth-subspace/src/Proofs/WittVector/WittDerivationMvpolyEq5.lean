import Proofs.WittVector.WittMvpolyIdeal11
import Proofs.WittVector.WittDerivationMvpoly13

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

private theorem mvpoly_eval_eq_of_ring_hom_lem_7 {R S σ : Type} [CommRing R] [CommRing S]
    [DecidableEq σ] (f : R →+* S) (x : σ → S) (l : σ) {d : S} (hd : d * d = 0)
    (F : MvPolynomial σ R) :
    eval₂ f (fun v => x v + if v = l then d else 0) F =
      eval₂ f x F + d * eval₂ f x (pderiv l F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [eval₂_add, map_add, ha, hb]; ring
  | mul_X a v ha =>
    simp only [eval₂_mul, eval₂_X, ha, Derivation.leibniz, smul_eq_mul, eval₂_add, pderiv_X]
    by_cases h : v = l
    · subst h
      simp only [ite_true, Pi.single_eq_same, eval₂_one, mul_one]
      linear_combination (eval₂ f x (pderiv v a)) * hd
    · simp only [h, ite_false, Pi.single_apply, eval₂_zero, mul_zero, add_zero]
      ring

private theorem witt_lem_62 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (c e : WittVector p R) (j : ℕ) :
    WittVector.verschiebung^[j] (c + e) =
      WittVector.verschiebung^[j] c + WittVector.verschiebung^[j] e := by
  induction j with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private theorem witt_coeff_lem_2 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (z w : WittVector p R) (j : ℕ) :
    (∀ k < j, (z + WittVector.verschiebung^[j] w).coeff k = z.coeff k) ∧
      (z + WittVector.verschiebung^[j] w).coeff j = z.coeff j + w.coeff 0 := by
  classical
  set a : WittVector p R := WittVector.mk p fun k => if k < j then z.coeff k else 0
  set b : WittVector p R := WittVector.mk p fun k => z.coeff (k + j)
  have hdis : ∀ c : WittVector p R, ∀ n,
      a.coeff n = 0 ∨ (WittVector.verschiebung^[j] c).coeff n = 0 := by
    intro c n
    by_cases hn : n < j
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero c hn)
    · left; simp [a, hn]
  have hcoeff : ∀ c : WittVector p R, ∀ n, (a + WittVector.verschiebung^[j] c).coeff n =
      a.coeff n + (WittVector.verschiebung^[j] c).coeff n :=
    fun c n => WittVector.coeff_add_of_disjoint n _ _ (hdis c)
  have hz : z = a + WittVector.verschiebung^[j] b := by
    ext n
    rw [hcoeff]
    by_cases hn : n < j
    · simp [a, hn, WittVector.iterate_verschiebung_coeff_eq_zero b hn]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + j := ⟨n - j, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff]
      simp [a, b, hn]
  have hsum : z + WittVector.verschiebung^[j] w = a + WittVector.verschiebung^[j] (b + w) := by
    rw [witt_lem_62, ← add_assoc, ← hz]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hsum, hcoeff, WittVector.iterate_verschiebung_coeff_eq_zero _ hk]
    conv_rhs => rw [hz, hcoeff, WittVector.iterate_verschiebung_coeff_eq_zero _ hk]
  · rw [hsum, hcoeff]
    have h0 := WittVector.iterate_verschiebung_coeff (b + w) j 0
    rw [zero_add] at h0
    rw [h0, WittVector.add_coeff_zero]
    simp [a, b]

private theorem witt_coeff_of_mvpoly_lem {p : ℕ} [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] (x : aux_sym_3628 p ι Ω) (G : MvPolynomial ι (WittVector p K)) :
    (aux_sym_8528.wittMvpolyRingHomDef p K x G).coeff 0 =
      aeval (fun l => (x l).coeff 0) (G.map WittVector.constantCoeff) := by
  have h1 : (aux_sym_8528.wittMvpolyRingHomDef p K x G).coeff 0 = WittVector.constantCoeff (aux_sym_8528.wittMvpolyRingHomDef p K
      x G) := rfl
  rw [h1, aux_sym_8528.wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_comp_left, aeval_def, eval₂_map]
  congr 1

theorem aux_lem_5072 : wittMvpolyPrimeDef_40 := by
  intro p _ m K Ω ι _ _ _ _ ρ x i l j hj
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP (DualNumber Ω) p :=
    charP_of_injective_ringHom (f := TrivSqZeroExt.inlHom Ω Ω) TrivSqZeroExt.inl_injective p
  set h_step_55939 : Ω →ₐ[K] DualNumber Ω := TrivSqZeroExt.inlAlgHom K Ω Ω with h_step_49950
  set F := ρ i with hF
  set v0 : aux_sym_384 (fun _ : ι => m + 1) := ⟨(l, j), hj⟩ with aux_sym_10642
  set P := auxDef_6382 (m := m) ρ i j with hP
  set b : aux_sym_384 (fun _ : ι => m + 1) → Ω := fun v => (x v.1.1).coeff v.1.2 with hb
  set x' : aux_sym_3628 p ι (DualNumber Ω) := fun l' => WittVector.map (h_step_55939 : Ω →+* DualNumber Ω) (x l')
  set d : WittVector p (DualNumber Ω) :=
    WittVector.verschiebung^[j] (WittVector.teichmuller p DualNumber.eps) with hd
  set y : aux_sym_3628 p ι (DualNumber Ω) := fun l' => x' l' + if l' = l then d else 0 with hy
  set y2 : aux_sym_3628 p ι (DualNumber Ω) := fun l' => WittVector.mk p fun k =>
    h_step_55939 ((x l').coeff k) + if l' = l ∧ k = j then DualNumber.eps else 0 with hy2
  have hι : ∀ Q : AuxStruct4 K (fun _ : ι => m + 1), aeval (fun v => h_step_55939 (b v)) Q = h_step_55939 (aeval b Q) := by
    intro Q
    rw [← AlgHom.comp_apply, comp_aeval]
  have h1 : ev K (fun _ : ι => m + 1) y2 P =
      h_step_55939 (ev K (fun _ : ι => m + 1) x P) +
        DualNumber.eps * h_step_55939 (ev K (fun _ : ι => m + 1) x (pderiv v0 P)) := by
    have aux_sym_2202 : (fun v : aux_sym_384 (fun _ : ι => m + 1) => (y2 v.1.1).coeff v.1.2) =
        fun v => h_step_55939 (b v) + if v = v0 then DualNumber.eps else 0 := by
      funext v
      have hiff : v = v0 ↔ (v.1.1 = l ∧ v.1.2 = j) := by
        constructor
        · rintro rfl
          simp [aux_sym_10642]
        · rintro ⟨e1, e2⟩
          exact Subtype.ext (Prod.ext e1 e2)
      simp only [hy2, WittVector.coeff_mk, hb]
      by_cases h : v.1.1 = l ∧ v.1.2 = j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 h))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
          ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.1 h))]
    have e1 : ev K (fun _ : ι => m + 1) y2 P =
        eval₂ (algebraMap K (DualNumber Ω)) (fun v => h_step_55939 (b v) + if v = v0 then DualNumber.eps
          else 0) P := by
      rw [← aux_sym_2202]; rfl
    rw [e1, mvpoly_eval_eq_of_ring_hom_lem_7 _ _ _ DualNumber.eps_mul_eps, ← aeval_def, ← aeval_def,
      hι, hι]
    rfl
  have h2 : ev K (fun _ : ι => m + 1) y2 P = (aux_sym_8528.wittMvpolyRingHomDef p K y2 F).coeff j :=
    AuxNs4966.coeff_of_witt_mvpoly_lem y2 F hj
  have ht : ∀ l', WittVector.truncate (j + 1) (y2 l') = WittVector.truncate (j + 1) (y l') := by
    intro l'
    refine TruncatedWittVector.ext fun k => ?_
    simp only [WittVector.coeff_truncate, hy2, hy, WittVector.coeff_mk]
    by_cases hl : l' = l
    · subst hl
      have hc := witt_coeff_lem_2 (x' l') (WittVector.teichmuller p DualNumber.eps) j
      simp only [ite_true, true_and]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 k.2) with hk | hk
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_lt hk)), add_zero, hc.1 _ hk]
        simp [x', WittVector.map_coeff]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), hk, hc.2, WittVector.teichmuller_coeff_zero]
        simp [x', WittVector.map_coeff]
    · simp [hl, x', WittVector.map_coeff]
  have h3 : (aux_sym_8528.wittMvpolyRingHomDef p K y2 F).coeff j = (aux_sym_8528.wittMvpolyRingHomDef p K y F).coeff j := by
    have key : WittVector.truncate (j + 1) (aux_sym_8528.wittMvpolyRingHomDef p K y2 F) =
        WittVector.truncate (j + 1) (aux_sym_8528.wittMvpolyRingHomDef p K y F) := by
      simp only [aux_sym_8528.wittMvpolyRingHomDef, coe_eval₂Hom]
      rw [eval₂_comp_left, eval₂_comp_left]
      congr 1
      funext l'
      exact ht l'
    have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
    simpa only [WittVector.coeff_truncate] using this
  have h_step_12493 : d * d = 0 := by
    rw [hd, WittVector.iterate_verschiebung_mul, ← iterate_map_mul, ← map_mul,
      DualNumber.eps_mul_eps, WittVector.teichmuller_zero, iterate_map_zero, iterate_map_zero]
  have h4 : aux_sym_8528.wittMvpolyRingHomDef p K y F = aux_sym_8528.wittMvpolyRingHomDef p K x' F + d * aux_sym_8528.wittMvpolyRingHomDef p K x'
      (pderiv l F) := by
    simp only [aux_sym_8528.wittMvpolyRingHomDef, coe_eval₂Hom]
    exact mvpoly_eval_eq_of_ring_hom_lem_7 _ x' l h_step_12493 F
  have h5 : ∀ G, aux_sym_8528.wittMvpolyRingHomDef p K x' G =
      WittVector.map (h_step_55939 : Ω →+* DualNumber Ω) (aux_sym_8528.wittMvpolyRingHomDef p K x G) := by
    intro G
    simp only [aux_sym_8528.wittMvpolyRingHomDef, coe_eval₂Hom]
    rw [eval₂_comp_left]
    congr 1
  set aux_sym_5737 := aux_sym_8528.wittMvpolyRingHomDef p K x F
  set aux_sym_4170 := aux_sym_8528.wittMvpolyRingHomDef p K x (pderiv l F)
  have aux_sym_10106 : (aux_sym_8528.wittMvpolyRingHomDef p K y F).coeff j =
      h_step_55939 (aux_sym_5737.coeff j) + DualNumber.eps * h_step_55939 (aux_sym_4170.coeff 0 ^ p ^ j) := by
    rw [h4, h5, h5, hd, WittVector.iterate_verschiebung_mul_left,
      (witt_coeff_lem_2 _ _ j).2, WittVector.mul_coeff_zero,
      WittVector.teichmuller_coeff_zero, WittVector.iterate_frobenius_coeff,
      WittVector.map_coeff, WittVector.map_coeff, map_pow]
    rfl
  have h7 := congrArg TrivSqZeroExt.snd (h1.symm.trans (h2.trans (h3.trans aux_sym_10106)))
  simp only [h_step_49950, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, DualNumber.fst_eps,
    DualNumber.snd_eps] at h7
  simp only [smul_eq_mul, mul_zero, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul,
    zero_add, MulOpposite.op_pow, MulOpposite.unop_pow] at h7
  rw [pderiv_map, ← witt_coeff_of_mvpoly_lem]
  exact h7

end aux_sym_4781.aux_sym_9190.AuxNs896
