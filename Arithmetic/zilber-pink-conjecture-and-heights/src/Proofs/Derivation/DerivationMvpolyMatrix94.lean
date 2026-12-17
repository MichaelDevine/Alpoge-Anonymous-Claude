import Proofs.Derivation.DerivationMvpolyMatrix89
import Proofs.MvPolynomial.MvpolyMatrixDetIff4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_3900
open Matrix MvPolynomial Function Filter Topology
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} [Fintype L]
  {w x x' : Fin s → K} {β : aux_sym_8737 s → L → ℂ} {p : aux_sym_8737 s} {q : K} {n : ℕ}

lemma aeval_sum_lem_14 {σ : Type} [Fintype σ] {u : aux_sym_8737 s → σ → ℂ} {u' : σ → aux_sym_8737 s →L[ℂ] ℂ} (h : ∀ o, HasFDerivAt (u · o) (u' o) p)
    (Q : MvPolynomial σ ℚ) : HasFDerivAt (fun z => aeval (u z) Q) (∑ o, aeval (u p) (pderiv o Q) • u' o) p := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const (a : ℂ) p
  | add P Q a b => simpa [add_smul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X P i a =>
    simp only [map_mul, aeval_X]
    convert a.fun_mul (h i) using 1
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, Finset.smul_sum, mul_smul, apply_ite (aeval (u p))]
lemma aux_sym_4205 (a : AnalyticAt ℂ β p) (q : K) : AnalyticAt ℂ (fun z => ev (β z) q) p :=
  AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 a) _
lemma aeval_mem_of_mvpoly_lem_48 {σ : Type} {u : σ → K} (m : ∀ i, u i ∈ aux_sym_7723 L) (G : MvPolynomial σ ℚ) : aeval u G ∈ aux_sym_7723 L := by
  have := aux_sym_2832.aux_sym_7288.aux_sym_5461 (aux_sym_7723 L).val (fun i => ⟨u i, m i⟩) G
  exact (show aeval u G = _ from this) ▸ Subtype.prop _
abbrev aux_sym_4028 (y : L → ℂ) (a : K) : ℝ := NormedField.toAbsoluteValue ℂ (ev y a)
variable (δ L₀ n β p) in
def AuxStruct77 : Prop := ∀ᶠ z in 𝓝 p, AnalyticAt ℂ β z ∧ aux_sym_3628 (β z) ∧ ∀ q ∈ aux_sym_899 δ L₀ n, ∀ a,
  fderiv ℂ (fun z => ev (β z) q) z (Pi.single a 1) = ev (β z) (δ a q)

variable (S : AuxStruct23 δ L₀ w) (hL : aux_sym_899 δ L₀ (n + 1) ⊆ L)
include S hL
lemma AuxStruct23.aux_sym_1508 (aux_sym_5420 : AnalyticAt ℂ β p) (h : ∀ᶠ z in 𝓝 p, aux_sym_3628 (β z) ∧ ∀ a, ev (β z) (w a) = z a) (m : q ∈ aux_sym_899 δ L₀ n)
    {Q : MvPolynomial (Option (Fin s)) ℚ} (e : aeval (fun o : Option _ => o.elim q w) Q = 0)
    (ne : ev (β p) (aeval (fun o : Option _ => o.elim q w) (pderiv none Q)) ≠ 0) (a : Fin s) :
    fderiv ℂ (fun z => ev (β z) q) p (Pi.single a 1) = ev (β p) (δ a q) := by
  have aux_sym_4537 : ∀ o : Option (Fin s), o.elim q w ∈ aux_sym_899 δ L₀ n := Option.rec m (S.mem' n)
  have aux_sym_1372 := fun o => aux_lem_22892 (hL (.inl (aux_sym_4537 o)))
  have t := h.self_of_nhds.1
  have z0 : ∀ y : L → ℂ, aux_sym_3628 y → ev y 0 = 0 := fun y t => by simpa using t.aux_sym_5331 0
  have d := (aeval_sum_lem_14 (fun o : Option _ => (aux_sym_4205 aux_sym_5420 (o.elim q w)).differentiableAt.hasFDerivAt) Q).unique
    ((hasFDerivAt_const (0 : ℂ) p).congr_of_eventuallyEq (h.mono fun z c => (c.1.comp aux_sym_1372 Q).symm.trans (by rw [e, z0 _ c.1])))
  have d1 := congrArg (fun T : aux_sym_8737 s →L[ℂ] ℂ => T (Pi.single a 1)) d
  have d2 := congrArg (ev (β p)) (aux_sym_2832.K.mvpoly_aeval_eq_of_derivation_lem_25 (δ a) (fun o : Option _ => o.elim q w) Q)
  rw [e, map_zero, z0 _ t, t.aux_decl_262 (fun _ => aeval_mem_of_mvpoly_lem_48 aux_sym_1372 _) fun o => aux_lem_22892 (hL (S.aux_lem_18731 (aux_sym_4537 o) a))] at d2
  have d3 : ∀ b, fderiv ℂ (fun z => ev (β z) (w b)) p (Pi.single a 1) = ev (β p) (δ a (w b)) := fun b => by
    rw [EventuallyEq.fderiv_eq (h.mono fun z c => c.2 b), (hasFDerivAt_apply b p).fderiv,
      show δ a (w b) = (1 : Matrix _ _ K) a b from congrFun (congrFun S.dual a) b, one_apply]
    split_ifs with c
    · simpa [c] using (t.aux_sym_5331 1).symm
    · simp [c, z0 _ t]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Fintype.sum_option, Option.elim_none,
    Option.elim_some, ContinuousLinearMap.zero_apply, ContinuousLinearMap.add_apply, d3, ← t.comp aux_sym_1372] at d1 d2
  exact mul_left_cancel₀ ne (add_right_cancel (d1.trans d2))
lemma AuxStruct23.nhds_list_le_lem (G : AuxStruct77 δ L₀ β p n) {j : ℕ} (hx : ∀ a, x a ∈ aux_sym_899 δ L₀ j) (x0 : aux_sym_2727 δ x ≠ 0) (hq : q ∈ aux_sym_899 δ L₀ j) :
    ∀ l : List (Fin s), j + l.length ≤ n → aux_sym_1254 (fun z b a => ev (β z) (aux_decl_266 δ x b (w a))) l (fun z => ev (β z) q) =ᶠ[𝓝 p]
      fun z => ev (β z) (aux_sym_9569 δ x l q)
  | [], _ => .rfl
  | b :: l, hl => by
    have hl' : j + l.length ≤ n := (Nat.le_succ _).trans hl
    have m := mono hl' (aux_sym_7336 hx hq l)
    filter_upwards [(AuxStruct23.nhds_list_le_lem G hx x0 hq l hl').fderiv (𝕜 := ℂ), G] with z c d
    refine (congrArg (fun T : aux_sym_8737 s →L[ℂ] ℂ => T fun a => ev (β z) (aux_decl_266 δ x b (w a))) c).trans ?_
    rw [aux_sym_9569, S.sum_lem_263 x0, d.2.1.aux_decl_262 (fun a => aux_lem_22892 (hL (aux_mem_lem_1232 (fun a => mono ((Nat.le_add_right _ _).trans hl) (hx a))
      (S.mem' n a) b))) fun a => aux_lem_22892 (hL (S.aux_lem_18731 m a)), pi_eq_sum_univ' fun a => ev (β z) (aux_decl_266 δ x b (w a))]
    simp only [map_sum, map_smul, smul_eq_mul, d.2.2 _ m]
lemma AuxStruct23.bound (G : AuxStruct77 δ L₀ β p n) {T C : ℝ} {m i e : ℕ} (aux_sym_8380 : 0 ≤ T) (C0 : 0 ≤ C)
    (H : ∀ A (x : ℝ), AnalyticAt ℂ A p → 1 ≤ x → (∀ q ∈ L₀, aux_sym_4028 (β p) q ≤ 1 → AuxNs251 A i (fun z => ev (β z) q) p x) →
      ‖(of (A p)).det‖ ^ m * T ≤ C * x ^ e) {x₀ : Fin s → K} (t₀ : Top δ L₀ (aux_sym_4028 (β p)) 0 x₀) (t' : Top δ L₀ (aux_sym_4028 (β p)) n x') :
    ∀ k, k * i ≤ n → ∀ x, Top δ L₀ (aux_sym_4028 (β p)) (k * i) x → T ^ k * aux_sym_4028 (β p) (aux_sym_2727 δ x₀) ^ (3 ^ i * e) ≤
      (C * aux_sym_4028 (β p) (aux_sym_2727 δ x') ^ m) ^ k * aux_sym_4028 (β p) (aux_sym_2727 δ x) ^ (3 ^ i * e) := by
  obtain ⟨aux_sym_5420, pt, -⟩ := G.self_of_nhds
  have V := pt.aux_sym_2124 (NormedField.toAbsoluteValue ℂ)
  have r : ∀ j ≤ n, ∀ a ∈ aux_sym_899 δ L₀ (j + 1), a ∈ aux_sym_7723 L := fun j h a c => aux_lem_22892 (hL (mono (Nat.succ_le_succ h) c))
  intro k
  induction k with
  | zero => exact fun _ x t => by simpa using pow_le_pow_left₀ (V.nn _) (t.le fun a => ⟨mono (by simp) (t₀.1 a).1, (t₀.1 a).2⟩) _
  | succ k ih =>
    intro hk x₂ t₂
    rw [Nat.succ_mul] at hk t₂
    have hk' : k * i ≤ n := (Nat.le_add_right _ _).trans hk
    obtain ⟨x, t⟩ := S.top V (r _ hk')
    have p0 := S.aux_sym_233 V t
    have x0 : aux_sym_2727 δ x ≠ 0 := fun c => by rw [c, V.zero] at p0; exact p0.false
    have aux_sym_4537 := fun a => (t.1 a).1
    have o : 1 ≤ aux_sym_4028 (β p) (aux_sym_2727 δ x₂) / aux_sym_4028 (β p) (aux_sym_2727 δ x) :=
      (one_le_div p0).2 (t₂.le fun a => ⟨mono (Nat.le_add_right _ _) (aux_sym_4537 a), (t.1 a).2⟩)
    have b := H (fun z b a => ev (β z) (aux_decl_266 δ x b (w a))) _ (analyticAt_pi_iff.2 fun _ => analyticAt_pi_iff.2 fun _ => aux_sym_4205 aux_sym_5420 _)
      (one_le_pow₀ (n := 3 ^ i) o) fun q hq aux_sym_1323 l hl => by
        rw [(S.nhds_list_le_lem hL G aux_sym_4537 x0 (mono (Nat.zero_le _) hq) l (by omega)).self_of_nhds]
        exact (S.aux_sym_3864 V (r _ hk) t t₂ (mono (Nat.zero_le _) hq) aux_sym_1323 l (by omega)).trans
          (pow_le_pow_right₀ o (Nat.pow_le_pow_right three_pos hl))
    have d : _ = (of fun b a => ev (β p) (aux_decl_266 δ x b (w a))).det := pt.det (M := of fun b a => aux_decl_266 δ x b (w a)) fun b a => r _ hk' _ (aux_mem_lem_1232 aux_sym_4537 (S.mem' _ a) b)
    rw [S.aux_eq_lem_2613 x0, det_nonsing_inv, Ring.inverse_eq_inv] at d
    have d' : ‖(of fun b a => ev (β p) (aux_decl_266 δ x b (w a))).det‖ = (aux_sym_4028 (β p) (aux_sym_2727 δ x))⁻¹ :=
      (congrArg norm d.symm).trans (V.aux_decl_130 (r _ hk' _ (S.aux_sym_6734 aux_sym_4537)) (r _ hk' _ (S.inv' _ _ (S.aux_sym_6734 aux_sym_4537))))
    rw [d', ← pow_mul, div_pow, inv_pow, inv_mul_le_iff₀ (pow_pos p0 m), ← mul_assoc, ← mul_div_assoc,
      le_div_iff₀ (pow_pos p0 _)] at b
    have c := pow_le_pow_left₀ (V.nn _) (t'.le fun a => ⟨mono hk' (aux_sym_4537 a), (t.1 a).2⟩) m
    have n1 := V.nn (aux_sym_2727 δ x')
    have aux_sym_6544 := V.nn (aux_sym_2727 δ x₂)
    calc _ = T * (T ^ k * aux_sym_4028 (β p) (aux_sym_2727 δ x₀) ^ (3 ^ i * e)) := by ring
      _ ≤ T * _ := mul_le_mul_of_nonneg_left (ih hk' x t) aux_sym_8380
      _ = (C * aux_sym_4028 (β p) (aux_sym_2727 δ x') ^ m) ^ k * (T * aux_sym_4028 (β p) (aux_sym_2727 δ x) ^ (3 ^ i * e)) := by ring
      _ ≤ _ * (aux_sym_4028 (β p) (aux_sym_2727 δ x') ^ m * C * aux_sym_4028 (β p) (aux_sym_2727 δ x₂) ^ (3 ^ i * e)) :=
        mul_le_mul_of_nonneg_left (b.trans (by gcongr)) (by positivity)
      _ = _ := by ring

end aux_sym_6671.Z.aux_sym_3900
