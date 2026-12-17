import Proofs.Padic.PadicMatrixIdeal
import Proofs.MvPolynomial.MvpolySubmoduleLinearMap30
import Proofs.MvPolynomial.MvpolyMatrixDetIff4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2111.M
open Matrix aux_sym_6671.aux_sym_2902 aux_sym_6671.Z.AuxNs34 Filter Topology
open MvPolynomial (eval X zeroLocus vanishingIdeal eval_X eval_C aeval)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_138 aux_sym_4014 AuxNs39)

section
variable {ι A : Type} [Fintype ι]
lemma aux_lem_19451 {E : Set (ι → ℂ)} (h : ∀ e ∈ E, ∃ h, eval e h ≠ 0 ∧ ∀ z, aux_sym_1100 E z → eval z h ≠ 0 → z ∈ E) {z : ι → ℂ} (hz : aux_sym_1100 E z) :
    z ∈ closure E := by
  have pr : ∀ y : ι → ℂ, (RingHom.ker (eval y)).IsPrime := fun y => RingHom.ker_isPrime _
  obtain ⟨P, p1, p2⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal ℂ E) (J := RingHom.ker (eval z)) fun p u => hz p u
  obtain ⟨g, g1, g2⟩ := Z.A.ideal_le_lem_37 p1
  obtain ⟨e, e1, e2⟩ : ∃ e ∈ E, eval e g ≠ 0 := by
    by_contra! w
    exact g1 (p1.1.2 w)
  obtain ⟨f, f1, f2⟩ := h e e1
  exact closure_mono (fun y u => f2 y (fun Q q => u.1 Q (p1.1.2 q)) u.2)
    (Z.A.aux_lem_10846 p1.1.1 (fun w => f1 (g2 _ (pr e) (fun _ u => u e e1) e2 w)) fun _ u => p2 u)
omit [Fintype ι] in
lemma aux_sym_8479 {K : Type} [Field K] (ν : AbsoluteValue K ℝ) {l : Filter A} {e : A → ι → K} {z : ι → K}
    (h : ∀ i, Tendsto (fun a => ν (e a i - z i)) l (𝓝 0)) (P : MvPolynomial ι K) :
    Tendsto (fun a => ν (eval (e a) P - eval z P)) l (𝓝 0) := by
  letI := ν.toNormedField
  exact tendsto_iff_norm_sub_tendsto_zero.1 ((P.continuous_eval.tendsto z).comp
    (tendsto_pi_nhds.2 fun i => tendsto_iff_norm_sub_tendsto_zero.2 (h i)))
lemma aux_decl_25 (ν : AbsoluteValue ℂ ℝ) (𝒰 : Ultrafilter A) {e : A → ι → ℂ} (b : ∀ i, ∃ B, ∀ᶠ a in (𝒰 : Filter A), ν (e a i) ≤ B)
    {F : Set (ι → ℂ)} (f : F.Finite) (h : ∀ z, (∀ P, Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0) → eval z P = 0) → z ∈ F) :
    ∃ z ∈ F, ∀ i, Tendsto (fun a => ν (e a i - z i)) 𝒰 (𝓝 0) := by
  have aux_sym_2926 : ∀ P, ∃ B, ∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) ≤ B := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨ν c, .of_forall fun a => by rw [eval_C]⟩
    | add P Q p q =>
      obtain ⟨⟨B, p⟩, B', q⟩ := p, q
      exact ⟨B + B', (p.and q).mono fun a k => by rw [map_add]; exact (ν.add_le _ _).trans (add_le_add k.1 k.2)⟩
    | mul_X P i p =>
      obtain ⟨⟨B, p⟩, B', q⟩ := p, b i
      exact ⟨B * B', (p.and q).mono fun a k => by
        rw [map_mul (eval _), eval_X, map_mul]; exact mul_le_mul k.1 k.2 (ν.nonneg _) ((ν.nonneg _).trans k.1)⟩
  have sq : ∀ P Q (B : ℝ), (∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) ≤ B * ν (eval (e a) Q)) →
      Tendsto (fun a => ν (eval (e a) Q)) 𝒰 (𝓝 0) → Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0) := fun P Q B k t =>
    squeeze_zero' (.of_forall fun _ => ν.nonneg _) k (mul_zero B ▸ t.const_mul B)
  let J : Ideal (MvPolynomial ι ℂ) := ⟨⟨⟨{P | Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0)}, fun p q => squeeze_zero
    (fun _ => ν.nonneg _) (fun _ => by rw [map_add]; exact ν.add_le _ _) (add_zero (0 : ℝ) ▸ Tendsto.add p q)⟩, by simp⟩,
    fun P Q => (aux_sym_2926 P).elim fun B k => sq _ Q B (k.mono fun a k => by
      rw [smul_eq_mul, map_mul (eval _), map_mul]; exact mul_le_mul_of_nonneg_right k (ν.nonneg _))⟩
  have o : 1 ∉ J := fun k : Tendsto _ _ _ => by simp at k
  have pr : J.IsPrime := ⟨(Ideal.ne_top_iff_one J).2 o, fun {P Q} k => or_iff_not_imp_left.2 fun n => by
    obtain ⟨δ, d, n⟩ : ∃ δ > 0, ¬ ∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) < δ := by
      by_contra! w
      exact n (tendsto_order.2 ⟨fun _ c => .of_forall fun _ => c.trans_le (ν.nonneg _), w⟩)
    exact sq Q _ δ⁻¹ ((Ultrafilter.eventually_not.2 n).mono fun a c => by
      rw [map_mul (eval _), map_mul, le_inv_mul_iff₀ d]; exact mul_le_mul_of_nonneg_right (not_lt.1 c) (ν.nonneg _)) k⟩
  obtain ⟨z, m, le⟩ := (pr.inf_le' (s := f.toFinset) (f := fun z => RingHom.ker (eval z))).1 fun P k => Z.A.aux_lem_28347 pr o fun y hy _ =>
    Finset.inf_le (f := fun z => RingHom.ker (eval z)) (f.mem_toFinset.2 (h y hy)) k
  refine ⟨z, f.mem_toFinset.1 m, fun i => ?_⟩
  have : Tendsto _ _ _ := le (show X i - MvPolynomial.C (z i) ∈ RingHom.ker (eval z) by simp)
  simpa only [map_sub, eval_X, eval_C] using this
lemma aux_sym_2745 {B : Type} (𝒰 : Ultrafilter A) {f : A → B} {S : Set B} (h : S.Finite) (m : ∀ a, f a ∈ S) :
    ∃ a₀, ∀ᶠ a in (𝒰 : Filter A), f a = f a₀ := by
  obtain ⟨b, -, k⟩ := (𝒰.eventually_exists_mem_iff (P := fun b a => f a = b) h).1 (.of_forall fun a => ⟨_, m a, rfl⟩)
  obtain ⟨a, rfl⟩ := k.exists
  exact ⟨a, k⟩
lemma mem_of_complex_lem_41 {V : ValuationSubring ℂ} (h : ∀ q : ℚ, (q : ℂ) ∈ V) {a : ℂ} (m : IsAlgebraic ℚ a) : a ∈ V :=
  (IsIntegrallyClosed.isIntegral_iff.1 (m.isIntegral.map_of_comp_eq (T := V) ((algebraMap ℚ ℂ).codRestrict V h) (RingHom.id ℂ)
    rfl)).elim fun b e => (show b.1 = a from e) ▸ b.2
lemma aux_sym_7711 {V : ValuationSubring ℂ} {s : V.toSubring →+* ℂ} (f : ringHomSubringComplexDef_2 s) (h : ∀ q : ℚ, (q : ℂ) ∈ V) (ξ : ι → V.toSubring) {P}
    (k : ∀ τ : aux_sym_5908, (∀ a ∈ aux_sym_4014, τ a = a) → eval (fun j => τ (ξ j)) P = 0) : eval (fun j => s (ξ j)) P = 0 := by
  refine Z.mvpoly_aeval_iff_lem_12.2 (fun Q q => ?_) P (Z.A.aux_lem_14740 ι _ P k)
  let φ : aux_sym_4014 →+* V.toSubring := (algebraMap aux_sym_4014 ℂ).codRestrict _ fun a => mem_of_complex_lem_41 h (Z.A.aux_sym_1647 a)
  have e := MvPolynomial.eval₂_comp_left s φ ξ Q
  rw [show MvPolynomial.eval₂ φ ξ Q = 0 from Subtype.ext ((MvPolynomial.eval₂_comp_left V.toSubring.subtype φ ξ Q).trans q), map_zero,
    show s.comp φ = algebraMap aux_sym_4014 ℂ from RingHom.ext fun a => f _ (Z.A.aux_sym_1647 a)] at e
  exact e.symm
end

variable {D : AuxStruct54} {C : D.AuxNs171} {σ τ : aux_sym_5908} {x x' y y' : aux_sym_3583 D.n ℝ} {u w : ℕ → aux_sym_5046 D.n ℤ} {M : ℕ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)}
variable (c₀ c₁) in
def aux_sym_10280 : Set (Fin (C.r M) ⊕ Fin (C.r 3) → ℂ) :=
  {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ C.θ 3 x c₁ ≠ 0 ∧ e = Sum.elim (aux_sym_138 (C.θ M) c₀ x) (aux_sym_138 (C.θ 3) c₁ x)}
section
variable (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M)
include M0 aux_sym_7414
lemma aux_sym_1626 (m : C.AuxNs1714 σ y y' u) (c₀ : Fin (C.r M)) : ∃ P : Fin (C.r M) → MvPolynomial (Fin (C.r M) ⊕ Fin (C.r M)) ℂ,
    ∀ τ : aux_sym_5908, τ (C.ζ M) = σ (C.ζ M) → ∀ x ∈ D.X, C.θ M x c₀ ≠ 0 → ((∀ k, eval (Sum.elim (fun i => τ (aux_sym_138 (C.θ M) c₀ x i))
      (aux_sym_138 (C.θ M) c₀ x)) (P k) = 0) ↔ (auxDef_13783 C).aux_sym_2561 τ u M x x) := by
  obtain ⟨A, a, h⟩ := C.lin M σ y y' u M0 aux_sym_7414 m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  refine ⟨fun k => ∑ l, MvPolynomial.C (A k l) * X (.inr l) - (∑ l, MvPolynomial.C (A c₀ l) * X (.inr l)) * X (.inl k),
    fun τ z x hx n => ?_⟩
  have ex := C.ex M (τ.trans σ.symm) M0 aux_sym_7414 (σ.symm_apply_eq.2 z)
  obtain ⟨x₂, t, m₁, t1⟩ := ex.1 x hx
  obtain ⟨-, h₂, s, s0, e₂⟩ := ex.2 _ _ _ m₁ t1
  obtain ⟨x₃, v, m₂, v1⟩ := (h x₂ h₂).1
  obtain ⟨s', s1, e₃⟩ := (h x₂ h₂).2 _ _ m₂ v1
  have m₃ := C.mul _ _ _ _ _ _ _ m₁ m₂
  rw [show (τ.trans σ.symm).trans σ = τ from RingEquiv.ext fun _ => σ.apply_symm_apply _] at m₃
  have c₃ : aux_sym_2711 M (v M * t M) (u M) := mul_one (u M) ▸ aux_sym_6724 v1 t1
  have h₃ := (C.wf _ _ _ _ m₃).2.1
  have n' := (map_ne_zero τ).2 n
  obtain ⟨r, aux_sym_6612, e⟩ : ∃ r : ℂ, r ≠ 0 ∧ A *ᵥ C.θ M x₃ = r • fun i => τ (aux_sym_138 (C.θ M) c₀ x i) :=
    ⟨s' * σ s * τ (C.θ M x c₀), mul_ne_zero (mul_ne_zero s1 ((map_ne_zero σ).2 s0)) n', e₃.trans (funext fun i => by
      simp only [e₂, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, aux_sym_138, map_div₀]
      field_simp)⟩
  simp only [map_sub, map_sum, map_mul, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
  refine Iff.trans (b := aux_sym_5591 (C.θ M x₃) (C.θ M x)) ⟨fun k => ?_, fun ⟨q, _, k⟩ => ?_⟩ (((C.base M M0 aux_sym_7414).1.sep _ h₃ _ hx).trans
    ⟨fun ⟨β, g, k⟩ => ⟨_, by simpa only [← k] using ((aux_lem_419 D (auxDef_13783 C) _ _ _ _ m₃).2.2.1 β (aux_sym_10111 aux_sym_7414 g)).1,
      one_mul (u M) ▸ aux_sym_6724 (aux_sym_8451 g) c₃⟩, fun k => ?_⟩)
  · have q : aux_sym_138 (C.θ M) c₀ x = ((A *ᵥ aux_sym_138 (C.θ M) c₀ x) c₀ / r) • C.θ M x₃ :=
      mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 a.isUnit) (by
        rw [mulVec_smul, e, smul_smul, div_mul_cancel₀ _ aux_sym_6612]; exact funext k)
    generalize (A *ᵥ aux_sym_138 (C.θ M) c₀ x) c₀ / r = b at q
    rw [aux_eq_lem_8349, inv_smul_eq_iff₀ n, smul_smul] at q
    exact ⟨_, left_ne_zero_of_mul ((congrFun q c₀).symm.trans_ne n), q⟩
  · have q : A *ᵥ aux_sym_138 (C.θ M) c₀ x = ((C.θ M x c₀)⁻¹ * q * r) • fun i => τ (aux_sym_138 (C.θ M) c₀ x i) := by
      rw [mul_smul, mul_smul, ← e, ← mulVec_smul, ← k, ← mulVec_smul, aux_eq_lem_8349]
    exact fun l => (congrFun q l).trans (congrArg (· * _) ((congrFun q c₀).trans (by
      rw [Pi.smul_apply, aux_sym_138, div_self n, map_one, smul_eq_mul, mul_one])).symm)
  obtain ⟨β, g, _, rfl, k⟩ := (auxDef_13783 C).aux_mem_lem_869 M0 aux_sym_7414 (aux_lem_21845 (i M M0)) ⟨_, m₃, c₃⟩ k ⟨1, one_mem _, x, rfl, (aux_sym_10665.P.aux_sym_324 x).symm⟩
  exact ⟨β, g, k⟩
lemma aux_sym_4629 (h : ∀ a ∈ aux_sym_4014, τ a = a) (m : x ∈ D.X) :
    ∃ x' t, C.AuxNs1714 τ x x' t ∧ aux_sym_2711 M (t M) 1 ∧ AuxNs39 D.X (C.θ M) τ x x' ∧ AuxNs39 D.X (C.θ 3) τ x x' := by
  have ex := C.ex M τ M0 aux_sym_7414 (h _ (aux_mem_lem_1129 C M0 aux_sym_7414))
  obtain ⟨x', t, aux_sym_5336, aux_sym_5555⟩ := ex.1 x m
  exact ⟨x', t, aux_sym_5336, aux_sym_5555, ex.2 _ _ _ aux_sym_5336 aux_sym_5555,
    (C.ex 3 τ three_pos dvd_rfl (h _ (aux_mem_lem_1129 C three_pos dvd_rfl))).2 _ _ _ aux_sym_5336 (C.wf _ _ _ _ aux_sym_5336).2.2.1⟩
lemma aux_sym_347 (cn : aux_sym_10665.auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) {z} (h : aux_sym_1100 (aux_sym_10280 c₀ c₁) z) (m : y ∈ D.X) (n : C.θ 3 y c₁ ≠ 0) (e : z ∘ .inr = aux_sym_138 (C.θ 3) c₁ y) :
    ∃ γ ∈ D.aux_sym_5807 3, C.θ M (aux_sym_47 γ y) c₀ ≠ 0 ∧ aux_sym_138 (C.θ M) c₀ (aux_sym_47 γ y) = z ∘ .inl := by
  obtain ⟨c, -⟩ := aux_sym_1771 D
  have B := (C.base M M0 aux_sym_7414).1
  obtain ⟨𝒰, hE, le⟩ := mem_closure_iff_ultrafilter.1 (aux_lem_19451 (by
    rintro _ ⟨x, m, n, n', rfl⟩
    obtain ⟨S, s1, s2⟩ := B.model.aux_sym_4076 x m
    refine ⟨(∏ i ∈ S, X (.inl i)) * X (.inr c₁), ?_, fun z hz h => ?_⟩
    · simp only [map_mul, map_prod, eval_X]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i w => div_ne_zero (Finset.prod_ne_zero_iff.1 s2 i w) n) (div_ne_zero n' n')
    simp only [map_mul, map_prod, eval_X] at h
    obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := aux_lem_18162 B (hz.map .inl (by rintro _ ⟨x, m, n, -, rfl⟩; exact ⟨x, m, n, rfl⟩)) ⟨_, s1, left_ne_zero_of_mul h⟩
    have aux_sym_9215 := (eq_of_complex_lem_720 cn c aux_lem_20394 (fun γ g => ⟨γ, aux_sym_10111 aux_sym_7414 g, (one_mul _).trans (mul_one _).symm⟩) C M0 aux_sym_7414 (a := c₁)
      (hz.map id (by rintro _ ⟨x, m, n, -, rfl⟩; exact ⟨x, m, n, rfl, congrArg (aux_sym_138 (C.θ 3) c₁) (aux_sym_1759 x).symm⟩)) aux_sym_2778 y2 h_step_28263).trans
      (congrArg _ (aux_sym_1759 y))
    exact ⟨y, aux_sym_2778, y2, (div_ne_zero_iff.1 ((congrFun aux_sym_9215 c₁).symm.trans_ne (right_ne_zero_of_mul h))).1, by
      rw [← h_step_28263, ← aux_sym_9215]; exact (Sum.elim_comp_inl_inr z).symm⟩) h)
  obtain ⟨q, hq⟩ := Eventually.choice (l := 𝒰.toFilter) (r := fun e x => x ∈ D.X ∧ C.θ M x c₀ ≠ 0 ∧ C.θ 3 x c₁ ≠ 0 ∧
    e = Sum.elim (aux_sym_138 (C.θ M) c₀ x) (aux_sym_138 (C.θ 3) c₁ x)) hE
  have t := tendsto_pi_nhds.1 (tendsto_id'.2 le)
  obtain ⟨T, t1, t2⟩ := (aux_sym_5404 C).model.aux_sym_4076 y m
  obtain ⟨g, x, aux_sym_2778, y2, h_step_28263, aux_sym_9215, h_step_20990⟩ := tendsto_eventually_ne_zero_of_finset_lem c (aux_sym_5404 C) three_pos 𝒰 (z := q) (u := z ∘ .inr) (hq.mono fun _ a => ⟨a.1, a.2.2.1⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inr i)).congr' (hq.mono fun _ a => congrArg (· ∘ Sum.inr) a.2.2.2)) t1
    (e ▸ Finset.prod_ne_zero_iff.2 fun i w => div_ne_zero (Finset.prod_ne_zero_iff.1 t2 i w) n)
  obtain ⟨δ, d, rfl⟩ := ((aux_sym_5404 C).sep _ m _ aux_sym_2778).1 (aux_sym_4935 n aux_sym_9215 (congrFun (h_step_20990.trans e)))
  obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := aux_sym_205 M0 𝒰 (g := fun e => (g e)⁻¹) (y2.mono fun _ => inv_mem)
  refine ⟨β * δ, mul_mem aux_sym_8407 d, ?_⟩
  rw [aux_sym_10665.P.aux_sym_10662]
  refine ne_zero_of_tendsto_eventually_lem c B (aux_sym_3705 aux_sym_8407 aux_sym_2778) (tendsto_nhds_of_filter_lem_5 aux_sym_8407 h_step_28263) (x := q) ((hq.and aux_sym_6691).mono fun e a => ⟨a.1.2.1, ?_⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inl i)).congr' (hq.mono fun _ a => congrArg (· ∘ Sum.inl) a.2.2.2))
  have := aux_lem_1605 B a.2 a.1.1
  rwa [inv_inv, aux_sym_10665.P.aux_sym_10662] at this
lemma aux_lem_29929 (m : y ∈ D.X) : ((fun γ => aux_sym_138 (C.θ M) c₀ (aux_sym_47 γ y)) '' D.aux_sym_5807 3).Finite := by
  have := NeZero.mk M0.ne'
  refine (Set.finite_range fun B => aux_sym_138 (C.θ M) c₀ (aux_sym_47 (Classical.epsilon fun γ => γ ∈ D.aux_sym_5807 3 ∧ aux_sym_8374 M γ.1 = B) y)).subset ?_
  rintro _ ⟨γ, g, rfl⟩
  obtain ⟨b, e⟩ := Classical.epsilon_spec (p := fun β => β ∈ D.aux_sym_5807 3 ∧ aux_sym_8374 M β.1 = aux_sym_8374 M γ.1) ⟨γ, g, rfl⟩
  have := aux_lem_28525 (c₀ := c₀) (aux_lem_1605 (C.base M M0 aux_sym_7414).1 ((aux_iff_lem_611 b g).2 (aux_lem_1067.2 e)) (aux_sym_3705 g m))
  rw [← aux_sym_10665.P.aux_sym_10662, inv_mul_cancel_right] at this
  exact ⟨_, this⟩
end

lemma eq_of_prime_lem_32 {p n : ℕ} [Fact p.Prime] (g : ℕ → Fin n → Fin n → ℤ_[p]) : ∃ G : aux_sym_5046 n ℤ_[p], ∀ j, ∃ i ≥ j, aux_sym_3555 j (of (g i)) = aux_sym_3555 j G := by
  obtain ⟨G, -, φ, m, t⟩ := isCompact_univ.tendsto_subseq fun i => Set.mem_univ (g i)
  refine ⟨G, fun j => ?_⟩
  obtain ⟨i, a, b⟩ := ((eventually_ge_atTop j).and ((tendsto_iff_norm_sub_tendsto_zero.1 t).eventually_le_const
    (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-j : ℤ)))).exists
  exact ⟨φ i, a.trans (m.id_le i), norm_iff_lem_12.2 fun k k' => ((norm_le_pi_norm _ k').trans (norm_le_pi_norm (g (φ i) - G) k)).trans b⟩

theorem aux_sym_8947 (cn : aux_sym_10665.auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) : auxDef_8289 := fun D C p _ V s y y' i r f q m m' h => by
  suffices H : ∀ j, ∃ γ ∈ D.aux_sym_5807 3, ∀ (σ σ' : aux_sym_5908) (a a' : aux_sym_5046 D.n ℤ_[p]), (∀ z, σ z ∈ V ↔ z ∈ V) →
      (∀ z z' : V.toSubring, σ z = z' → σ' (s z) = s z') → aux_sym_7954 C σ y y a → aux_sym_7954 C σ' y' y' a' → aux_sym_3555 j (a' * aux_decl_54 γ.1) = aux_sym_3555 j (aux_decl_54 γ.1 * a) by
    choose γ g H using H
    obtain ⟨G, k⟩ := eq_of_prime_lem_32 fun j => aux_decl_54 (p := p) (γ j).1
    refine ⟨G, fun j => (k j).elim fun i e => ⟨γ i, g i, aux_iff_lem_1690.2 e.2.symm⟩, fun σ σ' a a' a1 a2 a3 aux_sym_6438 => aux_eq_lem_15306 fun j => ?_⟩
    obtain ⟨i, l, e⟩ := k j
    rw [map_mul, map_mul, ← e, ← map_mul, ← map_mul]
    exact aux_eq_lem_4025 l (H i σ σ' a a' a1 a2 a3 aux_sym_6438)
  intro j
  have M0 := aux_sym_4182 (p := p) (j := j)
  have aux_sym_7414 := dvd_mul_right 3 (p ^ j)
  have n : C.θ 3 y i ≠ 0 := fun z => (aux_sym_5404 C).model.ne y m (funext fun k => by rw [(h k).1, z, mul_zero]; rfl)
  have n' : C.θ 3 y' i ≠ 0 := fun z => (aux_sym_5404 C).model.ne y' m' (funext fun k => by rw [(h k).2, z, mul_zero]; rfl)
  obtain ⟨c₀, n0, b⟩ := aux_lem_12891 V ((C.base _ M0 aux_sym_7414).1.model.ne y m)
  obtain ⟨γ, g, n1, e⟩ := aux_sym_347 (c₀ := c₀) M0 aux_sym_7414 cn aux_sym_1771 (z := fun l => s (Sum.elim (fun k => ⟨_, b k⟩) r l)) (fun P k => aux_sym_7711 f q _ fun τ t => by
    obtain ⟨x, _, -, -, aux_sym_7167, aux_sym_4350⟩ := aux_sym_4629 (C := C) M0 aux_sym_7414 t m
    exact k _ ⟨x, aux_sym_7167.2.1, (of_complex_lem_913 aux_sym_7167 _).2 n0, (of_complex_lem_913 aux_sym_4350 _).2 n, funext (Sum.rec (eq_of_complex_lem_246 aux_sym_7167 c₀) fun l =>
      (congrArg τ (eq_div_of_mul_eq n (h l).1.symm)).trans (eq_of_complex_lem_246 aux_sym_4350 i l))⟩) m' n' (funext fun l => eq_div_of_mul_eq n' (h l).2.symm)
  refine ⟨γ⁻¹, inv_mem g, fun σ σ' a a' a1 a2 a3 aux_sym_6438 => ?_⟩
  obtain ⟨u, k, -⟩ := id a3
  obtain ⟨P, hP⟩ := aux_sym_1626 M0 aux_sym_7414 k c₀
  have z0 := (C.base _ M0 aux_sym_7414).2
  have aux_sym_7014 : IsAlgebraic ℚ (σ (C.ζ (3 * p ^ j))) := z0.algHom σ.toRingHom.toRatAlgHom
  obtain ⟨v, v1, v2⟩ := (hP σ' ((congrArg σ' (f ⟨_, mem_of_complex_lem_41 q z0⟩ z0).symm).trans ((a2 _ ⟨_, mem_of_complex_lem_41 q aux_sym_7014⟩ rfl).trans (f _ aux_sym_7014))) _
    (aux_sym_3705 g m') n1).1 fun l => by
      refine Eq.trans (congrArg (eval · _) (funext ?_)) (aux_sym_7711 f q (Sum.elim (fun k => ⟨_, (a1 _).2 (b k)⟩) fun k => ⟨_, b k⟩) fun τ t => ?_)
      · exact Sum.rec (fun k => (congrArg σ' (congrFun e k)).trans (a2 _ _ rfl)) (congrFun e)
      obtain ⟨x, w, aux_sym_3055, aux_sym_2416, aux_sym_7167, -⟩ := aux_sym_4629 (C := C) M0 aux_sym_7414 t m
      obtain ⟨w', aux_sym_9490, aux_sym_4648⟩ := C.inv _ _ _ _ aux_sym_3055
      refine Eq.trans (congrArg (eval · _) (funext ?_)) ((hP ((τ.symm.trans σ).trans τ) ((congrArg (fun z => τ (σ z))
        (τ.symm_apply_eq.2 (t _ (aux_mem_lem_1129 C M0 aux_sym_7414)).symm)).trans (t _ (mem_algebraicClosure_iff.2 aux_sym_7014))) x aux_sym_7167.2.1 ((of_complex_lem_913 aux_sym_7167 _).2 n0)).2
        ⟨_, C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ aux_sym_9490 k) aux_sym_3055, ?_⟩ l)
      · exact Sum.rec (fun k => congrArg (fun z => τ (σ z)) (τ.symm_apply_eq.2 (eq_of_complex_lem_246 aux_sym_7167 c₀ k).symm).symm) (eq_of_complex_lem_246 aux_sym_7167 c₀)
      have := aux_lem_30736 (aux_lem_4726 (aux_sym_6724 aux_sym_6933 aux_sym_2416)) (aux_sym_4648 _ M0)
      rw [mul_one] at this
      simpa only [one_mul, mul_one] using aux_sym_6724 aux_sym_2416 (aux_sym_6724 (aux_sym_6933 (A := u (3 * p ^ j))) this)
  have aux_sym_6135 := aux_lem_27912 g aux_sym_6438
  rw [map_mul _ _ a, aux_lem_22748 a3 k M0 (dvd_mul_left _ _) aux_sym_6933, ← aux_lem_22748 aux_sym_6135 v1 M0 (dvd_mul_left _ _) v2, ← map_mul, ← mul_assoc,
    ← map_mul, γ.inv_mul, map_one, one_mul]

theorem aux_sym_4327 (cn : aux_sym_10665.auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) : normDef_2 := fun D C p _ v y i η m n aux_sym_5940 => by
  by_contra! H
  choose x x1 aux_sym_9368 H using fun k : ℕ => H _ (Nat.one_div_pos_of_nat (n := k))
  obtain ⟨j, hj⟩ := norm_lt_lem_35 (p := p) (n := D.n) aux_sym_5940
  have M0 := aux_sym_4182 (p := p) (j := j)
  have aux_sym_7414 := dvd_mul_right 3 (p ^ j)
  have d := dvd_mul_left (p ^ j) 3
  generalize 3 * p ^ j = M at M0 aux_sym_7414 d
  have := NeZero.mk M0.ne'
  have B := C.base M M0 aux_sym_7414
  have aux_sym_4537 : ∀ k, ∃ c, C.θ M (x k) c ≠ 0 ∧ ∀ l, v.ν (aux_sym_138 (C.θ M) c (x k) l) ≤ 1 := fun k => by
    obtain ⟨c', n'⟩ := Function.ne_iff.1 (B.1.model.ne _ (x1 k))
    have : Nonempty (Fin (C.r M)) := ⟨c'⟩
    obtain ⟨c, h⟩ := Finite.exists_max fun c => v.ν (C.θ M (x k) c)
    exact ⟨c, v.ν.pos_iff.1 ((v.ν.pos n').trans_le (h c')), fun l => (map_div₀ v.ν _ _).trans_le (div_le_one_of_le₀ (h l) (v.ν.nonneg _))⟩
  obtain ⟨c₀, h0⟩ := (hyperfilter ℕ).eventually_exists_iff.1 (.of_forall aux_sym_4537)
  have o : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => div_le_one_of_le₀ (le_add_of_nonneg_left k.cast_nonneg) (by positivity)
  have n' : ∀ k, C.θ 3 (x k) i ≠ 0 := fun k z => ((aux_sym_9368 k i).trans_le (o k)).ne (by rw [z, div_self n]; simp)
  obtain ⟨_, ⟨_, ⟨γ, g, rfl⟩, rfl⟩, t⟩ := aux_decl_25 v.ν (hyperfilter ℕ) (e := fun k => Sum.elim (aux_sym_138 (C.θ M) c₀ (x k)) (aux_sym_138 (C.θ 3) i (x k)))
    (Sum.rec (fun l => ⟨1, h0.mono fun k a => a.2 l⟩) fun l => ⟨_, .of_forall fun k => sub_le_iff_le_add.1
      ((v.ν.le_sub _ _).trans ((aux_sym_9368 k l).le.trans (o k)))⟩) ((aux_lem_29929 (c₀ := c₀) M0 aux_sym_7414 m).image (Sum.elim · (aux_sym_138 (C.θ 3) i y))) fun z hz => by
      have e : z ∘ .inr = aux_sym_138 (C.θ 3) i y := funext fun l => sub_eq_zero.1 (by
        have := hz (X (.inr l) - MvPolynomial.C (aux_sym_138 (C.θ 3) i y l))
        simp only [map_sub, eval_X, eval_C] at this
        exact this (squeeze_zero (fun _ => v.ν.nonneg _) (fun k => (aux_sym_9368 k l).le)
          (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)))
      obtain ⟨γ, g, -, e'⟩ := aux_sym_347 (c₀ := c₀) M0 aux_sym_7414 cn aux_sym_1771 (fun P k => hz P (tendsto_const_nhds.congr' (h0.mono fun l a =>
        (v.ν.eq_zero.2 (k _ ⟨_, x1 l, a.1, n' l, rfl⟩)).symm))) m n e
      exact ⟨_, ⟨γ, g, e'⟩, e ▸ Sum.elim_comp_inl_inr z⟩
  have n1 : C.θ M (aux_sym_47 γ y) c₀ ≠ 0 := fun z => one_ne_zero (tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (t (.inl c₀))
    (h0.mono fun k a => by simp [aux_sym_138, z, a.1]))
  choose σ a a' s1 s2 aux_sym_7098 aux_sym_9858 using fun k => H k _ (inv_mem g)
  have aux_sym_4813 := fun k => aux_lem_27912 g (s2 k)
  have aux_sym_2697 := fun k => aux_lem_27912 g (aux_sym_7098 k)
  simp only [← aux_sym_10665.P.aux_sym_10662, mul_inv_cancel, aux_sym_10665.P.aux_sym_324] at aux_sym_2697
  choose u u1 _ using id aux_sym_4813
  choose w aux_sym_3055 _ using id aux_sym_2697
  obtain ⟨k₀, hk⟩ := aux_sym_2745 (hyperfilter ℕ) (f := fun k => (σ k (C.ζ M), aux_sym_8374 M (u k M), aux_sym_8374 M (w k M)))
    (((minpoly ℚ (C.ζ M)).rootSet_finite ℂ).prod Set.finite_univ) fun k => ⟨Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero B.2.isIntegral,
      (Polynomial.aeval_algHom_apply (σ k).toRingHom.toRatAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])⟩, trivial⟩
  simp only [Prod.mk.injEq] at hk
  obtain ⟨P, hP⟩ := aux_sym_1626 M0 aux_sym_7414 (aux_sym_3055 k₀) c₀
  obtain ⟨u', aux_sym_8753, aux_sym_10939⟩ := C.inv _ _ _ _ (u1 k₀)
  obtain ⟨v', v1, v2⟩ := (hP (σ k₀) rfl _ (aux_sym_3705 g m) n1).1 fun l => v.ν.eq_zero.1 (tendsto_nhds_unique_of_eventuallyEq
    tendsto_const_nhds (aux_sym_8479 v.ν (l := hyperfilter ℕ) (e := fun k => Sum.elim (fun l => σ k (aux_sym_138 (C.θ M) c₀ (x k) l)) (aux_sym_138 (C.θ M) c₀ (x k)))
      (z := Sum.elim (fun l => σ k₀ (aux_sym_138 (C.θ M) c₀ (aux_sym_47 γ y) l)) (aux_sym_138 (C.θ M) c₀ (aux_sym_47 γ y))) (Sum.rec (fun l => (t (.inl l)).congr'
        (hk.mono fun k e => (s1 k _).symm.trans (congrArg v.ν ((map_sub _ _ _).trans (congrArg (_ - ·) ((σ k₀).symm_apply_eq.1
          (eq_of_complex_lem_246 ((C.ex M ((σ k).trans (σ k₀).symm) M0 aux_sym_7414 ((σ k₀).symm_apply_eq.2 e.1)).2 _ _ _ (C.mul _ _ _ _ _ _ _ (u1 k) aux_sym_8753)
            (aux_lem_30736 (aux_sym_6724 aux_sym_6933 (aux_lem_1067.2 e.2.1)) (aux_sym_10939 M M0))) c₀ l))))))) fun l => t (.inl l)) (P l))
    ((hk.and h0).mono fun k e => by
      simp only [(hP (σ k) e.1.1 _ (x1 k) e.2.1).2 ⟨_, aux_sym_3055 k, aux_lem_1067.2 e.1.2.2⟩ l, zero_sub, v.ν.map_neg]))
  have e := (aux_lem_22748 (aux_sym_2697 k₀) (aux_sym_3055 k₀) M0 d aux_sym_6933).trans (aux_lem_22748 (aux_sym_4813 k₀) v1 M0 d v2).symm
  rw [map_mul, map_mul, map_mul, map_mul, ((γ.isUnit.map aux_decl_54).map (aux_sym_3555 j)).mul_right_inj, ((γ⁻¹.isUnit.map aux_decl_54).map (aux_sym_3555 j)).mul_left_inj] at e
  obtain ⟨k, k', l⟩ := aux_sym_9858 k₀
  exact (hj _ _ e k k').not_ge l

end aux_sym_6671.AuxNs2111.M
