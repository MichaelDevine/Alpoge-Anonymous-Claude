import Proofs.MvPolynomial.MvpolyMatrixAlgHomEq4
import Proofs.Derivation.DerivationMvpolyMatrixLe7
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2880
open Matrix Complex aux_sym_9078 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type} [Fintype X]

def complexDef_256 (c₀ : aux_sym_6119 g M) (T : aux_sym_3628 (g + r)) (k : AuxStruct297) (o : aux_sym_6554 r) (ω : aux_sym_6119 g M → k) (d : aux_sym_6119 g M → aux_sym_6119 g M → k) : Prop :=
  ∃ w, (∀ b, (ω b : ℂ) = aux_decl_452 M (aux_sym_358 T) c₀ 0 w b) ∧ ∀ c c', aux_sym_2832.co M T (o, c) ≠ 0 → (d c c' : ℂ) = aux_decl_452 M (aux_sym_358 T) c (aux_sym_2814 T o) w c'
theorem log_le_lem_26 {x E : ℝ} (hE : 1 ≤ E) (h0 : 0 ≤ x) (h : x ≤ E) : posLog x ≤ Real.log E := by
  rw [Real.posLog_eq_log_max_one h0]
  exact Real.log_le_log (by positivity) (max_le hE h)
theorem aux_sym_8037 {ι G : Type} [Field G] [CharZero G] (K : Subfield G) {x : ι → G} (h : ∀ i, x i ∈ K)
    (P : MvPolynomial ι ℚ) : aeval x P ∈ K := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, eq_ratCast]; exact SubfieldClass.ratCast_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (h i)
theorem aux_sym_9398 {k : AuxStruct297} (v : AbsoluteValue k ℝ) (V : ValuationSubring ℂ) (h : ∀ p : k, (p : ℂ) ∈ V ↔ v p ≤ 1) {z : k}
    (e : V.valuation (z : ℂ) = 1) : v z = 1 := by
  have z0 : z ≠ 0 := by
    rintro rfl
    simp at e
  have a := (h z⁻¹).1 ((V.valuation_le_one_iff _).1 (by
    rw [show ((z⁻¹ : k) : ℂ) = (z : ℂ)⁻¹ from rfl, map_inv₀, e, inv_one]))
  rw [map_inv₀] at a
  exact le_antisymm ((h z).1 ((V.valuation_le_one_iff _).1 e.le)) ((inv_le_one₀ (v.pos z0)).1 a)

variable {S : AuxNs2700} {D : AuxStruct249 S (aux_sym_6554 r) (aux_sym_6119 g M) X} {T : ℕ → aux_sym_3628 (g + r)} {𝒟 : aux_sym_6119 g M → aux_sym_6119 g M → aux_sym_6119 g M → aux_sym_8800 g M}
theorem aux_sym_6097.aux_decl_322 (L : aux_sym_6097 D T 𝒟) (χ m) {c : aux_sym_6554 r → aux_sym_6119 g M} (h : aux_sym_2832.co M (T m) (none, c none) ≠ 0) : (D.aux_decl_322 χ c m : ℂ) =
    ∏ μ, (aux_sym_2832.co M (T m) (some μ, c (some μ)) / aux_sym_2832.co M (T m) (none, c none)) ^ D.e χ (some μ) := by
  have e := prod_eq_of_complex_sum_lem (fun o => aux_sym_2832.co M (T m) (o, c o)) _ (L.sum χ) h
  rw [Fintype.prod_option, div_self h, _root_.one_zpow, one_mul] at e
  rw [e]
  change algebraMap (S.k m) ℂ (D.l χ m * (∏ o, D.x o (c o) ^ D.e χ o) m) = _
  rw [Finset.prod_apply, map_mul, map_prod]
  refine (congrArg (· * _) (L.l χ m)).trans (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun o _ => ?_))
  rw [Pi.pow_apply, map_zpow₀, ← mul_zpow]
  exact congrArg (· ^ _) ((congrArg (_ * ·) (L.x o _ m)).trans (mul_div_cancel₀ _ (L.ne m o)))

theorem aux_sym_6097.aux_decl_7 (L : aux_sym_6097 D T 𝒟) (tan : derivationComplexDerivDef_4 g M) (aux_sym_2320 : matrixComplexExpDef_19) (h4 : 4 ∣ M) (hM : 0 < M) {𝔲 : Sub r} (ho : ↑D.k₀ = S.o)
    (alg : ∀ x, IsAlgebraic D.k₀ (aux_sym_8122 S x) → aux_sym_8122 S x ∈ D.k₀) (aux_sym_7269 : ∀ a ∈ D.K, a ∈ S.AuxStruct4) (pos : ∃ j, D.gen j ∉ D.k₀)
    (wt : (∀ m, @aux_sym_7418 (S.k m) (S.aux_sym_1319 m) (D.aux_sym_8494 m) (D.w m)) ∧ Tendsto (fun m => D.w m / S.h m) S.𝒰 (𝓝 0))
    (nz : ∀ j m m', aux_sym_2832.co M (T m) j ≠ 0 → aux_sym_2832.co M (T m') j ≠ 0) (rel : ∀ m, D.Rel m = complexDef_256 (D.c₀ none) (T m) (S.k m))
    (aux_sym_8494 : ∀ m, D.aux_sym_8494 m = AuxNs104 M 𝔲 (T m)) (pp : ∀ χ, aux_sym_8204 𝔲 (D.e χ)) : D.AuxNs149 where
  o := ho
  alg := alg
  aux_sym_7269 := aux_sym_7269
  pos := pos
  one := L.aux_sym_62
  nz o c m m' h := L.aux_lem_364.2 (nz _ _ _ (L.aux_lem_364.1 h))
  aux_sym_8229 χ m h := Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (L.ne m o)) ((L.l χ m).symm.trans (congrArg _ h))
  aux_sym_2745 := L.aux_sym_2745
  wt := wt
  aux_sym_7167 := ⟨_, fun o c b => aux_sym_8037 D.K.toSubfield (aux_lem_22924 (· ∈ D.K) (D.K.algebraMap_mem ⟨_, L.aux_sym_2745.1⟩)
    (fun e => ⟨D.K.algebraMap_mem ⟨_, L.aux_sym_2745.2 e⟩, D.K.algebraMap_mem ⟨_, inv_mem (L.aux_sym_2745.2 e)⟩⟩) (fun _ => zero_mem _)
    fun e => AuxStruct249.aux_lem_27281 (.inl (o, e))) _, fun δ => (L.aux_decl_35 tan δ).elim fun _ G => L.aux_sym_7167 G⟩
  aux_sym_4350 δ h o c hc := (L.aux_decl_35 tan δ).elim fun _ G => L.aux_sym_4350 G h o fun m => nz _ _ _ (L.aux_lem_364.1 hc)
  aux_sym_5643 δ o ω d h1 h2 := by
    obtain ⟨Δ, G⟩ := L.aux_decl_35 tan δ
    have a1 := eventually_all.2 fun b => Germ.coe_eq.1 ((h1 b).trans (L.aux_sym_165 G o b))
    have a2 := eventually_all.2 fun c => eventually_all.2 fun c' => eventually_imp_distrib_left.2
      fun h : ∀ m, aux_sym_2832.co M (T m) (o, c) ≠ 0 => Germ.coe_eq.1 ((h2 c c').trans (L.aux_decl_278 G o h c'))
    filter_upwards [a1, a2] with m a1 a2
    rw [rel]
    exact ⟨_, a1, fun c c' h => a2 c c' fun m' => nz _ _ _ h⟩
  fld_1774 := by
    obtain ⟨n, hn⟩ := aux_sym_2320 g M h4 hM
    refine ⟨n * (2 + Fintype.card (aux_sym_6119 g M) * 2), fun m v E o c hE h2 hu hc hb => ?_⟩
    have aux_sym_5432 : 0 < E := zero_lt_one.trans_le hE.1
    obtain ⟨A, a1, a2⟩ := hn (aux_sym_358 (T m)) (L.mem m).2 (S.k m) (D.c₀ none) c (aux_sym_2814 (T m) o) (D.u · m)
      (fun c' => D.x o c' m / D.x o c m) v (Real.log E) (L.ζ m ▸ (D.ζ m).2) (aux_eq_lem_8891 (M := M) (L.mem m).1 _ ▸ L.ne m none)
      (L.aux_lem_10015.2 (L.aux_lem_364.1 hc)) (fun c' => ⟨L.u c' m, L.complex_lem_291 o c c' m, hb c'⟩) (Real.log_nonneg hE.1)
      (by rw [Real.exp_log aux_sym_5432]; exact hE.2)
    refine ⟨A, fun b c' => (a1 b c').trans ?_, fun ω d h b => ?_⟩
    · have aux_sym_8407 := log_le_lem_26 hE.1 (v.nonneg _) h2
      have aux_sym_6691 := Finset.sum_le_card_nsmul Finset.univ _ _ fun e _ =>
        add_le_add (log_le_lem_26 hE.1 (v.nonneg _) (hu e).1) (log_le_lem_26 hE.1 (v.nonneg _) (hu e).2)
      rw [nsmul_eq_mul, Finset.card_univ] at aux_sym_6691
      rw [← Real.le_log_iff_exp_le (pow_pos aux_sym_5432 _), Real.log_pow, Nat.cast_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((add_le_add (add_le_add le_rfl aux_sym_8407) aux_sym_6691).trans (le_of_eq ?_)) (Nat.cast_nonneg _)
      push_cast
      ring
    · rw [rel] at h
      obtain ⟨w, r1, r2⟩ := h
      refine Subtype.ext ((r1 b).trans ((a2 w b).trans ((map_sum (algebraMap (S.k m) ℂ) _ _).trans
        (Finset.sum_congr rfl fun c' _ => ?_)).symm))
      rw [← r2 c c' (L.aux_lem_364.1 hc)]
      rfl
  tor m v c χ V hb hV h := by
    refine aux_sym_9398 v V hV ?_
    by_contra hn
    rw [L.aux_decl_322 χ m (L.aux_lem_364.1 (hb none).1)] at hn
    refine h (aux_sym_8494 m ▸ ⟨_, c, fun Z aux_sym_5944 => ?_, fun o c' => ?_, hn⟩)
    · have := (pp χ).2 Z aux_sym_5944
      rwa [Fintype.sum_option, Option.elim_none, mul_zero, zero_add] at this
    · have := (V.valuation_le_one_iff _).2 ((hV _).2 ((hb o).2 c'))
      rwa [L.aux_sym_8103, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (L.aux_lem_364.1 (hb o).1)))] at this

theorem aux_sym_6097.fin (L : aux_sym_6097 D T 𝒟) (hD : D.AuxNs149) [Nonempty (aux_sym_6119 g M)] (h0 : auxDef_6) (h_step_41160 : intermediateFieldDerivationMatrixDef_3) (aux_sym_3533 : matrixDetSubfieldDef) (flow : derivDef_6)
    (tan : derivationComplexDerivDef_4 g M) (K : Subfield ℂ) (hK : ∀ a ∈ K, aux_sym_157 S.𝒰 (fun _ => a) ∈ D.k₀)
    (h : ∀ m (Δ : aux_sym_3628 (g + r)) (Z : aux_sym_3628 r), Δ.IsSymm → aux_sym_358 Δ = 0 → Z.IsSymm → (∀ f : MvPolynomial (aux_sym_3063 g r M ⊕ X) K,
      (∀ m, aeval (aux_sym_10007 D.c₀ D.e (T m)) f = 0) → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (aux_sym_10007 D.c₀ D.e (aux_sym_8474 (T m) Δ Z s)) f = 0) →
      ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), aux_sym_10007 D.c₀ D.e (aux_sym_8474 (T m) Δ Z s) j = aux_sym_10007 D.c₀ D.e (T m) j) : False := by
  obtain ⟨δ, ⟨j, hj⟩, h1, h2⟩ := hD.aux_sym_216 h0 h_step_41160 aux_sym_3533
  obtain ⟨Δ, G⟩ := L.aux_decl_35 tan δ
  obtain ⟨Z, aux_sym_5944, tr, ev⟩ := L.aux_decl_104 G flow K hK h1 h2
  have := eq_of_complex_deriv_lem_5 (d := 0) (tr j) (ev.mono fun m hm => (hasDerivAt_const _ _).congr_of_eventuallyEq
    (h m _ _ (G.1 m).1 (G.1 m).2 (aux_sym_5944 m) hm j))
  simp only [aux_eq_lem_8306, map_zero] at this
  rcases j with p | χ
  · exact hj ((congrArg δ (aux_sym_3134 (L.x p.1 p.2))).trans this)
  · exact hj ((congrArg δ (aux_sym_3134 (L.l χ))).trans this)

end aux_sym_2832.aux_sym_7288.aux_sym_2880
