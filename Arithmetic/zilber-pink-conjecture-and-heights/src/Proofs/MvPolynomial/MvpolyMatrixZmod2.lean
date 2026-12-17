import Proofs.MvPolynomial.MvpolyPolyMatrixLe32
import Proofs.Matrix.MatrixSubmonoidZmodLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.E
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54 Filter Topology
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 aux_sym_4240 aux_sym_4958 AuxNs400 AuxNs163 aux_sym_305)
open aux_sym_9078.aux_sym_6091 (AuxNs32 mvpolyComplexDef_27 aux_sym_7026 aux_sym_4323 mvpolyOptionDef aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 aux_sym_907 aux_sym_81 aux_sym_68 eq_of_complex_lem_1012 of_complex_lem_350 complexDef_549)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
open aux_sym_9078.aux_sym_6091.R (aux_iff_lem_1464 aux_lem_21917 aux_lem_17835 tendsto_nhds_lem_211 aux_decl_1015 eventually_filter_mem_lem_5 aux_lem_149 lt_of_tendsto_nhds_lem)
open aux_sym_9078.AuxNs6879 (aux_ne_zero_lem_866 aux_lem_32162)

section
variable {n : ℕ} {r : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} {f f' : ℂ → ℂ}
theorem aeval_of_mvpoly_complex_lem_7 {κ : Type} {F : ℂ → κ → ℂ} (h : ∀ k, aux_sym_9484 r y (F · k)) (P : MvPolynomial κ ℤ) :
    aux_sym_9484 r y fun u => aeval (F u) P := by
  refine aux_iff_lem_1464.2 ⟨?_, fun u hu => aux_sym_9078.aux_sym_3096.aux_sym_8037 _ (fun k => (aux_iff_lem_1464.1 (h k)).2 u hu) P⟩
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using analyticOnNhd_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p k a => simp only [map_mul, aeval_X]; exact a.mul (h k).1
theorem aux_sym_4427 (e : ℤ) {u : ℂ} (h : u ∈ AuxNs14) : u + e ∈ AuxNs14 := by simpa [AuxNs14] using h
theorem aux_lem_31440 (h : aux_sym_9484 r y f) (e : ℤ) : aux_sym_9484 r y fun u => f (u + e) := aux_iff_lem_1464.2
  ⟨fun u hu => AnalyticAt.comp (g := f) (h.1 _ (aux_sym_4427 e hu)) (by fun_prop), fun u hu => by
    have := (aux_iff_lem_1464.1 h).2 _ (aux_sym_4427 e hu)
    rwa [show aux_sym_7026 r y (u + e) = aux_sym_7026 r y u by unfold aux_sym_7026; rw [aux_sym_9078.AuxNs6879.eq_of_complex_lem_13 e rfl]] at this⟩
theorem eventually_filter_ne_zero_lem_2 {q : ℚ} (h : complexTendstoNhdsDef_5 f q) : ∀ᶠ u in comap im atTop, f u ≠ 0 :=
  let ⟨_, a, b⟩ := h; (b.eventually_ne a).mono fun _ k => left_ne_zero_of_mul k

variable (pu : complexDef_549) (o : aux_sym_83 r y u₀ O) (h : aux_sym_9484 r y f)
include pu o h
theorem aux_iff_lem_324 {c : ℂ} (z : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c)) : O.valuation (f u₀) < 1 ↔ c = 0 := by
  refine ⟨fun a => ?_, fun a => lt_of_tendsto_nhds_lem pu o h (a ▸ z)⟩
  by_cases h0 : f u₀ = 0
  · exact tendsto_nhds_unique_of_eventuallyEq z tendsto_const_nhds ((aux_decl_1015.eventually eventually_filter_mem_lem_5).mono fun _ => o.2.1 f h h0 _)
  obtain ⟨q, -, b⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  exact tendsto_nhds_unique z (tendsto_nhds_lem_211 b (not_le.1 fun k => a.not_ge
    ((map_one _).ge.trans ((o.2.2 _ _ _ _ (of_complex_lem_350 r y).1 h (of_complex_lem_350 r y).2 b).2 k))))
theorem aux_lem_19921 (h0 : f u₀ ≠ 0) : ∀ᶠ u in comap im atTop, f u ≠ 0 := let ⟨_, _, b⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩; eventually_filter_ne_zero_lem_2 b
variable (h' : aux_sym_9484 r y f') (h0 : f' u₀ ≠ 0)
include h' h0
theorem conv (l : O.valuation (f u₀) ≤ O.valuation (f' u₀)) :
    ∃ c, Tendsto (fun u => f u / f' u) (comap im atTop) (𝓝 c) := by
  by_cases h1 : f u₀ = 0
  · exact ⟨0, tendsto_const_nhds.congr' (eventually_filter_mem_lem_5.mono fun u k => by simp [o.2.1 f h h1 u k])⟩
  obtain ⟨q, -, a⟩ := pu _ r y f h ⟨u₀, o.1, h1⟩
  obtain ⟨q', -, a'⟩ := pu _ r y f' h' ⟨u₀, o.1, h0⟩
  obtain ⟨s, rfl, s0⟩ : ∃ s, q = q' + s ∧ 0 ≤ s :=
    ⟨_, (add_sub_cancel _ _).symm, sub_nonneg.2 ((o.2.2 _ _ _ _ h h' a a').1 l)⟩
  obtain ⟨c, e⟩ : ∃ c, Tendsto (fun u => aux_sym_9078.ex (s * u)) (comap im atTop) (𝓝 c) := by
    rcases s0.eq_or_lt with rfl | s0
    · exact ⟨aux_sym_9078.ex 0, by simpa only [Rat.cast_zero, zero_mul] using tendsto_const_nhds⟩
    refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.2 ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_comap.const_mul_atTop (r := 2 * Real.pi * s) (by positivity))).congr fun t => ?_)⟩
    simp [aux_sym_9078.AuxNs6879.aux_lem_1349, mul_assoc]
  obtain ⟨_, -, a⟩ := a
  obtain ⟨_, b, a'⟩ := a'
  refine ⟨_, ((a.mul e).div a' b).congr fun u => ?_⟩
  rw [Pi.div_apply, Rat.cast_add, add_mul, aux_lem_32162, ← div_div, div_mul_cancel₀ _ (aux_ne_zero_lem_866 _), div_div_div_cancel_right₀ (aux_ne_zero_lem_866 _)]
theorem aux_sym_9393 (z : Tendsto (fun u => f u / f' u) (comap im atTop) (𝓝 0)) : O.valuation (f u₀ / f' u₀) < 1 := by
  rw [map_div₀, div_lt_one₀ (O.valuation.pos_iff.2 h0)]
  by_contra! l
  have h1 := O.valuation.pos_iff.1 ((O.valuation.pos_iff.2 h0).trans_le l)
  obtain ⟨c, a⟩ := conv pu o h' h h1 l
  have := aux_lem_149
  exact zero_ne_one ((zero_mul c).symm.trans (tendsto_nhds_unique_of_eventuallyEq (z.mul a) tendsto_const_nhds
    (((aux_lem_19921 pu o h h1).and (aux_lem_19921 pu o h' h0)).mono fun u k => (div_mul_div_cancel₀ k.2).trans (div_self k.1))))
omit h0 in
theorem shift (e : ℤ) : (f u₀ = 0 ↔ f (u₀ + e) = 0) ∧
    (f u₀ / f' u₀ ∈ O → O.valuation (f (u₀ + e) / f' (u₀ + e) - f u₀ / f' u₀) < 1) := by
  have z : ∀ {f}, aux_sym_9484 r y f → (f u₀ = 0 ↔ f (u₀ + e) = 0) := fun h => ⟨fun a => o.2.1 _ h a _ (aux_sym_4427 e o.1),
    fun a => by simpa using o.2.1 _ (aux_lem_31440 h e) a _ (aux_sym_4427 (-e) o.1)⟩
  refine ⟨z h, fun a => ?_⟩
  by_cases h0 : f' u₀ = 0
  · simp [h0, (z h').1 h0]
  have h1 := mt (z h').2 h0
  obtain ⟨c, b⟩ := conv pu o h h' h0 (by rwa [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.2 h0)] at a)
  have := (b.comp (show Tendsto (· + (e : ℂ)) (comap im atTop) (comap im atTop) from tendsto_comap_iff.2
    (tendsto_comap.congr fun u => by simp))).sub b
  rw [sub_self c] at this
  rw [div_sub_div _ _ h1 h0]
  refine (aux_sym_9393 pu o (aux_lem_17835 (aux_lem_21917 (aux_lem_31440 h e) h') (aux_lem_21917 (aux_lem_31440 h' e) h)) (aux_lem_21917 (aux_lem_31440 h' e) h')
    (mul_ne_zero h1 h0) (this.congr' ?_) :)
  filter_upwards [aux_lem_19921 pu o (aux_lem_31440 h' e) h1, aux_lem_19921 pu o h' h0] with u k k' using div_sub_div (f (u + e)) (f u) k k'
end

theorem aux_sym_3790 {n l : ℕ} (hl : l.Prime) {A : aux_sym_5046 n ℤ} (h : IsNilpotent (A - 1)) : ∃ k, aux_sym_3555 l A ^ l ^ k = 1 := by
  obtain ⟨k, e⟩ := h.map (Int.castRingHom (ZMod l)).mapMatrix
  have := Fact.mk hl
  rcases n with _ | n
  · exact ⟨0, Subsingleton.elim _ _⟩
  replace e := pow_eq_zero_of_le (Nat.lt_pow_self hl.one_lt).le e
  rw [map_sub, map_one, sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, sub_eq_zero] at e
  exact ⟨k, e⟩

theorem aux_sym_5532 (hX : AuxStruct23.complexContinuousNormDef_2) (pu : complexDef_549) : subgroupPrimeDef_4 := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ Y J g R 𝒮 Γ r y β e M γ κ u₀ O m₀ l Y' Λ v v' h B o lp aux_sym_5201 nil li => ?_⟩
  have aux_sym_5436 := aux_lem_1617 hX h B Λ
  rw [show (fun j => Λ.U I.c₀ (R.pt j (aux_sym_5466 γ.1 (β u₀)).1)) = _ from funext (aux_eq_lem_15893 h (B.2 _ o.1) γ.1)]
  intro U
  cases t : I.t
  · refine ⟨nofun, fun p => ?_⟩
    have k := aux_sym_5201 _ (aux_sym_4427 (-e) o.1)
    rw [show u₀ + (-e : ℤ) + e = u₀ by simp] at k
    obtain ⟨E, a, b⟩ := p (Λ.ι (R.ρ false (γ * M * γ.1⁻¹))) fun P Q => by
      have F := aeval_of_mvpoly_complex_lem_7 (F := fun u => Sum.elim (β u).2 (Λ.aux_sym_8248 (Λ.ι (R.ρ false γ))⁻¹ (Λ.U I.c₀ (R.pt false (β u).1))))
        (Sum.forall.2 ⟨aux_lem_20542 h B, fun a => aux_sym_5436 _ _⟩)
      have := shift pu o (F P) (F Q) (-e)
      rwa [show (β (u₀ + _)).2 = _ from (congrArg Prod.snd k).symm, show Λ.aux_sym_8248 _ (Λ.U I.c₀ (R.pt false (β (u₀ + _)).1)) =
        Λ.aux_sym_8248 (Λ.ι (R.ρ false (γ * M * γ.1⁻¹))) (U false) from funext fun a => .symm ((congrFun ((congrArg
          (fun q : AuxNs473 g (Fin m) => Λ.U I.c₀ (R.pt false q.1)) k).trans (aux_eq_lem_15893 h (B.2 _ (aux_sym_4427 (-e) o.1)) M false)) _).trans
            (by simp [aux_sym_899.aux_sym_8248]))] at this
    obtain ⟨k, c⟩ := aux_sym_3790 lp nil
    obtain ⟨i, c⟩ := exists_pow_eq_self_of_coprime (((lp.coprime_iff_not_dvd.2 a).symm.pow_right k).coprime_dvd_right
      (orderOf_dvd_of_pow_eq_one (x := Λ.red (Λ.ι (R.ρ false (γ * M * γ.1⁻¹)))) (by
        rw [← map_pow, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, conj_pow, map_mul, map_mul, map_pow, Λ.aux_sym_5807 (R.ρ false M),
          c, mul_one, ← map_mul, mul_inv_cancel, map_one])))
    exact (congrArg (Commute · v) (c.trans (Λ.aux_sym_5807 _))).mp (b.pow_left i)
  obtain ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := li t
  have lm : ∀ {j b}, AuxNs6770 D (fun u => R.pt j (β u).1) b → C.θ 3 b I.c₀ ≠ 0 → ∀ a, Tendsto (fun t : ℝ =>
      Λ.U I.c₀ (R.pt j (β (t * Complex.I)).1) a) atTop (𝓝 (Λ.U I.c₀ b a)) := fun k z a =>
    (complex_tendsto_lem_6 hX h B k (Λ.aux_sym_5811 a)).div ((complex_tendsto_lem_6 hX h B k ((aux_sym_151 C).aux_sym_5811 _)).pow _) (pow_ne_zero _ z)
  have key : ∀ g, AuxNs297 Λ U O g ↔ g = Λ.ι (R.ρ true γ * κ * (R.ρ false γ)⁻¹) := fun g => by
    refine (forall_congr' fun a => aux_iff_lem_324 pu o (aux_lem_17835 (aux_sym_5436 false _) (aux_sym_5436 true _))
      ((lm aux_sym_8407 aux_sym_3389 _).sub (lm aux_sym_6691 (aux_lem_27303 κ aux_sym_8407.1 aux_sym_3389).1 _))).trans ?_
    rw [aux_eq_lem_14590 κ aux_sym_8407.1 aux_sym_3389, map_mul, map_mul, map_inv, mul_assoc, ← inv_mul_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul, eq_comm]
    exact ⟨fun k => Subtype.ext (Equiv.ext fun ω => Λ.sep b aux_sym_8407.1 _ _ fun a => (div_left_inj' (pow_ne_zero _ aux_sym_3389)).1
      (sub_eq_zero.1 (k (a, ω)))), fun k a => sub_eq_zero.2 (congrArg (Λ.aux_sym_8248 · (Λ.U I.c₀ b) a) k)⟩
  exact ⟨fun _ => ⟨_, (key _).2 rfl⟩, fun ⟨g, a, b⟩ => by rwa [(key g).1 a, Λ.aux_sym_5807] at b⟩

end aux_sym_6671.H.E
