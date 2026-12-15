import Proofs.PolynomialRings.MatrixLinearNs1998InjTypeclass

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1080.CoreArithmeticNs2944
open PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.MatrixLinearNs1998.InjTypeclass Primrec
theorem core_arithmetic_eq_lem_14890 (t u : ℕ → ℂ) (n : ℕ) : coreArithmeticDef_1216 t u (2 * n) = t n := by rw [coreArithmeticDef_1216, if_pos (by omega), Nat.mul_div_cancel_left n two_pos]
theorem core_arithmetic_eq_lem_18580 (t u : ℕ → ℂ) (n : ℕ) : coreArithmeticDef_1216 t u (2 * n + 1) = u n := by rw [coreArithmeticDef_1216, if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
theorem matrixDef_316 : Primrec fun n : ℕ => 2 * n := nat_mul.comp (const 2) .id
theorem coeff_tot_deg_le_of_abs_lem (L : PolynomialRingsStruct2) {p q : ℕ → ℕ} (hp : Primrec p) (hq : Primrec q) : L.G fun k t => t (p k) = t (q k) := by
  have := L.all _ (fun _ => 0) (L.core_arithmetic_eq_lem_22754 _ id (fun k n => if n = 0 then 2 * p k else if n = 1 then 2 * q k else 2 * 0 + 1) L.add .id
    (Primrec.ite (Primrec.eq.comp snd (const 0)) (matrixDef_316.comp (hp.comp fst)) (Primrec.ite (Primrec.eq.comp snd (const 1)) (matrixDef_316.comp (hq.comp fst)) (const _))).to₂) (const 0)
  refine (show _ = _ from funext₂ fun k t => propext ?_).subst (motive := L.G) this
  show (∀ u : ℕ → ℂ, _ → coreArithmeticDef_1216 t u (2 * p k) = coreArithmeticDef_1216 t u (2 * q k) + coreArithmeticDef_1216 t u (2 * 0 + 1)) ↔ _
  simp only [core_arithmetic_eq_lem_14890, core_arithmetic_eq_lem_18580]
  exact ⟨fun h => (h 0 fun _ _ => rfl).trans (add_zero _), fun h u z => by rw [z 0 le_rfl, add_zero, h]⟩
section
variable {Γ Δ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} (h : ArtinGaloisNs82 Γ Δ σ) (ι : Γ.α → Type) [∀ a, InjTypeclass (ι a)]
include h
theorem core_arithmetic_eq_lem_8464 : ArtinGaloisNs82 (Γ.polynomialRingsDef_562 ι) (Δ.polynomialRingsDef_562 fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩ := by
  obtain ⟨e, ⟨g, logSuppCoeffDef, hg⟩, v, coreArithmeticDef_584, core_arithmetic_eq_lem_15176⟩ := h
  refine ⟨e, ⟨g, logSuppCoeffDef, fun z => hg z.1⟩, fun k n => if n % 2 = 0 then 2 * v k (n / 2) else n, (Primrec.ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0))
    (matrixDef_316.comp (coreArithmeticDef_584.comp fst (nat_div.comp snd (const 2)))) snd).to₂, fun z => funext fun n => ?_⟩
  show coreArithmeticDef_1216 (Γ.arr (σ z.1)) _ n = coreArithmeticDef_1216 (Δ.arr z.1) _ (if n % 2 = 0 then 2 * v (Δ.enc z.1) (n / 2) else n)
  by_cases c : n % 2 = 0
  · rw [if_pos c, core_arithmetic_eq_lem_14890, coreArithmeticDef_1216, if_pos c, core_arithmetic_eq_lem_15176]
    rfl
  · rw [if_neg c, coreArithmeticDef_1216, coreArithmeticDef_1216, if_neg c, if_neg c]
theorem core_arithmetic_eq_lem_14610 {P : Γ.α → Prop} (p : PolynomialRingsNs1076 Γ P) : PolynomialRingsNs1076 Δ fun b => P (σ b) := by
  obtain ⟨e, ⟨g, logSuppCoeffDef, hg⟩, v, coreArithmeticDef_584, core_arithmetic_eq_lem_15176⟩ := h
  obtain ⟨P', a, b⟩ := p
  exact ⟨_, Δ.L.core_arithmetic_eq_lem_22754 P' g v (e.symm.subst (motive := fun L : PolynomialRingsStruct2 => L.G P') a) logSuppCoeffDef coreArithmeticDef_584, fun x => (b _).trans (congrArg₂ P' (hg x) (core_arithmetic_eq_lem_15176 x)).to_iff⟩
theorem core_arithmetic_eq_lem_23720 {F : Γ.α → ℂ} (p : WittSubspaceNs282 Γ F) : WittSubspaceNs282 Δ fun b => F (σ b) := core_arithmetic_eq_lem_14610 (core_arithmetic_eq_lem_8464 h fun _ => Unit) p
theorem core_arithmetic_eq_lem_12780 {v : ∀ a, ι a} (p : PolynomialRingsNs280 Γ v) : PolynomialRingsNs280 Δ fun b => v (σ b) :=
  let ⟨_, ⟨g, logSuppCoeffDef, hg⟩, _⟩ := h
  let ⟨f, pf, hf⟩ := p
  ⟨fun n => f (g n), pf.comp logSuppCoeffDef, fun b => (hf _).trans (congrArg f (hg b))⟩
end
theorem artinGaloisDef_16 : IsPolynomialRingsEqPred1008 := by
  intro Γ ι _
  refine ⟨⟨rfl, ⟨id, .id, fun _ => rfl⟩, fun _ n => n, Primrec₂.right, fun _ => rfl⟩,
    ⟨rfl, ⟨fun n => n.unpair.1, fst.comp unpair, fun z => (congrArg Prod.fst (Nat.unpair_pair _ _)).symm⟩, fun _ n => n, Primrec₂.right, fun _ => rfl⟩,
    ⟨rfl, ⟨id, .id, fun _ => rfl⟩, fun _ n => 2 * n, (matrixDef_316.comp snd).to₂, fun z => funext fun n => (core_arithmetic_eq_lem_14890 _ _ n).symm⟩,
    ⟨fun n => n.unpair.2, snd.comp unpair, fun z => (congrArg Prod.snd (Nat.unpair_pair _ _)).symm⟩,
    ⟨_, coeff_tot_deg_le_of_abs_lem Γ.L (p := fun _ => 2 * 0 + 1) (q := fun k => 2 * (2 * k.unpair.2 + 1)) (const _) (matrixDef_316.comp (succ.comp (matrixDef_316.comp (snd.comp unpair)))), fun z => ?_⟩,
    fun Δ σ h => ⟨fun Θ τ h' => ⟨h'.1.trans h.1, core_arithmetic_eq_lem_12780 h' _ h.2.1, ?_⟩, fun v p => ⟨h.1, ?_, h.2.2⟩, core_arithmetic_eq_lem_8464 h ι, fun P => core_arithmetic_eq_lem_14610 h, fun F => core_arithmetic_eq_lem_23720 h, ?_, ?_,
      fun v => core_arithmetic_eq_lem_12780 h ι, fun P ⟨⟨N, a, b⟩, c⟩ => ⟨⟨_, core_arithmetic_eq_lem_12780 h _ a, fun x => b _⟩, core_arithmetic_eq_lem_23720 (core_arithmetic_eq_lem_8464 h ι) c⟩⟩⟩
  · simp only [core_arithmetic_eq_lem_14890, core_arithmetic_eq_lem_18580, Nat.unpair_pair]
    exact Eq.congr (inj.extend_apply z.2 0 ()).symm (inj.extend_apply z.1.1.2 0 z.1.2).symm
  · obtain ⟨v, coreArithmeticDef_584, core_arithmetic_eq_lem_15176⟩ := h.2.2
    obtain ⟨-, ⟨g, logSuppCoeffDef, hg⟩, w, tensorPower, hw⟩ := h'
    exact ⟨fun k n => w k (v (g k) n), (tensorPower.comp fst (coreArithmeticDef_584.comp (logSuppCoeffDef.comp fst) snd)).to₂, fun b => (core_arithmetic_eq_lem_15176 _).trans (congrArg₂ (fun s k => s ∘ v k) (hw b) (hg b))⟩
  · obtain ⟨g, logSuppCoeffDef, hg⟩ := h.2.1
    obtain ⟨f, pf, hf⟩ := p
    exact ⟨fun n => (g n).pair (f n), Primrec₂.natPair.comp logSuppCoeffDef pf, fun b => congrArg₂ Nat.pair (hg b) (hf b)⟩
  · obtain ⟨g, logSuppCoeffDef, hg⟩ := h.2.1
    exact fun p ⟨q, a, b⟩ => ⟨fun n => q (g n), a.comp logSuppCoeffDef, fun x => (b _).trans (congrArg q (hg x)).to_iff⟩
  · obtain ⟨g, logSuppCoeffDef, hg⟩ := h.2.1
    exact fun ⟨b, m, pb, pm, e⟩ => ⟨fun n => b (g n), fun k n => m (g k) n, pb.comp logSuppCoeffDef, pm.comp₂ (logSuppCoeffDef.comp fst).to₂ Primrec₂.right, fun x =>
      (hg x).subst (motive := fun k => (∀ i : ι (σ x), cd i < b k) ∧ ∀ n, m k n ↔ ∃ i : ι (σ x), cd i = n) (e _)⟩
end PolynomialRingsNs1080.CoreArithmeticNs2944
