import Proofs.MvPolynomial.MvpolyComplexComputableDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_4970.ComplexComputableNs4
open aux_sym_4970.AuxStruct245 aux_sym_4970.AuxStruct245.aux_decl_845 Primrec
theorem aux_lem_19280 (t u : ℕ → ℂ) (n : ℕ) : aux_sym_4646 t u (2 * n) = t n := by rw [aux_sym_4646, if_pos (by omega), Nat.mul_div_cancel_left n two_pos]
theorem eq_of_complex_lem_793 (t u : ℕ → ℂ) (n : ℕ) : aux_sym_4646 t u (2 * n + 1) = u n := by rw [aux_sym_4646, if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
theorem aux_sym_3228 : Primrec fun n : ℕ => 2 * n := nat_mul.comp (const 2) .id
theorem aux_decl_124 (L : ComplexComputableStruct) {p q : ℕ → ℕ} (hp : Primrec p) (hq : Primrec q) : L.G fun k t => t (p k) = t (q k) := by
  have := L.all _ (fun _ => 0) (L.aux_sym_9758 _ id (fun k n => if n = 0 then 2 * p k else if n = 1 then 2 * q k else 2 * 0 + 1) L.add .id
    (Primrec.ite (Primrec.eq.comp snd (const 0)) (aux_sym_3228.comp (hp.comp fst)) (Primrec.ite (Primrec.eq.comp snd (const 1)) (aux_sym_3228.comp (hq.comp fst)) (const _))).to₂) (const 0)
  refine (show _ = _ from funext₂ fun k t => propext ?_).subst (motive := L.G) this
  show (∀ u : ℕ → ℂ, _ → aux_sym_4646 t u (2 * p k) = aux_sym_4646 t u (2 * q k) + aux_sym_4646 t u (2 * 0 + 1)) ↔ _
  simp only [aux_lem_19280, eq_of_complex_lem_793]
  exact ⟨fun h => (h 0 fun _ _ => rfl).trans (add_zero _), fun h u z => by rw [z 0 le_rfl, add_zero, h]⟩
section
variable {Γ Δ : AuxStruct232} {σ : Δ.α → Γ.α} (h : aux_sym_328 Γ Δ σ) (ι : Γ.α → Type) [∀ a, aux_decl_845 (ι a)]
include h
theorem aux_lem_10958 : aux_sym_328 (Γ.aux_sym_5049 ι) (Δ.aux_sym_5049 fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩ := by
  obtain ⟨e, ⟨g, aux_sym_6909, hg⟩, v, aux_sym_2167, aux_sym_6589⟩ := h
  refine ⟨e, ⟨g, aux_sym_6909, fun z => hg z.1⟩, fun k n => if n % 2 = 0 then 2 * v k (n / 2) else n, (Primrec.ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0))
    (aux_sym_3228.comp (aux_sym_2167.comp fst (nat_div.comp snd (const 2)))) snd).to₂, fun z => funext fun n => ?_⟩
  show aux_sym_4646 (Γ.arr (σ z.1)) _ n = aux_sym_4646 (Δ.arr z.1) _ (if n % 2 = 0 then 2 * v (Δ.enc z.1) (n / 2) else n)
  by_cases c : n % 2 = 0
  · rw [if_pos c, aux_lem_19280, aux_sym_4646, if_pos c, aux_sym_6589]
    rfl
  · rw [if_neg c, aux_sym_4646, aux_sym_4646, if_neg c, if_neg c]
theorem aux_lem_18916 {P : Γ.α → Prop} (p : aux_sym_4950 Γ P) : aux_sym_4950 Δ fun b => P (σ b) := by
  obtain ⟨e, ⟨g, aux_sym_6909, hg⟩, v, aux_sym_2167, aux_sym_6589⟩ := h
  obtain ⟨P', a, b⟩ := p
  exact ⟨_, Δ.L.aux_sym_9758 P' g v (e.symm.subst (motive := fun L : ComplexComputableStruct => L.G P') a) aux_sym_6909 aux_sym_2167, fun x => (b _).trans (congrArg₂ P' (hg x) (aux_sym_6589 x)).to_iff⟩
theorem of_complex_lem_878 {F : Γ.α → ℂ} (p : aux_sym_2464 Γ F) : aux_sym_2464 Δ fun b => F (σ b) := aux_lem_18916 (aux_lem_10958 h fun _ => Unit) p
theorem aux_lem_16569 {v : ∀ a, ι a} (p : AuxStruct54 Γ v) : AuxStruct54 Δ fun b => v (σ b) :=
  let ⟨_, ⟨g, aux_sym_6909, hg⟩, _⟩ := h
  let ⟨f, pf, hf⟩ := p
  ⟨fun n => f (g n), pf.comp aux_sym_6909, fun b => (hf _).trans (congrArg f (hg b))⟩
end
theorem aux_decl_92 : mvpolyComplexDef_18 := by
  intro Γ ι _
  refine ⟨⟨rfl, ⟨id, .id, fun _ => rfl⟩, fun _ n => n, Primrec₂.right, fun _ => rfl⟩,
    ⟨rfl, ⟨fun n => n.unpair.1, fst.comp unpair, fun z => (congrArg Prod.fst (Nat.unpair_pair _ _)).symm⟩, fun _ n => n, Primrec₂.right, fun _ => rfl⟩,
    ⟨rfl, ⟨id, .id, fun _ => rfl⟩, fun _ n => 2 * n, (aux_sym_3228.comp snd).to₂, fun z => funext fun n => (aux_lem_19280 _ _ n).symm⟩,
    ⟨fun n => n.unpair.2, snd.comp unpair, fun z => (congrArg Prod.snd (Nat.unpair_pair _ _)).symm⟩,
    ⟨_, aux_decl_124 Γ.L (p := fun _ => 2 * 0 + 1) (q := fun k => 2 * (2 * k.unpair.2 + 1)) (const _) (aux_sym_3228.comp (succ.comp (aux_sym_3228.comp (snd.comp unpair)))), fun z => ?_⟩,
    fun Δ σ h => ⟨fun Θ τ h' => ⟨h'.1.trans h.1, aux_lem_16569 h' _ h.2.1, ?_⟩, fun v p => ⟨h.1, ?_, h.2.2⟩, aux_lem_10958 h ι, fun P => aux_lem_18916 h, fun F => of_complex_lem_878 h, ?_, ?_,
      fun v => aux_lem_16569 h ι, fun P ⟨⟨N, a, b⟩, c⟩ => ⟨⟨_, aux_lem_16569 h _ a, fun x => b _⟩, of_complex_lem_878 (aux_lem_10958 h ι) c⟩⟩⟩
  · simp only [aux_lem_19280, eq_of_complex_lem_793, Nat.unpair_pair]
    exact Eq.congr (inj.extend_apply z.2 0 ()).symm (inj.extend_apply z.1.1.2 0 z.1.2).symm
  · obtain ⟨v, aux_sym_2167, aux_sym_6589⟩ := h.2.2
    obtain ⟨-, ⟨g, aux_sym_6909, hg⟩, w, aux_sym_9569, hw⟩ := h'
    exact ⟨fun k n => w k (v (g k) n), (aux_sym_9569.comp fst (aux_sym_2167.comp (aux_sym_6909.comp fst) snd)).to₂, fun b => (aux_sym_6589 _).trans (congrArg₂ (fun s k => s ∘ v k) (hw b) (hg b))⟩
  · obtain ⟨g, aux_sym_6909, hg⟩ := h.2.1
    obtain ⟨f, pf, hf⟩ := p
    exact ⟨fun n => (g n).pair (f n), Primrec₂.natPair.comp aux_sym_6909 pf, fun b => congrArg₂ Nat.pair (hg b) (hf b)⟩
  · obtain ⟨g, aux_sym_6909, hg⟩ := h.2.1
    exact fun p ⟨q, a, b⟩ => ⟨fun n => q (g n), a.comp aux_sym_6909, fun x => (b _).trans (congrArg q (hg x)).to_iff⟩
  · obtain ⟨g, aux_sym_6909, hg⟩ := h.2.1
    exact fun ⟨b, m, pb, pm, e⟩ => ⟨fun n => b (g n), fun k n => m (g k) n, pb.comp aux_sym_6909, pm.comp₂ (aux_sym_6909.comp fst).to₂ Primrec₂.right, fun x =>
      (hg x).subst (motive := fun k => (∀ i : ι (σ x), cd i < b k) ∧ ∀ n, m k n ↔ ∃ i : ι (σ x), cd i = n) (e _)⟩
end aux_sym_4970.ComplexComputableNs4
