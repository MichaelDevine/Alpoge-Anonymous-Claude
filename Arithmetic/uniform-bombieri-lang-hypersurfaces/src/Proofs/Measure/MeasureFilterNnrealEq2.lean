module

public import Proofs.Measure.MeasurablePrimeDist

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4037
open aux_sym_10020 AuxNs355
variable {Γ Δ Θ : Type} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

private theorem aux_lem_18055 (φ : Γ →+ Δ) (hφ : Function.Surjective φ) : ∃ (s : Δ → Γ) (ψ : Γ → φ.ker),
    (∀ x, s (φ x) + ψ x = x) ∧ (∀ x (k : φ.ker), ψ (x + k) = k + ψ x) ∧ Function.Bijective fun x => (ψ x, φ x) := by
  obtain ⟨s, hs⟩ := hφ.hasRightInverse
  have ker : ∀ k : φ.ker, φ k = 0 := fun k => k.2
  refine ⟨s, fun x => ⟨x - s (φ x), by simp [hs _]⟩, fun x => by simp, fun x k => Subtype.ext ?_,
    fun x y e => ?_, fun ⟨k, a⟩ => ⟨k + s a, ?_⟩⟩
  · simp only [map_add, ker, add_zero, AddSubgroup.coe_add]
    abel
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact sub_left_injective ((congrArg Subtype.val e₁).trans (congrArg (y - s ·) e₂.symm))
  · simp [ker, hs _]

variable [Fintype Γ] [Fintype Δ] [Fintype Θ] {E E' : aux_sym_1797 → Γ}
omit [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ] in
private theorem aux_lem_9469 (hE : AuxNs2909 E) {ψ : Γ → Θ} {φ : Γ → Δ} (bij : Function.Bijective fun x => (ψ x, φ x))
    {Λ : Type} {Z : aux_sym_1797 → Λ} (h : Indep Z E) : AuxNs2909 (ψ ∘ E) ∧ Indep (ψ ∘ E) (aux_sym_352 Z (φ ∘ E)) := by
  have parts : AuxNs2909 (aux_sym_352 (ψ ∘ E) (φ ∘ E)) := hE.comp (aux_lem_18682 (Equiv.ofBijective _ bij))
  exact ⟨parts.aux_decl_90, ((h.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e).aux_lem_58 parts.aux_lem_150).2⟩

variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense]
theorem of_nnreal_lem_330 {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {χ : Γ →+ Θ} (hχ : Function.Surjective χ) {μ : Γ →+ Γ}
    (maps : ∀ x, χ x = 0 → φ (μ x) = 0) (aux_sym_1139 : ∀ y, φ y = 0 → ∃ x, χ x = 0 ∧ μ x = y) (hE : AuxNs2909 (aux_sym_352 E E'))
    (c : ℝ≥0) {y : W.M.F} (hy : aux_sym_34 (χ ∘ E') y) : aux_decl_921 E (c • aux_sym_9505 W (fun ω => E ω + μ (E' ω)) ⊞₂ y) =
      aux_decl_921 (φ ∘ E) (c • aux_sym_9505 W (fun ω => φ (E ω + μ (E' ω))) ⊞₂ y) := by
  classical
  obtain ⟨s, ψ, -, add, bij⟩ := aux_lem_18055 φ hφ
  obtain ⟨s', ψ', sum, -, h_step_27812⟩ := aux_lem_18055 χ hχ
  let μ' : χ.ker →+ φ.ker := (μ.comp χ.ker.subtype).codRestrict φ.ker fun x => maps x x.2
  have aux_sym_1402 : Function.Surjective μ' := fun y =>
    let ⟨x, hx, e⟩ := aux_sym_1139 y y.2
    ⟨⟨x, hx⟩, Subtype.ext e⟩
  obtain ⟨u', aux_sym_6283⟩ := aux_lem_9469 hE.snd h_step_27812 hE.aux_lem_150
  have high : Indep (fun ω => ψ (E ω + μ (E' ω))) (aux_sym_352 E (χ ∘ E')) := by
    convert ((aux_sym_6283.mono (fun _ _ e => congrArg μ' e) fun _ _ e => e).aux_sym_4519 (u'.comp (aux_lem_30302 μ' aux_sym_1402))
      fun a => Equiv.addRight (ψ (a.1 + μ (s' a.2)))).2 using 2 with ω
    conv_lhs => rw [← sum (E' ω), map_add, ← add_assoc]
    exact add _ (μ' (ψ' (E' ω)))
  have low : auxDef_10189 (fun ω => φ (E ω + μ (E' ω))) (aux_sym_352 (χ ∘ E') (φ ∘ E)) := fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have := maps (E' ω - E' ω') (by rw [map_sub]; exact sub_eq_zero.2 e₁)
    rw [map_sub, map_sub, sub_eq_zero] at this
    simp only [map_add, this]
    exact congrArg (· + _) e₂
  have aux_sym_10740 : auxDef_10189 (aux_sym_352 (χ ∘ E') (φ ∘ E)) (aux_sym_352 E (χ ∘ E')) := fun _ _ e =>
    congrArg (fun a => (a.2, φ a.1)) e
  have split : aux_sym_9505 W (fun ω => E ω + μ (E' ω)) =
      aux_sym_9505 W (fun ω => ψ (E ω + μ (E' ω))) ⊞₂ aux_sym_9505 W fun ω => φ (E ω + μ (E' ω)) := by
    rw [← (aux_sym_9780 (high.mono (fun _ _ e => e) fun _ _ e => low _ _ (aux_sym_10740 _ _ e))).1]
    exact aux_eq_lem_12077 (fun _ _ e => bij.1 e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e
  have ind := (aux_lem_9469 hE.aux_decl_90 bij (hE.aux_lem_150.symm.mono (fun _ _ e => congrArg χ e) fun _ _ e => e)).2
  have aux_sym_1778 := (aux_lem_5172 _).1.smul c _ ((aux_sym_9660 (W := W) (ind.2.1.aux_decl_1006 low)).mono low)
  have h_step_9350 : aux_sym_34 (aux_sym_352 (χ ∘ E') (φ ∘ E)) y := hy.mono fun _ _ e => congrArg Prod.fst e
  have fix := (aux_lem_5172 _).1.box _ aux_sym_1778 _ h_step_9350
  have aux_sym_3123 := (aux_lem_13361 (W := W) high.1).smul c
  have fix' := (aux_lem_5172 _).1.smul c _ (aux_sym_9660 (W := W) high.1)
  have zero : AuxNs3846 (0 : W.M.F) := fun u _ => (aux_eq_zero_lem_1076 u).le
  have drop := aux_eq_lem_11515 (Z := φ ∘ E) ind (fun _ _ e => congrArg Prod.snd e) zero (aux_lem_5172 _).1.zero fix
  rw [aux_sym_3680, aux_sym_3680] at drop
  rw [split, aux_sym_7451, ← (dist_eq_lem_62 high aux_sym_3123 fix' (aux_sym_34.mono aux_sym_1778 aux_sym_10740) (h_step_9350.mono aux_sym_10740)).2,
    aux_eq_lem_2134 high (fun _ _ e => congrArg Prod.fst e) aux_sym_3123 fix' (aux_sym_34.mono fix aux_sym_10740), ← drop]
  exact aux_eq_lem_9214 (fun _ _ e => bij.1 e) (fun _ _ e => congrArg (fun x => (ψ x, φ x)) e) _

theorem eq_of_nnreal_lem_525 {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {y : (aux_sym_1797 → Δ) → W.M.F} (hy : Eqv y) (c : ℝ≥0)
    (hE : AuxNs2909 E) : aux_decl_243 W c (fun E => y (φ ∘ E)) E = aux_decl_243 W c y (φ ∘ E) := by
  obtain ⟨E', h_step_42058, ind⟩ := aux_lem_9289 Γ hE.1
  have bal := aux_lem_30302 φ hφ
  have u : AuxNs2909 (aux_sym_352 E E') := aux_sym_3104.2 ⟨hE, h_step_42058, ind.symm⟩
  have u' : AuxNs2909 (aux_sym_352 (φ ∘ E) (φ ∘ E')) := aux_sym_3104.2 ⟨hE.comp bal, h_step_42058.comp bal,
    ind.symm.mono (fun _ _ e => congrArg φ e) fun _ _ e => congrArg φ e⟩
  have := of_nnreal_lem_330 (μ := AddMonoidHom.id Γ) hφ hφ (fun _ e => e) (fun y e => ⟨y, e, rfl⟩) u c (hy.aux_sym_35 u'.snd)
  rw [eq_of_nnreal_lem_159 (hy.comp bal) c u, eq_of_nnreal_lem_159 hy c u', aux_sym_7494, aux_sym_7494 (y _)]
  simpa only [AddMonoidHom.id_apply, map_add, Function.comp_apply] using this

end aux_sym_4249.aux_sym_1256.AuxNs4037
