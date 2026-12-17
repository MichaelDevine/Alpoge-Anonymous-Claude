module

public import Proofs.Measure.MeasurablePrimeDist3

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (aux_lem_24822 aux_lem_22342)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Indep
export _root_.aux_sym_4249.aux_sym_1256.Indep (aux_lem_58)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Indep
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_2134)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4037
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {Γ Δ Θ : Type} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

private theorem aux_lem_18055 (φ : Γ →+ Δ) (hφ : Function.Surjective φ) :
    ∃ (s : Δ → Γ) (ψ : Γ → φ.ker), (∀ x, s (φ x) + ψ x = x) ∧
      (∀ x (k : φ.ker), ψ (x + k) = k + ψ x) ∧ Function.Bijective fun x => (ψ x, φ x) := by
  obtain ⟨t, hs⟩ := hφ.hasRightInverse
  refine ⟨t, fun x => ⟨x - t (φ x), by simp [hs _]⟩,
    fun x => add_sub_cancel _ _, fun x k => Subtype.ext ?_, fun x y h => ?_, fun ⟨k, d⟩ => ?_⟩
  · change x + (k : Γ) - _ = k + (x - _)
    rw [map_add, AddMonoidHom.mem_ker.1 k.2, add_zero]
    abel
  · simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    rw [h.2] at h
    exact sub_left_injective h.1
  · have hd : φ (t d + k) = d := by
      rw [map_add, AddMonoidHom.mem_ker.1 k.2, hs, add_zero]
    exact ⟨_, Prod.ext (Subtype.ext (by simp only [hd]; abel)) hd⟩
variable [Fintype Γ] [Fintype Δ] [Fintype Θ] {E E' : aux_sym_1797 → Γ}
omit [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ] in
private theorem aux_lem_9469 (hE : AuxNs2909 E) {ψ : Γ → Θ} {φ : Γ → Δ}
    (bij : Function.Bijective fun x => (ψ x, φ x))
    {Λ : Type} {Z : aux_sym_1797 → Λ} (h : Indep Z E) : AuxNs2909 (ψ ∘ E) ∧ Indep (ψ ∘ E) (aux_sym_352 Z (φ ∘ E)) := by
  have u : AuxNs2909 (aux_sym_352 (ψ ∘ E) (φ ∘ E)) := aux_sym_1069.aux_lem_17925 hE (Equiv.ofBijective _ bij)
  obtain ⟨u, -, i⟩ := aux_sym_3104.1 u
  exact ⟨u, (Indep.aux_lem_58 (h.mono (aux_sym_1069.aux_lem_22342 Z)
    (aux_sym_1069.aux_lem_24822 E fun x => (ψ x, φ x))) i).2⟩
variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense]
theorem of_nnreal_lem_330 {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {χ : Γ →+ Θ}
    (hχ : Function.Surjective χ) {μ : Γ →+ Γ}
    (maps : ∀ x, χ x = 0 → φ (μ x) = 0) (aux_sym_1139 : ∀ y, φ y = 0 → ∃ x, χ x = 0 ∧ μ x = y)
    (hE : AuxNs2909 (aux_sym_352 E E'))
    (c : ℝ≥0) {y : W.M.F} (hy : aux_sym_34 (χ ∘ E') y) : aux_decl_921 E (c • aux_sym_9505 W (fun ω => E ω + μ (E' ω)) ⊞₂ y) =
      aux_decl_921 (φ ∘ E) (c • aux_sym_9505 W (fun ω => φ (E ω + μ (E' ω))) ⊞₂ y) := by
  open aux_sym_1069 in
  classical
  obtain ⟨aux_sym_1326, h_step_8013, h_step_38355⟩ := aux_sym_3104.1 hE
  set Z := fun ω => E ω + μ (E' ω)
  obtain ⟨-, ψ, -, hψ, h_step_15697⟩ := aux_lem_18055 φ hφ
  obtain ⟨s, ψ', hs, -, h_step_25325⟩ := aux_lem_18055 χ hχ
  obtain ⟨aux_sym_2527, iK⟩ := aux_lem_9469 h_step_8013 h_step_25325 h_step_38355
  let μ' := (μ.comp χ.ker.subtype).codRestrict φ.ker fun x =>
    AddMonoidHom.mem_ker.2 (maps x (AddMonoidHom.mem_ker.1 x.2))
  have h_step_55956 : Function.Surjective μ' := fun k => by
    obtain ⟨x, hx, e⟩ := aux_sym_1139 k (AddMonoidHom.mem_ker.1 k.2)
    exact ⟨⟨x, AddMonoidHom.mem_ker.2 hx⟩, Subtype.ext e⟩
  have h_step_55266 : Indep (ψ ∘ Z) (aux_sym_352 E (χ ∘ E')) := by
    convert (Indep.aux_sym_4519 (aux_sym_2527.comp (aux_lem_30302 μ' h_step_55956)) (iK.mono (aux_lem_24822 _ μ') (aux_lem_22342 _))
      fun t => Equiv.addRight (ψ (t.1 + μ (s t.2)))).2 using 1
    funext ω
    show ψ (E ω + μ (E' ω)) = _
    simp only [Equiv.coe_addRight, ← hψ]
    conv_lhs => rw [← hs (E' ω)]
    rw [map_add, add_assoc]
    rfl
  have h_step_36481 : ∀ a b, χ a = χ b → φ (μ a) = φ (μ b) := fun a b h => by
    have := maps (a - b) (by rw [map_sub, h, sub_self])
    rwa [map_sub, map_sub, sub_eq_zero] at this
  have h_step_509 : ∀ {Λ : Type} (f : Γ → Λ) (hf : ∀ a b, f a = f b → φ a = φ b),
      auxDef_10189 (φ ∘ Z) (aux_sym_352 (f ∘ E) (χ ∘ E')) := fun f hf ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    change φ (E ω + μ (E' ω)) = φ (E ω' + μ (E' ω'))
    rw [map_add, map_add, hf _ _ e₁, h_step_36481 _ _ e₂]
  have loc : Loc Z := hE.1.comp fun p => p.1 + μ p.2
  have fix : ∀ {Λ : Type} (f : Γ → Λ), aux_sym_34 (f ∘ Z) (c • aux_sym_9505 W (f ∘ Z)) :=
    fun f => (aux_lem_5172 _).1.smul c _ (aux_sym_9660 (loc.comp f))
  have n := (aux_lem_13361 (W := W) (loc.comp ψ)).smul c
  have f₀ := h_step_509 id fun _ _ => congrArg φ
  have aux_sym_3610 := (fix φ).mono f₀
  have hT := hy.mono (aux_sym_2975 E (χ ∘ E'))
  rw [((aux_eq_lem_12077 (aux_lem_24822 Z fun x => (ψ x, φ x)) fun _ _ e => h_step_15697.1 e).symm.trans
    (aux_sym_9780 (h_step_55266.mono (aux_lem_22342 _) f₀)).1), aux_sym_7451, ← (dist_eq_lem_62 h_step_55266 n (fix ψ) aux_sym_3610 hT).2,
    aux_eq_lem_2134 h_step_55266 (aux_sym_10186 _ _) n (fix ψ)
      ((aux_lem_5172 _).1.box _ aux_sym_3610 _ hT)]
  have key := aux_eq_lem_11515 (aux_lem_9469 aux_sym_1326 h_step_15697 (h_step_38355.symm.mono (aux_lem_24822 _ χ) (aux_lem_22342 E))).2
    (aux_sym_2975 _ _) (fun q _ => (aux_eq_zero_lem_1076 q).le)
    (aux_lem_5172 _).1.zero (((aux_lem_5172 _).1.box _ ((fix φ).mono (h_step_509 φ fun _ _ => id))
      _ (hy.mono (aux_sym_2975 _ _))).mono (aux_lem_24822 _ Prod.swap))
  rw [aux_sym_3680, aux_sym_3680] at key
  rw [← aux_eq_lem_9214 (aux_lem_24822 E fun x => (ψ x, φ x)) fun _ _ e => h_step_15697.1 e]
  exact key
theorem eq_of_nnreal_lem_525 {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {y : (aux_sym_1797 → Δ) → W.M.F} (hy : Eqv y)
    (c : ℝ≥0) (hE : AuxNs2909 E) : aux_decl_243 W c (fun E => y (φ ∘ E)) E = aux_decl_243 W c y (φ ∘ E) := by
  obtain ⟨E', u', i⟩ := aux_lem_9289 Γ hE.1
  have b := aux_lem_30302 φ hφ
  have u := aux_sym_3104.2 ⟨hE, u', i.symm⟩
  have key := of_nnreal_lem_330 hφ hφ (μ := AddMonoidHom.id Γ) (fun _ h => h)
    (fun x hx => ⟨x, hx, rfl⟩) u c (hy.aux_sym_35 (u'.comp b))
  simp only [AddMonoidHom.id_apply, map_add] at key
  rw [eq_of_nnreal_lem_159 (hy.comp b) c u, eq_of_nnreal_lem_159 hy c (aux_sym_3104.2
    ⟨hE.comp b, u'.comp b, i.symm.mono (aux_sym_1069.aux_lem_24822 _ _)
      (aux_sym_1069.aux_lem_24822 _ _)⟩), aux_sym_7494 _ (c • _), aux_sym_7494 _ (c • _)]
  exact key
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4037
