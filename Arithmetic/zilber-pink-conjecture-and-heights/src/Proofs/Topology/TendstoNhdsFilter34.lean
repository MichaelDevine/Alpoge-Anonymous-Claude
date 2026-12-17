module

public import Proofs.Measure.MeasureZmodPrime167
import Proofs.Finset.NnrealFinset20

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs148
open _root_.aux_sym_4249
open aux_sym_10020 aux_sym_1256 AuxNs6234
variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def aux_sym_105 (x : (aux_sym_1797 → Γ) → W.M.F) (y : (aux_sym_1797 → Δ) → W.M.F) (E : aux_sym_1797 → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem aux_lem_26407 {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ}
    {A' : aux_sym_1797 → Γ'} {B' : aux_sym_1797 → Δ'} (h : AuxNs2909 (aux_sym_352 (aux_sym_352 A B) (aux_sym_352 A' B'))) :
    AuxNs2909 (aux_sym_352 (aux_sym_352 A A') (aux_sym_352 B B')) :=
  h.comp (aux_lem_18682 (Equiv.prodProdProdComm Γ Δ Γ' Δ'))

variable {x x' : (aux_sym_1797 → Γ) → W.M.F} {y y' : (aux_sym_1797 → Δ) → W.M.F}
theorem aux_lem_15649 (hx : Eqv x) (hy : Eqv y) : Eqv (aux_sym_105 x y) := fun g E hE => by
  obtain ⟨a, b, -⟩ := aux_sym_3104.1 hE
  rw [aux_sym_105, aux_sym_5795, hx g _ a, hy g _ b]
  rfl

section Limits
variable [AddCommGroup Γ]
theorem of_tendsto_nhds_lem {xs : ℕ → (aux_sym_1797 → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, AuxNs2909 E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) :
    Le x x' := fun E E' hE => by
  obtain ⟨u, -, i⟩ := aux_sym_3104.1 hE
  have t := fun (D : aux_sym_1797 → Γ) (hD : AuxNs2909 D) =>
    (continuous_lem_69.tendsto (x D, x' E')).comp ((lim D hD).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique ((t _ (shift u i fun c => c).1).congr fun n => h n E E' hE) (t E u)

theorem of_nnreal_lem_122 {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E => c • x E) fun E => c • x' E) :
    Le x x' := by
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h.smul c⁻¹

theorem aux_lem_3014 {x'' : (aux_sym_1797 → Γ) → W.M.F} (h : Le x x')
    (e : ∀ E, AuxNs2909 E → x' E = x'' E) : Le x x'' :=
  fun E E' hE => e E' (aux_sym_3104.1 hE).2.1 ▸ h E E' hE

variable [AddCommGroup Δ]
theorem aux_lem_8828 (e : Δ ≃+ Γ) (h : Le x x') : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E) :=
  fun E E' hE => by
    simpa only [Function.comp_def, map_add] using
      h (e ∘ E) (e ∘ E') (hE.comp (aux_lem_18682 (e.toEquiv.prodCongr e.toEquiv)))

theorem aux_lem_7060 (e : Δ ≃+ Γ) (h : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E)) :
    Le x x' := by
  simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using aux_lem_8828 e.symm h

end Limits

variable [W.IsDense]
theorem aux_lem_26905 (hx : AuxStruct273 x) (hy : AuxStruct273 y) {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} (u : AuxNs2909 (aux_sym_352 A B)) :
    AuxNs3846 (x A ⊞₂ y B) :=
  let ⟨a, b, i⟩ := aux_sym_3104.1 u
  (aux_eq_lem_716 i (hx.aux_sym_3123 A a) (hx.eqv.aux_sym_35 a) (hy.eqv.aux_sym_35 b)).2 (hy.aux_sym_3123 B b)

theorem aux_lem_9981 (hx : AuxStruct273 x) (hy : AuxStruct273 y) : AuxStruct273 (aux_sym_105 x y) :=
  ⟨aux_lem_15649 hx.eqv hy.eqv, fun _ hE => aux_lem_26905 hx hy hE⟩

theorem aux_eq_lem_3508 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (hx' : Eqv x') (hy' : Eqv y') {A A' : aux_sym_1797 → Γ}
    {B B' : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 (aux_sym_352 A B) (aux_sym_352 A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', i⟩ := aux_sym_3104.1 h
  obtain ⟨⟨a, b, -⟩, a', b', -⟩ := And.intro (aux_sym_3104.1 u) (aux_sym_3104.1 u')
  exact (dist_eq_lem_155 i (hx.aux_sym_3123 A a) (hy.aux_sym_3123 B b) (aux_lem_26905 hx hy u)
    ((hx.eqv.aux_sym_35 a).mono (aux_sym_10186 _ _)) ((hy.eqv.aux_sym_35 b).mono (aux_sym_2975 _ _))
    ((hx'.aux_sym_35 a').mono (aux_sym_10186 _ _)) ((hy'.aux_sym_35 b').mono (aux_sym_2975 _ _))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem aux_lem_4465 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') : Le (aux_sym_105 x y) (aux_sym_105 x' y') := fun E E' hE => by
  obtain ⟨u, u', i⟩ := aux_sym_3104.1 hE
  have s := shift u i fun c => c
  obtain ⟨p, q, -⟩ := aux_sym_3104.1 (aux_lem_26407 hE)
  simp only [aux_sym_105, Prod.fst_add, Prod.snd_add]
  rw [aux_eq_lem_3508 hx hy hx' hy' (aux_sym_3104.2 ⟨s.1, u', s.2⟩), h₁ _ _ p, h₂ _ _ q,
    aux_eq_lem_3508 hx hy hx' hy' hE]

omit [AddCommGroup Γ] [AddCommGroup Δ] in
theorem aux_eq_lem_4124 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (hx' : Eqv x') (hy' : AuxStruct273 y') {A A' : aux_sym_1797 → Γ}
    {B B' : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 (aux_sym_352 A B) (aux_sym_352 A' B'))) :
    aux_decl_921 (aux_sym_352 A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  obtain ⟨u, u', i⟩ := aux_sym_3104.1 (aux_lem_26407 h)
  obtain ⟨⟨a, a', -⟩, b, b', -⟩ := And.intro (aux_sym_3104.1 u) (aux_sym_3104.1 u')
  have aux_sym_5055 := (aux_lem_5172 (aux_sym_352 A A')).1.box _
    ((hx.eqv.aux_sym_35 a).mono (aux_sym_10186 _ _)) _ ((hx'.aux_sym_35 a').mono (aux_sym_2975 _ _))
  have aux_sym_10569 := (aux_lem_5172 (aux_sym_352 B B')).1.box _
    ((hy.eqv.aux_sym_35 b).mono (aux_sym_10186 _ _)) _ ((hy'.eqv.aux_sym_35 b').mono (aux_sym_2975 _ _))
  rw [aux_eq_lem_3508 hx hy hx' hy'.eqv h, aux_sym_7494, aux_eq_lem_2134 i.symm (fun _ _ e => e)
    (aux_lem_26905 hy hy' u') aux_sym_10569 aux_sym_5055, aux_decl_921]
  exact AuxNs355.aux_eq_lem_16652 ((aux_lem_5172 _).1.aux_sym_571 (aux_lem_5172 _).2) aux_sym_5055

omit [Fintype Γ] [W.IsDense] in
theorem aux_eq_lem_4188 (A A' : aux_sym_1797 → Γ) (u : W.M.F) :
    aux_decl_921 (aux_sym_352 (fun ω => A ω + A' ω) A') u = aux_decl_921 (aux_sym_352 A A') u :=
  aux_eq_lem_9214 (fun _ _ e => by simp_all) (fun _ _ e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e; simp_all) u

theorem aux_lem_30150 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (hx' : Eqv x') (hy' : AuxStruct273 y')
    (h : Le (aux_sym_105 x y) (aux_sym_105 x' y')) : Le x x' := fun A A' hA => by
  obtain ⟨F, hF, i⟩ := aux_lem_9289 (Δ × Δ) hA.1
  have u : AuxNs2909 (aux_sym_352 (aux_sym_352 A fun ω => (F ω).1) (aux_sym_352 A' fun ω => (F ω).2)) :=
    aux_lem_26407 (aux_sym_3104.2 ⟨hA, hF, i.symm⟩)
  obtain ⟨v, w, j⟩ := aux_sym_3104.1 u
  have s := shift v j fun c => c
  have e := congrArg (aux_decl_921 (aux_sym_352 (fun ω => A ω + A' ω) A')) (h _ _ u)
  simp only [aux_sym_105, Prod.fst_add, Prod.snd_add] at e
  rwa [aux_eq_lem_4124 hx hy hx' hy' (aux_sym_3104.2 ⟨s.1, w, s.2⟩), aux_eq_lem_4188,
    aux_eq_lem_4124 hx hy hx' hy' u] at e

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs148
