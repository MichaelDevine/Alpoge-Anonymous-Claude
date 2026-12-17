module

public import Proofs.Measure.MeasureZmodPrime38
import Proofs.Finset.SubgroupNnrealFinset

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs148
open aux_sym_10020 aux_sym_1256 AuxNs6234
variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def aux_sym_105 (x : (aux_sym_1797 → Γ) → W.M.F) (y : (aux_sym_1797 → Δ) → W.M.F) (E : aux_sym_1797 → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem aux_lem_26407 {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} {A' : aux_sym_1797 → Γ'} {B' : aux_sym_1797 → Δ'}
    (h : AuxNs2909 (aux_sym_352 (aux_sym_352 A B) (aux_sym_352 A' B'))) :
    AuxNs2909 (aux_sym_352 (aux_sym_352 A A') (aux_sym_352 B B')) := h.comp (aux_lem_18682 (Equiv.prodProdProdComm _ _ _ _))

variable {x x' : (aux_sym_1797 → Γ) → W.M.F} {y y' : (aux_sym_1797 → Δ) → W.M.F}
theorem aux_lem_15649 (hx : Eqv x) (hy : Eqv y) : Eqv (aux_sym_105 x y) := fun g E hE => by
  have u : AuxNs2909 (aux_sym_352 (fun ω => (E ω).1) fun ω => (E ω).2) := hE
  rw [aux_sym_105, aux_sym_5795, hx g _ u.aux_decl_90, hy g _ u.snd]
  rfl

section Limits
variable [AddCommGroup Γ]
theorem of_tendsto_nhds_lem {xs : ℕ → (aux_sym_1797 → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, AuxNs2909 E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) : Le x x' := fun E E' hE => by
  have box : ∀ L, AuxNs2909 L → Tendsto (fun n => xs n L ⊞₂ x' E') atTop (𝓝 (x L ⊞₂ x' E')) := fun L hL => by
    simpa only [Function.comp_def] using
      (continuous_lem_69.tendsto (x L, x' E')).comp ((lim L hL).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique (box _ (hE.aux_lem_5600 id).aux_decl_90) ((box E hE.aux_decl_90).congr fun n => (h n E E' hE).symm)
theorem of_nnreal_lem_122 {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E => c • x E) fun E => c • x' E) : Le x x' := by
  simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹
theorem aux_lem_3014 {x'' : (aux_sym_1797 → Γ) → W.M.F} (h : Le x x') (e : ∀ E, AuxNs2909 E → x' E = x'' E) : Le x x'' :=
  fun E E' hE => e E' hE.snd ▸ h E E' hE
variable [AddCommGroup Δ]
theorem aux_lem_8828 (e : Δ ≃+ Γ) (h : Le x x') : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E) := fun E E' hE => by
  simpa only [Function.comp_def, map_add] using
    h (e ∘ E) (e ∘ E') (hE.comp (aux_lem_18682 (e.toEquiv.prodCongr e.toEquiv)))
theorem aux_lem_7060 (e : Δ ≃+ Γ) (h : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E)) : Le x x' := by
  simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using aux_lem_8828 e.symm h
end Limits

variable [W.IsDense]
theorem aux_lem_26905 (hx : AuxStruct273 x) (hy : AuxStruct273 y) {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} (u : AuxNs2909 (aux_sym_352 A B)) : AuxNs3846 (x A ⊞₂ y B) :=
  (aux_eq_lem_716 u.aux_lem_150 (hx.aux_sym_3123 _ u.aux_decl_90) (hx.eqv.aux_sym_35 u.aux_decl_90) (hy.eqv.aux_sym_35 u.snd)).2 (hy.aux_sym_3123 _ u.snd)
theorem aux_lem_9981 (hx : AuxStruct273 x) (hy : AuxStruct273 y) : AuxStruct273 (aux_sym_105 x y) :=
  ⟨aux_lem_15649 hx.eqv hy.eqv, fun E hE => aux_lem_26905 hx hy (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE⟩

theorem aux_eq_lem_3508 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (hx' : Eqv x') (hy' : Eqv y') {A A' : aux_sym_1797 → Γ} {B B' : aux_sym_1797 → Δ}
    (h : AuxNs2909 (aux_sym_352 (aux_sym_352 A B) (aux_sym_352 A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', ind⟩ := aux_sym_3104.1 h
  exact (dist_eq_lem_155 ind (hx.aux_sym_3123 _ u.aux_decl_90) (hy.aux_sym_3123 _ u.snd) (aux_lem_26905 hx hy u)
    ((hx.eqv.aux_sym_35 u.aux_decl_90).mono (aux_sym_10186 A B)) ((hy.eqv.aux_sym_35 u.snd).mono (aux_sym_2975 A B))
    ((hx'.aux_sym_35 u'.aux_decl_90).mono (aux_sym_10186 A' B')) ((hy'.aux_sym_35 u'.snd).mono (aux_sym_2975 A' B'))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem aux_lem_4465 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x') (h₂ : Le y y') :
    Le (aux_sym_105 x y) (aux_sym_105 x' y') := fun E E' hE => by
  have cross := aux_lem_26407 (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE
  refine (aux_eq_lem_3508 hx hy hx' hy' (hE.aux_lem_5600 id)).trans (.trans ?_ (aux_eq_lem_3508 hx hy hx' hy' hE).symm)
  exact congrArg₂ (· ⊞₂ ·) (h₁ _ _ cross.aux_decl_90) (h₂ _ _ cross.snd)

omit [AddCommGroup Γ] [AddCommGroup Δ] in
theorem aux_eq_lem_4124 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (hx' : Eqv x') (hy' : AuxStruct273 y') {A A' : aux_sym_1797 → Γ} {B B' : aux_sym_1797 → Δ}
    (h : AuxNs2909 (aux_sym_352 (aux_sym_352 A B) (aux_sym_352 A' B'))) :
    aux_decl_921 (aux_sym_352 A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  have cross := aux_lem_26407 h
  have fix : aux_sym_34 (aux_sym_352 A A') (x A ⊞₂ x' A') := (aux_lem_15649 hx.eqv hx').aux_sym_35 cross.aux_decl_90
  have fix' : aux_sym_34 (aux_sym_352 B B') (y B ⊞₂ y' B') := (aux_lem_15649 hy.eqv hy'.eqv).aux_sym_35 cross.snd
  rw [aux_eq_lem_3508 hx hy hx' hy'.eqv h, aux_sym_7494,
    aux_eq_lem_2134 cross.aux_lem_150.symm (aux_lem_22342 _) (aux_lem_26905 hy hy' cross.snd) fix' fix]
  exact AuxNs355.aux_eq_lem_16652 ((aux_lem_5172 _).1.aux_sym_571 (aux_lem_5172 _).2) fix

omit [Fintype Γ] [W.IsDense] in
theorem aux_eq_lem_4188 (A A' : aux_sym_1797 → Γ) (u : W.M.F) : aux_decl_921 (aux_sym_352 (fun ω => A ω + A' ω) A') u = aux_decl_921 (aux_sym_352 A A') u :=
  aux_eq_lem_9214 (aux_lem_24822 (fun c : Γ × Γ => (c.1 + c.2, c.2)) (aux_sym_352 A A')) (fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂) u

theorem aux_lem_30150 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (hx' : Eqv x') (hy' : AuxStruct273 y') (h : Le (aux_sym_105 x y) (aux_sym_105 x' y')) :
    Le x x' := fun A A' hA => by
  obtain ⟨B, hB, ind⟩ := aux_lem_9289 (Δ × Δ) hA.1
  have all : AuxNs2909 (aux_sym_352 (aux_sym_352 A fun ω => (B ω).1) (aux_sym_352 A' fun ω => (B ω).2)) :=
    aux_lem_26407 (aux_sym_3104.2 ⟨hA, (hB :), ind.symm⟩ : AuxNs2909 (aux_sym_352 (aux_sym_352 A A') B))
  have aux_sym_864 : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun ω => A ω + A' ω) fun ω => (B ω).1 + (B ω).2) (aux_sym_352 A' fun ω => (B ω).2)) :=
    all.aux_lem_5600 id
  rw [← aux_eq_lem_4124 hx hy hx' hy' all, ← aux_eq_lem_4124 hx hy hx' hy' aux_sym_864, aux_eq_lem_4188]
  have fixed := h _ _ all
  exact congrArg (aux_decl_921 (aux_sym_352 A A')) fixed

end aux_sym_4249.AuxNs4096.AuxNs148
