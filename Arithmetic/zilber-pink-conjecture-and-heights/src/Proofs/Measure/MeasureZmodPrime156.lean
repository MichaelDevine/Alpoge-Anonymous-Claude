module

public import Proofs.Measure.MeasureFilterDist22

public import Proofs.Measure.MeasureIntegralMatrixEq8

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796.AuxNs938
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2796.AuxNs938 (aux_sym_6586)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796.AuxNs938
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2796 (AuxNs2758 aux_sym_8544 aux_eq_lem_11186 aux_eq_lem_3505 eq_zero_of_finset_lem_6 aux_lem_24822)
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2796 (aux_sym_10186 aux_sym_2975 aux_lem_29502)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (zmod_lem_154 zmod_bijective_lem_5 aux_sym_294)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs2796

open aux_sym_10020 AuxNs355

section Prod

variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def aux_decl_828 (x : (aux_sym_1797 → Γ) → W.M.F) (y : (aux_sym_1797 → Δ) → W.M.F) (e : aux_sym_1797 → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem aux_lem_16389 {e : aux_sym_1797 → Γ × Δ} (he : AuxNs2909 e) :
    AuxNs2909 (Prod.fst ∘ e) ∧ AuxNs2909 (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) :=
  aux_sym_3104.1 he

variable [W.IsDense]

theorem aux_lem_32603 {x : (aux_sym_1797 → Γ) → W.M.F} {y : (aux_sym_1797 → Δ) → W.M.F} (hx : AuxStruct273 x) (hy : AuxStruct273 y)
    {e : aux_sym_1797 → Γ} {e' : aux_sym_1797 → Δ} (he : AuxNs2909 (aux_sym_352 e e')) : AuxNs3846 (x e ⊞₂ y e') :=
  let ⟨u, u', ind⟩ := aux_sym_3104.1 he
  (aux_eq_lem_716 ind (hx.aux_sym_3123 e u) (hx.eqv.aux_sym_35 u) (hy.eqv.aux_sym_35 u')).2 (hy.aux_sym_3123 e' u')

omit [W.IsDense] in
theorem aux_lem_10403 {x : (aux_sym_1797 → Γ) → W.M.F} {y : (aux_sym_1797 → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {e : aux_sym_1797 → Γ} {e' : aux_sym_1797 → Δ} (he : AuxNs2909 (aux_sym_352 e e')) :
    aux_sym_34 (aux_sym_352 e e') (x e ⊞₂ y e') := fun g hg => by
  rw [aux_sym_5795, hx.aux_sym_35 (aux_sym_3104.1 he).1 g (congrArg (Prod.fst ∘ ·) hg),
    hy.aux_sym_35 (aux_sym_3104.1 he).2.1 g (congrArg (Prod.snd ∘ ·) hg)]

theorem aux_lem_2211 {x : (aux_sym_1797 → Γ) → W.M.F} {y : (aux_sym_1797 → Δ) → W.M.F} (hx : AuxStruct273 x) (hy : AuxStruct273 y) :
    AuxStruct273 (aux_decl_828 x y) :=
  ⟨fun g E hE => by
    rw [aux_decl_828, aux_decl_828, aux_sym_5795, hx.eqv g _ (aux_lem_16389 hE).1, hy.eqv g _ (aux_lem_16389 hE).2.1]; rfl,
    fun E hE => aux_lem_32603 hx hy hE⟩

omit [W.IsDense] in
theorem of_nnreal_lem_113 {x : (aux_sym_1797 → Γ) → W.M.F} (hx : AuxStruct273 x) (c : ℝ≥0) : AuxStruct273 fun e => c • x e :=
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.aux_sym_3123 E hE).smul c⟩

variable [AddCommGroup Γ] [AddCommGroup Δ]

private theorem aux_lem_15469 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {E E' : aux_sym_1797 → Γ}
    (h : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 (aux_sym_352 (fun ω => E ω + E' ω) E') :=
  aux_lem_29502 h (Equiv.bijective ⟨fun x : Γ × Γ => (x.1 + x.2, x.2), fun x => (x.1 - x.2, x.2),
    fun x => by simp, fun x => by simp⟩)

theorem aux_lem_21478 {x x' : (aux_sym_1797 → Γ) → W.M.F} {y y' : (aux_sym_1797 → Δ) → W.M.F} (hx : AuxStruct273 x)
    (hx' : AuxStruct273 x') (hy : Eqv y) (hy' : Eqv y') (h : Le x x') (h' : Le y y') :
    Le (aux_decl_828 x y) (aux_decl_828 x' y') := by
  intro E E' hE
  have all : AuxNs2909 (aux_sym_352 (aux_sym_352 (Prod.fst ∘ E) (Prod.fst ∘ E'))
      (aux_sym_352 (Prod.snd ∘ E) (Prod.snd ∘ E'))) :=
    hE.comp (aux_lem_18682 (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨u, u', ind⟩ := aux_sym_3104.1 all
  have prod := fun {a : aux_sym_1797 → Γ} {c : aux_sym_1797 → Δ} (ha : AuxNs2909 (aux_sym_352 a (Prod.fst ∘ E')))
      (hc : AuxNs2909 (aux_sym_352 c (Prod.snd ∘ E'))) (fa : auxDef_10189 a (aux_sym_352 (Prod.fst ∘ E) (Prod.fst ∘ E')))
      (aux_sym_3081 : auxDef_10189 c (aux_sym_352 (Prod.snd ∘ E) (Prod.snd ∘ E'))) =>
    (dist_eq_lem_155 ind (hx.aux_sym_3123 _ (aux_sym_3104.1 ha).1) (hx'.aux_sym_3123 _ (aux_sym_3104.1 u).2.1)
      (aux_lem_32603 hx hx' ha) ((hx.eqv.aux_sym_35 (aux_sym_3104.1 ha).1).mono fa)
      ((hx'.eqv.aux_sym_35 (aux_sym_3104.1 u).2.1).mono (aux_sym_2975 _ _))
      ((hy.aux_sym_35 (aux_sym_3104.1 hc).1).mono aux_sym_3081)
      ((hy'.aux_sym_35 (aux_sym_3104.1 u').2.1).mono (aux_sym_2975 _ _))).2.2
  have l := prod (aux_lem_15469 u) (aux_lem_15469 u')
    (aux_lem_24822 _ fun c : Γ × Γ => c.1 + c.2) (aux_lem_24822 _ fun c : Δ × Δ => c.1 + c.2)
  have r := prod u u' (aux_sym_10186 _ _) (aux_sym_10186 _ _)
  simp only [aux_decl_828] at l r ⊢
  exact l.trans ((congrArg₂ _ (h _ _ u) (h' _ _ u')).trans r.symm)

theorem AuxNs2758.aux_decl_828 {θ : ℝ≥0} {M P : (aux_sym_1797 → Γ) → W.M.F} {M' P' : (aux_sym_1797 → Δ) → W.M.F}
    (h : AuxNs2758 θ M P) (h' : AuxNs2758 θ M' P') : AuxNs2758 θ (aux_decl_828 M M') (aux_decl_828 P P') := by
  have aux_sym_403 : ∀ e : aux_sym_1797 → Γ × Δ, AuxNs2909 e →
      AuxNs2796.aux_decl_828 (fun e => θ • aux_sym_9505 W e) (fun e => θ • aux_sym_9505 W e) e = θ • aux_sym_9505 W e :=
    fun e he => by
    rw [AuxNs2796.aux_decl_828, ← aux_sym_7451, ← (aux_sym_9780 (aux_lem_16389 he).2.2).1]; rfl
  refine ⟨aux_lem_2211 h.aux_sym_9297 h'.aux_sym_9297, aux_lem_2211 h.aux_sym_8061 h'.aux_sym_8061, fun e he => ?_, fun E E' hE => ?_,
    fun e he => ?_⟩
  · obtain ⟨u, u', ind⟩ := aux_lem_16389 he
    rw [← aux_sym_403 e he, AuxNs2796.aux_decl_828, AuxNs2796.aux_decl_828, AuxNs2796.aux_decl_828, (dist_eq_lem_155 ind (h.aux_sym_8061.aux_sym_3123 _ u)
      (h.aux_sym_9297.aux_sym_3123 _ u) (h.sum _ u ▸ (aux_lem_13361 u.1).smul θ) (h.aux_sym_8061.eqv.aux_sym_35 u) (h.aux_sym_9297.eqv.aux_sym_35 u)
      (h'.aux_sym_8061.eqv.aux_sym_35 u') (h'.aux_sym_9297.eqv.aux_sym_35 u')).2.2, h.sum _ u, h'.sum _ u']
  · have u' := (aux_sym_3104.1 hE).2.1
    show _ ⊞₂ θ • aux_sym_9505 W E' = _ ⊞₂ θ • aux_sym_9505 W E'
    rw [← aux_sym_403 _ u', aux_lem_21478 h.aux_sym_9297 (of_nnreal_lem_113 aux_lem_8376 θ) h'.aux_sym_9297.eqv (of_nnreal_lem_113 aux_lem_8376 θ).eqv h.le h'.le
      E E' hE, aux_sym_403 _ u']
  · simp only [AuxNs2796.aux_decl_828]; rw [← h.neg _ (aux_lem_16389 he).1, ← h'.neg _ (aux_lem_16389 he).2.1]; rfl

end Prod

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n : ℕ}

def aux_sym_7883 (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) :=
  Equiv.ofBijective _ (zmod_bijective_lem_5 n)

def aux_sym_68 (c c' : ZMod p) (L L' : aux_sym_1797 → ZMod (p ^ n)) : aux_sym_1797 → ZMod (p ^ n) := fun ω =>
  (aux_sym_7883 p n).symm (c • aux_sym_7883 p n (L ω) + c' • aux_sym_7883 p n (L' ω))

theorem eq_of_zmod_lem_326 (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) :
    aux_sym_1611 p i ((aux_sym_7883 p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((aux_sym_7883 p n).apply_symm_apply v) ⟨i, hi⟩

theorem eq_of_zmod_lem_198 (c c' : ZMod p) (L L' : aux_sym_1797 → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    aux_sym_1611 p i ∘ aux_sym_68 c c' L L' = fun ω => c * aux_sym_1611 p i (L ω) + c' * aux_sym_1611 p i (L' ω) := funext fun ω => by
  simp only [Function.comp_apply, aux_sym_68, eq_of_zmod_lem_326 _ hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rfl

theorem of_zmod_lem_124 {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : aux_sym_1797 → ZMod (p ^ n)}
    (h : AuxNs2909 (aux_sym_352 L L')) : AuxNs2909 (aux_sym_352 (aux_sym_68 c c' L L') L') := by
  refine aux_lem_29502 (f := fun x => ((aux_sym_7883 p n).symm (c • aux_sym_7883 p n x.1 + c' • aux_sym_7883 p n x.2), x.2))
    h (Finite.injective_iff_bijective.1 ?_)
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  obtain ⟨e, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
  exact Prod.ext ((aux_sym_7883 p n).injective (smul_right_injective _ hc
    (add_right_cancel ((aux_sym_7883 p n).symm.injective e)))) rfl

theorem aux_lem_5798 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : aux_sym_1797 → Γ} {e' : aux_sym_1797 → Δ}
    (h : AuxNs2909 (aux_sym_352 e e')) : AuxNs2909 (aux_sym_352 e' e) :=
  let ⟨u, u', ind⟩ := aux_sym_3104.1 h
  aux_sym_3104.2 ⟨u', u, ind.symm⟩

theorem aux_sym_1928 {L L' : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 L L')) {i : ℕ} (hi : i < n) :
    AuxNs2909 (aux_sym_352 (aux_sym_1611 p i ∘ L) (aux_sym_1611 p i ∘ L')) :=
  let ⟨u, u', ind⟩ := aux_sym_3104.1 h
  aux_sym_3104.2 ⟨u.comp (zmod_lem_154 hi), u'.comp (zmod_lem_154 hi),
    ind.mono (aux_lem_24822 _ _) (aux_lem_24822 _ _)⟩

theorem aux_lem_1808 {Γ : Type} [Fintype Γ] {e e' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 e e')) :
    AuxNs2909 fun ω (α : Fin 2) => ![e, e'] α ω := by
  have e₀ : (fun ω (α : Fin 2) => ![e, e'] α ω) = (piFinTwoEquiv fun _ => Γ).symm ∘ aux_sym_352 e e' :=
    funext fun ω => funext fun α => by fin_cases α <;> rfl
  exact e₀ ▸ aux_lem_29502 h (Equiv.bijective _)

variable [W.IsDense] (D : AuxNs413 W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0}
  {L L' : aux_sym_1797 → ZMod (p ^ n)}

private theorem aux_lem_2680 (D : AuxNs413 W) {L L' : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 L L')) :
    ∃ K : Set W.M.F, AuxNs938 K ∧ (∀ γ, aux_sym_5666 p γ → ∀ i < n,
      D.aux_sym_2265 γ (aux_sym_1611 p i ∘ L) ∈ K ∧ D.aux_sym_2265 γ (aux_sym_1611 p i ∘ L') ∈ K) ∧ ∀ x ∈ K, AuxNs3846 x := by
  obtain ⟨K, flat, mem, aux_sym_3123, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω =>
    Sum.elim (fun i : Fin n => aux_sym_1611 p i (L ω)) (fun i : Fin n => aux_sym_1611 p i (L' ω)) α) (aux_lem_29502 h
      (((aux_sym_7883 p n).prodCongr (aux_sym_7883 p n)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm).bijective)
  exact ⟨K, flat, fun γ hγ i hi => ⟨mem γ (.inl ⟨i, hi⟩) hγ, mem γ (.inr ⟨i, hi⟩) hγ⟩,
    fun x hx => (aux_sym_3123 x hx).1⟩

theorem eq_of_zmod_nnreal_lem_84 {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) {e e' : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e e'))
    {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) :
    D.aux_sym_2265 γ (fun ω => c * e ω + c' * e' ω) ⊞₂ D.aux_sym_2265 γ' e' = D.aux_sym_2265 γ e ⊞₂ D.aux_sym_2265 γ' e' := by
  obtain ⟨u, u', -⟩ := aux_sym_3104.1 he
  rcases eq_or_ne c' 0 with rfl | hc'
  · simpa only [zero_mul, add_zero] using congrArg (· ⊞₂ D.aux_sym_2265 γ' e') (D.aux_sym_303 hγ u hc)
  have := D.le hγ hγ' h _ _ (aux_lem_29502 (f := fun x : ZMod p × ZMod p => (c * x.1, c' * x.2)) he
    (Finite.injective_iff_bijective.1 fun a b e => Prod.ext (mul_left_cancel₀ hc
      (congrArg Prod.fst e)) (mul_left_cancel₀ hc' (congrArg Prod.snd e))))
  rwa [D.aux_sym_303 hγ' u' hc', D.aux_sym_303 hγ u hc] at this

theorem finset_lem_50 (hγ : ∀ i, aux_sym_5666 p (γ i)) (hγ' : ∀ i, aux_sym_5666 p (γ' i))
    (h : AuxNs2909 (aux_sym_352 L L')) : nnreal_aux_3 D n γ L ⊞₂ nnreal_aux_3 D n γ' L' = aux_sym_4518 (Finset.range n)
      fun i => D.aux_sym_2265 (γ i) (aux_sym_1611 p i ∘ L) ⊞₂ D.aux_sym_2265 (γ' i) (aux_sym_1611 p i ∘ L') := by
  obtain ⟨K, flat, mem, -⟩ := aux_lem_2680 D h
  exact aux_sym_8544 flat (fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).1)
    fun i hi => (mem _ (hγ' i) i (Finset.mem_range.1 hi)).2

theorem eq_of_zmod_lem_210 (hγ : ∀ i, aux_sym_5666 p (γ i)) (hγ' : ∀ i, aux_sym_5666 p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : AuxNs2909 (aux_sym_352 L L')) {c : ZMod p}
    (hc : c ≠ 0) (c' : ZMod p) :
    nnreal_aux_3 D n γ (aux_sym_68 c c' L L') ⊞₂ nnreal_aux_3 D n γ' L' = nnreal_aux_3 D n γ L ⊞₂ nnreal_aux_3 D n γ' L' := by
  rw [finset_lem_50 D hγ hγ' (of_zmod_lem_124 hc c' h), finset_lem_50 D hγ hγ' h]
  refine aux_eq_lem_11186 fun i hi => ?_
  rw [eq_of_zmod_lem_198 c c' L L' (Finset.mem_range.1 hi)]
  exact eq_of_zmod_nnreal_lem_84 D (hγ i) (hγ' i) (hle i) (aux_sym_1928 h (Finset.mem_range.1 hi)) hc c'

theorem aux_eq_lem_1282 (hγ : ∀ i, aux_sym_5666 p (γ i)) (hγ' : ∀ i, aux_sym_5666 p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : AuxNs2909 L) :
    nnreal_aux_3 D n γ L = nnreal_aux_3 D n γ' L :=
  aux_eq_lem_11186 fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (zmod_lem_154 (Finset.mem_range.1 hi)))
    (by filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from D.log_eq_zero_lem_7.2.1] with μ hμ
        exact h i (Finset.mem_range.1 hi) μ hμ)

theorem eq_of_nnreal_lem_133 {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : AuxNs2909 L) :
    nnreal_aux_3 D n (fun i => if i = m then a else 0) L = D.aux_sym_2265 a (aux_sym_1611 p m ∘ L) := by
  unfold nnreal_aux_3
  rw [aux_eq_lem_3505 (Finset.mem_range.2 hm) fun i hi aux_sym_8036 => ?_]
  · exact congrArg (D.aux_sym_2265 · _) (by simp)
  · simpa only [aux_sym_8036, ↓reduceIte] using D.aux_sym_256 (hL.comp (zmod_lem_154 (Finset.mem_range.1 hi)))

theorem aux_eq_zero_lem_521 (hL : AuxNs2909 L) : nnreal_aux_3 D n 0 L = 0 :=
  eq_zero_of_finset_lem_6 fun i hi => D.aux_sym_256 (hL.comp (zmod_lem_154 (Finset.mem_range.1 hi)))

theorem eq_of_nnreal_lem_123 (θ : ℝ≥0) (hL : AuxNs2909 L) : nnreal_aux_3 D n (fun _ _ => θ) L = θ • aux_sym_9505 W L := by
  have e : (fun (_ : ℕ) (_ : ℝ) => θ) = θ • fun _ => (1 : ℝ → ℝ≥0) := by funext _ _; simp
  rw [e, (integral_finset_eq_of_zmod_lem (D := D) (γ := fun _ => (1 : ℝ → ℝ≥0)) (γ' := fun _ => (1 : ℝ → ℝ≥0))
    (fun _ => .const 1) (fun _ => .const 1) θ hL).2.1, aux_sym_10185 hL]

theorem aux_lem_18576 (hγ : ∀ i, aux_sym_5666 p (γ i)) (hγ' : ∀ i, aux_sym_5666 p (γ' i)) (hδ : ∀ i, aux_sym_5666 p (δ i))
    (aux_sym_5513 : ∀ i, aux_sym_5666 p (δ' i)) (h : AuxNs2909 (aux_sym_352 L L')) :
    nnreal_aux_3 D n (γ + δ) L ⊞₂ nnreal_aux_3 D n (γ' + δ') L' =
      (nnreal_aux_3 D n γ L ⊞₂ nnreal_aux_3 D n γ' L') ⊞₂ (nnreal_aux_3 D n δ L ⊞₂ nnreal_aux_3 D n δ' L') ∧
    aux_sym_6129 (nnreal_aux_3 D n γ L ⊞₂ nnreal_aux_3 D n γ' L') (nnreal_aux_3 D n δ L ⊞₂ nnreal_aux_3 D n δ' L') =
      aux_sym_6129 (nnreal_aux_3 D n γ L) (nnreal_aux_3 D n δ L) + aux_sym_6129 (nnreal_aux_3 D n γ' L') (nnreal_aux_3 D n δ' L') := by
  obtain ⟨u, u', ind⟩ := aux_sym_3104.1 h
  obtain ⟨K, flat, mem, -⟩ := aux_lem_2680 D h
  have cone : AuxNs5943 K := ⟨flat.zero, flat.smul, flat.box⟩
  have h_step_29154 : ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, aux_sym_5666 p (γ i)) → nnreal_aux_3 D n γ L ∈ K ∧ nnreal_aux_3 D n γ L' ∈ K :=
    fun γ hγ => ⟨cone.aux_sym_4518 fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).1,
      cone.aux_sym_4518 fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).2⟩
  have ha := (h_step_29154 γ hγ).1
  have hb := (h_step_29154 δ hδ).1
  have hc := (h_step_29154 γ' hγ').2
  have hd := (h_step_29154 δ' aux_sym_5513).2
  rw [(integral_finset_eq_of_zmod_lem hγ hδ 1 u).1, (integral_finset_eq_of_zmod_lem hγ' aux_sym_5513 1 u').1]
  refine ⟨AuxNs938.aux_sym_6586 flat ha hb hc hd, ?_⟩
  rw [flat.add _ hb _ hd _ (flat.box _ ha _ hc), aux_sym_876 _ (nnreal_aux_3 D n δ L),
    aux_sym_876 _ (nnreal_aux_3 D n δ' L'), flat.add _ ha _ hc _ hb, flat.add _ ha _ hc _ hd,
    aux_eq_zero_lem_338 ind ((of_nnreal_lem_153 hδ).aux_sym_3123 _ u) ((of_nnreal_lem_153 hδ).eqv.aux_sym_35 u) ((of_nnreal_lem_153 hγ').eqv.aux_sym_35 u'),
    aux_eq_zero_lem_338 ind.symm ((of_nnreal_lem_153 aux_sym_5513).aux_sym_3123 _ u') ((of_nnreal_lem_153 aux_sym_5513).eqv.aux_sym_35 u')
      ((of_nnreal_lem_153 hγ).eqv.aux_sym_35 u), aux_sym_876 (nnreal_aux_3 D n δ L), aux_sym_876 (nnreal_aux_3 D n δ' L')]
  ring

def aux_sym_8429 (D : AuxNs413 W) (γ : ℕ → ℝ → ℝ≥0) (e : aux_sym_1797 → Fin n → ZMod p) : W.M.F :=
  nnreal_aux_3 D n γ ((aux_sym_7883 p n).symm ∘ e)

theorem aux_lem_15069 (hγ : ∀ i, aux_sym_5666 p (γ i)) : AuxStruct273 (aux_sym_8429 (n := n) D γ) :=
  ⟨(of_nnreal_lem_153 (D := D) hγ).eqv.comp (aux_lem_18682 (aux_sym_7883 p n).symm),
    fun E hE => (of_nnreal_lem_153 (D := D) hγ).aux_sym_3123 _ (hE.comp (aux_lem_18682 (aux_sym_7883 p n).symm))⟩

theorem of_nnreal_lem_208 (hγ : ∀ i, aux_sym_5666 p (γ i)) (θ : ℝ≥0) :
    AuxNs2758 θ (aux_sym_8429 (n := n) D (γ ⊓ fun _ _ => θ)) (aux_sym_8429 D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, aux_sym_5666 p ((γ ⊓ fun (_ : ℕ) (_ : ℝ) => θ) i) := fun i =>
    (hγ i).min measurable_const
  have hP : ∀ i, aux_sym_5666 p (((fun (_ : ℕ) (_ : ℝ) => θ) - γ) i) := fun i =>
    (aux_sym_5666.const θ).aux_sym_60 (hγ i).1
  have aux_sym_403 : ∀ e : aux_sym_1797 → Fin n → ZMod p, aux_sym_9505 W e = aux_sym_9505 W ((aux_sym_7883 p n).symm ∘ e) := fun e =>
    aux_eq_lem_12077 (fun a b h => (aux_sym_7883 p n).symm.injective h) (aux_lem_24822 _ _)
  have aux_sym_2519 : ∀ {e : aux_sym_1797 → Fin n → ZMod p}, AuxNs2909 e → AuxNs2909 ((aux_sym_7883 p n).symm ∘ e) := fun he =>
    aux_lem_29502 he (aux_sym_7883 p n).symm.bijective
  refine ⟨aux_lem_15069 D hM, aux_lem_15069 D hP, fun e he => ?_, fun E E' hE => ?_, fun e he => ?_⟩
  · rw [aux_sym_8429, aux_sym_8429, ← (integral_finset_eq_of_zmod_lem hP hM 1 (aux_sym_2519 he)).1, aux_sym_403, show ((fun (_ : ℕ) (_ : ℝ) => θ) - γ) +
      (γ ⊓ fun (_ : ℕ) (_ : ℝ) => θ) = fun (_ : ℕ) (_ : ℝ) => θ from
      funext fun i => funext fun μ => by simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply,
        min_comm, tsub_add_min], eq_of_nnreal_lem_123 D θ (aux_sym_2519 he)]
  · have hL : AuxNs2909 (aux_sym_352 ((aux_sym_7883 p n).symm ∘ E) ((aux_sym_7883 p n).symm ∘ E')) :=
      hE.comp (aux_lem_18682 ((aux_sym_7883 p n).symm.prodCongr (aux_sym_7883 p n).symm))
    simp only [aux_sym_8429]
    rw [show (aux_sym_7883 p n).symm ∘ (fun ω => E ω + E' ω) =
        aux_sym_68 1 1 ((aux_sym_7883 p n).symm ∘ E) ((aux_sym_7883 p n).symm ∘ E') from funext fun ω => by simp [aux_sym_68],
      aux_sym_403, ← eq_of_nnreal_lem_123 D θ (aux_sym_3104.1 hL).2.1]
    exact eq_of_zmod_lem_210 D hM (fun _ => aux_sym_5666.const θ) (fun i μ _ => inf_le_right) hL one_ne_zero 1
  · refine aux_eq_lem_11186 fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [show aux_sym_1611 p i ∘ (aux_sym_7883 p n).symm ∘ (fun ω => -e ω) =
      fun ω => (-1 : ZMod p) * (aux_sym_1611 p i ∘ (aux_sym_7883 p n).symm ∘ e) ω from funext fun ω => by
        simp [eq_of_zmod_lem_326 _ hi]]
    exact D.aux_sym_303 (hM i) ((aux_sym_2519 he).comp (zmod_lem_154 hi)) (neg_ne_zero.2 one_ne_zero)

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
