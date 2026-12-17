module

public import Proofs.Measure.MeasureFilterDist5
public import Proofs.Measure.MeasureIntegralMatrixEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2796
open aux_sym_10020 AuxNs355

section Prod
variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
def aux_decl_828 (x : (aux_sym_1797 → Γ) → W.M.F) (y : (aux_sym_1797 → Δ) → W.M.F) (e : aux_sym_1797 → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem aux_lem_16389 {e : aux_sym_1797 → Γ × Δ} (he : AuxNs2909 e) :
    AuxNs2909 (Prod.fst ∘ e) ∧ AuxNs2909 (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) := aux_sym_3104.1 he

variable [W.IsDense]
theorem aux_lem_32603 {x : (aux_sym_1797 → Γ) → W.M.F} {y : (aux_sym_1797 → Δ) → W.M.F} (hx : AuxStruct273 x) (hy : AuxStruct273 y) {e : aux_sym_1797 → Γ}
    {e' : aux_sym_1797 → Δ} (he : AuxNs2909 (aux_sym_352 e e')) : AuxNs3846 (x e ⊞₂ y e') :=
  let ⟨u, u', i⟩ := aux_sym_3104.1 he
  (aux_eq_lem_716 i (hx.aux_sym_3123 e u) (hx.eqv.aux_sym_35 u) (hy.eqv.aux_sym_35 u')).2 (hy.aux_sym_3123 e' u')
omit [W.IsDense] in
theorem aux_lem_10403 {x : (aux_sym_1797 → Γ) → W.M.F} {y : (aux_sym_1797 → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {e : aux_sym_1797 → Γ}
    {e' : aux_sym_1797 → Δ} (he : AuxNs2909 (aux_sym_352 e e')) : aux_sym_34 (aux_sym_352 e e') (x e ⊞₂ y e') :=
  let ⟨u, u', _⟩ := aux_sym_3104.1 he
  (aux_lem_5172 _).1.box _ ((hx.aux_sym_35 u).mono (aux_sym_10186 e e')) _ ((hy.aux_sym_35 u').mono (aux_sym_2975 e e'))

theorem aux_lem_2211 {x : (aux_sym_1797 → Γ) → W.M.F} {y : (aux_sym_1797 → Δ) → W.M.F} (hx : AuxStruct273 x) (hy : AuxStruct273 y) : AuxStruct273 (aux_decl_828 x y) where
  eqv g e he := by
    rw [aux_decl_828, aux_sym_5795, hx.eqv g _ (aux_lem_16389 he).1, hy.eqv g _ (aux_lem_16389 he).2.1]; rfl
  aux_sym_3123 e he := aux_lem_32603 hx hy he
omit [W.IsDense] in
theorem of_nnreal_lem_113 {x : (aux_sym_1797 → Γ) → W.M.F} (hx : AuxStruct273 x) (c : ℝ≥0) : AuxStruct273 fun e => c • x e where
  eqv g e he := by rw [smul_comm, hx.eqv g e he]
  aux_sym_3123 e he := (hx.aux_sym_3123 e he).smul c

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem aux_lem_21478 {x x' : (aux_sym_1797 → Γ) → W.M.F} {y y' : (aux_sym_1797 → Δ) → W.M.F} (hx : AuxStruct273 x) (hx' : AuxStruct273 x') (hy : Eqv y)
    (hy' : Eqv y') (h : Le x x') (h' : Le y y') : Le (aux_decl_828 x y) (aux_decl_828 x' y') := by
  have aux_sym_6586 : ∀ e e', AuxNs2909 (aux_sym_352 e e') → aux_decl_828 x y e ⊞₂ aux_decl_828 x' y' e' =
      (x (Prod.fst ∘ e) ⊞₂ x' (Prod.fst ∘ e')) ⊞₂ (y (Prod.snd ∘ e) ⊞₂ y' (Prod.snd ∘ e')) ∧
      AuxNs2909 (aux_sym_352 (Prod.fst ∘ e) (Prod.fst ∘ e')) ∧ AuxNs2909 (aux_sym_352 (Prod.snd ∘ e) (Prod.snd ∘ e')) := fun e e' he => by
    obtain ⟨u, u', i⟩ := aux_lem_16389 (he.comp (aux_lem_18682 (Equiv.prodProdProdComm Γ Δ Γ Δ)))
    change AuxNs2909 (aux_sym_352 (Prod.fst ∘ e) (Prod.fst ∘ e')) at u
    change AuxNs2909 (aux_sym_352 (Prod.snd ∘ e) (Prod.snd ∘ e')) at u'
    exact ⟨(dist_eq_lem_155 i (hx.aux_sym_3123 _ (aux_lem_16389 u).1) (hx'.aux_sym_3123 _ (aux_lem_16389 u).2.1) (aux_lem_32603 hx hx' u)
      ((hx.eqv.aux_sym_35 (aux_lem_16389 u).1).mono (aux_lem_24822 _ _)) ((hx'.eqv.aux_sym_35 (aux_lem_16389 u).2.1).mono (aux_lem_24822 _ _))
      ((hy.aux_sym_35 (aux_lem_16389 u').1).mono (aux_lem_24822 _ _))
      ((hy'.aux_sym_35 (aux_lem_16389 u').2.1).mono (aux_lem_24822 _ _))).2.2, u, u'⟩
  intro e e' he
  obtain ⟨u, u', i⟩ := aux_sym_3104.1 he
  have sh := Indep.aux_sym_4519 u i fun z => Equiv.addRight z
  obtain ⟨e₂, u₁, aux_sym_2424⟩ := aux_sym_6586 e e' he
  rw [e₂, (aux_sym_6586 (fun ω => e ω + e' ω) e' (aux_sym_3104.2 ⟨sh.1, u', sh.2⟩)).1, ← h _ _ u₁, ← h' _ _ aux_sym_2424]
  rfl

theorem AuxNs2758.aux_decl_828 {θ : ℝ≥0} {M P : (aux_sym_1797 → Γ) → W.M.F} {M' P' : (aux_sym_1797 → Δ) → W.M.F} (h : AuxNs2758 θ M P)
    (h' : AuxNs2758 θ M' P') : AuxNs2758 θ (aux_decl_828 M M') (aux_decl_828 P P') := by
  have top : ∀ e : aux_sym_1797 → Γ × Δ, AuxNs2909 e → AuxNs2796.aux_decl_828 (fun e => θ • aux_sym_9505 W e) (fun e => θ • aux_sym_9505 W e) e = θ • aux_sym_9505 W e :=
    fun e he => by rw [AuxNs2796.aux_decl_828, ← aux_sym_7451, ← (aux_sym_9780 (aux_lem_16389 he).2.2).1]; rfl
  refine ⟨aux_lem_2211 h.aux_sym_9297 h'.aux_sym_9297, aux_lem_2211 h.aux_sym_8061 h'.aux_sym_8061, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · obtain ⟨u, u', i⟩ := aux_lem_16389 he
    rw [← top e he, AuxNs2796.aux_decl_828, AuxNs2796.aux_decl_828, AuxNs2796.aux_decl_828, ← h.sum _ u, ← h'.sum _ u']
    exact (dist_eq_lem_155 i (h.aux_sym_8061.aux_sym_3123 _ u) (h.aux_sym_9297.aux_sym_3123 _ u) (h.sum _ u ▸ (aux_lem_13361 u.1).smul θ) (h.aux_sym_8061.eqv.aux_sym_35 u)
      (h.aux_sym_9297.eqv.aux_sym_35 u) (h'.aux_sym_8061.eqv.aux_sym_35 u') (h'.aux_sym_9297.eqv.aux_sym_35 u')).2.2
  · beta_reduce
    rw [← top e' (aux_lem_16389 he).2.1]
    exact aux_lem_21478 h.aux_sym_9297 (of_nnreal_lem_113 aux_lem_8376 θ) h'.aux_sym_9297.eqv (of_nnreal_lem_113 aux_lem_8376 θ).eqv h.le h'.le e e' he
  · rw [AuxNs2796.aux_decl_828, AuxNs2796.aux_decl_828, ← h.neg _ (aux_lem_16389 he).1, ← h'.neg _ (aux_lem_16389 he).2.1]; rfl
end Prod

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n : ℕ}
def aux_sym_7883 (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (zmod_bijective_lem_5 n)
def aux_sym_68 (c c' : ZMod p) (L L' : aux_sym_1797 → ZMod (p ^ n)) : aux_sym_1797 → ZMod (p ^ n) := fun ω =>
  (aux_sym_7883 p n).symm (c • aux_sym_7883 p n (L ω) + c' • aux_sym_7883 p n (L' ω))

theorem eq_of_zmod_lem_326 (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) : aux_sym_1611 p i ((aux_sym_7883 p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((aux_sym_7883 p n).apply_symm_apply v) ⟨i, hi⟩
theorem eq_of_zmod_lem_198 (c c' : ZMod p) (L L' : aux_sym_1797 → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    aux_sym_1611 p i ∘ aux_sym_68 c c' L L' = fun ω => c * aux_sym_1611 p i (L ω) + c' * aux_sym_1611 p i (L' ω) :=
  funext fun _ => eq_of_zmod_lem_326 _ hi
theorem of_zmod_lem_124 {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 L L')) :
    AuxNs2909 (aux_sym_352 (aux_sym_68 c c' L L') L') :=
  aux_lem_29502 h (f := fun x => ((aux_sym_7883 p n).symm (c • aux_sym_7883 p n x.1 + c' • aux_sym_7883 p n x.2), x.2))
    (Finite.injective_iff_bijective.1 fun x y e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      replace e₂ : x.2 = y.2 := e₂
      have e₃ := (aux_sym_7883 p n).symm.injective e₁
      rw [e₂, add_left_inj] at e₃
      exact Prod.ext ((aux_sym_7883 p n).injective (smul_right_injective _ hc e₃)) e₂)
theorem aux_lem_5798 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : aux_sym_1797 → Γ} {e' : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 e e')) :
    AuxNs2909 (aux_sym_352 e' e) := aux_lem_29502 h Prod.swap_bijective
theorem aux_sym_1928 {L L' : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 L L')) {i : ℕ} (hi : i < n) :
    AuxNs2909 (aux_sym_352 (aux_sym_1611 p i ∘ L) (aux_sym_1611 p i ∘ L')) :=
  let ⟨u, u', ind⟩ := aux_sym_3104.1 h
  aux_sym_3104.2 ⟨u.comp (zmod_lem_154 hi), u'.comp (zmod_lem_154 hi), ind.mono (aux_lem_24822 _ _) (aux_lem_24822 _ _)⟩
theorem aux_lem_1808 {Γ : Type} [Fintype Γ] {e e' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 e e')) :
    AuxNs2909 fun ω (α : Fin 2) => ![e, e'] α ω := by
  convert h.comp (aux_lem_18682 (finTwoArrowEquiv Γ).symm) using 2 with ω
  funext α
  fin_cases α <;> rfl

variable [W.IsDense] (D : AuxNs413 W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0} {L L' : aux_sym_1797 → ZMod (p ^ n)}
theorem eq_of_zmod_nnreal_lem_84 {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) {e e' : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e e')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : D.aux_sym_2265 γ (fun ω => c * e ω + c' * e' ω) ⊞₂ D.aux_sym_2265 γ' e' = D.aux_sym_2265 γ e ⊞₂ D.aux_sym_2265 γ' e' := by
  obtain ⟨u, u', i⟩ := aux_sym_3104.1 he
  have sh := Indep.aux_sym_4519 u i fun _ => Equiv.mulLeft₀ c hc
  have := (D.le hγ hγ' h).aux_lem_143 (D.eqv γ hγ) (D.eqv γ' hγ') c'.val (aux_sym_3104.2 ⟨sh.1, u', sh.2⟩)
  simpa [D.aux_sym_303 hγ u hc] using this

theorem finset_lem_50 (hγ : ∀ i, aux_sym_5666 p (γ i)) (hγ' : ∀ i, aux_sym_5666 p (γ' i)) (h : AuxNs2909 (aux_sym_352 L L')) :
    nnreal_aux_3 D n γ L ⊞₂ nnreal_aux_3 D n γ' L' =
      aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (γ i) (aux_sym_1611 p i ∘ L) ⊞₂ D.aux_sym_2265 (γ' i) (aux_sym_1611 p i ∘ L') := by
  have u := h.comp (aux_lem_18682 (((aux_sym_7883 p n).prodCongr (aux_sym_7883 p n)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm))
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (σ := Fin n ⊕ Fin n)
    (E := Sum.elim (fun i => aux_sym_1611 p i ∘ L) fun i => aux_sym_1611 p i ∘ L') (by
      convert u using 2 with ω
      funext α
      cases α <;> rfl)
  exact aux_sym_8544 flat (fun i hi => mem _ (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i))
    fun i hi => mem _ (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)

theorem eq_of_zmod_lem_210 (hγ : ∀ i, aux_sym_5666 p (γ i)) (hγ' : ∀ i, aux_sym_5666 p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : AuxNs2909 (aux_sym_352 L L')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : nnreal_aux_3 D n γ (aux_sym_68 c c' L L') ⊞₂ nnreal_aux_3 D n γ' L' = nnreal_aux_3 D n γ L ⊞₂ nnreal_aux_3 D n γ' L' := by
  rw [finset_lem_50 D hγ hγ' h, finset_lem_50 D hγ hγ' (of_zmod_lem_124 hc c' h)]
  refine aux_eq_lem_11186 fun i hi => ?_
  rw [eq_of_zmod_lem_198 c c' L L' (Finset.mem_range.1 hi)]
  exact eq_of_zmod_nnreal_lem_84 D (hγ i) (hγ' i) (hle i) (aux_sym_1928 h (Finset.mem_range.1 hi)) hc c'

theorem aux_eq_lem_1282 (hγ : ∀ i, aux_sym_5666 p (γ i)) (hγ' : ∀ i, aux_sym_5666 p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : AuxNs2909 L) : nnreal_aux_3 D n γ L = nnreal_aux_3 D n γ' L := by
  refine aux_eq_lem_11186 fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (zmod_lem_154 (Finset.mem_range.1 hi))) ?_
  filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae D.m from D.log_eq_zero_lem_7.2.1] with μ hμ using h i (Finset.mem_range.1 hi) μ hμ

theorem eq_of_nnreal_lem_133 {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : AuxNs2909 L) :
    nnreal_aux_3 D n (fun i => if i = m then a else 0) L = D.aux_sym_2265 a (aux_sym_1611 p m ∘ L) := by
  rw [nnreal_aux_3, aux_eq_lem_3505 (Finset.mem_range.2 hm) fun i hi aux_sym_8036 => by
    rw [ite_eq_right aux_sym_8036, D.aux_sym_256 (hL.comp (zmod_lem_154 (Finset.mem_range.1 hi)))], ite_eq_left rfl]

theorem aux_eq_zero_lem_521 (hL : AuxNs2909 L) : nnreal_aux_3 D n 0 L = 0 :=
  eq_zero_of_finset_lem_6 fun _ hi => D.aux_sym_256 (hL.comp (zmod_lem_154 (Finset.mem_range.1 hi)))

theorem eq_of_nnreal_lem_123 (θ : ℝ≥0) (hL : AuxNs2909 L) : nnreal_aux_3 D n (fun _ _ => θ) L = θ • aux_sym_9505 W L := by
  have one : ∀ _ : ℕ, aux_sym_5666 p 1 := fun _ => aux_sym_5666.const 1
  rw [← aux_sym_10185 (D := D) hL, ← (integral_finset_eq_of_zmod_lem one one θ hL).2.1]
  congr 1
  funext i μ
  simp

theorem aux_lem_18576 (hγ : ∀ i, aux_sym_5666 p (γ i)) (hγ' : ∀ i, aux_sym_5666 p (γ' i)) (hδ : ∀ i, aux_sym_5666 p (δ i))
    (aux_sym_5513 : ∀ i, aux_sym_5666 p (δ' i)) (h : AuxNs2909 (aux_sym_352 L L')) :
    nnreal_aux_3 D n (γ + δ) L ⊞₂ nnreal_aux_3 D n (γ' + δ') L' =
      (nnreal_aux_3 D n γ L ⊞₂ nnreal_aux_3 D n γ' L') ⊞₂ (nnreal_aux_3 D n δ L ⊞₂ nnreal_aux_3 D n δ' L') ∧
    aux_sym_6129 (nnreal_aux_3 D n γ L ⊞₂ nnreal_aux_3 D n γ' L') (nnreal_aux_3 D n δ L ⊞₂ nnreal_aux_3 D n δ' L') =
      aux_sym_6129 (nnreal_aux_3 D n γ L) (nnreal_aux_3 D n δ L) + aux_sym_6129 (nnreal_aux_3 D n γ' L') (nnreal_aux_3 D n δ' L') := by
  obtain ⟨u, u', i⟩ := aux_sym_3104.1 h
  have e := (integral_finset_eq_of_zmod_lem (D := D) hγ hδ 1 u).1
  have := dist_eq_lem_155 i ((of_nnreal_lem_153 hγ).aux_sym_3123 L u) ((of_nnreal_lem_153 hδ).aux_sym_3123 L u)
    (e ▸ (of_nnreal_lem_153 (γ := γ + δ) fun i => (hγ i).add (hδ i)).aux_sym_3123 L u) ((of_nnreal_lem_153 (D := D) hγ).eqv.aux_sym_35 u)
    ((of_nnreal_lem_153 (D := D) hδ).eqv.aux_sym_35 u) ((of_nnreal_lem_153 (D := D) hγ').eqv.aux_sym_35 u') ((of_nnreal_lem_153 (D := D) aux_sym_5513).eqv.aux_sym_35 u')
  exact ⟨by rw [this.2.2, e, (integral_finset_eq_of_zmod_lem hγ' aux_sym_5513 1 u').1], this.2.1⟩

def aux_sym_8429 (D : AuxNs413 W) (γ : ℕ → ℝ → ℝ≥0) (e : aux_sym_1797 → Fin n → ZMod p) : W.M.F := nnreal_aux_3 D n γ ((aux_sym_7883 p n).symm ∘ e)

theorem aux_lem_15069 (hγ : ∀ i, aux_sym_5666 p (γ i)) : AuxStruct273 (aux_sym_8429 (n := n) D γ) :=
  ⟨(of_nnreal_lem_153 hγ).eqv.comp (aux_lem_18682 _), fun _ he => (of_nnreal_lem_153 hγ).aux_sym_3123 _ (he.comp (aux_lem_18682 _))⟩

theorem of_nnreal_lem_208 (hγ : ∀ i, aux_sym_5666 p (γ i)) (θ : ℝ≥0) :
    AuxNs2758 θ (aux_sym_8429 (n := n) D (γ ⊓ fun _ _ => θ)) (aux_sym_8429 D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, aux_sym_5666 p ((γ ⊓ fun _ _ => θ) i) := fun i => (hγ i).min measurable_const
  have hP : ∀ i, aux_sym_5666 p (((fun _ _ => θ) - γ : ℕ → ℝ → ℝ≥0) i) := fun i => (aux_sym_5666.const θ).aux_sym_60 (hγ i).1
  have top : ∀ e : aux_sym_1797 → Fin n → ZMod p, AuxNs2909 e → nnreal_aux_3 D n (fun _ _ => θ) ((aux_sym_7883 p n).symm ∘ e) = θ • aux_sym_9505 W e :=
    fun e he => by
      rw [eq_of_nnreal_lem_123 D θ (he.comp (aux_lem_18682 _)),
        aux_eq_lem_12077 (aux_lem_24822 e _) fun _ _ h => (aux_sym_7883 p n).symm.injective h]
  refine ⟨aux_lem_15069 D hM, aux_lem_15069 D hP, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · rw [aux_sym_8429, aux_sym_8429, ← (integral_finset_eq_of_zmod_lem hP hM 1 (he.comp (aux_lem_18682 _))).1, ← top e he]
    congr 1
    funext i μ
    simp [min_comm (γ i μ), tsub_add_min]
  · have := eq_of_zmod_lem_210 D (L := (aux_sym_7883 p n).symm ∘ e) (L' := (aux_sym_7883 p n).symm ∘ e') hM (fun _ => aux_sym_5666.const θ)
      (fun _ _ _ => inf_le_right)
      (he.comp (aux_lem_18682 ((aux_sym_7883 p n).symm.prodCongr (aux_sym_7883 p n).symm))) one_ne_zero 1
    rwa [top e' (aux_lem_16389 he).2.1, show aux_sym_68 1 1 ((aux_sym_7883 p n).symm ∘ e) ((aux_sym_7883 p n).symm ∘ e') =
      (aux_sym_7883 p n).symm ∘ fun ω => e ω + e' ω from funext fun ω => by simp [aux_sym_68]] at this
  · refine aux_eq_lem_11186 fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [← D.aux_sym_303 (hM i) ((he.comp (aux_lem_18682 (aux_sym_7883 p n).symm)).comp (zmod_lem_154 hi))
      (neg_ne_zero.2 one_ne_zero)]
    congr 1
    funext ω
    simp [eq_of_zmod_lem_326 _ hi]

end aux_sym_4249.aux_sym_1256.AuxNs2796
