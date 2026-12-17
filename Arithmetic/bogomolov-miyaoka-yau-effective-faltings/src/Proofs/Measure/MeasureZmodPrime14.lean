module

public import Proofs.Measure.MeasurablePrimeDist
import Proofs.Measure.MeasureZmodPrime45
import Proofs.Measure.MeasurableMeasureIntegralEq7

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p}

def aux_sym_4646 {n : ℕ} (x y : aux_sym_6687 W n) (α : ℝ≥0) : aux_sym_6687 W n := fun E => (1 - α) • x E ⊞₂ α • y E
abbrev aux_sym_6687.mul {n : ℕ} (c : ℝ≥0) (x : aux_sym_6687 W n) : aux_sym_6687 W n := fun E => c • x E

structure AuxNs218 (D : AuxNs413 W) (n : ℕ) (η l : ℝ) where
  G : ℕ → aux_sym_6687 W n
  f : ℕ → aux_sym_6687 W n
  q : ℕ → aux_sym_6687 W n
  aux_sym_478 : ∀ E, G 0 E = 0
  aux_sym_10068 : ∀ j ≤ n, AuxStruct273 (G j)
  zmod_fld_2 : ∀ j ≤ n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  aux_sym_2542 : ∀ j ≤ n, ∀ (β : (ZMod (p ^ n))ˣ) E, AuxNs2909 E → G j (fun ω => β * E ω) = G j E
  aux_sym_5971 : ∀ j j', j ≤ j' → j' ≤ n → Le (G j) (G j')
  aux_sym_9613 : ∀ j ≤ n, Le (G j) (aux_sym_9505 W)
  aux_sym_3703 : ∀ j ≤ n, ∀ E, AuxNs2909 E → aux_sym_6129 (aux_sym_9505 W E) (G j E) = j * aux_sym_197 η ∧ aux_sym_2804 (G j E) ^ 2 = j * aux_sym_197 η
  aux_sym_8155 : ∀ j ≤ n, ∀ E, AuxNs2909 E →
    aux_sym_7087 (aux_sym_6141 W n E) (G j E) (nnreal_aux_3 D n (fun i => if i < j then aux_sym_6937 η l else 0) E)
  aux_sym_3470 : ∀ j < n, ∀ L L', AuxNs2909 (aux_sym_352 L L') →
    G (j + 1) (fun ω => L ω + p * L' ω) ⊞₂ G j L' = G (j + 1) L ⊞₂ G j L'
  aux_sym_7143 : ∀ j < n, AuxStruct273 (f j)
  aux_sym_3726 : ∀ j < n, Le (f j) (aux_sym_9505 W)
  log_fld_37 : ∀ j < n, ∀ E, AuxNs2909 E → aux_sym_2804 (f j E) ^ 2 = Real.log p + j * aux_sym_197 η
  zmod_fld : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → f j E = f j E'
  aux_sym_8879 : ∀ j < n, Le (f j) (f j)
  aux_sym_2203 : ∀ j < n, ∀ L L', AuxNs2909 (aux_sym_352 L L') → f j (fun ω => L ω + p * L' ω) ⊞₂ G j L' = f j L ⊞₂ G j L'
  fld_2407 : ∀ j < n, Le (G (j + 1)) (f j)
  fld_474 : ∀ j < n, AuxStruct273 (q j)
  zmod_fld_9 : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → q j E = q j E'
  aux_sym_10394 : ∀ j < n, ∀ (β : (ZMod (p ^ n))ˣ) E, AuxNs2909 E → q j (fun ω => β * E ω) = q j E
  fld_1400 : ∀ j < n, Le (q j) (q j)
  aux_sym_2672 : ∀ j < n, Le (q j) fun E => aux_sym_5292 η l • aux_sym_9505 W E
  fld_686 : ∀ j < n, ∀ E, AuxNs2909 E → aux_sym_2804 (q j E) ≤ 2 * l * √(n + 1)
  fld_2596 : ∀ j < n, ∀ L L', AuxNs2909 (aux_sym_352 L L') →
    q j (fun ω => L ω + p * L' ω) ⊞₂ aux_sym_5292 η l • G j L' = q j L ⊞₂ aux_sym_5292 η l • G j L'
  aux_sym_2680 : ∀ j < n, ∀ α ≤ 1, AuxStruct273 (aux_sym_4646 (G j) (G (j + 1)) α) ∧ Le (aux_sym_4646 (G j) (G (j + 1)) α) (aux_sym_9505 W) ∧
    Le (G j) (aux_sym_4646 (G j) (G (j + 1)) α)
  aux_sym_8949 : ∀ j < n, ∀ α ≤ 1, ∀ α' ≤ 1, ∀ E, AuxNs2909 E →
    aux_sym_6129 (aux_sym_4646 (G j) (G (j + 1)) α E) (aux_sym_4646 (G j) (G (j + 1)) α' E) = (j + α * α') * aux_sym_197 η
  aux_sym_8709 : ∀ j < n, ∀ α ≤ 1, ∀ L L', AuxNs2909 (aux_sym_352 L L') →
    aux_sym_4646 (G j) (G (j + 1)) α (fun ω => L ω + p * L' ω) ⊞₂ G j L' = aux_sym_4646 (G j) (G (j + 1)) α L ⊞₂ G j L'
  aux_sym_11003 : ∀ j < n, ∀ α ≤ 1, ∀ E E', AuxNs2909 (aux_sym_352 E E') → AuxNs3858 (aux_sym_4646 (G j) (G (j + 1)) α E) ∧ AuxNs3858 (q j E) ∧
    AuxNs3858 (aux_sym_4646 (G j) (G (j + 1)) α E ⊞₂ G j E') ∧ AuxNs3858 (q j E ⊞₂ aux_sym_5292 η l • G j E')
  aux_sym_9155 : ∀ j < n, ∀ x, x = f j ∨ x = G (j + 1) → ∀ E₁ E₂, AuxNs2909 (aux_sym_352 E₁ E₂) →
    let X := aux_sym_5829 (aux_sym_6687.mul l.toNNReal x) (aux_sym_6687.mul l.toNNReal (G j)) E₁ E₂
    (∀ {Δ : Type} (Z : aux_sym_1797 → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (aux_sym_352 E₁ E₂) Z → (∀ v ∈ C, aux_sym_34 Z (y v)) →
      aux_sym_312 p C (fun v => X v ⊞₂ y v) s = aux_sym_312 p C X s ⊞₂ aux_sym_312 p C y s) ∧
    AuxNs3846 (aux_sym_312 p (aux_sym_1150 p) X (6 : ZMod p)) ∧
    aux_sym_23 W (aux_sym_153 η l) (aux_sym_312 p (aux_sym_1150 p) X (6 : ZMod p)) = aux_sym_5829 (q j) (aux_sym_6687.mul (aux_sym_5292 η l) (G j)) E₁ E₂ (6 : ZMod p)
  aux_sym_9367 : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → AuxStruct273 (aux_decl_243 W l.toNNReal (aux_sym_6687.mul ρ (q j))) ∧ ∀ E, AuxNs2909 E →
    dist (aux_decl_243 W l.toNNReal (aux_sym_6687.mul ρ (q j)) E) (l.toNNReal • G (j + 1) E) ^ 2 ≤ l ^ 2 / ρ
  zmod_nnreal_fld : ∀ j < n, ∀ c ϱ : ℝ≥0, c ≤ ϱ → ∀ E E' : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 (aux_sym_352 E E') →
    aux_decl_921 E (c • aux_sym_9505 W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G j E') = c • f j E
  aux_sym_4599 : ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, AuxNs2909 (aux_sym_352 E₁ E₂) →
    2 * Real.exp (aux_sym_197 η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • aux_sym_5829 (aux_sym_4646 (G j) (G (j + 1)) α) (G j) E₁ E₂ v
    aux_sym_2804 (aux_sym_312 p C x s) ^ 2 = C.card ^ 2 * aux_sym_2804 (x s) ^ 2 - 2 * C.card * α * lo η l * (aux_sym_231 η l - lo η l) +
      (aux_sym_231 η l ^ 2 - lo η l ^ 2) ∧
    dist (aux_sym_312 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = aux_sym_231 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • aux_sym_312 p C x s)
      (aux_sym_5829 (aux_sym_4646 (G j) (G (j + 1)) (α - (C.card : ℝ≥0)⁻¹)) (aux_sym_4646 (G j) (G (j + 1)) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * aux_sym_197 η) / C.card
  aux_sym_2384 : ∀ j < n, ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, AuxNs2909 (aux_sym_352 E₁ E₂) → 3 ≤ C.card →
    let Φ := aux_sym_5829 (q j) (aux_sym_6687.mul (aux_sym_5292 η l) (G j)) E₁ E₂
    dist (aux_sym_312 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(aux_sym_197 η)

open AuxNs4037 in
private theorem AuxNs896.aux_lem_32471 [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) (T : AuxNs896 D η l) {n j j' : ℕ}
    (hj : j ≤ j') (hn : j' ≤ n) : Le ((T.G j).up n) ((T.G j').up n) := by
  induction j', hj using Nat.le_induction with
  | base => exact AuxNs4037.aux_lem_32471 hn (T.good j).flat
  | succ i hi ih =>
    obtain ⟨O, hG', -⟩ := T.step i
    have hi' := i.le_succ.trans hn
    have step := AuxNs4037.aux_lem_32471 hn ((O.aux_lem_27726 h (T.good i)).mono h (T.good i) hG' le_rfl fun _ _ => zero_le)
    rw [aux_lem_7278 i.le_succ hn] at step
    exact Le.trans (aux_lem_33210 (hi.trans hi') (T.good j).aux_sym_2841).eqv (aux_lem_33210 hi' (T.good i).aux_sym_2841)
      (aux_lem_33210 hn (T.good (i + 1)).aux_sym_2841).eqv (ih hi') step
namespace AuxNs4037
variable {j n : ℕ}
private theorem eq_of_nnreal_lem_275 (x y : aux_sym_6687 W j) (α : ℝ≥0) : aux_sym_4646 (x.up n) (y.up n) α = (aux_sym_4646 x y α).up n := rfl
private theorem aux_eq_lem_14785 (c : ℝ≥0) (x : aux_sym_6687 W j) : aux_sym_6687.mul c (x.up n) = (aux_sym_6687.mul c x).up n := rfl

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j} {O : AuxNs5555 D η l G} (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
  (hj : j + 1 ≤ n) {G' q x : aux_sym_6687 W (j + 1)} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}
include h hG hj
private theorem aux_lem_8059 {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    x.up n (fun ω => E₁ ω + p * E₂ ω) ⊞₂ ϱ • G.up n E₂ = x.up n E₁ ⊞₂ ϱ • G.up n E₂ := by
  rw [← aux_lem_7278 j.le_succ hj G]
  exact aux_eq_lem_6288 (y := aux_sym_6687.mul ϱ (G.up (j + 1))) hj (fun _ _ => hx.shift h hG le_rfl) hE
private theorem of_nnreal_lem_202 {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    AuxNs3858 (x.up n E₁) ∧ AuxNs3858 (x.up n E₁ ⊞₂ ϱ • G.up n E₂) := by
  rw [← aux_lem_7278 j.le_succ hj G]
  exact hx.aux_sym_11003 h hG (O.of_nnreal_lem_43 h hG ϱ) (aux_lem_10117 hj hj hE)
private theorem eq_of_nnreal_lem_54 (hG' : O.Lift 1 (aux_sym_6937 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ x, O.Lift 1 (α • aux_sym_6937 η l) x ∧ aux_sym_4646 (G.up n) (G'.up n) α = x.up n :=
  ⟨_, of_nnreal_lem_95 h hG hG' hα, by rw [← aux_lem_7278 j.le_succ hj G, eq_of_nnreal_lem_275]; rfl⟩

variable (hG' : O.Lift 1 (aux_sym_6937 η l) G') (hq : O.Lift (aux_sym_5292 η l) (aux_sym_18 η l) q)
section h_step_31184
variable {α α' : ℝ≥0} (hα : α ≤ 1)
include hG' hα
private theorem aux_sym_2680 : AuxStruct273 (aux_sym_4646 (G.up n) (G'.up n) α) ∧ Le (aux_sym_4646 (G.up n) (G'.up n) α) (aux_sym_9505 W) ∧
    Le (G.up n) (aux_sym_4646 (G.up n) (G'.up n) α) := by
  obtain ⟨x, hx, e⟩ := eq_of_nnreal_lem_54 h hG hj hG' hα
  rw [e, ← aux_lem_7278 j.le_succ hj G]
  exact ⟨aux_lem_33210 hj hx.aux_sym_2841, aux_lem_895 hj hx.aux_sym_2841.eqv (by simpa only [one_smul] using hx.le),
    aux_lem_32471 hj ((O.aux_lem_27726 h hG).mono h hG hx le_rfl fun _ _ => zero_le)⟩
private theorem aux_sym_8949 (hα' : α' ≤ 1) (hE : AuxNs2909 E₁) :
    aux_sym_6129 (aux_sym_4646 (G.up n) (G'.up n) α E₁) (aux_sym_4646 (G.up n) (G'.up n) α' E₁) = (j + α * α') * aux_sym_197 η := by
  rw [← aux_lem_7278 j.le_succ hj G]
  exact eq_of_nnreal_lem_197 h hG hG' hα hα' (aux_lem_6633 hj hE)
private theorem aux_sym_8709 (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    aux_sym_4646 (G.up n) (G'.up n) α (fun ω => E₁ ω + p * E₂ ω) ⊞₂ G.up n E₂ = aux_sym_4646 (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂ := by
  obtain ⟨x, hx, e⟩ := eq_of_nnreal_lem_54 h hG hj hG' hα
  simpa only [one_smul, e] using aux_lem_8059 h hG hj hx hE
include hq in
private theorem aux_sym_11003 (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) : AuxNs3858 (aux_sym_4646 (G.up n) (G'.up n) α E₁) ∧ AuxNs3858 (q.up n E₁) ∧
    AuxNs3858 (aux_sym_4646 (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂) ∧ AuxNs3858 (q.up n E₁ ⊞₂ aux_sym_5292 η l • G.up n E₂) := by
  obtain ⟨x, hx, e⟩ := eq_of_nnreal_lem_54 h hG hj hG' hα
  have sub := of_nnreal_lem_202 h hG hj hx hE
  rw [one_smul, ← e] at sub
  exact ⟨sub.1, (of_nnreal_lem_202 h hG hj hq hE).1, sub.2, (of_nnreal_lem_202 h hG hj hq hE).2⟩
private theorem aux_sym_4599 (C : Finset (OnePoint (ZMod p))) (s) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (hC : 2 * Real.exp (aux_sym_197 η) ≤ C.card * (α : ℝ)) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • aux_sym_5829 (aux_sym_4646 (G.up n) (G'.up n) α) (G.up n) E₁ E₂ v
    aux_sym_2804 (aux_sym_312 p C x s) ^ 2 = C.card ^ 2 * aux_sym_2804 (x s) ^ 2 - 2 * C.card * α * lo η l * (aux_sym_231 η l - lo η l) +
      (aux_sym_231 η l ^ 2 - lo η l ^ 2) ∧
    dist (aux_sym_312 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = aux_sym_231 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • aux_sym_312 p C x s) (aux_sym_5829 (aux_sym_4646 (G.up n) (G'.up n) (α - (C.card : ℝ≥0)⁻¹))
      (aux_sym_4646 (G.up n) (G'.up n) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤ η * √(2 * aux_sym_197 η) / C.card := by
  rw [← aux_lem_7278 j.le_succ hj G, eq_of_nnreal_lem_275, eq_of_nnreal_lem_275, eq_of_nnreal_lem_275, eq_of_zmod_lem_239 hj, eq_of_zmod_lem_239 hj]
  exact hG'.nnreal_of_exp_card_lem h hG (aux_lem_10117 hj hj hE) C hα hC s
end h_step_31184

include hq
include hG' in
private theorem aux_sym_9155 {x : aux_sym_6687 W n} (hx : x = (auxDef_6216 G).up n ∨ x = G'.up n) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    let X := aux_sym_5829 (aux_sym_6687.mul l.toNNReal x) (aux_sym_6687.mul l.toNNReal (G.up n)) E₁ E₂
    (∀ {Δ : Type} (Z : aux_sym_1797 → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (aux_sym_352 E₁ E₂) Z → (∀ v ∈ C, aux_sym_34 Z (y v)) →
      aux_sym_312 p C (fun v => X v ⊞₂ y v) s = aux_sym_312 p C X s ⊞₂ aux_sym_312 p C y s) ∧
    AuxNs3846 (aux_sym_312 p (aux_sym_1150 p) X (6 : ZMod p)) ∧ aux_sym_23 W (aux_sym_153 η l) (aux_sym_312 p (aux_sym_1150 p) X (6 : ZMod p)) =
      aux_sym_5829 (q.up n) (aux_sym_6687.mul (aux_sym_5292 η l) (G.up n)) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨x', rfl, hx'⟩ : ∃ x' : aux_sym_6687 W (j + 1), x = x'.up n ∧ (x' = auxDef_6216 G ∨ x' = G') :=
    hx.elim (⟨_, ·, .inl rfl⟩) (⟨_, ·, .inr rfl⟩)
  obtain ⟨S, hS, hA, lift⟩ := measurable_indicator_subset_lem h hG hG' hx'
  have u := aux_lem_10117 hj hj hE
  have low : auxDef_10189 (aux_sym_352 (aux_sym_27 p (j + 1) ∘ E₁) (aux_sym_27 p (j + 1) ∘ E₂)) (aux_sym_352 E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (aux_sym_27 p (j + 1) a.1, aux_sym_27 p (j + 1) a.2)) e
  rw [← aux_lem_7278 j.le_succ hj G, aux_eq_lem_14785 _ x', aux_eq_lem_14785 l.toNNReal (G.up _), aux_eq_lem_14785 (aux_sym_5292 η l), eq_of_zmod_lem_239 hj, eq_of_zmod_lem_239 hj]
  exact ⟨fun Z y C s aux_sym_5944 hy => lift.of_zmod_lem_119 h hG u C (aux_sym_5944.mono low fun _ _ e => e) y hy s, zmod_of_measurable_indicator_lem h hG hq hS hA lift u⟩
private theorem aux_sym_9367 {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (aux_sym_3679 : ∀ L, AuxNs2909 L →
      dist (aux_decl_243 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ) :
    AuxStruct273 (aux_decl_243 W l.toNNReal (aux_sym_6687.mul ρ (q.up n))) ∧ ∀ E, AuxNs2909 E →
      dist (aux_decl_243 W l.toNNReal (aux_sym_6687.mul ρ (q.up n)) E) (l.toNNReal • G'.up n E) ^ 2 ≤ l ^ 2 / ρ := by
  have eqv : Eqv (aux_sym_6687.mul ρ q) := hq.aux_sym_2841.eqv.smul ρ
  rw [aux_eq_lem_14785]
  refine ⟨⟨of_nnreal_lem_163 (eqv.comp (zmod_lem_146 hj)) _, fun E hE => ?_⟩, fun E hE => ?_⟩ <;> rw [eq_of_nnreal_lem_74 hj eqv _ hE]
  exacts [(O.of_nnreal_lem_220 h hG hq hρ).aux_sym_2841.aux_sym_3123 _ (aux_lem_6633 hj hE), aux_sym_3679 _ (aux_lem_6633 hj hE)]
private theorem aux_sym_2384 (C : Finset (OnePoint (ZMod p))) (s) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (hC : 3 ≤ C.card) :
    let Φ := aux_sym_5829 (q.up n) (aux_sym_6687.mul (aux_sym_5292 η l) (G.up n)) E₁ E₂
    dist (aux_sym_312 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(aux_sym_197 η) := by
  rw [← aux_lem_7278 j.le_succ hj G, aux_eq_lem_14785, eq_of_zmod_lem_239 hj]
  exact hq.of_card_lem_93 h hG (aux_lem_10117 hj hj hE) C hC s
end AuxNs4037

end aux_sym_4249.aux_sym_1256
