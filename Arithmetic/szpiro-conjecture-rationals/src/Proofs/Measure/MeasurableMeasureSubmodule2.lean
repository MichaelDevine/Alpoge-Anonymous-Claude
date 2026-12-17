module

public import Proofs.Measure.MeasurableMeasureAlgHomDefs
public import Proofs.Measure.MeasurePolyMatrixDefs3
import Proofs.Measure.MeasurableMeasurePrimeEq2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256 AuxNs2534
variable {K : Type} [Field K] {M M' : aux_sym_3844.{0} K} {X : Type} [MeasurableSpace X]

def AuxStruct325 {β : Type} (p D : ℕ) (f : ℝ → β) : Prop := ∀ a, f (a + 1 / (p : ℝ) ^ D) = f a

private theorem AuxStruct325.aux_eq_lem_7725 {β : Type} {p D : ℕ} {f : ℝ → β} (hf : AuxStruct325 p D f) (a : ℝ) : f (aux_sym_27 p D a) = f a :=
  aux_eq_lem_1086 hf a

def AuxNs5727.aux_sym_122 (N : AuxNs5727 M) (p D : ℕ) (c : ℝ) (y : M.F) : Prop :=
  ∀ f : ℝ → K, AuxNs3632 f → AuxStruct325 p D f → AuxNs4561 (N.aux_sym_262 f) y y (c / (p : ℝ) ^ D)

namespace AuxNs5727.aux_sym_122
variable {N N' : AuxNs5727 M} {p D : ℕ} {c c' : ℝ} {y y' : M.F}
theorem aux_lem_19617 (h : N.AuxNs5301 y) : N.aux_sym_122 p D 0 y := fun f _ _ => by
  rw [zero_div]
  exact AuxNs4561.aux_lem_16479 fun a => aux_lem_17870 (h a) f
theorem mono (h : N.aux_sym_122 p D c y) (hc : c ≤ c') : N.aux_sym_122 p D c' y :=
  fun f hf hp => (h f hf hp).mono (div_le_div_of_nonneg_right hc (by positivity))
theorem aux_sym_191 (h : N.aux_sym_122 p D c y) : N.aux_sym_191.aux_sym_122 p D c y := fun f hf hp => by
  rw [aux_eq_lem_16496]
  refine h _ (hf.comp measurable_neg) fun a => ?_
  rw [← hp (-(a + _)), neg_add, neg_add_cancel_right]
theorem box (h : N.aux_sym_122 p D c y) (h' : N.aux_sym_122 p D c' y') : N.aux_sym_122 p D (c + c') (y ⊞₂ y') := fun f hf hp => by
  rw [add_div]
  exact (h f hf hp).box (h' f hf hp)
theorem aux_sym_3679 (h : N.aux_sym_122 p D c y) (h' : aux_sym_7087 y y' (c' / (p : ℝ) ^ D)) : N.aux_sym_122 p D (c + 2 * c') y' := fun f hf hp =>
  (((h f hf hp).aux_lem_15215 h'.symm).aux_lem_13709 h').mono (le_of_eq (by ring))
theorem aux_sym_303 (h : N.aux_sym_122 p D c y) {u : (aux_sym_340 M)ˣ} (hu : N.AuxNs4985 u.1) : N.aux_sym_122 p D c (auxDef_4375 u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
theorem aux_iff_lem_23 {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) : (N.map h).aux_sym_122 p D c (aux_sym_2222 h y) ↔ N.aux_sym_122 p D c y := by
  simp only [AuxNs5727.aux_sym_122, ← aux_eq_lem_3593, aux_iff_lem_553]
theorem aux_lem_114 (hy : N'.AuxNs5301 y) (h₁ : N'.AuxNs5301 N.up) (h₂ : N'.AuxNs5301 N.aux_sym_9054) (h : N.aux_sym_122 p D c (y ⊞₂ N'.up)) :
    N.aux_sym_122 p D c y :=
  fun f hf hp => (h f hf hp).aux_lem_114 N'.aux_sym_2786 hy hy (aux_iff_lem_554.1 (aux_lem_32259 h₁ h₂ f)).2
end AuxNs5727.aux_sym_122

section Cell
variable {C : AuxNs3234 X (M.Sub Unit)} {h₁ h₂ : X → ℝ} (H₁ : AuxNs3779 C h₁) (H₂ : AuxNs3779 C h₂) {p D : ℕ} {c c' : ℝ} {y : M.F}
include H₁ H₂ in
theorem AuxNs3779.add : AuxNs3779 C (h₁ + h₂) := ⟨H₁.aux_sym_8596.add H₂.aux_sym_8596, H₁.mem.add H₂.mem⟩
include H₁ in
theorem AuxNs3779.mul (a : ℝ) : AuxNs3779 C fun x => a * h₁ x := ⟨H₁.aux_sym_8596.const_mul a, H₁.mem.const_mul a⟩
theorem aux_lem_26892 (F₁ : (auxDef_1654 H₁).aux_sym_122 p D c y) (F₂ : (auxDef_1654 H₂).aux_sym_122 p D c' y) {φ : ℝ × ℝ → K} (hφ : AuxNs3632 φ)
    (p₁ : ∀ b, AuxStruct325 p D fun a => φ (a, b)) (p₂ : ∀ a, AuxStruct325 p D fun b => φ (a, b)) :
    AuxNs4561 (auxDef_8324 C fun x => φ (h₁ x, h₂ x)) y y ((c + c') / (p : ℝ) ^ D) := by
  let S : Set (X → K) := {u | ∃ f g : ℝ → K, (AuxNs3632 f ∧ AuxStruct325 p D f) ∧ (AuxNs3632 g ∧ AuxStruct325 p D g) ∧ u = f ∘ h₁ * g ∘ h₂}
  have one : AuxNs3632 (1 : ℝ → K) ∧ AuxStruct325 p D (1 : ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have mul : ∀ {f g : ℝ → K}, AuxNs3632 f ∧ AuxStruct325 p D f → AuxNs3632 g ∧ AuxStruct325 p D g → AuxNs3632 (f * g) ∧ AuxStruct325 p D (f * g) :=
    fun hf hg => ⟨hf.1.map₂ hg.1 (· * ·), fun a => congrArg₂ (· * ·) (hf.2 a) (hg.2 a)⟩
  have ind : ∀ T : Set ℝ, MeasurableSet T →
      AuxNs3632 (T.indicator (1 : ℝ → K) ∘ aux_sym_27 p D) ∧ AuxStruct325 p D (T.indicator (1 : ℝ → K) ∘ aux_sym_27 p D) :=
    fun T hT => ⟨(AuxNs3632.aux_decl_155 hT).comp (measurable_lem_111 p D),
      fun a => congrArg (T.indicator 1) (aux_lem_10311 p D a)⟩
  have e : (fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (aux_sym_27 p D (h₁ x), aux_sym_27 p D (h₂ x)) :=
    funext fun x => (((p₁ _).aux_eq_lem_7725 _).trans ((p₂ _).aux_eq_lem_7725 _)).symm
  rw [e]
  refine of_measurable_lem_14 (S := S) ⟨1, 1, one, one, (mul_one _).symm⟩ ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨f, g, hf, hg, rfl⟩ _ ⟨f', g', hf', hg', rfl⟩
    exact ⟨f * f', g * g', mul hf hf', mul hg hg', mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    exact (hf.1.comp H₁.aux_sym_8596).map₂ (hg.1.comp H₂.aux_sym_8596) (· * ·)
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    rw [aux_eq_lem_7004 (hf.1.comp H₁.aux_sym_8596) (hg.1.comp H₂.aux_sym_8596), ← aux_eq_lem_11322 H₁ hf.1, ← aux_eq_lem_11322 H₂ hg.1, add_div]
    exact (F₁ f hf.1 hf.2).mul (F₂ g hg.1 hg.2)
  · refine Measurable.prodMk (m := .generateFrom (submoduleIndicatorDef S)) (measurable_of_indicator_lem fun T hT => ?_)
      (measurable_of_indicator_lem fun T hT => ?_)
    · exact ⟨_, 1, ind T hT, one, (mul_one _).symm⟩
    · exact ⟨1, _, one, ind T hT, (one_mul _).symm⟩
theorem aux_lem_19197 (F₁ : (auxDef_1654 H₁).aux_sym_122 p D c y) (F₂ : (auxDef_1654 H₂).aux_sym_122 p D c' y) : (auxDef_1654 (H₁.add H₂)).aux_sym_122 p D (c + c') y := by
  intro f hf hp
  rw [aux_eq_lem_11322 _ hf]
  have hφ : AuxNs3632 fun q : ℝ × ℝ => f (q.1 + q.2) := hf.comp (measurable_fst.add measurable_snd)
  have p₁ : ∀ b, AuxStruct325 p D fun a => f (a + b) := fun b a => by
    simp only
    rw [add_right_comm, hp]
  have p₂ : ∀ a, AuxStruct325 p D fun b => f (a + b) := fun a b => by
    simp only
    rw [← add_assoc, hp]
  have h := aux_lem_26892 H₁ H₂ F₁ F₂ hφ p₁ p₂
  exact h
theorem aux_lem_31851 (hp : p ≠ 0) (F₁ : (auxDef_1654 H₁).aux_sym_122 p D c y) (F₂ : (auxDef_1654 H₂).aux_sym_122 p D c' y) (t : Kˣ) :
    aux_sym_7087 (auxDef_4375 ((auxDef_1654 (H₁.add H₂)).tor p D t) • y) (auxDef_4375 ((auxDef_1654 H₁).tor p D t * (auxDef_1654 H₂).tor p D t) • y)
      ((c + c') / (p : ℝ) ^ D) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero D (by exact_mod_cast hp)
  let ψ : ℝ × ℝ → Kˣ := fun q => t ^ (auxDef_820 p D (q.1 + q.2) - auxDef_820 p D q.1 - auxDef_820 p D q.2)
  have hψ : AuxNs3632 ψ := (AuxNs3632.aux_lem_555 ((((measurable_lem_18 p D).comp measurable_add).sub
    ((measurable_lem_18 p D).comp measurable_fst)).sub ((measurable_lem_18 p D).comp measurable_snd))).map (t ^ ·)
  have p₁ : ∀ b, AuxStruct325 p D fun a => ψ (a, b) := fun b a => by
    simp only [ψ]
    rw [add_right_comm, aux_eq_lem_2478 hq, aux_eq_lem_2478 hq, add_sub_add_right_eq_sub]
  have p₂ : ∀ a, AuxStruct325 p D fun b => ψ (a, b) := fun a b => by
    simp only [ψ]
    rw [← add_assoc, aux_eq_lem_2478 hq, aux_eq_lem_2478 hq, sub_right_comm, add_sub_add_right_eq_sub, sub_right_comm]
  have sh := fun g : Kˣ → K => aux_lem_26892 H₁ H₂ F₁ F₂ (hψ.map g) (fun b a => congrArg g (p₁ b a))
    fun a b => congrArg g (p₂ a b)
  have hψ' : AuxNs3632 fun x => ψ (h₁ x, h₂ x) := hψ.comp (H₁.aux_sym_8596.prodMk H₂.aux_sym_8596)
  have tor : AuxNs3632 fun a => (t : K) ^ auxDef_820 p D a := (aux_sym_1610 p D).map ((t : K) ^ ·)
  set T := (auxDef_1654 H₁).tor p D t * (auxDef_1654 H₂).tor p D t with hT
  obtain ⟨u, hu⟩ : ∃ u, (auxDef_1654 (H₁.add H₂)).tor p D t = T * u := ⟨_, (mul_inv_cancel_left T _).symm⟩
  have hu' : u.1 = auxDef_8324 C fun x => ψ (h₁ x, h₂ x) := by
    rw [← T.mul_right_inj, ← Units.val_mul, ← hu, hT, Units.val_mul]
    simp only [AuxNs5727.aux_eq_lem_13575]
    rw [aux_eq_lem_11322 _ tor, aux_eq_lem_11322 _ tor, aux_eq_lem_11322 _ tor, ← aux_eq_lem_7004 (tor.comp H₁.aux_sym_8596) (tor.comp H₂.aux_sym_8596),
      ← aux_eq_lem_7004 (by exact (tor.comp H₁.aux_sym_8596).map₂ (tor.comp H₂.aux_sym_8596) (· * ·)) (hψ'.map Units.val)]
    congr 1
    funext x
    simp only [ψ, Pi.mul_apply, Pi.add_apply, Function.comp_apply, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  rw [hu, map_mul, mul_smul]
  refine aux_sym_7087.smul _ (aux_iff_lem_300.2 ?_)
  rw [aux_eq_lem_8862 hψ' hu', hu']
  exact ⟨sh Units.val, sh fun s => ((s⁻¹ : Kˣ) : K)⟩
theorem aux_lem_18706 (hp : p ≠ 0) (e : ℕ) (F : (auxDef_1654 (H₁.mul ((p : ℝ) ^ e))).aux_sym_122 p D c y) :
    (auxDef_1654 H₁).aux_sym_122 p (D + e) (c * (p : ℝ) ^ e) y := by
  intro f hf hper
  have hq : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e (by exact_mod_cast hp)
  have hg : AuxNs3632 (f ∘ fun b => b / (p : ℝ) ^ e) := hf.comp (measurable_id.div_const _)
  have h := F _ hg fun b => by
    rw [Function.comp_apply, add_div, div_div, ← pow_add]
    exact hper _
  have e₁ : (f ∘ fun b => b / (p : ℝ) ^ e) ∘ (fun x => (p : ℝ) ^ e * h₁ x) = f ∘ h₁ :=
    funext fun x => congrArg f (mul_div_cancel_left₀ _ hq)
  rw [aux_eq_lem_11322 _ hg, e₁] at h
  rw [aux_eq_lem_11322 _ hf, pow_add, mul_div_mul_right _ _ hq]
  exact h
end Cell

theorem of_prime_lem_46 (p : ℕ) [Fact p.Prime] [CharP K p] {N : AuxNs5727 M} {y : M.F}
    (h : ∀ j i : ℕ, AuxNs4561 (N.aux_sym_262 fun a => auxDef_8940 K (-1) (-1) i (auxDef_820 p j a)) y y (i / (p : ℝ) ^ j)) (D : ℕ) :
    N.aux_sym_122 p D 1 y := by
  intro f hf hper
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have simp : ∀ (j : ℕ) (g : ℤ → K), AuxNs3632 (g ∘ auxDef_820 p j) := fun j g => (aux_sym_1610 p j).map g
  rw [show f = f ∘ aux_sym_27 p D from funext fun a => (hper.aux_eq_lem_7725 a).symm]
  refine of_measurable_lem_14 (S := auxDef_4098 K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (aux_mem_lem_1493 (by omega) D) ?_ ?_
    (measurable_lem_136 hp D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact simp _ g
  rintro _ ⟨k, g, hg, rfl⟩
  let S : Set (ℝ → K) := {u | ∃ i < p ^ k, u = auxDef_8940 K (-1) (-1) i ∘ auxDef_820 p (D + k)}
  refine (of_submodule_lem_28 (S := S) ?_ ?_ ?_).2
  · rintro _ ⟨i, -, rfl⟩
    exact simp _ _
  · rintro _ ⟨i, hi, rfl⟩
    refine (h (D + k) i).mono ?_
    have hi' : (i : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast hi.le
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add, mul_comm]
    gcongr
  · obtain ⟨co, aux_sym_8282⟩ := finset_sum_eq_of_prime_lem_4 p k hg
    have e : g ∘ auxDef_820 p (D + k) = ∑ i ∈ Finset.range (p ^ k), co i • auxDef_8940 K (-1) (-1) i ∘ auxDef_820 p (D + k) :=
      funext fun a => by simp [aux_sym_8282]
    rw [e]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

def AuxNs3780 (N : AuxNs5727 M) (p : ℕ) {ι : Type} (y : ℕ → ι → M.F) : Prop := ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, N.aux_sym_122 p D c (y D i)
namespace AuxNs3780
variable {N N' : AuxNs5727 M} {p : ℕ} {ι ι' : Type} {y y' : ℕ → ι → M.F}
theorem aux_lem_19617 (h : ∀ D i, N.AuxNs5301 (y D i)) : AuxNs3780 N p y :=
  ⟨0, .of_forall fun D i => .aux_lem_19617 (h D i)⟩
theorem aux_sym_191 (h : AuxNs3780 N p y) : AuxNs3780 N.aux_sym_191 p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).aux_sym_191
theorem box (h : AuxNs3780 N p y) (h' : AuxNs3780 N p y') : AuxNs3780 N p fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun _ hD i => (hD.1 i).box (hD.2 i)⟩
theorem aux_sym_947 (h : AuxNs3780 N p y) (h' : AuxNs2139 p y y') : AuxNs3780 N p y' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + 2 * c', (hc.and hc').mono fun _ hD i => (hD.1 i).aux_sym_3679 (hD.2 i)⟩
theorem aux_sym_303 (h : AuxNs3780 N p y) {u : ℕ → ι → (aux_sym_340 M)ˣ} (hu : ∀ D i, N.AuxNs4985 (u D i).1) :
    AuxNs3780 N p fun D i => auxDef_4375 (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).aux_sym_303 (hu D i)
theorem comp (h : AuxNs3780 N p y) (f : ℕ → ι' → ι) : AuxNs3780 N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem aux_lem_31278 {J : Type} [Finite J] (f : ι → J) (h : ∀ j, AuxNs3780 N p fun D (i : {i // f i = j}) => y D i) :
    AuxNs3780 N p y := by
  choose c hc using h
  obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
  exact ⟨b, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono (hb ⟨_, rfl⟩)⟩
end AuxNs3780

end aux_sym_4249.AuxNs4096
