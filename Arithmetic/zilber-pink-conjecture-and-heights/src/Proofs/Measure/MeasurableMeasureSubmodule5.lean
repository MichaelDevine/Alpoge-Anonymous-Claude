module

public import Proofs.Measure.MeasurableMeasureAlgHomDefs2
public import Proofs.Measure.MeasurePolyMatrixDefs8
import Proofs.Measure.MeasurableMeasurePrimeEq7

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256 AuxNs2534
variable {K : Type} [Field K] {M M' : aux_sym_3844.{0} K} {X : Type} [MeasurableSpace X]

def AuxStruct325 {β : Type} (p D : ℕ) (f : ℝ → β) : Prop := ∀ a, f (a + 1 / (p : ℝ) ^ D) = f a

def AuxNs5727.aux_sym_122 (N : AuxNs5727 M) (p D : ℕ) (c : ℝ) (y : M.F) : Prop :=
  ∀ f : ℝ → K, AuxNs3632 f → AuxStruct325 p D f → AuxNs4561 (N.aux_sym_262 f) y y (c / (p : ℝ) ^ D)

namespace AuxNs5727.aux_sym_122
variable {N N' : AuxNs5727 M} {p D : ℕ} {c c' : ℝ} {y y' : M.F}
theorem aux_lem_19617 (h : N.AuxNs5301 y) : N.aux_sym_122 p D 0 y := fun f _ _ =>
    by simpa using AuxNs4561.aux_lem_16479 fun a => AuxNs5727.aux_lem_17870 (n := N) (h a) f
theorem mono (h : N.aux_sym_122 p D c y) (hc : c ≤ c') : N.aux_sym_122 p D c' y := fun f hf hp => (h f hf hp).mono
    (div_le_div_of_nonneg_right hc (by positivity))
theorem aux_sym_191 (h : N.aux_sym_122 p D c y) : N.aux_sym_191.aux_sym_122 p D c y := fun f hf hp => by
  rw [AuxNs5727.aux_eq_lem_16496]
  exact h _ (hf.comp measurable_neg) fun a => by simpa using (hp (-(a + 1 / (p : ℝ) ^ D))).symm
theorem box (h : N.aux_sym_122 p D c y) (h' : N.aux_sym_122 p D c' y') : N.aux_sym_122 p D (c + c') (y ⊞₂ y') :=
  fun f hf hp => add_div c c' _ ▸ (h f hf hp).box (h' f hf hp)
theorem aux_sym_3679 (h : N.aux_sym_122 p D c y) (h' : aux_sym_7087 y y' (c' / (p : ℝ) ^ D)) : N.aux_sym_122 p D (c + 2 * c') y' :=
  fun f hf hp => by
  convert ((h f hf hp).aux_lem_13709 h').aux_lem_15215 h'.symm using 1
  ring
theorem aux_sym_303 (h : N.aux_sym_122 p D c y) {u : (aux_sym_340 M)ˣ} (hu : N.AuxNs4985 u.1) : N.aux_sym_122 p D c (auxDef_4375 u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
theorem aux_iff_lem_23 {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) : (N.map h).aux_sym_122 p D c (aux_sym_2222 h y) ↔
    N.aux_sym_122 p D c y := by simp only [AuxNs5727.aux_sym_122, ← AuxNs5727.aux_eq_lem_3593, aux_iff_lem_553]
theorem aux_lem_114 (hy : N'.AuxNs5301 y) (h₁ : N'.AuxNs5301 N.up) (h₂ : N'.AuxNs5301 N.aux_sym_9054) 
    (h : N.aux_sym_122 p D c (y ⊞₂ N'.up)) : N.aux_sym_122 p D c y := fun f hf hp =>
  (h f hf hp).aux_lem_114 N'.aux_sym_2786 hy hy (AuxNs5727.aux_iff_lem_554.1 (AuxNs5727.aux_lem_32259 (n := N') (m := N) h₁ h₂ f)).2
end AuxNs5727.aux_sym_122

section Cell
variable {C : AuxNs3234 X (M.Sub Unit)} {h₁ h₂ : X → ℝ} (H₁ : AuxNs3779 C h₁) (H₂ : AuxNs3779 C h₂) {p D : ℕ}
    {c c' : ℝ} {y : M.F}
include H₁ H₂ in
theorem AuxNs3779.add : AuxNs3779 C (h₁ + h₂) := ⟨H₁.aux_sym_8596.add H₂.aux_sym_8596, H₁.mem.add H₂.mem⟩
include H₁ in
theorem AuxNs3779.mul (a : ℝ) : AuxNs3779 C fun x => a * h₁ x := ⟨H₁.aux_sym_8596.const_mul a, H₁.mem.const_mul a⟩
theorem aux_lem_26892 (F₁ : (auxDef_1654 H₁).aux_sym_122 p D c y) (F₂ : (auxDef_1654 H₂).aux_sym_122 p D c' y) 
    {φ : ℝ × ℝ → K} (hφ : AuxNs3632 φ) (p₁ : ∀ b, AuxStruct325 p D fun a => φ (a, b))
    (p₂ : ∀ a, AuxStruct325 p D fun b => φ (a, b)) :
    AuxNs4561 (auxDef_8324 C fun x => φ (h₁ x, h₂ x)) y y ((c + c') / (p : ℝ) ^ D) := by
  have one : AuxNs3632 (1 : ℝ → K) ∧ AuxStruct325 p D (1 : ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have aux_sym_4713 : ∀ T : Set ℝ, MeasurableSet T → AuxNs3632 (T.indicator (1 : ℝ → K) ∘ aux_sym_27 p D) ∧ AuxStruct325 p D
      (T.indicator (1 : ℝ → K) ∘ aux_sym_27 p D) :=
    fun T hT => ⟨(AuxNs3632.aux_decl_155 hT).comp (measurable_lem_111 p D), (aux_lem_10311 p D).comp _⟩
  rw [show (fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (aux_sym_27 p D (h₁ x), aux_sym_27 p D (h₂ x)) from
    funext fun x => (aux_eq_lem_1086 (f := fun b => φ (h₁ x, b)) (p₂ _) _).symm.trans
      (aux_eq_lem_1086 (f := fun a => φ (a, aux_sym_27 p D (h₂ x))) (p₁ _) _).symm]
  refine of_measurable_lem_14
    (S := {F | ∃ f g : ℝ → K, AuxNs3632 f ∧ AuxStruct325 p D f ∧ AuxNs3632 g ∧ AuxStruct325 p D g ∧ F = f ∘ h₁ * g ∘ h₂})
    ⟨1, 1, one.1, one.2, one.1, one.2, funext fun _ => by simp⟩ ?_ ?_ ?_
    (Measurable.prodMk (measurable_of_indicator_lem fun T hT =>
        ⟨T.indicator 1 ∘ aux_sym_27 p D, 1, (aux_sym_4713 T hT).1, (aux_sym_4713 T hT).2, one.1, one.2, funext fun x =>
          (Set.indicator_comp_right (g := 1) fun x => aux_sym_27 p D (h₁ x)).trans (mul_one _).symm⟩)
      (measurable_of_indicator_lem fun T hT =>
        ⟨1, T.indicator 1 ∘ aux_sym_27 p D, one.1, one.2, (aux_sym_4713 T hT).1, (aux_sym_4713 T hT).2, funext fun x =>
          (Set.indicator_comp_right (g := 1) fun x => aux_sym_27 p D (h₂ x)).trans (one_mul _).symm⟩)) hφ
  · rintro _ ⟨f, g, hf, pf, hg, aux_sym_6909, rfl⟩ _ ⟨f', g', hf', pf', hg', h_step_48701, rfl⟩
    exact ⟨f * f', g * g', hf.map₂ hf' (· * ·), fun a => congr_arg₂ (· * ·) (pf a) (pf' a),
      hg.map₂ hg' (· * ·), fun a => congr_arg₂ (· * ·) (aux_sym_6909 a) (h_step_48701 a),
      funext fun _ => mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, -, hg, -, rfl⟩
    exact (hf.comp H₁.aux_sym_8596).map₂ (hg.comp H₂.aux_sym_8596) (· * ·)
  · rintro _ ⟨f, g, hf, pf, hg, aux_sym_6909, rfl⟩
    rw [aux_eq_lem_7004 (hf.comp H₁.aux_sym_8596) (hg.comp H₂.aux_sym_8596), ← aux_eq_lem_11322 H₁ hf, ← aux_eq_lem_11322 H₂ hg, add_div]
    exact (F₁ f hf pf).mul (F₂ g hg aux_sym_6909)
theorem aux_lem_19197 (F₁ : (auxDef_1654 H₁).aux_sym_122 p D c y) (F₂ : (auxDef_1654 H₂).aux_sym_122 p D c' y) :
    (auxDef_1654 (H₁.add H₂)).aux_sym_122 p D (c + c') y := fun f hf hp => by
  rw [aux_eq_lem_11322 _ hf]
  exact aux_lem_26892 H₁ H₂ F₁ F₂ (φ := fun q => f (q.1 + q.2))
    (hf.comp (measurable_fst.add measurable_snd))
    (fun b a => by simpa only [add_right_comm] using hp (a + b))
    fun a b => by simpa only [← add_assoc] using hp (a + b)
theorem aux_lem_31851 (hp : p ≠ 0) (F₁ : (auxDef_1654 H₁).aux_sym_122 p D c y) (F₂ : (auxDef_1654 H₂).aux_sym_122 p D c' y)
    (t : Kˣ) :
    aux_sym_7087 (auxDef_4375 ((auxDef_1654 (H₁.add H₂)).tor p D t) • y)
      (auxDef_4375 ((auxDef_1654 H₁).tor p D t * (auxDef_1654 H₂).tor p D t) • y) ((c + c') / (p : ℝ) ^ D) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  let e : ℝ × ℝ → ℤ := fun q => auxDef_820 p D (q.1 + q.2) - auxDef_820 p D q.1 - auxDef_820 p D q.2
  have aux_sym_3644 : AuxNs3632 e := (((aux_sym_1610 p D).comp (measurable_fst.add measurable_snd)).map₂
    ((aux_sym_1610 p D).comp measurable_fst) (· - ·)).map₂
    ((aux_sym_1610 p D).comp measurable_snd) (· - ·)
  have bi : ∀ g : ℤ → K, AuxNs4561 (auxDef_8324 C fun x => g (e (h₁ x, h₂ x))) y y ((c + c') / (p : ℝ) ^ D) :=
    fun g => aux_lem_26892 H₁ H₂ F₁ F₂ (φ := fun q => g (e q)) (aux_sym_3644.map g)
      (fun b a => congrArg g (by
        simp only [e]; rw [add_right_comm, aux_eq_lem_2478 hq, aux_eq_lem_2478 hq]; ring))
      fun a b => congrArg g (by
        simp only [e]; rw [← add_assoc, aux_eq_lem_2478 hq, aux_eq_lem_2478 hq]; ring)
  let f : X → Kˣ := fun x => t ^ e (h₁ x, h₂ x)
  have hf : AuxNs3632 f := (aux_sym_3644.comp (H₁.aux_sym_8596.prodMk H₂.aux_sym_8596)).map (t ^ ·)
  have s : AuxNs3632 fun a => (t : K) ^ auxDef_820 p D a := (aux_sym_1610 p D).map _
  set T := (auxDef_1654 H₁).tor p D t * (auxDef_1654 H₂).tor p D t
  set T₀ := (auxDef_1654 (H₁.add H₂)).tor p D t
  have s2 : AuxNs3632 ((fun a => (t : K) ^ auxDef_820 p D a) ∘ h₁ * (fun a => (t : K) ^ auxDef_820 p D a) ∘ h₂) :=
    (s.comp H₁.aux_sym_8596).map₂ (s.comp H₂.aux_sym_8596) (· * ·)
  have key : T₀.1 = T.1 * auxDef_8324 C fun x => (f x : K) := by
    simp only [T, T₀, Units.val_mul, AuxNs5727.aux_eq_lem_13575, aux_eq_lem_11322 _ s]
    rw [← aux_eq_lem_7004 (s.comp H₁.aux_sym_8596) (s.comp H₂.aux_sym_8596),
      ← aux_eq_lem_7004 s2 (hf.map Units.val)]
    congr 1
    funext x
    simp only [Function.comp, Pi.mul_apply, Pi.add_apply, f, e, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  set u : (aux_sym_340 M)ˣ := T⁻¹ * T₀
  have hu : u.1 = auxDef_8324 C fun x => (f x : K) := by rw [Units.val_mul, key, Units.inv_mul_cancel_left]
  rw [show T₀ = T * u from (mul_inv_cancel_left T T₀).symm, map_mul, mul_smul]
  refine (aux_iff_lem_300.2 ⟨?_, ?_⟩).smul (auxDef_4375 T)
  · exact hu ▸ bi fun n => ((t ^ n : Kˣ) : K)
  · exact aux_eq_lem_8862 hf hu ▸ bi fun n => (((t ^ n)⁻¹ : Kˣ) : K)
theorem aux_lem_18706 (hp : p ≠ 0) (e : ℕ) (F : (auxDef_1654 (H₁.mul ((p : ℝ) ^ e))).aux_sym_122 p D c y) :
    (auxDef_1654 H₁).aux_sym_122 p (D + e) (c * (p : ℝ) ^ e) y := fun f hf hper => by
  have hq : (p : ℝ) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  have hs : AuxNs3632 fun a => f (a / (p : ℝ) ^ e) := hf.comp (measurable_id.div_const _)
  have g := F _ hs fun a => by
    show f ((a + _) / _) = _
    rw [add_div, div_div, ← pow_add]
    exact hper _
  rw [aux_eq_lem_11322 _ hs] at g
  rw [aux_eq_lem_11322 _ hf, pow_add, mul_div_mul_right _ _ hq]
  convert g using 2
  funext x
  simp [hq]
end Cell

theorem of_prime_lem_46 (p : ℕ) [Fact p.Prime] [CharP K p] {N : AuxNs5727 M} {y : M.F}
    (h : ∀ j i : ℕ, AuxNs4561 (N.aux_sym_262 fun a => auxDef_8940 K (-1) (-1) i (auxDef_820 p j a)) y y (i / (p : ℝ) ^ j))
    (D : ℕ) : N.aux_sym_122 p D 1 y := fun f hf hper => by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  rw [show f = f ∘ aux_sym_27 p D from funext fun a => (aux_eq_lem_1086 hper a).symm]
  refine of_measurable_lem_14 (S := auxDef_4098 K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (aux_mem_lem_1493 hp.ne_zero D)
    ?_ ?_ (measurable_lem_136 hp.one_lt D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact (aux_sym_1610 _ _).map g
  rintro _ ⟨k, g, hg, rfl⟩
  obtain ⟨co, aux_sym_8282⟩ := finset_sum_eq_of_prime_lem_4 p k hg
  refine (of_submodule_lem_28
    (S := {F | ∃ i < p ^ k, F = fun a => auxDef_8940 K (-1) (-1) i (auxDef_820 p (D + k) a)})
    (by rintro _ ⟨i, -, rfl⟩; exact (aux_sym_1610 _ _).map _) (by
      rintro _ ⟨i, hi, rfl⟩
      exact (h (D + k) i).mono ((div_le_div_of_nonneg_right
        (by exact_mod_cast hi.le : (i : ℝ) ≤ (p : ℝ) ^ k) (by positivity)).trans_eq
        (by rw [pow_add]; field_simp))) ?_).2
  rw [show g ∘ auxDef_820 p (D + k) = ∑ i ∈ Finset.range (p ^ k),
    co i • fun a => auxDef_8940 K (-1) (-1) i (auxDef_820 p (D + k) a) from funext fun a => by simp [aux_sym_8282]]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

def AuxNs3780 (N : AuxNs5727 M) (p : ℕ) {ι : Type} (y : ℕ → ι → M.F) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, N.aux_sym_122 p D c (y D i)
namespace AuxNs3780
variable {N N' : AuxNs5727 M} {p : ℕ} {ι ι' : Type} {y y' : ℕ → ι → M.F}
theorem aux_lem_19617 (h : ∀ D i, N.AuxNs5301 (y D i)) : AuxNs3780 N p y := ⟨0, .of_forall fun D i =>
    AuxNs5727.aux_sym_122.aux_lem_19617 (h D i)⟩
theorem aux_sym_191 (h : AuxNs3780 N p y) : AuxNs3780 N.aux_sym_191 p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).aux_sym_191
theorem box (h : AuxNs3780 N p y) (h' : AuxNs3780 N p y') : AuxNs3780 N p fun D i => y D i ⊞₂ y' D i :=
  h.elim fun c hc => h'.elim fun c' hc' =>
  ⟨c + c', (hc.and hc').mono fun D hD i => (hD.1 i).box (hD.2 i)⟩
theorem aux_sym_947 (h : AuxNs3780 N p y) (h' : AuxNs2139 p y y') : AuxNs3780 N p y' :=
  h.elim fun c hc => h'.elim fun c' hc' =>
  ⟨c + 2 * c', (hc.and hc').mono fun D hD i => (hD.1 i).aux_sym_3679 (hD.2 i)⟩
theorem aux_sym_303 (h : AuxNs3780 N p y) {u : ℕ → ι → (aux_sym_340 M)ˣ} (hu : ∀ D i, N.AuxNs4985 (u D i).1) :
    AuxNs3780 N p fun D i => auxDef_4375 (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).aux_sym_303 (hu D i)
theorem comp (h : AuxNs3780 N p y) (f : ℕ → ι' → ι) : AuxNs3780 N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem aux_lem_31278 {J : Type} [Finite J] (f : ι → J) 
    (h : ∀ j, AuxNs3780 N p fun D (i : {i // f i = j}) => y D i) : AuxNs3780 N p y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩)
    |>.mono (hC (Set.mem_range_self _))⟩
end AuxNs3780

end aux_sym_4249.AuxNs4096
