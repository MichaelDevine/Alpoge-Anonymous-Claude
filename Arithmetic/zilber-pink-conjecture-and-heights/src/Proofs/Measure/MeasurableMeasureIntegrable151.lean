module

public import Proofs.Measure.MeasurableMeasureIntegral111
public import Proofs.Measure.MeasurableMeasureIntegrable117
public import Proofs.Measure.MeasurableMeasureIntegrableLe51
import Proofs.Measure.MeasureFilterEnnrealEq10
import Proofs.Matrix.MatrixSubmoduleRingHom6

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Eqv
export _root_.aux_sym_4249.aux_sym_1256.Eqv (aux_sym_35)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Eqv
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (aux_lem_22646 aux_eq_lem_2021)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_34 (aux_lem_32935 aux_sym_90)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs3846
export _root_.aux_sym_4249.aux_sym_1256.AuxNs3846 (aux_sym_181 smul)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs3846
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Indep
export _root_.aux_sym_4249.aux_sym_1256.Indep (aux_lem_17258 mono)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Indep
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (AuxNs1285 aux_eq_zero_lem_338 aux_lem_30302 eq_of_finset_lem_52 aux_sym_294 aux_le_lem_4315)
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_11065 aux_eq_lem_12151 aux_iff_lem_1763)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6342
export _root_.aux_sym_4249.aux_sym_1256.AuxNs6342 (aux_sym_75)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6342
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2909 (H aux_decl_574)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

section AuxNs2909

variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → Γ}

theorem AuxNs2909.aux_sym_62 (hE : AuxNs2909 fun ω α => E α ω) (α : σ) : AuxNs2909 (E α) := (aux_iff_lem_1763.mp hE).1 α

theorem AuxNs2909.aux_sym_89 [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : AuxNs2909 fun ω α => E α ω)
    {i : τ → σ} (hi : Function.Injective i) : AuxNs2909 fun ω t => E (i t) ω := by
  let f : (σ → Γ) →+ (τ → Γ) :=
    { toFun := fun x t => x (i t), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact AuxNs2909.comp hE (aux_lem_30302 f fun y =>
    ⟨Function.extend i y 0, funext fun t => hi.extend_apply y 0 t⟩)

theorem AuxNs2909.aux_lem_20109 (hE : AuxNs2909 fun ω α => E α ω) {a : σ} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  Indep.mono (aux_sym_3104.mp (aux_sym_1069.aux_lem_17925 hE (Equiv.funSplitAt a Γ) :
      AuxNs2909 (aux_sym_352 (E a) fun ω (b : {b // b ≠ a}) => E b ω))).2.2 (fun _ _ hω => hω)
    fun _ _ hω => funext fun t => congrFun hω ⟨i t, hi t⟩

theorem zmod_exists_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → aux_sym_1797 → ZMod p, AuxNs2909 fun ω α => E α ω :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ⟨_, aux_lem_25377 (Fact.out : p.Prime).two_le
    ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem AuxNs2909.aux_lem_28708 {E' : σ → aux_sym_1797 → Γ} (hE : AuxNs2909 fun ω α => E α ω)
    (h_step_42058 : AuxNs2909 fun ω α => E' α ω) : ∃ g : auxDef_4947, ∀ α, aux_sym_1256.aux_decl_574 g (E α) = E' α :=
  (conj' hE.1 h_step_42058.1 (aux_sym_1069.aux_lem_22646 hE h_step_42058)).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α

end AuxNs2909

theorem sum_mem_of_measurable_measure_lem {L : Type} [aux_sym_7861 L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {Φ : aux_sym_6440.Flat L ν} {σ : Type} (s : Finset σ) {X : σ → Ω → ℝ} {x : σ → aux_sym_6440 L}
    (h : ∀ α, Φ.Rep (X α) (x α)) : Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (aux_sym_4518 s x) := by
  have key : ∀ l : List σ, Φ.Rep (fun ω => (l.map fun α => X α ω).sum)
      (List.foldr (fun u v => aux_sym_10020.box u v) 0 (l.map x)) := fun l => by
    induction l with
    | nil => simpa using aux_sym_6440.Flat.aux_sym_256 Φ
    | cons a l ih => simpa using Φ.add (h a) ih
  simpa [aux_sym_4518, Finset.sum_toList] using key s.toList

section h_step_32092

variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
  (hφ : ∀ S : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit S) = aux_sym_3844.aux_sym_6360 S)

theorem eq_of_finset_lem_145 {σ : Type} (s : Finset σ) (x : σ → M.F) :
    aux_sym_3844.aux_decl_926 φ hφ (aux_sym_4518 s x) = aux_sym_4518 s fun α => aux_sym_3844.aux_decl_926 φ hφ (x α) := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => exact aux_sym_3844.aux_eq_zero_lem_1355 φ hφ
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, aux_sym_3844.aux_sym_1736, ih]

theorem aux_eq_lem_3425 (x : M.F) : (aux_sym_3844.aux_decl_926 φ hφ x).aux_decl_3 = x.aux_decl_3 := aux_sym_3844.aux_eq_lem_3425 φ hφ x

theorem aux_eq_lem_5439 (x y : M.F) (a : ℝ) :
    aux_sym_6440.integralDef_10 (aux_sym_3844.aux_decl_926 φ hφ x) (aux_sym_3844.aux_decl_926 φ hφ y) a = aux_sym_6440.integralDef_10 x y a := by
  unfold aux_sym_6440.integralDef_10 aux_sym_3844.aux_decl_926
  rw [aux_sym_6440.aux_eq_lem_8766 _ _ _ φ.aux_eq_lem_2067]

theorem aux_lem_19762 {J : Type} {x x' : J → M.F} (h : aux_sym_6440.AuxNs3561 x x') :
    aux_sym_6440.AuxNs3561 (fun j => aux_sym_3844.aux_decl_926 φ hφ (x j)) fun j => aux_sym_3844.aux_decl_926 φ hφ (x' j) :=
  ⟨fun j => aux_sym_3844.aux_lem_8935 φ hφ (h.aux_sym_2786 j), fun i j =>
    ⟨aux_sym_3844.aux_lem_13510 φ hφ (h.aux_sym_2786 i) (h.aux_sym_10934 i j).1,
      aux_sym_3844.aux_lem_13510 φ hφ (h.aux_sym_2786 i) (h.aux_sym_10934 i j).2⟩⟩

end h_step_32092

section Model

variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ : Type}

theorem aux_eq_lem_10591 (g : auxDef_4947) (x y : W.M.F) (a : ℝ) :
    aux_sym_6440.integralDef_10 (g • x) (g • y) a = aux_sym_6440.integralDef_10 x y a :=
  aux_eq_lem_5439 (W.act.hom g) (W.fld_1840 g Unit) x y a

theorem aux_sym_34.aux_lem_17754 {Z : aux_sym_1797 → Γ} {y z : W.M.F} (hy : aux_sym_34 Z y) (hz : aux_sym_34 Z z) (a b : ℝ) :
    aux_sym_34 Z (aux_sym_6440.aux_sym_294 (y.step a ⊓ z.step b) : W.M.F) ∧
      aux_sym_34 Z (aux_sym_6440.aux_sym_294 (y.step a ⊔ z.step b) : W.M.F) := by
  have aux_sym_5024 : ∀ {x : W.M.F}, aux_sym_34 Z x → ∀ g : ↥auxDef_4947, aux_decl_574 g Z = Z →
      ∀ c, (W.act.hom g).app Unit (x.step c) = x.step c := by
    intro x hx g hg c
    rw [← AuxStruct53.aux_sym_4406, ← AuxStruct53.aux_eq_lem_22, hx g hg]
  constructor <;> intro g hg <;>
  · rw [AuxStruct53.aux_eq_lem_22]
    unfold AuxStruct53.aux_sym_192 aux_sym_3844.aux_decl_926
    rw [aux_sym_6440.aux_eq_lem_1166]
    simp only [OrderHom.coe_mk, AuxStruct26.Hom.aux_eq_lem_2067, AuxStruct26.Hom.aux_sym_1511, aux_sym_5024 hy g hg, aux_sym_5024 hz g hg]

theorem aux_eq_lem_8116 [W.IsDense] {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h : Indep E Z) {y : W.M.F}
    (hy : aux_sym_34 Z y) (a b : ℝ) :
    val ((aux_sym_9505 W E).step a ⊓ y.step b) = val ((aux_sym_9505 W E).step a) * val (y.step b) := by
  obtain ⟨B, hon, hoff⟩ := Indep.aux_lem_17258 h
  have h_step_5323 : AuxNs1285 W B.I (B.g⁻¹ • y) := aux_sym_34.aux_sym_90 hy hoff
  have hY : aux_sym_384.aux_sym_7508 (Setoid.ker (aux_decl_574 B.g⁻¹ E)) B.I := by
    unfold aux_sym_384.aux_sym_7508
    rw [← aux_sym_384.aux_iff_lem_1183 (B.g : Equiv.Perm aux_sym_1797), ← aux_eq_lem_11065, aux_sym_1069.aux_eq_lem_2021]
    exact hon
  have hF : B.g⁻¹ • aux_sym_9505 W E = aux_sym_9505 W (aux_decl_574 B.g⁻¹ E) := aux_sym_7913 B.g⁻¹ h.1
  have aux_sym_5024 : ∀ (x : W.M.F) (c : ℝ),
      (W.act.hom B.g⁻¹).app Unit (x.step c) = (B.g⁻¹ • x).step c := fun _ _ => rfl
  have hU : (aux_sym_9505 W (aux_decl_574 B.g⁻¹ E)).step a ∈ finsetDef_67 aux_sym_1917.AuxNs392 W.F B.I :=
    ⟨aux_sym_1917.F (Setoid.ker (aux_decl_574 B.g⁻¹ E)), a, ⟨B.I, aux_sym_1917.aux_lem_28911 hY⟩, aux_sym_1917.aux_lem_28911 hY, rfl⟩
  have key := aux_sym_294 hU (ι := Unit) (h_step_5323 b)
  rw [AuxStruct26.Sub.aux_eq_lem_16223] at key
  calc val ((aux_sym_9505 W E).step a ⊓ y.step b)
      = aux_sym_3844.aux_sym_6360 ((B.g⁻¹ • y).step b ⊓ (aux_sym_9505 W (aux_decl_574 B.g⁻¹ E)).step a) := by
        rw [← hF, inf_comm, ← aux_sym_5024, ← aux_sym_5024, ← AuxStruct26.Hom.aux_eq_lem_2067, W.fld_1840]
        rfl
    _ = val ((aux_sym_9505 W E).step a) * val (y.step b) := by
        rw [key, ← hF, ← aux_sym_5024, ← aux_sym_5024, W.fld_1840, W.fld_1840]
        exact mul_comm _ _

end Model

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (D : AuxNs413 W)

namespace AuxNs413

variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod p} {e : aux_sym_1797 → ZMod p}
  {γ γ' : ℝ → ℝ≥0}

theorem aux_lem_29987 : IsFiniteMeasure D.m := (AuxNs413.log_eq_zero_lem_7 D).1

theorem aux_eq_zero_lem_292 : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := (AuxNs413.log_eq_zero_lem_7 D).2.1

theorem aux_eq_lem_14416 (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') (he : AuxNs2909 e)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) : D.aux_sym_2265 γ e = D.aux_sym_2265 γ' e := by
  refine AuxNs413.congr D hγ hγ' he ?_
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (fun μ hμ hmem => hμ (h μ hmem)) (AuxNs413.log_eq_zero_lem_7 D).2.1

theorem aux_eq_lem_16186 (hγ : aux_sym_5666 p γ) (he : AuxNs2909 e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.aux_sym_2265 (γ ∘ aux_sym_7321 p √q) e = D.aux_sym_2265 γ e := by
  have aux_sym_5102 : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  rw [aux_sym_5102]
  have hpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  exact D.aux_eq_lem_14416 (aux_sym_5666.aux_sym_7321 hγ hpos) hγ he fun μ hμ => by
    simp only [Function.comp_apply, aux_eq_lem_10639 n hμ]

theorem aux_sym_4449 (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') (he : AuxNs2909 e) :
    dist (D.aux_sym_2265 γ e) (D.aux_sym_2265 γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have hm := AuxNs413.log_eq_zero_lem_7 D
  have : IsFiniteMeasure D.m := hm.1
  have aux_sym_7635 := AuxNs6342.aux_sym_75 hm.2.1 hγ hγ
  have aux_sym_4725 := AuxNs6342.aux_sym_75 hm.2.1 hγ' hγ'
  have aux_sym_5959 := AuxNs6342.aux_sym_75 hm.2.1 hγ hγ'
  rw [aux_sym_10020.dist_lem, ← aux_sym_10020.aux_sym_2604, ← aux_sym_10020.aux_sym_2604, AuxNs413.aux_sym_4277 D hγ hγ he,
    AuxNs413.aux_sym_4277 D hγ' hγ' he, AuxNs413.aux_sym_4277 D hγ hγ' he, ← integral_add aux_sym_7635 aux_sym_4725,
    ← integral_const_mul, ← integral_sub]
  · congr 1; funext μ; ring
  · exact aux_sym_7635.add aux_sym_4725
  · exact aux_sym_5959.const_mul 2

def aux_sym_2836 (γ : σ → ℝ → ℝ≥0) (E : σ → aux_sym_1797 → ZMod p) : W.M.F :=
  aux_sym_4518 Finset.univ fun α => D.aux_sym_2265 (γ α) (E α)

omit [W.IsDense] in
theorem aux_sym_9578 (hγ : aux_sym_5666 p γ) (hE : AuxNs2909 fun ω α => E α ω) (α : σ) :
    aux_sym_34 (fun ω α => E α ω) (D.aux_sym_2265 γ (E α)) :=
  aux_sym_34.mono (Eqv.aux_sym_35 (D.eqv γ hγ) (AuxNs2909.aux_sym_62 hE α)) fun _ _ hω => congrFun hω α

omit [W.IsDense] in
theorem of_nnreal_lem_146 {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, aux_sym_5666 p (γ α)) (hE : AuxNs2909 fun ω α => E α ω) :
    aux_sym_34 (fun ω α => E α ω) (D.aux_sym_2836 γ E) := fun g hg => by
  unfold AuxNs413.aux_sym_2836; rw [eq_of_finset_lem_52]
  exact congrArg _ (funext fun α => D.aux_sym_9578 (hγ α) hE α g hg)

omit [W.IsDense] in
theorem eq_of_nnreal_lem_543 (g : auxDef_4947) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, aux_sym_5666 p (γ α))
    (hE : AuxNs2909 fun ω α => E α ω) : g • D.aux_sym_2836 γ E = D.aux_sym_2836 γ fun α => aux_decl_574 g (E α) := by
  unfold AuxNs413.aux_sym_2836; rw [eq_of_finset_lem_52]
  exact congrArg _ (funext fun α => D.eqv (γ α) (hγ α) g (E α) (AuxNs2909.aux_sym_62 hE α))

theorem aux_eq_zero_lem_2042 (hγ : aux_sym_5666 p γ) (hE : AuxNs2909 fun ω α => E α ω) {a : σ} {τ : Type} {i : τ → σ}
    (hi : ∀ t, i t ≠ a) {y : W.M.F} (hy : aux_sym_34 (fun ω t => E (i t) ω) y) :
    aux_sym_6129 (D.aux_sym_2265 γ (E a)) y = 0 :=
  aux_eq_zero_lem_338 (AuxNs2909.aux_lem_20109 hE hi) ((AuxNs413.aux_sym_2841 D hγ).aux_sym_3123 _ (AuxNs2909.aux_sym_62 hE a))
    (Eqv.aux_sym_35 (D.eqv γ hγ) (AuxNs2909.aux_sym_62 hE a)) hy

theorem aux_lem_3230 (hE : AuxNs2909 fun ω α => E α ω) {J : Type} [Fintype J] (a : J → σ)
    (γ : J → ℝ → ℝ≥0) (hγ : ∀ j, aux_sym_5666 p (γ j)) :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : aux_sym_6440.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.aux_sym_2265 (γ j) (E (a j))) := by
  obtain ⟨E', h_step_42058⟩ := zmod_exists_of_prime_lem_2 p ((α : σ) × Fin ((fun _ : σ => 1) α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ :=
    AuxNs413.aux_decl_196 D (fun _ => 1) (fun _ => Nat.one_pos) hE h_step_42058
  have hc' : aux_sym_6440.AuxNs3561 (fun j => x (a j, ⟨γ j, hγ j⟩)) fun j => x' (a j, ⟨γ j, hγ j⟩) :=
    ⟨fun _ => hc.aux_sym_2786 _, fun _ _ => hc.aux_sym_10934 _ _⟩
  obtain ⟨ν, hν, Φ, hΦ⟩ := aux_sym_6440.AuxNs3561.aux_lem_3230 (aux_lem_19762 φ hφ hc')
  exact ⟨ν, hν, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ hΦ j⟩

private theorem le_of_zmod_nnreal_lem_21 {γ : ℝ → ℝ≥0} {e : aux_sym_1797 → ZMod p} (hγ : aux_sym_5666 p γ) (he : AuxNs2909 e)
    {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) {u : W.M.F} (hu : aux_sym_34 Z u) : 0 ≤ aux_sym_6129 (D.aux_sym_2265 γ e) u :=
  aux_le_lem_4315 (AuxNs413.aux_sym_2841 D hγ) (AuxNs413.le D hγ hγ fun _ _ => le_rfl) he
    (aux_sym_34.aux_lem_32935 hu aux_sym_5944)

omit [W.IsDense] in
private theorem aux_lem_21282 {Δ : Type} {Z : aux_sym_1797 → Δ} {y : W.M.F} (hy : aux_sym_34 Z y) (a : ℝ) :
    aux_sym_34 Z (aux_sym_6440.aux_sym_294 (y.step a) : W.M.F) := by
  simpa using (aux_sym_34.aux_lem_17754 hy hy a a).1

private theorem eq_zero_of_zmod_nnreal_lem_8 {γ : ℝ → ℝ≥0} {e : aux_sym_1797 → ZMod p} (hγ : aux_sym_5666 p γ)
    (he : AuxNs2909 e) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) {y : W.M.F} (hy : aux_sym_34 Z y)
    (h0 : aux_sym_6129 (D.aux_sym_2265 γ e) y = 0) (a : ℝ) : aux_sym_6129 (aux_sym_6440.aux_sym_294 (y.step a) : W.M.F) (D.aux_sym_2265 γ e) = 0 :=
  aux_sym_6440.aux_eq_zero_lem_2171 (AuxNs3846.aux_sym_181 ((AuxNs413.aux_sym_2841 D hγ).aux_sym_3123 e he))
    (fun b => by rw [aux_sym_10020.aux_sym_876]; exact le_of_zmod_nnreal_lem_21 D hγ he aux_sym_5944 (aux_lem_21282 hy b))
    (by rw [aux_sym_10020.aux_sym_876]; exact h0) a

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : aux_sym_6440.Flat (W.M.Sub Unit) ν}

theorem integral_eq_zero_of_measurable_integrable_lem (hγ : aux_sym_5666 p γ) (he : AuxNs2909 e) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z)
    {y z : W.M.F} (aux_sym_10730 : aux_sym_34 Z y) (aux_sym_403 : aux_sym_34 Z z) (h_step_55211 : aux_sym_6129 (D.aux_sym_2265 γ e) y = 0)
    (aux_sym_5163 : aux_sym_6129 (D.aux_sym_2265 γ e) z = 0) {f g h : Ω → ℝ} (aux_sym_10513 : Φ.Rep f (D.aux_sym_2265 γ e)) (ry : Φ.Rep g y)
    (aux_sym_8374 : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hfix := aux_sym_34.aux_lem_17754 aux_sym_10730 aux_sym_403
  exact aux_sym_6440.Flat.integral_eq_zero_of_measurable_integrable_lem aux_sym_10513 ry aux_sym_8374
    (fun a b => by rw [aux_sym_10020.aux_sym_876]; exact le_of_zmod_nnreal_lem_21 D hγ he aux_sym_5944 (hfix a b).1)
    (fun a b => by rw [aux_sym_10020.aux_sym_876]; exact le_of_zmod_nnreal_lem_21 D hγ he aux_sym_5944 (hfix a b).2)
    (eq_zero_of_zmod_nnreal_lem_8 D hγ he aux_sym_5944 aux_sym_10730 h_step_55211) (eq_zero_of_zmod_nnreal_lem_8 D hγ he aux_sym_5944 aux_sym_403 aux_sym_5163) hF int

theorem aux_eq_lem_1916 (hγ : aux_sym_5666 p γ) (he : AuxNs2909 e) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z)
    {y z : W.M.F} (aux_sym_10730 : aux_sym_34 Z y) (aux_sym_403 : aux_sym_34 Z z) (h_step_55211 : aux_sym_6129 (D.aux_sym_2265 γ e) y = 0)
    (aux_sym_5163 : aux_sym_6129 (D.aux_sym_2265 γ e) z = 0) {f g h : Ω → ℝ} (aux_sym_10513 : Φ.Rep f (D.aux_sym_2265 γ e)) (ry : Φ.Rep g y)
    (aux_sym_8374 : Φ.Rep h z) (a : ℝ) :
    aux_sym_6440.integralDef_10 (D.aux_sym_2265 γ e ⊞₂ y) z a = aux_sym_6440.integralDef_10 (D.aux_sym_2265 γ e) z a + aux_sym_6440.integralDef_10 y z a := by
  refine aux_sym_6440.Flat.aux_eq_lem_1916 aux_sym_10513 ry aux_sym_8374 a ?_
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.aux_sym_8596 aux_sym_8374 measurableSet_Ici
  have h_step_55675 : (h ⁻¹' Set.Ici a).indicator (fun ω => f ω * g ω) =
      fun ω => f ω * (if a ≤ h ω then g ω else 0) := by
    funext ω; by_cases hω : a ≤ h ω <;> simp [hω]
  rw [← integral_indicator hA, h_step_55675]
  exact D.integral_eq_zero_of_measurable_integrable_lem hγ he aux_sym_5944 aux_sym_10730 aux_sym_403 h_step_55211 aux_sym_5163 aux_sym_10513 ry aux_sym_8374
    (F := fun q => if a ≤ q.2 then q.1 else 0)
    (Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_fst
      measurable_const) (h_step_55675 ▸ ((Φ.memLp aux_sym_10513).integrable_mul (Φ.memLp ry)).indicator hA)

theorem integrable_lem_59 (hγ : aux_sym_5666 p γ) (he : AuxNs2909 e) (n : ℕ) :
    Integrable (fun t => |t| ^ n) (D.aux_sym_2265 γ e).aux_decl_3 := by
  obtain ⟨ρ, hle⟩ := hγ.aux_lem_57
  have hγ' : aux_sym_5666 p (fun μ => ρ - γ μ) := (aux_sym_5666.const ρ).aux_sym_60 hγ.1
  have aux_sym_3753 : aux_sym_5666 p (1 : ℝ → NNReal) := aux_sym_5666.const 1
  have aux_sym_903 : aux_sym_10020.box (D.aux_sym_2265 γ e) (D.aux_sym_2265 (fun μ => ρ - γ μ) e) = ρ • aux_sym_9505 W e := by
    rw [← AuxNs413.add D hγ hγ' he,
      D.aux_eq_lem_14416 (hγ.add hγ') (aux_sym_3753.smul ρ) he
        (fun μ hμ => by simp [add_tsub_cancel_of_le (hle μ hμ)]),
      AuxNs413.smul D aux_sym_3753 he, D.one e he]
  have hfix : aux_sym_34 e (D.aux_sym_2265 γ e) := fun g hg => by rw [D.eqv γ hγ g e he, hg]
  have aux_sym_8282 := aux_sym_6440.integral_le_lem_15 (x := D.aux_sym_2265 γ e) (y := D.aux_sym_2265 (fun μ => ρ - γ μ) e)
    (fun a => by rw [aux_sym_10020.aux_sym_876]; exact le_of_zmod_nnreal_lem_21 D hγ' he he.1 (aux_lem_21282 hfix a))
  rw [aux_sym_903] at aux_sym_8282
  have h_step_25479 := aux_eq_lem_12151 (W := W) he.1
  have h_step_42243 : aux_sym_4249.aux_sym_127 (W.M.Sub Unit) = 1 := by rw [← aux_sym_6440.aux_eq_lem_8542 (aux_sym_9505 W e), h_step_25479]; simp
  have h_step_16837 : ∀ x : W.M.F, IsProbabilityMeasure x.aux_decl_3 := fun x =>
    isProbabilityMeasure_iff_real.2 (by rw [aux_sym_6440.aux_eq_lem_8542, h_step_42243])
  have h_step_47938 : ∀ x : W.M.F, AuxNs3846 x → ∫ t, t ∂x.aux_decl_3 = 0 := fun x hx => AuxNs3846.aux_sym_181 hx
  refine integrable_of_integral_exp_lem (μ := (D.aux_sym_2265 γ e).aux_decl_3) (μ' := (ρ • aux_sym_9505 W e).aux_decl_3) ?_ ?_ ?_
    aux_sym_8282 n
  · exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).2
      (aux_sym_6440.integrable_lem_87 _ _)
  · intro s
    rw [aux_sym_6440.eq_of_nnreal_lem_522, h_step_25479, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def, mul_assoc] using
      ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := (H e).toNNReal) (s * ρ)
  · rw [h_step_47938 _ ((AuxNs413.aux_sym_2841 D hγ).aux_sym_3123 e he), h_step_47938 _ (AuxNs3846.smul (aux_lem_13361 he.1) ρ)]

omit [IsFiniteMeasure ν] in
theorem aux_lem_13031 (hγ : aux_sym_5666 p γ) (he : AuxNs2909 e) {f : Ω → ℝ} (aux_sym_10513 : Φ.Rep f (D.aux_sym_2265 γ e)) :
    AuxNs6731 ν f :=
  ⟨Φ.aux_sym_8596 aux_sym_10513, fun n => (aux_sym_6440.Flat.integrable_lem_68 aux_sym_10513 (F := fun t => |t| ^ n)
    (by fun_prop)).1 (D.integrable_lem_59 hγ he n)⟩

end AuxNs413

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
