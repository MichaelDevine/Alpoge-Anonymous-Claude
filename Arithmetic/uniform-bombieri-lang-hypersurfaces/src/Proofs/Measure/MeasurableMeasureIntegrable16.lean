module

public import Proofs.Measure.MeasurableMeasureIntegralLt3
public import Proofs.Measure.MeasurableMeasureIntegrableEq10
public import Proofs.Convex.ConvexMeasurableMeasureLe
import Proofs.Measure.MeasureFilterEnnrealEq5
import Proofs.Matrix.MatrixLinearMapRingHom11

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

section AuxNs2909
variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → Γ}

theorem AuxNs2909.aux_sym_62 (hE : AuxNs2909 fun ω α => E α ω) (α : σ) : AuxNs2909 (E α) := (aux_iff_lem_1763.1 hE).1 α

theorem AuxNs2909.aux_sym_89 [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : AuxNs2909 fun ω α => E α ω) {i : τ → σ}
    (hi : Function.Injective i) : AuxNs2909 fun ω t => E (i t) ω :=
  hE.comp (aux_lem_30302 (AddMonoidHom.pi fun t => Pi.evalAddMonoidHom (fun _ => Γ) (i t)) (hi.surjective_comp_right))

theorem AuxNs2909.aux_lem_20109 (hE : AuxNs2909 fun ω α => E α ω) {a : σ} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  have split : AuxNs2909 (aux_sym_352 (E a) fun ω (j : {j // j ≠ a}) => E j ω) := hE.comp (aux_lem_18682 (Equiv.funSplitAt a Γ))
  (aux_sym_3104.1 split).2.2.mono (fun _ _ e => e) fun _ _ e => funext fun t => congrFun e ⟨i t, hi t⟩

theorem zmod_exists_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → aux_sym_1797 → ZMod p, AuxNs2909 fun ω α => E α ω :=
  ⟨_, aux_lem_25377 (Fact.out : p.Prime).two_le ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem AuxNs2909.aux_lem_28708 {E' : σ → aux_sym_1797 → Γ} (hE : AuxNs2909 fun ω α => E α ω) (h_step_42058 : AuxNs2909 fun ω α => E' α ω) :
    ∃ g : auxDef_4947, ∀ α, aux_sym_1256.aux_decl_574 g (E α) = E' α :=
  (conj' hE.1 h_step_42058.1 fun c => (hE.2 c).trans (h_step_42058.2 c).symm).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α
end AuxNs2909

theorem sum_mem_of_measurable_measure_lem {L : Type} [aux_sym_7861 L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : aux_sym_6440.Flat L ν}
    {σ : Type} (s : Finset σ) {X : σ → Ω → ℝ} {x : σ → aux_sym_6440 L} (h : ∀ α, Φ.Rep (X α) (x α)) :
    Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (aux_sym_4518 s x) := by
  simp only [← Finset.sum_map_toList, aux_sym_4518]
  induction s.toList with
  | nil => exact Φ.aux_sym_256
  | cons a l ih => exact Φ.add (h a) ih

section h_step_32092
variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
  (hφ : ∀ S : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit S) = aux_sym_3844.aux_sym_6360 S)

theorem eq_of_finset_lem_145 {σ : Type} (s : Finset σ) (x : σ → M.F) :
    aux_sym_3844.aux_decl_926 φ hφ (aux_sym_4518 s x) = aux_sym_4518 s fun α => aux_sym_3844.aux_decl_926 φ hφ (x α) := by
  simp only [aux_sym_4518]
  induction s.toList with
  | nil => exact aux_sym_3844.aux_eq_zero_lem_1355 φ hφ
  | cons a l ih => exact (aux_sym_3844.aux_sym_1736 φ hφ _ _).trans (congrArg _ ih)

theorem aux_eq_lem_3425 (x : M.F) : (aux_sym_3844.aux_decl_926 φ hφ x).aux_decl_3 = x.aux_decl_3 := aux_sym_6440.aux_eq_lem_5424 _ _ _ x

theorem aux_eq_lem_5439 (x y : M.F) (a : ℝ) : aux_sym_6440.integralDef_10 (aux_sym_3844.aux_decl_926 φ hφ x) (aux_sym_3844.aux_decl_926 φ hφ y) a = aux_sym_6440.integralDef_10 x y a :=
  congrArg (fun m : Measure (ℝ × ℝ) => ∫ q in Set.univ ×ˢ Set.Ici a, q.1 ^ 2 ∂m)
    (aux_sym_6440.aux_eq_lem_8766 _ _ _ (fun A B => φ.aux_eq_lem_2067 A B) x y)

theorem aux_lem_19762 {J : Type} {x x' : J → M.F} (h : aux_sym_6440.AuxNs3561 x x') :
    aux_sym_6440.AuxNs3561 (fun j => aux_sym_3844.aux_decl_926 φ hφ (x j)) fun j => aux_sym_3844.aux_decl_926 φ hφ (x' j) :=
  ⟨fun j => (aux_sym_3844.aux_iff_lem_1520 φ hφ).2 (h.aux_sym_2786 j), fun i j =>
    ⟨aux_sym_3844.aux_lem_13510 φ hφ (h.aux_sym_2786 i) (h.aux_sym_10934 i j).1, aux_sym_3844.aux_lem_13510 φ hφ (h.aux_sym_2786 i) (h.aux_sym_10934 i j).2⟩⟩
end h_step_32092

section Model
variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ : Type}

theorem aux_eq_lem_10591 (g : auxDef_4947) (x y : W.M.F) (a : ℝ) : aux_sym_6440.integralDef_10 (g • x) (g • y) a = aux_sym_6440.integralDef_10 x y a :=
  aux_eq_lem_5439 (W.act.hom g) (W.fld_1840 g Unit) x y a

theorem aux_sym_34.aux_lem_17754 {Z : aux_sym_1797 → Γ} {y z : W.M.F} (hy : aux_sym_34 Z y) (hz : aux_sym_34 Z z) (a b : ℝ) :
    aux_sym_34 Z (aux_sym_6440.aux_sym_294 (y.step a ⊓ z.step b) : W.M.F) ∧ aux_sym_34 Z (aux_sym_6440.aux_sym_294 (y.step a ⊔ z.step b) : W.M.F) := by
  have ind : ∀ (g : auxDef_4947) (S : W.M.Sub Unit), g • (aux_sym_6440.aux_sym_294 S : W.M.F) = aux_sym_6440.aux_sym_294 ((W.act.hom g).app Unit S) :=
    fun g S => aux_sym_6440.aux_eq_lem_1166 _ (W.fld_1840 g Unit) ((W.act.hom g).app Unit).map_top' S
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · rw [ind, AuxStruct26.Hom.aux_eq_lem_2067, ← W.aux_sym_4406, ← W.aux_sym_4406, ← W.aux_eq_lem_22, ← W.aux_eq_lem_22, hy g hg, hz g hg]
  · rw [ind, AuxStruct26.Hom.aux_sym_1511, ← W.aux_sym_4406, ← W.aux_sym_4406, ← W.aux_eq_lem_22, ← W.aux_eq_lem_22, hy g hg, hz g hg]

theorem aux_eq_lem_8116 [W.IsDense] {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h : Indep E Z) {y : W.M.F} (hy : aux_sym_34 Z y) (a b : ℝ) :
    val ((aux_sym_9505 W E).step a ⊓ y.step b) = val ((aux_sym_9505 W E).step a) * val (y.step b) := by
  obtain ⟨B, hB, hB'⟩ := h.aux_lem_17258
  have on : aux_sym_384.aux_sym_7508 (Setoid.ker (aux_decl_574 B.g⁻¹ E)) B.I := fun ω ω' e =>
    hB (x := B.g.1 ω) (y := B.g.1 ω') (by
      change aux_sym_3124 B.I (B.g.1.symm (B.g.1 ω)) (B.g.1.symm (B.g.1 ω'))
      simpa only [Equiv.symm_apply_apply] using e)
  have := aux_sym_294 (U := (B.g⁻¹ • aux_sym_9505 W E).step a)
    ⟨_, a, aux_lem_15041 (h.1.aux_decl_574 _), aux_sym_1917.aux_lem_28911 on, by rw [aux_sym_7913 _ h.1]; rfl⟩ (hy.aux_sym_90 hB' b)
  rw [AuxStruct26.Sub.aux_eq_lem_16223, W.aux_eq_lem_22, W.aux_eq_lem_22, W.aux_sym_4406, W.aux_sym_4406, ← AuxStruct26.Hom.aux_eq_lem_2067, W.fld_1840, W.fld_1840,
    W.fld_1840] at this
  rw [inf_comm, mul_comm]
  exact this
end Model

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (D : AuxNs413 W)
namespace AuxNs413
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod p} {e : aux_sym_1797 → ZMod p} {γ γ' : ℝ → ℝ≥0}

theorem aux_lem_29987 : IsFiniteMeasure D.m := D.log_eq_zero_lem_7.1
theorem aux_eq_zero_lem_292 : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := D.log_eq_zero_lem_7.2.1

theorem aux_eq_lem_14416 (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') (he : AuxNs2909 e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) :
    D.aux_sym_2265 γ e = D.aux_sym_2265 γ' e :=
  D.congr hγ hγ' he (Filter.mem_of_superset (mem_ae_iff.2 D.aux_eq_zero_lem_292) h)

theorem aux_eq_lem_16186 (hγ : aux_sym_5666 p γ) (he : AuxNs2909 e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.aux_sym_2265 (γ ∘ aux_sym_7321 p √q) e = D.aux_sym_2265 γ e := by
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have root : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (pow_pos pos n).le]
  rw [root]
  exact D.aux_eq_lem_14416 (hγ.aux_sym_7321 (pow_pos pos n)) hγ he fun μ hμ => congrArg γ (aux_eq_lem_10639 n hμ)

theorem aux_sym_4449 (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') (he : AuxNs2909 e) :
    dist (D.aux_sym_2265 γ e) (D.aux_sym_2265 γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have := D.aux_lem_29987
  have h := hγ.aux_lem_341 D.aux_eq_zero_lem_292
  have h' := hγ'.aux_lem_341 D.aux_eq_zero_lem_292
  have i₀ : Integrable (fun μ => (γ μ * γ μ : ℝ)) D.m := h.integrable_mul h
  have i₀' : Integrable (fun μ => (γ' μ * γ' μ : ℝ)) D.m := h'.integrable_mul h'
  have i₁ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) D.m := i₀.add i₀'
  have i₂ : Integrable (fun μ => 2 * (γ μ * γ' μ : ℝ)) D.m := (h.integrable_mul h').const_mul 2
  rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, D.aux_sym_4277 hγ hγ he, D.aux_sym_4277 hγ' hγ' he, D.aux_sym_4277 hγ hγ' he,
    ← integral_add i₀ i₀', ← integral_const_mul, ← integral_sub i₁ i₂]
  congr 1
  ext μ
  ring

def aux_sym_2836 (γ : σ → ℝ → ℝ≥0) (E : σ → aux_sym_1797 → ZMod p) : W.M.F := aux_sym_4518 Finset.univ fun α => D.aux_sym_2265 (γ α) (E α)

omit [W.IsDense] in
theorem aux_sym_9578 (hγ : aux_sym_5666 p γ) (hE : AuxNs2909 fun ω α => E α ω) (α : σ) :
    aux_sym_34 (fun ω α => E α ω) (D.aux_sym_2265 γ (E α)) :=
  ((D.eqv γ hγ).aux_sym_35 (hE.aux_sym_62 α)).mono fun _ _ h => congrFun h α

omit [W.IsDense] in
theorem of_nnreal_lem_146 {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, aux_sym_5666 p (γ α)) (hE : AuxNs2909 fun ω α => E α ω) :
    aux_sym_34 (fun ω α => E α ω) (D.aux_sym_2836 γ E) := (aux_lem_5172 _).1.aux_sym_4518 fun α _ => D.aux_sym_9578 (hγ α) hE α

omit [W.IsDense] in
theorem eq_of_nnreal_lem_543 (g : auxDef_4947) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, aux_sym_5666 p (γ α)) (hE : AuxNs2909 fun ω α => E α ω) :
    g • D.aux_sym_2836 γ E = D.aux_sym_2836 γ fun α => aux_decl_574 g (E α) := by
  simp only [aux_sym_2836, eq_of_finset_lem_52, fun α => D.eqv _ (hγ α) g _ (hE.aux_sym_62 α)]

theorem aux_eq_zero_lem_2042 (hγ : aux_sym_5666 p γ) (hE : AuxNs2909 fun ω α => E α ω) {a : σ} {τ : Type} {i : τ → σ} (hi : ∀ t, i t ≠ a)
    {y : W.M.F} (hy : aux_sym_34 (fun ω t => E (i t) ω) y) : aux_sym_6129 (D.aux_sym_2265 γ (E a)) y = 0 :=
  aux_eq_zero_lem_338 (hE.aux_lem_20109 hi) ((D.aux_sym_2841 hγ).aux_sym_3123 _ (hE.aux_sym_62 a)) ((D.eqv γ hγ).aux_sym_35 (hE.aux_sym_62 a)) hy

theorem aux_lem_3230 (hE : AuxNs2909 fun ω α => E α ω) {J : Type} [Fintype J] (a : J → σ) (γ : J → ℝ → ℝ≥0)
    (hγ : ∀ j, aux_sym_5666 p (γ j)) : ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : aux_sym_6440.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.aux_sym_2265 (γ j) (E (a j))) := by
  obtain ⟨E', h_step_42058⟩ := zmod_exists_of_prime_lem_2 p (Σ _ : σ, Fin 1)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, hx⟩ := D.aux_decl_196 (fun _ => 1) (fun _ => one_pos) hE h_step_42058
  have all := aux_lem_19762 φ hφ comm
  have sub : aux_sym_6440.AuxNs3561 (fun j => aux_sym_3844.aux_decl_926 φ hφ (x (a j, ⟨γ j, hγ j⟩)))
      fun j => aux_sym_3844.aux_decl_926 φ hφ (x' (a j, ⟨γ j, hγ j⟩)) := ⟨fun _ => all.aux_sym_2786 _, fun _ _ => all.aux_sym_10934 _ _⟩
  obtain ⟨ν, fin, Φ, rep⟩ := sub.aux_lem_3230
  exact ⟨ν, fin, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ rep j⟩

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : aux_sym_6440.Flat (W.M.Sub Unit) ν}

theorem integral_eq_zero_of_measurable_integrable_lem (hγ : aux_sym_5666 p γ) (he : AuxNs2909 e) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) {y z : W.M.F}
    (aux_sym_10730 : aux_sym_34 Z y) (aux_sym_403 : aux_sym_34 Z z) (h_step_55211 : aux_sym_6129 (D.aux_sym_2265 γ e) y = 0) (aux_sym_5163 : aux_sym_6129 (D.aux_sym_2265 γ e) z = 0) {f g h : Ω → ℝ}
    (aux_sym_10513 : Φ.Rep f (D.aux_sym_2265 γ e)) (ry : Φ.Rep g y) (aux_sym_8374 : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have pos : ∀ u : W.M.F, aux_sym_34 Z u → 0 ≤ aux_sym_6129 u (D.aux_sym_2265 γ e) := fun u hu =>
    (aux_le_lem_4315 (D.aux_sym_2841 hγ) (D.le hγ hγ fun _ _ => le_rfl) he (hu.aux_lem_32935 aux_sym_5944)).trans_eq (aux_sym_876 _ _)
  have steps : ∀ u : W.M.F, aux_sym_34 Z u → aux_sym_6129 (D.aux_sym_2265 γ e) u = 0 → ∀ a, aux_sym_6129 (aux_sym_6440.aux_sym_294 (u.step a)) (D.aux_sym_2265 γ e) = 0 :=
    fun u hu h0 => aux_sym_6440.aux_eq_zero_lem_2171 ((D.aux_sym_2841 hγ).aux_sym_3123 e he).aux_sym_181
      (fun a => by simpa using pos _ (hu.aux_lem_17754 hu a a).1) ((aux_sym_876 _ _).trans h0)
  exact aux_sym_6440.Flat.integral_eq_zero_of_measurable_integrable_lem aux_sym_10513 ry aux_sym_8374 (fun a b => pos _ (aux_sym_10730.aux_lem_17754 aux_sym_403 a b).1)
    (fun a b => pos _ (aux_sym_10730.aux_lem_17754 aux_sym_403 a b).2) (steps y aux_sym_10730 h_step_55211) (steps z aux_sym_403 aux_sym_5163) hF int

theorem aux_eq_lem_1916 (hγ : aux_sym_5666 p γ) (he : AuxNs2909 e) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) {y z : W.M.F}
    (aux_sym_10730 : aux_sym_34 Z y) (aux_sym_403 : aux_sym_34 Z z) (h_step_55211 : aux_sym_6129 (D.aux_sym_2265 γ e) y = 0) (aux_sym_5163 : aux_sym_6129 (D.aux_sym_2265 γ e) z = 0) {f g h : Ω → ℝ}
    (aux_sym_10513 : Φ.Rep f (D.aux_sym_2265 γ e)) (ry : Φ.Rep g y) (aux_sym_8374 : Φ.Rep h z) (a : ℝ) :
    aux_sym_6440.integralDef_10 (D.aux_sym_2265 γ e ⊞₂ y) z a = aux_sym_6440.integralDef_10 (D.aux_sym_2265 γ e) z a + aux_sym_6440.integralDef_10 y z a := by
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.aux_sym_8596 aux_sym_8374 measurableSet_Ici
  have cut : ∀ ω, f ω * (Set.univ ×ˢ Set.Ici a).indicator Prod.fst (g ω, h ω) =
      (h ⁻¹' Set.Ici a).indicator (fun ω => f ω * g ω) ω := fun ω => by
    by_cases hω : a ≤ h ω <;> simp [hω]
  have := D.integral_eq_zero_of_measurable_integrable_lem hγ he aux_sym_5944 aux_sym_10730 aux_sym_403 h_step_55211 aux_sym_5163 aux_sym_10513 ry aux_sym_8374
    (measurable_fst.indicator (MeasurableSet.univ.prod measurableSet_Ici (t := Set.Ici a)))
    (by simp only [cut]; exact ((Φ.memLp aux_sym_10513).integrable_mul (Φ.memLp ry)).indicator hA)
  simp only [cut] at this
  exact aux_sym_6440.Flat.aux_eq_lem_1916 aux_sym_10513 ry aux_sym_8374 a ((integral_indicator hA).symm.trans this)

theorem integrable_lem_59 (hγ : aux_sym_5666 p γ) (he : AuxNs2909 e) (n : ℕ) :
    Integrable (fun t => |t| ^ n) (D.aux_sym_2265 γ e).aux_decl_3 := by
  obtain ⟨ϱ, h_step_2350⟩ := hγ.aux_lem_57
  have hc : aux_sym_5666 p ((fun _ => ϱ) - γ) := (aux_sym_5666.const ϱ).aux_sym_60 hγ.1
  have one : aux_sym_5666 p 1 := aux_sym_5666.const 1
  have total : D.aux_sym_2265 γ e ⊞₂ D.aux_sym_2265 ((fun _ => ϱ) - γ) e = ϱ • aux_sym_9505 W e := by
    rw [← D.add hγ hc he, ← D.one e he, ← D.smul one he]
    exact D.aux_eq_lem_14416 (hγ.add hc) (one.smul ϱ) he fun μ hμ => by simp [add_tsub_cancel_of_le (h_step_2350 μ hμ)]
  have aux_sym_10912 : ∀ x : W.M.F, IsProbabilityMeasure x.aux_decl_3 := fun x =>
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((aux_sym_6440.aux_eq_lem_8542 x).trans W.mass)⟩
  have := aux_sym_10912 (D.aux_sym_2265 γ e)
  have := aux_sym_10912 (ϱ • aux_sym_9505 W e)
  have fix := (D.eqv γ hγ).aux_sym_35 he
  refine integrable_of_integral_exp_lem (μ' := (ϱ • aux_sym_9505 W e).aux_decl_3) ((aux_sym_6440.aux_lem_10232 _).integrable one_le_two)
    (fun s => ?_) ?_ (fun c => total ▸ aux_sym_6440.integral_le_lem_15 (fun a => ?_) c) n
  · rw [aux_sym_6440.eq_of_nnreal_lem_522, aux_eq_lem_12151 he.1, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, ← mul_assoc] using ProbabilityTheory.integrable_exp_mul_gaussianReal (s * ϱ)
  · exact ((D.aux_sym_2841 hγ).aux_sym_3123 e he).aux_sym_181.trans ((aux_lem_13361 he.1).smul ϱ).aux_sym_181.symm
  · rw [aux_sym_876]
    simpa using aux_le_lem_4315 (D.aux_sym_2841 hc) (D.le hc hc fun _ _ => le_rfl) he ((fix.aux_lem_17754 fix a a).1.aux_lem_32935 he.1)

omit [IsFiniteMeasure ν] in
theorem aux_lem_13031 (hγ : aux_sym_5666 p γ) (he : AuxNs2909 e) {f : Ω → ℝ} (aux_sym_10513 : Φ.Rep f (D.aux_sym_2265 γ e)) : AuxNs6731 ν f :=
  ⟨Φ.aux_sym_8596 aux_sym_10513, fun n => (aux_sym_6440.Flat.integrable_lem_68 aux_sym_10513 (by fun_prop)).1 (D.integrable_lem_59 hγ he n)⟩
end AuxNs413

end aux_sym_4249.aux_sym_1256
