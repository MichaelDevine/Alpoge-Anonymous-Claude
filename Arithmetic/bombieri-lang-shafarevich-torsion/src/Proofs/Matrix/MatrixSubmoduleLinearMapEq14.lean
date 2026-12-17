import Proofs.Matrix.MatrixFinrankSubmoduleDefs

set_option autoImplicit false
noncomputable section
open Filter Topology Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
open AuxNs1780
namespace aux_sym_5329
variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀]

theorem eq_of_complex_lem_294 (y : S →L[ℂ] S₀) (s : S) : y.completion s = (y s : S₀) := by simp
theorem eq_of_complex_lem_335 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (x : S →L[ℂ] S) (u : Completion S₀) : (aux_decl_454 e e' x).completion u = e.completion (x.completion (e'.completion u)) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a => simp [aux_decl_454]
theorem push {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} {y y' : S →L[ℂ] S₀} (h : ∀ s, y (X s) = X₀ (y' s)) {u a : Completion S} (l : AuxNs6770 X u a) :
    AuxNs6770 X₀ (y'.completion u) (y.completion a) := by
  obtain ⟨s, p, q⟩ := l
  exact ⟨fun j => y' (s j), ((y'.completion.continuous.tendsto _).comp p).congr fun j => eq_of_complex_lem_294 _ _,
    ((y.completion.continuous.tendsto _).comp q).congr fun j => (eq_of_complex_lem_294 _ _).trans (congrArg _ (h _))⟩
theorem of_complex_lem_151 {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} {y y' : S →L[ℂ] S₀} (h : ∀ s, y (X s) = X₀ (y' s)) {u : Completion S} (l : AuxNs6770 X u 0) :
    AuxNs6770 X₀ (y'.completion u) 0 := map_zero y.completion ▸ push h l
theorem aux_sym_1099 {X X' : Module.End ℂ S} (ad : AuxStruct17 X X') {u : Completion S} (l : AuxNs6770 X u 0) : AuxNs2332 X' u := fun t => by
  obtain ⟨s, p, q⟩ := l
  refine (tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℂ) p) (((tendsto_const_nhds (x := (t : Completion S))).inner (𝕜 := ℂ) q).congr fun j => ?_)).trans
    (inner_zero_right _)
  rw [Completion.inner_coe, Completion.inner_coe, ad.symm]

variable (k : normDef_6) (st : auxDef_59) (aux_sym_4919 : auxDef_1936) (aux_sym_2765 : finrankComplexNormDef_3) {P : AuxNs1780 S} {P₀ : AuxNs1780 S₀} (p : P.auxDef_9438) (p₀ : P₀.auxDef_9438)
  {r r₀ : ℕ} {b : Fin r → Completion S} {b₀ : Fin r₀ → Completion S₀} (f : P.AuxNs564 b) (f₀ : P₀.AuxNs564 b₀)
include st p in
theorem aux_sym_9696 {u : Completion S} (m : u ∈ P.AuxNs5091) : AuxNs6770 P.aux_sym_2528 u 0 := (((st S P p).1 u).1.1 m).imp fun _ a =>
  ⟨a.1, ((Completion.continuous_coe S).tendsto' 0 0 Completion.coe_zero).comp (a.2 _ (by simp))⟩
include k st aux_sym_4919 aux_sym_2765 p p₀ f f₀
theorem aux_sym_205 {y y' : S →L[ℂ] S₀} (h : ∀ s, y (P.aux_sym_2528 s) = P₀.aux_sym_2528 (y' s)) {u : Completion S} (l : AuxNs6770 P.aux_sym_2528 u 0) : co b₀ (y.completion u) = matrixLinearMapComplexDef_8 b₀ b y *ᵥ co b u := by
  have ad := (k S P p.1).1.adj
  have m : ∑ i, co b u i • b i ∈ P.AuxNs5091 := f.2 ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨w, -, lw⟩ := aux_sym_4919 S P p (u - ∑ i, co b u i • b i) (((aux_sym_2765 S P p r b f).2.2.2.2.2.2.2.1 _).2.2.1 (funext fun i => by
    rw [co, inner_sub_right, f.1.inner_right_fintype]; exact sub_self _)) (P.aux_sym_2528, P.complexDef_181) (by simp) fun t => by
    rw [inner_sub_right, aux_sym_1099 ad l t, aux_sym_1099 ad (aux_sym_9696 st p m) t, sub_self]
  obtain ⟨s, -, q⟩ := push h lw
  funext i
  have z := tendsto_nhds_unique ((tendsto_const_nhds (x := b₀ i)).inner (𝕜 := ℂ) q)
    (tendsto_const_nhds.congr fun j => (congrFun (((aux_sym_2765 S₀ P₀ p₀ r₀ b₀ f₀).2.2.2.2.2.2.2.2.2.1 P₀.aux_sym_2528 (by simp)).1 (s j)) i).symm)
  rw [map_sub, inner_sub_right, Pi.zero_apply, sub_eq_zero, map_sum, inner_sum] at z
  refine z.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul, inner_smul_right, mul_comm]
  rfl

theorem aux_sym_7575 {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (h : ∀ s, e (P.aux_sym_2528 s) = P₀.aux_sym_2528 (e s)) (h' : ∀ s, e' (P₀.aux_sym_2528 s) = P.aux_sym_2528 (e' s)) {x x' x'' : S →L[ℂ] S}
    (a : ∀ s, x (P.aux_sym_2528 s) = P.aux_sym_2528 (x' s)) (a' : ∀ s, x'' (P.aux_sym_2528 s) = P.aux_sym_2528 (x s)) : matrixLinearMapComplexDef_8 b₀ b e * auxDef_10385 b x * matrixLinearMapComplexDef_8 b b₀ e' = auxDef_10385 b₀ (aux_decl_454 e e' x) := by
  ext i j
  have l := of_complex_lem_151 h' (aux_sym_9696 st p₀ (f₀.2.le (Submodule.subset_span ⟨j, rfl⟩)))
  have := aux_sym_205 k st aux_sym_4919 aux_sym_2765 p p₀ f f₀ h (of_complex_lem_151 a' l)
  rw [aux_sym_205 k st aux_sym_4919 aux_sym_2765 p p f f a l, ← eq_of_complex_lem_335, mulVec_mulVec] at this
  exact (congrFun this i).symm
end aux_sym_5329
open aux_sym_5329

theorem aux_lem_26883 : algHomComplexListDef → normDef_6 → auxDef_59 → auxDef_1936 → finrankComplexNormDef_3 → auxDef_181 → AuxNs303 := by
  intro pl k st aux_sym_4919 aux_sym_2765 tr S _ _ P S₀ _ _ P₀ e e' r r₀ b b₀ p p₀ io f f₀ hN
  have n : ∀ s, e (P.N s) = P₀.N (e s) := fun s => by simp [← hN, aux_decl_454, io.left]
  have h : ∀ s, e (P.aux_sym_2528 s) = P₀.aux_sym_2528 (e s) := fun s => by simp [AuxNs1780.aux_sym_2528, AuxNs1780.aux_sym_7769, n, io.d]
  have h' : ∀ s, e' (P₀.aux_sym_2528 s) = P.aux_sym_2528 (e' s) := fun s => by rw [← io.left (P.aux_sym_2528 _), h, io.right]
  have w : ∀ s, P.N (P.aux_sym_2528 s) = P.aux_sym_2528 (P.N s) - P.aux_sym_2528 s := fun s => by
    have := LinearMap.congr_fun (k S P p.1).2.2.2.2.2.2.2.2.1 s
    rw [neg_one_smul] at this
    exact (eq_add_of_sub_eq' this).trans (sub_eq_add_neg _ _).symm
  have aux_sym_2971 : matrixLinearMapComplexDef_8 b₀ b e * auxDef_10385 b P.N * matrixLinearMapComplexDef_8 b b₀ e' = auxDef_10385 b₀ P₀.N :=
    hN ▸ aux_sym_7575 k st aux_sym_4919 aux_sym_2765 p p₀ f f₀ h h' (x' := P.N - 1) (x'' := P.N + 1) (fun s => by simp [w]) fun s => by simp [w]
  refine ⟨aux_sym_2971, fun x c => aux_sym_7575 k st aux_sym_4919 aux_sym_2765 p p₀ f f₀ h h' (LinearMap.congr_fun c.eq) (LinearMap.congr_fun c.eq), fun s z => ?_, fun aux_sym_1545 => ?_⟩
  · rw [← eq_of_complex_lem_294]
    exact aux_sym_205 k st aux_sym_4919 aux_sym_2765 p p₀ f f₀ h ⟨fun _ => s, tendsto_const_nhds, by simp only [z, Completion.coe_zero]; exact tendsto_const_nhds⟩
  obtain ⟨rfl, -, i, q, -, -, -, t⟩ := tr S P S₀ P₀ e e' r r₀ b b₀ p p₀ io f f₀
  obtain ⟨eL, aux_sym_8615⟩ := t aux_sym_1545
  obtain ⟨-, -, -, -, g, s, -⟩ := aux_sym_2765 S P p r b f
  obtain ⟨-, -, -, -, -, s₀, -⟩ := aux_sym_2765 S₀ P₀ p₀ r b₀ f₀
  have eT : auxDef_10385 b₀ P₀.T * matrixLinearMapComplexDef_8 b₀ b e = matrixLinearMapComplexDef_8 b₀ b e * auxDef_10385 b P.T := by
    simp only [AuxNs1780.T, map_add, map_smul, map_sub, ← aux_sym_2971, ← eL, ← aux_sym_8615, add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, i, mul_one]
  have c := ((pl _ P.n _).1 _ _ eT).2
  have o := ((pl _ P.n _).2.2.1 g).2.2.2.2.1
  rw [← s] at c o
  rw [io.n_eq, ← s₀, ← q, mul_assoc, i, mul_one] at c
  have := congrArg (· * auxDef_10385 b P.σ) c
  simp only [mul_assoc, o, mul_one] at this
  rw [← this, conjTranspose_conjTranspose]
end aux_sym_7646.aux_sym_8701
