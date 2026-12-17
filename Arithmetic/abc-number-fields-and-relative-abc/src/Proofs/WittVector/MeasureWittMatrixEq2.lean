import Proofs.WittVector.MeasureWittZmod
import Proofs.Measure.MeasurableMeasureZmodEq3

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (zmodPrimeDef_17)

private theorem eval_eq_lem_44 {α L : Type} [Lattice L] {f g : α → L} {x : aux_sym_7815 α} (h : x.AuxNs366 fun a => f a = g a) :
    x.eval f = x.eval g := by
  induction x with
  | atom a => exact h
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih h.1) (ih' h.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih h.1) (ih' h.2)

section AuxStruct286
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private def auxDef_1911 {V : Type} [Zero V] (x : G.AuxNs470 dep V) : Prop := x.y = 0 ∧ x.s ≤ x.t

omit [Fintype ι] in
private theorem aux_lem_5056 {V : Type} [Zero V] (s : AuxStruct286) (β : G.aux_sym_788 dep) : (G.AuxStruct286.aux_sym_1920 dep s (V := V) β).AuxNs366 auxDef_1911 :=
  ⟨⟨rfl, le_rfl⟩, ⟨rfl, fun _ => zero_le⟩⟩

private theorem aux_lem_33341 {V : Type} [Zero V] (s : AuxStruct286) : (G.AuxStruct286.M dep s (V := V)).AuxNs366 auxDef_1911 := by
  unfold G.AuxStruct286.M
  split
  · exact ⟨rfl, le_rfl⟩
  · refine (aux_sym_7815.iff_of_list_lem_6 _ _ _).2 ⟨aux_lem_5056 s _, fun x hx => ?_⟩
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
    exact aux_lem_5056 s β

private theorem aux_lem_16061 {V : Type} [Zero V] (s : AuxStruct286) : (G.AuxStruct286.AuxStruct4 dep s (V := V)).AuxNs366 auxDef_1911 := by
  refine ⟨aux_lem_33341 s, (aux_sym_7815.aux_lem_4021 _ _ _).2 ⟨⟨rfl, fun _ => zero_le⟩, fun x hx => ?_⟩⟩
  obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨rfl, le_rfl⟩

private theorem aux_eq_lem_6755 {V V' : Type} [Zero V] [Zero V'] (s : AuxStruct286) :
    (G.AuxStruct286.M dep s (V := V)).map (G.AuxNs470.map fun _ => (0 : V')) = G.AuxStruct286.M dep s (V := V') := by
  unfold G.AuxStruct286.M
  rcases h : (Finset.univ : Finset (G.aux_sym_788 dep)).toList with _ | ⟨β, l⟩
  · rfl
  · simp only [aux_sym_7815.map, aux_sym_7815.eq_of_list_lem_111, List.map_map]
    rfl

private theorem aux_eq_lem_5469 {V V' : Type} [Zero V] [Zero V'] (s : AuxStruct286) :
    (G.AuxStruct286.AuxStruct4 dep s (V := V)).map (G.AuxNs470.map fun _ => (0 : V')) = G.AuxStruct286.AuxStruct4 dep s (V := V') := by
  unfold G.AuxStruct286.AuxStruct4
  show aux_sym_7815.aux_decl_5 _ (aux_sym_7815.inf _ _) = aux_sym_7815.inf _ _
  rw [aux_sym_7815.aux_decl_5]
  congr 1
  · exact aux_eq_lem_6755 s
  · rw [aux_sym_7815.eq_of_list_lem_60, List.map_map]
    rfl

private theorem eval_eq_lem_135 {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : AuxStruct286) (f : G.AuxNs470 dep V → L)
    (g : G.AuxNs470 dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.AuxStruct286.M dep s (V := V)).eval f = (G.AuxStruct286.M dep s (V := V')).eval g := by
  rw [← aux_eq_lem_6755 (V := V) (V' := V') s, aux_sym_7815.eval_eq_lem_5]
  refine eval_eq_lem_44 (aux_sym_7815.AuxNs366.mono (fun x hx => ?_) (aux_lem_33341 s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e

private theorem eval_eq_lem_90 {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : AuxStruct286) (f : G.AuxNs470 dep V → L)
    (g : G.AuxNs470 dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.AuxStruct286.AuxStruct4 dep s (V := V)).eval f = (G.AuxStruct286.AuxStruct4 dep s (V := V')).eval g := by
  rw [← aux_eq_lem_5469 (V := V) (V' := V') s, aux_sym_7815.eval_eq_lem_5]
  refine eval_eq_lem_44 (aux_sym_7815.AuxNs366.mono (fun x hx => ?_) (aux_lem_16061 s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e
end AuxStruct286

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_eq_lem_10721 {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (w : G.AuxStruct196 dep → M) :
    G.aux_sym_53 dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.aux_sym_53]

omit [Fintype ι] in
private theorem matrix_eq_lem_158 : Matrix.of (aux_decl_863 dep p) = 1 := by
  ext α l
  by_cases h : α = l
  · subst h
    simp [aux_decl_863]
  · simp [aux_decl_863, h, Ne.symm h]

private theorem lin_indep_lem_24 {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {v : ι → V} (aux_sym_6589 : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at aux_sym_6589 ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := aux_sym_6589 _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := aux_sym_6589 _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

private theorem of_matrix_lem_18 {A σ : Type} [Fintype σ] [DecidableEq σ] {M : Matrix σ A (AuxNs265 p)}
    (h : AuxNs564 M) {α γ : σ} (aux_sym_8036 : α ≠ γ) (χ : AuxNs265 p) : AuxNs564 (M.updateRow α (M α + χ • M γ)) := by
  unfold AuxNs564 at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact lin_indep_lem_24 h aux_sym_8036 _

private theorem matrix_lem_85 : AuxNs564 (Matrix.of (aux_decl_863 dep p)) := by
  unfold AuxNs564
  have e : (fun α l => (Matrix.of (aux_decl_863 dep p) α l).coeff 0) = fun α => Pi.basisFun (aux_sym_1256.aux_sym_7932 p) (G.AuxStruct196 dep) α := by
    funext α l
    by_cases h : l = α
    · subst h
      simp [aux_decl_863]
    · simp [aux_decl_863, h]
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

private def aux_decl_365 (z : ι → AuxNs265 p) (S : Finset (G.aux_sym_788 dep)) : G.AuxStruct196 dep → G.AuxStruct196 dep → AuxNs265 p := fun α =>
  if α.2 = false ∧ α.1 ∈ S then aux_decl_863 dep p α + z (G.aux_sym_788.aux_sym_73 α.1) • aux_decl_863 dep p (α.1, true)
  else aux_decl_863 dep p α

omit [Fintype ι] in
private theorem aux_lem_27471 (z : ι → AuxNs265 p) : aux_decl_365 z (∅ : Finset (G.aux_sym_788 dep)) = aux_decl_863 dep p := by
  funext α
  simp [aux_decl_365]

private theorem aux_eq_lem_5131 (z : ι → AuxNs265 p) : aux_decl_365 z (Finset.univ : Finset (G.aux_sym_788 dep)) = G.aux_sym_53 dep z (aux_decl_863 dep p) := by
  funext ⟨β, b⟩
  cases b <;> simp [aux_decl_365, G.aux_sym_53]

omit [Fintype ι] in
private theorem matrix_eq_of_finset_lem_2 (z : ι → AuxNs265 p) {S : Finset (G.aux_sym_788 dep)} {β : G.aux_sym_788 dep} (hβ : β ∉ S) :
    Matrix.of (aux_decl_365 z (insert β S)) = (Matrix.of (aux_decl_365 z S)).updateRow (β, false)
      (Matrix.of (aux_decl_365 z S) (β, false) + ((p : AuxNs265 p) ^ 0 * z (G.aux_sym_788.aux_sym_73 β)) • Matrix.of (aux_decl_365 z S) (β, true)) := by
  ext ⟨β', b⟩ l
  by_cases h : (β', b) = (β, false)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [aux_decl_365, hβ]
  · rw [Matrix.updateRow_ne h]
    cases b
    · have : β' ≠ β := fun e => h (by rw [e])
      simp [aux_decl_365, this]
    · simp [aux_decl_365]

variable [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ}

private theorem matrix_eq_of_zmod_nnreal_lem_2 (hξ : MatrixZmodNnrealStruct ζ ξ κ) {E : G.AuxStruct196 dep → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
    (z : ι → AuxNs265 p) {s t : G.aux_sym_788 dep → ℝ≥0} (hst : s ≤ t) (S : Finset (G.aux_sym_788 dep)) :
    AuxNs564 (Matrix.of (aux_decl_365 z S)) ∧
      ξ E (Matrix.of (aux_decl_365 z S)) (G.wt dep s t) = ξ E (Matrix.of (aux_decl_863 dep p)) (G.wt dep s t) := by
  induction S using Finset.induction_on with
  | empty => rw [aux_lem_27471]; exact ⟨matrix_lem_85, rfl⟩
  | insert β S hβ ih =>
    rw [matrix_eq_of_finset_lem_2 z hβ]
    have ne : ((β, false) : G.AuxStruct196 dep) ≠ (β, true) := by simp
    refine ⟨of_matrix_lem_18 ih.1 ne _, ?_⟩
    rw [hξ.aux_sym_4519 E _ _ _ _ 0 _ ne hE ih.1 fun m => ?_, ih.2]
    show ∑ j : Fin n, (if m + 0 ≤ (j : ℕ) then (if (j : ℕ) = G.aux_sym_788.aux_decl_404 β then s β else 0) else 0) ≤
      ∑ j : Fin n, (if m ≤ (j : ℕ) then (if (j : ℕ) = G.aux_sym_788.aux_decl_404 β then t β else 0) else 0)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [add_zero]
    split_ifs
    exacts [hst β, le_rfl, le_rfl]
end Frame

section Values
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p}
  {n : ℕ} {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ} {E : G.AuxStruct196 dep → aux_sym_1797 → ZMod (p ^ n)}

private theorem eq_of_nnreal_lem_311 (hξ : MatrixZmodNnrealStruct ζ ξ κ) (hE : AuxNs2909 fun ω α => E α ω) (σ : ℝ) (a b : G.aux_sym_788 dep → ℝ≥0)
    (e : ℝ) : auxDef_2123 ξ E (aux_decl_863 dep p) σ ⟨0, a, b, e⟩ = G.aux_sym_7011 ζ E σ ⟨0, a, b, e⟩ := by
  unfold auxDef_2123 G.aux_sym_7011
  rw [aux_eq_lem_10721, aux_eq_lem_10721, matrix_eq_lem_158]
  beta_reduce
  rw [hξ.base E _ hE]

private theorem eq_of_nnreal_lem_79 (hξ : MatrixZmodNnrealStruct ζ ξ κ) (hE : AuxNs2909 fun ω α => E α ω) (σ : ℝ) (z : ι → AuxNs265 p)
    {a b : G.aux_sym_788 dep → ℝ≥0} (hab : a ≤ b) (e : ℝ) :
    auxDef_2123 ξ E (G.aux_sym_53 dep z (aux_decl_863 dep p)) σ ⟨0, a, b, e⟩ = auxDef_2123 ξ E (aux_decl_863 dep p) σ ⟨0, a, b, e⟩ := by
  unfold auxDef_2123
  rw [aux_eq_lem_10721, aux_eq_lem_10721, ← aux_eq_lem_5131]
  beta_reduce
  rw [(matrix_eq_of_zmod_nnreal_lem_2 hξ hE z hab _).2]
end Values

theorem aux_lem_30056 : zmodPrimeNnrealDef_4 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P hF hC ok z T a hT
  have hξ := hC.aux_sym_5969
  have hE := d.aux_sym_4795
  have hB : Nonempty (G.aux_sym_788 dep) := ⟨hT.choose⟩
  have h_step_54004 : P.ε * P.Δ = P.ε ^ 2 * P.N := by rw [ok.aux_sym_4008]; ring
  have hN : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.aux_sym_7269] : 0 < P.ε ^ 2 * P.N) (sq_nonneg _)
  have hε := ok.ε_pos
  have h_step_35244 := ok.aux_sym_8143
  have hq : 0 < P.ε * P.A / P.N := by positivity
  set c := √(P.ε * P.A / P.N) with hc
  have aux_sym_5219 : 0 < c := Real.sqrt_pos.2 hq
  have h_step_35243 : c ^ 2 = P.ε * P.A / P.N := Real.sq_sqrt hq.le
  let s : AuxStruct286 := ⟨c, P.ε, aux_sym_5219, hε⟩
  set σ := P.A / c with hσ
  have h_step_9137 : σ ≠ 0 := (div_pos h_step_35244 aux_sym_5219).ne'
  have hA : P.A = s.A * σ := by
    show P.A = c * (P.A / c)
    field_simp
  have h_step_38299 : P.N = s.N * σ := by
    show P.N = P.ε / c * (P.A / c)
    rw [div_mul_div_comm, ← sq, h_step_35243]
    field_simp
  have hΔ : P.Δ = s.ε * P.N := ok.aux_sym_4008
  let x : aux_sym_7815 (G.AuxNs470 dep (ι → AuxNs265 p)) :=
    G.AuxStruct286.M dep s ⊓ .atom ⟨0, aux_sym_4076 (aux_sym_325 dep T), 0, a / σ⟩ ⊔ G.AuxStruct286.AuxStruct4 dep s
  have aux_sym_9311 : (G.AuxStruct286.M dep s (V := ι → AuxNs265 p)).eval (auxDef_2123 ξ E (aux_decl_863 dep p) σ) = d.aux_sym_3431.M P :=
    (eval_eq_lem_135 s (auxDef_2123 ξ E (aux_decl_863 dep p) σ) (G.aux_sym_7011 ζ E σ) (eq_of_nnreal_lem_311 hξ hE σ)).trans (G.MeasurableZmodNs.aux_sym_2783 d hB hA)
  have h_step_10270 : (G.AuxStruct286.AuxStruct4 dep s (V := ι → AuxNs265 p)).eval (auxDef_2123 ξ E (aux_decl_863 dep p) σ) = d.aux_sym_3431.AuxStruct4 P :=
    (eval_eq_lem_90 s (auxDef_2123 ξ E (aux_decl_863 dep p) σ) (G.aux_sym_7011 ζ E σ) (eq_of_nnreal_lem_311 hξ hE σ)).trans (G.MeasurableZmodNs.aux_sym_2056 d hB hA h_step_38299 hΔ)
  have aux_sym_7044 : (G.AuxStruct286.M dep s (V := ι → AuxNs265 p)).eval (auxDef_2123 ξ E (G.aux_sym_53 dep z (aux_decl_863 dep p)) σ) = d.aux_sym_3431.M P := by
    rw [← aux_sym_9311]
    exact eval_eq_lem_44 (aux_sym_7815.AuxNs366.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact eq_of_nnreal_lem_79 hξ hE σ z hab e)
      (aux_lem_33341 s))
  have h_step_29961 : (G.AuxStruct286.AuxStruct4 dep s (V := ι → AuxNs265 p)).eval (auxDef_2123 ξ E (G.aux_sym_53 dep z (aux_decl_863 dep p)) σ) = d.aux_sym_3431.AuxStruct4 P := by
    rw [← h_step_10270]
    exact eval_eq_lem_44 (aux_sym_7815.AuxNs366.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact eq_of_nnreal_lem_79 hξ hE σ z hab e)
      (aux_lem_16061 s))
  have h_step_29454 : (auxDef_2123 ξ E (G.aux_sym_53 dep z (aux_decl_863 dep p)) σ) ⟨0, aux_sym_4076 (aux_sym_325 dep T), 0, a / σ⟩ = zmodFinsetDef_25 ξ E z T a := by
    simp only [auxDef_2123, zmodFinsetDef_25, aux_eq_lem_10721, div_mul_cancel₀ a h_step_9137, mul_one]
  have h_step_53152 : (auxDef_2123 ξ E (aux_decl_863 dep p) σ) ⟨0, aux_sym_4076 (aux_sym_325 dep T), 0, a / σ⟩ = d.aux_sym_3431.Y 0 (aux_sym_4076 (aux_sym_325 dep T)) 0 a := by
    rw [eq_of_nnreal_lem_311 hξ hE σ, G.MeasurableZmodNs.of_zmod_lem_41 d, div_mul_cancel₀ a h_step_9137]
    congr 1
    funext β
    simp
  have frame : AuxNs564 (Matrix.of (G.aux_sym_53 dep z (aux_decl_863 dep p))) := by
    rw [← aux_eq_lem_5131]
    exact (matrix_eq_of_zmod_nnreal_lem_2 hξ hE z (le_refl (0 : G.aux_sym_788 dep → ℝ≥0)) _).1
  have := hF p W n ζ ξ κ σ l dep E (aux_decl_863 dep p) E (G.aux_sym_53 dep z (aux_decl_863 dep p)) x hC hE matrix_lem_85 hE frame
  simp only [x, aux_sym_7815.eval_eq_lem_45, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46, aux_sym_9311, h_step_10270, aux_sym_7044, h_step_29961, h_step_29454, h_step_53152] at this
  rw [← aux_sym_3844.aux_eq_lem_4150, ← aux_sym_3844.aux_eq_lem_4150]
  exact this.symm

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
