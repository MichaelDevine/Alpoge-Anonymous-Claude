module
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureDistNnreal11
public import Proofs.Metric.DistNnrealFinsetEq8
public import Proofs.Measure.MeasureZmodDist4
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Submodule.FinrankSubmoduleLinearMapEq11
public import Proofs.Measure.MeasurePrimeFilterLe12
public import Proofs.Measure.MeasureZmodPrimeEq51
public import Proofs.Topology.FilterDistNnrealEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_1917
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 AuxNs355 aux_sym_10207.aux_sym_142

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem zmod_finset_of_nnreal_lem {K : Type} [Field K] {W : AuxStruct53 K} {m : ℕ} [NeZero m] (θ : ℝ≥0)
    {yp : (aux_sym_1797 → σ → ZMod m) → W.M.F} (hy : Eqv yp) :
    Eqv fun E : aux_sym_1797 → σ → ZMod m => aux_sym_4518 Finset.univ (fun α => θ • aux_sym_9505 W fun o => E o α) ⊞₂ yp E := by
  intro g E hE
  simp only
  rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_10995, ← AuxStruct53.aux_eq_lem_22, ← AuxStruct53.aux_eq_lem_22, eq_of_finset_lem_52,
    hy g E hE]
  congr 1
  refine aux_eq_lem_11186 fun α _ => ?_
  rw [smul_comm, aux_sym_7913 g (Loc.aux_decl_1006 hE.1 fun o o' h => by rw [h])]
  rfl

private theorem aux_eq_zero_lem_400 {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {Γ Δ : Type} {Z : aux_sym_1797 → Γ}
    {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {N u : W.M.F} (hN : AuxNs3846 N) (h_step_53245 : aux_sym_34 Z N) (hu : aux_sym_34 Z' u) : aux_sym_6129 N u = 0 := by
  have e := aux_sym_4366.aux_eq_lem_10659 h hN h_step_53245 (AuxNs423.aux_sym_10174 Z') hu
  rwa [aux_sym_4274, aux_eq_zero_lem_1076] at e

private theorem aux_eq_lem_6992 {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {Γ Δ : Type} {Z : aux_sym_1797 → Γ}
    {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {N a M y : W.M.F} (hN : AuxNs3846 N) (h_step_53245 : aux_sym_34 Z N) (ha : aux_sym_34 Z' a)
    (hM : aux_sym_34 Z' M) (hy : aux_sym_34 Z' y) : a ⊞₂ ((M ⊞₂ N) ⊞₂ y) = N ⊞₂ (a ⊞₂ (M ⊞₂ y)) := by
  have hz : aux_sym_34 Z' (M ⊞₂ y) := AuxNs1721.aux_sym_459 hM hy
  have s1 : (M ⊞₂ N) ⊞₂ y = N ⊞₂ (M ⊞₂ y) := by
    have c1 : aux_sym_6129 y (N ⊞₂ M) ≤ aux_sym_6129 y N + aux_sym_6129 y M := by
      rw [aux_sym_876 y (N ⊞₂ M), aux_sym_4366.aux_eq_lem_10659 h hN h_step_53245 hM hy, aux_sym_876 y N,
        aux_eq_zero_lem_400 h hN h_step_53245 hy, aux_sym_876 M y]
      linarith
    have c2 : aux_sym_6129 N (y ⊞₂ M) ≤ aux_sym_6129 N y + aux_sym_6129 N M := by
      rw [aux_eq_zero_lem_400 h hN h_step_53245 (AuxNs1721.aux_sym_459 hy hM), aux_eq_zero_lem_400 h hN h_step_53245 hy,
        aux_eq_zero_lem_400 h hN h_step_53245 hM]
      norm_num
    calc (M ⊞₂ N) ⊞₂ y = y ⊞₂ (N ⊞₂ M) := by rw [aux_sym_7494, aux_sym_7494 M N]
      _ = N ⊞₂ (y ⊞₂ M) := Top.aux_eq_lem_14494 c1     c2
      _ = N ⊞₂ (M ⊞₂ y) := by rw [aux_sym_7494 y M]
  rw [s1]
  have c1 : aux_sym_6129 a (N ⊞₂ (M ⊞₂ y)) ≤ aux_sym_6129 a N + aux_sym_6129 a (M ⊞₂ y) := by
    rw [aux_sym_876 a (N ⊞₂ _), aux_sym_4366.aux_eq_lem_10659 h hN h_step_53245 hz ha, aux_sym_876 a N,
      aux_eq_zero_lem_400 h hN h_step_53245 ha, aux_sym_876 (M ⊞₂ y) a]
    linarith
  have c2 : aux_sym_6129 N (a ⊞₂ (M ⊞₂ y)) ≤ aux_sym_6129 N a + aux_sym_6129 N (M ⊞₂ y) := by
    rw [aux_eq_zero_lem_400 h hN h_step_53245 (AuxNs1721.aux_sym_459 ha hz), aux_eq_zero_lem_400 h hN h_step_53245 ha, aux_eq_zero_lem_400 h hN h_step_53245 hz]
    norm_num
  exact Top.aux_eq_lem_14494 c1 c2

private theorem dist_eq_lem_101 {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {Γ Δ : Type} {Z : aux_sym_1797 → Γ}
    {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {N u v : W.M.F} (hN : AuxNs3846 N) (h_step_53245 : aux_sym_34 Z N) (hu : aux_sym_34 Z' u)
    (aux_sym_6589 : aux_sym_34 Z' v) : dist (N ⊞₂ u) (N ⊞₂ v) = dist u v := by
  rw [aux_sym_7494 N u, aux_sym_7494 N v]
  refine dist_eq_lem_133 ?_
  rw [aux_eq_zero_lem_400 h hN h_step_53245 (AuxNs1721.aux_sym_459 hu aux_sym_6589), aux_eq_zero_lem_400 h hN h_step_53245 hu, aux_eq_zero_lem_400 h hN h_step_53245 aux_sym_6589]
  norm_num

private theorem eq_of_nnreal_lem_206 {K : Type} [Field K] (W : AuxStruct53 K) {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {Z : aux_sym_1797 → ∀ α, Γ α} (aux_sym_5944 : AuxNs2909 Z) (θ : ℝ≥0) :
    aux_sym_4646 W (fun α o => Z o α) (fun _ => θ) = θ • aux_sym_9505 W Z := by
  have hI := (aux_iff_lem_1763 (E := fun α o => Z o α)).1 aux_sym_5944
  have e1 : (fun _ : σ => θ) = θ • (1 : σ → ℝ≥0) := by funext; simp
  rw [e1, eq_of_nnreal_lem_318, aux_eq_lem_4154 W hI.2 fun α => (hI.1 α).1]

theorem dist_finset_of_zmod_lem {K : Type} [Field K] {W : AuxStruct53 K} (h_step_56115 : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (c : Core W)
    {m : ℕ} [NeZero m] {aux_sym_9478 aux_sym_9697 : aux_sym_1797 → σ → ZMod m} {T : aux_sym_1797 → ∀ α, Fin (q α / m)}
    (hE : AuxNs2909 (fun o => (aux_sym_9478 o, aux_sym_9697 o))) (h_step_25955 : Indep (fun o => (aux_sym_9478 o, aux_sym_9697 o)) T) (h_step_22511 : AuxNs2909 (aux_sym_352 aux_sym_9697 T))
    {x y : (aux_sym_1797 → σ → ZMod m) → c.W'.M.F} (hx : Eqv x) (hy : Eqv y) (θ : ℝ≥0) :
    dist (x (fun o => aux_sym_9478 o + aux_sym_9697 o) ⊞₂ (aux_sym_4518 Finset.univ (fun α => θ • aux_sym_9505 c.W' fun o => aux_sym_9697 o α) ⊞₂ y aux_sym_9697))
        (x aux_sym_9478 ⊞₂ (aux_sym_4518 Finset.univ (fun α => θ • aux_sym_9505 c.W' fun o => aux_sym_9697 o α) ⊞₂ y aux_sym_9697)) =
      dist (c.aux_decl_62 (x (fun o => aux_sym_9478 o + aux_sym_9697 o)) ⊞₂
          (aux_sym_4646 W (fun α => aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α)) (fun _ => θ) ⊞₂ c.aux_decl_62 (y aux_sym_9697)))
        (c.aux_decl_62 (x aux_sym_9478) ⊞₂ (aux_sym_4646 W (fun α => aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α)) (fun _ => θ) ⊞₂ c.aux_decl_62 (y aux_sym_9697))) := by
  classical
  obtain ⟨h_step_54042, h_step_21399, -⟩ := aux_sym_3104.1 hE
  obtain ⟨-, h_step_73, h_step_1663⟩ := aux_sym_3104.1 h_step_22511
  set Z' : aux_sym_1797 → (σ → ZMod m) × (σ → ZMod m) := fun o => (aux_sym_9478 o, aux_sym_9697 o) with hZ'
  have hind : Indep T Z' := h_step_25955.symm
  let e : (σ → ZMod m) × (∀ α, Fin (q α / m)) ≃ ∀ α, ZMod m × Fin (q α / m) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : AuxNs2909 fun ω α => aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α) ω := aux_sym_1069.aux_lem_17925 h_step_22511 e
  have h_step_50880 := (aux_iff_lem_1763 (E := fun α => aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α))).1 hP
  have hM : aux_sym_4518 Finset.univ (fun α => θ • aux_sym_9505 c.W' fun o => aux_sym_9697 o α) = θ • aux_sym_9505 c.W' aux_sym_9697 :=
    eq_of_nnreal_lem_206 c.W' h_step_21399 θ
  have h_step_16059 : aux_sym_4646 c.W' (fun α => aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α)) (fun _ => θ) =
      θ • aux_sym_9505 c.W' aux_sym_9697 ⊞₂ θ • aux_sym_9505 c.W' T := by
    have e1 : (fun _ : σ => θ) = θ • (1 : σ → ℝ≥0) := by funext; simp
    rw [e1, eq_of_nnreal_lem_318, aux_eq_lem_4154 c.W' h_step_50880.2 fun α => (h_step_50880.1 α).1]
    have e2 : aux_sym_9505 c.W' (fun ω α => aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α) ω) = aux_sym_9505 c.W' (aux_sym_352 aux_sym_9697 T) :=
      aux_eq_lem_12077 (aux_lem_24822 (aux_sym_352 aux_sym_9697 T) fun p α => (p.1 α, p.2 α))
        (aux_lem_24822 (fun ω α => aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α) ω) fun f => (fun α => (f α).1, fun α => (f α).2))
    rw [e2, (aux_sym_9780 h_step_1663).1, aux_sym_7451]
  have h_step_26477 : AuxNs3846 (θ • aux_sym_9505 c.W' T) := AuxNs3846.smul (aux_lem_13361 h_step_73.1) θ
  have h_step_53245 : aux_sym_34 T (θ • aux_sym_9505 c.W' T) := AuxNs1721.of_nnreal_lem_478 (aux_sym_9660 h_step_73.1) θ
  have hMf : aux_sym_34 Z' (θ • aux_sym_9505 c.W' aux_sym_9697) :=
    aux_sym_34.mono (AuxNs1721.of_nnreal_lem_478 (aux_sym_9660 h_step_21399.1) θ) (aux_lem_24822 Z' Prod.snd)
  have hyf : aux_sym_34 Z' (y aux_sym_9697) := aux_sym_34.mono (Eqv.aux_sym_35 hy h_step_21399) (aux_lem_24822 Z' Prod.snd)
  have hx0 : aux_sym_34 Z' (x aux_sym_9478) := aux_sym_34.mono (Eqv.aux_sym_35 hx h_step_54042) (aux_lem_24822 Z' Prod.fst)
  have hx1 : aux_sym_34 Z' (x fun o => aux_sym_9478 o + aux_sym_9697 o) :=
    aux_sym_34.mono (Eqv.aux_sym_35 hx (AuxNs4729.aux_lem_3356 hE)) (aux_lem_24822 Z' fun p => p.1 + p.2)
  have hLP : ∀ α, Loc (aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α)) := fun α => (h_step_50880.1 α).1
  rw [← eq_of_nnreal_lem_73 W c hLP, ← c.aux_eq_lem_1073, ← c.aux_eq_lem_1073, ← c.aux_eq_lem_1073, c.aux_lem_6748.dist_eq, h_step_16059, hM,
    aux_eq_lem_6992 hind h_step_26477 h_step_53245 hx1 hMf hyf, aux_eq_lem_6992 hind h_step_26477 h_step_53245 hx0 hMf hyf,
    dist_eq_lem_101 hind h_step_26477 h_step_53245 (AuxNs1721.aux_sym_459 hx1 (AuxNs1721.aux_sym_459 hMf hyf))
      (AuxNs1721.aux_sym_459 hx0 (AuxNs1721.aux_sym_459 hMf hyf))]

theorem dist_log_le_of_zmod_lem_12 {K : Type} [Field K] (W : AuxStruct53 K) (h_step_56115 : ∃ a : K, a ≠ 0 ∧ a ≠ 1) {m : ℕ} [NeZero m]
    {X : aux_sym_1797 → ∀ α, ZMod (q α)} {aux_sym_9697 : aux_sym_1797 → σ → ZMod m} {T : aux_sym_1797 → ∀ α, Fin (q α / m)} (hX : AuxNs2909 X)
    (h_step_22511 : AuxNs2909 (aux_sym_352 aux_sym_9697 T))
    (h_step_53985 : AuxNs2970 (fun α => aux_sym_352 (fun o => X o α) (aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α))))
    (hc : ∀ α, aux_sym_297 (fun o => aux_sym_1850 (fun o => X o α) o ≠ aux_sym_1850 (fun o => aux_sym_9697 o α) o + (m : ℤ) * ((T o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (aux_sym_1714 : ∀ α, m ≤ q α) (θ : ℝ≥0) :
    dist (aux_sym_4646 W (fun α o => X o α) (fun _ => θ)) (aux_sym_4646 W (fun α => aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α)) (fun _ => θ)) ≤
      θ * ∑ α, 2 * aux_sym_406 ((m : ℝ) / q α) (Real.log (q α)) := by
  classical
  have h_step_6166 : ∀ α, AuxNs2909 fun o => X o α := ((aux_iff_lem_1763 (E := fun α o => X o α)).1 hX).1
  let e : (σ → ZMod m) × (∀ α, Fin (q α / m)) ≃ ∀ α, ZMod m × Fin (q α / m) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : AuxNs2909 fun ω α => aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α) ω := aux_sym_1069.aux_lem_17925 h_step_22511 e
  have hPα := ((aux_iff_lem_1763 (E := fun α => aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α))).1 hP).1
  have hd : ∀ α, dist (aux_sym_9505 W fun o => X o α) (aux_sym_9505 W (aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α))) ≤
      2 * aux_sym_406 ((m : ℝ) / q α) (Real.log (q α)) := by
    intro α
    have aux_sym_1266 : AuxNs2909 (fun o (_ : Unit) => X o α) :=
      aux_sym_1069.aux_lem_17925 (h_step_6166 α) (Equiv.funUnique Unit (ZMod (q α))).symm
    have h_step_7463 : AuxNs2909 (aux_sym_352 (fun o (_ : Unit) => aux_sym_9697 o α) (fun o (_ : Unit) => T o α)) :=
      aux_sym_1069.aux_lem_17925 (hPα α)
        ((Equiv.funUnique Unit (ZMod m)).symm.prodCongr (Equiv.funUnique Unit (Fin (q α / m))).symm)
    have h1 : ∑ _a : Unit, (m : ℝ) / q α ≤ 1 := by
      rw [Finset.univ_unique, Finset.sum_singleton]
      exact div_le_one_of_le₀ (by exact_mod_cast aux_sym_1714 α) (by positivity)
    have h := aux_sym_9833.AuxStruct11.dist_log_le_of_zmod_lem_2 (σ := Unit) (q := fun _ => q α) W aux_sym_1266 (m := m) h_step_7463 (fun _ => hc α) h1
    have e1 : aux_sym_9505 W (fun o (_ : Unit) => X o α) = aux_sym_9505 W fun o => X o α :=
      aux_eq_lem_12077 (aux_lem_24822 (fun o => X o α) fun a (_ : Unit) => a) (aux_lem_24822 (fun o (_ : Unit) => X o α) fun f => f ())
    have e2 : aux_sym_9505 W (aux_sym_352 (fun o (_ : Unit) => aux_sym_9697 o α) (fun o (_ : Unit) => T o α)) =
        aux_sym_9505 W (aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α)) :=
      aux_eq_lem_12077 (aux_lem_24822 (aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α)) fun p => (fun _ : Unit => p.1, fun _ : Unit => p.2))
        (aux_lem_24822 (aux_sym_352 (fun o (_ : Unit) => aux_sym_9697 o α) (fun o (_ : Unit) => T o α)) fun p => (p.1 (), p.2 ()))
    rw [e1, e2] at h
    simpa [Finset.univ_unique, Fintype.card_fun, ZMod.card] using h
  calc dist (aux_sym_4646 W (fun α o => X o α) (fun _ => θ)) (aux_sym_4646 W (fun α => aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α)) (fun _ => θ))
      ≤ ∑ α, dist (θ • aux_sym_9505 W fun o => X o α) (θ • aux_sym_9505 W (aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α))) := dist_sum_le_of_finset_lem_2 _ _ _
    _ = ∑ α, (θ : ℝ) * dist (aux_sym_9505 W fun o => X o α) (aux_sym_9505 W (aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α))) :=
        Finset.sum_congr rfl fun α _ => aux_sym_9889 _ _ _
    _ ≤ ∑ α, (θ : ℝ) * (2 * aux_sym_406 ((m : ℝ) / q α) (Real.log (q α))) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hd α) θ.2
    _ = θ * ∑ α, 2 * aux_sym_406 ((m : ℝ) / q α) (Real.log (q α)) := by rw [Finset.mul_sum]

theorem log_sum_le_of_nnreal_lem {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {m : ℕ}
    (h_step_34771 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hm : ∀ α, (m : ℝ) / q α ≤ sc.τ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    θ * ∑ α, 2 * aux_sym_406 ((m : ℝ) / q α) (Real.log (q α)) ≤ 1 / sc.T := by
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  set u := 1 / sc.T with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_step_49552
  have h_step_73 : sc.T = 1 / u := by rw [hu, one_div_one_div]
  have he : sc.e ≤ u ^ 20 := by
    have h := hT.2.2
    have e : sc.T ^ (-20 : ℝ) = u ^ 20 := by
      rw [Real.rpow_neg aux_sym_4786.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hu, div_pow,
        one_pow, one_div]
    linarith
  have hτ : sc.τ ≤ u ^ 84 := by
    have h2 : sc.e / sc.T ≤ u ^ 21 := by
      rw [div_eq_mul_one_div, ← hu, pow_succ]
      exact mul_le_mul_of_nonneg_right he hu0.le
    have h3 : (sc.e / sc.T) ^ 4 ≤ (u ^ 21) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) h2 4
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.fld_2523
      _ ≤ (u ^ 21) ^ 4 := h3
      _ = u ^ 84 := by ring
  have aux_sym_9572 : sc.T ^ (1 / 1000 : ℝ) ≤ 1 / u := by
    rw [← h_step_73]
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hk : ∀ α, aux_sym_406 ((m : ℝ) / q α) (Real.log (q α)) ≤ u ^ 31 := by
    intro α
    have aux_sym_9449 : 0 ≤ (m : ℝ) / q α := by positivity
    have ht : (m : ℝ) / q α ≤ u ^ 84 := (hm α).trans hτ
    have aux_sym_1386 : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have aux_sym_8602 : 0 ≤ Real.log (q α) := Real.log_nonneg aux_sym_1386
    have hh : Real.log (q α) ≤ 1 / u := (hlq α).trans aux_sym_9572
    have aux_sym_4030 : ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) ≤ u ^ 63 := by
      calc ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) ≤ (u ^ 84) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow aux_sym_9449 ht (by norm_num)
        _ = u ^ 63 := by
          rw [← Real.rpow_natCast u 84, ← Real.rpow_mul hu0.le,
            show ((84 : ℕ) : ℝ) * (3 / 4) = ((63 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have aux_sym_8200 : (m : ℝ) / q α * Real.log (q α) ≤ u ^ 84 * (1 / u) := mul_le_mul ht hh aux_sym_8602 (by positivity)
    have h_step_32100 : u ^ 84 * (1 / u) = u ^ 83 := by field_simp
    have h_step_37326 : u ^ 83 ≤ u ^ 63 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h4 : 4 * u ^ 63 ≤ u ^ 62 := by
      have e : u ^ 63 = u * u ^ 62 := by ring
      rw [e]
      nlinarith [pow_pos hu0 62]
    have aux_sym_7472 : 3 * ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) + (m : ℝ) / q α * Real.log (q α) ≤ (u ^ 31) ^ 2 := by
      have e : (u ^ 31) ^ 2 = u ^ 62 := by ring
      rw [e]
      linarith
    unfold aux_sym_406
    calc Real.sqrt _ ≤ Real.sqrt ((u ^ 31) ^ 2) := Real.sqrt_le_sqrt aux_sym_7472
      _ = u ^ 31 := Real.sqrt_sq (by positivity)
  have hsum : ∑ α, 2 * aux_sym_406 ((m : ℝ) / q α) (Real.log (q α)) ≤ (Fintype.card σ : ℝ) * (2 * u ^ 31) := by
    calc ∑ α, 2 * aux_sym_406 ((m : ℝ) / q α) (Real.log (q α)) ≤ ∑ _α : σ, 2 * u ^ 31 :=
          Finset.sum_le_sum fun α _ => by linarith [hk α]
      _ = (Fintype.card σ : ℝ) * (2 * u ^ 31) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card σ : ℝ) ≤ 1 / u := h_step_34771.trans aux_sym_9572
  have h_step_23956 : (θ : ℝ) ≤ 1 / u := hθ.trans aux_sym_9572
  have hs0 : 0 ≤ ∑ α, 2 * aux_sym_406 ((m : ℝ) / q α) (Real.log (q α)) :=
    Finset.sum_nonneg fun α _ => by unfold aux_sym_406; positivity
  have h_step_45654 : u ^ 28 ≤ u := by
    calc u ^ 28 ≤ u ^ 1 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      _ = u := pow_one u
  calc (θ : ℝ) * ∑ α, 2 * aux_sym_406 ((m : ℝ) / q α) (Real.log (q α))
      ≤ (1 / u) * ((1 / u) * (2 * u ^ 31)) :=
        mul_le_mul h_step_23956 (hsum.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) hs0 (by positivity)
    _ = 2 * u ^ 29 := by field_simp
    _ ≤ u := by
        have e : 2 * u ^ 29 = u * (2 * u ^ 28) := by ring
        rw [e]
        nlinarith

end aux_sym_10207.aux_sym_1917
