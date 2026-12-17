import Proofs.Matrix.MatrixSubmoduleComplex10
import Proofs.Matrix.MatrixDetLinearMapLe6
import Proofs.Analytic.ComplexAnalyticDeriv10
import Proofs.NumberField.NumberFieldPlaceMatrixLt2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_10278.aux_sym_7733
open Matrix Complex Filter Topology Metric aux_sym_6671.L aux_sym_6671.aux_sym_10665.Y aux_sym_6671.Z.aux_sym_4567
open aux_sym_6671.N (AuxNs120 complexDef_122)
open aux_sym_6671.N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 subalgebraComplexAnalyticDef_2 aux_sym_2164 aux_lem_273 complex_analytic_iff_lem_4)
open aux_sym_6671.aux_sym_10665 (aux_sym_364 auxDef_10560 aux_sym_120 aux_decl_156)
open aux_sym_6671.aux_sym_10665.P (aux_sym_4150 aux_eq_lem_10405)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
variable {D : AuxStruct54} {ψ : aux_sym_3583 D.n ℝ → ℂ} {k : ℕ} {x : aux_sym_3583 D.n ℝ} {Z Z' n : aux_sym_3583 D.n ℂ} {P : ℕ} {𝒲 : Submodule ℂ (aux_sym_3583 D.n ℂ)}
open aux_sym_6671.E.AuxNs2752
open W (auxDef_194 auxDef_2239)

def aux_sym_6833 (a : D.AuxNs3719) (j : Fin a.m) : aux_sym_3583 D.n ℂ := fun i => (a.N j i : ℂ)
def aux_sym_251 (a : D.AuxNs3719) : Submodule ℂ (aux_sym_3583 D.n ℂ) := Submodule.span ℂ {Z | ∃ ω ∈ aux_decl_138 D.L ℂ, ∃ j, Z = ω *ᵥ aux_sym_6833 a j}
variable (a : D.AuxNs3719)
theorem aux_mem_lem_261 (j : Fin a.m) : aux_sym_6833 a j ∈ aux_sym_251 a := Submodule.subset_span ⟨1, one_mem _, j, (one_mulVec _).symm⟩
theorem aux_sym_1303 : Ab (aux_sym_251 a) := by
  have ind : ∀ A B A' B' : aux_sym_5046 D.n ℂ, (∀ ω ∈ aux_decl_138 D.L ℂ, ω * A = A * ω ∧ ω * A' = A' * ω) →
      (∀ j, A * ad D.L ℂ (aux_sym_6833 a j) * B = A' * ad D.L ℂ (aux_sym_6833 a j) * B') → ∀ Z ∈ aux_sym_251 a, A * ad D.L ℂ Z * B = A' * ad D.L ℂ Z * B' :=
    fun A B A' B' c h Z m => by
      induction m using Submodule.span_induction with
      | mem Z m =>
        obtain ⟨ω, o, j, rfl⟩ := m
        rw [aux_eq_lem_2242 o, ← mul_assoc A, ← mul_assoc A', ← (c ω o).1, ← (c ω o).2, mul_assoc ω, mul_assoc ω, mul_assoc ω, mul_assoc ω, h]
      | zero => rw [aux_eq_zero_lem_1359, mul_zero, zero_mul, mul_zero, zero_mul]
      | add _ _ _ _ i i' => rw [aux_sym_5935, mul_add, add_mul, mul_add, add_mul, i, i']
      | smul _ _ _ i => rw [aux_sym_8511, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, i]
  have c : ∀ {ω}, ω ∈ aux_decl_138 D.L ℂ → ∀ x, Commute ω (ad D.L ℂ x) := aux_sym_3892.1
  have e : ∀ j, ad D.L ℂ (aux_sym_6833 a j) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ (a.N j)) := fun j => aux_eq_lem_15097 ℂ _
  have aux_sym_7635 : ∀ x, (∀ j, ad D.L ℂ x * ad D.L ℂ (aux_sym_6833 a j) = ad D.L ℂ (aux_sym_6833 a j) * ad D.L ℂ x) → ∀ Z ∈ aux_sym_251 a,
      ad D.L ℂ Z * ad D.L ℂ x = ad D.L ℂ x * ad D.L ℂ Z := fun x h Z m => by
    simpa only [mul_one, one_mul] using ind 1 (ad D.L ℂ x) (ad D.L ℂ x) 1 (fun ω o => ⟨Commute.one_right ω, c o x⟩)
      (fun j => by rw [mul_one, one_mul, h]) Z m
  have i0 : ∀ A B : aux_sym_5046 D.n ℂ, (∀ ω ∈ aux_decl_138 D.L ℂ, ω * A = A * ω) → (∀ j, A * ad D.L ℂ (aux_sym_6833 a j) * B = 0) → ∀ Z ∈ aux_sym_251 a,
      A * ad D.L ℂ Z * B = 0 := fun A B o h Z m =>
    (ind A B 0 0 (fun ω m => ⟨o ω m, Commute.zero_right ω⟩) (fun j => (h j).trans (mul_zero _).symm) Z m).trans (mul_zero _)
  refine fun Z m Z' m' => ⟨aux_sym_7635 Z' (fun j => aux_sym_7635 _ (fun i => ?_) Z' m') Z m, fun Z'' m'' => (mul_one _).symm.trans (i0 _ 1
    (fun ω o => (c o Z).mul_right (c o Z')) (fun l => (mul_one _).trans (i0 _ _ (fun ω o => c o Z) (fun j => ?_) Z' m')) Z'' m'')⟩
  · have := aux_eq_lem_5927 (L := D.L) (a.N j) (a.N i)
    rw [(a.aux_sym_1126 j i i).1, aux_eq_zero_lem_1359, eq_comm, sub_eq_zero] at this
    rw [e, e, ← map_mul, ← map_mul, this]
  · rw [mul_assoc, ← one_mul (ad D.L ℂ Z)]
    exact i0 1 _ (fun ω _ => Commute.one_right ω) (fun i => by
      rw [one_mul, ← mul_assoc, e, e, e, ← map_mul, ← map_mul, (a.aux_sym_1126 i j l).2, map_zero]) Z m
theorem aux_sym_7014 (j : Fin a.m) (ζ : ℂ) : a.aux_sym_4347 (Pi.single j ζ) = ζ • aux_sym_6833 a j := by
  rw [AuxStruct54.AuxNs3719.aux_sym_4347, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  rfl
theorem aux_sym_619 (j : Fin a.m) {ζ : ℂ} (h : 0 ≤ ζ.im) (i : Fin a.m) : 0 ≤ ((Pi.single j ζ : Fin a.m → ℂ) i).im := by
  rw [Pi.single_apply]; split_ifs; exacts [h, le_rfl]
theorem of_complex_lem_241 (j : Fin a.m) (hx : x ∈ D.X) {ζ : ℂ} (h : 0 ≤ ζ.im) : AuxNs149 x (ζ • aux_sym_6833 a j) := by
  rw [← aux_sym_7014]; exact a.pos _ (aux_sym_619 a j h) x hx
variable (ψ k P) in
def aux_sym_4191 : Prop := ∀ γ ∈ D.aux_sym_5807 3, ∀ y ∈ D.X, ψ (aux_sym_47 (γ ^ P) y) = D.aux_sym_9256 (aux_sym_364 D (γ ^ P)) y ^ k * ψ y
variable (cn : auxDef_10560)
include cn
theorem aux_sym_593 (l : aux_sym_4191 ψ k P) (j : Fin a.m) (hx : x ∈ D.X) (m : ℤ) : val ψ k x ((2 * (3 * P : ℕ) * m : ℂ) • aux_sym_6833 a j) = ψ x := by
  obtain ⟨γ, g1, -, aux_sym_8244⟩ := aux_sym_9676 aux_lem_11768 a 3 (Pi.single j m)
  rw [show (fun i => (2 * (3 : ℕ) * (Pi.single j m : Fin a.m → ℤ) i : ℂ)) = Pi.single j (2 * (3 : ℕ) * m : ℂ) from funext fun i => by
    rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> simp, aux_sym_7014] at aux_sym_8244
  have e : ∀ P : ℕ, D.e2 ((2 * (3 * P : ℕ) * m : ℂ) • aux_sym_6833 a j) = aux_sym_364 D (γ ^ P) := fun P => by
    induction P with
    | zero => rw [Nat.mul_zero, Nat.cast_zero, mul_zero, zero_mul, zero_smul, aux_eq_lem_1009, pow_zero]; exact (aux_eq_lem_9070 (R := ℂ)).symm
    | succ P ih => rw [Nat.mul_succ, Nat.cast_add, mul_add, add_mul, add_smul, (aux_sym_1303 a).add (Submodule.smul_mem _ _ (aux_mem_lem_261 a j))
        (Submodule.smul_mem _ _ (aux_mem_lem_261 a j)), ih, ← aux_sym_8244, pow_succ, aux_sym_10665.P.aux_sym_1428]
  have b := aux_eq_lem_10405 (aux_sym_298.aux_sym_9507.aux_lem_7335 (pow_mem g1 P))
  rw [val, e, aux_lem_30529 aux_lem_11768 hx b.1 (b.2.2 x hx), l γ g1 x hx, mul_div_cancel_left₀ _ (pow_ne_zero _ ((cn D).1 _ b.1 x hx _ (b.2.2 x hx)).1)]
variable (c : AuxStruct68 D) (P0 : 0 < P) {k' : ℕ} {f g : aux_sym_3583 D.n ℝ → ℂ} (hψ : D.aux_sym_8435 ψ) (hf : f ∈ D.aux_sym_4913) (hg : g ∈ D.aux_sym_4913) (h_step_54460 : aux_sym_4191 ψ k P)
  (aux_sym_4565 : aux_sym_4191 f (k + k') P) (aux_sym_6360 : aux_sym_4191 g k' P) (e : ∀ y ∈ D.X, f y = ψ y * g y) (n0 : ∃ y ∈ D.X, g y ≠ 0)
include c P0 hψ hf hg h_step_54460 aux_sym_4565 aux_sym_6360 e n0
theorem aux_decl_308 (j : Fin a.m) : ∃ C : ℝ, 0 ≤ C ∧ AuxNs59 ψ k (aux_sym_6833 a j) (2 * (3 * P : ℕ)) C := by
  have ms := fun ζ : ℂ => (aux_sym_251 a).smul_mem ζ (aux_mem_lem_261 a j)
  have up : ∀ u w, D.aux_sym_8435 u → aux_sym_4191 u w P → aux_sym_10408 c.Ω (3 * P) fun q => val u w (c.pt q.2) (q.1 • aux_sym_6833 a j) := fun u w h l ζ z v aux_sym_6589 => by
    have hx := (c.bij.1 v aux_sym_6589).1
    have o := of_complex_lem_241 a j hx z
    refine ⟨complex_analytic_of_norm_lem_3 cn h c (F := fun ζ : ℂ => ζ • aux_sym_6833 a j) (analyticAt_id.smul analyticAt_const) (fun q => (aux_sym_1303 a).aux_decl_416 (ms q)) aux_sym_6589 o, fun m => ?_⟩
    show val u w (c.pt v) ((2 * (3 * P : ℕ) * m + ζ) • aux_sym_6833 a j) = val u w (c.pt v) (ζ • aux_sym_6833 a j)
    rw [add_smul, (aux_sym_7843 cn (aux_sym_1303 a) hx (ms _) (ms _) o (of_complex_lem_241 a j (aux_lem_340 o).1 (by simp))).2, aux_sym_593 a cn l j (aux_lem_340 o).1]
    rfl
  have aux_sym_10449 : ∀ u w, u ∈ D.aux_sym_4913 → aux_sym_5668 c.Ω fun q => val u w (c.pt q.2) (q.1 • aux_sym_6833 a j) := fun u w h v aux_sym_6589 => by
    obtain ⟨C, b, C0, hC⟩ := aux_sym_6938 aux_lem_11768 a cn h w (‖c.pt v‖ + 1)
    refine ⟨C, b, C0, ?_⟩
    filter_upwards [c.op.1.mem_nhds aux_sym_6589, (c.aux_sym_5420.1 v aux_sym_6589).continuousAt.tendsto.norm.eventually_le_const (lt_add_one _)] with v' m1 aux_sym_1112 ζ z
    have := hC _ (c.bij.1 v' m1).1 aux_sym_1112 _ _ (aux_sym_619 a j z) (by rw [aux_sym_7014]; exact aux_lem_340 (of_complex_lem_241 a j (c.bij.1 v' m1).1 z) :
      D.aux_sym_1065 _ _ (aux_sym_489 (c.pt v') (D.e2 (ζ • aux_sym_6833 a j))))
    rwa [aux_sym_7014, Pi.norm_single] at this
  obtain ⟨y, hy, n1⟩ := n0
  obtain ⟨C, C0, hC⟩ := aux_sym_308 (mul_pos three_pos P0) c.op.1 c.op.2.1.isPreconnected (up ψ k hψ h_step_54460) (up f _ hf.1 aux_sym_4565) (up g _ hg.1 aux_sym_6360)
    (aux_sym_10449 f _ hf) (aux_sym_10449 g _ hg) (fun ζ z v aux_sym_6589 => by
      simp only [val]
      rw [e _ (aux_lem_340 (of_complex_lem_241 a j (c.bij.1 v aux_sym_6589).1 z)).1, pow_add, mul_div_mul_comm]) (c.bij.2 y hy).1 (by
      have := aux_sym_593 a cn aux_sym_6360 j hy 0
      rw [Int.cast_zero, mul_zero] at this
      show val g k' (c.pt (c.cd y)) ((0 : ℂ) • aux_sym_6833 a j) ≠ 0
      rwa [(c.bij.2 y hy).2.1, this])
  refine ⟨C, C0, fun x hx ζ z => of_complex_lem_241 a j hx z, fun x hx m => ?_, fun x hx => ?_⟩
  · rw [← aux_sym_593 a cn h_step_54460 j hx m, ofReal_mul, ofReal_mul, ofReal_natCast, ofReal_intCast, ofReal_ofNat]
  · have := hC _ (c.bij.2 x hx).1
    simp only [(c.bij.2 x hx).2.1] at this
    exact this

theorem aux_sym_722 (s : auxDef_194 D) (b : aux_sym_6058 D) (aux_sym_8744 : H.AuxNs427 a) : ∃ S : ℝ, ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) →
    ‖val ψ k x (a.aux_sym_4347 fun j => I * t j)‖ ≤ S := by
  choose C C0 d using aux_decl_308 a cn c P0 hψ hf hg h_step_54460 aux_sym_4565 aux_sym_6360 e n0
  replace d := fun j => (d j).mono (Finset.single_le_sum (fun j _ => C0 j) (Finset.mem_univ j))
  have C1 : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => C0 j
  generalize ∑ j, C j = A at d C1
  obtain ⟨V, hV⟩ : ∃ V, V = AddSubmonoid.closure {Z | ∃ r : ℝ, ∃ ω ∈ auxDef_2239 D, ∃ j, Z = (r : ℂ) • (aux_sym_9701 ω *ᵥ aux_sym_6833 a j)} := ⟨_, rfl⟩
  have w : ∀ s ∈ V, s ∈ aux_sym_251 a := hV ▸ (AddSubmonoid.closure_le (S := (aux_sym_251 a).toAddSubmonoid)).2 (by
    rintro _ ⟨r, ω, o, j, rfl⟩
    exact (aux_sym_251 a).smul_mem _ (Submodule.subset_span ⟨_, aux_mem_lem_1184 (aux_sym_3892.2 o), j, rfl⟩))
  have aux_sym_425 : ∀ δ : ℝ, 0 < δ → ∃ (ι : Type) (_ : Fintype ι) (v : ι → aux_sym_3583 D.n ℂ),
      (∀ i, AuxNs59 ψ k (v i) (2 * (3 * P : ℕ)) A ∧ ∀ r : ℝ, (r : ℂ) • v i ∈ V) ∧ (∀ s ∈ V, ∃ r : ι → ℝ, s = ∑ i, (r i : ℂ) • v i) ∧
      ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∃ τ : ι → ℝ, (∀ i, 0 ≤ τ i) ∧ ∑ i, τ i ≤ δ * ∑ j, t j ∧
        ∑ i, (I * τ i) • v i = a.aux_sym_4347 fun j => I * t j := fun δ δ0 => by
    obtain ⟨ι, _, γ, η, q, u1, aux_sym_8753, aux_sym_10939, u4⟩ := aux_lem_26704 s b aux_sym_8744 P0 δ0
    have cast : ∀ (B : aux_sym_5046 D.n ℚ) j, aux_sym_9701 B *ᵥ aux_sym_6833 a j = fun i => ((B *ᵥ aux_sym_7755 (a.N j)) i : ℂ) := fun B j => funext fun i => by
      simp [aux_sym_9701, aux_sym_6833, aux_sym_7755, mulVec, dotProduct]
    have lin : ∀ (r : ι → ℚ) (t : Fin a.m → ℝ), ∑ p : ι × Fin a.m, ((r p.1 * t p.2 : ℝ) : ℂ) • (aux_sym_9701 (η p.1) *ᵥ aux_sym_6833 a p.2) =
        ∑ j, (t j : ℂ) • (aux_sym_9701 (∑ i, r i • η i) *ᵥ aux_sym_6833 a j) := fun r t => by
      have : aux_sym_9701 (∑ i, r i • η i) = ∑ i, (r i : ℂ) • aux_sym_9701 (η i) := Matrix.ext fun _ _ => by simp [aux_sym_9701, Matrix.sum_apply]
      simp only [this, Fintype.sum_prod_type_right, sum_mulVec, smul_mulVec, Finset.smul_sum, smul_smul, ofReal_mul, ofReal_ratCast,
        mul_comm]
    refine ⟨ι × Fin a.m, inferInstance, fun p => aux_sym_9701 (η p.1) *ᵥ aux_sym_6833 a p.2, fun p => ⟨?_, fun r => hV ▸ AddSubmonoid.subset_closure
      ⟨r, _, (u1 p.1).2.2.1, _, rfl⟩⟩, fun s hs => ?_, fun t t0 => ⟨fun p => q p.1 * t p.2, fun p => mul_nonneg
        (Rat.cast_nonneg.2 (u1 p.1).2.1) (t0 p.2), ?_, ?_⟩⟩
    · have := (d p.2).conj cn (aux_sym_1303 a) (aux_mem_lem_261 a _) (aux_sym_298.aux_sym_9507.aux_lem_7335 (pow_mem (u1 p.1).1 P)) (h_step_54460 _ (u1 p.1).1)
      rwa [show aux_sym_364 D (γ p.1 ^ P) = aux_sym_9701 (aux_sym_5088 (γ p.1 ^ P)) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, cast, (u1 p.1).2.2.2,
        ← cast] at this
    · rw [hV] at hs
      induction hs using AddSubmonoid.closure_induction with
      | mem _ m =>
        obtain ⟨r, ω, o, j, rfl⟩ := m
        obtain ⟨r', rfl⟩ := u4 ω o
        refine ⟨_, Eq.trans ?_ (lin r' (Pi.single j r)).symm⟩
        rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, ofReal_zero, zero_smul])
          (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ i i' =>
        obtain ⟨r, rfl⟩ := i
        obtain ⟨r', rfl⟩ := i'
        exact ⟨r + r', by simp only [Pi.add_apply, ofReal_add, add_smul, Finset.sum_add_distrib]⟩
    · rw [Fintype.sum_prod_type' fun i j => (q i : ℝ) * t j, ← Finset.sum_mul_sum]
      exact mul_le_mul_of_nonneg_right aux_sym_8753 (Finset.sum_nonneg fun j _ => t0 j)
    · simp only [AuxStruct54.AuxNs3719.aux_sym_4347, mul_smul I, ← Finset.smul_sum]
      rw [lin, aux_sym_10939, show aux_sym_9701 (1 : aux_sym_5046 D.n ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one]
      simp only [one_mulVec]
      rfl
  obtain ⟨ι, _, v, v1, v2, -⟩ := aux_sym_425 1 one_pos
  obtain ⟨S, hS⟩ := aux_sym_363 cn (aux_sym_1303 a) w v1 hψ c (by positivity) v2 a.aux_sym_1588
  refine ⟨S, fun x hx t t0 => ge_of_tendsto (f := fun δ : ℝ => Real.exp (A * (δ * ∑ j, t j)) * S) (x := 𝓝[>] 0)
    ((Continuous.tendsto' (by fun_prop) 0 S (by simp)).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun δ δ0 => ?_)⟩
  obtain ⟨ι, _, v, v1, -, v3⟩ := aux_sym_425 δ δ0
  obtain ⟨τ, h_step_23458, h_step_31902, h_step_21510⟩ := v3 t t0
  have := ((hS x hx).aux_sym_39 cn (aux_sym_1303 a) w v1 (a.aux_sym_1588.2 hx) h_step_23458 Finset.univ 0 (zero_mem _)).2
  rw [zero_add, h_step_21510] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h_step_31902 C1))
    ((norm_nonneg _).trans (hS x hx 0 (zero_mem _)).2))

end aux_sym_6671.aux_sym_10278.aux_sym_7733
